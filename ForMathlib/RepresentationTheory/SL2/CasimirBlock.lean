/-
Copyright (c) 2026 Spin-Jordan Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ForMathlib.RepresentationTheory.SL2.CasimirPrimary
import Mathlib.RingTheory.Nilpotent.Basic

/-!
# Principal Casimir Block Decomposition and `{p, p - 2}` Exhaustion Theorem

Proves:
* `weightEquivFinOfBoundParity`: for any `DistSl2Module R N` over `[Ring R]` with
  `HasWeightBound R N B` and `HasWeightParity R N B`, a canonical linear equivalence
  `N ≃ₗ[R] ∀ j : Fin (B + 1), weightSpace R N ((B : ℤ) - 2 * (j.1 : ℤ))`.
* `piFinEndpointsEquiv`: splits any `Fin (n + 2)`-indexed module product into its two endpoints
  `(0, last)` and its `Fin n` interior.
* `casimir_principalBlock_equiv`: over `[CommRing R] [Fact p.Prime] [CharP R p]` (`p ≠ 2`),
  `↥((casimir R).maxGenEigenspace 1) ≃ₗ[R] (M_p × M_p) × (Fin (p - 1) → M_{p - 2})`.
* `casimir_principalBlock_finrank`: exact dimension identity `2 * d_p + (p - 1) * d_{p - 2}` over
  `[Field K] [Module.Finite K M]`.
* `casimir_principalBlock_subsingleton_bottomLayer`: single layer-exhaustion vanishing (and
  automatic `N ^ p = 0`) theorem for any `N : Module.End K ↥B`, without assuming `N ^ p = 0`.
-/

open scoped DirectSum TensorProduct

namespace DistSl2

/-- Any `DistSl2Module R N` with `HasWeightBound R N B` and `HasWeightParity R N B` decomposes
into the finite product of its `B + 1` weight spaces `B - 2 * j` (`j : Fin (B + 1)`). -/
noncomputable def weightEquivFinOfBoundParity {R N : Type*} [Ring R] [AddCommGroup N] [Module R N]
    [DistSl2Module R N] {B : ℕ} (hB : HasWeightBound R N B) (hpar : HasWeightParity R N B) :
    N ≃ₗ[R] ∀ j : Fin (B + 1), weightSpace R N ((B : ℤ) - 2 * (j.1 : ℤ)) :=
  LinearEquiv.ofLinearMap
    { toFun := fun x j => ⟨weightProj R ((B : ℤ) - 2 * (j.1 : ℤ)) x, weightProj_mem _ x⟩
      map_add' := fun _ _ => funext fun _ => Subtype.ext (map_add _ _ _)
      map_smul' := fun _ _ => funext fun _ => Subtype.ext (map_smul _ _ _) }
    { toFun := fun f => ∑ j : Fin (B + 1), (f j).1
      map_add' := fun _ _ => by
        simp only [Pi.add_apply, _root_.Submodule.coe_add, Finset.sum_add_distrib]
      map_smul' := fun _ _ => by
        simp only [Pi.smul_apply, _root_.Submodule.coe_smul, Finset.smul_sum, RingHom.id_apply] }
    (LinearMap.ext fun f => funext fun j => Subtype.ext <| by
      change weightProj R ((B : ℤ) - 2 * (j.1 : ℤ)) (∑ i : Fin (B + 1), (f i).1) = (f j).1
      rw [map_sum, Finset.sum_eq_single j]
      · exact weightProj_apply_of_mem (f j).2
      · intro i _ hne
        have hne' : (B : ℤ) - 2 * (j.1 : ℤ) ≠ (B : ℤ) - 2 * (i.1 : ℤ) :=
          fun h => hne (Fin.ext (by omega))
        exact weightProj_apply_of_ne hne' (f i).2
      · intro hnot
        exact absurd (Finset.mem_univ j) hnot)
    (linearMap_ext_of_weightSpace fun μ v hv => by
      simp only [LinearMap.comp_apply, LinearMap.id_apply, LinearMap.coe_mk, AddHom.coe_mk]
      by_cases hgt : (B : ℤ) < |μ|
      · rw [hB.eq_zero_of_mem hv hgt]
        simp
      by_cases hparμ : μ % 2 ≠ (B : ℤ) % 2
      · have hv0 : v = 0 := (_root_.Submodule.mem_bot R).mp (hpar μ hparμ ▸ hv)
        rw [hv0]
        simp
      push Not at hgt hparμ
      have hbounds := abs_le.mp hgt
      let j₀ : Fin (B + 1) := ⟨((B : ℤ) - μ).toNat / 2, by omega⟩
      have hj₀ : (B : ℤ) - 2 * (j₀.1 : ℤ) = μ := by
        dsimp [j₀]
        omega
      rw [Finset.sum_eq_single j₀]
      · rw [hj₀, weightProj_apply_of_mem hv]
      · intro j _ hne
        have hne' : (B : ℤ) - 2 * (j.1 : ℤ) ≠ μ := fun h => hne (Fin.ext (by omega))
        exact weightProj_apply_of_ne hne' hv
      · intro hnot
        exact absurd (Finset.mem_univ j₀) hnot)

/-- Splits a `Fin (n + 2)`-indexed module product into its endpoints `(0, last)` and interior. -/
def piFinEndpointsEquiv {R : Type*} [Semiring R] {n : ℕ} {F : Fin (n + 2) → Type*}
    [∀ j, AddCommMonoid (F j)] [∀ j, Module R (F j)] :
    (∀ j : Fin (n + 2), F j) ≃ₗ[R]
      (F 0 × F (Fin.last (n + 1))) × (∀ i : Fin n, F i.castSucc.succ) where
  toFun f := ((f 0, f (Fin.last (n + 1))), fun i => f i.castSucc.succ)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun y := Fin.cases y.1.1 (Fin.lastCases y.1.2 y.2)
  left_inv f := funext fun j =>
    Fin.cases rfl (fun k =>
      Fin.lastCases (by simp [← Fin.succ_last]) (fun _ => by simp) k) j
  right_inv y := Prod.ext (Prod.ext rfl (by simp [← Fin.succ_last])) (funext fun _ => by simp)

section PrincipalBlock

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] [DistSl2Module R M]
  {p : ℕ} [Fact p.Prime] [CharP R p]
  (hp : p ≠ 2) (hB : HasWeightBound R M p) (hpar : HasWeightParity R M p)
include hp hB hpar

/-- On `[-p, p]` with odd weight parity, `weightSpace R M (p - 2)` lies in the principal block. -/
theorem weightSpace_sub_two_le_principal :
    weightSpace R M ((p - 2 : ℕ) : ℤ) ≤ (casimir R (M := M)).maxGenEigenspace (1 : R) := by
  intro v hv
  obtain ⟨z, hz⟩ := (casimir_isInternal_blocks (R := R) (M := M) hp hB hpar).2 v
  rw [← weightProj_apply_of_mem hv, ← hz]
  clear hz
  induction z using DirectSum.induction_on with
  | zero =>
    rw [map_zero, map_zero]
    exact zero_mem _
  | of k w =>
    rw [DirectSum.coeAddMonoidHom_of]
    have hk_mem := Finset.mem_Icc.mp k.2
    by_cases hk1 : k.1 = 1
    · have hw1 : w.1 ∈ (casimir R (M := M)).maxGenEigenspace (1 : R) := by
        have h2 : w.1 ∈ (casimir R (M := M)).maxGenEigenspace ((((2 * k.1 - 1) ^ 2 : ℕ) : R)) :=
          w.2
        have h1 : ((((2 * k.1 - 1) ^ 2 : ℕ) : R)) = (1 : R) := by
          rw [hk1]
          norm_num
        rwa [h1] at h2
      exact Module.End.mapsTo_maxGenEigenspace_of_comm
        (casimir_comm_weightProj (R := R) (M := M) ((p - 2 : ℕ) : ℤ)) 1 hw1
    · have hk2 : 2 ≤ k.1 := by omega
      obtain ⟨ek⟩ := casimir_block_isotypic (R := R) (M := M) hp hB hpar hk2 hk_mem.2
      let Bk := DistSl2.Submodule.maxGenEigenspace (R := R) (M := M) casimir_isHom
        ((((2 * k.1 - 1) ^ 2 : ℕ) : R))
      have hBk_bound : HasWeightBound R Bk (p - 2 * k.1) :=
        ek.hasWeightBound (StandardModule.hasWeightBound R (p - 2 * k.1))
      have hmem_Bk : weightProj R ((p - 2 : ℕ) : ℤ) w.1 ∈ Bk.toSubmodule :=
        Bk.weightProj_mem ((p - 2 : ℕ) : ℤ) w.1 w.2
      have hzero : (⟨weightProj R ((p - 2 : ℕ) : ℤ) w.1, hmem_Bk⟩ : Bk) = 0 :=
        hBk_bound.eq_zero_of_mem (weightProj_mem ((p - 2 : ℕ) : ℤ) w.1)
          (lt_abs.mpr (Or.inl (by omega)))
      have h0 : weightProj R ((p - 2 : ℕ) : ℤ) w.1 = 0 := congrArg Subtype.val hzero
      rw [h0]
      exact zero_mem _
  | add z₁ z₂ hz₁ hz₂ =>
    rw [map_add, map_add]
    exact add_mem hz₁ hz₂

/-- Nilpotency of `(casimir - 1)` restricted to any weight space of the principal block `B`. -/
theorem isNilpotent_casimir_sub_one_restrict (μ : ℤ) :
    let B := DistSl2.Submodule.maxGenEigenspace (R := R) (M := M) casimir_isHom (1 : R)
    IsNilpotent ((casimir R (M := B) - 1).restrict (p := weightSpace R B μ)
      fun _ hv => sub_mem (casimir_mapsTo_weightSpace μ hv) hv) := by
  intro B
  obtain ⟨hp3, _⟩ := odd_prime_bounds hp
  have h1mem : 1 ∈ Finset.Icc 1 ((p - 1) / 2) := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
  have hker := Module.End.maxGenEigenspace_eq_ker_pow_of_prod_pow_eq_zero (casimir R (M := M))
    (casimirEig_pairwise_isUnit (R := R) hp) (aeval_casimir_prod_pow_eq_zero hp hB hpar) h1mem
  have hB_pow : ∀ x : B, ((casimir R (M := B) - 1) ^ p) x = 0 := fun x => Subtype.ext <| by
    have h1 : (((2 * 1 - 1) ^ 2 : ℕ) : R) = 1 := by norm_num
    rw [h1] at hker
    have hx : x.1 ∈ LinearMap.ker ((casimir R (M := M) - (1 : R) • 1) ^ p) := hker ▸ x.2
    simpa [one_smul] using (B.casimir_sub_smul_pow_coe 1 p x).trans (LinearMap.mem_ker.mp hx)
  refine ⟨p, LinearMap.ext fun v => Subtype.ext ?_⟩
  have hpow := LinearMap.congr_fun
    (Module.End.comp_pow_eq_pow_comp (T := (weightSpace R B μ).subtype)
      (N := (casimir R (M := B) - 1).restrict (p := weightSpace R B μ)
        fun _ hw => sub_mem (casimir_mapsTo_weightSpace μ hw) hw)
      (N' := casimir R (M := B) - 1) (LinearMap.ext fun _ => rfl) p) v
  exact hpow.trans (hB_pow v.1)

/-- For every odd interior weight `-p + 2 ≤ μ ≤ p - 4`, `E 1` induces an isomorphism
`weightSpace R B μ ≃ₗ[R] weightSpace R B (μ + 2)` on the principal Casimir block `B`. -/
noncomputable def casimir_principalBlock_stepEquiv {μ : ℤ} (hlo : -(p : ℤ) + 2 ≤ μ)
    (hhi : μ ≤ (p : ℤ) - 4) (hodd : μ % 2 = 1) :
    let B := DistSl2.Submodule.maxGenEigenspace (R := R) (M := M) casimir_isHom (1 : R)
    weightSpace R B μ ≃ₗ[R] weightSpace R B (μ + 2) := by
  intro B
  let e₁ : weightSpace R B μ →ₗ[R] weightSpace R B (μ + 2) :=
    { toFun := fun v => ⟨E R 1 v.1, by simpa using DistSl2Module.E_mapsTo (R := R) 1 μ v.1 v.2⟩
      map_add' := fun _ _ => Subtype.ext (map_add _ _ _)
      map_smul' := fun _ _ => Subtype.ext (map_smul _ _ _) }
  let f₁ : weightSpace R B (μ + 2) →ₗ[R] weightSpace R B μ :=
    { toFun := fun w => ⟨F R 1 w.1, by
        have hm := DistSl2Module.F_mapsTo (R := R) 1 (μ + 2) w.1 w.2
        rwa [show μ + 2 - 2 * (1 : ℕ) = μ by ring] at hm⟩
      map_add' := fun _ _ => Subtype.ext (map_add _ _ _)
      map_smul' := fun _ _ => Subtype.ext (map_smul _ _ _) }
  let c : R := 1 - ((((μ + 1) ^ 2 : ℤ) : R))
  have hc_unit : IsUnit c := by
    have hfac : c = ((-(μ : ℤ) : ℤ) : R) * (((μ + 2 : ℤ) : ℤ) : R) := by
      dsimp [c]
      push_cast
      ring
    rw [hfac]
    exact (isUnit_intCast_of_abs_lt (p := p) (by omega) (abs_lt.mpr ⟨by omega, by omega⟩)).mul
      (isUnit_intCast_of_abs_lt (p := p) (by omega) (abs_lt.mpr ⟨by omega, by omega⟩))
  have hu4 : IsUnit (4 : R) := isUnit_four_of_ne_two hp
  have hunit_of_eq : ∀ {ν : ℤ} (T : Module.End R (weightSpace R B ν)),
      (4 : R) • T = c • 1 + (casimir R (M := B) - 1).restrict (p := weightSpace R B ν)
        (fun _ hv => sub_mem (casimir_mapsTo_weightSpace ν hv) hv) → IsUnit T := by
    intro ν T hT
    have hnil := isNilpotent_casimir_sub_one_restrict (R := R) (M := M) hp hB hpar ν
    have hc1 : IsUnit (c • (1 : Module.End R (weightSpace R B ν))) := by
      rw [← Algebra.algebraMap_eq_smul_one]
      exact hc_unit.map (algebraMap R _)
    have hcomm : Commute ((casimir R (M := B) - 1).restrict (p := weightSpace R B ν)
        (fun _ hv => sub_mem (casimir_mapsTo_weightSpace ν hv) hv))
        (c • (1 : Module.End R (weightSpace R B ν))) := by
      rw [← Algebra.algebraMap_eq_smul_one]
      exact Algebra.commute_algebraMap_right _ _
    have h4T : IsUnit ((4 : R) • T) := hT ▸ hnil.isUnit_add_left_of_commute hc1 hcomm
    obtain ⟨u4, hu4'⟩ := hu4
    have hT_eq : T = u4.inv • ((4 : R) • T) := by
      rw [smul_smul, ← hu4', Units.inv_eq_val_inv, Units.inv_mul, one_smul]
    rw [hT_eq, show u4.inv • ((4 : R) • T) =
        (algebraMap R (Module.End R (weightSpace R B ν)) u4.inv) * ((4 : R) • T) from by
        rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]]
    exact ((u4⁻¹).isUnit.map (algebraMap R _)).mul h4T
  have hfe : IsUnit (f₁ ∘ₗ e₁) := hunit_of_eq (f₁ ∘ₗ e₁) <| LinearMap.ext fun v => Subtype.ext <| by
    change (4 : R) • F R 1 (E R 1 v.1) = c • v.1 + (casimir R (M := B) v.1 - v.1)
    rw [casimir_apply_of_mem v.2, ← Int.cast_smul_eq_zsmul R, ← Int.cast_smul_eq_zsmul R]
    dsimp [c]
    rw [sub_smul, one_smul, Int.cast_ofNat]
    abel
  have hef : IsUnit (e₁ ∘ₗ f₁) := hunit_of_eq (e₁ ∘ₗ f₁) <| LinearMap.ext fun w => Subtype.ext <| by
    change (4 : R) • E R 1 (F R 1 w.1) = c • w.1 + (casimir R (M := B) w.1 - w.1)
    have hEF := DistSl2Module.E_F_comm (R := R) 1 1 (μ + 2) w.1 w.2
    simp only [min_self, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.sub_zero,
      Nat.sub_self, Ring.choose_zero_right, Ring.choose_one_right, one_zsmul, F_zero_apply,
      E_zero_apply, add_sub_cancel_right] at hEF
    rw [hEF, casimir_apply_of_mem w.2, smul_add, ← Int.cast_smul_eq_zsmul R,
      ← Int.cast_smul_eq_zsmul R, ← Int.cast_smul_eq_zsmul R, smul_smul, Int.cast_ofNat]
    have hcoeff : (4 : R) * ((μ + 2 : ℤ) : R) = c + ((((μ + 2 + 1) ^ 2 : ℤ) : R)) - 1 := by
      dsimp [c]
      push_cast
      ring
    rw [hcoeff, sub_smul, add_smul, one_smul]
    abel
  refine LinearEquiv.ofBijective e₁ ⟨fun v₁ v₂ hv => ?_, fun w => ?_⟩
  · obtain ⟨ufe, hufe⟩ := hfe
    have h := congrArg ufe.inv (congrArg f₁ hv)
    have h1 : (ufe.inv * (f₁ ∘ₗ e₁)) v₁ = (ufe.inv * (f₁ ∘ₗ e₁)) v₂ := h
    rw [← hufe, Units.inv_eq_val_inv, Units.inv_mul] at h1
    simpa using h1
  · obtain ⟨uef, huef⟩ := hef
    refine ⟨f₁ (uef.inv w), ?_⟩
    have h := LinearMap.congr_fun (show (e₁ ∘ₗ f₁) * uef.inv = 1 by
      rw [← huef, Units.inv_eq_val_inv, Units.mul_inv]) w
    simpa [Module.End.mul_apply, LinearMap.comp_apply] using h

/-- Chains `casimir_principalBlock_stepEquiv` to identify every interior weight space
`(p - 2) - 2n` (`n < p - 1`) of the principal block `B` with weight space `p - 2`. -/
noncomputable def casimir_principalBlock_interiorEquiv :
    ∀ n : ℕ, n < p - 1 →
      let B := DistSl2.Submodule.maxGenEigenspace (R := R) (M := M) casimir_isHom (1 : R)
      weightSpace R B (((p - 2 : ℕ) : ℤ) - 2 * (n : ℤ)) ≃ₗ[R]
        weightSpace R B ((p - 2 : ℕ) : ℤ)
  | 0, _ =>
    LinearEquiv.ofEq _ _ (congrArg (weightSpace R _) (by simp))
  | n + 1, hn => by
    obtain ⟨hp3, hpodd⟩ := odd_prime_bounds hp
    have hstep := casimir_principalBlock_stepEquiv (R := R) (M := M) hp hB hpar
      (μ := ((p - 2 : ℕ) : ℤ) - 2 * ((n + 1 : ℕ) : ℤ)) (by omega) (by omega) (by omega)
    have hnext := casimir_principalBlock_interiorEquiv n (by omega)
    have hwt : ((p - 2 : ℕ) : ℤ) - 2 * ((n + 1 : ℕ) : ℤ) + 2 =
        ((p - 2 : ℕ) : ℤ) - 2 * (n : ℤ) := by
      push_cast
      ring
    exact hstep.trans (LinearEquiv.ofEq _ _ (congrArg (weightSpace R _) hwt) |>.trans hnext)

/-- Ring-level structural decomposition of the principal Casimir block `B = maxGenEigenspace 1`. -/
noncomputable def casimir_principalBlock_equiv :
    ↥((casimir R (M := M)).maxGenEigenspace (1 : R)) ≃ₗ[R]
      (↥(weightSpace R M (p : ℤ)) × ↥(weightSpace R M (p : ℤ))) ×
        (Fin (p - 1) → ↥(weightSpace R M ((p - 2 : ℕ) : ℤ))) := by
  let B := DistSl2.Submodule.maxGenEigenspace (R := R) (M := M) casimir_isHom (1 : R)
  obtain ⟨hp3, _⟩ := odd_prime_bounds hp
  have htop := weightSpace_top_le_principal (R := R) (M := M) hB
  let eIdx : Fin (p + 1) ≃ Fin ((p - 1) + 2) := finCongr (by omega)
  let e0 : weightSpace R B ((p : ℤ) - 2 * ((eIdx.symm 0).1 : ℤ)) ≃ₗ[R]
      weightSpace R M (p : ℤ) :=
    (LinearEquiv.ofEq _ _ (congrArg (weightSpace R B) (by simp [eIdx]))).trans
      (Submodule.weightSpaceEquivOfLe htop.1)
  let ep : weightSpace R B ((p : ℤ) - 2 * ((eIdx.symm (Fin.last ((p - 1) + 1))).1 : ℤ)) ≃ₗ[R]
      weightSpace R M (p : ℤ) :=
    (LinearEquiv.ofEq _ _ (congrArg (weightSpace R B) (by
      simp only [eIdx, finCongr_symm, finCongr_apply, Fin.val_cast, Fin.val_last]
      omega))).trans
      ((Submodule.weightSpaceEquivOfLe htop.2).trans hB.weightSpaceEquivNeg.symm)
  let eSub : weightSpace R B ((p - 2 : ℕ) : ℤ) ≃ₗ[R] weightSpace R M ((p - 2 : ℕ) : ℤ) :=
    Submodule.weightSpaceEquivOfLe (weightSpace_sub_two_le_principal hp hB hpar)
  let eInt (i : Fin (p - 1)) :
      weightSpace R B ((p : ℤ) - 2 * ((eIdx.symm i.castSucc.succ).1 : ℤ)) ≃ₗ[R]
        weightSpace R M ((p - 2 : ℕ) : ℤ) :=
    (LinearEquiv.ofEq _ _ (congrArg (weightSpace R B) (by
      simp only [eIdx, finCongr_symm, finCongr_apply, Fin.val_cast, Fin.val_succ, Fin.val_castSucc]
      omega))).trans
      ((casimir_principalBlock_interiorEquiv hp hB hpar i.1 i.2).trans eSub)
  exact ((weightEquivFinOfBoundParity (B.hasWeightBound hB) (B.hasWeightParity hpar)).trans
    ((LinearEquiv.piCongrLeft' R
      (fun j : Fin (p + 1) => weightSpace R B ((p : ℤ) - 2 * (j.1 : ℤ))) eIdx).trans
      (piFinEndpointsEquiv.trans
        ((e0.prodCongr ep).prodCongr (LinearEquiv.piCongrRight fun i => eInt i)))))

end PrincipalBlock

section FieldExhaustion

variable {K M : Type*} [Field K] [AddCommGroup M] [Module K M] [Module.Finite K M]
variable [DistSl2Module K M] {p : ℕ} [Fact p.Prime] [CharP K p]

/-- Exact `{p, p - 2}`-block dimension identity on `B = maxGenEigenspace (casimir K) 1`. -/
theorem casimir_principalBlock_finrank (hp : p ≠ 2) (hB : HasWeightBound K M p)
    (hpar : HasWeightParity K M p) :
    Module.finrank K ↥((casimir K (M := M)).maxGenEigenspace (1 : K)) =
      2 * Module.finrank K (weightSpace K M (p : ℤ)) +
        (p - 1) * Module.finrank K (weightSpace K M ((p - 2 : ℕ) : ℤ)) := by
  rw [(casimir_principalBlock_equiv hp hB hpar).finrank_eq, Module.finrank_prod,
    Module.finrank_prod, Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul, two_mul]

/-- Principal-block `{p - 1, p - 2}` layer dimension identities for `N` relative to `M`. -/
def HasPrincipalLayerFinranks {K M M' : Type*} [Field K] [AddCommGroup M] [Module K M]
    [DistSl2Module K M] [AddCommGroup M'] [Module K M'] (p : ℕ) (N : Module.End K M') : Prop :=
  Module.finrank K (Module.End.BottomLayer N (p - 1)) =
      2 * Module.finrank K (weightSpace K M (p : ℤ)) ∧
    Module.finrank K (Module.End.BottomLayer N (p - 2)) +
        2 * Module.finrank K (weightSpace K M (p : ℤ)) =
      Module.finrank K (weightSpace K M ((p - 2 : ℕ) : ℤ))

/-- Single layer-exhaustion vanishing (and automatic `N ^ p = 0`) theorem on the principal Casimir
block `B`: applies to any `N : Module.End K ↥B`, without assuming `N ^ p = 0`. -/
theorem casimir_principalBlock_subsingleton_bottomLayer (hp : p ≠ 2) (hB : HasWeightBound K M p)
    (hpar : HasWeightParity K M p)
    (N : Module.End K ↥((casimir K (M := M)).maxGenEigenspace (1 : K)))
    (hfin : HasPrincipalLayerFinranks (M := M) p N) :
    (∀ k ∉ ({p - 2, p - 1} : Finset ℕ), Subsingleton (Module.End.BottomLayer N k)) ∧
      N ^ p = 0 := by
  obtain ⟨hp3, _⟩ := odd_prime_bounds hp
  have heq : ∑ k ∈ ({p - 2, p - 1} : Finset ℕ),
      (k + 1) * Module.finrank K (Module.End.BottomLayer N k) =
      Module.finrank K ↥((casimir K (M := M)).maxGenEigenspace (1 : K)) := by
    rw [Finset.sum_pair (by omega : p - 2 ≠ p - 1),
      casimir_principalBlock_finrank hp hB hpar, ← hfin.2, hfin.1]
    set a := Module.finrank K (Module.End.BottomLayer N (p - 2))
    set b := Module.finrank K (weightSpace K M (p : ℤ))
    zify [show 2 ≤ p by omega, show 1 ≤ p by omega]
    ring
  have hres := Module.End.subsingleton_and_pow_eq_zero_of_sum_mul_finrank_eq N heq
  refine ⟨hres.1, hres.2 p fun k hk => ?_⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl
  · omega
  · omega

end FieldExhaustion

section TopBottomLayerRetract

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M] [DistSl2Module R M]

/-- Over any `[Ring R]`, `(F R 1) ^ m = m! • F R m` on any `DistSl2Module R M`. -/
theorem F_one_pow (m : ℕ) : (F R (M := M) 1) ^ m = (m.factorial : ℕ) • F R (M := M) m := by
  refine LinearMap.ext fun x => (DualOp.equiv R M).injective ?_
  have hcomm : (DualOp.equiv R M).toLinearMap ∘ₗ F R (M := M) 1 =
      E R (M := DualOp M) 1 ∘ₗ (DualOp.equiv R M).toLinearMap := rfl
  have h1 := LinearMap.congr_fun (Module.End.comp_pow_eq_pow_comp hcomm m) x
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, E_one_pow,
    LinearMap.smul_apply] at h1
  rw [LinearMap.smul_apply, map_nsmul]
  exact h1

/-- For any `DistSl2Module` with `HasWeightBound R M a`, `unipNilp R ^ (a + 1) = 0` and
`unipNilp R ^ a = a! • F R a`. -/
theorem HasWeightBound.unipNilp_pow_eq_factorial_smul_F {a : ℕ} (hB : HasWeightBound R M a) :
    unipNilp R (M := M) ^ (a + 1) = 0 ∧
      unipNilp R (M := M) ^ a = (a.factorial : ℕ) • F R (M := M) a := by
  have hlow : ∀ k : ℕ, ∀ μ : ℤ, ∀ v ∈ weightSpace R M μ,
      ((unipNilp R (M := M) ^ k) v - ((F R 1) ^ k) v) ∈
        ⨆ (ν : ℤ) (_ : ν < μ - 2 * (k : ℤ)), weightSpace R M ν := fun k => by
    induction k with
    | zero => intro _ _ _; simp
    | succ k ih =>
      intro μ v hv
      set rem := (unipNilp R (M := M) ^ k) v - ((F R 1) ^ k) v
      have hdecomp : (unipNilp R (M := M) ^ (k + 1)) v - ((F R 1) ^ (k + 1)) v =
          unipNilp R rem + (unipNilp R (((F R 1) ^ k) v) - F R 1 (((F R 1) ^ k) v)) := by
        rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply]
        simp [rem, map_sub]
      rw [hdecomp]
      refine add_mem ?_ ?_
      · have hle : (⨆ (ν : ℤ) (_ : ν < μ - 2 * (k : ℤ)), weightSpace R M ν) ≤
            (⨆ (ν : ℤ) (_ : ν < μ - 2 * ((k + 1 : ℕ) : ℤ)), weightSpace R M ν).comap
              (unipNilp R (M := M)) :=
          iSup₂_le fun ν hν x hx => by
            rw [_root_.Submodule.mem_comap, hB.unipNilp_eq_sum, LinearMap.sum_apply]
            exact _root_.Submodule.sum_mem _ fun r _ =>
              _root_.Submodule.mem_iSup_of_mem (ν - 2 * ((r + 1 : ℕ) : ℤ))
                (_root_.Submodule.mem_iSup_of_mem (by omega)
                  (DistSl2Module.F_mapsTo (r + 1) ν x hx))
        exact hle (ih μ v hv)
      · have hFk : ((F R 1) ^ k) v ∈ weightSpace R M (μ - 2 * (k : ℤ)) := by
          rw [F_one_pow k, LinearMap.smul_apply]
          exact nsmul_mem (DistSl2Module.F_mapsTo k μ v hv) _
        rw [hB.unipNilp_eq_sum, LinearMap.sum_apply]
        cases a with
        | zero =>
          have hF1 : F R 1 (((F R 1) ^ k) v) = 0 := by rw [hB.F_eq_zero Nat.one_pos]; rfl
          simp [hF1]
        | succ a' =>
          rw [Finset.sum_range_succ', add_sub_cancel_right]
          exact _root_.Submodule.sum_mem _ fun r _ =>
            _root_.Submodule.mem_iSup_of_mem (μ - 2 * (k : ℤ) - 2 * ((r + 2 : ℕ) : ℤ))
              (_root_.Submodule.mem_iSup_of_mem (by omega)
                (DistSl2Module.F_mapsTo (r + 2) _ _ hFk))
  have hbot : ∀ {m : ℤ}, m ≤ -(a : ℤ) →
      (⨆ (ν : ℤ) (_ : ν < m), weightSpace R M ν) = ⊥ := fun hm =>
    eq_bot_iff.mpr <| iSup₂_le fun ν hν => (hB ν (lt_abs.mpr (Or.inr (by omega)))).le
  have htop : unipNilp R (M := M) ^ a = (a.factorial : ℕ) • F R (M := M) a :=
    linearMap_ext_of_weightSpace fun μ v hv => by
      by_cases hgt : (a : ℤ) < |μ|
      · simp [hB.eq_zero_of_mem hv hgt]
      · have hmem := hlow a μ v hv
        rw [hbot (by have := abs_le.mp (not_lt.mp hgt); omega), _root_.Submodule.mem_bot,
          sub_eq_zero] at hmem
        simpa [F_one_pow a] using hmem
  refine ⟨?_, htop⟩
  rw [pow_succ', htop, mul_smul_comm]
  refine smul_eq_zero_of_right _ (linearMap_ext_of_weightSpace fun μ v hv => ?_)
  by_cases hgt : (a : ℤ) < |μ|
  · simp [hB.eq_zero_of_mem hv hgt]
  · rw [Module.End.mul_apply, LinearMap.zero_apply, hB.unipNilp_eq_sum, LinearMap.sum_apply]
    refine Finset.sum_eq_zero fun r _ => hB.eq_zero_of_mem
      (DistSl2Module.F_mapsTo (r + 1) _ _ (DistSl2Module.F_mapsTo a μ v hv))
      (lt_abs.mpr (Or.inr (by have := abs_le.mp (not_lt.mp hgt); omega)))

/-- Under `HasWeightBound R M a` with `IsUnit (a! : R)`, `range (unipNilp R ^ a)` equals
`weightSpace R M (-a)`. -/
theorem HasWeightBound.range_unipNilp_pow {a : ℕ} (hB : HasWeightBound R M a)
    (ha : IsUnit ((a.factorial : ℕ) : R)) :
    LinearMap.range (unipNilp R (M := M) ^ a) = weightSpace R M (-(a : ℤ)) := by
  classical
  have htop := hB.unipNilp_pow_eq_factorial_smul_F.2
  refine le_antisymm ?_ fun v hv => ?_
  · rintro _ ⟨x, rfl⟩
    rw [htop, LinearMap.smul_apply, ← sum_support_weightProj (R := R) x, map_sum]
    refine nsmul_mem (_root_.Submodule.sum_mem _ fun μ _ => ?_) _
    rcases eq_or_ne μ (a : ℤ) with rfl | hne
    · simpa [two_mul] using DistSl2Module.F_mapsTo a (a : ℤ) _ (weightProj_mem (a : ℤ) x)
    · by_cases hlt : μ < (a : ℤ)
      · rw [hB.eq_zero_of_mem (DistSl2Module.F_mapsTo a μ _ (weightProj_mem μ x))
          (lt_abs.mpr (Or.inr (by omega)))]
        exact zero_mem _
      · rw [hB.eq_zero_of_mem (weightProj_mem μ x) (lt_abs.mpr (Or.inl (by omega))), map_zero]
        exact zero_mem _
  · obtain ⟨w, hw⟩ := hB.weightSpaceEquivNeg.surjective ⟨v, hv⟩
    refine ⟨(↑ha.unit⁻¹ : R) • w.1, ?_⟩
    rw [htop, LinearMap.smul_apply, map_smul, ← Nat.cast_smul_eq_nsmul R, smul_smul,
      ha.mul_val_inv, one_smul]
    exact congrArg Subtype.val hw

/-- Under `HasWeightBound R M a` with `IsUnit (a! : R)`, `BottomLayer (unipNilp R) a` naturally
retracts into `(M, T)` for every `DistSl2.IsHom R T`. -/
noncomputable def HasWeightBound.bottomLayerRetract {a : ℕ} (hB : HasWeightBound R M a)
    (ha : IsUnit ((a.factorial : ℕ) : R)) {T : Module.End R M} (hT : IsHom R T) :
    Module.End.SemilinearRetract (σ := RingHom.id R) (σ' := RingHom.id R)
      (Module.End.BottomLayer.map (hT.map_unipNilp hB hB) a) T := by
  let eBot := (Module.End.BottomLayer.equivRangeOfPowEqZero _
    hB.unipNilp_pow_eq_factorial_smul_F.1).trans
    (LinearEquiv.ofEq _ _ (hB.range_unipNilp_pow ha))
  let hret := hT.weightSpaceRetract (-(a : ℤ))
  have hEq : ∀ y : Module.End.BottomLayer (unipNilp R (M := M)) a,
      (eBot (Module.End.BottomLayer.map (hT.map_unipNilp hB hB) a y) : M) = T (eBot y).1 :=
    fun y => _root_.Submodule.Quotient.induction_on _ y fun _ => rfl
  exact
    { i := hret.i ∘ₗ eBot.toLinearMap
      r := eBot.symm.toLinearMap ∘ₗ hret.r
      intertwine_i := LinearMap.ext fun z => by simpa [hret, IsHom.weightSpaceRetract] using hEq z
      intertwine_r := LinearMap.ext fun x => eBot.injective <| by
        have hr := LinearMap.congr_fun hret.intertwine_r x
        simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply]
          at hr ⊢
        exact Subtype.ext (by simpa [hEq] using congrArg Subtype.val hr)
      retract := LinearMap.ext fun z => by
        simpa [LinearMap.comp_apply] using
          congrArg eBot.symm (LinearMap.congr_fun hret.retract (eBot z)) }

end TopBottomLayerRetract

end DistSl2
