/-
Copyright (c) 2026 Spin-Jordan Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ForMathlib.LinearAlgebra.End.DualLayer
import ForMathlib.LinearAlgebra.ExteriorAlgebra.WedgeDuality
import Mathlib.LinearAlgebra.CliffordAlgebra.Star
import Mathlib.LinearAlgebra.ExteriorPower.WedgePairing
import TauCeti.LinearAlgebra.ExteriorAlgebra.Contraction

/-!
# Ring-Level Exterior Poincaré Duality, Contraction Kernel, and Chevalley Form

Generalizes exterior wedge duality from `(n - 1, 1)` to arbitrary complementary degrees
`k + l = Module.finrank R M`, and provides project-independent exterior/Clifford algebra tools:
* `exteriorPower.wedgePairing_map`, `exteriorPower.poincareDualEquiv`,
  `exteriorPower.poincareDualEquiv_natural`, and `exteriorPower.finrank_bottomLayer_poincareDual`.
* `ExteriorAlgebra.map_contractLeft` and
  `ExteriorAlgebra.mem_range_algebraMap_of_contractLeft_eq_zero` over arbitrary
  `[CommRing R] [Module.Projective R W]`.
* `ExteriorAlgebra.isNilpotent_map_sub_one` over `[CommRing R] [Module.Finite R W]` and
  `ExteriorAlgebra.smul_one_eq_zero_iff` over arbitrary `[CommRing R] [Module R W]`.
* `CliffordAlgebra.chevalleyAnti` and the basis-free `\u22c0[R]^n W`-valued
  `ExteriorAlgebra.chevalleyForm` with wedge, involution, and contraction adjointness under
  `[Subsingleton ↥(⋀[R]^(n + 1) W)]`.
-/

open LinearMap Module Module.End

namespace exteriorPower

section RingPoincare

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [Module.Free R M] [Module.Finite R M]

/-- Functorial `det`-scaling law for `exteriorPower.wedgePairing` on any `f : Module.End R M`
and complementary degrees `k + l = Module.finrank R M`. -/
theorem wedgePairing_map {k l : ℕ} (vol : ↥(⋀[R]^(Module.finrank R M) M) ≃ₗ[R] R)
    (hkl : k + l = Module.finrank R M) (f : Module.End R M)
    (x : ↥(⋀[R]^k M)) (y : ↥(⋀[R]^l M)) :
    wedgePairing vol hkl (map k f x) (map l f y) =
      LinearMap.det f * wedgePairing vol hkl x y := by
  have hcast : ∀ {a b : ℕ} (h : a = b) (φ : ↥(⋀[R]^b M) →ₗ[R] R) (u : ↥(⋀[R]^a M)),
      (h ▸ φ) u = φ ⟨u.1, h ▸ u.2⟩ := by
    rintro a _ rfl φ u
    rfl
  simp only [wedgePairing, LinearMap.compr₂_apply, hcast hkl vol.toLinearMap,
    LinearEquiv.coe_toLinearMap]
  let z : ↥(⋀[R]^(Module.finrank R M) M) := ⟨(wedge R M k l x y).1, hkl ▸ (wedge R M k l x y).2⟩
  have hmap : (⟨(wedge R M k l (map k f x) (map l f y)).1,
      hkl ▸ (wedge R M k l (map k f x) (map l f y)).2⟩ : ↥(⋀[R]^(Module.finrank R M) M)) =
      map (Module.finrank R M) f z := Subtype.ext <| by
    rw [← ExteriorAlgebra.mapDeg_eq_exteriorPower_map,
      ← ExteriorAlgebra.mapDeg_eq_exteriorPower_map,
      ← ExteriorAlgebra.mapDeg_eq_exteriorPower_map]
    change ExteriorAlgebra.map f x.1 * ExteriorAlgebra.map f y.1 =
      ExteriorAlgebra.map f (x.1 * y.1)
    exact (map_mul (ExteriorAlgebra.map f) x.1 y.1).symm
  rw [hmap, map_top_eq_det_smul f, LinearMap.smul_apply, LinearMap.id_apply, map_smul,
    smul_eq_mul]

/-- Ring-level Poincaré duality `⋀[R]^k M ≃ₗ[R] Module.Dual R (⋀[R]^l M)` for arbitrary
`[CommRing R] [Module.Free R M] [Module.Finite R M]` and `k + l = Module.finrank R M`. -/
noncomputable def poincareDualEquiv {k l : ℕ}
    (vol : ↥(⋀[R]^(Module.finrank R M) M) ≃ₗ[R] R) (hkl : k + l = Module.finrank R M) :
    ↥(⋀[R]^k M) ≃ₗ[R] Module.Dual R ↥(⋀[R]^l M) :=
  LinearEquiv.ofBijective (wedgePairing vol hkl) <| by
    rcases subsingleton_or_nontrivial R with _ | _
    · have := Module.subsingleton R ↥(⋀[R]^k M)
      have := Module.subsingleton R (Module.Dual R ↥(⋀[R]^l M))
      exact ⟨fun _ _ _ => Subsingleton.elim _ _, fun _ => ⟨0, Subsingleton.elim _ _⟩⟩
    · have : StrongRankCondition R := commRing_strongRankCondition R
      exact (instIsPerfPairWedgePairing vol hkl).bijective_left

/-- Determinant-twisted naturality of `poincareDualEquiv` for any automorphism `g : M ≃ₗ[R] M`. -/
theorem poincareDualEquiv_natural {k l : ℕ}
    (vol : ↥(⋀[R]^(Module.finrank R M) M) ≃ₗ[R] R) (hkl : k + l = Module.finrank R M)
    (g : M ≃ₗ[R] M) :
    (poincareDualEquiv vol hkl).toLinearMap ∘ₗ map k g.toLinearMap =
      (LinearMap.det g.toLinearMap • (map l g.symm.toLinearMap).dualMap) ∘ₗ
        (poincareDualEquiv vol hkl).toLinearMap :=
  LinearMap.ext fun x => LinearMap.ext fun y => by
    have hgy : map l g.toLinearMap (map l g.symm.toLinearMap y) = y := by
      rw [← LinearMap.comp_apply, ← map_comp, g.comp_symm, map_id, LinearMap.id_apply]
    have hw := wedgePairing_map vol hkl g.toLinearMap x (map l g.symm.toLinearMap y)
    rw [hgy] at hw
    simpa [poincareDualEquiv, LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.dualMap_apply,
      smul_eq_mul] using hw

end RingPoincare

section FieldPoincare

/-- Exact field-level `BottomLayer` Poincaré duality over an arbitrary `[Field K]` (no `[CharP]`
or `[Fact p.Prime]` hypotheses) whenever `LinearMap.det g.toLinearMap = 1`. -/
theorem finrank_bottomLayer_poincareDual {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [Module.Finite K V] {k l : ℕ} (hkl : k + l = Module.finrank K V)
    (g : V ≃ₗ[K] V) (hdet : LinearMap.det g.toLinearMap = 1) (c : ℕ) :
    Module.finrank K (BottomLayer (map k g.toLinearMap - 1) c) =
      Module.finrank K (BottomLayer (map l g.toLinearMap - 1) c) := by
  let vol : ↥(⋀[K]^(Module.finrank K V) V) ≃ₗ[K] K :=
    topBasisEquiv (Module.finBasis K V) (Fintype.card_fin _)
  rw [← mapEquiv_toLinearMap k g, ← mapEquiv_toLinearMap l g]
  exact finrank_bottomLayer_of_invariant_pairing
    (instIsPerfPairWedgePairing vol hkl).nondegenerate (mapEquiv k g) (mapEquiv l g)
    (fun x y => by
      change wedgePairing vol hkl ((mapEquiv k g).toLinearMap x) ((mapEquiv l g).toLinearMap y) = _
      rw [mapEquiv_toLinearMap, mapEquiv_toLinearMap, wedgePairing_map, hdet, one_mul]) c

end FieldPoincare

section JordanLayers

/-- All-`c`, ring-level `BottomLayer` dimension of `⋀^a(J_c)` for `a ≤ 1 ∨ c ≤ a` over any
`[CommRing R] [StrongRankCondition R]`.
(Boundary notes: at `c = 0`, only `(a, k) = (0, 0)` is `1`-dimensional; at `c = 1`, `(0, 0)` and
`(1, 0)` are `1`-dimensional; for `c = 2`, `hdeg` holds for all `a : ℕ`.) -/
theorem finrank_bottomLayer_jordan {R : Type u} [CommRing R] [StrongRankCondition R]
    {c a k : ℕ} (hdeg : a ≤ 1 ∨ c ≤ a) :
    Module.finrank R (BottomLayer (map a (JordanBlock.unip R c) - 1) k) =
      if (a = 0 ∨ a = c) ∧ k = 0 then 1
      else if a = 1 ∧ 1 ≤ c ∧ k = c - 1 then 1
      else 0 := by
  have hzero : ∀ {M : Type u} [AddCommGroup M] [Module R M] (e : M ≃ₗ[R] R),
      Module.finrank R (BottomLayer (0 : Module.End R M) k) = if k = 0 then 1 else 0 := by
    intro M _ _ e
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · rw [(BottomLayer.zeroZeroEquiv.trans e).finrank_eq, Module.finrank_self]
      simp
    · have := BottomLayer.subsingleton_zero (R := R) (M := M) hk
      rw [Module.finrank_zero_of_subsingleton]
      simp [Nat.ne_of_gt hk]
  by_cases ha0 : a = 0
  · subst ha0
    have hmap : map 0 (JordanBlock.unip R c) - 1 = 0 :=
      sub_eq_zero.mpr (LinearMap.ext fun x => (zeroEquiv R _).injective
        (LinearMap.congr_fun (zeroEquiv_naturality (JordanBlock.unip R c)) x))
    rw [hmap, hzero (zeroEquiv R _)]
    simp
  · by_cases ha1 : a = 1
    · subst ha1
      have h1 : (oneEquiv R (Fin c → R)).toLinearMap ∘ₗ (map 1 (JordanBlock.unip R c) - 1) =
          JordanBlock.shift R c ∘ₗ (oneEquiv R (Fin c → R)).toLinearMap := by
        simpa [JordanBlock.unip] using
          intertwine_sub_one_iff.mpr (oneEquiv_naturality (JordanBlock.unip R c))
      rw [(BottomLayer.equiv (oneEquiv R _) h1 k).finrank_eq]
      by_cases hck : 1 ≤ c ∧ k = c - 1
      · rw [hck.2, (JordanBlock.bottomLayerEquiv R hck.1).finrank_eq, Module.finrank_self]
        split_ifs with h' h'' <;> omega
      · have := JordanBlock.subsingleton_bottomLayer R (d := c) (k := k) (by omega)
        have hnc : ¬(1 = c ∧ k = 0) := fun h => hck ⟨by omega, by omega⟩
        rw [Module.finrank_zero_of_subsingleton]
        simp [hck, hnc]
    · by_cases hac : a = c
      · subst hac
        have htop : map a (JordanBlock.unip R a) - 1 = 0 := by
          have hdim : Module.finrank R (Fin a → R) = a := Module.finrank_fin_fun R
          have hdet := map_top_eq_det_smul (JordanBlock.unip R a)
          rw [hdim, JordanBlock.det_unip, one_smul] at hdet
          rw [hdet, ← Module.End.one_eq_id, sub_self]
        rw [htop, hzero (topBasisEquiv (Pi.basisFun R (Fin a)) (Fintype.card_fin a))]
        simp [ha1]
      · have : Subsingleton ↥(⋀[R]^a (Fin c → R)) :=
          subsingleton_of_finrank_lt (by rw [Module.finrank_fin_fun]; omega)
        rw [Module.finrank_zero_of_subsingleton]
        simp [ha0, ha1, hac]

end JordanLayers

/-- If `⋀[R]^(n + 1) W` is subsingleton, then every higher exterior power `⋀[R]^k W` (`n < k`)
is also subsingleton. -/
theorem subsingleton_of_lt {R W : Type*} [CommRing R] [AddCommGroup W] [Module R W]
    {n k : ℕ} [Subsingleton ↥(⋀[R]^(n + 1) W)] (hk : n < k) :
    Subsingleton ↥(⋀[R]^k W) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hk)
  have hbot : (⋀[R]^(n + 1) W) = ⊥ :=
    eq_bot_iff.mpr fun x hx =>
      congrArg Subtype.val (Subsingleton.elim (⟨x, hx⟩ : ⋀[R]^(n + 1) W) 0)
  have hkbot : (⋀[R]^(n + 1 + d) W) = ⊥ := by
    rw [ExteriorAlgebra.exteriorPower_eq_pow_one, pow_add,
      ← ExteriorAlgebra.exteriorPower_eq_pow_one, hbot, Submodule.bot_mul]
  exact ⟨fun a b => Subtype.ext <|
    ((Submodule.mem_bot R).mp (hkbot ▸ a.2)).trans ((Submodule.mem_bot R).mp (hkbot ▸ b.2)).symm⟩

end exteriorPower

section CliffordChevalley

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V] (Q : QuadraticForm R V)

/-- Parity-unified Chevalley anti-automorphism on `CliffordAlgebra Q`: `reverse` for even `n`,
`reverse ∘ involute` for odd `n`, sending `ι Q v ↦ (-1)^n • ι Q v`. -/
noncomputable def CliffordAlgebra.chevalleyAnti (n : ℕ) :
    CliffordAlgebra Q →ₗ[R] CliffordAlgebra Q :=
  if n % 2 = 0 then CliffordAlgebra.reverse
  else CliffordAlgebra.reverse ∘ₗ CliffordAlgebra.involute.toLinearMap

@[simp] theorem CliffordAlgebra.chevalleyAnti_one (n : ℕ) :
    CliffordAlgebra.chevalleyAnti Q n 1 = 1 := by
  unfold CliffordAlgebra.chevalleyAnti; split_ifs <;> simp

theorem CliffordAlgebra.chevalleyAnti_ι (n : ℕ) (v : V) :
    CliffordAlgebra.chevalleyAnti Q n (CliffordAlgebra.ι Q v) =
      (-1 : R) ^ n • CliffordAlgebra.ι Q v := by
  unfold CliffordAlgebra.chevalleyAnti
  split_ifs with h
  · rw [CliffordAlgebra.reverse_ι, (Nat.even_iff.mpr h).neg_one_pow, one_smul]
  · rw [LinearMap.comp_apply, AlgHom.toLinearMap_apply, CliffordAlgebra.involute_ι, map_neg,
      CliffordAlgebra.reverse_ι, (Nat.odd_iff.mpr (by omega)).neg_one_pow, neg_one_smul]

theorem CliffordAlgebra.chevalleyAnti_mul (n : ℕ) (a b : CliffordAlgebra Q) :
    CliffordAlgebra.chevalleyAnti Q n (a * b) =
      CliffordAlgebra.chevalleyAnti Q n b * CliffordAlgebra.chevalleyAnti Q n a := by
  unfold CliffordAlgebra.chevalleyAnti; split_ifs <;> simp [CliffordAlgebra.reverse.map_mul]

theorem CliffordAlgebra.chevalleyAnti_involute (n : ℕ) (a : CliffordAlgebra Q) :
    CliffordAlgebra.chevalleyAnti Q n (CliffordAlgebra.involute a) =
      CliffordAlgebra.involute (CliffordAlgebra.chevalleyAnti Q n a) := by
  unfold CliffordAlgebra.chevalleyAnti
  split_ifs
  · exact CliffordAlgebra.reverse_involute a
  · simp [CliffordAlgebra.reverse_involute]

theorem CliffordAlgebra.chevalleyAnti_eq_star_of_involute_eq {a : CliffordAlgebra Q}
    (ha : CliffordAlgebra.involute a = a) (n : ℕ) :
    CliffordAlgebra.chevalleyAnti Q n a = star a := by
  unfold CliffordAlgebra.chevalleyAnti
  rw [CliffordAlgebra.star_def, ha]
  split_ifs <;> simp [ha]

end CliffordChevalley

namespace ExteriorAlgebra

section ContractionAndNilpotency

variable {R W W₁ W₂ : Type*} [CommRing R] [AddCommGroup W] [Module R W]
  [AddCommGroup W₁] [Module R W₁] [AddCommGroup W₂] [Module R W₂]

/-- Naturality of `CliffordAlgebra.contractLeft` with respect to `ExteriorAlgebra.map`. -/
theorem map_contractLeft (f : W₁ →ₗ[R] W₂) (ψ : Module.Dual R W₂) (x : ExteriorAlgebra R W₁) :
    ExteriorAlgebra.map f (CliffordAlgebra.contractLeft (ψ ∘ₗ f) x) =
      CliffordAlgebra.contractLeft ψ (ExteriorAlgebra.map f x) := by
  induction x using CliffordAlgebra.left_induction with
  | algebraMap r => simp [CliffordAlgebra.contractLeft_algebraMap]
  | add a b ha hb => simp [map_add, ha, hb]
  | ι_mul a w ha =>
    rw [CliffordAlgebra.contractLeft_ι_mul, map_sub, map_smul, map_mul, map_mul]
    have hι : ExteriorAlgebra.map f (CliffordAlgebra.ι (0 : QuadraticForm R W₁) w) =
        CliffordAlgebra.ι (0 : QuadraticForm R W₂) (f w) := by simp [ExteriorAlgebra.map]; rfl
    rw [hι, CliffordAlgebra.contractLeft_ι_mul, LinearMap.comp_apply, ha]

/-- Over an arbitrary `[CommRing R]` and `[Module.Projective R W]`, an element of
`ExteriorAlgebra R W` killed by all left contractions `CliffordAlgebra.contractLeft φ` lies in
the scalar subring `Set.range (algebraMap R _)`. -/
theorem mem_range_algebraMap_of_contractLeft_eq_zero [Module.Projective R W]
    {x : ExteriorAlgebra R W}
    (hx : ∀ φ : Module.Dual R W, CliffordAlgebra.contractLeft φ x = 0) :
    x ∈ Set.range (algebraMap R (ExteriorAlgebra R W)) := by
  classical
  let π : (W →₀ R) →ₗ[R] W := Finsupp.linearCombination R id
  obtain ⟨s, hs⟩ := Module.Projective.out (R := R) (P := W)
  let y : ExteriorAlgebra R (W →₀ R) := ExteriorAlgebra.map s x
  have hy : ∀ ψ : Module.Dual R (W →₀ R), CliffordAlgebra.contractLeft ψ y = 0 := fun ψ => by
    rw [← map_contractLeft s ψ x, hx (ψ ∘ₗ s), map_zero]
  let _ : LinearOrder W := linearOrderOfSTO WellOrderingRel
  let b : Module.Basis W R (W →₀ R) := Finsupp.basisSingleOne
  have hrepr : ∀ t : Finset W, t.Nonempty → b.ExteriorAlgebra.repr y t = 0 := fun t ⟨i, hit⟩ => by
    let T : Module.End R (ExteriorAlgebra R (W →₀ R)) :=
      Algebra.lmul R (ExteriorAlgebra R (W →₀ R)) (ExteriorAlgebra.ι R (b i)) ∘ₗ
        CliffordAlgebra.contractLeft (b.coord i)
    have hTy : T y = 0 := by simp [T, hy (b.coord i)]
    have hcoord : b.ExteriorAlgebra.repr (T y) t = b.ExteriorAlgebra.repr y t := by
      conv_lhs => rw [← b.ExteriorAlgebra.linearCombination_repr y, Finsupp.linearCombination_apply]
      rw [Finsupp.sum, map_sum, map_sum]
      simp only [map_smul, Finsupp.coe_finsetSum, Finsupp.coe_smul, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul]
      have hterm : ∀ u : Finset W,
          b.ExteriorAlgebra.repr y u * b.ExteriorAlgebra.repr (T (b.ExteriorAlgebra u)) t =
            if u = t then b.ExteriorAlgebra.repr y u else 0 := fun u => by
        have h1 : T (b.ExteriorAlgebra u) = if i ∈ u then b.ExteriorAlgebra u else 0 :=
          TauCeti.ExteriorAlgebra.ι_mul_contractLeft_coord_basis b i u
        rw [h1]
        by_cases hut : u = t
        · subst hut
          simp [hit, Module.Basis.repr_self]
        · by_cases hiu : i ∈ u
          · simp [hiu, hut, Module.Basis.repr_self, Ne.symm hut]
          · simp [hiu, hut]
      simp_rw [hterm, Finset.sum_ite_eq', Finsupp.mem_support_iff, ite_not]
      split_ifs with h0 <;> simp [h0]
    rw [← hcoord, hTy, map_zero, Finsupp.zero_apply]
  have hy_eq : y = algebraMap R _ (b.ExteriorAlgebra.repr y ∅) := by
    have hsingle : b.ExteriorAlgebra.repr y = Finsupp.single ∅ (b.ExteriorAlgebra.repr y ∅) := by
      ext t
      rcases t.eq_empty_or_nonempty with rfl | ht
      · simp
      · simp [hrepr t ht, ht.ne_empty.symm]
    have h0 : b.ExteriorAlgebra ∅ = 1 := by
      rw [ExteriorAlgebra.basis_apply_ofCard b Finset.card_empty, ExteriorAlgebra.ιMulti_family,
        ExteriorAlgebra.ιMulti_zero_apply]
    exact b.ExteriorAlgebra.repr.injective <| by
      conv_lhs => rw [hsingle]
      rw [Algebra.algebraMap_eq_smul_one, ← h0, map_smul, Module.Basis.repr_self,
        Finsupp.smul_single, smul_eq_mul, mul_one]
  refine ⟨b.ExteriorAlgebra.repr y ∅, ?_⟩
  have hcomp : (ExteriorAlgebra.map π).comp (ExteriorAlgebra.map s) = AlgHom.id R _ :=
    ExteriorAlgebra.hom_ext <| LinearMap.ext fun w => by
      simp only [AlgHom.comp_apply, AlgHom.id_apply, AlgHom.toLinearMap_apply, LinearMap.comp_apply]
      change ExteriorAlgebra.map π (ExteriorAlgebra.map s (ExteriorAlgebra.ι R w)) = _
      simp only [map_apply_ι, ι_inj]
      exact hs w
  have hx_eq : ExteriorAlgebra.map π y = x := AlgHom.congr_fun hcomp x
  rw [hy_eq, AlgHom.commutes] at hx_eq
  exact hx_eq

/-- Over an arbitrary `[CommRing R]` and `[Module.Finite R W]` (no `[Module.Free R W]`),
`ExteriorAlgebra.map g - 1` is nilpotent whenever `g - 1` is nilpotent. -/
theorem isNilpotent_map_sub_one [Module.Finite R W]
    {g : Module.End R W} (hg : IsNilpotent (g - 1)) :
    IsNilpotent ((ExteriorAlgebra.map g).toLinearMap - 1) := by
  classical
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := R) (M := W)
  choose n hn using fun a : ℕ => hg.exteriorPower_map_sub_one a
  let N : ℕ := (Finset.range (s.card + 1)).sup n
  refine ⟨N, LinearMap.ext fun x => ?_⟩
  rw [LinearMap.zero_apply, ← GradedAlgebra.sum_projSub (fun a => ⋀[R]^a W) x, map_sum]
  refine Finset.sum_eq_zero fun a _ => ?_
  have hint : (⋀[R]^a W).subtype ∘ₗ (exteriorPower.map a g - 1) =
      ((ExteriorAlgebra.map g).toLinearMap - 1) ∘ₗ (⋀[R]^a W).subtype :=
    intertwine_sub_one_iff.mpr <| LinearMap.ext fun z => exteriorPower.coe_map g z
  have hpow := LinearMap.congr_fun (comp_pow_eq_pow_comp hint N)
    (GradedAlgebra.projSub (fun k => ⋀[R]^k W) a x)
  simp only [LinearMap.comp_apply, Submodule.coe_subtype] at hpow
  rw [← hpow]
  by_cases ha : a ≤ s.card
  · have hle : n a ≤ N := Finset.le_sup (f := n) (Finset.mem_range.mpr (Nat.lt_succ_of_le ha))
    rw [pow_eq_zero_of_le hle (hn a), LinearMap.zero_apply, Submodule.coe_zero]
  · have : Subsingleton ↥(⋀[R]^a W) :=
      exteriorPower.subsingleton_of_span_eq_top (fun i : s => (i : W))
        (by simpa [Subtype.range_coe_subtype] using hs) (by simp; omega)
    rw [Subsingleton.elim (((exteriorPower.map a g - 1) ^ N) _) 0, Submodule.coe_zero]

/-- Unconditional torsion-freeness of `1 : ExteriorAlgebra R W` over arbitrary `[CommRing R]`
and `[Module R W]`, via the augmentation map `ExteriorAlgebra.lift R ⟨0, _⟩`. -/
theorem smul_one_eq_zero_iff {r : R} :
    r • (1 : ExteriorAlgebra R W) = 0 ↔ r = 0 := by
  refine ⟨fun h => ?_, by rintro rfl; simp⟩
  have haug := congrArg (ExteriorAlgebra.lift R ⟨(0 : W →ₗ[R] R), fun _ => by simp⟩) h
  simpa using haug

end ContractionAndNilpotency

section ChevalleyForm

variable {R W : Type*} [CommRing R] [AddCommGroup W] [Module R W]

/-- Left contraction lowers exterior degree by `1`. -/
theorem contractLeft_mem_exteriorPower (φ : Module.Dual R W) :
    ∀ {k : ℕ} {x : ExteriorAlgebra R W}, x ∈ ⋀[R]^k W →
      CliffordAlgebra.contractLeft φ x ∈ ⋀[R]^(k - 1) W := by
  intro k x hx
  refine Submodule.pow_induction_on_left' (⋀[R]^1 W)
    (C := fun d w _ => CliffordAlgebra.contractLeft φ w ∈ ⋀[R]^(d - 1) W)
    (fun r => by rw [CliffordAlgebra.contractLeft_algebraMap]; exact zero_mem _)
    (fun _ _ _ _ _ ha hb => by rw [map_add]; exact add_mem ha hb)
    (fun w hw d u hu ih => ?_) (exteriorPower_eq_pow_one R W k ▸ hx)
  obtain ⟨m, rfl⟩ := exists_ι_of_mem_exteriorPower_one R hw
  rw [CliffordAlgebra.contractLeft_ι_mul, Nat.succ_sub_one]
  have hu' : u ∈ ⋀[R]^d W := by rwa [exteriorPower_eq_pow_one R W d]
  refine sub_mem (Submodule.smul_mem _ _ hu') ?_
  cases d with
  | zero =>
    obtain ⟨r, rfl⟩ : ∃ r : R, algebraMap R (ExteriorAlgebra R W) r = u := by
      simpa [Submodule.one_eq_range] using hu
    rw [CliffordAlgebra.contractLeft_algebraMap, mul_zero]
    exact zero_mem _
  | succ m' =>
    rw [Nat.succ_sub_one] at ih
    simpa [add_comm] using SetLike.mul_mem_graded (A := fun i => ⋀[R]^i W)
      (ι_mem_exteriorPower_one R m) ih

/-- Under `[Subsingleton ↥(⋀[R]^(n + 1) W)]`, every left contraction has zero degree-`n` part. -/
theorem projSub_contractLeft_eq_zero (n : ℕ) [Subsingleton ↥(⋀[R]^(n + 1) W)]
    (φ : Module.Dual R W) (z : ExteriorAlgebra R W) :
    GradedAlgebra.projSub (fun k => ⋀[R]^k W) n (CliffordAlgebra.contractLeft φ z) = 0 := by
  classical
  rw [← GradedAlgebra.sum_projSub (fun k => ⋀[R]^k W) z, map_sum, map_sum]
  refine Finset.sum_eq_zero fun k _ => ?_
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · have h0 : ∀ x ∈ ⋀[R]^0 W, CliffordAlgebra.contractLeft φ x = 0 := fun x hx => by
      rw [exteriorPower_eq_pow_one, pow_zero, Submodule.one_eq_range] at hx
      obtain ⟨r, rfl⟩ := hx
      exact CliffordAlgebra.contractLeft_algebraMap 0 φ r
    rw [h0 _ (GradedAlgebra.projSub (fun i => ⋀[R]^i W) 0 z).2, map_zero]
  · by_cases hk : n < k
    · have := exteriorPower.subsingleton_of_lt (R := R) (W := W) hk
      rw [Subsingleton.elim (GradedAlgebra.projSub (fun i => ⋀[R]^i W) k z) 0,
        Submodule.coe_zero, map_zero, map_zero]
    · exact GradedAlgebra.projSub_of_mem_ne (fun i => ⋀[R]^i W)
        (contractLeft_mem_exteriorPower φ (GradedAlgebra.projSub (fun i => ⋀[R]^i W) k z).2)
        (by omega)

/-- On `⋀[R]^k W`, the Clifford grade involution acts as `(-1 : R) ^ k • id`. -/
theorem involute_of_mem_exteriorPower {k : ℕ} {x : ExteriorAlgebra R W} (hx : x ∈ ⋀[R]^k W) :
    CliffordAlgebra.involute x = (-1 : R) ^ k • x := by
  refine Submodule.pow_induction_on_left' (⋀[R]^1 W)
    (C := fun d w _ => CliffordAlgebra.involute w = (-1 : R) ^ d • w)
    (fun r => by simp)
    (fun _ _ _ _ _ ha hb => by rw [map_add, smul_add, ha, hb])
    (fun w hw d u _ ih => ?_) (exteriorPower_eq_pow_one R W k ▸ hx)
  obtain ⟨m, rfl⟩ := exists_ι_of_mem_exteriorPower_one R hw
  rw [map_mul, CliffordAlgebra.involute_ι, ih, neg_mul, mul_smul_comm, pow_succ', neg_one_mul,
    neg_smul]

/-- Degree-`n` projection commutes with `CliffordAlgebra.involute` up to `(-1 : R) ^ n`. -/
theorem projSub_involute (n : ℕ) (z : ExteriorAlgebra R W) :
    GradedAlgebra.projSub (fun k => ⋀[R]^k W) n (CliffordAlgebra.involute z) =
      (-1 : R) ^ n • GradedAlgebra.projSub (fun k => ⋀[R]^k W) n z := by
  have h := LinearMap.congr_fun
    (GradedAlgebra.mapDeg_comp_projSub (fun k => ⋀[R]^k W) (fun k => ⋀[R]^k W)
      CliffordAlgebra.involute.toLinearMap
      (fun k _ hx => by
        rw [AlgHom.toLinearMap_apply, involute_of_mem_exteriorPower hx]
        exact Submodule.smul_mem _ _ hx) n) z
  exact h.symm.trans (Subtype.ext
    (involute_of_mem_exteriorPower (GradedAlgebra.projSub (fun k => ⋀[R]^k W) n z).2))

/-- Basis-free, `⋀[R]^n W`-valued parity-unified Chevalley bilinear form on `ExteriorAlgebra R W`:
`chevalleyForm R W n s t = proj_n (chevalleyAnti 0 n s * t)`. -/
noncomputable def chevalleyForm (R W : Type*) [CommRing R] [AddCommGroup W] [Module R W] (n : ℕ) :
    ExteriorAlgebra R W →ₗ[R] ExteriorAlgebra R W →ₗ[R] ↥(⋀[R]^n W) :=
  LinearMap.mk₂ R
    (fun s t => GradedAlgebra.projSub (fun k => ⋀[R]^k W) n
      (CliffordAlgebra.chevalleyAnti (0 : QuadraticForm R W) n s * t))
    (fun _ _ _ => by simp [add_mul])
    (fun _ _ _ => by simp)
    (fun _ _ _ => by simp [mul_add])
    (fun _ _ _ => by simp)

@[simp] theorem chevalleyForm_apply (n : ℕ) (s t : ExteriorAlgebra R W) :
    chevalleyForm R W n s t =
      GradedAlgebra.projSub (fun k => ⋀[R]^k W) n
        (CliffordAlgebra.chevalleyAnti (0 : QuadraticForm R W) n s * t) := rfl

theorem chevalleyForm_ι_mul (n : ℕ) (w : W) (s t : ExteriorAlgebra R W) :
    chevalleyForm R W n (ExteriorAlgebra.ι R w * s) t =
      (-1 : R) ^ n • chevalleyForm R W n s (ExteriorAlgebra.ι R w * t) := by
  simp only [chevalleyForm_apply, CliffordAlgebra.chevalleyAnti_mul, mul_assoc]
  change GradedAlgebra.projSub (fun k => ⋀[R]^k W) n
      (CliffordAlgebra.chevalleyAnti (0 : QuadraticForm R W) n s *
        (CliffordAlgebra.chevalleyAnti (0 : QuadraticForm R W) n
          (CliffordAlgebra.ι (0 : QuadraticForm R W) w) * t)) = _
  rw [CliffordAlgebra.chevalleyAnti_ι, smul_mul_assoc, mul_smul_comm, map_smul]

theorem chevalleyForm_involute_left (n : ℕ) (s t : ExteriorAlgebra R W) :
    chevalleyForm R W n (CliffordAlgebra.involute s) t =
      (-1 : R) ^ n • chevalleyForm R W n s (CliffordAlgebra.involute t) := by
  simp only [chevalleyForm_apply, CliffordAlgebra.chevalleyAnti_involute]
  have hinv : CliffordAlgebra.involute
      (CliffordAlgebra.chevalleyAnti (0 : QuadraticForm R W) n s * CliffordAlgebra.involute t) =
      CliffordAlgebra.involute (CliffordAlgebra.chevalleyAnti (0 : QuadraticForm R W) n s) * t := by
    rw [map_mul, CliffordAlgebra.involute_involute]
  rw [← hinv, projSub_involute]

/-- Adjointness of `CliffordAlgebra.contractLeft` for `chevalleyForm R W n` under
`[Subsingleton ↥(⋀[R]^(n + 1) W)]` (with the same sign `(-1 : R) ^ n` as wedge and `involute`). -/
theorem chevalleyForm_contractLeft (n : ℕ) [Subsingleton ↥(⋀[R]^(n + 1) W)]
    (φ : Module.Dual R W) (s t : ExteriorAlgebra R W) :
    chevalleyForm R W n (CliffordAlgebra.contractLeft φ s) t =
      (-1 : R) ^ n • chevalleyForm R W n s (CliffordAlgebra.contractLeft φ t) := by
  have hsq : (-1 : R) ^ n * (-1 : R) ^ n = 1 := by
    rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  induction s using CliffordAlgebra.left_induction generalizing t with
  | algebraMap r =>
    rw [CliffordAlgebra.contractLeft_algebraMap, map_zero, LinearMap.zero_apply,
      chevalleyForm_apply, Algebra.algebraMap_eq_smul_one, map_smul,
      CliffordAlgebra.chevalleyAnti_one, smul_mul_assoc, one_mul, map_smul,
      projSub_contractLeft_eq_zero, smul_zero, smul_zero]
  | add a b ha hb =>
    simp [map_add, smul_add, ha, hb]
  | ι_mul a w ha =>
    rw [CliffordAlgebra.contractLeft_ι_mul, map_sub, LinearMap.sub_apply, map_smul,
      LinearMap.smul_apply]
    change φ w • chevalleyForm R W n a t -
        chevalleyForm R W n (ExteriorAlgebra.ι R w * CliffordAlgebra.contractLeft φ a) t =
      (-1 : R) ^ n • chevalleyForm R W n (ExteriorAlgebra.ι R w * a)
        (CliffordAlgebra.contractLeft φ t)
    rw [chevalleyForm_ι_mul, chevalleyForm_ι_mul, ha, smul_smul, smul_smul, hsq, one_smul,
      one_smul]
    change φ w • chevalleyForm R W n a t -
        chevalleyForm R W n a (CliffordAlgebra.contractLeft φ (CliffordAlgebra.ι 0 w * t)) = _
    rw [CliffordAlgebra.contractLeft_ι_mul, map_sub, map_smul, sub_sub_cancel]

end ChevalleyForm

end ExteriorAlgebra
