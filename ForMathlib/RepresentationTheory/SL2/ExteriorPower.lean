/-
Copyright (c) 2026 Spin-Jordan Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ForMathlib.LinearAlgebra.ExteriorAlgebra.Codiff
import ForMathlib.RepresentationTheory.SL2.GradedPower

/-!
# Unconditional `[CommRing R]` `Dist(SL₂)`-Module Structures on `⋀^n M` and `exteriorF R M n`

1. `PiTensorProduct.optionEquiv_isHom`, `PiTensorProduct.extractSlot_isHom`,
   `TensorProduct.one_add_unipNilp`, `TensorProduct.topWeightSpaceEquiv` (+ `_natural`),
   `Submodule.homologyDistSl2Module`, and general `DistSl2.unipNilp_conj_of_equiv`.
2. `DistSl2Module R ↥(⋀[R]^n M)` over an arbitrary `[CommRing R]` (including characteristic `2`),
   together with `fromTensorPower_isHom`, `hasWeightBound`, `hasWeightParity`, `map_isHom`,
   `unipNilp_eq`, `coinvariantsSignEquiv_isHom`, `wedgeRight_isHom`, and `codiff_isHom`.
3. `ExteriorAlgebra.instDistSl2ModuleExteriorF`, `exteriorFMap_isHom`, `exteriorF_hasWeightBound`,
   `exteriorF_hasWeightParity`, and `exteriorF_unipNilp_eq`.
-/

open scoped DirectSum TensorProduct

namespace DistSl2

namespace exteriorPower

section ExtDist

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [DistSl2Module R M]

/-- Kernel of `exteriorPower.fromTensorPower R M n` as a `DistSl2.Submodule` over arbitrary
`[CommRing R]` (including characteristic `2`). -/
private noncomputable def kerSubmodule (n : ℕ) : DistSl2.Submodule R (⨂[R] _ : Fin n, M) :=
  let G : Set (⨂[R] _ : Fin n, M) := { z | ∃ (v : Fin n → M) (i j : Fin n),
    i ≠ j ∧ v i = v j ∧ z = PiTensorProduct.tprod R v }
  have hker : _root_.Submodule.span R G =
      LinearMap.ker (_root_.exteriorPower.fromTensorPower R M n) :=
    (_root_.exteriorPower.ker_fromTensorPower R M n).symm
  have hOp (T : ℕ → Module.End R M) (r : ℕ) :
      ∀ z ∈ G, piOp (fun _ : Fin n => T) r z ∈ _root_.Submodule.span R G := by
    rintro _ ⟨v, i, j, hij, hv, rfl⟩
    rw [hker, piOp_tprod_eq_sum_piFinset]
    exact _root_.exteriorPower.sum_tprod_mem_ker_of_swap_symm (F := fun k m => T m (v k)) hij
      (funext fun m => congrArg (T m) hv) fun a ha => by
      rcases Finset.mem_filter.mp ha with ⟨hpi, hsum⟩
      refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun k =>
        Fintype.mem_piFinset.mp hpi (Equiv.swap i j k),
        (Equiv.sum_comp (Equiv.swap i j) a).trans hsum⟩
  Submodule.ofSpan G
    (fun μ x hx => by
      have hxK : x ∈ LinearMap.ker (_root_.exteriorPower.fromTensorPower R M n) :=
        hker ▸ _root_.Submodule.subset_span hx
      rw [hker]
      have hsup := _root_.exteriorPower.iSup_inf_ker_fromTensorPower n
        (DistSl2Module.weightSpace_isInternal (R := R) (M := M))
      refine _root_.Submodule.iSup_induction
        (fun ν => LinearMap.ker (_root_.exteriorPower.fromTensorPower R M n) ⊓
          weightSpace R (⨂[R] _ : Fin n, M) ν)
        (motive := fun y => weightProj R μ y ∈
          LinearMap.ker (_root_.exteriorPower.fromTensorPower R M n))
        (hsup.symm ▸ hxK) (fun ν y hy => ?_) (by simp) fun _ _ h₁ h₂ => by
          simpa [map_add] using add_mem h₁ h₂
      rcases eq_or_ne ν μ with rfl | hne
      · simpa [weightProj_apply_of_mem hy.2] using hy.1
      · simp [weightProj_apply_of_ne hne.symm hy.2])
    (hOp (E R)) (hOp (F R))

noncomputable instance instDistSl2Module (n : ℕ) : DistSl2Module R ↥(⋀[R]^n M) :=
  DistSl2Module.ofSurjective (_root_.exteriorPower.fromTensorPower_surjective n)
    (kerSubmodule n) (_root_.exteriorPower.ker_fromTensorPower R M n).symm

theorem fromTensorPower_isHom (n : ℕ) : IsHom R (_root_.exteriorPower.fromTensorPower R M n) :=
  DistSl2Module.ofSurjective_isHom (_root_.exteriorPower.fromTensorPower_surjective n)
    (kerSubmodule n) (_root_.exteriorPower.ker_fromTensorPower R M n).symm

theorem hasWeightBound {B : ℕ} (hB : HasWeightBound R M B) (n : ℕ) :
    HasWeightBound R ↥(⋀[R]^n M) (n * B) :=
  (fromTensorPower_isHom n).hasWeightBound_of_surjective
    (_root_.exteriorPower.fromTensorPower_surjective n) (PiTensorProduct.hasWeightBound_fin hB n)

theorem hasWeightParity {c : ℤ} (hpar : HasWeightParity R M c) (n : ℕ) :
    HasWeightParity R ↥(⋀[R]^n M) (n * c) :=
  (fromTensorPower_isHom n).hasWeightParity_of_surjective
    (_root_.exteriorPower.fromTensorPower_surjective n)
    (PiTensorProduct.hasWeightParity_fin hpar n)

theorem map_isHom (n : ℕ) [AddCommGroup N] [Module R N] [DistSl2Module R N]
    {f : M →ₗ[R] N} (hf : IsHom R f) :
    IsHom R (_root_.exteriorPower.map n f) :=
  isHom_of_surjective_tensorPower (_root_.exteriorPower.fromTensorPower_surjective n)
    (fromTensorPower_isHom n) (fromTensorPower_isHom n) hf
    (PiTensorProduct.ext <| MultilinearMap.ext fun _ => by simp [Function.comp_def])

theorem unipNilp_eq {B : ℕ} (hB : HasWeightBound R M B) (n : ℕ) :
    unipNilp R (M := ↥(⋀[R]^n M)) =
      _root_.exteriorPower.map n (1 + unipNilp R (M := M)) - 1 :=
  unipNilp_eq_of_surjective_tensorPower (_root_.exteriorPower.fromTensorPower_surjective n)
    (fromTensorPower_isHom n) hB
    (PiTensorProduct.ext <| MultilinearMap.ext fun _ => by simp [Function.comp_def])

theorem coinvariantsSignEquiv_isHom (n : ℕ) (h2 : IsUnit (2 : R)) :
    IsHom R (_root_.exteriorPower.coinvariantsSignEquiv R M n h2).toLinearMap := by
  let ρs := (PiTensorProduct.reindexRepresentation R M (Fin n)).charTwist
    (TauCeti.signLinearCharacter R (Fin n))
  exact IsHom.of_surjective_comp (Representation.Coinvariants.mk_surjective ρs)
    (coinvariants_mk_isHom ρs _) (fromTensorPower_isHom n) IsHom.id
    (LinearMap.ext fun x => _root_.exteriorPower.coinvariantsSignEquiv_mk R M n h2 x)

end ExtDist

end exteriorPower

/-! ### Section 2: `optionEquiv`, Top Weight Spaces, and Subquotient Weight Spaces -/

section TensorWeightHelpers

variable {R : Type*} [CommRing R]

theorem PiTensorProduct.optionEquiv_isHom {ι : Type*} [Fintype ι] {M : Option ι → Type*}
    [∀ o, AddCommGroup (M o)] [∀ o, Module R (M o)] [∀ o, DistSl2Module R (M o)] :
    IsHom R (PiTensorProduct.optionEquiv R M).toLinearMap := by
  classical
  have hOp {T : ∀ o : Option ι, ℕ → Module.End R (M o)}
      {TT : ℕ → Module.End R ((⨂[R] i : ι, M (some i)) ⊗[R] M none)}
      (hTT : ∀ r u v, TT r (u ⊗ₜ[R] v) =
        ∑ pq ∈ Finset.antidiagonal r, piOp (fun i => T (some i)) pq.1 u ⊗ₜ[R] T none pq.2 v)
      (r : ℕ) :
      (PiTensorProduct.optionEquiv R M).toLinearMap ∘ₗ piOp T r =
        TT r ∘ₗ (PiTensorProduct.optionEquiv R M).toLinearMap :=
    PiTensorProduct.ext <| MultilinearMap.ext fun x => by
      simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
        piOp, LinearMap.sum_apply, map_sum, PiTensorProduct.map_tprod,
        PiTensorProduct.optionEquiv_tprod, hTT, TensorProduct.sum_tmul]
      have hdecO : @Finset.finsuppAntidiag (Option ι) ℕ
          (fun _ _ => Classical.propDecidable _) _ _ _ Finset.univ r =
          (Finset.univ : Finset (Option ι)).finsuppAntidiag r :=
        Finset.ext fun _ => by simp [Finset.mem_finsuppAntidiag]
      rw [hdecO, Finset.sum_sigma']
      refine Finset.sum_nbij'
        (fun a => ⟨(∑ i : ι, a (some i), a none), Finsupp.equivFunOnFinite.symm (a ∘ some)⟩)
        (fun s => Finsupp.equivFunOnFinite.symm (Option.elim' s.1.2 fun i => s.2 i))
        (fun a ha => by
          have ha' : ∑ i : ι, a (some i) + a none = r := by
            simpa [Fintype.sum_option, add_comm] using (Finset.mem_finsuppAntidiag.mp ha).1
          simp [Finset.mem_sigma, Finset.mem_antidiagonal, Finset.mem_finsuppAntidiag, ha'])
        (fun s hs => by
          rcases Finset.mem_sigma.mp hs with ⟨hpq, hb⟩
          have hb' := (Finset.mem_finsuppAntidiag.mp hb).1
          simpa [Finset.mem_finsuppAntidiag, Fintype.sum_option, hb', add_comm] using
            Finset.mem_antidiagonal.mp hpq)
        (fun a _ => Finsupp.ext fun o => by cases o <;> simp)
        (fun ⟨⟨r₁, r₂⟩, b⟩ hs => Sigma.ext
          (Prod.ext (Finset.mem_finsuppAntidiag.mp (Finset.mem_sigma.mp hs).2).1 rfl)
          (heq_of_eq (Finsupp.ext fun _ => by simp)))
        (fun _ _ => by simp)
  refine IsHom.of_mapsTo_weightSpace (fun μ v hv => ?_) (hOp TensorProduct.E_tmul)
    (hOp TensorProduct.F_tmul)
  exact ((PiTensorProduct.map_sumGrade_le_iff _ _ _ _).mpr fun p hp x hx => by
    rw [LinearEquiv.coe_coe, PiTensorProduct.optionEquiv_tprod]
    rw [Fintype.sum_option, add_comm] at hp
    exact hp ▸ TensorProduct.tmul_mem_weightSpace
      (PiTensorProduct.tprod_mem_weightSpace (p ∘ some) _ fun i => hx (some i)) (hx none))
    ⟨v, hv, rfl⟩

theorem PiTensorProduct.extractSlot_isHom {M : Type*} [AddCommGroup M] [Module R M]
    [DistSl2Module R M] {m : ℕ} (i : Fin (m + 1)) :
    IsHom R (PiTensorProduct.extractSlot R M i).toLinearMap := by
  let e : Fin (m + 1) ≃ Option (Fin m) :=
    { toFun := fun k => Fin.lastCases none some ((_root_.exteriorPower.insertLastPerm i).symm k)
      invFun := fun o =>
        _root_.exteriorPower.insertLastPerm i (Option.elim' (Fin.last m) Fin.castSucc o)
      left_inv := fun k => by
        obtain ⟨k', rfl⟩ := (_root_.exteriorPower.insertLastPerm i).surjective k
        refine Fin.lastCases ?_ (fun _ => ?_) k'
        · simp only [Equiv.symm_apply_apply, Fin.lastCases_last, Option.elim'_none]
        · simp only [Equiv.symm_apply_apply, Fin.lastCases_castSucc, Option.elim'_some]
      right_inv := fun o => by
        cases o <;> simp only [Option.elim'_none, Option.elim'_some, Equiv.symm_apply_apply,
          Fin.lastCases_last, Fin.lastCases_castSucc] }
  have heq : (PiTensorProduct.extractSlot R M i).toLinearMap =
      (PiTensorProduct.optionEquiv R (fun _ : Option (Fin m) => M)).toLinearMap ∘ₗ
        (PiTensorProduct.reindex R (fun _ => M) e).toLinearMap :=
    PiTensorProduct.ext <| MultilinearMap.ext fun _ => by simp [e, Function.comp_def]
  rw [heq]
  exact PiTensorProduct.optionEquiv_isHom.comp (PiTensorProduct.reindex_isHom e)

end TensorWeightHelpers

section BinaryWeight

variable {R M₁ M₂ : Type*} [CommRing R]
  [AddCommGroup M₁] [Module R M₁] [DistSl2Module R M₁]
  [AddCommGroup M₂] [Module R M₂] [DistSl2Module R M₂]

theorem HasWeightBound.one_add_unipNilp_apply {R M : Type*} [Ring R] [AddCommGroup M]
    [Module R M] [DistSl2Module R M] {B : ℕ} (hB : HasWeightBound R M B) (v : M) :
    (1 + unipNilp R (M := M)) v = ∑ r ∈ Finset.range (B + 1), F R r v := by
  rw [LinearMap.add_apply, Module.End.one_apply, hB.unipNilp_eq_sum, LinearMap.sum_apply,
    Finset.sum_range_succ', F_zero_apply, add_comm]

theorem TensorProduct.one_add_unipNilp {B₁ B₂ : ℕ} (hB₁ : HasWeightBound R M₁ B₁)
    (hB₂ : HasWeightBound R M₂ B₂) :
    (1 : Module.End R (M₁ ⊗[R] M₂)) + unipNilp R =
      TensorProduct.map (1 + unipNilp R) (1 + unipNilp R) := by
  refine TensorProduct.ext' fun v₁ v₂ => ?_
  rw [TensorProduct.map_tmul, (TensorProduct.hasWeightBound hB₁ hB₂).one_add_unipNilp_apply,
    hB₁.one_add_unipNilp_apply, hB₂.one_add_unipNilp_apply, TensorProduct.sum_tmul]
  simp_rw [TensorProduct.tmul_sum, TensorProduct.F_tmul]
  rw [Finset.sum_sigma', ← Finset.sum_product',
    ← Finset.sum_filter_of_ne (p := fun s : Σ _ : ℕ, ℕ × ℕ => s.2.1 ≤ B₁ ∧ s.2.2 ≤ B₂)
      fun s _ hne => by
        by_contra hnot
        rcases not_and_or.mp hnot with h1 | h2
        · exact hne (by simp [hB₁.F_eq_zero (not_le.mp h1)])
        · exact hne (by simp [hB₂.F_eq_zero (not_le.mp h2)])]
  refine Finset.sum_nbij' (fun s => s.2) (fun ab => ⟨ab.1 + ab.2, ab⟩)
    (fun _ hs => by simp [Nat.lt_succ_of_le (Finset.mem_filter.mp hs).2.1,
      Nat.lt_succ_of_le (Finset.mem_filter.mp hs).2.2])
    (fun ab hab => by
      have ha := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_product.mp hab).1)
      have hb := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_product.mp hab).2)
      exact Finset.mem_filter.mpr ⟨Finset.mem_sigma.mpr
        ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.add_le_add ha hb)),
          Finset.mem_antidiagonal.mpr rfl⟩, ha, hb⟩)
    (fun _ hs => Sigma.ext (Finset.mem_antidiagonal.mp (Finset.mem_sigma.mp
      (Finset.mem_filter.mp hs).1).2) (heq_of_eq rfl)) (fun _ _ => rfl) (fun _ _ => rfl)

/-- Top weight space of a tensor product of weight-bounded `Dist(SL₂)`-modules splits as the
tensor product of their top weight spaces. -/
noncomputable def TensorProduct.topWeightSpaceEquiv {B₁ B₂ : ℕ} (hB₁ : HasWeightBound R M₁ B₁)
    (hB₂ : HasWeightBound R M₂ B₂) :
    ↥(weightSpace R (M₁ ⊗[R] M₂) ((B₁ + B₂ : ℕ) : ℤ)) ≃ₗ[R]
      ↥(weightSpace R M₁ (B₁ : ℤ)) ⊗[R] ↥(weightSpace R M₂ (B₂ : ℤ)) := by
  classical
  let W₁ := weightSpace R M₁ (B₁ : ℤ)
  let W₂ := weightSpace R M₂ (B₂ : ℤ)
  let W := weightSpace R (M₁ ⊗[R] M₂) ((B₁ + B₂ : ℕ) : ℤ)
  let fwd : ↥W →ₗ[R] ↥W₁ ⊗[R] ↥W₂ :=
    TensorProduct.map ((weightProj R (B₁ : ℤ)).codRestrict W₁ (weightProj_mem _))
      ((weightProj R (B₂ : ℤ)).codRestrict W₂ (weightProj_mem _)) ∘ₗ W.subtype
  let inv : ↥W₁ ⊗[R] ↥W₂ →ₗ[R] ↥W :=
    (TensorProduct.map W₁.subtype W₂.subtype).codRestrict W fun z =>
      TensorProduct.inductionOn z
        (fun v₁ v₂ => by simpa [W, Nat.cast_add] using TensorProduct.tmul_mem_weightSpace v₁.2 v₂.2)
        (fun _ _ h₁ h₂ => by rw [map_add]; exact add_mem h₁ h₂)
  have hproj : TensorProduct.map (weightProj R (B₁ : ℤ)) (weightProj R (B₂ : ℤ)) =
      weightProj R (M := M₁ ⊗[R] M₂) ((B₁ + B₂ : ℕ) : ℤ) :=
    TensorProduct.ext' fun v₁ v₂ => by
      conv_lhs => rw [← sum_support_weightProj (R := R) v₁, ← sum_support_weightProj (R := R) v₂]
      conv_rhs => rw [← sum_support_weightProj (R := R) v₁, ← sum_support_weightProj (R := R) v₂]
      simp only [TensorProduct.sum_tmul, TensorProduct.tmul_sum, map_sum, TensorProduct.map_tmul]
      refine Finset.sum_congr rfl fun μ₂ _ => Finset.sum_congr rfl fun μ₁ _ => ?_
      have hw := TensorProduct.tmul_mem_weightSpace
        (weightProj_mem (R := R) μ₁ v₁) (weightProj_mem (R := R) μ₂ v₂)
      rcases eq_or_ne μ₁ (B₁ : ℤ) with rfl | h1
      · rcases eq_or_ne μ₂ (B₂ : ℤ) with rfl | h2
        · conv_lhs => rw [weightProj_apply_of_mem (weightProj_mem _ v₁),
            weightProj_apply_of_mem (weightProj_mem _ v₂)]
          exact (weightProj_apply_of_mem (by simpa [Nat.cast_add] using hw)).symm
        · rw [weightProj_apply_of_ne (Ne.symm h2) (weightProj_mem _ v₂), TensorProduct.tmul_zero,
            weightProj_apply_of_ne (by push_cast; omega) hw]
      · rw [weightProj_apply_of_ne (Ne.symm h1) (weightProj_mem _ v₁), TensorProduct.zero_tmul]
        by_cases hsum : μ₁ + μ₂ = ((B₁ + B₂ : ℕ) : ℤ)
        · by_cases hlt : (B₁ : ℤ) < μ₁
          · rw [hB₁.eq_zero_of_mem (weightProj_mem _ v₁) (lt_abs.mpr (Or.inl hlt)),
              TensorProduct.zero_tmul, map_zero]
          · rw [hB₂.eq_zero_of_mem (weightProj_mem _ v₂)
                (lt_abs.mpr (Or.inl (by push_cast at hsum; omega))),
              TensorProduct.tmul_zero, map_zero]
        · exact (weightProj_apply_of_ne (Ne.symm hsum) hw).symm
  refine LinearEquiv.ofLinearMap fwd inv (TensorProduct.ext' fun v₁ v₂ =>
      congrArg₂ (· ⊗ₜ[R] ·) (Subtype.ext (weightProj_apply_of_mem v₁.2))
        (Subtype.ext (weightProj_apply_of_mem v₂.2)))
    (LinearMap.ext fun z => Subtype.ext ?_)
  exact (LinearMap.congr_fun (TensorProduct.map_comp _ _ _ _).symm z.1).trans
    ((LinearMap.congr_fun hproj z.1).trans (weightProj_apply_of_mem z.2))

theorem TensorProduct.topWeightSpaceEquiv_natural {N₁ N₂ : Type*}
    [AddCommGroup N₁] [Module R N₁] [DistSl2Module R N₁]
    [AddCommGroup N₂] [Module R N₂] [DistSl2Module R N₂]
    {B₁ B₂ : ℕ} (hM₁ : HasWeightBound R M₁ B₁) (hM₂ : HasWeightBound R M₂ B₂)
    (hN₁ : HasWeightBound R N₁ B₁) (hN₂ : HasWeightBound R N₂ B₂)
    {f₁ : M₁ →ₗ[R] N₁} {f₂ : M₂ →ₗ[R] N₂} (hf₁ : IsHom R f₁) (hf₂ : IsHom R f₂) :
    (topWeightSpaceEquiv hN₁ hN₂).toLinearMap ∘ₗ
        (TensorProduct.map f₁ f₂).restrict
          (fun _ hv => (TensorProduct.map_isHom hf₁ hf₂).mapsTo_weightSpace hv) =
      TensorProduct.map (f₁.restrict fun _ hv => hf₁.mapsTo_weightSpace hv)
          (f₂.restrict fun _ hv => hf₂.mapsTo_weightSpace hv) ∘ₗ
        (topWeightSpaceEquiv hM₁ hM₂).toLinearMap := by
  refine LinearMap.ext fun z => ?_
  obtain ⟨w, rfl⟩ := (topWeightSpaceEquiv hM₁ hM₂).symm.surjective z
  refine TensorProduct.inductionOn w (fun v₁ v₂ => ?_) fun _ _ h₁ h₂ => by
    simp only [map_add, LinearMap.comp_apply] at h₁ h₂ ⊢
    exact congrArg₂ (· + ·) h₁ h₂
  apply (topWeightSpaceEquiv hN₁ hN₂).symm.injective
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply,
    LinearEquiv.apply_symm_apply, TensorProduct.map_tmul]
  exact Subtype.ext rfl

end BinaryWeight

section SubquotientWeight

variable {R A B C : Type*} [Ring R]
  [AddCommGroup A] [Module R A] [DistSl2Module R A]
  [AddCommGroup B] [Module R B] [DistSl2Module R B]
  [AddCommGroup C] [Module R C] [DistSl2Module R C]

/-- Any linear equivalence `eF : FM ≃ₗ[R] FN` intertwining `fM` with `fN` conjugates
`DistSl2.unipNilp` on `FM` to `fN - 1` whenever `unipNilp R = fM - 1`. -/
theorem unipNilp_conj_of_equiv {FM FN : Type*}
    [AddCommGroup FM] [Module R FM] [DistSl2Module R FM] [AddCommGroup FN] [Module R FN]
    {eF : FM ≃ₗ[R] FN} {fM : Module.End R FM} {fN : Module.End R FN}
    (hU : unipNilp R (M := FM) = fM - 1)
    (hF : eF.toLinearMap ∘ₗ fM = fN ∘ₗ eF.toLinearMap) :
    eF.toLinearMap ∘ₗ unipNilp R (M := FM) = (fN - 1) ∘ₗ eF.toLinearMap := by
  rw [hU, LinearMap.comp_sub, LinearMap.sub_comp, hF]
  rfl

/-- Canonical `Dist(SL₂)`-module structure on the homology `ker μ ⧸ range δ` of `IsHom` maps. -/
@[instance_reducible]
def Submodule.homologyDistSl2Module {δ : A →ₗ[R] B} {μ : B →ₗ[R] C}
    (hδ : IsHom R δ) (hμ : IsHom R μ) :
    DistSl2Module R (↥(LinearMap.ker μ) ⧸ (LinearMap.range δ).submoduleOf (LinearMap.ker μ)) :=
  Submodule.instDistSl2ModuleQuotient ((Submodule.range hδ).submoduleOf (Submodule.ker hμ))

end SubquotientWeight

/-! ### Section 3: `Dist(SL₂)`-Module Structure on `ExteriorAlgebra.exteriorF` -/

section ExteriorFDist

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] [DistSl2Module R M]

theorem exteriorPower.wedgeRight_isHom (n : ℕ) :
    IsHom R (ExteriorAlgebra.wedgeRight R M n) := by
  cases n with
  | zero =>
    have h0 : ExteriorAlgebra.wedgeRight R M 0 = 0 := TensorProduct.ext' fun x v =>
      GradedAlgebra.projSub_of_mem_ne (fun i => ⋀[R]^i M)
        (SetLike.mul_mem_graded x.2 ((_root_.exteriorPower.oneEquiv R M).symm v).2) one_ne_zero
    exact h0 ▸ ⟨fun _ => by simp, fun _ => by simp, fun _ => by simp⟩
  | succ m =>
    refine IsHom.of_surjective_comp
      (q := TensorProduct.map (_root_.exteriorPower.fromTensorPower R M m) LinearMap.id)
      (q' := _root_.exteriorPower.fromTensorPower R M (m + 1))
      (f := (PiTensorProduct.extractSlot R M (Fin.last m)).symm.toLinearMap)
      (TensorProduct.map_surjective (_root_.exteriorPower.fromTensorPower_surjective m)
        Function.surjective_id)
      (TensorProduct.map_isHom (exteriorPower.fromTensorPower_isHom m) IsHom.id)
      (exteriorPower.fromTensorPower_isHom (m + 1))
      (PiTensorProduct.extractSlot_isHom (Fin.last m)).symm
      (TensorProduct.ext' fun t v => PiTensorProduct.induction_on t
        (fun _ _ => by
          simp [← TensorProduct.smul_tmul', _root_.ExteriorAlgebra.wedgeRight_ιMulti R])
        fun _ _ h₁ h₂ => by
          simp only [LinearMap.comp_apply, TensorProduct.add_tmul, map_add] at h₁ h₂ ⊢
          exact congrArg₂ (· + ·) h₁ h₂)

theorem exteriorPower.sum_extractSlot_isHom (m : ℕ) (c : Fin (m + 1) → R) :
    IsHom R (∑ i : Fin (m + 1), c i •
      (TensorProduct.map (_root_.exteriorPower.fromTensorPower R M m) LinearMap.id ∘ₗ
        (PiTensorProduct.extractSlot R M i).toLinearMap)) :=
  IsHom.finset_sum fun i _ =>
    ((TensorProduct.map_isHom (exteriorPower.fromTensorPower_isHom m) IsHom.id).comp
      (PiTensorProduct.extractSlot_isHom i)).smul (c i)

theorem exteriorPower.codiff_isHom (n : ℕ) :
    IsHom R (ExteriorAlgebra.codiff R M n) := by
  cases n with
  | zero =>
    have h0 : ExteriorAlgebra.codiff R M 0 = 0 := by
      have hrec := (ExteriorAlgebra.isSignedPrimitivelyGenerated R M).toIsSignedComulRec
      rw [ExteriorAlgebra.codiff, hrec.comulProjOf_eq_zero_of_add_ne (m := 0) (a := 0) (b := 1)
        one_ne_zero, LinearMap.comp_zero]
    exact h0 ▸ ⟨fun _ => by simp, fun _ => by simp, fun _ => by simp⟩
  | succ m =>
    exact IsHom.of_surjective_comp
      (q := _root_.exteriorPower.fromTensorPower R M (m + 1)) (q' := LinearMap.id)
      (_root_.exteriorPower.fromTensorPower_surjective (m + 1))
      (exteriorPower.fromTensorPower_isHom (m + 1)) IsHom.id
      (exteriorPower.sum_extractSlot_isHom m fun i => (-1 : R) ^ (m - i.1))
      (PiTensorProduct.ext <| MultilinearMap.ext fun _ => by
        simp [_root_.ExteriorAlgebra.codiff_ιMulti R, LinearMap.sum_apply])

namespace ExteriorAlgebra

noncomputable instance instDistSl2ModuleExteriorF (n : ℕ) :
    DistSl2Module R (_root_.ExteriorAlgebra.exteriorF R M n) :=
  Submodule.homologyDistSl2Module (exteriorPower.codiff_isHom n) (exteriorPower.wedgeRight_isHom n)

theorem exteriorFMap_isHom (n : ℕ) {N : Type*} [AddCommGroup N] [Module R N] [DistSl2Module R N]
    {f : M →ₗ[R] N} (hf : IsHom R f) :
    IsHom R (_root_.ExteriorAlgebra.exteriorFMap R f n) := by
  unfold _root_.ExteriorAlgebra.exteriorFMap _root_.Submodule.subquotientMapOfKerRange
  exact Submodule.subquotientMap_isHom
    (TensorProduct.map_isHom (exteriorPower.map_isHom (n - 1) hf) hf)
    (P := Submodule.ker (exteriorPower.wedgeRight_isHom (R := R) (M := M) n))
    (Q := Submodule.range (exteriorPower.codiff_isHom (R := R) (M := M) n))
    (P' := Submodule.ker (exteriorPower.wedgeRight_isHom (R := R) (M := N) n))
    (Q' := Submodule.range (exteriorPower.codiff_isHom (R := R) (M := N) n)) _ _

theorem exteriorF_hasWeightBound {B : ℕ} (hB : HasWeightBound R M B) {n : ℕ} (hn : 1 ≤ n) :
    HasWeightBound R (_root_.ExteriorAlgebra.exteriorF R M n) (n * B) :=
  (show (n - 1) * B + B = n * B by rw [← Nat.add_one_mul, Nat.sub_add_cancel hn]) ▸
    Submodule.subquotient_hasWeightBound
      (Submodule.ker (exteriorPower.wedgeRight_isHom (R := R) (M := M) n))
      (Submodule.range (exteriorPower.codiff_isHom (R := R) (M := M) n))
      (TensorProduct.hasWeightBound (exteriorPower.hasWeightBound hB (n - 1)) hB)

theorem exteriorF_hasWeightParity {c : ℤ} (hpar : HasWeightParity R M c) {n : ℕ} (hn : 1 ≤ n) :
    HasWeightParity R (_root_.ExteriorAlgebra.exteriorF R M n) (n * c) :=
  (show ((n - 1 : ℕ) : ℤ) * c + c = (n : ℤ) * c by
      rw [Nat.cast_sub hn, Nat.cast_one, sub_mul, one_mul, sub_add_cancel]) ▸
    Submodule.subquotient_hasWeightParity
      (Submodule.ker (exteriorPower.wedgeRight_isHom (R := R) (M := M) n))
      (Submodule.range (exteriorPower.codiff_isHom (R := R) (M := M) n))
      (TensorProduct.hasWeightParity (exteriorPower.hasWeightParity hpar (n - 1)) hpar)

theorem exteriorF_unipNilp_eq {B : ℕ} (hB : HasWeightBound R M B) (n : ℕ) :
    unipNilp R (M := _root_.ExteriorAlgebra.exteriorF R M n) =
      _root_.ExteriorAlgebra.exteriorFMap R (1 + unipNilp R (M := M)) n - 1 := by
  have hB' := TensorProduct.hasWeightBound (exteriorPower.hasWeightBound hB (n - 1)) hB
  have hten : unipNilp R (M := ↥(⋀[R]^(n - 1) M) ⊗[R] M) =
      TensorProduct.map (_root_.exteriorPower.map (n - 1) (1 + unipNilp R (M := M)))
        (1 + unipNilp R (M := M)) - 1 := eq_sub_of_add_eq' <| by
    rw [TensorProduct.one_add_unipNilp (exteriorPower.hasWeightBound hB (n - 1)) hB,
      exteriorPower.unipNilp_eq hB (n - 1), add_sub_cancel]
  refine (Submodule.subquotient_unipNilp_eq
    (Submodule.ker (exteriorPower.wedgeRight_isHom (R := R) (M := M) n))
    (Submodule.range (exteriorPower.codiff_isHom (R := R) (M := M) n)) hB').trans
    (LinearMap.ext fun z => _root_.Submodule.Quotient.induction_on _ z fun x =>
      congrArg _root_.Submodule.Quotient.mk (Subtype.ext (LinearMap.congr_fun hten x.1)))

end ExteriorAlgebra

end ExteriorFDist

end DistSl2
