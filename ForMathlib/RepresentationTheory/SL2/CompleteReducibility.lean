/-
Copyright (c) 2026 Spin-Jordan Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ForMathlib.LinearAlgebra.End.LayerSplit
import ForMathlib.RepresentationTheory.SL2.MorphismQuotient
import ForMathlib.RepresentationTheory.SL2.StepSplit

/-!
# Step-`d` `rangeEquiv` Intertwining and Restricted Complete Reducibility over `[CommRing R]`

Constructs `StepSplitData.rangeEquiv : rangeSubmodule ≃ₗ[R] weightSpace (a * d) ⊗[R] L(a)`, proves
its general-`d` intertwining with `F (m * d)`, `E (m * d)`, `weightProj`, and `unipNilp R`,
specializes at `d = 1` to `rangeIsotypicEquiv`, and proves Theorem 1 (weight-bound induction
complete reducibility and unipotent bottom-layer parity vanishing) over any `[CommRing R]` with
`IsUnit ((B.factorial : ℕ) : R)` (no `[Field]` or `[Module.Finite]`).
-/

open scoped DirectSum TensorProduct

namespace DistSl2

namespace StepSplitData

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] [DistSl2Module R M]
variable {d a : ℕ} (h : StepSplitData R M d a)
include h

/-- Canonical equivalence `rangeSubmodule ≃ₗ[R] weightSpace (a * d) ⊗[R] StandardModule R a`. -/
noncomputable def rangeEquiv :
    h.rangeSubmodule ≃ₗ[R] weightSpace R M ((a * d : ℕ) : ℤ) ⊗[R] StandardModule R a :=
  LinearEquiv.ofLinearMap
    (∑ k : Fin (a + 1),
      (TensorProduct.mk R _ (StandardModule R a)).flip (StandardModule.single R a k 1) ∘ₗ
        ((h.invChoose k • (E R (k.1 * d) ∘ₗ weightProj R (stepWeight d a k))).codRestrict
          (weightSpace R M ((a * d : ℕ) : ℤ)) fun x =>
            _root_.Submodule.smul_mem _ _ (E_step_mem k (weightProj_mem _ x))) ∘ₗ
        h.rangeSubmodule.toSubmodule.subtype)
    (TensorProduct.lift
      { toFun := fun v =>
          ∑ k : Fin (a + 1), LinearMap.smulRight
            (LinearMap.proj (R := R) k ∘ₗ (StandardModule.equiv R a).toLinearMap)
            (⟨F R (k.1 * d) v.1, ⟨F R (k.1 * d) v.1, h.proj_F_on_top k v.2⟩⟩ : h.rangeSubmodule)
        map_add' := fun _ _ => LinearMap.ext fun _ => Subtype.ext <| by
          change h.rangeSubmodule.toSubmodule.subtype _ =
            h.rangeSubmodule.toSubmodule.subtype _ + h.rangeSubmodule.toSubmodule.subtype _
          simp only [LinearMap.sum_apply, LinearMap.smulRight_apply, map_sum, map_smul,
            _root_.Submodule.coe_subtype, _root_.Submodule.coe_add, map_add, smul_add,
            Finset.sum_add_distrib]
        map_smul' := fun r _ => LinearMap.ext fun _ => Subtype.ext <| by
          change h.rangeSubmodule.toSubmodule.subtype _ =
            r • h.rangeSubmodule.toSubmodule.subtype _
          simp only [LinearMap.sum_apply, LinearMap.smulRight_apply, map_sum, map_smul,
            _root_.Submodule.coe_subtype, _root_.Submodule.coe_smul, Finset.smul_sum]
          exact Finset.sum_congr rfl fun _ _ => smul_comm _ _ _ })
    (StandardModule.tensor_single_ext fun v k => by
      simp only [LinearMap.comp_apply, LinearMap.id_apply, TensorProduct.lift.tmul,
        LinearMap.coe_mk, AddHom.coe_mk, LinearMap.sum_apply, LinearMap.smulRight_apply,
        LinearMap.proj_apply, LinearEquiv.coe_toLinearMap, StandardModule.equiv_single,
        Pi.single_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ,
        ↓reduceIte, LinearMap.flip_apply, TensorProduct.mk_apply]
      rw [Finset.sum_eq_single k]
      · congr 1
        apply Subtype.ext
        change h.invChoose k • E R (k.1 * d) (weightProj R (stepWeight d a k) (F R (k.1 * d) v.1)) =
          v.1
        rw [weightProj_apply_of_mem (F_step_mem k v.2), h.E_F_on_top k v.2, smul_smul,
          h.invChoose_mul, one_smul]
      · intro j _ hjk
        refine (congrArg (· ⊗ₜ[R] StandardModule.single R a j 1) (Subtype.ext ?_)).trans
          (TensorProduct.zero_tmul (weightSpace R M ((a * d : ℕ) : ℤ)) _)
        change h.invChoose j • E R (j.1 * d) (weightProj R (stepWeight d a j)
          (F R (k.1 * d) v.1)) = 0
        rw [weightProj_apply_of_ne (h.stepWeight_ne hjk) (F_step_mem k v.2), map_zero, smul_zero]
      · exact fun hk => (hk (Finset.mem_univ k)).elim)
    (LinearMap.ext fun ⟨_, y, rfl⟩ => Subtype.ext <| by
      simp only [LinearMap.comp_apply, LinearMap.id_apply, LinearMap.sum_apply, map_sum,
        LinearMap.flip_apply, TensorProduct.mk_apply, TensorProduct.lift.tmul, LinearMap.coe_mk,
        AddHom.coe_mk, LinearMap.smulRight_apply, LinearMap.proj_apply, LinearEquiv.coe_toLinearMap,
        StandardModule.equiv_single, Pi.single_apply, ite_smul, one_smul, zero_smul,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, LinearMap.codRestrict_apply,
        LinearMap.smul_apply]
      change h.rangeSubmodule.toSubmodule.subtype _ = h.proj y
      rw [map_sum]
      simp_rw [map_smul]
      change ∑ k : Fin (a + 1), h.invChoose k •
        F R (k.1 * d) (E R (k.1 * d) (weightProj R (stepWeight d a k) (h.proj y))) = h.proj y
      simpa only [proj, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply,
        Module.End.mul_apply] using LinearMap.congr_fun h.isIdempotentElem_proj y)

theorem rangeEquiv_symm_tmul_single (v : weightSpace R M ((a * d : ℕ) : ℤ)) (k : Fin (a + 1)) :
    (h.rangeEquiv.symm (v ⊗ₜ[R] StandardModule.single R a k 1) : M) = F R (k.1 * d) v.1 := by
  simp [rangeEquiv, StandardModule.equiv_single, Pi.single_apply]

/-- Intertwining criterion for `rangeEquiv` on `rangeSubmodule` and `StandardModule`. -/
theorem rangeEquiv_intertwine_of_single {T : Module.End R h.rangeSubmodule}
    {S : Module.End R (StandardModule R a)}
    (hTS : ∀ (v : weightSpace R M ((a * d : ℕ) : ℤ)) (k : Fin (a + 1)),
      (T (h.rangeEquiv.symm (v ⊗ₜ[R] StandardModule.single R a k 1)) : M) =
        (h.rangeEquiv.symm (v ⊗ₜ[R] S (StandardModule.single R a k 1)) : M)) :
    h.rangeEquiv.toLinearMap ∘ₗ T = LinearMap.lTensor _ S ∘ₗ h.rangeEquiv.toLinearMap := by
  have hsym : T ∘ₗ h.rangeEquiv.symm.toLinearMap =
      h.rangeEquiv.symm.toLinearMap ∘ₗ LinearMap.lTensor _ S :=
    StandardModule.tensor_single_ext fun v k => Subtype.ext <| by
      simpa [LinearMap.comp_apply, LinearMap.lTensor_tmul] using hTS v k
  exact LinearMap.ext fun x => h.rangeEquiv.symm.injective <| by
    simpa [LinearMap.comp_apply] using LinearMap.congr_fun hsym (h.rangeEquiv x)

theorem rangeEquiv_intertwine_F_mul (m : ℕ) :
    h.rangeEquiv.toLinearMap ∘ₗ F R (M := h.rangeSubmodule) (m * d) =
      LinearMap.lTensor _ (F R (M := StandardModule R a) m) ∘ₗ h.rangeEquiv.toLinearMap :=
  h.rangeEquiv_intertwine_of_single fun v k => by
    simp only [Submodule.coe_F, h.rangeEquiv_symm_tmul_single, StandardModule.F_single]
    have hFm := LinearMap.congr_fun (DistSl2Module.F_mul (R := R) (M := M) (m * d) (k.1 * d)) v.1
    simp only [Module.End.mul_apply, LinearMap.smul_apply] at hFm
    rw [hFm, ← add_mul, add_comm m k.1, ← Nat.cast_smul_eq_nsmul R, h.choose_mul_eq]
    by_cases hkm : k.1 + m ≤ a
    · simp only [hkm, ↓reduceDIte, TensorProduct.tmul_smul, map_nsmul, Nat.cast_smul_eq_nsmul]
      change _ = (k.1 + m).choose m • (h.rangeEquiv.symm _ : M)
      rw [h.rangeEquiv_symm_tmul_single]
    · simp only [hkm, ↓reduceDIte, TensorProduct.tmul_zero, map_zero]
      rw [h.weightBound.eq_zero_of_mem (DistSl2Module.F_mapsTo (R := R) ((k.1 + m) * d) _ v.1 v.2)
        (lt_abs.mpr (Or.inr (by
          push_cast
          nlinarith [h.d_pos]))), smul_zero]
      rfl

theorem rangeEquiv_intertwine_E_mul (m : ℕ) :
    h.rangeEquiv.toLinearMap ∘ₗ E R (M := h.rangeSubmodule) (m * d) =
      LinearMap.lTensor _ (E R (M := StandardModule R a) m) ∘ₗ h.rangeEquiv.toLinearMap :=
  h.rangeEquiv_intertwine_of_single fun v k => by
    simp only [Submodule.coe_E, h.rangeEquiv_symm_tmul_single, StandardModule.E_single]
    by_cases hmk : m ≤ k.1
    · have hEF := h.weightBound.E_F_eq_single_term (a := m * d) (b := k.1 * d) v.2 (by
        rw [Nat.min_eq_left (Nat.mul_le_mul_right d hmk), Nat.sub_self]
        omega)
      rw [Nat.min_eq_left (Nat.mul_le_mul_right d hmk), Nat.sub_self, E_zero_apply, ← Nat.sub_mul,
        show ((a * d : ℕ) : ℤ) + ((m * d : ℕ) : ℤ) - ((k.1 * d : ℕ) : ℤ) =
          (((a - (k.1 - m)) * d : ℕ) : ℤ) by
          zify [hmk, show k.1 - m ≤ a by omega]
          ring,
        Ring.choose_natCast, ← Int.cast_smul_eq_zsmul R, Int.cast_natCast, h.choose_mul_eq] at hEF
      simp only [hmk, ↓reduceDIte, TensorProduct.tmul_smul, map_nsmul, hEF, Nat.cast_smul_eq_nsmul]
      change _ = (a - (k.1 - m)).choose m • (h.rangeEquiv.symm _ : M)
      rw [h.rangeEquiv_symm_tmul_single]
    · simp only [hmk, ↓reduceDIte, TensorProduct.tmul_zero, map_zero]
      have hlt : k.1 * d < m * d := Nat.mul_lt_mul_of_pos_right (by omega) h.d_pos
      simpa [Nat.min_eq_right hlt.le, h.weightBound.eq_zero_of_mem
        (DistSl2Module.E_mapsTo (R := R) (m * d - k.1 * d) _ v.1 v.2)
        (lt_abs.mpr (Or.inl (by omega)))] using
        h.weightBound.E_F_eq_single_term (a := m * d) (b := k.1 * d) v.2 (by
          rw [Nat.min_eq_right hlt.le]
          omega)

theorem rangeEquiv_intertwine_weightProj_mul (ν : ℤ) :
    h.rangeEquiv.toLinearMap ∘ₗ weightProj R (M := h.rangeSubmodule) (ν * (d : ℤ)) =
      LinearMap.lTensor _ (weightProj R (M := StandardModule R a) ν) ∘ₗ h.rangeEquiv.toLinearMap :=
  h.rangeEquiv_intertwine_of_single fun v k => by
    rw [Submodule.coe_weightProj, h.rangeEquiv_symm_tmul_single]
    rcases eq_or_ne ν ((a : ℤ) - 2 * (k.1 : ℤ)) with rfl | hne
    · rw [weightProj_apply_of_mem (F_step_mem k v.2),
        weightProj_apply_of_mem (StandardModule.single_mem_weightSpace R a k 1),
        h.rangeEquiv_symm_tmul_single]
    · have hne' : ν * (d : ℤ) ≠ stepWeight d a k := fun heq =>
        hne (mul_right_cancel₀ (Nat.cast_ne_zero.mpr (Nat.ne_of_gt h.d_pos)) heq)
      rw [weightProj_apply_of_ne hne' (F_step_mem k v.2),
        weightProj_apply_of_ne hne (StandardModule.single_mem_weightSpace R a k 1),
        TensorProduct.tmul_zero, map_zero]
      rfl

theorem weightProj_range_eq_zero_of_not_dvd {μ : ℤ} (hμ : ¬ ((d : ℤ) ∣ μ)) :
    weightProj R (M := h.rangeSubmodule) μ = 0 := by
  have h0 := h.rangeEquiv_intertwine_of_single
    (T := weightProj R (M := h.rangeSubmodule) μ) (S := 0) fun v k => by
      rw [Submodule.coe_weightProj, h.rangeEquiv_symm_tmul_single,
        weightProj_apply_of_ne (fun heq => hμ ⟨_, by rw [heq, stepWeight, mul_comm]⟩)
          (F_step_mem k v.2)]
      simp
  exact LinearMap.ext fun x => h.rangeEquiv.injective (by
    simpa [LinearMap.comp_apply] using LinearMap.congr_fun h0 x)

theorem rangeEquiv_intertwine_unipNilp :
    h.rangeEquiv.toLinearMap ∘ₗ unipNilp R (M := h.rangeSubmodule) =
      LinearMap.lTensor _ (unipNilp R (M := StandardModule R a)) ∘ₗ h.rangeEquiv.toLinearMap := by
  have hl : LinearMap.lTensor (weightSpace R M ((a * d : ℕ) : ℤ))
      (∑ m ∈ Finset.range a, F R (M := StandardModule R a) m.succ) =
      ∑ m ∈ Finset.range a, LinearMap.lTensor _ (F R (M := StandardModule R a) m.succ) :=
    TensorProduct.ext' fun v n => by simp [LinearMap.sum_apply, TensorProduct.tmul_sum]
  rw [(h.rangeSubmodule.hasWeightBound h.weightBound).unipNilp_eq_sum,
    (StandardModule.hasWeightBound R a).unipNilp_eq_sum, hl]
  ext x
  simp only [LinearMap.comp_apply, LinearMap.sum_apply, LinearEquiv.coe_toLinearMap, map_sum]
  rw [Finset.sum_range_mul_of_not_dvd h.d_pos fun r hr => by
    have hx : F R (M := h.rangeSubmodule) r.succ x = 0 := Subtype.ext <| by
      obtain ⟨y, hy⟩ := x.2
      simpa [hy] using LinearMap.congr_fun (h.F_comp_proj_eq_zero_of_not_dvd hr) y
    rw [hx, map_zero]]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [show ((m + 1) * d - 1).succ = m.succ * d by
    rw [Nat.succ_eq_add_one, Nat.sub_add_cancel (Nat.mul_pos (Nat.succ_pos m) h.d_pos)]]
  exact LinearMap.congr_fun (h.rangeEquiv_intertwine_F_mul m.succ) x

omit h

/-- `StepSplitData R M 1 a` from `HasWeightBound R M a` and `IsUnit ((a.factorial : ℕ) : R)`. -/
theorem of_factorial_isUnit {a : ℕ} (hB : HasWeightBound R M a)
    (hunit : IsUnit ((a.factorial : ℕ) : R)) : StepSplitData R M 1 a where
  d_pos := Nat.one_pos
  weightBound := by simpa only [mul_one] using hB
  isUnit_choose k hk := isUnit_of_dvd_unit (Nat.cast_dvd_cast
    ⟨k.factorial * (a - k).factorial, by
      rw [← mul_assoc, Nat.choose_mul_factorial_mul_factorial hk]⟩) hunit
  F_eq_zero_of_not_dvd r hr := (hr (one_dvd r)).elim
  E_eq_zero_of_not_dvd r hr := (hr (one_dvd r)).elim
  choose_mul_eq _ _ := by simp only [mul_one]

theorem ker_hasWeightBound_sub_one {a : ℕ} (h1 : StepSplitData R M 1 a) (ha : 1 ≤ a) :
    HasWeightBound R h1.kerSubmodule (a - 1) := fun μ hμ =>
  eq_bot_iff.mpr fun x hx => Subtype.ext <| by
    have hxM : x.1 ∈ weightSpace R M μ := hx
    by_cases hgt : (a : ℤ) < |μ|
    · exact h1.weightBound.eq_zero_of_mem hxM (by simpa only [mul_one] using hgt)
    · have habs : |μ| = (a : ℤ) := by omega
      have hker : h1.proj x.1 = 0 := LinearMap.mem_ker.mp x.2
      rcases (abs_eq (Nat.cast_nonneg a)).mp habs with rfl | rfl
      · exact (show x.1 = h1.proj x.1 by simpa only [Fin.val_zero, zero_mul, F_zero_apply] using
          (h1.proj_F_on_top 0 (by simpa only [mul_one] using hxM)).symm).trans hker
      · have hB1 : HasWeightBound R M a := by simpa only [mul_one] using h1.weightBound
        have hFE : F R a (E R a x.1) = x.1 :=
          congrArg Subtype.val (hB1.weightSpaceEquivNeg.apply_symm_apply ⟨x.1, hxM⟩)
        have hE : E R a x.1 ∈ weightSpace R M ((a * 1 : ℕ) : ℤ) := by
          simpa [two_mul] using DistSl2Module.E_mapsTo (R := R) a (-(a : ℤ)) x.1 hxM
        exact (show x.1 = h1.proj x.1 by
          simpa only [mul_one, hFE] using (h1.proj_F_on_top ⟨a, by omega⟩ hE).symm).trans hker

end StepSplitData

section Theorem1

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] [DistSl2Module R M]

/-- Transport an `IsotypicEquiv` along equivariant module and multiplicity equivalences. -/
noncomputable def isotypicEquiv_transport {M₁ M₂ V₁ V₂ N : Type*}
    [AddCommGroup M₁] [Module R M₁] [DistSl2Module R M₁]
    [AddCommGroup M₂] [Module R M₂] [DistSl2Module R M₂]
    [AddCommGroup V₁] [Module R V₁] [AddCommGroup V₂] [Module R V₂]
    [AddCommGroup N] [Module R N] [DistSl2Module R N]
    (eM : M₁ ≃ₗ[R] M₂) (eV : V₁ ≃ₗ[R] V₂) (e : IsotypicEquiv R M₁ V₁ N)
    (heM : IsHom R eM.toLinearMap) :
    IsotypicEquiv R M₂ V₂ N :=
  have htr : ∀ {A₁ : Module.End R M₁} {A₂ : Module.End R M₂} {A₃ : Module.End R N},
      eM.toLinearMap ∘ₗ A₁ = A₂ ∘ₗ eM.toLinearMap →
      e.toLinearEquiv.toLinearMap ∘ₗ A₁ = LinearMap.lTensor V₁ A₃ ∘ₗ e.toLinearEquiv.toLinearMap →
      (eM.symm.trans (e.toLinearEquiv.trans (LinearEquiv.rTensor N eV))).toLinearMap ∘ₗ A₂ =
        LinearMap.lTensor V₂ A₃ ∘ₗ
          (eM.symm.trans (e.toLinearEquiv.trans (LinearEquiv.rTensor N eV))).toLinearMap :=
    fun {A₁ _ A₃} h12 h13 => LinearMap.ext fun x => by
      have h1 := LinearMap.congr_fun h12 (eM.symm x)
      have h2 := LinearMap.congr_fun h13 (eM.symm x)
      have hr := LinearMap.congr_fun (show (LinearEquiv.rTensor N eV).toLinearMap ∘ₗ
          LinearMap.lTensor V₁ A₃ = LinearMap.lTensor V₂ A₃ ∘ₗ
          (LinearEquiv.rTensor N eV).toLinearMap from TensorProduct.ext' fun _ _ => rfl)
        (e.toLinearEquiv (eM.symm x))
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.trans_apply,
        LinearEquiv.apply_symm_apply] at h1 h2 hr ⊢
      rw [← hr, ← h2, ← LinearEquiv.symm_apply_apply eM (A₁ (eM.symm x)), h1]
  ⟨eM.symm.trans (e.toLinearEquiv.trans (LinearEquiv.rTensor N eV)),
    fun μ => htr (heM.map_weightProj μ) (e.map_weightProj μ),
    fun r => htr (heM.map_E r) (e.map_E r), fun r => htr (heM.map_F r) (e.map_F r)⟩

/-- Specialize `StepSplitData.rangeEquiv` at `d = 1` to `rangeSubmodule ≃ V_a ⊗ L(a)`. -/
noncomputable def StepSplitData.rangeIsotypicEquiv {a : ℕ} (h1 : StepSplitData R M 1 a) :
    IsotypicEquiv R h1.rangeSubmodule (weightSpace R h1.rangeSubmodule (a : ℤ))
      (StandardModule R a) :=
  let eRaw : IsotypicEquiv R h1.rangeSubmodule (weightSpace R M ((a * 1 : ℕ) : ℤ))
      (StandardModule R a) :=
    ⟨h1.rangeEquiv, fun μ => by simpa only [Nat.cast_one, mul_one] using
      h1.rangeEquiv_intertwine_weightProj_mul μ,
      fun r => by simpa only [mul_one] using h1.rangeEquiv_intertwine_E_mul r,
      fun r => by simpa only [mul_one] using h1.rangeEquiv_intertwine_F_mul r⟩
  let eV : weightSpace R M ((a * 1 : ℕ) : ℤ) ≃ₗ[R] weightSpace R h1.rangeSubmodule (a : ℤ) :=
    (Submodule.weightSpaceEquivOfLe h1.weightSpace_top_le_range).symm.trans
      (LinearEquiv.ofEq _ _ (by simp only [mul_one]))
  isotypicEquiv_transport (LinearEquiv.refl R _) eV eRaw IsHom.id

/-- Transport an `IsotypicEquiv` on a nested submodule `W ≤ S` to `W.map S.subtype_isHom ≤ M`. -/
noncomputable def Submodule.mapSubtypeIsotypicEquiv (S : DistSl2.Submodule R M)
    (W : DistSl2.Submodule R S) {μ : ℤ} {N : Type*} [AddCommGroup N] [Module R N]
    [DistSl2Module R N] (e : IsotypicEquiv R W (weightSpace R W μ) N) :
    IsotypicEquiv R (W.map S.subtype_isHom) (weightSpace R (W.map S.subtype_isHom) μ) N :=
  let eM : W ≃ₗ[R] W.map S.subtype_isHom :=
    _root_.Submodule.equivMapOfInjective S.toSubmodule.subtype S.toSubmodule.injective_subtype
      W.toSubmodule
  have hcoe : ∀ x : W, ((eM x : W.map S.subtype_isHom) : M) = x.1.1 := fun _ => rfl
  let eV : weightSpace R W μ ≃ₗ[R] weightSpace R (W.map S.subtype_isHom) μ :=
    LinearEquiv.ofLinearMap
      { toFun := fun v => ⟨eM v.1, v.2⟩
        map_add' := fun _ _ => Subtype.ext (map_add eM _ _)
        map_smul' := fun _ _ => Subtype.ext (map_smul eM _ _) }
      { toFun := fun v => ⟨eM.symm v.1, show (eM.symm v.1).1.1 ∈ weightSpace R M μ by
          have hv : v.1.1 ∈ weightSpace R M μ := v.2
          simpa only [← hcoe, LinearEquiv.apply_symm_apply] using hv⟩
        map_add' := fun _ _ => Subtype.ext (map_add eM.symm _ _)
        map_smul' := fun _ _ => Subtype.ext (map_smul eM.symm _ _) }
      (LinearMap.ext fun _ => Subtype.ext (eM.apply_symm_apply _))
      (LinearMap.ext fun _ => Subtype.ext (eM.symm_apply_apply _))
  isotypicEquiv_transport eM eV e
    ⟨fun ν => LinearMap.ext fun x => Subtype.ext <| by
      change (weightProj R (M := W) ν x).1.1 =
        (weightProj R (M := W.map S.subtype_isHom) ν (eM x)).1
      rw [W.coe_weightProj, S.coe_weightProj, (W.map S.subtype_isHom).coe_weightProj]
      rfl,
      fun _ => rfl, fun _ => rfl⟩

omit [DistSl2Module R M] in
private theorem isInternal_finLastCases {n : ℕ} {S T : _root_.Submodule R M}
    (hST : IsCompl S T) {W : Fin (n + 1) → _root_.Submodule R T} (hW : DirectSum.IsInternal W) :
    DirectSum.IsInternal (Fin.lastCases S (fun j => (W j).map T.subtype) :
      Fin (n + 2) → _root_.Submodule R M) := by
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top] at hW ⊢
  let U : Fin (n + 2) → _root_.Submodule R M := Fin.lastCases S (fun j => (W j).map T.subtype)
  have hsup : ⨆ j : Fin (n + 1), (W j).map T.subtype = T := by
    rw [← _root_.Submodule.map_iSup, hW.2, _root_.Submodule.map_top, _root_.Submodule.range_subtype]
  refine ⟨iSupIndep_def.mpr fun a => Fin.lastCases ?_ (fun j => ?_) a,
    eq_top_iff.mpr <| hST.sup_eq_top ▸ sup_le (le_iSup_of_le (Fin.last (n + 1)) (by simp))
      (hsup.ge.trans (iSup_le fun j => le_iSup_of_le j.castSucc (by simp)))⟩
  · simpa [U] using hST.disjoint.mono_right (iSup₂_le fun b hb => Fin.lastCases
      (fun h => (h rfl).elim) (fun j _ => by
        simpa [U] using (le_iSup (fun i => (W i).map T.subtype) j).trans hsup.le) b hb)
  · refine _root_.Submodule.disjoint_def.mpr fun x hx1 hx2 => ?_
    have hmem : (⨆ b : Fin (n + 2), ⨆ (_ : b ≠ j.castSucc), U b) ≤
        S ⊔ _root_.Submodule.map T.subtype (⨆ (i : Fin (n + 1)) (_ : i ≠ j), W i) :=
      iSup₂_le fun b hb => Fin.lastCases (fun _ => by simp [U]) (fun i hi => by
        simpa [U, _root_.Submodule.map_iSup] using (le_iSup₂_of_le
          (f := fun (l : Fin (n + 1)) (_ : l ≠ j) => (W l).map T.subtype)
          i (fun h => hi (congrArg Fin.castSucc h)) le_rfl).trans le_sup_right) b hb
    obtain ⟨y, hy, z, ⟨w', hw', rfl⟩, rfl⟩ := _root_.Submodule.mem_sup.mp (hmem hx2)
    obtain ⟨w, hw, heq⟩ : y + w'.1 ∈ (W j).map T.subtype := by
      simpa only [U, Fin.lastCases_castSucc, _root_.Submodule.subtype_apply] using hx1
    have heq' : w.1 = y + w'.1 := heq
    have hy0 : y = 0 := _root_.Submodule.disjoint_def.mp hST.disjoint y hy
      (by simpa [heq'] using sub_mem w.2 w'.2)
    subst hy0
    rw [zero_add] at heq' ⊢
    exact heq'.symm.trans (congrArg Subtype.val
      (_root_.Submodule.disjoint_def.mp (iSupIndep_def.mp hW.1 j) w hw (Subtype.ext heq' ▸ hw')))

/-- Canonical `L(a)`-isotypic decomposition of any `DistSl2Module R M` with `HasWeightBound R M B`
and `IsUnit ((B.factorial : ℕ) : R)` (by induction on `B`, no `[Field]` or `[Module.Finite]`). -/
theorem exists_isInternal_isotypic_of_weightBound {B : ℕ}
    (hB : HasWeightBound R M B) (hunit : IsUnit ((B.factorial : ℕ) : R)) :
    ∃ U : Fin (B + 1) → DistSl2.Submodule R M,
      DirectSum.IsInternal (fun a => (U a).toSubmodule) ∧
      (∀ a : Fin (B + 1),
        Nonempty (IsotypicEquiv R (U a) (weightSpace R (U a) (a.1 : ℤ)) (StandardModule R a.1))) ∧
      (∀ c : ℤ, HasWeightParity R M c → ∀ a : Fin (B + 1), (a.1 : ℤ) % 2 ≠ c % 2 →
        (U a).toSubmodule = ⊥) := by
  induction B generalizing M with
  | zero =>
    let h0 := StepSplitData.of_factorial_isUnit hB hunit
    have htop : h0.rangeSubmodule.toSubmodule = ⊤ := eq_top_iff.mpr fun x _ => by
      refine ⟨x, LinearMap.congr_fun (linearMap_ext_of_weightSpace (f := h0.proj)
        (g := LinearMap.id) fun μ v hv => ?_) x⟩
      rcases eq_or_ne μ 0 with rfl | hne
      · simpa using h0.proj_F_on_top 0 hv
      · rw [hB.eq_zero_of_mem hv (by simpa using abs_pos.mpr hne), map_zero, map_zero]
    refine ⟨fun _ => h0.rangeSubmodule, ?_, fun a => Fin.eq_zero a ▸ ⟨h0.rangeIsotypicEquiv⟩,
      fun c hpar a ha => ?_⟩
    · rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
      exact ⟨iSupIndep_def.mpr fun i => disjoint_bot_right.mono_right (iSup₂_le fun j hj =>
        (hj (Fin.ext (by omega))).elim), eq_top_iff.mpr fun _ _ =>
        _root_.Submodule.mem_iSup_of_mem 0 (htop.symm ▸ trivial)⟩
    · rw [Fin.eq_zero a] at ha
      rw [show h0.rangeSubmodule.toSubmodule = LinearMap.range h0.proj from rfl,
        h0.range_proj_eq_iSup, mul_one, Nat.cast_zero, hpar 0 ha]
      simp
  | succ n ih =>
    let h1 := StepSplitData.of_factorial_isUnit hB hunit
    obtain ⟨W, hWint, hWiso, hWpar⟩ := ih (h1.ker_hasWeightBound_sub_one (Nat.succ_pos n))
      (isUnit_of_dvd_unit (Nat.cast_dvd_cast (Nat.factorial_dvd_factorial (Nat.le_succ n))) hunit)
    let U : Fin (n + 2) → DistSl2.Submodule R M :=
      Fin.lastCases h1.rangeSubmodule (fun j => (W j).map h1.kerSubmodule.subtype_isHom)
    refine ⟨U, ?_, fun a => Fin.lastCases ?_ (fun j => ?_) a,
      fun c hpar a ha => Fin.lastCases (fun ha => ?_) (fun j ha => ?_) a ha⟩
    · convert isInternal_finLastCases h1.isCompl hWint using 1
      funext a
      exact Fin.lastCases (by simp [U, StepSplitData.rangeSubmodule, Submodule.range])
        (fun j => by
          simp only [U, Fin.lastCases_castSucc, Submodule.map]
          rfl) a
    · generalize hS : U (Fin.last (n + 1)) = S
      simp only [U, Fin.lastCases_last] at hS
      subst hS
      exact ⟨h1.rangeIsotypicEquiv⟩
    · generalize hS : U j.castSucc = S
      simp only [U, Fin.lastCases_castSucc] at hS
      subst hS
      exact (hWiso j).map (h1.kerSubmodule.mapSubtypeIsotypicEquiv (W j))
    · simp only [U, Fin.lastCases_last, Fin.val_last] at ha ⊢
      rw [show h1.rangeSubmodule.toSubmodule = LinearMap.range h1.proj from rfl,
        h1.range_proj_eq_iSup, mul_one, hpar ((n + 1 : ℕ) : ℤ) ha]
      simp
    · simp only [U, Fin.lastCases_castSucc, Fin.val_castSucc, Submodule.map] at ha ⊢
      rw [hWpar c (h1.kerSubmodule.hasWeightParity hpar) j ha, _root_.Submodule.map_bot]

/-- Single `BottomLayer (unipNilp R)` parity theorem for weight-bounded `DistSl2Module`s. -/
theorem subsingleton_bottomLayer_unipNilp_of_weightBound {B : ℕ} {c : ℤ}
    (hB : HasWeightBound R M B) (hunit : IsUnit ((B.factorial : ℕ) : R))
    (hpar : HasWeightParity R M c) {k : ℕ} (hk : B < k ∨ (k : ℤ) % 2 ≠ c % 2) :
    Subsingleton (Module.End.BottomLayer (unipNilp R (M := M)) k) := by
  obtain ⟨U, hint, hiso, hUpar⟩ := exists_isInternal_isotypic_of_weightBound hB hunit
  refine (Module.End.BottomLayer.equivDirectSumOfIsInternal (unipNilp R (M := M)) hint
    (fun a _ hx => (U a).unipNilp_mem hB hx) k).toEquiv.subsingleton_congr.mpr ?_
  have : ∀ a : Fin (B + 1), Subsingleton (Module.End.BottomLayer ((unipNilp R (M := M)).restrict
      (fun _ hx => (U a).unipNilp_mem hB hx)) k) := fun a => by
    rw [← (U a).unipNilp_eq_restrict hB]
    obtain ⟨ea⟩ := hiso a
    refine (ea.bottomLayerEquiv (StandardModule.hasWeightBound R a.1) k).toEquiv.subsingleton_congr
      |>.mpr ?_
    rcases eq_or_ne k a.1 with rfl | hne
    · have : Subsingleton (U a) := _root_.Submodule.subsingleton_iff_eq_bot.mpr
        (hUpar c hpar a (hk.elim (fun _ => by omega) id))
      infer_instance
    · exact StandardModule.subsingleton_bottomLayer_tensor
        (isUnit_of_dvd_unit (Nat.cast_dvd_cast (Nat.factorial_dvd_factorial (by omega))) hunit) hne
  infer_instance

end Theorem1

end DistSl2
