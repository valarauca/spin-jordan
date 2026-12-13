/-
Copyright (c) 2026 Spin-Jordan Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ForMathlib.LinearAlgebra.End.GradedNilpotentLayer
import ForMathlib.RepresentationTheory.SL2.WeightSpaceExact

/-!
# Ascending Weight Grading and Universal Top-Two-Layer `Dist(SL₂)` Regularity

1. Ascending `Fin (n + 1)` weight grading `DistSl2.weightDirectSumEquiv` (composed directly from
   `weightEquivFinOfBoundParity`), `proj_F_one_pow_incl_coe`, `lowersGradeBy_F`,
   `strictlyLowersGrade_unipNilp`, `agreesOnStepOne_unipNilp_F_one`, unconditional highest-weight
   `E_F_eq_self_of_E_eq_zero`, and `HasWeightBound.E_mul_F_sub_one_eq_E_one`.
2. Universal `[Ring R]` top-two-layer regularity `DistSl2.IsTopWeightRegular`: reduces
   `GradedLowering.IsTopLayerRegular` to single-step `Surjective E_topSubTwo` and
   `Injective F_top`, deriving `hasPrincipalLayerFinranks` and natural
   `bottomLayerSubTwoEquiv : BottomLayer (unipNilp R) (n - 2) ≃ₗ[R] ker E_topSubTwo ⧸ range F_top`.
-/

open scoped DirectSum TensorProduct

namespace DistSl2

/-! ### Section 1: Ascending Weight Grading and Kostant Identities -/

section WeightGradingAndKostant

variable {R X : Type*} [Ring R] [AddCommGroup X] [Module R X] [DistSl2Module R X]

/-- Ascending `Fin (n + 1)` direct-sum weight grading (`k ↦ weight 2 * k - n`), built directly from
`weightEquivFinOfBoundParity` via `Fin.revPerm`. -/
noncomputable def weightDirectSumEquiv {n : ℕ} (hB : HasWeightBound R X n)
    (hpar : HasWeightParity R X n) :
    X ≃ₗ[R] ⨁ k : Fin (n + 1), ↥(weightSpace R X (2 * (k.1 : ℤ) - (n : ℤ))) :=
  ((weightEquivFinOfBoundParity hB hpar).trans <|
    (LinearEquiv.piCongrLeft' R
        (fun j : Fin (n + 1) => ↥(weightSpace R X ((n : ℤ) - 2 * (j.1 : ℤ)))) Fin.revPerm).trans <|
      LinearEquiv.piCongrRight fun k => weightSpaceCongr (by
        simp only [Fin.revPerm_symm, Fin.revPerm_apply, Fin.val_rev]
        omega)).trans
    (DirectSum.linearEquivFunOnFintype R _ _).symm

@[simp] theorem proj_weightDirectSumEquiv_coe {n : ℕ} (hB : HasWeightBound R X n)
    (hpar : HasWeightParity R X n) (k : Fin (n + 1)) (x : X) :
    (Module.End.GradedLowering.proj (weightDirectSumEquiv hB hpar) k x : X) =
      weightProj R (2 * (k.1 : ℤ) - (n : ℤ)) x := by
  change weightProj R ((n : ℤ) - 2 * (k.rev.1 : ℤ)) x = _
  rw [show (n : ℤ) - 2 * (k.rev.1 : ℤ) = 2 * (k.1 : ℤ) - (n : ℤ) by
    simp only [Fin.val_rev]
    omega]

theorem gradeWeight_last (n : ℕ) :
    2 * ((Fin.last n).1 : ℤ) - (n : ℤ) = (n : ℤ) := by
  simp only [Fin.val_last]
  omega

theorem gradeWeight_pred {n : ℕ} (hn : 2 ≤ n) :
    2 * ((⟨n - 1, by omega⟩ : Fin (n + 1)).1 : ℤ) - (n : ℤ) = ((n - 2 : ℕ) : ℤ) := by
  dsimp
  omega

@[simp] theorem incl_weightDirectSumEquiv {n : ℕ} (hB : HasWeightBound R X n)
    (hpar : HasWeightParity R X n) (k : Fin (n + 1))
    (v : ↥(weightSpace R X (2 * (k.1 : ℤ) - (n : ℤ)))) :
    Module.End.GradedLowering.incl (weightDirectSumEquiv hB hpar) k v = v.1 := by
  refine Module.End.GradedLowering.ext_of_proj (weightDirectSumEquiv hB hpar) fun j =>
    Subtype.ext ?_
  rcases eq_or_ne j k with rfl | hne
  · rw [Module.End.GradedLowering.proj_incl_same, proj_weightDirectSumEquiv_coe,
      weightProj_apply_of_mem v.2]
  · rw [Module.End.GradedLowering.proj_incl_ne _ hne, _root_.Submodule.coe_zero,
      proj_weightDirectSumEquiv_coe,
      weightProj_apply_of_ne (fun h => hne (Fin.ext (by omega))) v.2]

/-- Leading action of `(F R 1) ^ r` on the ascending `Fin (n + 1)` weight grading:
`(proj j ∘ₗ (F R 1) ^ r ∘ₗ incl k) v = r! • F R r v` whenever `j.1 + r = k.1`. -/
theorem proj_F_one_pow_incl_coe {n r : ℕ} (hB : HasWeightBound R X n)
    (hpar : HasWeightParity R X n) {k j : Fin (n + 1)} (hkj : j.1 + r = k.1)
    (v : ↥(weightSpace R X (2 * (k.1 : ℤ) - (n : ℤ)))) :
    ((Module.End.GradedLowering.proj (weightDirectSumEquiv hB hpar) j ∘ₗ
        ((F R 1) ^ r) ∘ₗ
        Module.End.GradedLowering.incl (weightDirectSumEquiv hB hpar) k) v : X) =
      r.factorial • F R r v.1 := by
  simp only [LinearMap.comp_apply, proj_weightDirectSumEquiv_coe, incl_weightDirectSumEquiv,
    F_one_pow, LinearMap.smul_apply]
  have hm := nsmul_mem (DistSl2Module.F_mapsTo r _ v.1 v.2) r.factorial
  rw [show 2 * (k.1 : ℤ) - (n : ℤ) - 2 * (r : ℤ) = 2 * (j.1 : ℤ) - (n : ℤ) by omega] at hm
  exact weightProj_apply_of_mem hm

/-- `F R r` is homogeneous of degree `-r` on the ascending `Fin (n + 1)` weight grading. -/
theorem lowersGradeBy_F {n : ℕ} (hB : HasWeightBound R X n) (hpar : HasWeightParity R X n)
    (r : ℕ) : Module.End.GradedLowering.LowersGradeBy (weightDirectSumEquiv hB hpar) r (F R r) :=
  fun k j hkj => LinearMap.ext fun v => Subtype.ext <| by
    simp only [LinearMap.comp_apply, LinearMap.zero_apply, _root_.Submodule.coe_zero,
      proj_weightDirectSumEquiv_coe, incl_weightDirectSumEquiv]
    exact weightProj_apply_of_ne (by omega) (DistSl2Module.F_mapsTo r _ v.1 v.2)

theorem strictlyLowersGrade_unipNilp {n : ℕ} (hB : HasWeightBound R X n)
    (hpar : HasWeightParity R X n) :
    Module.End.GradedLowering.StrictlyLowersGrade (weightDirectSumEquiv hB hpar) (unipNilp R) :=
  fun k j hkj => LinearMap.ext fun v => Subtype.ext <| by
    simp only [LinearMap.comp_apply, LinearMap.zero_apply, _root_.Submodule.coe_zero,
      proj_weightDirectSumEquiv_coe, incl_weightDirectSumEquiv]
    rw [hB.unipNilp_eq_sum, LinearMap.sum_apply, map_sum]
    exact Finset.sum_eq_zero fun r _ => by
      have h := congrArg Subtype.val <| LinearMap.congr_fun
        ((lowersGradeBy_F hB hpar (r + 1)).strictlyLowersGrade _ (Nat.succ_pos r) k j hkj) v
      simpa only [LinearMap.comp_apply, LinearMap.zero_apply, _root_.Submodule.coe_zero,
        proj_weightDirectSumEquiv_coe, incl_weightDirectSumEquiv] using h

theorem agreesOnStepOne_unipNilp_F_one {n : ℕ} (hB : HasWeightBound R X n)
    (hpar : HasWeightParity R X n) :
    Module.End.GradedLowering.AgreesOnStepOne (weightDirectSumEquiv hB hpar) (unipNilp R) (F R 1) :=
  fun k j hkj => LinearMap.ext fun v => Subtype.ext <| by
    simp only [LinearMap.comp_apply, proj_weightDirectSumEquiv_coe, incl_weightDirectSumEquiv]
    rw [hB.unipNilp_eq_sum, LinearMap.sum_apply, map_sum, Finset.sum_eq_single 0]
    · intro r _ hr
      have h := congrArg Subtype.val <|
        LinearMap.congr_fun (lowersGradeBy_F hB hpar (r + 1) k j (by omega)) v
      simpa only [LinearMap.comp_apply, LinearMap.zero_apply, _root_.Submodule.coe_zero,
        proj_weightDirectSumEquiv_coe, incl_weightDirectSumEquiv] using h
    · exact fun h0 => absurd (Finset.mem_range.mpr (by omega)) h0

/-- Unconditional highest-weight Kostant identity: for any `m : ℕ` and weight-`m` vector killed by
all `E R r` (`1 ≤ r`), `E R m (F R m v) = v`. -/
theorem E_F_eq_self_of_E_eq_zero {m : ℕ} {v : X} (hv : v ∈ weightSpace R X (m : ℤ))
    (hE : ∀ r, 1 ≤ r → E R r v = 0) : E R m (F R m v) = v := by
  rw [DistSl2Module.E_F_comm m m (m : ℤ) v hv, min_self, Finset.sum_eq_single m]
  · simp [Ring.choose_natCast]
  · exact fun j hj hjm => by
      have hlt : j < m := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) hjm
      rw [hE (m - j) (Nat.sub_pos_of_lt hlt), map_zero, smul_zero]
  · exact fun h => absurd (Finset.mem_range.mpr (Nat.lt_succ_self m)) h

/-- Top-two Kostant commutation: under `HasWeightBound R X n` (`2 ≤ n`),
`E R n (F R (n - 1) v) = E R 1 v` for every `v ∈ weightSpace R X (n - 2)`. -/
theorem HasWeightBound.E_mul_F_sub_one_eq_E_one {n : ℕ} (hn : 2 ≤ n) (hB : HasWeightBound R X n)
    {v : X} (hv : v ∈ weightSpace R X ((n - 2 : ℕ) : ℤ)) :
    E R n (F R (n - 1) v) = E R 1 v := by
  have h := hB.E_F_eq_single_term (a := n) (b := n - 1) hv (by omega)
  simpa [Nat.min_eq_right (Nat.sub_le n 1), show n - (n - 1) = 1 by omega,
    show ((n - 2 : ℕ) : ℤ) + (n : ℤ) - ((n - 1 : ℕ) : ℤ) = ((n - 1 : ℕ) : ℤ) by omega,
    Ring.choose_natCast] using h

end WeightGradingAndKostant

/-! ### Section 2: Universal `[Ring R]` Top-Two-Layer Regularity -/

section TopWeightRegular

open Module.End.GradedLowering

variable (R X : Type*) [Ring R] [AddCommGroup X] [Module R X] [DistSl2Module R X]

/-- Single-step raising map `E R 1 : X_{n - 2} →ₗ[R] X_n`. -/
def E_topSubTwo (n : ℕ) (hn : 2 ≤ n) :
    ↥(weightSpace R X ((n - 2 : ℕ) : ℤ)) →ₗ[R] ↥(weightSpace R X (n : ℤ)) :=
  (E R 1).restrict fun v hv =>
    (show ((n - 2 : ℕ) : ℤ) + 2 * (1 : ℕ) = (n : ℤ) by omega) ▸
      DistSl2Module.E_mapsTo (R := R) 1 ((n - 2 : ℕ) : ℤ) v hv

/-- Single-step lowering map `F R 1 : X_n →ₗ[R] X_{n - 2}`. -/
def F_top (n : ℕ) (hn : 2 ≤ n) :
    ↥(weightSpace R X (n : ℤ)) →ₗ[R] ↥(weightSpace R X ((n - 2 : ℕ) : ℤ)) :=
  (F R 1).restrict fun v hv =>
    (show (n : ℤ) - 2 * (1 : ℕ) = ((n - 2 : ℕ) : ℤ) by omega) ▸
      DistSl2Module.F_mapsTo (R := R) 1 (n : ℤ) v hv

/-- Bundled one-step regularity witness on the top two weight spaces of a `DistSl2Module`. -/
structure IsTopWeightRegular (n : ℕ) : Prop where
  two_le : 2 ≤ n
  natCast_eq_zero : (n : R) = 0
  isUnit_factorial : IsUnit (((n - 1).factorial : ℕ) : R)
  hasWeightBound : HasWeightBound R X n
  hasWeightParity : HasWeightParity R X n
  surjective_E : Function.Surjective (E_topSubTwo R X n two_le)
  injective_F : Function.Injective (F_top R X n two_le)

variable {R X}

/-- Ascending `Fin (n + 1)` weight grading attached to an `IsTopWeightRegular` witness. -/
noncomputable abbrev IsTopWeightRegular.grading {n : ℕ} (hreg : IsTopWeightRegular R X n) :=
  weightDirectSumEquiv hreg.hasWeightBound hreg.hasWeightParity

private theorem IsTopWeightRegular.topMulMap_eq {n : ℕ} (hreg : IsTopWeightRegular R X n) :
    (weightSpaceCongr (ν := -(n : ℤ)) (by simp)).toLinearMap ∘ₗ
        topMulMap hreg.grading (F R 1) hreg.two_le =
      ((n - 1).factorial • hreg.hasWeightBound.weightSpaceEquivNeg.toLinearMap) ∘ₗ
        E_topSubTwo R X n hreg.two_le ∘ₗ
        (weightSpaceCongr (gradeWeight_pred hreg.two_le)).toLinearMap := by
  have hn := hreg.two_le
  refine LinearMap.ext fun v => hreg.hasWeightBound.weightSpaceEquivNeg.symm.injective ?_
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearMap.smul_apply, map_nsmul,
    LinearEquiv.symm_apply_apply]
  refine Subtype.ext ?_
  change E R n (topMulMap hreg.grading (F R 1) hreg.two_le v : X) = (n - 1).factorial • E R 1 v.1
  have hv2 : v.1 ∈ weightSpace R X ((n - 2 : ℕ) : ℤ) :=
    (weightSpaceCongr (gradeWeight_pred hn) v).2
  rw [topMulMap, proj_F_one_pow_incl_coe _ _ (show 0 + (n - 1) = n - 1 by omega), map_nsmul,
    hreg.hasWeightBound.E_mul_F_sub_one_eq_E_one hn hv2]

private theorem IsTopWeightRegular.ker_topMulMap {n : ℕ} (hreg : IsTopWeightRegular R X n) :
    LinearMap.ker (topMulMap hreg.grading (F R 1) hreg.two_le) =
      (LinearMap.ker (E_topSubTwo R X n hreg.two_le)).comap
        (weightSpaceCongr (gradeWeight_pred hreg.two_le)).toLinearMap := by
  have hn := hreg.two_le
  have hfac_inj : Function.Injective
      ((n - 1).factorial • hreg.hasWeightBound.weightSpaceEquivNeg.toLinearMap) :=
    fun a b hab => hreg.hasWeightBound.weightSpaceEquivNeg.injective <| by
      simp only [LinearMap.smul_apply, LinearEquiv.coe_toLinearMap,
        ← Nat.cast_smul_eq_nsmul R] at hab
      simpa [smul_smul, hreg.isUnit_factorial.val_inv_mul] using
        congrArg ((↑hreg.isUnit_factorial.unit⁻¹ : R) • ·) hab
  rw [← LinearMap.ker_comp_of_ker_eq_bot (topMulMap hreg.grading (F R 1) hn)
      (LinearEquiv.ker (weightSpaceCongr (ν := -(n : ℤ)) (by simp))),
    hreg.topMulMap_eq, LinearMap.ker_comp_of_ker_eq_bot _ (LinearMap.ker_eq_bot.mpr hfac_inj),
    LinearMap.ker_comp]

private theorem IsTopWeightRegular.topStepMap_eq {n : ℕ} (hreg : IsTopWeightRegular R X n) :
    (weightSpaceCongr (gradeWeight_pred hreg.two_le)).toLinearMap ∘ₗ
        topStepMap hreg.grading (F R 1) hreg.two_le =
      F_top R X n hreg.two_le ∘ₗ
        (weightSpaceCongr (gradeWeight_last n)).toLinearMap :=
  LinearMap.ext fun w => Subtype.ext <| by
    have hn := hreg.two_le
    change (topStepMap hreg.grading (F R 1) hreg.two_le w : X) = F R 1 w.1
    rw [topStepMap, ← pow_one (F R 1),
      proj_F_one_pow_incl_coe _ _ (show n - 1 + 1 = n by omega)]
    simp

/-- Universal `[Ring R]` reduction of `GradedLowering.IsTopLayerRegular` to single-step
`Surjective E_topSubTwo` and `Injective F_top`. -/
theorem IsTopWeightRegular.isTopLayerRegular {n : ℕ} (hreg : IsTopWeightRegular R X n) :
    IsTopLayerRegular hreg.grading (unipNilp R (M := X)) hreg.two_le := by
  have hF1 : StrictlyLowersGrade hreg.grading (F R 1) :=
    (lowersGradeBy_F hreg.hasWeightBound hreg.hasWeightParity 1).strictlyLowersGrade _ Nat.one_pos
  refine (isTopLayerRegular_iff_of_step_eq
    (strictlyLowersGrade_unipNilp hreg.hasWeightBound hreg.hasWeightParity) hF1
    (agreesOnStepOne_unipNilp_F_one hreg.hasWeightBound hreg.hasWeightParity)).mpr ?_
  have hn := hreg.two_le
  refine ⟨hF1, ?_, fun y => ?_, fun w₁ w₂ hw => ?_, eq_bot_iff.mpr fun v ⟨htop, hmid⟩ => ?_⟩
  · refine LinearMap.ext fun x => ?_
    rw [F_one_pow, LinearMap.smul_apply, ← Nat.cast_smul_eq_nsmul R,
      ← Nat.mul_factorial_pred (by omega : n ≠ 0), Nat.cast_mul, hreg.natCast_eq_zero,
      zero_mul, zero_smul, LinearMap.zero_apply]
  · obtain ⟨u, hu⟩ := hreg.surjective_E (hreg.hasWeightBound.weightSpaceEquivNeg.symm
      (weightSpaceCongr (ν := -(n : ℤ)) (by simp) y))
    let w := (weightSpaceCongr (gradeWeight_pred hn)).symm
      ((↑hreg.isUnit_factorial.unit⁻¹ : R) • u)
    refine ⟨w, (weightSpaceCongr (ν := -(n : ℤ)) (by simp)).injective ?_⟩
    have h := LinearMap.congr_fun hreg.topMulMap_eq w
    simpa only [w, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply,
      LinearMap.smul_apply, map_smul, ← Nat.cast_smul_eq_nsmul R, smul_smul,
      hreg.isUnit_factorial.val_inv_mul, one_smul, hu] using h
  · refine (weightSpaceCongr (gradeWeight_last n)).injective (hreg.injective_F ?_)
    have h1 := LinearMap.congr_fun hreg.topStepMap_eq w₁
    have h2 := LinearMap.congr_fun hreg.topStepMap_eq w₂
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at h1 h2
    rw [← h1, ← h2, hw]
  · refine (_root_.Submodule.mem_bot R).mpr <| Subtype.ext ?_
    have hv' : v.1 ∈ weightSpace R X ((n - 2 : ℕ) : ℤ) :=
      (weightSpaceCongr (gradeWeight_pred hn) v).2
    rw [hreg.ker_topMulMap] at htop
    have hE1 : E R 1 v.1 = 0 := congrArg Subtype.val (LinearMap.mem_ker.mp htop)
    have hfac2 : IsUnit (((n - 2).factorial : ℕ) : R) := by
      have hu := hreg.isUnit_factorial
      rw [← Nat.mul_factorial_pred (by omega : n - 1 ≠ 0), Nat.sub_sub, Nat.cast_mul] at hu
      exact ((Nat.cast_commute (n - 1) (((n - 2).factorial : ℕ) : R)).isUnit_mul_iff.mp hu).2
    have hF2 : F R (n - 2) v.1 = 0 := by
      have hmid' : (midStepMap hreg.grading (F R 1) hn v : X) = 0 :=
        congrArg Subtype.val (LinearMap.mem_ker.mp hmid)
      rw [midStepMap, proj_F_one_pow_incl_coe _ _ (show 1 + (n - 2) = n - 1 by omega),
        ← Nat.cast_smul_eq_nsmul R] at hmid'
      simpa [smul_smul, hfac2.val_inv_mul] using congrArg ((↑hfac2.unit⁻¹ : R) • ·) hmid'
    have hEF := E_F_eq_self_of_E_eq_zero (m := n - 2) hv' fun r hr => by
      rcases eq_or_lt_of_le hr with rfl | hr2
      · exact hE1
      · exact hreg.hasWeightBound.eq_zero_of_mem
          (DistSl2Module.E_mapsTo r ((n - 2 : ℕ) : ℤ) v.1 hv') (lt_abs.mpr (Or.inl (by omega)))
    rw [hF2, map_zero] at hEF
    exact hEF.symm

/-- Over any finite-dimensional `[Field K]`, `IsTopWeightRegular` immediately yields
`HasPrincipalLayerFinranks`. -/
theorem IsTopWeightRegular.hasPrincipalLayerFinranks {K Y : Type*} [Field K] [AddCommGroup Y]
    [Module K Y] [Module.Finite K Y] [DistSl2Module K Y] {n : ℕ}
    (hreg : IsTopWeightRegular K Y n) :
    HasPrincipalLayerFinranks (M := Y) n (unipNilp K (M := Y)) := by
  have hn := hreg.two_le
  have h1 := finrank_bottomLayer_sub_one hreg.isTopLayerRegular
    (Module.rank_lt_aleph0 K _) (Module.rank_lt_aleph0 K _)
  have h2 := finrank_bottomLayer_sub_two_add hreg.isTopLayerRegular (Module.rank_lt_aleph0 K _)
  have he0 := ((weightSpaceCongr (R := K) (M := Y)
      (μ := 2 * ((0 : Fin (n + 1)).1 : ℤ) - (n : ℤ)) (ν := -(n : ℤ)) (by simp)).trans
    hreg.hasWeightBound.weightSpaceEquivNeg.symm).finrank_eq
  have heLast := (weightSpaceCongr (R := K) (M := Y) (gradeWeight_last n)).finrank_eq
  have heSub := (weightSpaceCongr (R := K) (M := Y) (gradeWeight_pred hn)).finrank_eq
  rw [he0, heLast, ← two_mul] at h1
  rw [he0, heLast, heSub, add_assoc, ← two_mul] at h2
  exact ⟨h1, h2⟩

/-- Canonical `[Ring R]` identification `BottomLayer (unipNilp R) (n - 2) ≃ₗ[R]
ker (E_topSubTwo) ⧸ range (F_top)`. -/
noncomputable def IsTopWeightRegular.bottomLayerSubTwoEquiv {n : ℕ}
    (hreg : IsTopWeightRegular R X n) :
    Module.End.BottomLayer (unipNilp R (M := X)) (n - 2) ≃ₗ[R]
      ↥(LinearMap.ker (E_topSubTwo R X n hreg.two_le)) ⧸
        (LinearMap.range (F_top R X n hreg.two_le)).submoduleOf
          (LinearMap.ker (E_topSubTwo R X n hreg.two_le)) := by
  have hn := hreg.two_le
  have hmul : topMulMap hreg.grading (unipNilp R) hn = topMulMap hreg.grading (F R 1) hn :=
    proj_pow_incl_eq_of_step_eq hreg.grading hreg.isTopLayerRegular.strictlyLowers
      ((lowersGradeBy_F hreg.hasWeightBound hreg.hasWeightParity 1).strictlyLowersGrade _
        Nat.one_pos)
      (agreesOnStepOne_unipNilp_F_one hreg.hasWeightBound hreg.hasWeightParity) (n - 1)
      (show 0 + (n - 1) = n - 1 by omega)
  have htop : topStepMap hreg.grading (unipNilp R) hn = topStepMap hreg.grading (F R 1) hn :=
    agreesOnStepOne_unipNilp_F_one hreg.hasWeightBound hreg.hasWeightParity
      (Fin.last n) ⟨n - 1, by omega⟩ (show n - 1 + 1 = n by omega)
  exact (Module.End.GradedLowering.bottomLayerSubTwoEquiv hreg.isTopLayerRegular).trans
    (_root_.Submodule.subquotientEquivOfKerRange
      (weightSpaceCongr (gradeWeight_pred hn)) _ _ _ _
      (hmul ▸ hreg.ker_topMulMap)
      (htop ▸ _root_.Submodule.range_eq_comap_range_of_comp hreg.topStepMap_eq
        (weightSpaceCongr (gradeWeight_pred hn)).injective
        (weightSpaceCongr (gradeWeight_last n)).surjective))

/-- Naturality of `IsTopWeightRegular.bottomLayerSubTwoEquiv` for every `DistSl2.IsHom`. -/
theorem IsTopWeightRegular.bottomLayerSubTwoEquiv_natural {Y : Type*} [AddCommGroup Y] [Module R Y]
    [DistSl2Module R Y] {n : ℕ} (hreg : IsTopWeightRegular R X n)
    (hreg' : IsTopWeightRegular R Y n) {f : X →ₗ[R] Y} (hf : IsHom R f) :
    hreg'.bottomLayerSubTwoEquiv.toLinearMap ∘ₗ
        Module.End.BottomLayer.map
          (hf.map_unipNilp hreg.hasWeightBound hreg'.hasWeightBound) (n - 2) =
      _root_.Submodule.subquotientMap (hf.restrictWeight ((n - 2 : ℕ) : ℤ))
          (p := LinearMap.ker (E_topSubTwo R X n hreg.two_le))
          (q := LinearMap.range (F_top R X n hreg.two_le))
          (p' := LinearMap.ker (E_topSubTwo R Y n hreg'.two_le))
          (q' := LinearMap.range (F_top R Y n hreg'.two_le))
          (fun v hv => LinearMap.mem_ker.mpr <| Subtype.ext <| by
            have hv' : E R 1 v.1 = 0 := congrArg Subtype.val (LinearMap.mem_ker.mp hv)
            change E R 1 (f v.1) = 0
            rw [← LinearMap.comp_apply, ← hf.map_E 1, LinearMap.comp_apply, hv', map_zero])
          (fun _ ⟨_, w, hw⟩ => ⟨⟨f w.1, hf.mapsTo_weightSpace w.2⟩, Subtype.ext <| by
            have hw' : F R 1 w.1 = _ := congrArg Subtype.val hw
            change F R 1 (f w.1) = _
            rw [← LinearMap.comp_apply, ← hf.map_F 1, LinearMap.comp_apply, hw']
            rfl⟩) ∘ₗ
        hreg.bottomLayerSubTwoEquiv.toLinearMap := by
  have hgrade : ∀ k : Fin (n + 1),
      proj hreg'.grading k ∘ₗ f = hf.restrictWeight _ ∘ₗ proj hreg.grading k := fun k =>
    LinearMap.ext fun x => Subtype.ext <| by
      simpa [LinearMap.comp_apply] using (LinearMap.congr_fun (hf.map_weightProj _) x).symm
  refine LinearMap.ext fun x => ?_
  have hnat := Module.End.GradedLowering.bottomLayerSubTwoEquiv_natural hgrade
    (hf.map_unipNilp hreg.hasWeightBound hreg'.hasWeightBound)
    hreg.isTopLayerRegular hreg'.isTopLayerRegular x
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    IsTopWeightRegular.bottomLayerSubTwoEquiv, LinearEquiv.trans_apply, hnat]
  exact _root_.Submodule.Quotient.induction_on _
    (Module.End.GradedLowering.bottomLayerSubTwoEquiv hreg.isTopLayerRegular x) fun _ => rfl

/-- Bundled model identifying the top two weight spaces `(X_n, X_{n-2})` and single-step maps
`(E_topSubTwo, F_top)` of a `DistSl2Module R X` with `(T, S)` and `(μ : S →ₗ T, δ : T →ₗ S)`. -/
structure TopWeightModel (R X : Type*) [Ring R] [AddCommGroup X] [Module R X] [DistSl2Module R X]
    (n : ℕ) (hn : 2 ≤ n) (S T : Type*) [AddCommGroup S] [Module R S] [AddCommGroup T] [Module R T]
    where
  eTop : ↥(weightSpace R X (n : ℤ)) ≃ₗ[R] T
  eSub : ↥(weightSpace R X ((n - 2 : ℕ) : ℤ)) ≃ₗ[R] S
  μ : S →ₗ[R] T
  δ : T →ₗ[R] S
  hE : eTop.toLinearMap ∘ₗ E_topSubTwo R X n hn ∘ₗ eSub.symm.toLinearMap = μ
  hF : eSub.toLinearMap ∘ₗ F_top R X n hn ∘ₗ eTop.symm.toLinearMap = δ

namespace TopWeightModel

variable {S T : Type*} [AddCommGroup S] [Module R S] [AddCommGroup T] [Module R T]
  {n : ℕ} {hn : 2 ≤ n}

/-- Construct `IsTopWeightRegular R X n` from a `TopWeightModel` with surjective `μ` and
injective `δ`. -/
theorem isTopWeightRegular (M : TopWeightModel R X n hn S T)
    (hn0 : (n : R) = 0) (hfac : IsUnit (((n - 1).factorial : ℕ) : R))
    (hB : HasWeightBound R X n) (hP : HasWeightParity R X n)
    (hμ : Function.Surjective M.μ) (hδ : Function.Injective M.δ) :
    IsTopWeightRegular R X n where
  two_le := hn
  natCast_eq_zero := hn0
  isUnit_factorial := hfac
  hasWeightBound := hB
  hasWeightParity := hP
  surjective_E := fun y => (hμ (M.eTop y)).elim fun s hs =>
    ⟨M.eSub.symm s, M.eTop.injective <| (LinearMap.congr_fun M.hE s).trans hs⟩
  injective_F := fun x₁ x₂ hx => M.eTop.injective <| hδ <| by
    have h1 := LinearMap.congr_fun M.hF (M.eTop x₁)
    have h2 := LinearMap.congr_fun M.hF (M.eTop x₂)
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      LinearEquiv.symm_apply_apply] at h1 h2
    rw [← h1, ← h2, hx]

/-- Transport `BottomLayer (unipNilp R) (n - 2)` to `ker M.μ ⧸ range M.δ`. -/
noncomputable def bottomLayerSubTwoEquiv (M : TopWeightModel R X n hn S T)
    (hreg : IsTopWeightRegular R X n) :
    Module.End.BottomLayer (unipNilp R (M := X)) (n - 2) ≃ₗ[R]
      ↥(LinearMap.ker M.μ) ⧸ (LinearMap.range M.δ).submoduleOf (LinearMap.ker M.μ) :=
  hreg.bottomLayerSubTwoEquiv.trans <|
    _root_.Submodule.subquotientEquivOfKerRange M.eSub _ _ M.μ M.δ
      (_root_.Submodule.ker_eq_comap_ker_of_comp (ψ := M.eTop.toLinearMap) (LinearMap.ext fun x =>
        by simpa only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
            LinearEquiv.symm_apply_apply] using (LinearMap.congr_fun M.hE (M.eSub x)).symm)
        M.eTop.injective)
      (_root_.Submodule.range_eq_comap_range_of_comp (ψ := M.eTop.toLinearMap)
        (LinearMap.ext fun w => by
          simpa only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
            LinearEquiv.symm_apply_apply] using LinearMap.congr_fun M.hF (M.eTop w))
        M.eSub.injective M.eTop.surjective)

/-- Naturality of `TopWeightModel.bottomLayerSubTwoEquiv` for any `DistSl2.IsHom` intertwining
`eSub` with `fS : S →ₗ[R] S'`. -/
theorem bottomLayerSubTwoEquiv_natural {Y S' T' : Type*} [AddCommGroup Y] [Module R Y]
    [DistSl2Module R Y] [AddCommGroup S'] [Module R S'] [AddCommGroup T'] [Module R T']
    (M : TopWeightModel R X n hn S T) (M' : TopWeightModel R Y n hn S' T')
    (hreg : IsTopWeightRegular R X n) (hreg' : IsTopWeightRegular R Y n)
    {f : X →ₗ[R] Y} (hf : IsHom R f) {fS : S →ₗ[R] S'}
    (hinter : M'.eSub.toLinearMap ∘ₗ hf.restrictWeight ((n - 2 : ℕ) : ℤ) = fS ∘ₗ M.eSub.toLinearMap)
    (hker : ∀ s ∈ LinearMap.ker M.μ, fS s ∈ LinearMap.ker M'.μ)
    (hrange : ∀ s ∈ LinearMap.ker M.μ ⊓ LinearMap.range M.δ, fS s ∈ LinearMap.range M'.δ) :
    (M'.bottomLayerSubTwoEquiv hreg').toLinearMap ∘ₗ
        Module.End.BottomLayer.map
          (hf.map_unipNilp hreg.hasWeightBound hreg'.hasWeightBound) (n - 2) =
      _root_.Submodule.subquotientMap fS hker hrange ∘ₗ
        (M.bottomLayerSubTwoEquiv hreg).toLinearMap := by
  have hnat := hreg.bottomLayerSubTwoEquiv_natural hreg' hf
  refine LinearMap.ext fun y => ?_
  have hy := LinearMap.congr_fun hnat y
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    TopWeightModel.bottomLayerSubTwoEquiv, LinearEquiv.trans_apply] at hy ⊢
  rw [hy]
  refine _root_.Submodule.Quotient.induction_on _ (hreg.bottomLayerSubTwoEquiv y) fun x => ?_
  have hx := LinearMap.congr_fun hinter x.1
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at hx
  exact congrArg _root_.Submodule.Quotient.mk (Subtype.ext hx)

end TopWeightModel

end TopWeightRegular

end DistSl2
