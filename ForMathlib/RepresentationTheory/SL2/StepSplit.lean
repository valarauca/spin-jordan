/-
Copyright (c) 2026 Spin-Jordan Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ForMathlib.RepresentationTheory.SL2.StandardModule

/-!
# Unified Self-Dual Step-`d` Highest-Weight Idempotent Splitting

Defines `StepSplitData R M d a` over any `[CommRing R]`, constructs the step-`d` highest-weight
projection idempotent `StepSplitData.proj`, proves its self-duality under `DualOp M`, derives `E`
commutation and non-divisible vanishing in 3 lines from `F`, and establishes `IsCompl`,
`rangeSubmodule`, `kerSubmodule`, `range_proj_eq_iSup`, and `weightSpace_top_le_range`.
-/

open scoped DirectSum TensorProduct

namespace DistSl2

/-- If `weightSpace R M μ ≤ S`, then `weightSpace R S μ ≃ₗ[R] weightSpace R M μ`. -/
def Submodule.weightSpaceEquivOfLe {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    [DistSl2Module R M] {S : DistSl2.Submodule R M} {μ : ℤ}
    (hle : weightSpace R M μ ≤ S.toSubmodule) :
    weightSpace R S μ ≃ₗ[R] weightSpace R M μ :=
  LinearEquiv.ofLinearMap
    { toFun := fun v => ⟨v.1.1, v.2⟩, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    { toFun := fun v => ⟨⟨v.1, hle v.2⟩, v.2⟩
      map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    (LinearMap.ext fun _ => rfl) (LinearMap.ext fun _ => rfl)

/-- Under `HasWeightBound R M B`, `E (B - m) ∘ F (B - m) = F m ∘ E m` on weight `B - 2m`. -/
theorem HasWeightBound.E_F_eq_F_E_of_weight {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    [DistSl2Module R M] {B m : ℕ} (hB : HasWeightBound R M B) (hm : m ≤ B) {v : M}
    (hv : v ∈ weightSpace R M ((B : ℤ) - 2 * (m : ℤ))) :
    E R (B - m) (F R (B - m) v) = F R m (E R m v) := by
  have h1 : E R B (F R (B - m) v) = E R m v := by
    simpa [Nat.min_eq_right (Nat.sub_le B m), Nat.sub_sub_self hm, Ring.choose_natCast,
      show (B : ℤ) - 2 * (m : ℤ) + (B : ℤ) - ((B - m : ℕ) : ℤ) = ((B - m : ℕ) : ℤ) by omega] using
      hB.E_F_eq_single_term (a := B) (b := B - m) hv (by omega)
  have hu : F R (B - m) v ∈ weightSpace R M (-(B : ℤ)) := by
    simpa [show (B : ℤ) - 2 * (m : ℤ) - 2 * ((B - m : ℕ) : ℤ) = -(B : ℤ) by omega] using
      DistSl2Module.F_mapsTo (R := R) (B - m) _ v hv
  have h2 := (DualOp.hasWeightBound hB).E_F_eq_single_term (a := m) (b := B)
    (v := DualOp.equiv R M (F R (B - m) v)) ⟨F R (B - m) v, by rwa [neg_neg], rfl⟩ (by omega)
  rw [Nat.min_eq_left hm, neg_neg, show (B : ℤ) + (m : ℤ) - (B : ℤ) = (m : ℤ) by omega,
    Ring.choose_natCast, Nat.choose_self, Nat.cast_one, one_zsmul, Nat.sub_self, E_zero_apply] at h2
  have h3 := (DualOp.equiv R M).injective h2
  change F R m (E R B (F R (B - m) v)) = E R (B - m) (F R (B - m) v) at h3
  exact (h1 ▸ h3).symm

/-- Axioms for a step-`d` highest-weight idempotent splitting of top weight `a * d`. -/
structure StepSplitData (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M]
    [DistSl2Module R M] (d a : ℕ) : Prop where
  d_pos : 0 < d
  weightBound : HasWeightBound R M (a * d)
  isUnit_choose : ∀ k ≤ a, IsUnit ((a.choose k : ℕ) : R)
  F_eq_zero_of_not_dvd : ∀ r, ¬ d ∣ r → ∀ v ∈ weightSpace R M ((a * d : ℕ) : ℤ), F R r v = 0
  E_eq_zero_of_not_dvd : ∀ r, ¬ d ∣ r →
    ∀ w ∈ weightSpace R M (((a * d : ℕ) : ℤ) - 2 * (r : ℤ)), E R r w = 0
  choose_mul_eq : ∀ m n : ℕ, (((m * d).choose (n * d) : ℕ) : R) = ((m.choose n : ℕ) : R)

namespace StepSplitData

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] [DistSl2Module R M]

/-- The `k`-th step weight `((a : ℤ) - 2 * k) * d`. -/
abbrev stepWeight (d a : ℕ) (k : Fin (a + 1)) : ℤ := ((a : ℤ) - 2 * (k.1 : ℤ)) * (d : ℤ)

theorem F_step_mem {d a : ℕ} (k : Fin (a + 1)) {u : M}
    (hu : u ∈ weightSpace R M ((a * d : ℕ) : ℤ)) :
    F R (k.1 * d) u ∈ weightSpace R M (stepWeight d a k) := by
  simpa [stepWeight, Nat.cast_mul, sub_mul, mul_assoc] using
    DistSl2Module.F_mapsTo (R := R) (k.1 * d) _ u hu

theorem E_step_mem {d a : ℕ} (k : Fin (a + 1)) {v : M}
    (hv : v ∈ weightSpace R M (stepWeight d a k)) :
    E R (k.1 * d) v ∈ weightSpace R M ((a * d : ℕ) : ℤ) := by
  simpa [stepWeight, Nat.cast_mul, sub_mul, mul_assoc] using
    DistSl2Module.E_mapsTo (R := R) (k.1 * d) _ v hv

variable {d a : ℕ} (h : StepSplitData R M d a)
include h

theorem stepWeight_ne {j k : Fin (a + 1)} (hjk : j ≠ k) :
    stepWeight d a j ≠ stepWeight d a k := fun heq =>
  hjk (Fin.ext (by
    have := mul_right_cancel₀ (Nat.cast_ne_zero.mpr (Nat.ne_of_gt h.d_pos)) heq
    omega))

/-- Multiplicative inverse of `(a.choose k : R)`. -/
noncomputable def invChoose (k : Fin (a + 1)) : R :=
  ((h.isUnit_choose k.1 (Nat.lt_succ_iff.mp k.2)).unit.inv : R)

theorem invChoose_mul (k : Fin (a + 1)) : h.invChoose k * ((a.choose k.1 : ℕ) : R) = 1 := by
  simp [invChoose]

/-- Step-`d` highest-weight projection idempotent `M →ₗ[R] M`. -/
noncomputable def proj : Module.End R M :=
  ∑ k : Fin (a + 1), h.invChoose k •
    (F R (k.1 * d) ∘ₗ E R (k.1 * d) ∘ₗ weightProj R (stepWeight d a k))

theorem proj_apply_of_mem_step (k : Fin (a + 1)) {v : M}
    (hv : v ∈ weightSpace R M (stepWeight d a k)) :
    h.proj v = h.invChoose k • F R (k.1 * d) (E R (k.1 * d) v) := by
  simp only [proj, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply]
  rw [Finset.sum_eq_single k]
  · rw [weightProj_apply_of_mem hv]
  · intro j _ hjk
    rw [weightProj_apply_of_ne (h.stepWeight_ne hjk) hv, map_zero, map_zero, smul_zero]
  · exact fun hk => (hk (Finset.mem_univ k)).elim

theorem proj_apply_of_ne_step {μ : ℤ} {v : M} (hv : v ∈ weightSpace R M μ)
    (hμ : ∀ k : Fin (a + 1), μ ≠ stepWeight d a k) : h.proj v = 0 := by
  simp only [proj, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply]
  exact Finset.sum_eq_zero fun k _ => by
    rw [weightProj_apply_of_ne (Ne.symm (hμ k)) hv, map_zero, map_zero, smul_zero]

/-- `StepSplitData` is self-dual under `DualOp M`. -/
theorem dualOp : StepSplitData R (DualOp M) d a where
  d_pos := h.d_pos
  weightBound := DualOp.hasWeightBound h.weightBound
  isUnit_choose := h.isUnit_choose
  choose_mul_eq := h.choose_mul_eq
  F_eq_zero_of_not_dvd r hr _ := by
    rintro ⟨w, hw, rfl⟩
    change DualOp.equiv R M (E R r w) = 0
    rw [map_eq_zero_iff _ (DualOp.equiv R M).injective]
    by_cases hle : r ≤ a * d
    · let u := h.weightBound.weightSpaceEquivNeg.symm ⟨w, hw⟩
      have hwu : w = F R (a * d) u.1 := congrArg Subtype.val
        (h.weightBound.weightSpaceEquivNeg.apply_symm_apply ⟨w, hw⟩).symm
      rw [hwu]
      have hEF := h.weightBound.E_F_eq_single_term (a := r) (b := a * d) u.2 (by omega)
      rw [Nat.min_eq_left hle, show ((a * d : ℕ) : ℤ) + (r : ℤ) - ((a * d : ℕ) : ℤ) = (r : ℤ) by
        omega, Ring.choose_natCast, Nat.choose_self, Nat.cast_one, one_zsmul, Nat.sub_self,
        E_zero_apply] at hEF
      exact hEF.trans (h.F_eq_zero_of_not_dvd (a * d - r)
        (fun hd => hr (by simpa [Nat.sub_sub_self hle] using Nat.dvd_sub (dvd_mul_left d a) hd))
        u.1 u.2)
    · exact LinearMap.congr_fun (h.weightBound.E_eq_zero (by omega)) w
  E_eq_zero_of_not_dvd r hr _ := by
    rintro ⟨w, hw, rfl⟩
    change DualOp.equiv R M (F R r w) = 0
    rw [map_eq_zero_iff _ (DualOp.equiv R M).injective]
    by_cases hle : r ≤ a * d
    · have hFw : F R r w ∈ weightSpace R M (-((a * d : ℕ) : ℤ)) := by
        simpa [show -(((a * d : ℕ) : ℤ) - 2 * (r : ℤ)) - 2 * (r : ℤ) = -((a * d : ℕ) : ℤ) by
          omega] using DistSl2Module.F_mapsTo (R := R) r _ w hw
      have hinj : F R r w = F R (a * d) (E R (a * d) (F R r w)) := (congrArg Subtype.val
        (h.weightBound.weightSpaceEquivNeg.apply_symm_apply ⟨F R r w, hFw⟩)).symm
      rw [hinj]
      have hEF := h.weightBound.E_F_eq_single_term (a := a * d) (b := r) hw (by omega)
      rw [Nat.min_eq_right hle, show -(((a * d : ℕ) : ℤ) - 2 * (r : ℤ)) + ((a * d : ℕ) : ℤ) -
        (r : ℤ) = (r : ℤ) by omega, Ring.choose_natCast, Nat.choose_self, Nat.cast_one, one_zsmul,
        Nat.sub_self, F_zero_apply] at hEF
      have hwt : ((a * d : ℕ) : ℤ) - 2 * ((a * d - r : ℕ) : ℤ) =
          -(((a * d : ℕ) : ℤ) - 2 * (r : ℤ)) := by omega
      rw [hEF, h.E_eq_zero_of_not_dvd (a * d - r)
        (fun hd => hr (by simpa [Nat.sub_sub_self hle] using Nat.dvd_sub (dvd_mul_left d a) hd))
        w (hwt.symm ▸ hw), map_zero]
    · exact LinearMap.congr_fun (h.weightBound.F_eq_zero (by omega)) w

/-- `h.dualOp.proj` equals `h.proj` conjugated by `DualOp.equiv R M`. -/
theorem dualOp_proj :
    h.dualOp.proj ∘ₗ (DualOp.equiv R M).toLinearMap =
      (DualOp.equiv R M).toLinearMap ∘ₗ h.proj :=
  linearMap_ext_of_weightSpace (M := M) fun μ v hv => by
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
    have hv' : DualOp.equiv R M v ∈ weightSpace R (DualOp M) (-μ) := ⟨v, by rwa [neg_neg], rfl⟩
    by_cases hex : ∃ k : Fin (a + 1), μ = stepWeight d a k
    · obtain ⟨k, rfl⟩ := hex
      have hrev : -stepWeight d a k = stepWeight d a k.rev := by
        simp only [stepWeight, Fin.val_rev, Nat.succ_sub_succ]
        rw [show ((a - k.1 : ℕ) : ℤ) = (a : ℤ) - (k.1 : ℤ) by omega]
        ring
      rw [h.proj_apply_of_mem_step k hv, h.dualOp.proj_apply_of_mem_step k.rev (hrev ▸ hv')]
      change h.dualOp.invChoose k.rev • DualOp.equiv R M (E R (k.rev.1 * d) (F R (k.rev.1 * d) v)) =
        DualOp.equiv R M (h.invChoose k • F R (k.1 * d) (E R (k.1 * d) v))
      have hch : h.dualOp.invChoose k.rev = h.invChoose k := by
        apply (h.isUnit_choose k.1 (Nat.lt_succ_iff.mp k.2)).mul_right_cancel
        have hsym : a.choose k.rev.1 = a.choose k.1 := by
          simpa [Fin.val_rev, Nat.succ_sub_succ] using Nat.choose_symm (by omega : k.1 ≤ a)
        rw [h.invChoose_mul k, ← hsym]
        exact h.dualOp.invChoose_mul k.rev
      rw [hch, map_smul, show k.rev.1 * d = a * d - k.1 * d by
        rw [Fin.val_rev, Nat.succ_sub_succ, Nat.sub_mul]]
      congr 2
      exact h.weightBound.E_F_eq_F_E_of_weight (Nat.mul_le_mul_right d (by omega)) (by
        simpa [stepWeight, Nat.cast_mul, sub_mul, mul_assoc] using hv)
    · push Not at hex
      rw [h.proj_apply_of_ne_step hv hex, map_zero, h.dualOp.proj_apply_of_ne_step hv' fun j hj =>
        hex j.rev (by
          simp only [stepWeight, Fin.val_rev, Nat.succ_sub_succ] at hj ⊢
          rw [show ((a - j.1 : ℕ) : ℤ) = (a : ℤ) - (j.1 : ℤ) by omega]
          linarith)]

theorem E_F_on_top (k : Fin (a + 1)) {u : M} (hu : u ∈ weightSpace R M ((a * d : ℕ) : ℤ)) :
    E R (k.1 * d) (F R (k.1 * d) u) = ((a.choose k.1 : ℕ) : R) • u := by
  have hEF := h.weightBound.E_F_eq_single_term (a := k.1 * d) (b := k.1 * d) hu (by omega)
  simp only [min_self, add_sub_cancel_right, Nat.sub_self, E_zero_apply, F_zero_apply,
    Ring.choose_natCast] at hEF
  rw [hEF, ← Int.cast_smul_eq_zsmul R, Int.cast_natCast, h.choose_mul_eq]

theorem proj_F_on_top (k : Fin (a + 1)) {u : M} (hu : u ∈ weightSpace R M ((a * d : ℕ) : ℤ)) :
    h.proj (F R (k.1 * d) u) = F R (k.1 * d) u := by
  rw [h.proj_apply_of_mem_step k (F_step_mem k hu), h.E_F_on_top k hu, map_smul, smul_smul,
    h.invChoose_mul, one_smul]

theorem isIdempotentElem_proj : IsIdempotentElem h.proj :=
  linearMap_ext_of_weightSpace fun μ v hv => by
    change h.proj (h.proj v) = h.proj v
    by_cases hex : ∃ k : Fin (a + 1), μ = stepWeight d a k
    · obtain ⟨k, rfl⟩ := hex
      rw [h.proj_apply_of_mem_step k hv, map_smul, h.proj_F_on_top k (E_step_mem k hv)]
    · push Not at hex
      rw [h.proj_apply_of_ne_step hv hex, map_zero]

theorem isCompl : IsCompl (LinearMap.range h.proj) (LinearMap.ker h.proj) :=
  (LinearMap.isIdempotentElem_iff_eq_projection_range_ker.mp h.isIdempotentElem_proj).1

theorem F_comp_proj_eq_zero_of_not_dvd {r : ℕ} (hr : ¬ d ∣ r) : F R r ∘ₗ h.proj = 0 :=
  linearMap_ext_of_weightSpace fun μ v hv => by
    simp only [LinearMap.comp_apply, LinearMap.zero_apply]
    by_cases hex : ∃ k : Fin (a + 1), μ = stepWeight d a k
    · obtain ⟨k, rfl⟩ := hex
      rw [h.proj_apply_of_mem_step k hv, map_smul]
      have hFm := LinearMap.congr_fun (DistSl2Module.F_mul (R := R) (M := M) r (k.1 * d))
        (E R (k.1 * d) v)
      simp only [Module.End.mul_apply, LinearMap.smul_apply] at hFm
      rw [hFm, h.F_eq_zero_of_not_dvd (r + k.1 * d)
        (fun hd => hr (by simpa using Nat.dvd_sub hd (dvd_mul_left d k.1))) _ (E_step_mem k hv),
        smul_zero, smul_zero]
    · push Not at hex
      rw [h.proj_apply_of_ne_step hv hex, map_zero]

private theorem proj_comp_F_mul (m : ℕ) {μ : ℤ} {v : M} (hv : v ∈ weightSpace R M μ) :
    h.proj (F R (m * d) v) = F R (m * d) (h.proj v) := by
  have hFv := DistSl2Module.F_mapsTo (R := R) (m * d) μ v hv
  by_cases hex : ∃ k : Fin (a + 1), μ = stepWeight d a k
  · obtain ⟨k, rfl⟩ := hex
    by_cases hkm : k.1 + m ≤ a
    · let j : Fin (a + 1) := ⟨k.1 + m, by omega⟩
      have hjw : stepWeight d a k - 2 * ((m * d : ℕ) : ℤ) = stepWeight d a j := by
        simp only [stepWeight, j, Nat.cast_add, Nat.cast_mul]
        ring
      rw [h.proj_apply_of_mem_step k hv, h.proj_apply_of_mem_step j (hjw ▸ hFv), map_smul]
      have hmle : m * d ≤ j.1 * d := Nat.mul_le_mul_right d (by dsimp [j]; omega)
      have hEF := h.weightBound.E_F_eq_single_term (a := j.1 * d) (b := m * d) hv (by
        rw [Nat.min_eq_right hmle, ← Nat.sub_mul, show j.1 - m = k.1 by dsimp [j]; omega]
        push_cast
        nlinarith [h.d_pos])
      rw [Nat.min_eq_right hmle, Nat.sub_self, F_zero_apply, ← Nat.sub_mul,
        show j.1 - m = k.1 by dsimp [j]; omega,
        show stepWeight d a k + ((j.1 * d : ℕ) : ℤ) - ((m * d : ℕ) : ℤ) =
          (((a - k.1) * d : ℕ) : ℤ) by
          simp only [stepWeight, j, Nat.cast_mul, Nat.cast_add,
            show ((a - k.1 : ℕ) : ℤ) = (a : ℤ) - (k.1 : ℤ) by omega]
          ring,
        Ring.choose_natCast, ← Int.cast_smul_eq_zsmul R, Int.cast_natCast, h.choose_mul_eq] at hEF
      have hFm := LinearMap.congr_fun (DistSl2Module.F_mul (R := R) (M := M) (m * d) (k.1 * d))
        (E R (k.1 * d) v)
      simp only [Module.End.mul_apply, LinearMap.smul_apply] at hFm
      rw [hEF, map_smul, smul_smul, hFm, show m * d + k.1 * d = j.1 * d by
        dsimp [j]
        rw [add_mul, add_comm], ← Nat.cast_smul_eq_nsmul R, h.choose_mul_eq, smul_smul]
      congr 1
      apply (h.isUnit_choose k.1 (by omega)).mul_right_cancel
      apply (h.isUnit_choose j.1 (by dsimp [j]; omega)).mul_right_cancel
      have hcmR : ((a.choose j.1 : ℕ) : R) * ((j.1.choose m : ℕ) : R) =
          ((a.choose k.1 : ℕ) : R) * (((a - k.1).choose m : ℕ) : R) := by
        dsimp [j]
        simpa only [Nat.cast_mul] using congrArg (Nat.cast (R := R))
          (show a.choose (k.1 + m) * (k.1 + m).choose m = a.choose k.1 * (a - k.1).choose m by
            rw [add_comm k.1 m, Nat.choose_symm_add, add_comm m k.1,
              Nat.choose_mul (Nat.le_add_right k.1 m), Nat.add_sub_cancel_left])
      linear_combination
        (((a - k.1).choose m : ℕ) : R) * ((a.choose k.1 : ℕ) : R) * h.invChoose_mul j -
        ((j.1.choose m : ℕ) : R) * ((a.choose j.1 : ℕ) : R) * h.invChoose_mul k - hcmR
    · have hbig : ((a * d : ℕ) : ℤ) < |stepWeight d a k - 2 * ((m * d : ℕ) : ℤ)| :=
        lt_abs.mpr (Or.inr (by
          simp only [stepWeight]
          push_cast
          nlinarith [h.d_pos, show (a : ℤ) + 1 ≤ (k.1 : ℤ) + (m : ℤ) by omega]))
      rw [h.weightBound.eq_zero_of_mem hFv hbig, map_zero,
        h.weightBound.eq_zero_of_mem (DistSl2Module.F_mapsTo (R := R) (m * d) _ _ (by
          rw [h.proj_apply_of_mem_step k hv]
          exact _root_.Submodule.smul_mem _ _ (F_step_mem k (E_step_mem k hv)))) hbig]
  · push Not at hex
    rw [h.proj_apply_of_ne_step hv hex, map_zero]
    by_cases hex2 : ∃ j : Fin (a + 1), μ - 2 * ((m * d : ℕ) : ℤ) = stepWeight d a j
    · obtain ⟨j, hj⟩ := hex2
      by_cases hmj : m ≤ j.1
      · exact (hex ⟨j.1 - m, by omega⟩ (by
          simp only [stepWeight] at hj ⊢
          rw [show ((j.1 - m : ℕ) : ℤ) = (j.1 : ℤ) - (m : ℤ) by omega]
          push_cast at hj
          linarith)).elim
      · have hv0 : v = 0 := h.weightBound.eq_zero_of_mem hv (lt_abs.mpr (Or.inl (by
          simp only [stepWeight] at hj
          push_cast at hj ⊢
          nlinarith [h.d_pos])))
        simp [hv0]
    · push Not at hex2
      exact h.proj_apply_of_ne_step hFv hex2

private theorem proj_comp_F_not_dvd {r : ℕ} (hdvd : ¬ d ∣ r) {μ : ℤ} {v : M}
    (hv : v ∈ weightSpace R M μ) : h.proj (F R r v) = F R r (h.proj v) := by
  have hFv := DistSl2Module.F_mapsTo (R := R) r μ v hv
  rw [show F R r (h.proj v) = 0 from LinearMap.congr_fun (h.F_comp_proj_eq_zero_of_not_dvd hdvd) v]
  by_cases hex : ∃ j : Fin (a + 1), μ - 2 * (r : ℤ) = stepWeight d a j
  · obtain ⟨j, hj⟩ := hex
    rw [h.proj_apply_of_mem_step j (hj ▸ hFv)]
    by_cases hrj : r ≤ j.1 * d
    · have hEF := h.weightBound.E_F_eq_single_term (a := j.1 * d) (b := r) hv (by
        rw [Nat.min_eq_right hrj, Nat.cast_add, Nat.cast_sub hrj]
        simp only [stepWeight] at hj
        push_cast
        linarith)
      rw [Nat.min_eq_right hrj, Nat.sub_self, F_zero_apply] at hEF
      have hwt : ((a * d : ℕ) : ℤ) - 2 * ((j.1 * d - r : ℕ) : ℤ) = μ := by
        simp only [stepWeight] at hj
        rw [show ((j.1 * d - r : ℕ) : ℤ) = (j.1 : ℤ) * (d : ℤ) - (r : ℤ) by omega]
        push_cast
        linarith
      rw [hEF, h.E_eq_zero_of_not_dvd (j.1 * d - r)
        (fun hd => hdvd (by simpa [Nat.sub_sub_self hrj] using Nat.dvd_sub (dvd_mul_left d j.1) hd))
        v (hwt.symm ▸ hv), smul_zero, map_zero, smul_zero]
    · have hv0 : v = 0 := h.weightBound.eq_zero_of_mem hv (lt_abs.mpr (Or.inl (by
        simp only [stepWeight] at hj
        push_cast
        linarith [show (j.1 : ℤ) * (d : ℤ) < (r : ℤ) by exact_mod_cast not_le.mp hrj])))
      simp [hv0]
  · push Not at hex
    exact h.proj_apply_of_ne_step hFv hex

theorem proj_comp_F (r : ℕ) : h.proj ∘ₗ F R r = F R r ∘ₗ h.proj :=
  linearMap_ext_of_weightSpace fun _ _ hv => by
    by_cases hdvd : d ∣ r
    · obtain ⟨m, rfl⟩ := hdvd
      rw [mul_comm d m]
      exact h.proj_comp_F_mul m hv
    · exact h.proj_comp_F_not_dvd hdvd hv

/-- Derived via `StepSplitData.dualOp` self-duality from `proj_comp_F`. -/
theorem proj_comp_E (r : ℕ) : h.proj ∘ₗ E R r = E R r ∘ₗ h.proj := by
  have heq : (DualOp.equiv R M).toLinearMap ∘ₗ h.proj ∘ₗ E R r =
      (DualOp.equiv R M).toLinearMap ∘ₗ E R r ∘ₗ h.proj := by
    rw [← LinearMap.comp_assoc, ← h.dualOp_proj, LinearMap.comp_assoc]
    change h.dualOp.proj ∘ₗ F R r ∘ₗ (DualOp.equiv R M).toLinearMap =
      F R r ∘ₗ (DualOp.equiv R M).toLinearMap ∘ₗ h.proj
    rw [← LinearMap.comp_assoc, h.dualOp.proj_comp_F r, LinearMap.comp_assoc, h.dualOp_proj]
  exact LinearMap.ext fun x => (DualOp.equiv R M).injective (LinearMap.congr_fun heq x)

/-- Derived via `StepSplitData.dualOp` self-duality from `F_comp_proj_eq_zero_of_not_dvd`. -/
theorem E_comp_proj_eq_zero_of_not_dvd {r : ℕ} (hr : ¬ d ∣ r) : E R r ∘ₗ h.proj = 0 := by
  have h0 : F R (M := DualOp M) r ∘ₗ (DualOp.equiv R M).toLinearMap ∘ₗ h.proj = 0 := by
    rw [← h.dualOp_proj, ← LinearMap.comp_assoc, h.dualOp.F_comp_proj_eq_zero_of_not_dvd hr,
      LinearMap.zero_comp]
  exact LinearMap.ext fun x => (DualOp.equiv R M).injective <|
    (LinearMap.congr_fun h0 x).trans (map_zero _).symm

theorem proj_isHom : IsHom R h.proj :=
  ⟨map_weightProj_of_mapsTo_weightSpace fun μ v hv => by
    by_cases hex : ∃ k : Fin (a + 1), μ = stepWeight d a k
    · obtain ⟨k, rfl⟩ := hex
      rw [h.proj_apply_of_mem_step k hv]
      exact _root_.Submodule.smul_mem _ _ (F_step_mem k (E_step_mem k hv))
    · push Not at hex
      rw [h.proj_apply_of_ne_step hv hex]
      exact zero_mem _, h.proj_comp_E, h.proj_comp_F⟩

/-- Image `Dist(SL₂)`-submodule `range h.proj`. -/
noncomputable def rangeSubmodule : DistSl2.Submodule R M := DistSl2.Submodule.range h.proj_isHom

/-- Kernel `Dist(SL₂)`-submodule `ker h.proj`. -/
noncomputable def kerSubmodule : DistSl2.Submodule R M := DistSl2.Submodule.ker h.proj_isHom

theorem range_proj_eq_iSup :
    LinearMap.range h.proj =
      ⨆ k : Fin (a + 1), (weightSpace R M ((a * d : ℕ) : ℤ)).map (F R (k.1 * d)) := by
  refine le_antisymm ?_ (iSup_le fun k => ?_)
  · rintro _ ⟨x, rfl⟩
    simp only [proj, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply]
    exact _root_.Submodule.sum_mem _ fun k _ => _root_.Submodule.smul_mem _ _
      (_root_.Submodule.mem_iSup_of_mem k ⟨E R (k.1 * d) (weightProj R _ x),
        E_step_mem k (weightProj_mem _ x), rfl⟩)
  · rintro _ ⟨u, hu, rfl⟩
    exact ⟨F R (k.1 * d) u, h.proj_F_on_top k hu⟩

theorem weightSpace_top_le_range :
    weightSpace R M ((a * d : ℕ) : ℤ) ≤ h.rangeSubmodule.toSubmodule := fun v hv =>
  ⟨v, by simpa using h.proj_F_on_top 0 hv⟩

end StepSplitData

end DistSl2
