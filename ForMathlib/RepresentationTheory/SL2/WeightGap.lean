/-
Copyright (c) 2026 Spin-Jordan Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ForMathlib.LinearAlgebra.End.NegligibleIdeal
import ForMathlib.RepresentationTheory.SL2.CompleteReducibility
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Frobenius Weight-Gap Splitting, `StandardModule.jordanEquiv`, and Fiber Weight Decomposition

Specializes `StepSplitData.rangeEquiv` at `d = p` to `StepSplitData.rangeFrobIsotypicEquiv`
(`FrobTwist p (StandardModule R a)`), builds ring-level Frobenius step-`p` splitting data
`StepSplitData.of_frobGap` over any `[CommRing R] [Fact p.Prime] [CharP R p]`, proves
`HasFrobWeightGap.exists_isCompl_frobTwist` (`IsCompl U W`, `U ≃ V ⊗ L(b₁)^{(1)}`,
`HasWeightBound K W (p - 1)`), proves the sharp all-primes unipotent bottom-layer parity
vanishing theorem `subsingleton_bottomLayer_unipNilp`, constructs the ring-level Jordan-block
identification `StandardModule.jordanEquiv` under `IsUnit (a! : R)`, and provides non-injective
fiber weight-space decomposition `weightSpaceEquivOfDirectSumFiber` and
`IsHom.bottomLayerWeightSpaceEquiv`.
-/

open scoped DirectSum TensorProduct

namespace DistSl2

namespace StepSplitData

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] [DistSl2Module R M]

/-- Specialize `StepSplitData.rangeEquiv` at `d = p` to `FrobTwist p (StandardModule R a)`. -/
noncomputable def rangeFrobIsotypicEquiv {p a : ℕ} [Fact p.Prime] [CharP R p]
    (hp : StepSplitData R M p a) :
    IsotypicEquiv R hp.rangeSubmodule (weightSpace R M ((a * p : ℕ) : ℤ))
      (FrobTwist p (StandardModule R a)) :=
  have hlift : ∀ {TM : ℕ → Module.End R hp.rangeSubmodule}
      {TN : ℕ → Module.End R (StandardModule R a)},
      (∀ m, hp.rangeEquiv.toLinearMap ∘ₗ TM (m * p) =
        LinearMap.lTensor _ (TN m) ∘ₗ hp.rangeEquiv.toLinearMap) →
      (∀ r, ¬ p ∣ r → TM r = 0) → ∀ r,
      (hp.rangeEquiv.trans (LinearEquiv.lTensor _ (FrobTwist.equiv R p _))).toLinearMap ∘ₗ TM r =
        LinearMap.lTensor _ (FrobTwist.liftOp p TN r) ∘ₗ
          (hp.rangeEquiv.trans (LinearEquiv.lTensor _ (FrobTwist.equiv R p _))).toLinearMap :=
    fun {TM TN} hmul hndvd r => by
      by_cases hdr : p ∣ r
      · obtain ⟨m, rfl⟩ := hdr
        rw [mul_comm p m]
        ext x
        have h1 := LinearMap.congr_fun (hmul m) x
        simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
          LinearEquiv.trans_apply] at h1 ⊢
        have hl : LinearMap.lTensor (weightSpace R M ((a * p : ℕ) : ℤ))
              (FrobTwist.liftOp p TN (m * p)) ∘ₗ
              (LinearEquiv.lTensor _ (FrobTwist.equiv R p _)).toLinearMap =
            (LinearEquiv.lTensor _ (FrobTwist.equiv R p _)).toLinearMap ∘ₗ
              LinearMap.lTensor _ (TN m) :=
          TensorProduct.ext' fun _ _ => by
            simp [FrobTwist.liftOp, dvd_mul_left, Nat.mul_div_cancel _ hp.d_pos]
        have h2 := LinearMap.congr_fun hl (hp.rangeEquiv x)
        simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at h2
        rw [h1, ← h2]
      · ext x
        simp [hndvd r hdr, FrobTwist.liftOp, hdr]
  { toLinearEquiv := hp.rangeEquiv.trans (LinearEquiv.lTensor _ (FrobTwist.equiv R p _))
    map_E := hlift hp.rangeEquiv_intertwine_E_mul fun r hr =>
      LinearMap.ext fun ⟨_, y, hy⟩ => Subtype.ext <| by
        simpa [hy] using LinearMap.congr_fun (hp.E_comp_proj_eq_zero_of_not_dvd hr) y
    map_F := hlift hp.rangeEquiv_intertwine_F_mul fun r hr =>
      LinearMap.ext fun ⟨_, y, hy⟩ => Subtype.ext <| by
        simpa [hy] using LinearMap.congr_fun (hp.F_comp_proj_eq_zero_of_not_dvd hr) y
    map_weightProj := fun μ => by
      by_cases hμ : (p : ℤ) ∣ μ
      · obtain ⟨ν, rfl⟩ := hμ
        rw [mul_comm (p : ℤ) ν]
        have hl : LinearMap.lTensor (weightSpace R M ((a * p : ℕ) : ℤ))
              (weightProj R (M := FrobTwist p (StandardModule R a)) (ν * (p : ℤ))) ∘ₗ
              (LinearEquiv.lTensor _ (FrobTwist.equiv R p _)).toLinearMap =
            (LinearEquiv.lTensor _ (FrobTwist.equiv R p _)).toLinearMap ∘ₗ
              LinearMap.lTensor _ (weightProj R (M := StandardModule R a) ν) :=
          TensorProduct.ext' fun v n => by
            simpa [LinearMap.comp_apply] using congrArg (v ⊗ₜ[R] ·)
              (LinearMap.congr_fun (FrobTwist.weightProj_equiv_of_mul (R := R) (p := p) ν) n)
        change (LinearEquiv.lTensor _ (FrobTwist.equiv R p _)).toLinearMap ∘ₗ
          hp.rangeEquiv.toLinearMap ∘ₗ _ = _ ∘ₗ
          (LinearEquiv.lTensor _ (FrobTwist.equiv R p _)).toLinearMap ∘ₗ hp.rangeEquiv.toLinearMap
        rw [hp.rangeEquiv_intertwine_weightProj_mul ν, ← LinearMap.comp_assoc, ← hl,
          LinearMap.comp_assoc]
      · rw [hp.weightProj_range_eq_zero_of_not_dvd hμ, FrobTwist.weightProj_eq_zero_of_not_dvd hμ,
          LinearMap.comp_zero, LinearMap.lTensor_zero, LinearMap.zero_comp] }

/-- Ring-level Frobenius step-`p` splitting data from weight bound `b₁ * p` and gap `b₁ * p - 2`. -/
theorem of_frobGap {p b₁ : ℕ} [Fact p.Prime] [CharP R p]
    (hb₁ : b₁ < p) (hB : HasWeightBound R M (b₁ * p))
    (hgap : weightSpace R M (((b₁ * p : ℕ) : ℤ) - 2) = ⊥) : StepSplitData R M p b₁ := by
  have hcancel : ∀ {r : ℕ} {x : M}, ¬ p ∣ r → r • x = 0 → x = 0 := fun hr hx => by
    obtain ⟨u, hu⟩ := Ring.isUnit_natCast_of_not_dvd (R := R) hr
    rw [← Nat.cast_smul_eq_nsmul R, ← hu, ← Units.smul_def] at hx
    simpa using congrArg (u⁻¹ • ·) hx
  refine
    { d_pos := (Fact.out : p.Prime).pos
      weightBound := hB
      isUnit_choose := fun k hk => isUnit_of_dvd_unit (Nat.cast_dvd_cast
        ⟨k.factorial * (b₁ - k).factorial, by
          rw [← mul_assoc, Nat.choose_mul_factorial_mul_factorial hk]⟩)
        (Ring.isUnit_factorial_of_lt hb₁)
      F_eq_zero_of_not_dvd := fun r hr v hv => hcancel hr <| by
        have hr1 : 1 ≤ r := Nat.pos_of_ne_zero fun h0 => hr (h0 ▸ dvd_zero p)
        have hF1 : F R 1 v = 0 := by
          have hm : F R 1 v ∈ weightSpace R M (((b₁ * p : ℕ) : ℤ) - 2) := by
            simpa using DistSl2Module.F_mapsTo (R := R) 1 ((b₁ * p : ℕ) : ℤ) v hv
          rw [hgap] at hm
          exact (_root_.Submodule.mem_bot R).mp hm
        have hmul := LinearMap.congr_fun (DistSl2Module.F_mul (R := R) (M := M) (r - 1) 1) v
        simpa [Module.End.mul_apply, Nat.sub_add_cancel hr1, hF1,
          Nat.choose_symm_of_eq_add (Nat.sub_add_cancel hr1).symm] using hmul.symm
      E_eq_zero_of_not_dvd := fun r hr w hw => hcancel hr <| by
        have hr1 : 1 ≤ r := Nat.pos_of_ne_zero fun h0 => hr (h0 ▸ dvd_zero p)
        have hE1 : E R (r - 1) w = 0 := by
          have hwt : ((b₁ * p : ℕ) : ℤ) - 2 * (r : ℤ) + 2 * ((r - 1 : ℕ) : ℤ) =
              ((b₁ * p : ℕ) : ℤ) - 2 := by omega
          have hm : E R (r - 1) w ∈ weightSpace R M (((b₁ * p : ℕ) : ℤ) - 2) :=
            hwt ▸ DistSl2Module.E_mapsTo (R := R) (r - 1) _ w hw
          rw [hgap] at hm
          exact (_root_.Submodule.mem_bot R).mp hm
        have hmul := LinearMap.congr_fun (DistSl2Module.E_mul (R := R) (M := M) 1 (r - 1)) w
        simpa [Module.End.mul_apply, add_comm 1 (r - 1), Nat.sub_add_cancel hr1, hE1] using
          hmul.symm
      choose_mul_eq := fun m n => by
        have h := Ring.zcast_choose_mul_prime (R := R) (p := p) (m : ℤ) n
        rwa [← Nat.cast_mul, Ring.choose_natCast, Ring.choose_natCast, Int.cast_natCast,
          Int.cast_natCast] at h }

end StepSplitData

/-- Bundled Frobenius weight-gap hypotheses (`1 ≤ b₁ < p`, gap at `b₁ * p - 2`, outer weights on
`(b₁ - 2k)p` with dimension bounded by the top weight space). -/
structure HasFrobWeightGap (K M : Type*) [Field K] [AddCommGroup M] [Module K M]
    [DistSl2Module K M] (p b₁ : ℕ) : Prop where
  one_le : 1 ≤ b₁
  lt_prime : b₁ < p
  gap_eq_bot : weightSpace K M (((b₁ * p : ℕ) : ℤ) - 2) = ⊥
  outer_weights : ∀ μ : ℤ, ((p - 1 : ℕ) : ℤ) < |μ| → weightSpace K M μ ≠ ⊥ →
    ∃ k ≤ b₁, μ = ((b₁ : ℤ) - 2 * (k : ℤ)) * (p : ℤ)
  outer_finrank_le : ∀ k ≤ b₁, ((p - 1 : ℕ) : ℤ) < |((b₁ : ℤ) - 2 * (k : ℤ)) * (p : ℤ)| →
    Module.finrank K (weightSpace K M (((b₁ : ℤ) - 2 * (k : ℤ)) * (p : ℤ))) ≤
      Module.finrank K (weightSpace K M ((b₁ * p : ℕ) : ℤ))

namespace HasFrobWeightGap

variable {K M : Type*} [Field K] [AddCommGroup M] [Module K M] [DistSl2Module K M]
variable {p b₁ : ℕ} [Fact p.Prime] [CharP K p]

omit [CharP K p] in
theorem hasWeightBound (h : HasFrobWeightGap K M p b₁) : HasWeightBound K M (b₁ * p) :=
  fun μ hμ => by
  by_contra hne
  have hp : 1 ≤ p := (Fact.out : p.Prime).one_le
  have hgt : ((p - 1 : ℕ) : ℤ) < |μ| := by
    have : p ≤ b₁ * p := Nat.le_mul_of_pos_left p h.one_le
    omega
  obtain ⟨k, hk, rfl⟩ := h.outer_weights μ hgt hne
  have hle : |((b₁ : ℤ) - 2 * (k : ℤ)) * (p : ℤ)| ≤ ((b₁ * p : ℕ) : ℤ) := by
    rw [abs_mul, abs_of_nonneg (a := (p : ℤ)) (Nat.cast_nonneg p), Nat.cast_mul]
    exact mul_le_mul_of_nonneg_right (abs_le.mpr ⟨by omega, by omega⟩) (Nat.cast_nonneg p)
  omega

/-- Frobenius weight-gap splitting: `IsCompl U W`, `U ≃ V ⊗ L(b₁)^{(1)}`, and
`HasWeightBound K W (p - 1)`. -/
theorem exists_isCompl_frobTwist [Module.Finite K M] (h : HasFrobWeightGap K M p b₁) :
    ∃ (U W : DistSl2.Submodule K M),
      IsCompl U.toSubmodule W.toSubmodule ∧
      Nonempty (IsotypicEquiv K U (weightSpace K M ((b₁ * p : ℕ) : ℤ))
        (FrobTwist p (StandardModule K b₁))) ∧
      HasWeightBound K W (p - 1) := by
  let hs := StepSplitData.of_frobGap h.lt_prime h.hasWeightBound h.gap_eq_bot
  refine ⟨hs.rangeSubmodule, hs.kerSubmodule, hs.isCompl,
    ⟨hs.rangeFrobIsotypicEquiv⟩, fun μ hμ => ?_⟩
  by_cases hM : weightSpace K M μ = ⊥
  · exact eq_bot_iff.mpr fun x hx => Subtype.ext (by
      have : x.1 ∈ weightSpace K M μ := hx
      rwa [hM, _root_.Submodule.mem_bot] at this)
  · obtain ⟨k, hk, rfl⟩ := h.outer_weights μ hμ hM
    let k' : Fin (b₁ + 1) := ⟨k, Nat.lt_succ_of_le hk⟩
    let A := hs.rangeSubmodule.toSubmodule ⊓ weightSpace K M (StepSplitData.stepWeight p b₁ k')
    let B := hs.kerSubmodule.toSubmodule ⊓ weightSpace K M (StepSplitData.stepWeight p b₁ k')
    have hAB_inf : A ⊓ B = ⊥ :=
      bot_unique ((inf_le_inf inf_le_left inf_le_left).trans hs.isCompl.disjoint.le_bot)
    have hAB_sup : A ⊔ B = weightSpace K M (StepSplitData.stepWeight p b₁ k') := by
      refine le_antisymm (sup_le inf_le_right inf_le_right) fun v hv => ?_
      have hproj_mem : hs.proj v ∈ weightSpace K M (StepSplitData.stepWeight p b₁ k') :=
        hs.proj_isHom.mapsTo_weightSpace hv
      exact _root_.Submodule.mem_sup.mpr ⟨hs.proj v, ⟨⟨v, rfl⟩, hproj_mem⟩, v - hs.proj v,
        ⟨LinearMap.mem_ker.mpr (by rw [map_sub, show hs.proj (hs.proj v) = hs.proj v from
          LinearMap.congr_fun hs.isIdempotentElem_proj v, sub_self]), sub_mem hv hproj_mem⟩,
        add_sub_cancel _ _⟩
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq A B
    rw [hAB_sup, hAB_inf, finrank_bot, add_zero] at hsum
    let f : weightSpace K M ((b₁ * p : ℕ) : ℤ) →ₗ[K] A :=
      { toFun := fun u => ⟨F K (k * p) u.1, ⟨⟨F K (k * p) u.1, hs.proj_F_on_top k' u.2⟩,
          StepSplitData.F_step_mem k' u.2⟩⟩
        map_add' := fun _ _ => Subtype.ext (map_add _ _ _)
        map_smul' := fun _ _ => Subtype.ext (map_smul _ _ _) }
    have hf : Function.Injective f := fun u₁ u₂ heq => Subtype.ext <| by
      have hE : E K (k * p) (F K (k * p) u₁.1) = E K (k * p) (F K (k * p) u₂.1) :=
        congrArg (E K (k * p)) (congrArg Subtype.val heq)
      rw [hs.E_F_on_top k' u₁.2, hs.E_F_on_top k' u₂.2] at hE
      obtain ⟨u, hu⟩ := hs.isUnit_choose k hk
      rw [← hu, ← Units.smul_def, ← Units.smul_def] at hE
      simpa using congrArg (u⁻¹ • ·) hE
    have hleA : Module.finrank K (weightSpace K M ((b₁ * p : ℕ) : ℤ)) ≤ Module.finrank K A :=
      LinearMap.finrank_le_finrank_of_injective hf
    have hB0 : B = ⊥ := Submodule.finrank_eq_zero.mp (by
      have := h.outer_finrank_le k hk hμ
      dsimp only [StepSplitData.stepWeight, k'] at hsum
      omega)
    exact eq_bot_iff.mpr fun x hx => Subtype.ext (by
      have : x.1 ∈ B := ⟨x.2, hx⟩
      rwa [hB0, _root_.Submodule.mem_bot] at this)

/-- Sharp all-primes `BottomLayer (unipNilp K)` parity theorem for Frobenius weight-gap modules. -/
theorem subsingleton_bottomLayer_unipNilp [Module.Finite K M] (h : HasFrobWeightGap K M p b₁)
    {c : ℤ} (hpar : HasWeightParity K M c) {k : ℕ}
    (hk : p ≤ k ∨ ((k : ℤ) % 2 ≠ c % 2 ∧ (k = b₁ → p ≠ 2))) :
    Subsingleton (Module.End.BottomLayer (unipNilp K (M := M)) k) := by
  obtain ⟨U, W, hcompl, ⟨eU⟩, hW⟩ := h.exists_isCompl_frobTwist
  have eProd := Module.End.BottomLayer.equivProdOfIsCompl (unipNilp K (M := M)) hcompl
    (fun _ hx => U.unipNilp_mem h.hasWeightBound hx)
    (fun _ hx => W.unipNilp_mem h.hasWeightBound hx) k
  refine eProd.toEquiv.subsingleton_congr.mpr ?_
  have hsubW : Subsingleton (Module.End.BottomLayer ((unipNilp K (M := M)).restrict
      (fun _ hx => W.unipNilp_mem h.hasWeightBound hx)) k) := by
    rw [← W.unipNilp_eq_restrict h.hasWeightBound]
    have hp1 : p - 1 < p := Nat.sub_lt (Fact.out : p.Prime).pos Nat.one_pos
    exact subsingleton_bottomLayer_unipNilp_of_weightBound hW (Ring.isUnit_factorial_of_lt hp1)
      (W.hasWeightParity hpar) (by
        rcases hk with hpk | ⟨hmod, _⟩
        · exact Or.inl (by omega)
        · exact Or.inr hmod)
  have hsubU : Subsingleton (Module.End.BottomLayer ((unipNilp K (M := M)).restrict
      (fun _ hx => U.unipNilp_mem h.hasWeightBound hx)) k) := by
    rw [← U.unipNilp_eq_restrict h.hasWeightBound]
    have hB : HasWeightBound K (FrobTwist p (StandardModule K b₁)) (b₁ * p) :=
      FrobTwist.hasWeightBound (StandardModule.hasWeightBound K b₁)
    refine (eU.bottomLayerEquiv hB k).toEquiv.subsingleton_congr.mpr ?_
    have hconj : (LinearEquiv.lTensor (weightSpace K M ((b₁ * p : ℕ) : ℤ))
          (FrobTwist.equiv K p (StandardModule K b₁)).symm).toLinearMap ∘ₗ
          LinearMap.lTensor _ (unipNilp K (M := FrobTwist p (StandardModule K b₁))) =
        LinearMap.lTensor _ (unipNilp K (M := StandardModule K b₁)) ∘ₗ
          (LinearEquiv.lTensor _ (FrobTwist.equiv K p (StandardModule K b₁)).symm).toLinearMap :=
      TensorProduct.ext' fun v n => by
        have hfu := FrobTwist.equiv_comp_unipNilp (R := K) (p := p)
          (StandardModule.hasWeightBound K b₁)
        have h1 := LinearMap.congr_fun hfu ((FrobTwist.equiv K p (StandardModule K b₁)).symm n)
        simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
          LinearEquiv.apply_symm_apply] at h1
        have h2 := congrArg (FrobTwist.equiv K p (StandardModule K b₁)).symm h1.symm
        rw [LinearEquiv.symm_apply_apply] at h2
        simpa [LinearMap.comp_apply] using congrArg (v ⊗ₜ[K] ·) h2
    refine (Module.End.BottomLayer.equiv _ hconj k).toEquiv.subsingleton_congr.mpr ?_
    rcases eq_or_ne b₁ k with rfl | hne
    · have hp2 : p ≠ 2 := by
        rcases hk with hpk | ⟨_, h2⟩
        · exact absurd hpk (not_le.mpr h.lt_prime)
        · exact h2 rfl
      have hmodk : (b₁ : ℤ) % 2 ≠ c % 2 := by
        rcases hk with hpk | ⟨hmod, _⟩
        · exact absurd hpk (not_le.mpr h.lt_prime)
        · exact hmod
      have hpodd : p % 2 = 1 := ((Fact.out : p.Prime).eq_two_or_odd).resolve_left hp2
      have hbot : weightSpace K M ((b₁ * p : ℕ) : ℤ) = ⊥ := hpar _ (by
        rw [Nat.cast_mul, Int.mul_emod, show ((p : ℤ) % 2) = 1 by exact_mod_cast hpodd, mul_one,
          Int.emod_emod]
        exact hmodk)
      have : Subsingleton (weightSpace K M ((b₁ * p : ℕ) : ℤ)) :=
        _root_.Submodule.subsingleton_iff_eq_bot.mpr hbot
      infer_instance
    · exact StandardModule.subsingleton_bottomLayer_tensor (Ring.isUnit_factorial_of_lt h.lt_prime)
        hne.symm
  exact inferInstance

end HasFrobWeightGap

section JordanAndFiber

/-- Action of `unipNilp R ^ m` on `single R a 0 1`: lower-triangular with diagonal `m!`. -/
private theorem standardModule_unipNilp_pow_single_zero {R : Type*} [Ring R] (a m : ℕ) :
    (∀ i : Fin (a + 1), i.1 < m →
        StandardModule.equiv R a ((unipNilp R (M := StandardModule R a) ^ m)
          (StandardModule.single R a 0 1)) i = 0) ∧
      (∀ hm : m ≤ a,
        StandardModule.equiv R a ((unipNilp R (M := StandardModule R a) ^ m)
          (StandardModule.single R a 0 1)) ⟨m, Nat.lt_succ_of_le hm⟩ = (m.factorial : R)) := by
  induction m with
  | zero => exact ⟨fun _ hi => absurd hi (Nat.not_lt_zero _), fun _ => by
      simp [Module.End.one_eq_id, StandardModule.equiv_single]⟩
  | succ m ih =>
    have hstep (i : Fin (a + 1)) :
        StandardModule.equiv R a ((unipNilp R (M := StandardModule R a) ^ (m + 1))
          (StandardModule.single R a 0 1)) i = ∑ r ∈ Finset.range a,
          if h : r + 1 ≤ i.1 then i.1.choose (r + 1) • StandardModule.equiv R a
            ((unipNilp R ^ m) (StandardModule.single R a 0 1)) ⟨i.1 - (r + 1), by omega⟩
          else 0 := by
      rw [pow_succ', Module.End.mul_apply, (StandardModule.hasWeightBound R a).unipNilp_eq_sum,
        LinearMap.sum_apply, map_sum, Finset.sum_apply]
      exact Finset.sum_congr rfl fun r _ => StandardModule.equiv_F_apply R a (r + 1) _ i
    refine ⟨fun i hi => ?_, fun hm => ?_⟩
    · rw [hstep]
      exact Finset.sum_eq_zero fun r _ => by
        split_ifs with hr
        · rw [ih.1 ⟨i.1 - (r + 1), by omega⟩ (by dsimp; omega), smul_zero]
        · rfl
    · rw [hstep, Finset.sum_eq_single 0]
      · simp only [zero_add, show 1 ≤ m + 1 by omega, ↓reduceDIte, Nat.add_sub_cancel,
          Nat.choose_one_right, ih.2 (by omega), nsmul_eq_mul, Nat.factorial_succ, Nat.cast_mul]
      · exact fun r _ hr0 => by
          split_ifs with hr
          · rw [ih.1 ⟨m + 1 - (r + 1), by omega⟩ (by dsimp at hr ⊢; omega), smul_zero]
          · rfl
      · exact fun hn => absurd (Finset.mem_range.mpr (by omega)) hn

/-- Ring-level Jordan-block identification `(Fin (a + 1) → R) ≃ₗ[R] StandardModule R a`
intertwining `JordanBlock.shift R (a + 1)` with `unipNilp R`, valid over any `[Ring R]`
in which `a!` is a unit. -/
noncomputable def StandardModule.jordanEquiv {R : Type*} [Ring R] {a : ℕ}
    (ha : IsUnit ((a.factorial : ℕ) : R)) :
    (Fin (a + 1) → R) ≃ₗ[R] StandardModule R a := by
  have hpow : (unipNilp R (M := StandardModule R a) ^ (a + 1))
      (StandardModule.single R a 0 1) = 0 :=
    (StandardModule.equiv R a).injective <| funext fun i =>
      (standardModule_unipNilp_pow_single_zero a (a + 1)).1 i i.2
  let φ := JordanBlock.ofKerPow (N := unipNilp R (M := StandardModule R a))
    (d := a + 1) (StandardModule.single R a 0 1) hpow
  have hunit (k : ℕ) (hk : k ≤ a) : IsUnit ((k.factorial : ℕ) : R) := by
    obtain ⟨q, hq⟩ := Nat.factorial_dvd_factorial hk
    obtain ⟨u, hu⟩ := ha
    refine ⟨⟨(k.factorial : R), (q : R) * (u⁻¹ : Rˣ), ?_, ?_⟩, rfl⟩
    · rw [← mul_assoc, ← Nat.cast_mul, ← hq, ← hu, Units.mul_inv]
    · rw [mul_assoc, (Nat.cast_commute k.factorial ((u⁻¹ : Rˣ) : R)).symm.eq, ← mul_assoc,
        ← Nat.cast_mul, mul_comm q, ← hq, ← hu, Units.mul_inv]
  have hφ_apply (f : Fin (a + 1) → R) (i : Fin (a + 1)) :
      StandardModule.equiv R a (φ f) i =
        ∑ j : Fin (a + 1), f j * StandardModule.equiv R a
          ((unipNilp R (M := StandardModule R a) ^ j.1) (StandardModule.single R a 0 1)) i := by
    simp only [φ, JordanBlock.ofKerPow, LinearMap.funLinearComb, LinearMap.coe_mk, AddHom.coe_mk,
      map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine LinearEquiv.ofBijective φ ⟨(injective_iff_map_eq_zero φ).mpr fun f hf => ?_, ?_⟩
  · have hzero : ∀ k, ∀ hk : k ≤ a, f ⟨k, Nat.lt_succ_of_le hk⟩ = 0 := fun k =>
      Nat.strong_induction_on k fun k ih hk => by
        let i : Fin (a + 1) := ⟨k, Nat.lt_succ_of_le hk⟩
        have hi := congrFun (congrArg (StandardModule.equiv R a) hf) i
        rw [map_zero, Pi.zero_apply, hφ_apply, Finset.sum_eq_single i] at hi
        · rw [(standardModule_unipNilp_pow_single_zero a k).2 hk] at hi
          exact (hunit k hk).mul_left_eq_zero.mp hi
        · intro j _ hne
          rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
          · rw [ih j.1 hlt (by omega), zero_mul]
          · rw [(standardModule_unipNilp_pow_single_zero a j.1).1 i hgt, mul_zero]
        · exact fun hn => absurd (Finset.mem_univ _) hn
    exact funext fun i => hzero i.1 (Nat.lt_succ_iff.mp i.2)
  · intro y
    have hmatch : ∀ m ≤ a + 1, ∃ f : Fin (a + 1) → R,
        ∀ i : Fin (a + 1), i.1 < m → StandardModule.equiv R a (φ f) i =
          StandardModule.equiv R a y i := fun m => by
      induction m with
      | zero => exact fun _ => ⟨0, fun _ hi => absurd hi (Nat.not_lt_zero _)⟩
      | succ m ih =>
        intro hm
        obtain ⟨f, hf⟩ := ih (Nat.le_of_succ_le hm)
        obtain ⟨u, hu⟩ := hunit m (by omega)
        let j : Fin (a + 1) := ⟨m, hm⟩
        let c : R := (StandardModule.equiv R a y j - StandardModule.equiv R a (φ f) j) * (u⁻¹ : Rˣ)
        refine ⟨f + Pi.single j c, fun i hi => ?_⟩
        rw [map_add, map_add, Pi.add_apply, JordanBlock.ofKerPow_single, map_smul, Pi.smul_apply,
          smul_eq_mul]
        rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hlt | heq
        · rw [(standardModule_unipNilp_pow_single_zero a m).1 i hlt, mul_zero, add_zero, hf i hlt]
        · obtain rfl : i = j := Fin.ext heq
          rw [(standardModule_unipNilp_pow_single_zero a m).2 (by omega), ← hu,
            show c * (u : R) = StandardModule.equiv R a y j - StandardModule.equiv R a (φ f) j from
              by simp only [c, mul_assoc, Units.inv_mul, mul_one], add_sub_cancel]
    obtain ⟨f, hf⟩ := hmatch (a + 1) le_rfl
    exact ⟨f, (StandardModule.equiv R a).injective <| funext fun i => hf i i.2⟩

theorem StandardModule.jordanEquiv_intertwine_shift {R : Type*} [Ring R] {a : ℕ}
    (ha : IsUnit ((a.factorial : ℕ) : R)) :
    (StandardModule.jordanEquiv ha).toLinearMap ∘ₗ JordanBlock.shift R (a + 1) =
      unipNilp R (M := StandardModule R a) ∘ₗ (StandardModule.jordanEquiv ha).toLinearMap :=
  JordanBlock.ofKerPow_intertwine (N := unipNilp R (M := StandardModule R a))
    (StandardModule.single R a 0 1)
    ((StandardModule.equiv R a).injective <| funext fun i =>
      (standardModule_unipNilp_pow_single_zero a (a + 1)).1 i i.2)

theorem StandardModule.jordanEquiv_intertwine_unip {R : Type*} [Ring R] {a : ℕ}
    (ha : IsUnit ((a.factorial : ℕ) : R)) :
    (StandardModule.jordanEquiv ha).toLinearMap ∘ₗ JordanBlock.unip R (a + 1) =
      (1 + unipNilp R (M := StandardModule R a)) ∘ₗ
        (StandardModule.jordanEquiv ha).toLinearMap := by
  rw [JordanBlock.unip, LinearMap.comp_add, LinearMap.add_comp,
    StandardModule.jordanEquiv_intertwine_shift]
  rfl

theorem StandardModule.jordanEquiv_one (R : Type*) [Ring R] :
    (StandardModule.jordanEquiv (R := R) (a := 1) (by simp)).symm = StandardModule.equiv R 1 := by
  have heq : (StandardModule.jordanEquiv (R := R) (a := 1) (by simp)).toLinearMap =
      (StandardModule.equiv R 1).symm.toLinearMap := (Pi.basisFun R (Fin 2)).ext fun k => by
    have h0 : StandardModule.jordanEquiv (R := R) (a := 1) (by simp) (Pi.single 0 1) =
        StandardModule.single R 1 0 1 :=
      (JordanBlock.ofKerPow_single (N := unipNilp R (M := StandardModule R 1))
        (StandardModule.single R 1 0 1)
        ((StandardModule.equiv R 1).injective <| funext fun i =>
          (standardModule_unipNilp_pow_single_zero 1 2).1 i i.2) 0 1).trans
        (by simp [Module.End.one_eq_id])
    fin_cases k
    · simpa [StandardModule.single, Pi.basisFun_apply] using h0
    · have hshift := LinearMap.congr_fun
        (StandardModule.jordanEquiv_intertwine_shift (R := R) (a := 1) (by simp)) (Pi.single 0 1)
      have hunip : unipNilp R (M := StandardModule R 1) = F R 1 := by
        simpa [Finset.sum_range_one] using (StandardModule.hasWeightBound R 1).unipNilp_eq_sum
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, JordanBlock.shift_single,
        h0, hunip, StandardModule.F_single] at hshift
      simpa [StandardModule.single, Pi.basisFun_apply] using hshift
  exact congrArg LinearEquiv.symm (LinearEquiv.toLinearMap_injective heq)

/-- Non-injective fiber weight-space identification for any direct-sum decomposition with
arbitrary weight map `wt : α → ℤ` over `[Ring R]`. -/
noncomputable def weightSpaceEquivOfDirectSumFiber {R W α : Type*} [Ring R]
    [AddCommGroup W] [Module R W] [DistSl2Module R W] [DecidableEq α]
    {G : α → Type*} [∀ d, AddCommGroup (G d)] [∀ d, Module R (G d)]
    (e : W ≃ₗ[R] ⨁ d : α, G d) (wt : α → ℤ)
    (hmem : ∀ d x, e.symm (DirectSum.lof R α G d x) ∈ weightSpace R W (wt d)) (μ : ℤ) :
    ↥(weightSpace R W μ) ≃ₗ[R] ⨁ d : { d : α // wt d = μ }, G d.1 :=
  let fwd : ↥(weightSpace R W μ) →ₗ[R] ⨁ d : { d : α // wt d = μ }, G d.1 :=
    (DirectSum.toModule R α _ fun d =>
      if h : wt d = μ then DirectSum.lof R _ (fun d : { d : α // wt d = μ } => G d.1) ⟨d, h⟩
      else 0) ∘ₗ e.toLinearMap ∘ₗ (weightSpace R W μ).subtype
  let bwd : (⨁ d : { d : α // wt d = μ }, G d.1) →ₗ[R] ↥(weightSpace R W μ) :=
    DirectSum.toModule R _ _ fun ⟨d, hd⟩ =>
      (e.symm.toLinearMap ∘ₗ DirectSum.lof R α G d).codRestrict (weightSpace R W μ)
        fun x => hd ▸ hmem d x
  LinearEquiv.ofLinearMap fwd bwd
    (DirectSum.linearMap_ext R fun d => LinearMap.ext fun x => by simp [fwd, bwd, d.2])
    (LinearMap.ext fun ⟨w, hw⟩ => Subtype.ext <| by
      classical
      have hdecomp : w = ∑ d ∈ (e w).support, e.symm (DirectSum.lof R α G d (e w d)) :=
        e.injective <| by
          rw [map_sum]
          conv_lhs => rw [← DFinsupp.sum_single (f := e w)]
          exact Finset.sum_congr rfl fun d _ => (e.apply_symm_apply _).symm
      change ((weightSpace R W μ).subtype (bwd (fwd ⟨w, hw⟩))) = w
      conv_rhs => rw [← weightProj_apply_of_mem hw, hdecomp, map_sum]
      simp only [fwd, LinearMap.comp_apply, _root_.Submodule.coe_subtype,
        LinearEquiv.coe_toLinearMap]
      conv_lhs => rw [← DirectSum.sum_support_of (e w)]
      rw [map_sum, map_sum, AddSubmonoidClass.coe_finsetSum]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [← DirectSum.lof_eq_of R, DirectSum.toModule_lof]
      split_ifs with hd
      · dsimp only [bwd]
        rw [DirectSum.toModule_lof]
        exact (weightProj_apply_of_mem (hd ▸ hmem d (e w d))).symm
      · simp [(weightProj_apply_of_ne (Ne.symm hd) (hmem d (e w d))).symm])

/-- Fiber weight-space decomposition lifted to `Module.End.BottomLayer N k` along any
`hN : IsHom R N` intertwining `e : W ≃ₗ[R] ⨁ d, G d` with `DirectSum.lmap N_d`. -/
noncomputable def IsHom.bottomLayerWeightSpaceEquiv {R W α : Type*} [Ring R]
    [AddCommGroup W] [Module R W] [DistSl2Module R W] [DecidableEq α]
    {N : Module.End R W} (hN : IsHom R N)
    {G : α → Type*} [∀ d, AddCommGroup (G d)] [∀ d, Module R (G d)]
    {N_d : ∀ d, Module.End R (G d)} (e : W ≃ₗ[R] ⨁ d : α, G d)
    (heN : e.toLinearMap ∘ₗ N = DirectSum.lmap N_d ∘ₗ e.toLinearMap)
    (wt : α → ℤ) (hmem : ∀ d x, e.symm (DirectSum.lof R α G d x) ∈ weightSpace R W (wt d))
    (k : ℕ) (μ : ℤ) :
    letI := hN.distSl2ModuleBottomLayer k
    ↥(weightSpace R (Module.End.BottomLayer N k) μ) ≃ₗ[R]
      ⨁ d : { d : α // wt d = μ }, Module.End.BottomLayer (N_d d.1) k :=
  letI := hN.distSl2ModuleBottomLayer k
  let eBot : Module.End.BottomLayer N k ≃ₗ[R] ⨁ d : α, Module.End.BottomLayer (N_d d) k :=
    (Module.End.BottomLayer.equiv e heN k).trans (Module.End.BottomLayer.directSumEquiv N_d k)
  weightSpaceEquivOfDirectSumFiber eBot wt (fun d z =>
    _root_.Submodule.Quotient.induction_on _ z fun ⟨y, _⟩ => by
      simp only [eBot, LinearEquiv.trans_symm, LinearEquiv.trans_apply,
        Module.End.BottomLayer.directSumEquiv_symm_lof]
      exact ⟨⟨e.symm (DirectSum.lof R α G d y), _⟩, hmem d y, rfl⟩) μ

end JordanAndFiber

end DistSl2
