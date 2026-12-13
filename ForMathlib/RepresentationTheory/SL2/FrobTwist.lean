/-
Copyright (c) 2026 Spin-Jordan Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ForMathlib.RepresentationTheory.SL2.DistModule
import ForMathlib.RingTheory.BinomialLucas

/-!
# Frobenius Twist `N^{(1)}` of a `Dist(SL₂)`-Module

Constructs the Frobenius twist `FrobTwist p N` of any `DistSl2Module R N` over a ring `[Ring R]`
with `[Fact p.Prime] [CharP R p]`, proves `HasWeightBound (B * p)`, and shows that
`FrobTwist.equiv R p N` intertwines `unipNilp R` verbatim.
-/

open scoped DirectSum

namespace DistSl2

/-- Induction principle for membership in an indexed `⨆ i, ⨆ (_ : f i = k), U i`. -/
theorem iSup_eq_induction {R N ι κ : Type*} [Ring R] [AddCommGroup N] [Module R N]
    {f : ι → κ} {U : ι → _root_.Submodule R N} (motive : N → Prop) {k : κ} {v : N}
    (hv : v ∈ ⨆ (i : ι) (_ : f i = k), U i)
    (hzero : motive 0) (hadd : ∀ x y, motive x → motive y → motive (x + y))
    (hmem : ∀ i, f i = k → ∀ x ∈ U i, motive x) : motive v :=
  _root_.Submodule.iSup_induction (motive := motive) _ hv
    (fun i _ hx => _root_.Submodule.iSup_induction (motive := motive) _ hx
      (fun hi y hy => hmem i hi y hy) hzero hadd)
    hzero hadd

/-- Frobenius twist `N^{(1)}` of a `DistSl2Module R N` in characteristic `p`. -/
def FrobTwist (_p : ℕ) (N : Type*) : Type _ := N

namespace FrobTwist

variable {R N : Type*} [Ring R] [AddCommGroup N] [Module R N]

instance (p : ℕ) : AddCommGroup (FrobTwist p N) := inferInstanceAs (AddCommGroup N)

instance (p : ℕ) : Module R (FrobTwist p N) := inferInstanceAs (Module R N)

def equiv (R : Type*) (p : ℕ) (N : Type*) [Ring R] [AddCommGroup N] [Module R N] :
    N ≃ₗ[R] FrobTwist p N := LinearEquiv.refl R N

/-- Weight `μ` subspace of `FrobTwist p N` (supported on multiples of `p`). -/
def frobWeight [DistSl2Module R N] (p : ℕ) (μ : ℤ) : _root_.Submodule R (FrobTwist p N) :=
  ⨆ (ν : ℤ) (_ : ν * (p : ℤ) = μ), (weightSpace R N ν).map (equiv R p N).toLinearMap

/-- Lift a divided-power family `T r` to `FrobTwist p N` (`T (r / p)` when `p ∣ r`, else `0`). -/
def liftOp (p : ℕ) (T : ℕ → Module.End R N) (r : ℕ) : Module.End R (FrobTwist p N) :=
  if p ∣ r then (equiv R p N).toLinearMap ∘ₗ T (r / p) ∘ₗ (equiv R p N).symm.toLinearMap else 0

private theorem liftOp_mul {p : ℕ} [Fact p.Prime] [CharP R p] {T : ℕ → Module.End R N}
    (hT : ∀ a b, T a * T b = ((a + b).choose a) • T (a + b)) (a b : ℕ) :
    liftOp (R := R) p T a * liftOp p T b = ((a + b).choose a) • liftOp p T (a + b) := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hndvd {x y : ℕ} (hx : ¬ p ∣ x) : ((x + y).choose x) • liftOp (R := R) p T (x + y) = 0 := by
    by_cases hxy : p ∣ x + y
    · obtain ⟨q, hq⟩ := hxy
      have hch : (((x + y).choose x : ℕ) : R) = 0 := by
        rw [hq, mul_comm p q]
        have h := Ring.zcast_choose_mul_prime_of_not_dvd (R := R) (p := p) (q : ℤ) hx
        rwa [show (q : ℤ) * (p : ℤ) = ((q * p : ℕ) : ℤ) from (Nat.cast_mul q p).symm,
          Ring.choose_natCast, Int.cast_natCast] at h
      ext z
      simp [← Nat.cast_smul_eq_nsmul R, hch]
    · simp [liftOp, hxy]
  by_cases ha : p ∣ a
  · by_cases hb : p ∣ b
    · obtain ⟨a', rfl⟩ := ha
      obtain ⟨b', rfl⟩ := hb
      have hab : p ∣ p * a' + p * b' := dvd_add (dvd_mul_right p a') (dvd_mul_right p b')
      have hch : (((p * a' + p * b').choose (p * a') : ℕ) : R) =
          (((a' + b').choose a' : ℕ) : R) := by
        have h := Ring.zcast_choose_mul_prime (R := R) (p := p) ((a' + b' : ℕ) : ℤ) a'
        rwa [show ((a' + b' : ℕ) : ℤ) * (p : ℤ) = (((a' + b') * p : ℕ) : ℤ) from
            (Nat.cast_mul _ _).symm, Ring.choose_natCast, Ring.choose_natCast, Int.cast_natCast,
          Int.cast_natCast, add_mul, mul_comm a' p, mul_comm b' p] at h
      ext x
      simp only [liftOp, dvd_mul_right, hab, ↓reduceIte, Module.End.mul_apply, LinearMap.comp_apply,
        LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply, LinearMap.smul_apply,
        ← Nat.cast_smul_eq_nsmul R, hch]
      rw [Nat.mul_div_cancel_left _ hp, Nat.mul_div_cancel_left _ hp, ← mul_add,
        Nat.mul_div_cancel_left _ hp]
      simpa [Module.End.mul_apply, ← Nat.cast_smul_eq_nsmul R] using
        congrArg (equiv R p N) (LinearMap.congr_fun (hT a' b') ((equiv R p N).symm x))
    · rw [show liftOp (R := R) p T b = 0 by simp [liftOp, hb], mul_zero,
        ← Nat.choose_symm (Nat.le_add_right a b), Nat.add_sub_cancel_left, add_comm a b, hndvd hb]
  · rw [show liftOp (R := R) p T a = 0 by simp [liftOp, ha], zero_mul, hndvd ha]

private theorem liftOp_mapsTo {p : ℕ} [Fact p.Prime] [DistSl2Module R N]
    {T : ℕ → Module.End R N} {δ : ℤ}
    (hT : ∀ (r : ℕ) (ν : ℤ), ∀ w ∈ weightSpace R N ν, T r w ∈ weightSpace R N (ν + δ * (r : ℤ)))
    (r : ℕ) (μ : ℤ) (v : FrobTwist p N) (hv : v ∈ frobWeight (R := R) p μ) :
    liftOp p T r v ∈ frobWeight (R := R) p (μ + δ * (r : ℤ)) :=
  iSup_eq_induction (fun x => liftOp p T r x ∈ frobWeight (R := R) p (μ + δ * (r : ℤ))) hv
    (by simp) (fun _ _ hx hy => by rw [map_add]; exact add_mem hx hy) (by
      rintro ν hν _ ⟨w, hw, rfl⟩
      by_cases hr : p ∣ r
      · obtain ⟨r', rfl⟩ := hr
        refine _root_.Submodule.mem_iSup_of_mem (ν + δ * (r' : ℤ))
          (_root_.Submodule.mem_iSup_of_mem (by rw [← hν]; push_cast; ring)
            ⟨T r' w, hT r' ν w hw, by
              simp [liftOp, Nat.mul_div_cancel_left _ (Fact.out : p.Prime).pos]⟩)
      · simp [liftOp, hr])

private theorem frob_E_F_comm {p : ℕ} [Fact p.Prime] [CharP R p] [DistSl2Module R N]
    (a b : ℕ) (μ : ℤ) (v : FrobTwist p N) (hv : v ∈ frobWeight (R := R) p μ) :
    liftOp p (DistSl2Module.E (R := R) (M := N)) a
        (liftOp p (DistSl2Module.F (R := R) (M := N)) b v) =
      ∑ j ∈ Finset.range (min a b + 1), Ring.choose (μ + (a : ℤ) - (b : ℤ)) j •
        liftOp p (DistSl2Module.F (R := R) (M := N)) (b - j)
          (liftOp p (DistSl2Module.E (R := R) (M := N)) (a - j) v) := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  let Ef := liftOp (R := R) p (DistSl2Module.E (R := R) (M := N))
  let Ff := liftOp (R := R) p (DistSl2Module.F (R := R) (M := N))
  refine iSup_eq_induction (fun x => Ef a (Ff b x) = ∑ j ∈ Finset.range (min a b + 1),
    Ring.choose (μ + (a : ℤ) - (b : ℤ)) j • Ff (b - j) (Ef (a - j) x)) hv (by simp)
    (fun _ _ hx hy => by simp [map_add, hx, hy, Finset.sum_add_distrib]) ?_
  rintro ν rfl _ ⟨w, hw, rfl⟩
  simp only [LinearEquiv.coe_toLinearMap]
  by_cases hab : p ∣ a ∧ p ∣ b
  · obtain ⟨⟨a', rfl⟩, ⟨b', rfl⟩⟩ := hab
    have hL : Ef (p * a') (Ff (p * b') (equiv R p N w)) =
        ∑ k ∈ Finset.range (min a' b' + 1), Ring.choose (ν + (a' : ℤ) - (b' : ℤ)) k •
          equiv R p N (F R (b' - k) (E R (a' - k) w)) := by
      simp only [Ef, Ff, liftOp, dvd_mul_right, ↓reduceIte, LinearMap.comp_apply,
        LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply, Nat.mul_div_cancel_left _ hp]
      rw [DistSl2Module.E_F_comm a' b' ν w hw, map_sum]
      exact Finset.sum_congr rfl fun k _ => map_zsmul _ _ _
    rw [hL]
    have hzero : ∑ j ∈ (Finset.range (min (p * a') (p * b') + 1)).filter (fun j => ¬ p ∣ j),
        Ring.choose (ν * (p : ℤ) + ((p * a' : ℕ) : ℤ) - ((p * b' : ℕ) : ℤ)) j •
          Ff (p * b' - j) (Ef (p * a' - j) (equiv R p N w)) = 0 :=
      Finset.sum_eq_zero fun j hj => by
        have hle : j ≤ p * a' := le_trans
          (Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hj).1)) (min_le_left _ _)
        have hnd : ¬ p ∣ (p * a' - j) := fun hd =>
          (Finset.mem_filter.mp hj).2 ((Nat.dvd_sub_iff_right hle (dvd_mul_right p a')).mp hd)
        simp [Ef, liftOp, hnd]
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (min (p * a') (p * b') + 1))
      (fun j => p ∣ j), hzero, add_zero]
    refine Finset.sum_nbij' (fun k => p * k) (fun j => j / p)
      (fun k hk => Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_iff.mpr <|
        le_min (Nat.mul_le_mul_left p (le_trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
            (min_le_left _ _)))
          (Nat.mul_le_mul_left p (le_trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
            (min_le_right _ _)))), dvd_mul_right p k⟩)
      (fun j hj => Finset.mem_range.mpr (by
        obtain ⟨k, rfl⟩ := (Finset.mem_filter.mp hj).2
        rw [Nat.mul_div_cancel_left _ hp, Nat.lt_succ_iff]
        have hlt := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hj).1)
        exact le_min (Nat.le_of_mul_le_mul_left (le_trans hlt (min_le_left _ _)) hp)
          (Nat.le_of_mul_le_mul_left (le_trans hlt (min_le_right _ _)) hp)))
      (fun k _ => Nat.mul_div_cancel_left _ hp)
      (fun j hj => Nat.mul_div_cancel' (Finset.mem_filter.mp hj).2)
      fun k _ => by
        have hch : ((Ring.choose (ν * (p : ℤ) + ((p * a' : ℕ) : ℤ) - ((p * b' : ℕ) : ℤ))
              (p * k) : ℤ) : R) = ((Ring.choose (ν + (a' : ℤ) - (b' : ℤ)) k : ℤ) : R) := by
          rw [show ν * (p : ℤ) + ((p * a' : ℕ) : ℤ) - ((p * b' : ℕ) : ℤ) =
            (ν + (a' : ℤ) - (b' : ℤ)) * (p : ℤ) by push_cast; ring, mul_comm p k]
          exact Ring.zcast_choose_mul_prime (ν + (a' : ℤ) - (b' : ℤ)) k
        simp only [Ef, Ff, liftOp, ← Nat.mul_sub, dvd_mul_right, ↓reduceIte, LinearMap.comp_apply,
          LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply,
          Nat.mul_div_cancel_left _ hp, ← Int.cast_smul_eq_zsmul R, hch]
  · have hL : Ef a (Ff b (equiv R p N w)) = 0 := by
      by_cases ha : p ∣ a
      · simp [Ef, Ff, liftOp, show ¬ p ∣ b from fun hb => hab ⟨ha, hb⟩]
      · simp [Ef, Ff, liftOp, ha]
    rw [hL, Eq.comm]
    refine Finset.sum_eq_zero fun j hj => ?_
    have hle : j ≤ min a b := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    by_cases hda : p ∣ (a - j)
    · by_cases hdb : p ∣ (b - j)
      · obtain ⟨q₁, hq₁⟩ := hda
        obtain ⟨q₂, hq₂⟩ := hdb
        have hjnd : ¬ p ∣ j := fun hdj => hab ⟨by
          rw [← Nat.sub_add_cancel (le_trans hle (min_le_left a b)), hq₁]
          exact dvd_add (dvd_mul_right p q₁) hdj, by
          rw [← Nat.sub_add_cancel (le_trans hle (min_le_right a b)), hq₂]
          exact dvd_add (dvd_mul_right p q₂) hdj⟩
        have hch : ((Ring.choose (ν * (p : ℤ) + (a : ℤ) - (b : ℤ)) j : ℤ) : R) = 0 := by
          have hab' : (a : ℤ) - (b : ℤ) = ((p * q₁ : ℕ) : ℤ) - ((p * q₂ : ℕ) : ℤ) := by omega
          push_cast at hab'
          rw [show ν * (p : ℤ) + (a : ℤ) - (b : ℤ) = (ν + (q₁ : ℤ) - (q₂ : ℤ)) * (p : ℤ) by
            linarith]
          exact Ring.zcast_choose_mul_prime_of_not_dvd (ν + (q₁ : ℤ) - (q₂ : ℤ)) hjnd
        rw [← Int.cast_smul_eq_zsmul R, hch, zero_smul]
      · simp [Ff, liftOp, hdb]
    · simp [Ef, liftOp, hda]

instance {p : ℕ} [Fact p.Prime] [CharP R p] [DistSl2Module R N] :
    DistSl2Module R (FrobTwist p N) where
  weightSpace := frobWeight p
  weightSpace_isInternal :=
    isInternal_extendByBot (mul_left_injective₀ (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero))
      (equiv R p N) (DistSl2Module.weightSpace_isInternal (R := R) (M := N))
  E := liftOp p (DistSl2Module.E (R := R) (M := N))
  F := liftOp p (DistSl2Module.F (R := R) (M := N))
  E_zero := LinearMap.ext fun _ => by simp [liftOp]
  F_zero := LinearMap.ext fun _ => by simp [liftOp]
  E_mul := liftOp_mul (DistSl2Module.E_mul (R := R) (M := N))
  F_mul := liftOp_mul (DistSl2Module.F_mul (R := R) (M := N))
  E_mapsTo := liftOp_mapsTo (δ := 2) (DistSl2Module.E_mapsTo (R := R) (M := N))
  F_mapsTo r μ v hv := by
    simpa [sub_eq_add_neg, neg_mul] using liftOp_mapsTo (δ := -2)
      (fun (s : ℕ) (ν : ℤ) w hw => by
        simpa [sub_eq_add_neg, neg_mul] using DistSl2Module.F_mapsTo s ν w hw)
      r μ v hv
  E_F_comm := frob_E_F_comm

theorem hasWeightBound {p B : ℕ} [Fact p.Prime] [CharP R p] [DistSl2Module R N]
    (hB : HasWeightBound R N B) : HasWeightBound R (FrobTwist p N) (B * p) := fun μ hμ =>
  eq_bot_iff.mpr <| iSup₂_le fun ν hν => by
    have hp : (0 : ℤ) < (p : ℤ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
    rw [hB ν (lt_of_mul_lt_mul_right
      (by rwa [← hν, abs_mul, abs_of_pos hp, Nat.cast_mul] at hμ) (le_of_lt hp)),
      _root_.Submodule.map_bot]

theorem equiv_comp_unipNilp {p B : ℕ} [Fact p.Prime] [CharP R p] [DistSl2Module R N]
    (hB : HasWeightBound R N B) :
    (equiv R p N).toLinearMap ∘ₗ unipNilp R (M := N) =
      unipNilp R (M := FrobTwist p N) ∘ₗ (equiv R p N).toLinearMap := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  rw [hB.unipNilp_eq_sum, (hasWeightBound (p := p) hB).unipNilp_eq_sum]
  ext x
  simp only [LinearMap.comp_apply, LinearMap.sum_apply, LinearEquiv.coe_toLinearMap, map_sum]
  rw [Finset.sum_range_mul_of_not_dvd hp (fun r hr => by
    change liftOp p (DistSl2Module.F (R := R) (M := N)) (r + 1) _ = 0
    simp [liftOp, hr])]
  refine Finset.sum_congr rfl fun m _ => ?_
  have hpos : 1 ≤ (m + 1) * p := Nat.one_le_iff_ne_zero.mpr (by positivity)
  change equiv R p N (F R (m + 1) x) = liftOp p (DistSl2Module.F (R := R) (M := N))
    ((m + 1) * p - 1 + 1) (equiv R p N x)
  rw [Nat.sub_add_cancel hpos]
  simp [liftOp, dvd_mul_left, Nat.mul_div_cancel _ hp]

theorem weightProj_equiv_of_mul {p : ℕ} [Fact p.Prime] [CharP R p] [DistSl2Module R N] (ν : ℤ) :
    weightProj R (M := FrobTwist p N) (ν * (p : ℤ)) ∘ₗ (equiv R p N).toLinearMap =
      (equiv R p N).toLinearMap ∘ₗ weightProj R (M := N) ν :=
  linearMap_ext_of_weightSpace (M := N) fun μ v hv => by
    have hv' : equiv R p N v ∈ weightSpace R (FrobTwist p N) (μ * (p : ℤ)) :=
      _root_.Submodule.mem_iSup_of_mem μ (_root_.Submodule.mem_iSup_of_mem rfl ⟨v, hv, rfl⟩)
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
    rcases eq_or_ne ν μ with rfl | hne
    · rw [weightProj_apply_of_mem hv, weightProj_apply_of_mem hv']
    · have hne' : ν * (p : ℤ) ≠ μ * (p : ℤ) := fun h =>
        hne (mul_right_cancel₀ (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero) h)
      rw [weightProj_apply_of_ne hne hv, weightProj_apply_of_ne hne' hv', map_zero]

theorem weightProj_eq_zero_of_not_dvd {p : ℕ} [Fact p.Prime] [CharP R p] [DistSl2Module R N]
    {μ : ℤ} (hμ : ¬ ((p : ℤ) ∣ μ)) : weightProj R (M := FrobTwist p N) μ = 0 :=
  linearMap_ext_of_weightSpace (M := FrobTwist p N) fun ν v hv => by
    by_cases hν : ν = μ
    · subst hν
      have hbot : weightSpace R (FrobTwist p N) ν = ⊥ :=
        eq_bot_iff.mpr <| iSup₂_le fun k hk => (hμ ⟨k, by rw [← hk, mul_comm]⟩).elim
      rw [hbot, _root_.Submodule.mem_bot] at hv
      simp [hv]
    · rw [weightProj_apply_of_ne (Ne.symm hν) hv, LinearMap.zero_apply]

end FrobTwist

end DistSl2
