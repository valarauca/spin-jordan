/-
Copyright (c) 2026 Spin-Jordan Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Core.ParityClosure
import Core.SymondsDualityN2
import Core.TruncSymLayer
import Theory.ExteriorPower.HigherWidthLayerParity
import Theory.ExteriorPower.TensorIndParity
import Theory.TruncatedSymmetricPower.SingleBlockSplitting
import Theory.TruncatedSymmetricPower.TwoBlockLayerParity
import Theory.TruncatedSymmetricPower.WeightGapLayerParity

/-!
# Main Exterior Parity Closure and Corollary 9 Families

* `Main.ExteriorParity` (at `p = 2`, non-vacuous specifically for even `d` at odd degrees `m`),
  and odd-prime (`p ≠ 2`, even & odd `d`) closures `Main.exteriorParity_of_lt_two_mul`,
  `Main.exteriorParity_of_degP_of_lt_two_sq`, and `Main.exteriorParity_mul_prime_pow`.
* `Main.hasParity_truncSymDegP_of_pSplit_bound` (free `k`, `1 ≤ k`, `k + 1 ≤ p`, `r < p`).
* `Main.hasParity_exteriorDegP_lowerStrip`, `Main.hasParity_exteriorDegP_upperStrip`,
  `Main.exteriorParity_corollary9`, and `Main.exteriorParity_char5_le_36`.
-/

open LinearMap Module Module.End
open TruncatedSymmetricAlgebra (mapDeg)
open scoped TensorProduct

namespace Main

universe u

/-- All exterior powers `⋀^m(J_d)` satisfy Jordan block parity `m * (d - 1) + 1` in char `p`.
At `p = 2`, this is non-vacuous specifically when `d` is even and `m` is odd (asserting
`2`-freeness), and vacuous for odd `d` or even `m`. -/
def ExteriorParity (K : Type*) [Field K] (p d : ℕ) : Prop :=
  ∀ m : ℕ, HasParity p (exteriorPower.map m (JordanBlock.unip K d) - 1) (m * (d - 1) + 1)

section ParityFamilies

variable {K : Type u} [Field K] {p : ℕ} [Fact p.Prime] [CharP K p]

/-- Unconditional odd-prime (`p ≠ 2`, even and odd `d`) exterior parity for every `d < 2 * p`. -/
theorem exteriorParity_of_lt_two_mul {d : ℕ} (hp2 : p ≠ 2) (hd : d < 2 * p) :
    ExteriorParity K p d :=
  Core.hasParity_exteriorPower_jordan hp2 fun j hj hle => by
    have : p ≤ p ^ j := le_self_pow₀ (Fact.out : p.Prime).one_le (Nat.ne_of_gt hj)
    omega

/-- Odd-prime (`p ≠ 2`, even and odd `d`) degree-`p` exterior parity closure for every
`d < 2 * p ^ 2`. -/
theorem exteriorParity_of_degP_of_lt_two_sq {d : ℕ} (hp2 : p ≠ 2) (hd : d < 2 * p ^ 2)
    (hdegP : HasParity p (exteriorPower.map p (JordanBlock.unip K d) - 1) (p * (d - 1) + 1)) :
    ExteriorParity K p d :=
  Core.hasParity_exteriorPower_jordan hp2 fun j hj hle => by
    rcases eq_or_lt_of_le hj with rfl | hj2
    · have h1 : p ^ 1 = p := pow_one p
      revert h1
      generalize p ^ 1 = q
      rintro rfl
      exact hdegP
    · have : p ^ 2 ≤ p ^ j := Nat.pow_le_pow_right (Fact.out : p.Prime).pos hj2
      omega

/-- Arbitrary-`k` (`1 ≤ k`, `k + 1 ≤ p`, `r < p`) `S̄^p(J_{k * p + r})` parity combining
Theorems 4, 5, and 6 via a single `hasParity_truncSym_pSplit` dispatch. -/
theorem hasParity_truncSymDegP_of_pSplit_bound {k r : ℕ} (hp2 : p ≠ 2)
    (hk1 : 1 ≤ k) (hkp : k + 1 ≤ p) (hr : r < p)
    (hl : k = 1 ∨ k = 2 ∨ ((p - r) * (p - k) - p) * (p - r - 1) ≤ p - 1)
    (hr' : r = 0 ∨ k + 1 = 2 ∨ (r * (p - (k + 1)) - p) * (r - 1) ≤ p - 1) :
    HasParity p (mapDeg K p (JordanBlock.unip K (k * p + r)) p - 1) (k * p + r) := by
  have hp : p.Prime := Fact.out
  obtain ⟨hp3, hodd⟩ := DistSl2.odd_prime_bounds hp2
  let F := Core.truncSymExpAlg K p hp.one_lt fun _ =>
    choose_prime_eq_zero_of_natCast_eq_zero hp (CharP.cast_eq_zero K p)
  have hw1 : 1 ≤ k * p + r := by nlinarith
  have hw_mod : (k * p + r - 1) % 2 = (k + r + 1) % 2 := by
    have : (k * p) % 2 = k % 2 := by rw [Nat.mul_mod, hodd]; omega
    omega
  have hblk : ∀ {u c : ℕ}, u ≤ p → 1 ≤ c → c ≤ p → (u + c) % 2 = (k * p + r - 1) % 2 →
      (u = 0 ∨ c = 1 ∨ c = 2 ∨ (u * (p - c) - p) * (u - 1) ≤ p - 1) →
      F.HasPSplitBlockLayerParity p p (k * p + r) u c := by
    intro u c hup hc1 hcp hpar hcond
    have hmod : (p * (u + c) + 1) % 2 = (p * (k * p + r - 1) + 1) % 2 := by
      rw [Nat.add_mod (p * _), Nat.add_mod (p * _), Nat.mul_mod p, Nat.mul_mod p, hodd]
      omega
    rcases Nat.eq_zero_or_pos u with rfl | hu1
    · exact F.hasPSplitBlockLayerParity_zero hp.one_le
    · rcases hcond.resolve_left (Nat.ne_of_gt hu1) with rfl | rfl | hbd
      · exact (Theory.TruncatedSymmetricPower.hasLayerParity_truncSymDegP_of_mul_sub_le hp2 hu1
          hup hc1 hcp (Or.inl rfl)).congr_mod hmod
      · exact (Theory.TruncatedSymmetricPower.hasLayerParity_truncSymDegP_c2 hp2 hup).congr_mod
          hmod
      · exact (Theory.TruncatedSymmetricPower.hasLayerParity_truncSymDegP_of_mul_sub_le hp2 hu1
          hup hc1 hcp (Or.inr hbd)).congr_mod hmod
  have hres := Theory.TruncatedSymmetricPower.hasParity_truncSym_pSplit (K := K) (p := p)
    (i := 0) (k := k) (r := r) (n := p)
    ⟨by simpa [pow_one] using hr.le, Or.inl hkp,
      fun a hap ha => by
        rw [show a = p from le_antisymm ha hap, show p ^ (0 + 1) = p from pow_one p]
        exact hblk (by omega) hk1 (by omega) (by omega) (Or.inr hl),
      fun b hbp hb => by
        rw [show b = p from le_antisymm hb hbp, show p ^ (0 + 1) = p from pow_one p]
        exact hblk hr.le (by omega) hkp (by omega) (hr'.imp_right Or.inr)⟩
  rw [pow_one] at hres
  exact hres.congr_mod (by rw [Nat.add_mod (p * _), Nat.mul_mod, hodd]; omega)

/-- Sharp `k = 2` weight-gap inequality at width `w` (transparent `abbrev`, satisfied for all
`w ≤ 2 * p + 2` when `p ≥ 3`, as well as `w = 13`, i.e., `d = 12`, at `p = 5`). -/
abbrev WeightGapBound (p w : ℕ) : Prop :=
  ((w - 2 * p) * (p - 3) - p) * (w - 2 * p - 1) ≤ p - 1

/-- Every width `w ≤ 2 * p + 2` satisfies `WeightGapBound p w` for all `p ≥ 3`. -/
theorem WeightGapBound.of_le {p w : ℕ} (hp3 : 3 ≤ p) (hw : w ≤ 2 * p + 2) :
    WeightGapBound p w := by
  unfold WeightGapBound
  rcases hsub : w - 2 * p with _ | _ | n
  · simp
  · simp
  · obtain rfl : n = 0 := by omega
    omega

/-- Sharp degree-`p` truncated symmetric parity `HasParity p (mapDeg K p (J_w) p - 1) w`
under `w ≤ 3 * p - 1` and `WeightGapBound p w` for every odd prime `p ≠ 2`. -/
theorem hasParity_truncSymDegP_of_weightGap {w : ℕ} (hp2 : p ≠ 2)
    (hw_3p : w ≤ 3 * p - 1) (hw_gap : WeightGapBound p w) :
    HasParity p (mapDeg K p (JordanBlock.unip K w) p - 1) w := by
  have hp : p.Prime := Fact.out
  have hp3 : 3 ≤ p := (DistSl2.odd_prime_bounds hp2).1
  rcases Nat.eq_zero_or_pos w with rfl | hwpos
  · have := (Core.truncSymExpAlg K p hp.one_lt fun _ =>
      choose_prime_eq_zero_of_natCast_eq_zero hp
        (CharP.cast_eq_zero K p)).subsingleton_of_subsingleton_of_pos (V := Fin 0 → K) hp.one_le
    exact HasParity.of_subsingleton _
  · by_cases hwp : w ≤ p
    · exact Core.hasParity_truncSymDegP_of_lt_add (N := 1) hp hp2 (CharP.cast_eq_zero K p)
        le_rfl (by simpa using hwp) (by simp; omega)
    · by_cases h2p : w < 2 * p
      · rw [show w = 1 * p + (w - p) by omega]
        exact hasParity_truncSymDegP_of_pSplit_bound hp2 le_rfl (by omega) (by omega)
          (Or.inl rfl) (Or.inr (Or.inl rfl))
      · rw [show w = 2 * p + (w - 2 * p) by omega]
        exact hasParity_truncSymDegP_of_pSplit_bound hp2 (by omega) hp3 (by omega)
          (Or.inr (Or.inl rfl)) (Or.inr (Or.inr (by simpa [WeightGapBound] using hw_gap)))

/-- Corollary 9 lower strip for degree-`p` exterior parity (`d ≤ p ^ 2` with the single sharp
weight-gap criterion capturing `d = p ^ 2`, `[p ^ 2 - p, p ^ 2 - 1]`,
`[p ^ 2 - 2 * p - 2, p ^ 2 - p]`, and `d = 12` at `p = 5`). -/
theorem hasParity_exteriorDegP_lowerStrip {d : ℕ} (hp2 : p ≠ 2) (hd_hi : d ≤ p ^ 2)
    (hd_3p : p ^ 2 - d ≤ 3 * p - 1) (hd_gap : WeightGapBound p (p ^ 2 - d)) :
    HasParity p (exteriorPower.map p (JordanBlock.unip K d) - 1) (p * (d - 1) + 1) := by
  have hp : p.Prime := Fact.out
  have hp3 : 3 ≤ p := (DistSl2.odd_prime_bounds hp2).1
  have hodd : p % 2 = 1 := (DistSl2.odd_prime_bounds hp2).2
  have hd1 : 1 ≤ d := by
    have : 3 * p ≤ p ^ 2 := by nlinarith
    omega
  have hext := (Core.hasParity_truncSymDegP_sq_iff hp (CharP.cast_eq_zero K p)
    (Nat.sub_le _ _)).mp (hasParity_truncSymDegP_of_weightGap hp2 hd_3p hd_gap)
  rw [show p ^ 2 - (p ^ 2 - d) = d by omega] at hext
  exact hext.congr_mod (by rw [Nat.add_mod (p * _), Nat.mul_mod, hodd]; omega)

/-- Corollary 9 upper strip for degree-`p` exterior parity (`d = p ^ 2 + w`), derived via
all-scale exterior reflection `hasParity_exteriorDegP_add_of_sub` from the lower strip. -/
theorem hasParity_exteriorDegP_upperStrip {w : ℕ} (hp2 : p ≠ 2)
    (hw : w ≤ 2 * p - 1 ∨
      (2 * p + 1 ≤ w ∧ w ≤ 2 * p + 2 ∧ 3 * (w - 2 * p) < p - 1)) :
    HasParity p (exteriorPower.map p (JordanBlock.unip K (p ^ 2 + w)) - 1)
      (p * (p ^ 2 + w - 1) + 1) := by
  have hp3 : 3 ≤ p := (DistSl2.odd_prime_bounds hp2).1
  have hw_ub : w ≤ 2 * p + 2 := by rcases hw with h | ⟨_, h, _⟩ <;> omega
  have hw_sq : w ≤ p ^ 2 := by nlinarith
  exact Theory.ExteriorPower.hasParity_exteriorDegP_add_of_sub (i := 1) (r := w) hp2 hw_sq
    (hw.imp id fun h => ⟨h.1, h.2.2⟩)
    (hasParity_exteriorDegP_lowerStrip hp2 (Nat.sub_le _ _)
      (by change p ^ 2 - (p ^ 2 - w) ≤ 3 * p - 1; omega)
      (WeightGapBound.of_le hp3 (by change p ^ 2 - (p ^ 2 - w) ≤ 2 * p + 2; omega)))

/-- **Infinite Multiplicative `p ^ k`-Tower Lift:** for every odd prime `p ≠ 2`, every `d : ℕ`
satisfying `ExteriorParity K p d`, and every `k : ℕ`, `ExteriorParity K p (p ^ k * d)` holds. -/
theorem exteriorParity_mul_prime_pow {d : ℕ} (hp2 : p ≠ 2)
    (hd : ExteriorParity K p d) (k : ℕ) :
    ExteriorParity K p (p ^ k * d) := by
  intro m
  have hp : p.Prime := Fact.out
  have hp0 : (p : K) = 0 := CharP.cast_eq_zero K p
  have hodd : (p ^ k) % 2 = 1 := by
    rw [Nat.pow_mod, (DistSl2.odd_prime_bounds hp2).2, one_pow, Nat.one_mod]
  have hsame : SameModIp p
      (exteriorPower.map m (JordanBlock.unip K (p ^ k * d)) - 1)
      (exteriorPower.map m (cyclicInd (p ^ k) (JordanBlock.unip K d)) - 1) :=
    fun c _ => blockCount_exteriorPower_unip_mul hp hp0 d m c
  refine (Theory.ExteriorPower.hasParity_exteriorPower_cyclicInd (K := K) (p := p) (k := k)
      (m := m) (ε := m * (p ^ k * d - 1) + 1) hp2
      ⟨d, by simpa [JordanBlock.unip] using JordanBlock.shift_pow_self K d⟩
      fun hdiv => ?_).of_sameModIp hsame.symm
  obtain ⟨a, ha⟩ := hdiv
  have hdiv_eq : m / p ^ k = a := by rw [ha, Nat.mul_div_cancel_left a (Nat.pow_pos hp.pos)]
  refine (hd (m / p ^ k)).congr_mod ?_
  rw [hdiv_eq, ha]
  rcases Nat.eq_zero_or_pos d with rfl | hd1
  · simp
  · have h1 : 1 ≤ p ^ k * d := Nat.mul_pos (Nat.pow_pos hp.pos) hd1
    have hmod1 : (p ^ k * a) % 2 = a % 2 := by rw [Nat.mul_mod, hodd]; omega
    have hmod2 : (p ^ k * d - 1) % 2 = (d - 1) % 2 := by
      have : (p ^ k * d) % 2 = d % 2 := by rw [Nat.mul_mod, hodd]; omega
      omega
    rw [Nat.add_mod (a * _), Nat.add_mod (p ^ k * a * _), Nat.mul_mod a, Nat.mul_mod (p ^ k * a),
      hmod1, hmod2]

/-- The four even-compatible Corollary 9 dimension bands for an odd prime `p` (transparent `abbrev`;
every disjunct admits concrete even `d ≥ 2` and odd prime `p`). -/
abbrev Corollary9EvenBand (p d : ℕ) : Prop :=
  d ≤ 2 * p ∨
    (d ≤ p ^ 2 ∧ p ^ 2 - d ≤ 3 * p - 1 ∧ WeightGapBound p (p ^ 2 - d)) ∨
    (p ^ 2 - 2 * p - 2 ≤ d ∧ d ≤ p ^ 2 + 2 * p) ∨
    (5 ≤ p ∧ d = (p + 1) ^ 2)

/-- **Corollary 9 (Unified All-Odd-Primes Exterior Parity):** establishes `ExteriorParity K p d`
for every odd prime `p ≠ 2` and every `d` (even or odd) in the unified Corollary 9 families,
including the full contiguous `[p ^ 2 - 2 * p - 2, p ^ 2 + 2 * p]` band (merging with `(p + 1) ^ 2`
for `5 ≤ p` into `[p ^ 2 - 2 * p - 2, (p + 1) ^ 2]`) and sharp weight-gap lower strip. -/
theorem exteriorParity_corollary9 {d : ℕ} (hp2 : p ≠ 2)
    (hd : Corollary9EvenBand p d ∨ (8 ≤ p ∧ d = p ^ 2 + 2 * p + 2)) :
    ExteriorParity K p d := by
  have hp3 : 3 ≤ p := (DistSl2.odd_prime_bounds hp2).1
  have h3p : 3 * p ≤ p ^ 2 := by nlinarith
  rcases hd with (h1 | ⟨hhi, h3p', hgap⟩ | ⟨hlo, hhi⟩ | ⟨hp5, rfl⟩) | ⟨hp8, rfl⟩
  · exact exteriorParity_of_degP_of_lt_two_sq hp2 (by omega)
      (Theory.ExteriorPower.hasParity_exteriorDegP_of_le_two_mul hp2 h1)
  · exact exteriorParity_of_degP_of_lt_two_sq hp2 (by omega)
      (hasParity_exteriorDegP_lowerStrip hp2 hhi h3p' hgap)
  · by_cases htop : d = p ^ 2 + 2 * p
    · subst htop
      rw [show p ^ 2 + 2 * p = p ^ 1 * (p + 2) by ring]
      exact exteriorParity_mul_prime_pow hp2 (exteriorParity_of_lt_two_mul hp2 (by omega)) 1
    · refine exteriorParity_of_degP_of_lt_two_sq hp2 (by omega) ?_
      by_cases hle : d ≤ p ^ 2
      · exact hasParity_exteriorDegP_lowerStrip hp2 hle (by omega)
          (WeightGapBound.of_le hp3 (by omega))
      · rw [show d = p ^ 2 + (d - p ^ 2) by omega]
        exact hasParity_exteriorDegP_upperStrip hp2 (Or.inl (by omega))
  · refine exteriorParity_of_degP_of_lt_two_sq hp2 (by nlinarith) ?_
    rw [show (p + 1) ^ 2 = p ^ 2 + (2 * p + 1) by ring]
    exact hasParity_exteriorDegP_upperStrip hp2 (Or.inr (by omega))
  · refine exteriorParity_of_degP_of_lt_two_sq hp2 (by nlinarith) ?_
    rw [show p ^ 2 + 2 * p + 2 = p ^ 2 + (2 * p + 2) by omega]
    exact hasParity_exteriorDegP_upperStrip hp2 (Or.inr (by omega))

/-- Characteristic-`5` exterior parity for every dimension `d ≤ 36` with `d ≠ 11` (both even and
odd), routed directly through `Main.exteriorParity_corollary9`. -/
theorem exteriorParity_char5_le_36 {K : Type u} [Field K] [CharP K 5]
    {d : ℕ} (hd36 : d ≤ 36) (hd11 : d ≠ 11) :
    ExteriorParity K 5 d := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hmem : ∀ j : Fin 37, j.1 ≠ 11 → Corollary9EvenBand 5 j.1 := by decide
  exact exteriorParity_corollary9 (by norm_num) (Or.inl (hmem ⟨d, by omega⟩ hd11))

/-- Multi-block exterior-power Jordan-block parity over an arbitrary `[Field K]`, independent
module universe `{W : Type*}`, arbitrary prime `p`, arbitrary uniform Jordan-block parity `δ`, and
arbitrary exterior degree `a : ℕ`. At `p = 2`, this is non-vacuous specifically when `δ` is even
and `a` is odd (asserting `2`-freeness), and vacuous for odd `δ` or even `a`. -/
theorem exteriorPower_hasParity_of_exteriorParity
    {W : Type*} [AddCommGroup W] [Module K W] [Module.Finite K W]
    {D : Module.End K W} {δ : ℕ} (hD : IsNilpotent D)
    (hpar : ∀ c, blockCount D c ≠ 0 → c % 2 = δ % 2)
    (hd : ∀ c, blockCount D c ≠ 0 → ExteriorParity K p c) (a : ℕ) :
    HasParity p (exteriorPower.map a (1 + D) - 1) (a * (δ + 1) + 1) := by
  let e : W ≃ₗ[K] (Fin (Module.finrank K W) → K) := (Module.finBasis K W).equivFun
  refine (Core.exteriorExpAlg K).hasParity_of_jordanBlock_of_equiv e (exteriorPower.mapEquiv a e)
    (intertwine_sub_one_iff.mpr ?_) hD hpar
    (fun c hc m => by rw [Core.exteriorExpAlg_map]; exact hd c hc m)
  rw [Core.exteriorExpAlg_map, exteriorPower.mapEquiv_toLinearMap, ← exteriorPower.map_comp,
    ← exteriorPower.map_comp]
  congr 1
  exact LinearMap.ext fun x => by simp [LinearEquiv.conj_apply]

end ParityFamilies

end Main
