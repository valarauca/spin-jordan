/-
Copyright (c) 2026 Spin-Jordan Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Core.ParityClosure
import Core.SymondsDualityN2
import Theory.ExteriorPower.HigherWidthLayerParity
import Theory.TruncatedSymmetricPower.SingleBlockSplitting
import Theory.TruncatedSymmetricPower.TwoBlockLayerParity
import Theory.TruncatedSymmetricPower.WeightGapLayerParity

/-!
# Main Exterior Parity Closure and Corollary 9 Families

* `Main.ExteriorParity` (at `p = 2`, non-vacuous specifically for even `d` at odd degrees `m`),
  and odd-prime (`p ≠ 2`, even & odd `d`) closures `Main.exteriorParity_of_lt_two_mul` and
  `Main.exteriorParity_of_degP_of_lt_two_sq`.
* `Main.hasParity_truncSymDegP_of_pSplit_bound` (free `k`, `1 ≤ k`, `k + 1 ≤ p`, `r < p`).
* `Main.hasParity_exteriorDegP_lowerStrip`, `Main.hasParity_exteriorDegP_upperStrip`,
  `Main.exteriorParity_corollary9`, and `Main.exteriorParity_char5_landmarks`.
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
    · have : Subsingleton ((Fin 0 → K) ⊗[K] (Fin c → K)) := Module.finrank_zero_iff (R := K).mp <|
        by rw [Module.finrank_tensorProduct, Module.finrank_fin_fun, zero_mul]
      have := F.subsingleton_of_subsingleton_of_pos (V := (Fin 0 → K) ⊗[K] (Fin c → K)) hp.one_le
      exact ⟨Subsingleton.elim _ _, fun _ _ _ => HasParity.of_subsingleton _⟩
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

/-- Corollary 9 lower strip for degree-`p` exterior parity (`d ≤ p ^ 2 - p` with sharp weight-gap
criterion capturing both `[p ^ 2 - 2 * p - 2, p ^ 2 - p]` and `d = 12` at `p = 5`). -/
theorem hasParity_exteriorDegP_lowerStrip {d : ℕ} (hp2 : p ≠ 2) (hd_hi : d ≤ p ^ 2 - p)
    (hd_lo : p ^ 2 - d ≤ 2 * p + 2 ∨
      (p ^ 2 - d ≤ 3 * p - 1 ∧
        ((p ^ 2 - d - 2 * p) * (p - 3) - p) * (p ^ 2 - d - 2 * p - 1) ≤ p - 1)) :
    HasParity p (exteriorPower.map p (JordanBlock.unip K d) - 1) (p * (d - 1) + 1) := by
  have hp : p.Prime := Fact.out
  obtain ⟨hp3, hodd⟩ := DistSl2.odd_prime_bounds hp2
  have hp_sq : 3 * p ≤ p ^ 2 := by nlinarith
  have hw_hi : p ^ 2 - d ≤ 3 * p - 1 := by rcases hd_lo with h | ⟨h, _⟩ <;> omega
  let w := p ^ 2 - d
  have htr : HasParity p (mapDeg K p (JordanBlock.unip K w) p - 1) w := by
    by_cases h2p : w < 2 * p
    · rw [show w = 1 * p + (w - p) by omega]
      exact hasParity_truncSymDegP_of_pSplit_bound hp2 le_rfl (by omega) (by omega)
        (Or.inl rfl) (Or.inr (Or.inl rfl))
    · rw [show w = 2 * p + (w - 2 * p) by omega]
      refine hasParity_truncSymDegP_of_pSplit_bound hp2 (by omega) hp3 (by omega)
        (Or.inr (Or.inl rfl)) ?_
      rcases hd_lo with h | ⟨_, h⟩
      · rcases hsub : w - 2 * p with _ | _ | n
        · exact Or.inl rfl
        · exact Or.inr (Or.inr (by simp))
        · obtain rfl : n = 0 := by omega
          exact Or.inr (Or.inr (by omega))
      · exact Or.inr (Or.inr (by simpa [w] using h))
  have hext := (Core.hasParity_truncSymDegP_sq_iff hp (CharP.cast_eq_zero K p) (by omega)
    (Nat.sub_le _ _)).mp htr
  rw [show p ^ 2 - w = d by omega] at hext
  exact hext.congr_mod (by rw [Nat.add_mod (p * _), Nat.mul_mod, hodd]; omega)

/-- Corollary 9 upper strip for degree-`p` exterior parity (`d = p ^ 2 + w`), derived via
all-scale exterior reflection `hasParity_exteriorDegP_add_of_sub` from the lower strip. -/
theorem hasParity_exteriorDegP_upperStrip {w : ℕ} (hp2 : p ≠ 2)
    (hw : (p ≤ w ∧ w ≤ 2 * p - 1) ∨
      (2 * p + 1 ≤ w ∧ w ≤ 2 * p + 2 ∧ 3 * (w - 2 * p) < p - 1)) :
    HasParity p (exteriorPower.map p (JordanBlock.unip K (p ^ 2 + w)) - 1)
      (p * (p ^ 2 + w - 1) + 1) := by
  have hp3 : 3 ≤ p := (DistSl2.odd_prime_bounds hp2).1
  have hw_p : p ≤ w := by rcases hw with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
  have hw_ub : w ≤ 2 * p + 2 := by rcases hw with ⟨_, h⟩ | ⟨_, h, _⟩ <;> omega
  have hw_sq : w ≤ p ^ 2 := by rcases hw with ⟨_, h⟩ | ⟨_, _, _⟩ <;> nlinarith
  exact Theory.ExteriorPower.hasParity_exteriorDegP_add_of_sub (i := 1) (r := w) hp2 hw_sq
    (hw.imp (fun h => h.2) (fun h => ⟨h.1, h.2.2⟩))
    (hasParity_exteriorDegP_lowerStrip hp2 (by change p ^ 2 - w ≤ p ^ 2 - p; omega)
      (Or.inl (by change p ^ 2 - (p ^ 2 - w) ≤ 2 * p + 2; omega)))

/-- **Corollary 9 (Unified All-Odd-Primes Exterior Parity):** establishes `ExteriorParity K p d`
for every odd prime `p ≠ 2` and every `d` (even or odd) in the five Corollary 9 families. -/
theorem exteriorParity_corollary9 {d : ℕ} (hp2 : p ≠ 2)
    (hd : d ≤ 2 * p ∨
      (p ^ 2 - 2 * p - 2 ≤ d ∧ d ≤ p ^ 2 - p) ∨
      (p ^ 2 + p ≤ d ∧ d ≤ p ^ 2 + 2 * p - 1) ∨
      (5 ≤ p ∧ d = (p + 1) ^ 2) ∨
      (8 ≤ p ∧ d = p ^ 2 + 2 * p + 2)) :
    ExteriorParity K p d := by
  have hp3 : 3 ≤ p := (DistSl2.odd_prime_bounds hp2).1
  have h3p : 3 * p ≤ p ^ 2 := by nlinarith
  rcases hd with h1 | ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩ | ⟨hp5, rfl⟩ | ⟨hp8, rfl⟩
  · exact exteriorParity_of_degP_of_lt_two_sq hp2 (by omega)
      (Theory.ExteriorPower.hasParity_exteriorDegP_of_le_two_mul hp2 h1)
  · exact exteriorParity_of_degP_of_lt_two_sq hp2 (by omega)
      (hasParity_exteriorDegP_lowerStrip hp2 hhi (Or.inl (by omega)))
  · refine exteriorParity_of_degP_of_lt_two_sq hp2 (by omega) ?_
    rw [show d = p ^ 2 + (d - p ^ 2) by omega]
    exact hasParity_exteriorDegP_upperStrip hp2 (Or.inl (by omega))
  · refine exteriorParity_of_degP_of_lt_two_sq hp2 (by nlinarith) ?_
    rw [show (p + 1) ^ 2 = p ^ 2 + (2 * p + 1) by ring]
    exact hasParity_exteriorDegP_upperStrip hp2 (Or.inr (by omega))
  · refine exteriorParity_of_degP_of_lt_two_sq hp2 (by nlinarith) ?_
    rw [show p ^ 2 + 2 * p + 2 = p ^ 2 + (2 * p + 2) by omega]
    exact hasParity_exteriorDegP_upperStrip hp2 (Or.inr (by omega))

/-- Characteristic-`5` landmark dimensions `{12, 14, 16, 32, 34, 36}` (including `d = 12` via the
sharp weight-gap lower strip). -/
theorem exteriorParity_char5_landmarks {K : Type u} [Field K] [CharP K 5]
    {d : ℕ} (hd : d ∈ ({12, 14, 16, 32, 34, 36} : Finset ℕ)) :
    ExteriorParity K 5 d := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  rcases Finset.mem_insert.mp hd with rfl | hd'
  · exact exteriorParity_of_degP_of_lt_two_sq (by norm_num) (by norm_num)
      (hasParity_exteriorDegP_lowerStrip (by norm_num) (by norm_num) (Or.inr (by norm_num)))
  · have hmem : ∀ x ∈ ({14, 16, 32, 34, 36} : Finset ℕ),
        x ≤ 2 * 5 ∨ (5 ^ 2 - 2 * 5 - 2 ≤ x ∧ x ≤ 5 ^ 2 - 5) ∨
          (5 ^ 2 + 5 ≤ x ∧ x ≤ 5 ^ 2 + 2 * 5 - 1) ∨ (5 ≤ 5 ∧ x = (5 + 1) ^ 2) ∨
          (8 ≤ 5 ∧ x = 5 ^ 2 + 2 * 5 + 2) := by decide
    exact exteriorParity_corollary9 (by norm_num) (hmem d hd')

end ParityFamilies

end Main
