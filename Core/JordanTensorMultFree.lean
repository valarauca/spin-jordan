/-
Copyright (c) 2026 Spin-Jordan Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Core.GreenRingCongr

/-!
# Chebyshev Recurrences and Multiplicity-Freeness of Jordan Tensor Products mod `I_p`

1. A single Chebyshev indicator `Core.cgCoeff` unifies `Core.uCoeff` and `Core.vCoeff`, with one
   shared recurrence `Core.cgCoeff_step` driving both truncated Clebsch–Gordan
   (`Core.blockCount_lieTensor_shift_lt_prime`) and `U_{a₁} ⊗ U_{b₁} (mod I_p)`
   (`Core.blockCount_lieTensor_shift_mul_add_one_mod`) uniformly for all primes `p ≥ 2`.
2. Prime-power induction (`Core.blockCount_lieTensor_shift_div_mod`) yields multiplicity-freeness
   `Core.blockCount_lieTensor_shift_le_one` and `Core.blockCount_groupTensor_shift_le_one` for
   every prime `p ≥ 2` and all `a, b, k : ℕ` with `¬ p ∣ k`.
-/

open LinearMap Module.End
open scoped TensorProduct

namespace Core

section Coeffs

/-- Truncated Clebsch–Gordan multiplicity indicator for level `n`. -/
def cgCoeff (n a b k : ℕ) : ℕ :=
  if a + 1 ≤ b + k ∧ b + 1 ≤ a + k ∧ k + 1 ≤ a + b ∧ k + a + b + 1 ≤ 2 * n ∧
      (k + a + b) % 2 = 1
  then 1 else 0

/-- `U_m` multiplicity indicator in `U_{a₁} ⊗ U_{b₁} (mod I_p)`, unified with `cgCoeff (p + 1)`. -/
def uCoeff (p a₁ b₁ m : ℕ) : ℕ := cgCoeff (p + 1) (a₁ + 1) (b₁ + 1) (m + 1)

/-- `V_m = s ⊗ U_m` multiplicity indicator in `U_{a₁} ⊗ U_{b₁} (mod I_p)`, unified with
`cgCoeff (p - 1)`. -/
def vCoeff (p a₁ b₁ m : ℕ) : ℕ := cgCoeff (p - 1) a₁ b₁ m

theorem cgCoeff_le_one (n a b k : ℕ) : cgCoeff n a b k ≤ 1 := by
  unfold cgCoeff
  split_ifs <;> omega

theorem cgCoeff_eq_zero_of_ge {n a b k : ℕ} (h : n ≤ k) : cgCoeff n a b k = 0 := by
  simp only [cgCoeff]
  exact ite_eq_right fun hc => by omega

theorem uCoeff_add_vCoeff_le_one (p a₁ b₁ t : ℕ) : uCoeff p a₁ b₁ t + vCoeff p a₁ b₁ t ≤ 1 := by
  simp only [uCoeff, vCoeff, cgCoeff]
  split_ifs <;> omega

section Step

variable {n a k : ℕ} (ha1 : 1 ≤ a) (han : a < n) (b : ℕ) (hk1 : 1 ≤ k) (hkn : k < n)

include ha1 han hk1 hkn

/-- Shared Chebyshev step recurrence driving both truncated Clebsch–Gordan (`n = p`) and
`U_{a₁} ⊗ U_{b₁} (mod I_p)` (`n = p + 1` and `n = p - 1`). -/
theorem cgCoeff_step :
    cgCoeff n (a + 1) b k + cgCoeff n (a - 1) b k =
      cgCoeff n a b (k - 1) + cgCoeff n a b (k + 1) := by
  by_cases hpar : (k + a + b) % 2 = 0
  · simp only [cgCoeff, show (k + (a + 1) + b) % 2 = 1 by omega,
      show (k + (a - 1) + b) % 2 = 1 by omega, show (k - 1 + a + b) % 2 = 1 by omega,
      show (k + 1 + a + b) % 2 = 1 by omega, and_true]
    split_ifs <;> omega
  · simp only [cgCoeff, show (k + (a + 1) + b) % 2 ≠ 1 by omega,
      show (k + (a - 1) + b) % 2 ≠ 1 by omega, show (k - 1 + a + b) % 2 ≠ 1 by omega,
      show (k + 1 + a + b) % 2 ≠ 1 by omega, and_false, ↓reduceIte]

theorem cgCoeff_shift_sum :
    (if 0 < k then cgCoeff n a b (k - 1) else 0) +
      (if k + 1 < n then cgCoeff n a b (k + 1) else 0) =
      cgCoeff n (a + 1) b k + cgCoeff n (a - 1) b k := by
  rw [ite_eq_left (by omega : 0 < k), cgCoeff_step ha1 han b hk1 hkn]
  congr 1
  split_ifs with h
  · rfl
  · exact (cgCoeff_eq_zero_of_ge (by omega)).symm

end Step

theorem uCoeff_shift_sum {p r b₁ m : ℕ} (hr : r + 2 < p) (hm : m < p) :
    (if 0 < m then uCoeff p (r + 1) b₁ (m - 1) else 0) +
      (if m + 1 < p then uCoeff p (r + 1) b₁ (m + 1) else 0) =
      uCoeff p (r + 2) b₁ m + uCoeff p r b₁ m := by
  have hst := cgCoeff_step (n := p + 1) (a := r + 2) (by omega) (by omega)
    (b₁ + 1) (show 1 ≤ m + 1 by omega) (by omega)
  have hlo : (if 0 < m then uCoeff p (r + 1) b₁ (m - 1) else 0) =
      cgCoeff (p + 1) (r + 2) (b₁ + 1) m := by
    split_ifs with hm0
    · simp [uCoeff, Nat.sub_add_cancel hm0]
    · exact (ite_eq_right (by omega) : cgCoeff _ _ _ m = 0).symm
  have hhi : (if m + 1 < p then uCoeff p (r + 1) b₁ (m + 1) else 0) =
      cgCoeff (p + 1) (r + 2) (b₁ + 1) (m + 2) := by
    split_ifs with hmp
    · rfl
    · exact (cgCoeff_eq_zero_of_ge (by omega)).symm
  rw [hlo, hhi]
  simpa [uCoeff] using hst.symm

theorem vCoeff_shift_sum {p r b₁ m : ℕ} (hr : r + 2 < p) (hm : m < p) :
    (if 0 < m ∧ m + 1 < p then uCoeff p (r + 1) b₁ m else 0) +
      ((if 0 < m then vCoeff p (r + 1) b₁ (m - 1) else 0) +
        (if m + 1 < p then vCoeff p (r + 1) b₁ (m + 1) else 0)) =
      vCoeff p (r + 2) b₁ m + vCoeff p r b₁ m + uCoeff p (r + 1) b₁ m := by
  by_cases hmid : 0 < m ∧ m + 1 < p
  · have hst := cgCoeff_step (n := p - 1) (a := r + 1) (by omega) (by omega) b₁ hmid.1 (by omega)
    rw [Nat.add_sub_cancel] at hst
    rw [ite_eq_left hmid, ite_eq_left hmid.1, ite_eq_left hmid.2]
    change uCoeff p (r + 1) b₁ m +
      (cgCoeff (p - 1) (r + 1) b₁ (m - 1) + cgCoeff (p - 1) (r + 1) b₁ (m + 1)) = _
    rw [← hst]
    exact add_comm _ _
  · rcases (by omega : m = 0 ∨ m = p - 1) with rfl | rfl
    · simp only [lt_self_iff_false, false_and, ↓reduceIte, zero_add,
        show 1 < p by omega, uCoeff, vCoeff, cgCoeff]
      split_ifs <;> omega
    · simp only [show ¬(p - 1 + 1 < p) by omega, and_false, ↓reduceIte, add_zero, zero_add,
        show 0 < p - 1 by omega, uCoeff, vCoeff, cgCoeff]
      split_ifs <;> omega

theorem sum_uCoeff_one_add_vCoeff_one {p b₁ : ℕ} (hb₁ : b₁ < p) (fU fV : ℕ → ℕ) :
    (∑ m ∈ Finset.range p, uCoeff p 1 b₁ m * fU m) +
      (∑ m ∈ Finset.range p, vCoeff p 1 b₁ m * fV m) =
      (if 0 < b₁ then fU (b₁ - 1) else 0) + (if b₁ + 1 < p then fU (b₁ + 1) else 0) +
      (if 0 < b₁ ∧ b₁ + 1 < p then fV b₁ else 0) := by
  congr 1
  · rw [Finset.sum_congr rfl fun m _ => show uCoeff p 1 b₁ m * fU m =
        (if 0 < b₁ ∧ m = b₁ - 1 then fU m else 0) +
        (if b₁ + 1 < p ∧ m = b₁ + 1 then fU m else 0) by
          simp only [uCoeff, cgCoeff]
          split_ifs <;> omega, Finset.sum_add_distrib]
    congr 1
    · by_cases hb0 : 0 < b₁
      · rw [Finset.sum_eq_single (b₁ - 1) (fun m _ hne => ite_eq_right fun h => hne h.2)
          (fun h => absurd (Finset.mem_range.mpr (by omega)) h),
          ite_eq_left ⟨hb0, rfl⟩, ite_eq_left hb0]
      · simp [hb0]
    · by_cases hb1p : b₁ + 1 < p
      · rw [Finset.sum_eq_single (b₁ + 1) (fun m _ hne => ite_eq_right fun h => hne h.2)
          (fun h => absurd (Finset.mem_range.mpr hb1p) h),
          ite_eq_left ⟨hb1p, rfl⟩, ite_eq_left hb1p]
      · simp [hb1p]
  · rw [Finset.sum_eq_single b₁ (fun m _ hne => by
        simp only [vCoeff, cgCoeff]
        rw [ite_eq_right (by omega), zero_mul])
      (fun h => absurd (Finset.mem_range.mpr hb₁) h)]
    simp only [vCoeff, cgCoeff]
    split_ifs <;> omega

/-- Chebyshev step on `Finset.range p` for `uCoeff` and `vCoeff`, derived from `cgCoeff_step` at
`n = p + 1` and `n = p - 1`. -/
theorem uCoeff_vCoeff_step {p r b₁ : ℕ} (hr : r + 2 < p) {fU fV gU gV : ℕ → ℕ}
    (hgU : ∀ m < p, gU m = (if 0 < m then fU (m - 1) else 0) +
      (if m + 1 < p then fU (m + 1) else 0) + (if 0 < m ∧ m + 1 < p then fV m else 0))
    (hgV : ∀ m, 0 < m → m + 1 < p → gV m = fV (m - 1) + fV (m + 1) + fU m) :
    (∑ m ∈ Finset.range p, uCoeff p (r + 1) b₁ m * gU m) +
      (∑ m ∈ Finset.range p, vCoeff p (r + 1) b₁ m * gV m) =
    (∑ m ∈ Finset.range p, (uCoeff p (r + 2) b₁ m + uCoeff p r b₁ m) * fU m) +
      (∑ m ∈ Finset.range p, (vCoeff p (r + 2) b₁ m + vCoeff p r b₁ m) * fV m) +
      ((∑ m ∈ Finset.range p, uCoeff p (r + 1) b₁ m * fV m) +
        (∑ m ∈ Finset.range p, vCoeff p (r + 1) b₁ m * fU m)) := by
  have hgu' : ∀ m ∈ Finset.range p, uCoeff p (r + 1) b₁ m * gU m =
      uCoeff p (r + 1) b₁ m * ((if 0 < m then fU (m - 1) else 0) +
        (if m + 1 < p then fU (m + 1) else 0)) +
      (if 0 < m ∧ m + 1 < p then uCoeff p (r + 1) b₁ m else 0) * fV m := fun m hm => by
    rw [hgU m (Finset.mem_range.mp hm), mul_add]
    congr 1
    split_ifs
    · rfl
    · simp
  have hgv' : ∀ m ∈ Finset.range p, vCoeff p (r + 1) b₁ m * gV m =
      vCoeff p (r + 1) b₁ m * ((if 0 < m then fV (m - 1) else 0) +
        (if m + 1 < p then fV (m + 1) else 0)) +
      vCoeff p (r + 1) b₁ m * fU m := fun m hm => by
    by_cases hmid : 0 < m ∧ m + 1 < p
    · rw [hgV m hmid.1 hmid.2, mul_add, ite_eq_left hmid.1, ite_eq_left hmid.2]
    · have hv0 : vCoeff p (r + 1) b₁ m = 0 := by
        have := Finset.mem_range.mp hm
        simp only [vCoeff, cgCoeff]
        exact ite_eq_right (by omega)
      simp [hv0]
  rw [Finset.sum_congr rfl hgu', Finset.sum_add_distrib, Finset.sum_congr rfl hgv',
    Finset.sum_add_distrib, Finset.sum_range_mul_shift, Finset.sum_range_mul_shift]
  have hU := Finset.sum_congr rfl fun m (hm : m ∈ Finset.range p) =>
    congrArg (· * fU m) (uCoeff_shift_sum (b₁ := b₁) hr (Finset.mem_range.mp hm))
  have hV := Finset.sum_congr rfl fun m (hm : m ∈ Finset.range p) =>
    congrArg (· * fV m) (vCoeff_shift_sum (b₁ := b₁) hr (Finset.mem_range.mp hm))
  rw [hU]
  simp_rw [add_mul, Finset.sum_add_distrib] at hV ⊢
  omega

end Coeffs

section MultFree

variable {K : Type*} [Field K] {p : ℕ} [Fact p.Prime] [CharP K p]

/-- Truncated Clebsch–Gordan mod `I_p` for `1 ≤ a, b < p`. -/
theorem blockCount_lieTensor_shift_lt_prime {a b k : ℕ}
    (ha1 : 1 ≤ a) (hap : a < p) (hb1 : 1 ≤ b) (hbp : b < p) (hk : ¬ p ∣ k) :
    blockCount (lieTensor (JordanBlock.shift K a) (JordanBlock.shift K b)) k =
      cgCoeff p a b k := by
  have hpow : ∀ x < p, lieTensor (JordanBlock.shift K x) (JordanBlock.shift K b) ^ p = 0 :=
    fun x hx => lieTensor_shift_pow_eq_zero_of_choose (Fact.out : p.Prime).one_le
      (fun _ => choose_prime_eq_zero_of_natCast_eq_zero Fact.out (CharP.cast_eq_zero K p))
      hx.le hbp.le
  have hu : ∀ {x}, 1 ≤ x → x < p → IsUnit (x : K) := fun hx1 hxp =>
    Ring.isUnit_natCast_of_not_dvd (Nat.not_dvd_of_pos_of_lt hx1 hxp)
  induction a using Nat.strong_induction_on generalizing k with
  | h a ih =>
    by_cases hkp : k < p
    · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero fun h0 => hk (h0 ▸ dvd_zero p)
      rcases lt_trichotomy a 2 with ha1' | rfl | ha3
      · obtain rfl : a = 1 := by omega
        rw [blockCount_lieTensor_shift_one, blockCount_shift]
        simp only [cgCoeff]
        split_ifs <;> omega
      · rw [blockCount_lieTensor_shift_two hb1 (hu hb1 hbp) k, blockCount_shift, blockCount_shift]
        simp only [cgCoeff]
        split_ifs <;> omega
      · obtain ⟨r, rfl⟩ : ∃ r, a = r + 2 := ⟨a - 2, by omega⟩
        have h2r := blockCount_lieTensor_eq_sum_of_sameModIp (p := p)
          (IsNilpotent.lieTensor ⟨2, JordanBlock.shift_pow_self K 2⟩
            ⟨r + 1, JordanBlock.shift_pow_self K (r + 1)⟩)
          ⟨b, JordanBlock.shift_pow_self K b⟩ (Finset.univ : Finset Bool)
          (fun _ => 1) (fun f => cond f (r + 2) r)
          (fun s _ => by
            simp [blockCount_lieTensor_shift_two (K := K) (show 1 ≤ r + 1 by omega)
              (hu (by omega) (by omega)) s, Bool.cond_true, Bool.cond_false]) hk
        simp only [Fintype.sum_bool, Bool.cond_true, Bool.cond_false, one_mul] at h2r
        have hstep := blockCount_lieTensor_eq_sum_of_sameModIp (p := p)
          ⟨p, hpow (r + 1) (by omega)⟩ ⟨2, JordanBlock.shift_pow_self K 2⟩
          (Finset.range p) (fun m => cgCoeff p (r + 1) b m) (fun m => m)
          (fun s hps => by
            by_cases hsp : s < p
            · have hs1 : 1 ≤ s := Nat.pos_of_ne_zero fun h0 => hps (h0 ▸ dvd_zero p)
              rw [ih (r + 1) (by omega) (by omega) (by omega) hps,
                Finset.sum_eq_single s (fun m _ hne => by simp [blockCount_shift, Ne.symm hne])
                  (fun h => absurd (Finset.mem_range.mpr hsp) h)]
              simp [blockCount_shift, Nat.ne_of_gt hs1]
            · rw [blockCount_eq_zero_of_pow_eq_zero (hpow (r + 1) (by omega))
                (lt_of_le_of_ne (not_lt.mp hsp) fun h => hps (h ▸ dvd_refl p))]
              exact (Finset.sum_eq_zero fun m hm => by
                have := Finset.mem_range.mp hm
                simp [blockCount_shift, show s ≠ m by omega]).symm) hk
        rw [blockCount_lieTensor_comm, ← blockCount_lieTensor_assoc, h2r] at hstep
        have hrw : ∀ m ∈ Finset.range p, cgCoeff p (r + 1) b m *
              blockCount (lieTensor (JordanBlock.shift K m) (JordanBlock.shift K 2)) k =
            cgCoeff p (r + 1) b m *
              ((if 0 < m then blockCount (JordanBlock.shift K (m - 1)) k else 0) +
              (if m + 1 < p then blockCount (JordanBlock.shift K (m + 1)) k else 0)) :=
          fun m hm => by
          rcases Nat.eq_zero_or_pos m with rfl | hm1
          · simp only [cgCoeff]
            rw [ite_eq_right (by omega), zero_mul, zero_mul]
          · rw [blockCount_lieTensor_comm,
              blockCount_lieTensor_shift_two hm1 (hu hm1 (Finset.mem_range.mp hm)) k,
              ite_eq_left hm1]
            have hm1' : (if m + 1 < p then blockCount (JordanBlock.shift K (m + 1)) k else 0) =
                blockCount (JordanBlock.shift K (m + 1)) k := by
              split_ifs with hmp
              · rfl
              · rw [blockCount_shift,
                  ite_eq_right fun h => by have := Finset.mem_range.mp hm; omega]
            exact congrArg _ (by rw [hm1', add_comm])
        rw [Finset.sum_congr rfl hrw,
          Finset.sum_range_mul_shift p (cgCoeff p (r + 1) b)
            (fun m => blockCount (JordanBlock.shift K m) k),
          Finset.sum_eq_single k
          (fun m _ hne => by simp [blockCount_shift, Ne.symm hne])
          (fun h => absurd (Finset.mem_range.mpr hkp) h),
          cgCoeff_shift_sum (by omega) (by omega) b hk1 hkp, Nat.add_sub_cancel,
          show r + 1 + 1 = r + 2 from rfl,
          blockCount_shift, ite_eq_left ⟨Nat.ne_of_gt hk1, rfl⟩, mul_one] at hstep
        have ihr := ih r (by omega) (by omega) (by omega) hk
        omega
    · rw [blockCount_eq_zero_of_pow_eq_zero (hpow a hap)
        (lt_of_le_of_ne (not_lt.mp hkp) fun h => hk (h ▸ dvd_refl p)),
        cgCoeff_eq_zero_of_ge (not_lt.mp hkp)]

/-- Exact `U_{a₁} ⊗ U_{b₁} (mod I_p)` decomposition at prime power `q = p ^ N` (`N ≥ 1`),
uniform across all primes `p ≥ 2`. -/
theorem blockCount_lieTensor_shift_mul_add_one_mod {N a₁ b₁ k : ℕ} (hN : 1 ≤ N)
    (ha₁ : a₁ < p) (hb₁ : b₁ < p) (hk : ¬ p ∣ k) :
    blockCount (lieTensor (JordanBlock.shift K (a₁ * p ^ N + 1))
        (JordanBlock.shift K (b₁ * p ^ N + 1))) k =
      (∑ m ∈ Finset.range p,
        uCoeff p a₁ b₁ m * blockCount (JordanBlock.shift K (m * p ^ N + 1)) k) +
      (∑ m ∈ Finset.range p,
        vCoeff p a₁ b₁ m * blockCount (JordanBlock.shift K ((m + 1) * p ^ N - 1)) k) := by
  set q := p ^ N
  let fU (m : ℕ) := blockCount (JordanBlock.shift K (m * q + 1)) k
  let fV (m : ℕ) := blockCount (JordanBlock.shift K ((m + 1) * q - 1)) k
  induction a₁ using Nat.strong_induction_on generalizing k with
  | h a₁ ih =>
    rcases lt_trichotomy a₁ 1 with ha0 | rfl | ha2
    · obtain rfl : a₁ = 0 := by omega
      rw [zero_mul, zero_add, blockCount_lieTensor_shift_one,
        Finset.sum_eq_single b₁ (fun m _ hne => by
          simp only [uCoeff, cgCoeff]
          rw [ite_eq_right (by omega), zero_mul]) (fun h => absurd (Finset.mem_range.mpr hb₁) h),
        Finset.sum_eq_zero fun m _ => by
          simp only [vCoeff, cgCoeff]
          rw [ite_eq_right (by omega), zero_mul], add_zero]
      simp only [uCoeff, cgCoeff]
      rw [ite_eq_left (by omega), one_mul]
    · rw [one_mul, blockCount_lieTensor_shift_add_one_mod hN hb₁ hk,
        ← sum_uCoeff_one_add_vCoeff_one hb₁ fU fV]
    · obtain ⟨r, rfl⟩ : ∃ r, a₁ = r + 2 := ⟨a₁ - 2, by omega⟩
      have hU_exp := fun (dB : ℕ) => blockCount_lieTensor_eq_sum_add_sum_of_sameModIp (p := p)
        (IsNilpotent.lieTensor ⟨_, JordanBlock.shift_pow_self K ((r + 1) * q + 1)⟩
          ⟨_, JordanBlock.shift_pow_self K (b₁ * q + 1)⟩)
        ⟨_, JordanBlock.shift_pow_self K dB⟩ (Finset.range p)
        (uCoeff p (r + 1) b₁) (fun m => m * q + 1)
        (vCoeff p (r + 1) b₁) (fun m => (m + 1) * q - 1)
        (fun t ht => ih (r + 1) (by omega) (by omega) ht) hk
      let d3 : Fin 3 → ℕ := fun i => match i with
        | 0 => r * q + 1
        | 1 => (r + 2) * q + 1
        | 2 => (r + 2) * q - 1
      have hsplit := blockCount_lieTensor_eq_sum_of_sameModIp (p := p)
        (IsNilpotent.lieTensor ⟨_, JordanBlock.shift_pow_self K (q + 1)⟩
          ⟨_, JordanBlock.shift_pow_self K ((r + 1) * q + 1)⟩)
        ⟨_, JordanBlock.shift_pow_self K (b₁ * q + 1)⟩ (Finset.univ : Finset (Fin 3))
        (fun _ => 1) d3
        (fun s hs => by
          rw [blockCount_lieTensor_shift_add_one_mod hN (show r + 1 < p by omega) hs]
          simp [Fin.sum_univ_three, d3, q, show 0 < r + 1 by omega, show r + 1 + 1 < p by omega]) hk
      rw [Fin.sum_univ_three] at hsplit
      dsimp only [d3] at hsplit
      simp only [one_mul] at hsplit
      have hV_eq : blockCount (lieTensor (JordanBlock.shift K ((r + 2) * q - 1))
            (JordanBlock.shift K (b₁ * q + 1))) k =
          blockCount (lieTensor (lieTensor (JordanBlock.shift K ((r + 1) * q + 1))
            (JordanBlock.shift K (b₁ * q + 1))) (JordanBlock.shift K (q - 1))) k := by
        rw [← SameModIp.lieTensor_congr_left (IsNilpotent.lieTensor
            ⟨_, JordanBlock.shift_pow_self K ((r + 1) * q + 1)⟩
            ⟨_, JordanBlock.shift_pow_self K (q - 1)⟩)
            ⟨_, JordanBlock.shift_pow_self K ((r + 2) * q - 1)⟩
            ⟨_, JordanBlock.shift_pow_self K (b₁ * q + 1)⟩
            (sameModIp_lieTensor_U_V0 hN (r + 1)) k hk,
          blockCount_lieTensor_assoc,
          blockCount_eq_of_equiv (TensorProduct.congr (.refl K _) (TensorProduct.comm K _ _))
            (by
              simpa [TensorProduct.congr] using tensorMap_comp_lieTensor
                ((LinearMap.id_comp _).trans (LinearMap.comp_id _).symm :
                  LinearMap.id ∘ₗ JordanBlock.shift K ((r + 1) * q + 1) = _)
                (comm_comp_lieTensor (JordanBlock.shift K (q - 1))
                  (JordanBlock.shift K (b₁ * q + 1)))) k,
          ← blockCount_lieTensor_assoc]
      rw [hV_eq, hU_exp (q - 1), blockCount_lieTensor_assoc,
        blockCount_lieTensor_comm (JordanBlock.shift K (q + 1)), hU_exp (q + 1)] at hsplit
      have ihr := ih r (by omega) (by omega) hk
      have hstep := uCoeff_vCoeff_step (b₁ := b₁) (fU := fU) (fV := fV)
        (gU := fun m => blockCount (lieTensor (JordanBlock.shift K (m * q + 1))
          (JordanBlock.shift K (q + 1))) k)
        (gV := fun m => blockCount (lieTensor (JordanBlock.shift K ((m + 1) * q - 1))
          (JordanBlock.shift K (q + 1))) k) ha₁
        (fun m hm => (blockCount_lieTensor_comm _ _ k).trans
          (blockCount_lieTensor_shift_add_one_mod hN hm hk))
        (fun m hm1 hmp => by
          rw [blockCount_lieTensor_comm, blockCount_lieTensor_shift_add_one_sub_mod hN hm1 hmp hk,
            show blockCount (JordanBlock.shift K (m * q - 1)) k = fV (m - 1) by
              simp [fV, blockCount_shift, Nat.sub_add_cancel hm1]])
      rw [hstep, Finset.sum_congr rfl fun m _ => congrArg (uCoeff p (r + 1) b₁ m * ·)
          (sameModIp_lieTensor_U_V0 hN m k hk),
        Finset.sum_congr rfl fun m _ => congrArg (vCoeff p (r + 1) b₁ m * ·)
          (sameModIp_lieTensor_V_V0 hN m k hk)] at hsplit
      simp only [fU, fV, q, add_mul, Finset.sum_add_distrib] at hsplit ihr ⊢
      omega

/-- Exact prime-power recurrence mod `I_p` for `J_{a₁ * p ^ N + r_a} ⊗ J_{b₁ * p ^ N + r_b}`. -/
theorem blockCount_lieTensor_shift_div_mod {N a₁ b₁ r_a r_b t s : ℕ} (hN : 1 ≤ N)
    (ha₁ : a₁ < p) (hb₁ : b₁ < p) (hra1 : 1 ≤ r_a) (hraq : r_a < p ^ N)
    (hrb1 : 1 ≤ r_b) (hrbq : r_b < p ^ N) (hsq : s < p ^ N) (hs : ¬ p ∣ s) :
    blockCount (lieTensor (JordanBlock.shift K (a₁ * p ^ N + r_a))
        (JordanBlock.shift K (b₁ * p ^ N + r_b))) (t * p ^ N + s) =
      uCoeff p a₁ b₁ t *
        blockCount (lieTensor (JordanBlock.shift K r_a) (JordanBlock.shift K r_b)) s +
      vCoeff p a₁ b₁ t *
        blockCount (lieTensor (JordanBlock.shift K r_a) (JordanBlock.shift K r_b)) (p ^ N - s) := by
  set q := p ^ N
  have hp : p.Prime := Fact.out
  have hpq : p ∣ q := dvd_pow_self p (by omega)
  have hts : ¬ p ∣ (t * q + s) := fun h =>
    hs ((Nat.dvd_add_right (dvd_mul_of_dvd_right hpq t)).mp h)
  have hs1 : 1 ≤ s := Nat.pos_of_ne_zero fun h0 => hs (h0 ▸ dvd_zero p)
  have hcong := (SameModIp.lieTensor_congr
    (IsNilpotent.lieTensor ⟨_, JordanBlock.shift_pow_self K (a₁ * q + 1)⟩
      ⟨_, JordanBlock.shift_pow_self K r_a⟩)
    ⟨_, JordanBlock.shift_pow_self K (a₁ * q + r_a)⟩
    (IsNilpotent.lieTensor ⟨_, JordanBlock.shift_pow_self K (b₁ * q + 1)⟩
      ⟨_, JordanBlock.shift_pow_self K r_b⟩)
    ⟨_, JordanBlock.shift_pow_self K (b₁ * q + r_b)⟩
    (sameModIp_lieTensor_shift_mul_add_one hN (m := a₁) hra1 hraq)
    (sameModIp_lieTensor_shift_mul_add_one hN (m := b₁) hrb1 hrbq) (t * q + s) hts).symm
  rw [hcong, blockCount_eq_of_equiv (TensorProduct.tensorTensorTensorComm K _ _ _ _)
    (tensorTensorTensorComm_comp_lieTensor _ _ _ _) (t * q + s)]
  have hpowR : lieTensor (JordanBlock.shift K r_a) (JordanBlock.shift K r_b) ^ q = 0 :=
    lieTensor_shift_pow_eq_zero_of_choose (Nat.one_le_pow N p hp.pos)
      (choose_prime_pow_eq_zero_of_natCast_eq_zero hp (CharP.cast_eq_zero K p) N) hraq.le hrbq.le
  rw [blockCount_lieTensor_eq_sum_add_sum_of_sameModIp (p := p)
    (IsNilpotent.lieTensor ⟨_, JordanBlock.shift_pow_self K _⟩ ⟨_, JordanBlock.shift_pow_self K _⟩)
    ⟨q, hpowR⟩ (Finset.range p) (uCoeff p a₁ b₁) (fun m => m * q + 1)
    (vCoeff p a₁ b₁) (fun m => (m + 1) * q - 1)
    (fun c hc => blockCount_lieTensor_shift_mul_add_one_mod hN ha₁ hb₁ hc) hts]
  have hdiv_iff : ∀ m x, 1 ≤ x → x < q →
      (m * q + x ≠ 0 ∧ t * q + s = m * q + x ↔ m = t ∧ x = s) := fun m x hx1 hxq =>
    ⟨fun h => by
      have hmt : m = t := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt <;> nlinarith
      exact ⟨hmt, by subst hmt; omega⟩, fun ⟨hm, hx⟩ => ⟨by omega, by subst hm hx; rfl⟩⟩
  congr 1
  · exact sum_range_blockCount_lieTensor_of_pow hpq hpowR hts hs1 hsq _ _
      (fun ht => cgCoeff_eq_zero_of_ge (by omega)) fun m c _ hc1 hcq => by
        rw [sameModIp_lieTensor_shift_mul_add_one hN hc1 hcq (t * q + s) hts, blockCount_shift]
        exact if_congr (hdiv_iff m c hc1 hcq) rfl rfl
  · exact sum_range_blockCount_lieTensor_of_pow hpq hpowR hts (by omega) (by omega) _ _
      (fun ht => cgCoeff_eq_zero_of_ge (by omega)) fun m c _ hc1 hcq => by
        rw [← SameModIp.lieTensor_congr_left (IsNilpotent.lieTensor
            ⟨_, JordanBlock.shift_pow_self K _⟩ ⟨_, JordanBlock.shift_pow_self K _⟩)
            ⟨_, JordanBlock.shift_pow_self K _⟩ ⟨_, JordanBlock.shift_pow_self K _⟩
            (sameModIp_lieTensor_U_V0 hN m) (t * q + s) hts, blockCount_lieTensor_assoc,
          SameModIp.lieTensor_congr ⟨_, JordanBlock.shift_pow_self K _⟩
            ⟨_, JordanBlock.shift_pow_self K _⟩ (IsNilpotent.lieTensor
              ⟨_, JordanBlock.shift_pow_self K _⟩ ⟨_, JordanBlock.shift_pow_self K _⟩)
            ⟨_, JordanBlock.shift_pow_self K _⟩ (.refl p _)
            (sameModIp_lieTensor_shift_sub_one hN hc1 hcq) (t * q + s) hts,
          sameModIp_lieTensor_shift_mul_add_one hN (show 1 ≤ q - c by omega) (by omega)
            (t * q + s) hts, blockCount_shift]
        exact if_congr ((hdiv_iff m (q - c) (by omega) (by omega)).trans
          (and_congr_right fun _ => by omega)) rfl rfl

/-- **Multiplicity-Freeness mod `I_p` (Lie tensor):** for all primes `p ≥ 2`, all `a, b : ℕ`,
and all `k : ℕ` with `¬ p ∣ k`, `blockCount (lieTensor (shift K a) (shift K b)) k ≤ 1`. -/
theorem blockCount_lieTensor_shift_le_one (a b : ℕ) {k : ℕ} (hk : ¬ p ∣ k) :
    blockCount (lieTensor (JordanBlock.shift K a) (JordanBlock.shift K b)) k ≤ 1 := by
  have hp : p.Prime := Fact.out
  suffices ∀ N a b k, a < p ^ N → b < p ^ N → ¬ p ∣ a → ¬ p ∣ b → ¬ p ∣ k →
      blockCount (lieTensor (JordanBlock.shift K a) (JordanBlock.shift K b)) k ≤ 1 by
    by_cases hdvd : p ∣ a ∨ p ∣ b
    · rw [blockCount_lieTensor_shift_eq_zero_of_dvd hdvd hk]
      exact Nat.zero_le 1
    · push Not at hdvd
      exact this (max a b + 1) a b k
        (lt_of_le_of_lt (le_trans (le_max_left a b) (Nat.le_succ _)) (Nat.lt_pow_self hp.one_lt))
        (lt_of_le_of_lt (le_trans (le_max_right a b) (Nat.le_succ _)) (Nat.lt_pow_self hp.one_lt))
        hdvd.1 hdvd.2 hk
  intro N
  induction N with
  | zero =>
    intro a _ _ ha _ hpa _ _
    have : 1 ≤ a := Nat.pos_of_ne_zero fun h => hpa (h ▸ dvd_zero p)
    rw [pow_zero] at ha
    omega
  | succ N ih =>
    intro a b k ha hb hpa hpb hk
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · rw [pow_one] at ha hb
      rw [blockCount_lieTensor_shift_lt_prime
        (Nat.pos_of_ne_zero fun (h : a = 0) => hpa (h ▸ dvd_zero p)) ha
        (Nat.pos_of_ne_zero fun (h : b = 0) => hpb (h ▸ dvd_zero p)) hb hk]
      exact cgCoeff_le_one p a b k
    · let q := p ^ N
      have hqpos : 0 < q := pow_pos hp.pos N
      have hpq : p ∣ q := dvd_pow_self p (by omega)
      have hdiv_lt : ∀ x, x < p ^ (N + 1) → x / q < p := fun x hx =>
        (Nat.div_lt_iff_lt_mul hqpos).mpr (by simpa [pow_succ, mul_comm] using hx)
      have hndvd_mod : ∀ x, ¬ p ∣ x → ¬ p ∣ x % q := fun x hx h =>
        hx (Nat.div_add_mod x q ▸ dvd_add (dvd_mul_of_dvd_left hpq _) h)
      have hpos_mod : ∀ x, ¬ p ∣ x → 1 ≤ x % q := fun x hx =>
        Nat.pos_of_ne_zero fun h0 => hndvd_mod x hx (h0 ▸ dvd_zero p)
      have hks : ¬ p ∣ k % q := hndvd_mod k hk
      have hksub : ¬ p ∣ (q - k % q) := fun h =>
        hks ((Nat.dvd_sub_iff_right (Nat.mod_lt k hqpos).le hpq).mp h)
      have hdiv_eq : ∀ x, (x / q) * q + x % q = x := fun x => by rw [mul_comm, Nat.div_add_mod]
      rw [← hdiv_eq a, ← hdiv_eq b, ← hdiv_eq k, blockCount_lieTensor_shift_div_mod hN
        (hdiv_lt a ha) (hdiv_lt b hb) (hpos_mod a hpa) (Nat.mod_lt a hqpos) (hpos_mod b hpb)
        (Nat.mod_lt b hqpos) (Nat.mod_lt k hqpos) hks]
      have h1 := ih (a % q) (b % q) (k % q) (Nat.mod_lt a hqpos) (Nat.mod_lt b hqpos)
        (hndvd_mod a hpa) (hndvd_mod b hpb) hks
      have h2 := ih (a % q) (b % q) (q - k % q) (Nat.mod_lt a hqpos) (Nat.mod_lt b hqpos)
        (hndvd_mod a hpa) (hndvd_mod b hpb) hksub
      have huv := uCoeff_add_vCoeff_le_one p (a / q) (b / q) (k / q)
      nlinarith only [h1, h2, huv]

/-- **Multiplicity-Freeness mod `I_p` (group tensor):** for all primes `p ≥ 2`, all `a, b : ℕ`,
and all `k : ℕ` with `¬ p ∣ k`, `blockCount (groupTensor (shift K a) (shift K b)) k ≤ 1`. -/
theorem blockCount_groupTensor_shift_le_one (a b : ℕ) {k : ℕ} (hk : ¬ p ∣ k) :
    blockCount (groupTensor (JordanBlock.shift K a) (JordanBlock.shift K b)) k ≤ 1 := by
  rw [← blockCount_lieTensor_eq_groupTensor ⟨a, JordanBlock.shift_pow_self K a⟩
    (IsNilpotent.isUnit_one_add ⟨b, JordanBlock.shift_pow_self K b⟩) k]
  exact blockCount_lieTensor_shift_le_one a b hk

end MultFree

end Core
