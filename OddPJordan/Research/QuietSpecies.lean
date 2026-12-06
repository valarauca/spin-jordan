module

public import JordanCore.Defs
public import JordanCore.Exterior
public import JordanCore.Layers
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.Fintype.Card
import JordanCore.Basic
import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

set_option linter.style.header false

/-! # OddPJordan.Research.QuietSpecies
Benson quiet/mirror species digit rules (`quiet_species_digit_rule`, `card_quiet_species`,
`mirror_species_digit_rule`, `card_mirror_species`, `quiet_referee_C2_all_ones`,
`mirror_all_p_sub_one`, `quiet_referee_C4_quiet_survival`), `sdimLambdaPoly` & `ccExpectedPoly`,
unique factorization & `(WB_core)` equivalence (`poly_mod_p_factorization`,
`lambda_sdim_iff_wb_core`), level-2 polynomial equivalence (`parity_note_sec7_level2_equiv`),
and wrong-parity mass / `(K_gen)` equivalences (`kgen_phi_dossier_sec2_ii/iii`). -/

namespace OddPJordan

open Module Polynomial
open JordanCore hiding sdimNat
open scoped Polynomial

section PrivateHelpers

private lemma two_ne_zero_zmod (p : ℕ) [Fact p.Prime] (hp_odd : Odd p) : (2 : ZMod p) ≠ 0 := fun h0 ↦ by
  have := Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0))
  have := (Fact.out : p.Prime).two_le; rcases hp_odd with ⟨q, hq⟩; omega

private lemma four_ne_zero_zmod (p : ℕ) [Fact p.Prime] (hp_odd : Odd p) : (4 : ZMod p) ≠ 0 := by
  rw [show (4 : ZMod p) = 2 * 2 by ring]; exact mul_ne_zero (two_ne_zero_zmod p hp_odd) (two_ne_zero_zmod p hp_odd)

private lemma jordanBlock_layer_len (s k r c : ℕ) (hrs : r ≤ s) (hc : 1 ≤ c) :
    min s (k * s + r - (c - 1) * s) - min s (k * s + r - c * s) = if c = k + 1 then r else if c = k then s - r else 0 := by
  have hcs : (c - 1) * s + s = c * s := by rw [← add_one_mul, Nat.sub_add_cancel hc]
  have hmul : ∀ n, (n + 1) * s = n * s + s := fun n ↦ by ring
  split_ifs with h1 h2
  · subst h1; have := hmul k; rw [Nat.add_sub_cancel]; omega
  · subst h2; omega
  · rcases lt_or_gt_of_ne h2 with hlt | hgt <;>
      [have := Nat.mul_le_mul_right s hlt; have := Nat.mul_le_mul_right s (show k + 1 ≤ c - 1 by omega)] <;>
      [have := hmul c; have := hmul k] <;> omega

private lemma coeff_one_add_C_mul_X_pow {R : Type*} [CommRing R] (c : R) (n r : ℕ) :
    ((1 + C c * X) ^ n).coeff r = c ^ r * (n.choose r : R) := by
  induction n generalizing r with
  | zero => cases r with | zero => simp | succ r => simp [coeff_one]
  | succ n ih =>
    rw [pow_succ, mul_add, mul_one, coeff_add, mul_left_comm, coeff_C_mul]
    cases r with
    | zero => rw [ih 0, coeff_mul_X_zero, mul_zero, add_zero]; simp
    | succ r => rw [ih (r + 1), coeff_mul_X, ih r, Nat.choose_succ_succ, Nat.cast_add, mul_add, pow_succ']; ring

private lemma coeff_one_add_C_mul_X_pow_q {R : Type*} [CommRing R] (a : R) {q : ℕ} (hq : 1 ≤ q) (t : ℕ) :
    ((1 + C a * X ^ q) ^ t).coeff 0 = 1 ∧ (∀ r, 0 < r → r < q → ((1 + C a * X ^ q) ^ t).coeff r = 0) ∧
    ((1 + C a * X ^ q) ^ t).coeff q = (t : R) * a := by
  induction t with
  | zero => exact ⟨by simp, fun r hr _ ↦ by simp [coeff_one, Nat.ne_of_gt hr], by simp [coeff_one, Nat.ne_of_gt hq]⟩
  | succ t ih =>
    rcases ih with ⟨h0, hmid, hqt⟩; rw [pow_succ, mul_add, mul_one]
    have hmul : ∀ k, ((1 + C a * X ^ q) ^ t * (C a * X ^ q)).coeff k = if q ≤ k then a * ((1 + C a * X ^ q) ^ t).coeff (k - q) else 0 := fun k ↦ by
      rw [← mul_assoc, mul_comm _ (C a), mul_assoc, coeff_C_mul, coeff_mul_X_pow']; split_ifs <;> simp
    refine ⟨by rw [coeff_add, h0, hmul 0, if_neg (by omega), add_zero],
      fun r hr hlt ↦ by rw [coeff_add, hmid r hr hlt, hmul r, if_neg (by omega), add_zero],
      by rw [coeff_add, hqt, hmul q, if_pos le_rfl, Nat.sub_self, h0, mul_one, Nat.cast_add, Nat.cast_one]; ring⟩

private lemma coeff_mul_one_add_X_pow_q {R : Type*} [CommRing R] (a : R) {q : ℕ} (hq : 1 ≤ q) (t : ℕ)
    (Q : R[X]) (hQ0 : Q.coeff 0 = 1) : (((1 + C a * X ^ q) ^ t) * Q).coeff q = Q.coeff q + (t : R) * a := by
  obtain ⟨h0, hmid, hqt⟩ := coeff_one_add_C_mul_X_pow_q a hq t; rw [coeff_mul]
  have hmemq : (q, 0) ∈ (Finset.antidiagonal q).erase (0, q) :=
    Finset.mem_erase.mpr ⟨fun h ↦ by have := congrArg Prod.fst h; dsimp at this; omega, Finset.mem_antidiagonal.mpr (add_zero q)⟩
  rw [← Finset.add_sum_erase _ _ (Finset.mem_antidiagonal.mpr (zero_add q)), ← Finset.add_sum_erase _ _ hmemq,
    Finset.sum_eq_zero fun x hx ↦ by
      have hneq := (Finset.mem_erase.mp hx).1; have hne0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
      have hsum := Finset.mem_antidiagonal.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).2
      rw [hmid x.1 (Nat.pos_of_ne_zero fun h ↦ hne0 (Prod.ext h (by omega))) (lt_of_le_of_ne (by omega) fun h ↦ hneq (Prod.ext h (by omega))), zero_mul],
    add_zero, h0, one_mul, hqt, hQ0, mul_one]

private lemma exists_prime_pow_mul_not_dvd (p : ℕ) (hp : p.Prime) :
    ∀ ν : ℕ, 0 < ν → ∃ k ν' : ℕ, ν = p ^ k * ν' ∧ ¬ p ∣ ν' := fun ν ↦ by
  induction ν using Nat.strong_induction_on with | _ ν ih =>
    intro hpos; by_cases hdvd : p ∣ ν
    · rcases hdvd with ⟨m, rfl⟩; have hm : 0 < m := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hpos
      obtain ⟨k, ν', heq, hnd⟩ := ih m (lt_mul_of_one_lt_left hm hp.one_lt) hm
      exact ⟨k + 1, ν', by rw [pow_succ', mul_assoc, ← heq], hnd⟩
    · exact ⟨0, ν, by simp, hdvd⟩

private lemma exists_k_i_r_decomp (p : ℕ) (hp : 2 ≤ p) {m : ℕ} (hm : 2 ≤ m) :
    ∃ i k r : ℕ, 1 ≤ k ∧ k < p ∧ 1 ≤ r ∧ r ≤ p ^ i ∧ k * p ^ i + r = m := by
  classical
  have hex : ∃ i, m ≤ p ^ (i + 1) := ⟨m, le_trans (le_trans Nat.lt_two_pow_self.le (Nat.pow_le_pow_left hp m)) (Nat.pow_le_pow_right (by omega) (Nat.le_succ m))⟩
  set i := Nat.find hex; have hi_le : m ≤ p ^ (i + 1) := Nat.find_spec hex
  have hi_gt : p ^ i < m := by cases hi0 : i with | zero => rw [pow_zero]; omega | succ j => have := Nat.find_min hex (m := j) (by omega); omega
  have hpi : 0 < p ^ i := pow_pos (by omega) i; let k := (m - 1) / p ^ i; let r := m - k * p ^ i
  have hdm := Nat.div_add_mod (m - 1) (p ^ i); rw [mul_comm] at hdm; have hmlt := Nat.mod_lt (m - 1) hpi
  refine ⟨i, k, r, (Nat.le_div_iff_mul_le hpi).mpr (by rw [one_mul]; omega), (Nat.div_lt_iff_lt_mul hpi).mpr (by rw [pow_succ'] at hi_le; omega), ?_, ?_, ?_⟩ <;> dsimp [r, k] <;> omega

end PrivateHelpers

public section

/-! ### 1. Exterior `sdim` Generating Polynomials -/

section SdimLambdaPoly
variable {K M : Type*} [Field K] [AddCommGroup M] [Module K M]

@[expose] noncomputable def sdimLambdaPoly [FiniteDimensional K M] (p : ℕ) (f : Module.End K M) : (ZMod p)[X] :=
  ∑ r ∈ Finset.range (finrank K M + 1), C (sdim p (extMap r f)) * X ^ r
@[expose] def HasLambdaSdim [FiniteDimensional K M] (p : ℕ) (f : Module.End K M) : Prop :=
  sdimLambdaPoly p f = (1 + C ((-1 : ZMod p) ^ (finrank K M + 1)) * X) ^ finrank K M

theorem coeff_sdimLambdaPoly [FiniteDimensional K M] (p : ℕ) (f : Module.End K M) (r : ℕ) :
    (sdimLambdaPoly p f).coeff r = sdim p (extMap r f) := by
  dsimp only [sdimLambdaPoly]; rw [finsetSum_coeff]
  by_cases hr : r ≤ finrank K M
  · rw [Finset.sum_eq_single r (fun i _ hir ↦ by rw [coeff_C_mul_X_pow, if_neg (Ne.symm hir)]) (fun h ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hr)) h), coeff_C_mul_X_pow, if_pos rfl]
  · have h0 : ∑ i ∈ Finset.range (finrank K M + 1), (C (sdim p (extMap i f)) * X ^ i).coeff r = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by rw [coeff_C_mul_X_pow, if_neg (by have := Finset.mem_range.mp hi; omega)]
    haveI : Subsingleton (⋀[K]^r M) := Module.finrank_zero_iff.mp (by rw [exteriorPower.finrank_eq, Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hr)])
    rw [h0, sdim, Module.finrank_zero_of_subsingleton]; simp

@[expose] noncomputable def ccExpectedPoly [FiniteDimensional K M] (p : ℕ) (x : Module.End K M) (c : ℕ) : (ZMod p)[X] :=
  ((sdimLambdaPoly p x).comp (if Even c then -X else X)) ^ c
theorem ccExpectedPoly_one [FiniteDimensional K M] (p : ℕ) (x : Module.End K M) : ccExpectedPoly p x 1 = sdimLambdaPoly p x := by simp [ccExpectedPoly]
theorem ccExpectedPoly_two [FiniteDimensional K M] (p : ℕ) (x : Module.End K M) : ccExpectedPoly p x 2 = (sdimLambdaPoly p x).comp (-X) ^ 2 := by simp [ccExpectedPoly]
theorem ccExpectedPoly_of_odd [FiniteDimensional K M] (p : ℕ) (x : Module.End K M) {c : ℕ} (hc : Odd c) : ccExpectedPoly p x c = (sdimLambdaPoly p x) ^ c := by
  simp [ccExpectedPoly, Nat.not_even_iff_odd.mpr hc]

end SdimLambdaPoly

/-! ### 2. Benson Quiet & Mirror Species Digit Rules -/

section QuietSpecies

@[expose] def sdimNat (p m : ℕ) : ZMod p := (-1 : ZMod p) ^ (m + 1) * (m : ZMod p)
@[simp] theorem sdimNat_zero (p : ℕ) : sdimNat p 0 = 0 := by simp [sdimNat]
@[simp] theorem sdimNat_one (p : ℕ) : sdimNat p 1 = 1 := by simp [sdimNat]
theorem sdimNat_eq_sdim_jordanBlock {K : Type*} [Field K] (p : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    sdimNat p m = sdim p (jordanBlock K m) := (sdim_jordanBlock (K := K) p hm).symm
theorem sdimNat_of_dvd (p : ℕ) {m : ℕ} (hdvd : p ∣ m) : sdimNat p m = 0 := by
  simp [sdimNat, (ZMod.natCast_eq_zero_iff m p).mpr hdvd]

theorem sdimNat_sub_prime_pow (p : ℕ) (hp_odd : Odd p) {N : ℕ} (hN : 1 ≤ N) {b : ℕ} (hb : b ≤ p ^ N) :
    sdimNat p (p ^ N - b) = sdimNat p b := by
  have hpow0 : ((p ^ N : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr (dvd_pow_self p (by omega))
  have hcast : ((p ^ N - b : ℕ) : ZMod p) = -(b : ZMod p) := by rw [Nat.cast_sub hb, hpow0, zero_sub]
  have hsign : (-1 : ZMod p) ^ (p ^ N - b + 1) = -((-1 : ZMod p) ^ (b + 1)) := by
    rcases hp_odd.pow (n := N) with ⟨q, hq⟩
    have h1 : (-1 : ZMod p) ^ (p ^ N - b + 1) * (-1 : ZMod p) ^ (b + 1) = -1 := by
      rw [← pow_add, show p ^ N - b + 1 + (b + 1) = 2 * (q + 1) + 1 by omega, pow_succ, pow_mul]; norm_num
    have h2 := congrArg (· * (-1 : ZMod p) ^ (b + 1)) h1
    rw [mul_assoc, ← pow_add, ← two_mul, pow_mul] at h2; norm_num at h2; simpa [mul_comm] using h2
  simp only [sdimNat, hcast, hsign, neg_mul_neg]

theorem sdimNat_add_mul_prime_pow (p : ℕ) (hp_odd : Odd p) {N : ℕ} (hN : 1 ≤ N) (a b : ℕ) :
    sdimNat p (a * p ^ N + b) = (-1 : ZMod p) ^ a * sdimNat p b := by
  have h0 : ((a * p ^ N : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr (dvd_mul_of_dvd_right (dvd_pow_self p (by omega)) a)
  simp only [sdimNat, Nat.cast_add, h0, zero_add, add_assoc, pow_add,
    show (-1 : ZMod p) ^ (a * p ^ N) = (-1 : ZMod p) ^ a by rw [mul_comm, pow_mul, (hp_odd.pow (n := N)).neg_one_pow], mul_assoc]

@[expose] def sLevel1 {R : Type*} [CommRing R] (ζ : Rˣ) (ℓ k : ℕ) : R :=
  ∑ j ∈ Finset.range k, ((ζ ^ ((ℓ : ℤ) * ((k : ℤ) - 1 - 2 * (j : ℤ))) : Rˣ) : R)
@[simp] theorem sLevel1_zero {R : Type*} [CommRing R] (ζ : Rˣ) (ℓ : ℕ) : sLevel1 ζ ℓ 0 = 0 := by simp [sLevel1]
@[simp] theorem sLevel1_one {R : Type*} [CommRing R] (ζ : Rˣ) (ℓ : ℕ) : sLevel1 ζ ℓ 1 = 1 := by simp [sLevel1]
theorem sLevel1_zero_index {R : Type*} [CommRing R] (ζ : Rˣ) (k : ℕ) : sLevel1 ζ 0 k = (k : R) := by simp [sLevel1]

theorem map_sLevel1_mod_p (p : ℕ) {R : Type*} [CommRing R] (ζ : Rˣ) (π : R →+* ZMod p)
    (hπ : π (ζ : R) = -1) (ℓ k : ℕ) : π (sLevel1 ζ ℓ k) = (-1 : ZMod p) ^ ((k - 1) * ℓ) * (k : ZMod p) := by
  cases k with
  | zero => simp [sLevel1]
  | succ k =>
    have hunit : Units.map π.toMonoidHom ζ = (-1 : (ZMod p)ˣ) := Units.ext (by simpa using hπ)
    have hsq : ((-1 : (ZMod p)ˣ) ^ (2 : ℤ)) = 1 := Units.ext (by change ((-1 : ZMod p) ^ (2 : ℕ)) = 1; norm_num)
    rw [sLevel1, map_sum, Finset.sum_congr rfl (g := fun _ ↦ (-1 : ZMod p) ^ (k * ℓ)) fun j _ ↦ by
      change ((Units.map π.toMonoidHom (ζ ^ _) : (ZMod p)ˣ) : ZMod p) = _
      rw [map_zpow, hunit, show (ℓ : ℤ) * (((k + 1 : ℕ) : ℤ) - 1 - 2 * (j : ℤ)) = ((k * ℓ : ℕ) : ℤ) + 2 * (-((ℓ : ℤ) * (j : ℤ))) by push_cast; ring,
        zpow_add, zpow_mul, zpow_natCast, hsq, one_zpow, mul_one]; simp]
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_comm, Nat.add_sub_cancel]

theorem sLevel1_prime_eq_zero {R : Type*} [CommRing R] (ζ : Rˣ) (p ℓ : ℕ)
    (hζp : (ζ : R) ^ p = -1) (hreg : ∀ x : R, ((ζ : R) ^ (2 * ℓ) - 1) * x = 0 → x = 0) :
    sLevel1 ζ ℓ p = 0 := by
  apply hreg; rw [sLevel1, Finset.mul_sum]
  have hsum : ∑ j ∈ Finset.range p, ((ζ : R) ^ (2 * ℓ) - 1) * ((ζ ^ ((ℓ : ℤ) * ((p : ℤ) - 1 - 2 * (j : ℤ))) : Rˣ) : R) =
      ∑ j ∈ Finset.range p, (((ζ ^ ((ℓ : ℤ) * ((p : ℤ) + 1 - 2 * (j : ℤ))) : Rˣ) : R) -
        ((ζ ^ ((ℓ : ℤ) * ((p : ℤ) + 1 - 2 * ((j + 1 : ℕ) : ℤ))) : Rˣ) : R)) :=
    Finset.sum_congr rfl fun j _ ↦ by
      rw [sub_mul, one_mul]; congr 1
      · rw [← Units.val_pow_eq_pow_val, ← Units.val_mul, ← zpow_natCast, ← zpow_add]; congr 2; push_cast; ring
      · congr 2; push_cast; ring
  rw [hsum, Finset.sum_range_sub' (fun j ↦ ((ζ ^ ((ℓ : ℤ) * ((p : ℤ) + 1 - 2 * (j : ℤ))) : Rˣ) : R)),
    Nat.cast_zero, mul_zero, sub_zero, sub_eq_zero]
  have h2p : (((ζ ^ (p : ℤ)) ^ (2 * (ℓ : ℤ)) : Rˣ) : R) = 1 := by
    have h1 : (ζ ^ (p : ℤ) : Rˣ) = -1 := Units.ext (by rw [zpow_natCast, Units.val_pow_eq_pow_val, hζp]; rfl)
    rw [h1, zpow_mul, show ((-1 : Rˣ) ^ (2 : ℤ)) = 1 from Units.ext (by change ((-1 : R) ^ (2 : ℕ)) = 1; norm_num), one_zpow]; rfl
  rw [show (ζ ^ ((ℓ : ℤ) * ((p : ℤ) + 1)) : Rˣ) = ζ ^ ((ℓ : ℤ) * ((p : ℤ) + 1 - 2 * (p : ℤ))) * (ζ ^ (p : ℤ)) ^ (2 * (ℓ : ℤ)) by
    rw [← zpow_mul, ← zpow_add]; congr 1; ring, Units.val_mul, h2p, mul_one]

@[expose] def bensonSpecies (p : ℕ) {R : Type*} [CommRing R] (ζ : Rˣ) :
    ∀ n : ℕ, (Fin (n + 1) → Fin p) → ℕ → R
  | 0, lv, m => sLevel1 ζ (lv 0).1 m
  | n + 1, lv, m =>
    let ℓ := (lv (Fin.last (n + 1))).1
    let lv' := Fin.init lv
    let q := p ^ (n + 1)
    if m = 0 then 0
    else if m = p * q then if ℓ = 0 then (p : R) * bensonSpecies p ζ n lv' q else 0
    else
      let a := m / q; let b := m % q
      if ℓ = 0 then
        if Even a then (a : R) * bensonSpecies p ζ n lv' q + bensonSpecies p ζ n lv' b
        else ((a + 1 : ℕ) : R) * bensonSpecies p ζ n lv' q - bensonSpecies p ζ n lv' (q - b)
      else sLevel1 ζ ℓ (a + 1) * bensonSpecies p ζ n lv' b + sLevel1 ζ ℓ a * bensonSpecies p ζ n lv' (q - b)

@[simp] theorem bensonSpecies_zero (p : ℕ) {R : Type*} [CommRing R] (ζ : Rˣ) :
    ∀ (n : ℕ) (lv : Fin (n + 1) → Fin p), bensonSpecies p ζ n lv 0 = 0
  | 0, _ => by simp [bensonSpecies]
  | _ + 1, _ => by simp [bensonSpecies]

theorem bensonSpecies_inflation (p : ℕ) (hp : 2 ≤ p) {R : Type*} [CommRing R] (ζ : Rˣ)
    (n : ℕ) (lv : Fin (n + 2) → Fin p) {m : ℕ} (hm : m ≤ p ^ (n + 1)) :
    bensonSpecies p ζ (n + 1) lv m = bensonSpecies p ζ n (Fin.init lv) m := by
  by_cases hm0 : m = 0; · subst hm0; simp
  have hq : 0 < p ^ (n + 1) := pow_pos (by omega) _
  have hne : m ≠ p * p ^ (n + 1) := by have := lt_mul_of_one_lt_left hq (by omega : 1 < p); omega
  simp only [bensonSpecies, hm0, hne, ↓reduceIte]
  by_cases hlt : m < p ^ (n + 1)
  · rw [Nat.div_eq_of_lt hlt, Nat.mod_eq_of_lt hlt]; split_ifs with hℓ hEv <;> [simp; exact absurd ⟨0, rfl⟩ hEv; simp]
  · obtain rfl : m = p ^ (n + 1) := by omega
    rw [Nat.div_self hq, Nat.mod_self, Nat.sub_zero, bensonSpecies_zero]
    split_ifs with hℓ hEv <;> [exact absurd hEv (by decide); (push_cast; ring); simp]

theorem bensonSpecies_eq_sum_bottomLayerMap {K : Type*} [Field K] (p : ℕ) [Fact p.Prime] [CharP K p]
    {R : Type*} [CommRing R] (ζ : Rˣ) (n : ℕ) (lv : Fin (n + 2) → Fin p)
    (hℓ : (lv (Fin.last (n + 1))).1 ≠ 0) (hs0 : sLevel1 ζ (lv (Fin.last (n + 1))).1 p = 0)
    {m : ℕ} (hm1 : 1 ≤ m) (hmle : m ≤ p ^ (n + 2)) :
    bensonSpecies p ζ (n + 1) lv m =
      ∑ c ∈ Finset.Icc 1 (p - 1), sLevel1 ζ (lv (Fin.last (n + 1))).1 c *
        ∑ β ∈ Finset.Icc 1 (p ^ (n + 1)),
          (blockCount (bottomLayerMap ((jordanBlock K m) ^ (p ^ (n + 1)) - 1)
            (jordanBlock K m) (commute_pow_sub_one _ _) c) β : R) * bensonSpecies p ζ n (Fin.init lv) β := by
  have hp : p.Prime := Fact.out; set q := p ^ (n + 1) with hq_def; have hq : 0 < q := pow_pos hp.pos _
  have hinner : ∀ c, ∑ β ∈ Finset.Icc 1 q, (blockCount (bottomLayerMap ((jordanBlock K m) ^ q - 1) (jordanBlock K m)
      (commute_pow_sub_one _ _) c) β : R) * bensonSpecies p ζ n (Fin.init lv) β =
      bensonSpecies p ζ n (Fin.init lv) (min q (m - (c - 1) * q) - min q (m - c * q)) := fun c ↦ by
    set L := min q (m - (c - 1) * q) - min q (m - c * q)
    simp_rw [blockCount_bottomLayerMap_jordanBlock (K := K) p (n + 1) m c _ _]
    by_cases hL0 : L = 0
    · rw [hL0, bensonSpecies_zero]; exact Finset.sum_eq_zero fun β _ ↦ by rw [blockCount_of_subsingleton (jordanBlock K 0) β]; simp
    · rw [Finset.sum_eq_single L (fun β _ hne ↦ by rw [blockCount_jordanBlock K (by omega) β, if_neg hne.symm]; simp)
        (fun h ↦ absurd (Finset.mem_Icc.mpr ⟨by omega, le_trans (Nat.sub_le _ _) (min_le_left _ _)⟩) h),
        blockCount_jordanBlock K (by omega) L]; simp
  simp_rw [hinner]
  by_cases hmpq : m = p * q
  · subst hmpq; simp only [bensonSpecies, ← hq_def, show p * q ≠ 0 by omega, ↓reduceIte, hℓ]
    exact (Finset.sum_eq_zero fun c hc ↦ by
      have := jordanBlock_layer_len q p 0 c (Nat.zero_le q) (Finset.mem_Icc.mp hc).1
      rw [add_zero] at this; rw [this, if_neg (by have := (Finset.mem_Icc.mp hc).2; omega),
        if_neg (by have := (Finset.mem_Icc.mp hc).2; omega), bensonSpecies_zero, mul_zero]).symm
  · simp only [bensonSpecies, ← hq_def, show m ≠ 0 by omega, hmpq, hℓ, ↓reduceIte]
    set a := m / q; set b := m % q
    have hdecomp : a * q + b = m := by rw [mul_comm]; exact Nat.div_add_mod m q
    have hb_lt : b < q := Nat.mod_lt m hq
    have ha_lt : a < p := (Nat.div_lt_iff_lt_mul hq).mpr (by rw [pow_succ'] at hmle; omega)
    have hsum_eq : ∑ c ∈ Finset.Icc 1 (p - 1), sLevel1 ζ (lv (Fin.last (n + 1))).1 c *
        bensonSpecies p ζ n (Fin.init lv) (min q (m - (c - 1) * q) - min q (m - c * q)) =
        ∑ c ∈ Finset.Icc 1 (p - 1),
          ((if c = a + 1 then sLevel1 ζ (lv (Fin.last (n + 1))).1 (a + 1) * bensonSpecies p ζ n (Fin.init lv) b else 0) +
           (if c = a then sLevel1 ζ (lv (Fin.last (n + 1))).1 a * bensonSpecies p ζ n (Fin.init lv) (q - b) else 0)) :=
      Finset.sum_congr rfl fun c hc ↦ by
        rw [← hdecomp, jordanBlock_layer_len q a b c hb_lt.le (Finset.mem_Icc.mp hc).1]
        split_ifs <;> simp_all <;> omega
    rw [hsum_eq, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
    congr 1 <;> split_ifs with h <;> try rfl
    · rw [show a + 1 = p by simp [Finset.mem_Icc] at h; omega, hs0, zero_mul]
    · rw [show a = 0 by simp [Finset.mem_Icc] at h; omega, sLevel1_zero, zero_mul]

theorem quiet_species_digit_rule (p : ℕ) [Fact p.Prime] (hp_odd : Odd p)
    {R : Type*} [CommRing R] (ζ : Rˣ) (π : R →+* ZMod p) (hπ : π (ζ : R) = -1) :
    ∀ (n : ℕ) (lv : Fin (n + 1) → Fin p),
      (∀ m, 1 ≤ m → m ≤ p ^ (n + 1) → π (bensonSpecies p ζ n lv m) = sdimNat p m) ↔
        Odd (lv 0).1 ∧ ∀ i : Fin (n + 1), 0 < i.1 → (lv i).1 = 0 ∨ Odd (lv i).1 := by
  have hp : p.Prime := Fact.out; have hp3 : 3 ≤ p := by have := hp.two_le; rcases hp_odd with ⟨q, hq⟩; omega
  have h4 := four_ne_zero_zmod p hp_odd; intro n
  induction n with
  | zero =>
    intro lv; constructor
    · intro hq; refine ⟨?_, fun i hi ↦ absurd hi (by omega)⟩
      by_contra hnot; have hev := Nat.not_odd_iff_even.mp hnot
      have h2 := hq 2 (by omega) (by rw [pow_one]; omega)
      change π (sLevel1 ζ (lv 0).1 2) = sdimNat p 2 at h2
      rw [map_sLevel1_mod_p p ζ π hπ, sdimNat] at h2
      simp only [Nat.reduceSub, one_mul, hev.neg_one_pow, one_mul, show (-1 : ZMod p) ^ (2 + 1) = -1 by norm_num, neg_one_mul] at h2
      exact h4 (by linear_combination h2)
    · rintro ⟨hodd, _⟩ m hm1 _; change π (sLevel1 ζ (lv 0).1 m) = sdimNat p m
      rw [map_sLevel1_mod_p p ζ π hπ, sdimNat, mul_comm (m - 1), pow_mul, hodd.neg_one_pow,
        show m + 1 = (m - 1) + 2 by omega, pow_add]; norm_num
  | succ n ih =>
    intro lv; set q := p ^ (n + 1) with hq_def; have hq : 0 < q := pow_pos hp.pos _
    have hq3 : 3 ≤ q := le_trans hp3 (Nat.le_self_pow (Nat.succ_ne_zero n) p)
    have hq_dvd : p ∣ q := dvd_pow_self p (Nat.succ_ne_zero n); have hq0 : (q : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff q p).mpr hq_dvd
    constructor
    · intro hquiet
      have hinit : ∀ m, 1 ≤ m → m ≤ q → π (bensonSpecies p ζ n (Fin.init lv) m) = sdimNat p m := fun m hm1 hmq ↦ by
        rw [← bensonSpecies_inflation p hp.two_le ζ n lv hmq]
        exact hquiet m hm1 (le_trans hmq (by rw [pow_succ']; exact Nat.le_mul_of_pos_left q hp.pos))
      obtain ⟨h0, hlow⟩ := (ih (Fin.init lv)).mp hinit
      refine ⟨h0, fun i hi ↦ ?_⟩
      by_cases hlast : i = Fin.last (n + 1)
      · subst hlast; by_contra hbad; rcases not_or.mp hbad with ⟨hℓ0, hℓno⟩; have hℓev := Nat.not_odd_iff_even.mp hℓno
        have hval := hquiet (q + 1) (by omega) (by rw [pow_succ']; nlinarith)
        simp only [bensonSpecies, ← hq_def, show q + 1 ≠ 0 by omega, show q + 1 ≠ p * q by nlinarith, hℓ0, ↓reduceIte] at hval
        rw [show (q + 1) / q = 1 by rw [add_comm, Nat.add_div_right 1 hq, Nat.div_eq_of_lt (by omega : 1 < q), zero_add],
          show (q + 1) % q = 1 by rw [add_comm, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : 1 < q)],
          map_add, map_mul, map_mul, map_sLevel1_mod_p p ζ π hπ, map_sLevel1_mod_p p ζ π hπ,
          hinit 1 le_rfl (by omega), hinit (q - 1) (by omega) (by omega),
          sdimNat_sub_prime_pow p hp_odd (Nat.succ_pos n) (by omega : 1 ≤ q), sdimNat_one] at hval
        have hq1 : sdimNat p (q + 1) = -1 := by
          rw [sdimNat, Nat.cast_add, hq0, zero_add, Nat.cast_one, mul_one]
          exact (by rcases hp_odd.pow (n := n + 1) with ⟨r, hr⟩; exact ⟨r + 1, by omega⟩ : Odd (q + 1 + 1)).neg_one_pow
        rw [hq1] at hval; simp only [Nat.reduceAdd, Nat.reduceSub, one_mul, zero_mul, pow_zero, Nat.cast_ofNat, Nat.cast_one, mul_one, hℓev.neg_one_pow] at hval
        exact h4 (by linear_combination hval)
      · exact hlow ⟨i.1, by have := i.2; have : i.1 ≠ n + 1 := fun h ↦ hlast (Fin.ext h); omega⟩ hi
    · rintro ⟨h0, hhi⟩
      have hinit := (ih (Fin.init lv)).mpr ⟨h0, fun i hi ↦ hhi i.castSucc hi⟩
      have hφq : π (bensonSpecies p ζ n (Fin.init lv) q) = 0 := by rw [hinit q hq le_rfl, sdimNat_of_dvd p hq_dvd]
      intro m hm1 _
      by_cases hmpq : m = p * q
      · subst hmpq; simp only [bensonSpecies, ← hq_def, show p * q ≠ 0 by omega, ↓reduceIte, sdimNat_of_dvd p (dvd_mul_right p q)]
        split_ifs <;> [rw [map_mul, hφq, mul_zero]; exact map_zero π]
      · simp only [bensonSpecies, ← hq_def, show m ≠ 0 by omega, hmpq, ↓reduceIte]
        set a := m / q; set b := m % q; have hdecomp : a * q + b = m := by rw [mul_comm]; exact Nat.div_add_mod m q
        have hblt : b < q := Nat.mod_lt m hq
        have hφb : π (bensonSpecies p ζ n (Fin.init lv) b) = sdimNat p b := by
          by_cases hb0 : b = 0 <;> [simp [hb0]; exact hinit b (by omega) hblt.le]
        have hφqb : π (bensonSpecies p ζ n (Fin.init lv) (q - b)) = sdimNat p b := by
          by_cases hb0 : b = 0 <;> [simp [hb0, hφq]; rw [hinit (q - b) (by omega) (Nat.sub_le q b), sdimNat_sub_prime_pow p hp_odd (Nat.succ_pos n) hblt.le]]
        rw [← hdecomp, sdimNat_add_mul_prime_pow p hp_odd (Nat.succ_pos n) a b]
        rcases hhi (Fin.last (n + 1)) (Nat.succ_pos n) with hℓ0 | hℓodd
        · simp only [hℓ0, ↓reduceIte]; split_ifs with ha
          · rw [map_add, map_mul, hφq, mul_zero, zero_add, hφb, ha.neg_one_pow, one_mul]
          · rw [map_sub, map_mul, hφq, mul_zero, zero_sub, hφqb, (Nat.not_even_iff_odd.mp ha).neg_one_pow, neg_one_mul]
        · simp only [show (lv (Fin.last (n + 1))).1 ≠ 0 by rcases hℓodd with ⟨r, hr⟩; omega, ↓reduceIte]
          rw [map_add, map_mul, map_mul, map_sLevel1_mod_p p ζ π hπ, map_sLevel1_mod_p p ζ π hπ, hφb, hφqb]
          by_cases ha0 : a = 0; · simp [ha0]
          rw [show (-1 : ZMod p) ^ ((a + 1 - 1) * (lv (Fin.last (n + 1))).1) = (-1 : ZMod p) ^ a by
              rw [Nat.add_sub_cancel, mul_comm, pow_mul, hℓodd.neg_one_pow],
            show (-1 : ZMod p) ^ ((a - 1) * (lv (Fin.last (n + 1))).1) = -((-1 : ZMod p) ^ a) by
              rw [mul_comm, pow_mul, hℓodd.neg_one_pow, show a = (a - 1) + 1 by omega, pow_succ]; ring]
          push_cast; ring

theorem card_quiet_species (p : ℕ) [Fact p.Prime] (hp_odd : Odd p) (n : ℕ) :
    Fintype.card {lv : Fin (n + 1) → Fin p // Odd (lv 0).1 ∧ ∀ i : Fin (n + 1), 0 < i.1 → (lv i).1 = 0 ∨ Odd (lv i).1} =
      ((p - 1) / 2) * ((p + 1) / 2) ^ n := by
  classical; rcases hp_odd with ⟨q, hq⟩
  let eSplit : {lv : Fin (n + 1) → Fin p // Odd (lv 0).1 ∧ ∀ i : Fin (n + 1), 0 < i.1 → (lv i).1 = 0 ∨ Odd (lv i).1} ≃
      {x : Fin p // Odd x.1} × (Fin n → {x : Fin p // x.1 = 0 ∨ Odd x.1}) :=
    { toFun := fun ⟨lv, h0, hhi⟩ ↦ (⟨lv 0, h0⟩, fun j ↦ ⟨lv j.succ, hhi j.succ (Nat.succ_pos _)⟩)
      invFun := fun ⟨x0, xs⟩ ↦ ⟨Fin.cons x0.1 (fun j ↦ (xs j).1), x0.2, fun i hi ↦ Fin.cases (fun h ↦ (Nat.lt_irrefl 0 h).elim) (fun j _ ↦ (xs j).2) i hi⟩
      left_inv := fun ⟨_, _, _⟩ ↦ Subtype.ext (funext (Fin.cases rfl fun _ ↦ rfl))
      right_inv := fun ⟨_, _⟩ ↦ Prod.ext (Subtype.ext rfl) (funext fun _ ↦ Subtype.ext rfl) }
  let eOdd : Fin q ≃ {x : Fin p // Odd x.1} :=
    { toFun := fun k ↦ ⟨⟨2 * k.1 + 1, by omega⟩, ⟨k.1, rfl⟩⟩, invFun := fun x ↦ ⟨x.1.1 / 2, by rcases x.2 with ⟨r, hr⟩; have := x.1.2; omega⟩
      left_inv := fun k ↦ Fin.ext (by dsimp; omega), right_inv := fun x ↦ Subtype.ext (Fin.ext (by rcases x.2 with ⟨r, hr⟩; dsimp; omega)) }
  let eHigh : Fin (q + 1) ≃ {x : Fin p // x.1 = 0 ∨ Odd x.1} :=
    { toFun := fun k ↦ if hk : k.1 = 0 then ⟨⟨0, by omega⟩, Or.inl rfl⟩ else ⟨⟨2 * (k.1 - 1) + 1, by have := k.2; omega⟩, Or.inr ⟨k.1 - 1, rfl⟩⟩
      invFun := fun x ↦ if hx : x.1.1 = 0 then ⟨0, by omega⟩ else ⟨x.1.1 / 2 + 1, by rcases x.2 with h0 | ⟨r, hr⟩ <;> [exact absurd h0 hx; (have := x.1.2; omega)]⟩
      left_inv := fun k ↦ Fin.ext (by by_cases hk : k.1 = 0 <;> [simp [hk]; (simp only [hk, ↓reduceDIte, show 2 * (k.1 - 1) + 1 ≠ 0 by omega]; omega)])
      right_inv := fun x ↦ Subtype.ext (Fin.ext (by by_cases hx : x.1.1 = 0 <;> [simp [hx]; (simp only [hx, ↓reduceDIte, show x.1.1 / 2 + 1 ≠ 0 by omega]; rcases x.2 with h0 | ⟨r, hr⟩ <;> [exact absurd h0 hx; (dsimp; omega)])])) }
  rw [Fintype.card_congr eSplit, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
    ← Fintype.card_congr eOdd, ← Fintype.card_congr eHigh, Fintype.card_fin, Fintype.card_fin,
    show (p - 1) / 2 = q by omega, show (p + 1) / 2 = q + 1 by omega]

theorem mirror_species_digit_rule (p : ℕ) [Fact p.Prime] (hp_odd : Odd p)
    {R : Type*} [CommRing R] (ζ : Rˣ) (π : R →+* ZMod p) (hπ : π (ζ : R) = -1) :
    ∀ (n : ℕ) (lv : Fin (n + 1) → Fin p),
      (∀ m, 1 ≤ m → m ≤ p ^ (n + 1) → π (bensonSpecies p ζ n lv m) = (m : ZMod p)) ↔
        ∀ i : Fin (n + 1), Even (lv i).1 := by
  have hp : p.Prime := Fact.out; have hp3 : 3 ≤ p := by have := hp.two_le; rcases hp_odd with ⟨q, hq⟩; omega
  have h4 := four_ne_zero_zmod p hp_odd; intro n
  induction n with
  | zero =>
    intro lv; constructor
    · intro hmir i; obtain rfl : i = 0 := Fin.eq_zero i; by_contra hnot
      have h2 := hmir 2 (by omega) (by rw [pow_one]; omega); change π (sLevel1 ζ (lv 0).1 2) = (2 : ZMod p) at h2
      rw [map_sLevel1_mod_p p ζ π hπ] at h2; simp only [Nat.reduceSub, one_mul, (Nat.not_even_iff_odd.mp hnot).neg_one_pow, neg_one_mul] at h2
      exact h4 (by linear_combination -h2)
    · intro hev m _ _; change π (sLevel1 ζ (lv 0).1 m) = (m : ZMod p)
      rw [map_sLevel1_mod_p p ζ π hπ, mul_comm (m - 1), pow_mul, (hev 0).neg_one_pow, one_pow, one_mul]
  | succ n ih =>
    intro lv; set q := p ^ (n + 1) with hq_def; have hq : 0 < q := pow_pos hp.pos _
    have hq3 : 3 ≤ q := le_trans hp3 (Nat.le_self_pow (Nat.succ_ne_zero n) p)
    have hq0 : (q : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff q p).mpr (dvd_pow_self p (Nat.succ_ne_zero n))
    constructor
    · intro hmir
      have hinit : ∀ m, 1 ≤ m → m ≤ q → π (bensonSpecies p ζ n (Fin.init lv) m) = (m : ZMod p) := fun m hm1 hmq ↦ by
        rw [← bensonSpecies_inflation p hp.two_le ζ n lv hmq]
        exact hmir m hm1 (le_trans hmq (by rw [pow_succ']; exact Nat.le_mul_of_pos_left q hp.pos))
      have hlow := (ih (Fin.init lv)).mp hinit; intro i
      by_cases hlast : i = Fin.last (n + 1)
      · subst hlast; by_contra hnot; have hℓodd := Nat.not_even_iff_odd.mp hnot
        have hval := hmir (q + 1) (by omega) (by rw [pow_succ']; nlinarith)
        simp only [bensonSpecies, ← hq_def, show q + 1 ≠ 0 by omega, show q + 1 ≠ p * q by nlinarith,
          show (lv (Fin.last (n + 1))).1 ≠ 0 by rcases hℓodd with ⟨r, hr⟩; omega, ↓reduceIte] at hval
        rw [show (q + 1) / q = 1 by rw [add_comm, Nat.add_div_right 1 hq, Nat.div_eq_of_lt (by omega : 1 < q), zero_add],
          show (q + 1) % q = 1 by rw [add_comm, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : 1 < q)],
          map_add, map_mul, map_mul, map_sLevel1_mod_p p ζ π hπ, map_sLevel1_mod_p p ζ π hπ,
          hinit 1 le_rfl (by omega), hinit (q - 1) (by omega) (by omega),
          Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_add, hq0] at hval
        simp only [Nat.reduceAdd, Nat.reduceSub, one_mul, zero_mul, pow_zero, Nat.cast_ofNat, Nat.cast_one, mul_one, zero_sub, zero_add, hℓodd.neg_one_pow] at hval
        exact h4 (by linear_combination -hval)
      · exact hlow ⟨i.1, by have := i.2; have : i.1 ≠ n + 1 := fun h ↦ hlast (Fin.ext h); omega⟩
    · intro hev; have hinit := (ih (Fin.init lv)).mpr fun j ↦ hev j.castSucc
      have hφq : π (bensonSpecies p ζ n (Fin.init lv) q) = 0 := by rw [hinit q hq le_rfl, hq0]
      intro m hm1 _
      by_cases hmpq : m = p * q
      · subst hmpq; simp only [bensonSpecies, ← hq_def, show p * q ≠ 0 by omega, ↓reduceIte, Nat.cast_mul, hq0, mul_zero]
        split_ifs <;> [rw [map_mul, hφq, mul_zero]; exact map_zero π]
      · simp only [bensonSpecies, ← hq_def, show m ≠ 0 by omega, hmpq, ↓reduceIte]
        set a := m / q; set b := m % q; have hdecomp : a * q + b = m := by rw [mul_comm]; exact Nat.div_add_mod m q
        have hblt : b < q := Nat.mod_lt m hq
        have hφb : π (bensonSpecies p ζ n (Fin.init lv) b) = (b : ZMod p) := by
          by_cases hb0 : b = 0 <;> [simp [hb0]; exact hinit b (by omega) hblt.le]
        have hφqb : π (bensonSpecies p ζ n (Fin.init lv) (q - b)) = -(b : ZMod p) := by
          by_cases hb0 : b = 0 <;> [simp [hb0, hφq]; rw [hinit (q - b) (by omega) (Nat.sub_le q b), Nat.cast_sub hblt.le, hq0, zero_sub]]
        rw [← hdecomp, Nat.cast_add, Nat.cast_mul, hq0, mul_zero, zero_add]
        by_cases hℓ0 : (lv (Fin.last (n + 1))).1 = 0
        · simp only [hℓ0, ↓reduceIte]; split_ifs
          · rw [map_add, map_mul, hφq, mul_zero, zero_add, hφb]
          · rw [map_sub, map_mul, hφq, mul_zero, zero_sub, hφqb, neg_neg]
        · simp only [hℓ0, ↓reduceIte]
          rw [map_add, map_mul, map_mul, map_sLevel1_mod_p p ζ π hπ, map_sLevel1_mod_p p ζ π hπ, hφb, hφqb,
            mul_comm (a + 1 - 1), pow_mul, (hev (Fin.last (n + 1))).neg_one_pow, one_pow,
            mul_comm (a - 1), pow_mul, (hev (Fin.last (n + 1))).neg_one_pow, one_pow]; push_cast; ring

theorem card_mirror_species (p : ℕ) [Fact p.Prime] (hp_odd : Odd p) (n : ℕ) :
    Fintype.card {lv : Fin (n + 1) → Fin p // ∀ i : Fin (n + 1), Even (lv i).1} = ((p + 1) / 2) ^ (n + 1) := by
  classical; rcases hp_odd with ⟨q, hq⟩
  let eFun : {lv : Fin (n + 1) → Fin p // ∀ i : Fin (n + 1), Even (lv i).1} ≃ (Fin (n + 1) → {x : Fin p // Even x.1}) :=
    { toFun := fun ⟨lv, h⟩ i ↦ ⟨lv i, h i⟩, invFun := fun f ↦ ⟨fun i ↦ (f i).1, fun i ↦ (f i).2⟩
      left_inv := fun ⟨_, _⟩ ↦ Subtype.ext rfl, right_inv := fun _ ↦ rfl }
  let eEven : Fin (q + 1) ≃ {x : Fin p // Even x.1} :=
    { toFun := fun k ↦ ⟨⟨2 * k.1, by have := k.2; omega⟩, ⟨k.1, two_mul k.1⟩⟩
      invFun := fun x ↦ ⟨x.1.1 / 2, by rcases x.2 with ⟨r, hr⟩; have := x.1.2; omega⟩
      left_inv := fun k ↦ Fin.ext (by dsimp; omega), right_inv := fun x ↦ Subtype.ext (Fin.ext (by rcases x.2 with ⟨r, hr⟩; dsimp; omega)) }
  rw [Fintype.card_congr eFun, Fintype.card_fun, Fintype.card_fin, ← Fintype.card_congr eEven, Fintype.card_fin, show (p + 1) / 2 = q + 1 by omega]

theorem quiet_referee_C2_all_ones (p : ℕ) [Fact p.Prime] (hp_odd : Odd p)
    {R : Type*} [CommRing R] (ζ : Rˣ) (π : R →+* ZMod p) (hπ : π (ζ : R) = -1) (n : ℕ) :
    ∀ m, 1 ≤ m → m ≤ p ^ (n + 1) → π (bensonSpecies p ζ n (fun _ : Fin (n + 1) ↦ ⟨1, (Fact.out : p.Prime).one_lt⟩) m) = sdimNat p m :=
  (quiet_species_digit_rule p hp_odd ζ π hπ n _).mpr ⟨odd_one, fun _ _ ↦ Or.inr odd_one⟩

theorem mirror_all_p_sub_one (p : ℕ) [Fact p.Prime] (hp_odd : Odd p)
    {R : Type*} [CommRing R] (ζ : Rˣ) (π : R →+* ZMod p) (hπ : π (ζ : R) = -1) (n : ℕ) :
    ∀ m, 1 ≤ m → m ≤ p ^ (n + 1) →
      π (bensonSpecies p ζ n (fun _ : Fin (n + 1) ↦ ⟨p - 1, Nat.sub_lt (Fact.out : p.Prime).pos zero_lt_one⟩) m) = (m : ZMod p) :=
  (mirror_species_digit_rule p hp_odd ζ π hπ n _).mpr fun _ ↦ by rcases hp_odd with ⟨q, hq⟩; exact ⟨q, by omega⟩

theorem quiet_referee_C4_quiet_survival {K M R : Type*} [Field K] [AddCommGroup M] [Module K M]
    [FiniteDimensional K M] [CommRing R] (p : ℕ) [Fact p.Prime] [CharP K p] (hp_odd : Odd p)
    (π : R →+* ZMod p) {f : Module.End K M} (hf : IsUnipotent f)
    (hsdim : ∀ r ≤ finrank K M, sdim p (extMap r f) = (-1 : ZMod p) ^ r * ((finrank K M).choose r : ZMod p))
    (a : ℕ → R) (hquiet : ∀ r ≤ finrank K M, π (a r) = sdim p (extMap r f)) :
    π (∑ r ∈ Finset.range (finrank K M + 1), (-1 : R) ^ r * a r) = (2 : ZMod p) ^ finrank K M ∧
      (∑ r ∈ Finset.range (finrank K M + 1), (-1 : R) ^ r * a r) ≠ 0 := by
  have hpi : π (∑ r ∈ Finset.range (finrank K M + 1), (-1 : R) ^ r * a r) = (2 : ZMod p) ^ finrank K M := by
    rw [map_sum, Finset.sum_congr rfl fun r hr ↦ by rw [map_mul, map_pow, map_neg, map_one, hquiet r (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr))],
      ← sdim_extEven_sub_extOdd p hf]
    exact (half_spin_sep_of_sdim_extMap p hp_odd hf hsdim).1
  exact ⟨hpi, fun h0 ↦ pow_ne_zero _ (two_ne_zero_zmod p hp_odd) (by rw [h0, map_zero] at hpi; exact hpi.symm)⟩

end QuietSpecies

/-! ### 3. `λ`-Superdimension Polynomial, `(WB_core)`, Level-2 Equivalence, and `(K_gen)` -/

section LambdaSdimAndWBCore

theorem choose_prime_pow_zmod (p : ℕ) [Fact p.Prime] (m j : ℕ) :
    ((m.choose (p ^ j) : ℕ) : ZMod p) = ((m / p ^ j % p : ℕ) : ZMod p) := by
  have hp : p.Prime := Fact.out
  induction j generalizing m with
  | zero => simp only [pow_zero, Nat.choose_one_right, Nat.div_one]; exact (ZMod.natCast_mod m p).symm
  | succ j ih =>
    have hluc := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := p) (n := m) (k := p ^ (j + 1))
    rw [Nat.mod_eq_zero_of_dvd (dvd_pow_self p (Nat.succ_ne_zero j)), Nat.choose_zero_right, one_mul,
      show p ^ (j + 1) / p = p ^ j by rw [pow_succ, Nat.mul_div_cancel _ hp.pos]] at hluc
    rw [(ZMod.natCast_eq_natCast_iff _ _ _).mpr hluc, ih (m / p), Nat.div_div_eq_div_mul, ← pow_succ']

theorem poly_mod_p_of_roots (p : ℕ) [Fact p.Prime] (hp_odd : Odd p)
    {ι : Type*} [Fintype ι] (z : ι → ZMod p) (hz : ∀ i, z i = 1 ∨ z i = -1) :
    let nPos := (Finset.univ.filter (fun i ↦ z i = 1)).card
    let nNeg := (Finset.univ.filter (fun i ↦ z i = -1)).card
    nPos + nNeg = Fintype.card ι ∧ (∏ i : ι, (1 + C (z i) * X : (ZMod p)[X])) = (1 + X) ^ nPos * (1 - X) ^ nNeg := by
  classical
  have h1ne : (1 : ZMod p) ≠ -1 := fun h ↦ two_ne_zero_zmod p hp_odd (by linear_combination h)
  let sP := Finset.univ.filter (fun i ↦ z i = 1); let sN := Finset.univ.filter (fun i ↦ z i = -1)
  have hdisj : Disjoint sP sN := Finset.disjoint_filter.mpr fun i _ h1 h2 ↦ h1ne (h1.symm.trans h2)
  have hunion : sP ∪ sN = Finset.univ := by ext i; simp [sP, sN, hz i]
  refine ⟨by rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ], ?_⟩
  conv_lhs => rw [← hunion]
  rw [Finset.prod_union hdisj,
    Finset.prod_congr rfl (g := fun _ ↦ (1 + X : (ZMod p)[X])) fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2, map_one, one_mul],
    Finset.prod_congr rfl (g := fun _ ↦ (1 - X : (ZMod p)[X])) fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2, map_neg, map_one, neg_one_mul, ← sub_eq_add_neg],
    Finset.prod_const, Finset.prod_const]

theorem even_nNeg_of_prod_eq_one (p : ℕ) [Fact p.Prime] (hp_odd : Odd p)
    {ι : Type*} [Fintype ι] (z : ι → ZMod p) (hz : ∀ i, z i = 1 ∨ z i = -1) (hprod : ∏ i : ι, z i = 1) :
    Even (Finset.univ.filter (fun i ↦ z i = -1)).card := by
  classical
  have h1ne : (1 : ZMod p) ≠ -1 := fun h ↦ two_ne_zero_zmod p hp_odd (by linear_combination h)
  let sP := Finset.univ.filter (fun i ↦ z i = 1); let sN := Finset.univ.filter (fun i ↦ z i = -1)
  have hdisj : Disjoint sP sN := Finset.disjoint_filter.mpr fun i _ h1 h2 ↦ h1ne (h1.symm.trans h2)
  have hunion : sP ∪ sN = Finset.univ := by ext i; simp [sP, sN, hz i]
  rw [← hunion, Finset.prod_union hdisj, Finset.prod_eq_one fun i hi ↦ (Finset.mem_filter.mp hi).2, one_mul,
    Finset.prod_congr rfl (g := fun _ ↦ (-1 : ZMod p)) fun i hi ↦ (Finset.mem_filter.mp hi).2, Finset.prod_const] at hprod
  by_contra hodd; rw [(Nat.not_even_iff_odd.mp hodd).neg_one_pow] at hprod; exact h1ne hprod.symm

theorem poly_mod_p_factorization (p : ℕ) [Fact p.Prime] (hp_odd : Odd p) {n₁ m₁ n₂ m₂ : ℕ}
    (h : (1 + X : (ZMod p)[X]) ^ n₁ * (1 - X) ^ m₁ = (1 + X : (ZMod p)[X]) ^ n₂ * (1 - X) ^ m₂) :
    n₁ = n₂ ∧ m₁ = m₂ := by
  have h2 := two_ne_zero_zmod p hp_odd
  have h1p : (1 + X : (ZMod p)[X]) ≠ 0 := fun h0 ↦ by have := congrArg (eval 0) h0; simp at this
  have h1m : (1 - X : (ZMod p)[X]) ≠ 0 := fun h0 ↦ by have := congrArg (eval 0) h0; simp at this
  have hn : ∀ a b, (1 + X : (ZMod p)[X]) ^ a * (1 - X) ^ m₁ = (1 + X : (ZMod p)[X]) ^ b * (1 - X) ^ m₂ → a = b := fun a ↦ by
    induction a with
    | zero => intro b hb; cases b with | zero => rfl | succ b =>
      have hv := congrArg (eval (-1 : ZMod p)) hb; simp [show (1 : ZMod p) - -1 = 2 by ring] at hv; exact absurd hv (pow_ne_zero m₁ h2)
    | succ a ih => intro b hb; cases b with
      | zero => have hv := congrArg (eval (-1 : ZMod p)) hb; simp [show (1 : ZMod p) - -1 = 2 by ring] at hv; exact absurd hv.symm (pow_ne_zero m₂ h2)
      | succ b => rw [pow_succ', pow_succ', mul_assoc, mul_assoc] at hb; exact congrArg Nat.succ (ih b (mul_left_cancel₀ h1p hb))
  obtain rfl := hn n₁ n₂ h
  have hm_poly : (1 - X : (ZMod p)[X]) ^ m₁ = (1 - X : (ZMod p)[X]) ^ m₂ := mul_left_cancel₀ (pow_ne_zero n₁ h1p) h
  have hm : ∀ a b, (1 - X : (ZMod p)[X]) ^ a = (1 - X : (ZMod p)[X]) ^ b → a = b := fun a ↦ by
    induction a with
    | zero => intro b hb; cases b with | zero => rfl | succ b => have hv := congrArg (eval (1 : ZMod p)) hb; simp at hv
    | succ a ih => intro b hb; cases b with
      | zero => have hv := congrArg (eval (1 : ZMod p)) hb; simp at hv
      | succ b => rw [pow_succ', pow_succ'] at hb; exact congrArg Nat.succ (ih b (mul_left_cancel₀ h1m hb))
  exact ⟨rfl, hm m₁ m₂ hm_poly⟩

theorem lambda_sdim_iff_wb_core (p : ℕ) [Fact p.Prime] (hp_odd : Odd p)
    {m nPos nNeg : ℕ} (hsum : nPos + nNeg = m) (heven : Even nNeg)
    (h1 : (((1 + X : (ZMod p)[X]) ^ nPos * (1 - X) ^ nNeg).coeff 1) = (-1 : ZMod p) ^ (m + 1) * (m : ZMod p)) :
    let ε : ZMod p := (-1 : ZMod p) ^ (m + 1)
    let P : (ZMod p)[X] := (1 + X) ^ nPos * (1 - X) ^ nNeg
    (((nPos : ℤ) - (nNeg : ℤ) = (-1 : ℤ) ^ (m + 1) * (m : ℤ)) ↔ P = (1 + C ε * X) ^ m) ∧
    (P = (1 + C ε * X) ^ m ↔ P.eval ε ≠ 0) ∧
    (P = (1 + C ε * X) ^ m ↔
      ∀ j : ℕ, 1 ≤ j → 2 * p ^ j ≤ m → P.coeff (p ^ j) = ε * ((m / p ^ j % p : ℕ) : ZMod p)) := by
  have hp : p.Prime := Fact.out; have h2 := two_ne_zero_zmod p hp_odd; dsimp only
  set ε : ZMod p := (-1 : ZMod p) ^ (m + 1); set P : (ZMod p)[X] := (1 + X) ^ nPos * (1 - X) ^ nNeg
  have hε2 : ε * ε = 1 := by dsimp [ε]; rw [← pow_add, ← two_mul, pow_mul]; norm_num
  have hε0 : ε ≠ 0 := fun h ↦ zero_ne_one (by rwa [h, zero_mul] at hε2)
  have hεpow : ∀ j, ε ^ (p ^ j) = ε := fun j ↦ by rcases hp_odd.pow (n := j) with ⟨r, hr⟩; rw [hr, pow_succ, pow_mul, sq, hε2, one_pow, one_mul]
  have h12 : ((nPos : ℤ) - (nNeg : ℤ) = (-1 : ℤ) ^ (m + 1) * (m : ℤ)) → P = (1 + C ε * X) ^ m := fun hZ ↦ by
    by_cases hm : Even m
    · have hZ' : (-1 : ℤ) ^ (m + 1) = -1 := by rw [pow_succ, hm.neg_one_pow]; norm_num
      have hε' : ε = -1 := by dsimp [ε]; rw [pow_succ, hm.neg_one_pow]; norm_num
      rw [hZ', neg_one_mul] at hZ; simp only [P, show nPos = 0 by omega, show nNeg = m by omega, pow_zero, one_mul, hε', map_neg, map_one, neg_one_mul, sub_eq_add_neg]
    · have ho := Nat.not_even_iff_odd.mp hm
      have hZ' : (-1 : ℤ) ^ (m + 1) = 1 := by rw [pow_succ, ho.neg_one_pow]; norm_num
      have hε' : ε = 1 := by dsimp [ε]; rw [pow_succ, ho.neg_one_pow]; norm_num
      rw [hZ', one_mul] at hZ; simp only [P, show nNeg = 0 by omega, show nPos = m by omega, pow_zero, mul_one, hε', map_one, one_mul]
  have h23 : P = (1 + C ε * X) ^ m → P.eval ε ≠ 0 := fun hP ↦ by
    rw [hP, eval_pow, eval_add, eval_one, eval_mul, eval_C, eval_X, hε2, show (1 : ZMod p) + 1 = 2 by norm_num]; exact pow_ne_zero m h2
  have h31 : P.eval ε ≠ 0 → (nPos : ℤ) - (nNeg : ℤ) = (-1 : ℤ) ^ (m + 1) * (m : ℤ) := fun hne ↦ by
    by_cases hm : Even m
    · have hε' : ε = -1 := by dsimp [ε]; rw [pow_succ, hm.neg_one_pow]; norm_num
      have hn0 : nPos = 0 := by_contra fun hpos ↦ hne (by simp [P, hε', zero_pow hpos])
      rw [show (-1 : ℤ) ^ (m + 1) = -1 by rw [pow_succ, hm.neg_one_pow]; norm_num]; omega
    · have ho := Nat.not_even_iff_odd.mp hm
      have hε' : ε = 1 := by dsimp [ε]; rw [pow_succ, ho.neg_one_pow]; norm_num
      have hn0 : nNeg = 0 := by_contra fun hpos ↦ hne (by simp [P, hε', zero_pow hpos])
      rw [show (-1 : ℤ) ^ (m + 1) = 1 by rw [pow_succ, ho.neg_one_pow]; norm_num]; omega
  have h24 : P = (1 + C ε * X) ^ m → ∀ j, 1 ≤ j → 2 * p ^ j ≤ m → P.coeff (p ^ j) = ε * ((m / p ^ j % p : ℕ) : ZMod p) :=
    fun hP j _ _ ↦ by rw [hP, coeff_one_add_C_mul_X_pow, choose_prime_pow_zmod, hεpow]
  have h41 : (∀ j, 1 ≤ j → 2 * p ^ j ≤ m → P.coeff (p ^ j) = ε * ((m / p ^ j % p : ℕ) : ZMod p)) →
      (nPos : ℤ) - (nNeg : ℤ) = (-1 : ℤ) ^ (m + 1) * (m : ℤ) := fun hwb ↦ by
    let ν : ℕ := if Even m then nPos else nNeg
    have hνle : ν ≤ m := by dsimp [ν]; split_ifs <;> omega
    have hνev : Even ν := by dsimp [ν]; split_ifs with hm <;> [(rcases hm with ⟨r, _⟩; rcases heven with ⟨s, _⟩; exact ⟨r - s, by omega⟩); exact heven]
    have hPf : P = (1 + C ε * X) ^ (m - ν) * (1 - C ε * X) ^ ν := by
      dsimp [ν, P]; by_cases hm : Even m
      · have hε' : ε = -1 := by dsimp [ε]; rw [pow_succ, hm.neg_one_pow]; norm_num
        simp only [hm, ↓reduceIte, hε', map_neg, map_one, neg_one_mul, show m - nPos = nNeg by omega, sub_neg_eq_add, sub_eq_add_neg, mul_comm]
      · have hε' : ε = 1 := by dsimp [ε]; rw [pow_succ, (Nat.not_even_iff_odd.mp hm).neg_one_pow]; norm_num
        simp only [hm, ↓reduceIte, hε', map_one, one_mul, show m - nNeg = nPos by omega]
    have hν0 : ν = 0 := by
      by_contra hνne; obtain ⟨k, ν', hνeq, hnd⟩ := exists_prime_pow_mul_not_dvd p hp ν (Nat.pos_of_ne_zero hνne)
      have hν'ev : Even ν' := by_contra fun ho ↦ Nat.not_even_iff_odd.mpr (hνeq ▸ hp_odd.pow.mul (Nat.not_even_iff_odd.mp ho)) hνev
      have hν'2 : 2 ≤ ν' := by rcases hν'ev with ⟨s, hs⟩; have : ν' ≠ 0 := fun h0 ↦ hνne (by simp [hνeq, h0]); omega
      have hPk : P.coeff (p ^ k) = ε * ((m / p ^ k % p : ℕ) : ZMod p) := by
        cases k with | zero => simpa [ZMod.natCast_mod] using h1 | succ k => exact hwb (k + 1) (Nat.succ_pos _) (by nlinarith)
      have hpid : (1 + C ε * X) ^ ν * P = (1 - C ε * X) ^ ν * (1 + C ε * X) ^ m := by
        rw [hPf, ← mul_assoc, ← pow_add, Nat.add_sub_cancel' hνle, mul_comm]
      have hfp : (1 + C ε * X : (ZMod p)[X]) ^ ν = (1 + C ε * X ^ (p ^ k)) ^ ν' := by
        rw [hνeq, pow_mul, add_pow_char_pow, one_pow, mul_pow, ← C_pow, hεpow]
      have hfn : (1 - C ε * X : (ZMod p)[X]) ^ ν = (1 + C (-ε) * X ^ (p ^ k)) ^ ν' := by
        rw [hνeq, pow_mul, sub_eq_add_neg, add_pow_char_pow, one_pow, show -(C ε * X) = C (-ε) * X by simp, mul_pow, ← C_pow,
          neg_pow, (hp_odd.pow (n := k)).neg_one_pow, hεpow, neg_one_mul]
      have hceq := congrArg (fun f : (ZMod p)[X] ↦ f.coeff (p ^ k)) hpid
      rw [hfp, hfn, coeff_mul_one_add_X_pow_q ε (Nat.one_le_pow k p hp.pos) ν' P (by rw [coeff_zero_eq_eval_zero]; simp [P]),
        coeff_mul_one_add_X_pow_q (-ε) (Nat.one_le_pow k p hp.pos) ν' _ (by rw [coeff_zero_eq_eval_zero]; simp),
        coeff_one_add_C_mul_X_pow, choose_prime_pow_zmod, hεpow, hPk] at hceq
      exact mul_ne_zero (mul_ne_zero h2 (fun h0 ↦ hnd ((ZMod.natCast_eq_zero_iff ν' p).mp h0))) hε0 (by linear_combination hceq)
    dsimp [ν] at hν0; by_cases hm : Even m
    · simp only [hm, ↓reduceIte] at hν0; rw [show (-1 : ℤ) ^ (m + 1) = -1 by rw [pow_succ, hm.neg_one_pow]; norm_num]; omega
    · simp only [hm, ↓reduceIte] at hν0; rw [show (-1 : ℤ) ^ (m + 1) = 1 by rw [pow_succ, (Nat.not_even_iff_odd.mp hm).neg_one_pow]; norm_num]; omega
  exact ⟨⟨h12, fun hP ↦ h31 (h23 hP)⟩, ⟨h23, fun hne ↦ h12 (h31 hne)⟩, ⟨h24, fun hwb ↦ h12 (h41 hwb)⟩⟩

theorem lambda_sdim_of_lt_two_mul (p : ℕ) [Fact p.Prime] (hp_odd : Odd p)
    {m nPos nNeg : ℕ} (hsum : nPos + nNeg = m) (heven : Even nNeg) (hlt : m < 2 * p)
    (h1 : (((1 + X : (ZMod p)[X]) ^ nPos * (1 - X) ^ nNeg).coeff 1) = (-1 : ZMod p) ^ (m + 1) * (m : ZMod p)) :
    ((1 + X : (ZMod p)[X]) ^ nPos * (1 - X) ^ nNeg) = (1 + C ((-1 : ZMod p) ^ (m + 1)) * X) ^ m :=
  (lambda_sdim_iff_wb_core p hp_odd hsum heven h1).2.2.mpr fun j hj hle ↦ by
    have := le_self_pow₀ (Fact.out : p.Prime).one_le (by omega : j ≠ 0); omega

theorem sdim_extMap_of_hasParity {K M : Type*} [Field K] [AddCommGroup M] [Module K M] [FiniteDimensional K M]
    (p : ℕ) [Fact p.Prime] [CharP K p] {f : Module.End K M} (hf : IsUnipotent f) (r : ℕ)
    (hpar : HasParity p (extMap r f) ((r + 1 : ℕ) : ZMod 2)) :
    sdim p (extMap r f) = (-1 : ZMod p) ^ r * ((finrank K M).choose r : ZMod p) := by
  rw [sdim_of_hasParity p (isUnipotent_extMap hf r) hpar, exteriorPower.finrank_eq]; congr 1
  by_cases h : Even r
  · rw [if_neg (by rw [Nat.cast_add, zmod2_cast_even h, zero_add]; decide), h.neg_one_pow]
  · have ho := Nat.not_even_iff_odd.mp h
    rw [if_pos (by rw [Nat.cast_add, zmod2_cast_odd ho, Nat.cast_one, zmod2_add_self]), ho.neg_one_pow]

theorem sdim_extMap_of_hasParity_odd {K M : Type*} [Field K] [AddCommGroup M] [Module K M] [FiniteDimensional K M]
    (p : ℕ) [Fact p.Prime] [CharP K p] {f : Module.End K M} (hf : IsUnipotent f) (r : ℕ)
    (hpar : HasParity p (extMap r f) 1) : sdim p (extMap r f) = ((finrank K M).choose r : ZMod p) := by
  rw [sdim_of_hasParity p (isUnipotent_extMap hf r) hpar, exteriorPower.finrank_eq]; simp

theorem wb_core_of_hasParity {K M : Type*} [Field K] [AddCommGroup M] [Module K M] [FiniteDimensional K M]
    (p : ℕ) [Fact p.Prime] [CharP K p] (hp_odd : Odd p) {f : Module.End K M} (hf : IsUnipotent f) (j : ℕ)
    (hpar : HasParity p (extMap (p ^ j) f) ((p ^ j + 1 : ℕ) : ZMod 2)) :
    sdim p (extMap (p ^ j) f) = -(((finrank K M / p ^ j % p : ℕ) : ZMod p)) := by
  rw [sdim_extMap_of_hasParity p hf (p ^ j) hpar, choose_prime_pow_zmod, (hp_odd.pow (n := j)).neg_one_pow, neg_one_mul]

theorem parity_note_sec7_level2_equiv (p : ℕ) [Fact p.Prime] (hp_odd : Odd p)
    {m e₁ e₂ : ℕ} (hm : m ≤ p ^ 2) (he₁ : e₁ ≤ m) (he₂ : e₂ ≤ p ^ 2 - m)
    (hd₁ : p ∣ e₁) (hd₂ : p ∣ e₂) (hsum : e₁ + e₂ ≤ p ^ 2 - p) :
    let ε : ZMod p := (-1 : ZMod p) ^ (m + 1)
    let lamBar : (ZMod p)[X] := (1 + C ε * X) ^ (m - e₁) * (1 - C ε * X) ^ e₁
    let sigBar : (ZMod p)[X] := (1 - C ε * X) ^ (p ^ 2 - m - e₂) * (1 + C ε * X) ^ e₂
    (sigBar * lamBar.comp (-X)).coeff p = 2 * ε * (((e₁ + e₂) / p : ℕ) : ZMod p) ∧
    ((sigBar * lamBar.comp (-X)).coeff p = 0 ↔ e₁ = 0 ∧ e₂ = 0) := by
  intro ε lamBar sigBar; have hp : p.Prime := Fact.out
  let K : ℕ := (e₁ + e₂) / p; have hKmul : e₁ + e₂ = p * K := (Nat.mul_div_cancel' (dvd_add hd₁ hd₂)).symm
  have hKlt : K < p := Nat.lt_of_le_of_lt (Nat.le_of_mul_le_mul_left
    (by have : p * (p - 1) = p ^ 2 - p := by rw [Nat.mul_sub_left_distrib, mul_one, sq]; omega) hp.pos) (Nat.sub_lt hp.pos one_pos)
  have hεp : ε ^ p = ε := by dsimp [ε]; rw [← pow_mul, mul_comm, pow_mul, hp_odd.neg_one_pow]
  have hprod : sigBar * lamBar.comp (-X) = ((1 - C ε * X) ^ (p - K) * (1 + C ε * X) ^ K).comp (X ^ p) := by
    have h1 : lamBar.comp (-X) = (1 - C ε * X) ^ (m - e₁) * (1 + C ε * X) ^ e₁ := by simp only [lamBar, mul_comp, pow_comp, add_comp, sub_comp, one_comp, C_comp, X_comp]; ring
    have h2 : sigBar * lamBar.comp (-X) = (1 - C ε * X) ^ (p * (p - K)) * (1 + C ε * X) ^ (p * K) := by
      rw [h1, show p * (p - K) = (p ^ 2 - m - e₂) + (m - e₁) by rw [Nat.mul_sub_left_distrib, ← sq, ← hKmul]; omega,
        show p * K = e₂ + e₁ by rw [← hKmul, add_comm]]; dsimp [sigBar]; rw [pow_add, pow_add]; ring
    rw [h2, pow_mul, pow_mul, sub_pow_char, add_pow_char, one_pow, mul_pow, ← C_pow, hεp]
    simp only [mul_comp, pow_comp, add_comp, sub_comp, one_comp, C_comp, X_comp]
  have hcp : ∀ q : (ZMod p)[X], (q.comp (X ^ p)).coeff p = q.coeff 1 := fun q ↦ by
    rw [comp_eq_sum_left, sum_def, finsetSum_coeff]
    have ht : ∀ i, (C (q.coeff i) * (X ^ p) ^ i).coeff p = if i = 1 then q.coeff 1 else 0 := fun i ↦ by
      rw [← pow_mul, coeff_C_mul_X_pow]; by_cases hi : i = 1 <;> [(subst hi; simp); simp [hi, show p ≠ p * i by nlinarith [hp.pos]]]
    simp_rw [ht]; by_cases h0 : q.coeff 1 = 0 <;> [(rw [h0]; exact Finset.sum_eq_zero fun i _ ↦ by split_ifs <;> rfl);
      rw [Finset.sum_ite_eq', if_pos (mem_support_iff.mpr h0)]]
  have hc1 : ((1 - C ε * X) ^ (p - K) * (1 + C ε * X) ^ K).coeff 1 = 2 * ε * (K : ZMod p) := by
    rw [coeff_mul, Finset.Nat.sum_antidiagonal_succ]; simp only [Finset.Nat.sum_antidiagonal_zero, Nat.zero_add]
    rw [show (1 - C ε * X : (ZMod p)[X]) = 1 + C (-ε) * X by simp [sub_eq_add_neg],
      coeff_one_add_C_mul_X_pow, coeff_one_add_C_mul_X_pow, coeff_one_add_C_mul_X_pow, coeff_one_add_C_mul_X_pow]
    simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, one_mul, pow_one, Nat.choose_one_right, Nat.cast_sub hKlt.le, ZMod.natCast_self]; ring
  have hcoeffp : (sigBar * lamBar.comp (-X)).coeff p = 2 * ε * (K : ZMod p) := by rw [hprod, hcp, hc1]
  refine ⟨hcoeffp, ?_⟩; rw [hcoeffp]
  have hεne : ε ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
  exact ⟨fun h0 ↦ by
    have hK0 : K = 0 := Nat.eq_zero_of_dvd_of_lt ((ZMod.natCast_eq_zero_iff K p).mp ((mul_eq_zero.mp h0).resolve_left (mul_ne_zero (two_ne_zero_zmod p hp_odd) hεne))) hKlt
    rw [hK0, mul_zero] at hKmul; exact ⟨by omega, by omega⟩,
    fun ⟨rfl, rfl⟩ ↦ by simp [K]⟩

@[expose] noncomputable def wrongParityMass {K M : Type*} [Field K] [AddCommGroup M] [Module K M]
    [FiniteDimensional K M] (p : ℕ) (u : Module.End K M) (ε : ZMod 2) : ℕ :=
  ∑ c ∈ (Finset.Icc 1 (finrank K M)).filter (fun c ↦ ¬ p ∣ c ∧ (c : ZMod 2) ≠ ε), blockCount u c * c

theorem sdim_eq_sub_two_mul_wrongParityMass {K M : Type*} [Field K] [AddCommGroup M] [Module K M]
    [FiniteDimensional K M] (p : ℕ) [Fact p.Prime] {u : Module.End K M} (hu : IsUnipotent u) (ε : ZMod 2) :
    let s : ZMod p := if ε = 0 then -1 else 1
    sdim p u = s * ((finrank K M : ZMod p) - 2 * (wrongParityMass p u ε : ZMod p)) := by
  dsimp only; set s : ZMod p := if ε = 0 then -1 else 1
  rw [sdim, wrongParityMass, finrank_eq_sum_blockCount_of_isUnipotent hu, Nat.cast_sum, Nat.cast_sum,
    Finset.sum_filter, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  by_cases hdvd : p ∣ c
  · simp [hdvd, (ZMod.natCast_eq_zero_iff c p).mpr hdvd]
  · have hsign : (-1 : ZMod p) ^ (c + 1) = if (c : ZMod 2) = ε then s else -s := by
      dsimp only [s]; by_cases hce : Even c
      · rw [zmod2_cast_even hce, pow_succ, hce.neg_one_pow]; fin_cases ε <;> norm_num
      · rw [zmod2_cast_odd (Nat.not_even_iff_odd.mp hce), pow_succ, (Nat.not_even_iff_odd.mp hce).neg_one_pow]; fin_cases ε <;> norm_num
    by_cases hpar : (c : ZMod 2) = ε <;> simp [hdvd, hpar, hsign] <;> ring

theorem kgen_phi_dossier_sec2_ii {K : Type*} [Field K] (p : ℕ) [Fact p.Prime] [CharP K p]
    (hp_odd : Odd p) (m r : ℕ) :
    sdim p (extMap r (jordanBlock K m)) = (-1 : ZMod p) ^ (r * (m - 1)) * (m.choose r : ZMod p) ↔
    p ∣ wrongParityMass p (extMap r (jordanBlock K m)) ((r * (m - 1) + 1 : ℕ) : ZMod 2) := by
  have hid := sdim_eq_sub_two_mul_wrongParityMass p (isUnipotent_extMap (isUnipotent_jordanBlock K m) r) ((r * (m - 1) + 1 : ℕ) : ZMod 2)
  dsimp only at hid; rw [exteriorPower.finrank_eq, finrank_fin_fun] at hid
  have hsign : (if ((r * (m - 1) + 1 : ℕ) : ZMod 2) = 0 then (-1 : ZMod p) else 1) = (-1 : ZMod p) ^ (r * (m - 1)) := by
    by_cases h : Even (r * (m - 1))
    · rw [if_neg (by rw [Nat.cast_add, zmod2_cast_even h, zero_add]; decide), h.neg_one_pow]
    · have ho := Nat.not_even_iff_odd.mp h
      rw [if_pos (by rw [Nat.cast_add, zmod2_cast_odd ho, Nat.cast_one, zmod2_add_self]), ho.neg_one_pow]
  rw [hsign] at hid; rw [hid]
  have hsne : (-1 : ZMod p) ^ (r * (m - 1)) ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
  exact ⟨fun hEq ↦ (ZMod.natCast_eq_zero_iff _ p).mp (mul_left_cancel₀ (two_ne_zero_zmod p hp_odd) (by linear_combination -(mul_left_cancel₀ hsne hEq))),
    fun hdvd ↦ by rw [(ZMod.natCast_eq_zero_iff _ p).mpr hdvd, mul_zero, sub_zero]⟩

theorem kgen_phi_dossier_sec2_iii_phi (p : ℕ) [Fact p.Prime] (hp_odd : Odd p) (q : ℕ)
    (Φ : ℕ → ℤ) (hΦ0 : Φ 0 = 0) (hΦ1 : Φ 1 = 1) :
    (∀ m, 1 ≤ m → m ≤ q → Φ m = (-1 : ℤ) ^ (m + 1) * (m : ℤ)) ↔
    (∀ i k r, 1 ≤ k → k < p → 1 ≤ r → r ≤ p ^ i → k * p ^ i + r ≤ q →
      Φ (k * p ^ i + r) - Φ (k * p ^ i - r) = 2 * (-1 : ℤ) ^ k * Φ r) := by
  have hsmul : ∀ k i, (-1 : ℤ) ^ (k * p ^ i) = (-1 : ℤ) ^ k := fun k i ↦ by rw [mul_comm, pow_mul, (hp_odd.pow (n := i)).neg_one_pow]
  have hssub : ∀ k i r, r ≤ k * p ^ i → (-1 : ℤ) ^ (k * p ^ i - r + 1) = (-1 : ℤ) ^ (k * p ^ i + r + 1) := fun k i r hle ↦ by
    conv_rhs => rw [show k * p ^ i + r + 1 = (k * p ^ i - r + 1) + 2 * r by omega, pow_add, pow_mul]; norm_num
  have hseq : ∀ k i r, (-1 : ℤ) ^ (k * p ^ i + r + 1) = (-1 : ℤ) ^ k * (-1 : ℤ) ^ (r + 1) := fun k i r ↦ by rw [add_assoc, pow_add, hsmul]
  constructor
  · intro hΦ i k r hk1 _ hr1 hrle hqle
    have hrkpi : r ≤ k * p ^ i := le_trans hrle (Nat.le_mul_of_pos_left _ hk1)
    have h2 : Φ (k * p ^ i - r) = (-1 : ℤ) ^ (k * p ^ i - r + 1) * ((k * p ^ i - r : ℕ) : ℤ) := by
      by_cases h0 : k * p ^ i - r = 0 <;> [simp [h0, hΦ0]; exact hΦ _ (by omega) (by omega)]
    rw [hΦ _ (by omega) hqle, h2, hΦ r hr1 (by omega), hssub k i r hrkpi, hseq, Nat.cast_sub hrkpi]; push_cast; ring
  · intro hrec m; induction m using Nat.strong_induction_on with | _ m ih =>
    intro hm1 hmq; by_cases hm1' : m = 1; · subst hm1'; simpa using hΦ1
    obtain ⟨i, k, r, hk1, hkp, hr1, hrle, hEq⟩ := exists_k_i_r_decomp p (Fact.out : p.Prime).two_le (m := m) (by omega)
    have hrkpi : r ≤ k * p ^ i := le_trans hrle (Nat.le_mul_of_pos_left _ hk1)
    have hstep := hrec i k r hk1 hkp hr1 hrle (by omega); rw [hEq] at hstep
    have h2 : Φ (k * p ^ i - r) = (-1 : ℤ) ^ (k * p ^ i - r + 1) * ((k * p ^ i - r : ℕ) : ℤ) := by
      by_cases h0 : k * p ^ i - r = 0 <;> [simp [h0, hΦ0]; exact ih _ (by omega) (by omega) (by omega)]
    rw [ih r (by omega) hr1 (by omega), h2, hssub k i r hrkpi, hseq, Nat.cast_sub hrkpi] at hstep
    rw [eq_add_of_sub_eq hstep, ← hEq, hseq]; push_cast; ring

theorem kgen_phi_dossier_sec2_iii_sdim (p : ℕ) [Fact p.Prime] (hp_odd : Odd p) (q : ℕ)
    (P : ℕ → (ZMod p)[X]) (hP0 : P 0 = 1) (hP1 : P 1 = 1 + X) :
    (∀ m, 1 ≤ m → m ≤ q → P m = (1 + C ((-1 : ZMod p) ^ (m + 1)) * X) ^ m) ↔
    (∀ i k r, 1 ≤ k → k < p → 1 ≤ r → r ≤ p ^ i → k * p ^ i + r ≤ q →
      P (k * p ^ i + r) = P (k * p ^ i - r) * (P r).comp (C ((-1 : ZMod p) ^ k) * X) ^ 2) := by
  have hsmul : ∀ k i, (-1 : ZMod p) ^ (k * p ^ i) = (-1 : ZMod p) ^ k := fun k i ↦ by rw [mul_comm, pow_mul, (hp_odd.pow (n := i)).neg_one_pow]
  have hssub : ∀ k i r, r ≤ k * p ^ i → (-1 : ZMod p) ^ (k * p ^ i - r + 1) = (-1 : ZMod p) ^ (k * p ^ i + r + 1) := fun k i r hle ↦ by
    conv_rhs => rw [show k * p ^ i + r + 1 = (k * p ^ i - r + 1) + 2 * r by omega, pow_add, pow_mul]; norm_num
  have hseq : ∀ k i r, (-1 : ZMod p) ^ (k * p ^ i + r + 1) = (-1 : ZMod p) ^ (k + r + 1) := fun k i r ↦ by rw [add_assoc, pow_add, hsmul, ← pow_add, add_assoc]
  have hcl : ∀ k r, ((1 + C ((-1 : ZMod p) ^ (r + 1)) * X) ^ r).comp (C ((-1 : ZMod p) ^ k) * X) =
      (1 + C ((-1 : ZMod p) ^ (k + r + 1)) * X) ^ r := fun k r ↦ by
    rw [pow_comp, add_comp, one_comp, mul_comp, C_comp, X_comp, ← mul_assoc, ← C_mul, ← pow_add, add_comm (r + 1) k, add_assoc]
  constructor
  · intro hP i k r hk1 _ hr1 hrle hqle
    have hrkpi : r ≤ k * p ^ i := le_trans hrle (Nat.le_mul_of_pos_left _ hk1)
    have h2 : P (k * p ^ i - r) = (1 + C ((-1 : ZMod p) ^ (k * p ^ i - r + 1)) * X) ^ (k * p ^ i - r) := by
      by_cases h0 : k * p ^ i - r = 0 <;> [simp [h0, hP0]; exact hP _ (by omega) (by omega)]
    rw [hP _ (by omega) hqle, h2, hP r hr1 (by omega), hssub k i r hrkpi, hcl, ← pow_mul, hseq, ← pow_add]; congr 1; omega
  · intro hrec m; induction m using Nat.strong_induction_on with | _ m ih =>
    intro hm1 hmq; by_cases hm1' : m = 1; · subst hm1'; rw [hP1]; norm_num
    obtain ⟨i, k, r, hk1, hkp, hr1, hrle, hEq⟩ := exists_k_i_r_decomp p (Fact.out : p.Prime).two_le (m := m) (by omega)
    have hrkpi : r ≤ k * p ^ i := le_trans hrle (Nat.le_mul_of_pos_left _ hk1)
    have hstep := hrec i k r hk1 hkp hr1 hrle (by omega); rw [hEq] at hstep
    have h2 : P (k * p ^ i - r) = (1 + C ((-1 : ZMod p) ^ (k * p ^ i - r + 1)) * X) ^ (k * p ^ i - r) := by
      by_cases h0 : k * p ^ i - r = 0 <;> [simp [h0, hP0]; exact ih _ (by omega) (by omega) (by omega)]
    rw [hstep, ih r (by omega) hr1 (by omega), h2, hssub k i r hrkpi, hcl, ← pow_mul, hseq, ← pow_add, ← hEq, hseq]; congr 1; omega

end LambdaSdimAndWBCore

end

end OddPJordan
