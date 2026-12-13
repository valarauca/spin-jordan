/-
Copyright (c) 2026 Spin-Jordan Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Algebra.Order.Antidiag.Finsupp
import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.RingTheory.Binomial
import Mathlib.Tactic.LinearCombination

/-!
# Signed Lucas Congruences and Binomial Commutation Identities

Extends `Mathlib.Data.Nat.Choose.Lucas` and `Mathlib.RingTheory.Binomial` with:
* Signed Lucas congruences for `Ring.choose (z * p) r` over `[Ring R] [Fact p.Prime] [CharP R p]`.
* The absorption identity `(k + 1) * Ring.choose (x + 1) (k + 1) = (x + 1) * Ring.choose x k`.
* The Kostant binomial commutation identity `Ring.choose_comm_int`.
-/

namespace Ring

section SignedLucas

variable {R : Type*} [Ring R]

private theorem zcast_negOnePow_mul_prime {p : ℕ} [Fact p.Prime] [CharP R p] (k : ℕ) :
    ((((k * p : ℕ) : ℤ).negOnePow : ℤ) : R) = (((k : ℤ).negOnePow : ℤ) : R) := by
  have hcast (n : ℕ) : (((n : ℤ).negOnePow : ℤ) : R) = (-1 : R) ^ n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_add, Nat.cast_one, Int.negOnePow_succ, Units.val_neg, Int.cast_neg, ih,
        pow_succ, mul_neg_one]
  rw [hcast, hcast, pow_mul']
  congr 1
  by_cases hp2 : p = 2
  · subst hp2
    have h2 : (1 : R) + 1 = 0 := by
      rw [one_add_one_eq_two]
      exact_mod_cast CharP.cast_eq_zero R 2
    exact neg_one_sq.trans (eq_neg_of_add_eq_zero_left h2)
  · exact ((Fact.out : p.Prime).odd_of_ne_two hp2).neg_one_pow

/-- Unified signed Lucas formula for `Ring.choose (z * p) r` over `[Ring R] [CharP R p]`. -/
theorem zcast_choose_mul_prime_eq {p : ℕ} [Fact p.Prime] [CharP R p] (z : ℤ) (r : ℕ) :
    ((Ring.choose (z * (p : ℤ)) r : ℤ) : R) =
      if p ∣ r then ((Ring.choose z (r / p) : ℤ) : R) else 0 := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hmodEq {a b : ℕ} (h : a ≡ b [MOD p]) : (a : R) = (b : R) := by
    have hcast (n : ℕ) : (n : R) = ((n % p : ℕ) : R) := by
      conv_lhs => rw [← Nat.div_add_mod n p]
      simp
    rw [hcast a, hcast b, h]
  cases z with
  | ofNat n =>
    simp only [Int.ofNat_eq_natCast]
    rw [show (n : ℤ) * (p : ℤ) = ((n * p : ℕ) : ℤ) from (Nat.cast_mul n p).symm,
      Ring.choose_natCast, Int.cast_natCast]
    have hmod := Choose.choose_modEq_choose_mod_mul_choose_div_nat (n := n * p) (k := r) (p := p)
    rw [Nat.mul_mod_left, Nat.mul_div_cancel _ hp] at hmod
    rw [hmodEq hmod]
    split_ifs with hd
    · simp [Nat.dvd_iff_mod_eq_zero.mp hd, Ring.choose_natCast]
    · simp [Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero (mt Nat.dvd_of_mod_eq_zero hd))]
  | negSucc m =>
    cases r with
    | zero => simp
    | succ r' =>
      have hneg : Int.negSucc m * (p : ℤ) = -(((m + 1) * p : ℕ) : ℤ) := by
        rw [Int.negSucc_eq, neg_mul]
        push_cast
        ring
      rw [hneg, Ring.choose_neg,
        show (((m + 1) * p : ℕ) : ℤ) + ((r' + 1 : ℕ) : ℤ) - 1 =
          (((m + 1) * p + r' : ℕ) : ℤ) by omega,
        Ring.choose_natCast, Units.smul_def, smul_eq_mul, Int.cast_mul, Int.cast_natCast,
        hmodEq (Choose.choose_modEq_choose_mod_mul_choose_div_nat
          (n := (m + 1) * p + r') (k := r' + 1) (p := p)),
        mul_comm (m + 1) p, Nat.mul_add_mod, Nat.mul_add_div hp]
      split_ifs with hd
      · obtain ⟨k, hk⟩ := hd
        have hkpos : 1 ≤ k := Nat.pos_of_ne_zero fun h => by simp [h] at hk
        have hr' : r' = p * (k - 1) + (p - 1) := by
          have : 1 ≤ p := hp
          zify [this, hkpos]
          have : (r' : ℤ) + 1 = (p : ℤ) * (k : ℤ) := by exact_mod_cast hk
          linarith
        have hdiv : r' / p = k - 1 := by
          rw [hr', Nat.mul_add_div hp, Nat.div_eq_of_lt (by omega), add_zero]
        have hrem : r' % p = p - 1 := by rw [hr', Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
        rw [hdiv, hrem, hk, Nat.mul_mod_right, Nat.mul_div_cancel_left _ hp, Nat.choose_zero_right,
          one_mul, show m + 1 + (k - 1) = m + k by omega, mul_comm p k,
          zcast_negOnePow_mul_prime (R := R) (p := p) k,
          show Int.negSucc m = -((m + 1 : ℕ) : ℤ) by omega, Ring.choose_neg,
          show ((m + 1 : ℕ) : ℤ) + (k : ℤ) - 1 = ((m + k : ℕ) : ℤ) by omega,
          Ring.choose_natCast, Units.smul_def, smul_eq_mul, Int.cast_mul, Int.cast_natCast]
      · have hlt : r' % p < (r' + 1) % p := by
          have hnz : (r' + 1) % p ≠ 0 := mt Nat.dvd_of_mod_eq_zero hd
          have h1 : (r' + 1) % p = (r' % p + 1) % p := by
            rw [Nat.add_mod, Nat.mod_eq_of_lt (Fact.out : p.Prime).one_lt]
          have h2 : r' % p < p := Nat.mod_lt r' hp
          by_cases heq : r' % p + 1 = p
          · exact (hnz (by rw [h1, heq, Nat.mod_self])).elim
          · rw [h1, Nat.mod_eq_of_lt (a := r' % p + 1) (by omega)]
            exact Nat.lt_succ_self _
        rw [Nat.choose_eq_zero_of_lt hlt, zero_mul, Nat.cast_zero, mul_zero]

/-- Signed Lucas congruence `Ring.choose (z * p) (k * p) = Ring.choose z k` in `[CharP R p]`. -/
theorem zcast_choose_mul_prime {p : ℕ} [Fact p.Prime] [CharP R p] (z : ℤ) (k : ℕ) :
    ((Ring.choose (z * (p : ℤ)) (k * p) : ℤ) : R) = ((Ring.choose z k : ℤ) : R) := by
  simp [zcast_choose_mul_prime_eq, Nat.mul_div_cancel _ (Fact.out : p.Prime).pos]

/-- Signed Lucas vanishing `¬ p ∣ r → Ring.choose (z * p) r = 0` in `[CharP R p]`. -/
theorem zcast_choose_mul_prime_of_not_dvd {p : ℕ} [Fact p.Prime] [CharP R p]
    (z : ℤ) {r : ℕ} (hr : ¬ p ∣ r) : ((Ring.choose (z * (p : ℤ)) r : ℤ) : R) = 0 := by
  simp [zcast_choose_mul_prime_eq, hr]

end SignedLucas

section BinomialComm

/-- Absorption identity `(k + 1) * Ring.choose (x + 1) (k + 1) = (x + 1) * Ring.choose x k`. -/
theorem mul_choose_succ_succ_int (x : ℤ) (k : ℕ) :
    ((k + 1 : ℕ) : ℤ) * Ring.choose (x + 1) (k + 1) = (x + 1) * Ring.choose x k := by
  cases x with
  | ofNat n =>
    simp only [Int.ofNat_eq_natCast]
    rw [show (n : ℤ) + 1 = ((n + 1 : ℕ) : ℤ) from (Nat.cast_succ n).symm,
      Ring.choose_natCast, Ring.choose_natCast]
    exact_mod_cast (by rw [mul_comm]; exact (Nat.add_one_mul_choose_eq n k).symm)
  | negSucc m =>
    cases m with
    | zero => simp [Int.negSucc_eq]
    | succ n =>
      rw [show Int.negSucc (n + 1) + 1 = -((n + 1 : ℕ) : ℤ) by omega,
        show Int.negSucc (n + 1) = -((n + 2 : ℕ) : ℤ) by omega, Ring.choose_neg, Ring.choose_neg,
        show ((n + 1 : ℕ) : ℤ) + ((k + 1 : ℕ) : ℤ) - 1 = ((n + k + 1 : ℕ) : ℤ) by omega,
        show ((n + 2 : ℕ) : ℤ) + (k : ℤ) - 1 = ((n + k + 1 : ℕ) : ℤ) by omega,
        Ring.choose_natCast, Ring.choose_natCast, Units.smul_def, Units.smul_def, smul_eq_mul,
        smul_eq_mul, Nat.cast_add, Nat.cast_one, Int.negOnePow_succ, Units.val_neg]
      have hch : (((n + k + 1).choose (k + 1) : ℕ) : ℤ) * ((k + 1 : ℕ) : ℤ) =
          (((n + k + 1).choose k : ℕ) : ℤ) * ((n + 1 : ℕ) : ℤ) := by
        exact_mod_cast (by
          simpa [show n + k + 1 - k = n + 1 by omega] using Nat.choose_succ_right_eq (n + k + 1) k)
      push_cast at hch ⊢
      linear_combination -((k : ℤ).negOnePow : ℤ) * hch

private theorem zchoose_one_step (n : ℤ) (i r : ℕ) :
    n * ((i + 1).choose r : ℤ) = (n + (r : ℤ)) * (i.choose r : ℤ) +
      if 1 ≤ r then (n - (i : ℤ) + (r : ℤ) - 1) * (i.choose (r - 1) : ℤ) else 0 := by
  cases r with
  | zero => simp
  | succ r' =>
    simp only [Nat.succ_le_succ (Nat.zero_le r'), ↓reduceIte, Nat.add_sub_cancel,
      Nat.choose_succ_succ, Nat.cast_add]
    by_cases hri : r' ≤ i
    · have hch : ((i.choose (r' + 1) : ℕ) : ℤ) * ((r' + 1 : ℕ) : ℤ) =
          ((i.choose r' : ℕ) : ℤ) * ((i : ℤ) - (r' : ℤ)) := by
        have hsub : ((i - r' : ℕ) : ℤ) = (i : ℤ) - (r' : ℤ) := by omega
        simpa [hsub] using congrArg (Nat.cast (R := ℤ)) (Nat.choose_succ_right_eq i r')
      push_cast at hch ⊢
      linear_combination -hch
    · simp [Nat.choose_eq_zero_of_lt (by omega : i < r' + 1),
        Nat.choose_eq_zero_of_lt (by omega : i < r')]

/-- Kostant binomial commutation identity on `ℤ` for `i + p = k + q`. -/
theorem choose_comm_int (n : ℤ) (i k p q : ℕ) (h : i + p = k + q) :
    Ring.choose n p * ((i + p).choose q : ℤ) =
      ∑ j ∈ Finset.range (min p q + 1), Ring.choose (n - (k : ℤ)) j *
        ((i.choose (q - j) : ℤ) * Ring.choose (n + (q : ℤ) - (j : ℤ)) (p - j)) := by
  induction p generalizing n i with
  | zero =>
    have : i = k + q := by omega
    simp [this]
  | succ p ih =>
    let c : ℕ → ℤ := fun j => Ring.choose (n - 1 - (k : ℤ)) j
    let T : ℕ → ℤ :=
      fun m => (i.choose (q - m) : ℤ) * Ring.choose (n + (q : ℤ) - (m : ℤ)) (p + 1 - m)
    have hstep : ((p + 1 : ℕ) : ℤ) * (Ring.choose n (p + 1) * ((i + (p + 1)).choose q : ℤ)) =
        (∑ j ∈ Finset.range (min p q + 1), (c j * ((p + 1 - j : ℕ) : ℤ)) * T j) +
        (∑ j ∈ Finset.range (min (p + 1) q),
          (c j * (n - (k : ℤ) + (p : ℤ) - (j : ℤ))) * T (j + 1)) := by
      have hm := mul_choose_succ_succ_int (n - 1) p
      rw [sub_add_cancel] at hm
      rw [show i + (p + 1) = (i + 1) + p by omega, ← mul_assoc, hm, mul_assoc,
        ih (n - 1) (i + 1) (by omega), Finset.mul_sum]
      have hterm : ∀ j ∈ Finset.range (min p q + 1),
          n * (c j * (((i + 1).choose (q - j) : ℤ) *
            Ring.choose (n - 1 + (q : ℤ) - (j : ℤ)) (p - j))) =
          (c j * ((p + 1 - j : ℕ) : ℤ)) * T j +
            if j < q then (c j * (n - (k : ℤ) + (p : ℤ) - (j : ℤ))) * T (j + 1) else 0 := by
        intro j hj
        have hjm : j ≤ min p q := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have hs1 := zchoose_one_step n i (q - j)
        have hs2 := mul_choose_succ_succ_int (n - 1 + (q : ℤ) - (j : ℤ)) (p - j)
        rw [show n - 1 + (q : ℤ) - (j : ℤ) + 1 = n + (q : ℤ) - (j : ℤ) by ring,
          show p - j + 1 = p + 1 - j by omega] at hs2
        rw [show ((q - j : ℕ) : ℤ) = (q : ℤ) - (j : ℤ) by omega] at hs1
        rw [mul_left_comm n (c j), ← mul_assoc n, hs1, add_mul, mul_add]
        congr 1
        · dsimp only [T]
          linear_combination c j * (i.choose (q - j) : ℤ) * hs2.symm
        · by_cases hjq : j < q
          · simp only [show 1 ≤ q - j by omega, hjq, ↓reduceIte, T, Nat.sub_sub, Nat.cast_add,
              Nat.cast_one]
            rw [show n - (i : ℤ) + ((q : ℤ) - (j : ℤ)) - 1 =
                n - (k : ℤ) + (p : ℤ) - (j : ℤ) by omega,
              show n - 1 + (q : ℤ) - (j : ℤ) = n + (q : ℤ) - ((j : ℤ) + 1) by ring,
              show p + 1 - (j + 1) = p - j by omega]
            ring
          · simp [show ¬ 1 ≤ q - j by omega, hjq]
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
      congr 1
      rw [← Finset.sum_filter, show (Finset.range (min p q + 1)).filter (· < q) =
        Finset.range (min (p + 1) q) by
          ext j
          simp only [Finset.mem_filter, Finset.mem_range]
          omega]
    have h1 : (∑ j ∈ Finset.range (min p q + 1), (c j * ((p + 1 - j : ℕ) : ℤ)) * T j) =
        ∑ m ∈ Finset.range (min (p + 1) q + 1), (c m * ((p + 1 - m : ℕ) : ℤ)) * T m :=
      Finset.sum_subset (Finset.range_mono (by omega)) fun m hm hnot => by
        have : m = p + 1 := by
          simp only [Finset.mem_range] at hm hnot
          omega
        simp [this]
    refine mul_left_cancel₀ (show ((p + 1 : ℕ) : ℤ) ≠ 0 by omega) ?_
    rw [hstep, h1, Finset.mul_sum, Finset.sum_range_succ', Finset.sum_range_succ', ← add_rotate,
      ← Finset.sum_add_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun j hj => ?_
      have hjp : j ≤ p := by
        have := Finset.mem_range.mp hj
        omega
      rw [← add_mul]
      conv_rhs => rw [← mul_assoc]
      dsimp only [T]
      congr 1
      have hch1 := Ring.choose_succ_succ (R := ℤ) (n - 1 - (k : ℤ)) j
      have hch2 := mul_choose_succ_succ_int (n - 1 - (k : ℤ)) j
      rw [show n - 1 - (k : ℤ) + 1 = n - (k : ℤ) by ring] at hch1 hch2
      rw [show ((p + 1 - (j + 1) : ℕ) : ℤ) = (p : ℤ) - (j : ℤ) by omega]
      dsimp only [c]
      push_cast at hch2 ⊢
      linear_combination ((p : ℤ) - (j : ℤ)) * hch1.symm + hch2.symm
    · simp [c, T]

/-- Multivariate Vandermonde identity in any commutative `BinomialRing`. -/
theorem sum_finsuppAntidiag_prod_choose {R ι : Type*} [CommRing R] [BinomialRing R]
    [DecidableEq ι] (s : Finset ι) (x : ι → R) (r : ℕ) :
    ∑ a ∈ s.finsuppAntidiag r, ∏ i ∈ s, Ring.choose (x i) (a i) =
      Ring.choose (∑ i ∈ s, x i) r := by
  induction s using Finset.induction_on generalizing r with
  | empty =>
    rw [Finset.finsuppAntidiag_empty, Finset.sum_empty]
    split_ifs with hr
    · subst hr; simp
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr
      simp
  | insert a s ha ih =>
    rw [Finset.finsuppAntidiag_insert ha, Finset.sum_biUnion, Finset.sum_insert ha,
      Ring.add_choose_eq r (Commute.all _ _)]
    · refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.sum_map, ← ih p.2, Finset.mul_sum, ← Finset.sum_attach (s.finsuppAntidiag p.2)]
      refine Finset.sum_congr rfl fun f _ => ?_
      change ∏ i ∈ insert a s, Ring.choose (x i) (f.1.update a p.1 i) = _
      rw [Finset.prod_insert ha, Finsupp.update_apply, ite_eq_left rfl]
      congr 1
      refine Finset.prod_congr rfl fun i hi => ?_
      rw [Finsupp.update_apply, ite_eq_right (fun h : i = a => ha (h ▸ hi))]
    · intro p₁ hp₁ p₂ hp₂ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro g hg₁ hg₂
      simp only [Finset.mem_map, Finset.mem_attach, true_and, Subtype.exists] at hg₁ hg₂
      obtain ⟨f₁, _, rfl⟩ := hg₁
      obtain ⟨f₂, _, hfeq⟩ := hg₂
      have h1 : p₁.1 = p₂.1 := by
        change f₂.update a p₂.1 = f₁.update a p₁.1 at hfeq
        simpa [Finsupp.update_apply] using (DFunLike.congr_fun hfeq a).symm
      have h2 : p₁.2 = p₂.2 := by
        have hp1 := Finset.mem_antidiagonal.mp hp₁
        have hp2 := Finset.mem_antidiagonal.mp hp₂
        omega
      exact hne (Prod.ext h1 h2)

end BinomialComm

/-- In any ring of prime characteristic `p`, every natural number not divisible by `p` is a unit. -/
theorem isUnit_natCast_of_not_dvd {R : Type*} [Ring R] {p n : ℕ} [Fact p.Prime] [CharP R p]
    (h : ¬ p ∣ n) : IsUnit (n : R) := by
  have hc : Nat.Coprime n p := ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr h).symm
  have h1 : (n : R) * ((n.gcdA p : ℤ) : R) = 1 := by
    have hg := congrArg (Int.cast (R := R)) (Nat.gcd_eq_gcd_ab n p)
    rw [hc.gcd_eq_one] at hg
    simpa [CharP.cast_eq_zero R p] using hg.symm
  exact ⟨⟨(n : R), ((n.gcdA p : ℤ) : R), h1, (Nat.cast_comm n _).symm.trans h1⟩, rfl⟩

/-- In prime characteristic `p`, `(n.factorial : R)` is a unit whenever `n < p`. -/
theorem isUnit_factorial_of_lt {R : Type*} [Ring R] {p n : ℕ} [Fact p.Prime] [CharP R p]
    (hn : n < p) : IsUnit ((n.factorial : ℕ) : R) :=
  isUnit_natCast_of_not_dvd (p := p)
    (mt (Fact.out : p.Prime).dvd_factorial.mp (not_le.mpr hn))

end Ring

/-- Reindex a sum over `r ∈ Finset.range (a * d)` whose terms with `¬ d ∣ (r + 1)` vanish. -/
theorem Finset.sum_range_mul_of_not_dvd {G : Type*} [AddCommMonoid G] {a d : ℕ} (hd : 0 < d)
    {f : ℕ → G} (hf : ∀ r, ¬ d ∣ (r + 1) → f r = 0) :
    ∑ r ∈ Finset.range (a * d), f r = ∑ m ∈ Finset.range a, f ((m + 1) * d - 1) := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ]
    congr 1
    rw [Finset.sum_eq_single (d - 1)]
    · congr 1
      rw [Nat.succ_mul]
      omega
    · intro x hx hne
      have hxlt : x < d := Finset.mem_range.mp hx
      refine hf _ fun hdvd => Nat.not_dvd_of_pos_of_lt (Nat.succ_pos x) (by omega : x + 1 < d) ?_
      rw [add_assoc] at hdvd
      exact (Nat.dvd_add_right (dvd_mul_left d a)).mp hdvd
    · intro hnot
      exact absurd (Finset.mem_range.mpr (by omega)) hnot

/-- Triangle-to-antidiagonal double-sum reindexing over `Finset.range (n + 1)`. -/
theorem Finset.sum_range_sub_eq_sum_antidiagonal {G : Type*} [AddCommMonoid G] (n : ℕ)
    (f : ℕ → ℕ → G) :
    ∑ j ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (n + 1 - j), f j k =
      ∑ m ∈ Finset.range (n + 1), ∑ ij ∈ Finset.antidiagonal m, f ij.1 ij.2 := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, Nat.add_sub_cancel_left, Finset.sum_range_one,
      Finset.sum_congr rfl fun j hj => by
        have hj' := Finset.mem_range.mp hj
        rw [show m + 1 + 1 - j = (m + 1 - j) + 1 by omega, Finset.sum_range_succ],
      Finset.sum_add_distrib, ih, add_assoc, ← Nat.sub_self (m + 1),
      ← Finset.sum_range_succ (fun j => f j (m + 1 - j))]
    conv_rhs => rw [Finset.sum_range_succ, Finset.Nat.sum_antidiagonal_eq_sum_range_succ]

/-- Degree-`1` elements of `s.finsuppAntidiag` are precisely singletons `Finsupp.single i 1`. -/
theorem Finset.finsuppAntidiag_one {ι : Type*} [DecidableEq ι] (s : Finset ι) :
    s.finsuppAntidiag 1 = s.image (fun i => Finsupp.single i (1 : ℕ)) := by
  ext a
  simp only [Finset.mem_finsuppAntidiag, Finset.mem_image]
  constructor
  · rintro ⟨hsum, hsupp⟩
    have hne : ∑ i ∈ s, a i ≠ 0 := by
      rw [hsum]
      exact one_ne_zero
    obtain ⟨i, his, hai0⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    have hsplit : a i + ∑ j ∈ s.erase i, a j = 1 :=
      (Finset.add_sum_erase s (fun j => a j) his).trans hsum
    have hai : a i = 1 := by omega
    have hrest : ∀ j ∈ s.erase i, a j = 0 :=
      Finset.sum_eq_zero_iff.mp (by omega : ∑ j ∈ s.erase i, a j = 0)
    refine ⟨i, his, ?_⟩
    ext j
    by_cases hji : j = i
    · subst hji
      simp [hai]
    · rw [Finsupp.single_eq_of_ne hji]
      by_cases hjs : j ∈ s
      · exact (hrest j (Finset.mem_erase.mpr ⟨hji, hjs⟩)).symm
      · exact (Finsupp.notMem_support_iff.mp fun h => hjs (hsupp h)).symm
  · rintro ⟨i, his, rfl⟩
    refine ⟨?_, by simp [his]⟩
    change ∑ j ∈ s, Finsupp.single i (1 : ℕ) j = 1
    simp [Finsupp.single_apply, his]

/-- Reindexes a double sum over `s.finsuppAntidiag a ×ˢ s.finsuppAntidiag b` by `w = u + v`. -/
theorem Finset.sum_finsuppAntidiag_mul {ι G : Type*} [DecidableEq ι] [AddCommMonoid G]
    (s : Finset ι) (a b : ℕ) (f : (ι →₀ ℕ) → (ι →₀ ℕ) → G) :
    ∑ u ∈ s.finsuppAntidiag a, ∑ v ∈ s.finsuppAntidiag b, f u v =
      ∑ w ∈ s.finsuppAntidiag (a + b),
        ∑ u ∈ (s.finsuppAntidiag a).filter (· ≤ w), f u (w - u) := by
  rw [← Finset.sum_product', Finset.sum_sigma' (f := fun w u => f u (w - u))]
  refine Finset.sum_nbij' (fun p => ⟨p.1 + p.2, p.1⟩) (fun t => (t.2, t.1 - t.2))
    (fun p hp => ?_) (fun t ht => ?_) (fun p _ => ?_) (fun t ht => ?_) (fun p _ => ?_)
  · simp only [Finset.mem_product, Finset.mem_finsuppAntidiag] at hp
    simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_finsuppAntidiag]
    refine ⟨⟨?_, Finsupp.support_add.trans (Finset.union_subset hp.1.2 hp.2.2)⟩, hp.1,
      fun i => Nat.le_add_right _ _⟩
    change ∑ i ∈ s, (p.1 i + p.2 i) = a + b
    rw [Finset.sum_add_distrib, hp.1.1, hp.2.1]
  · simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_finsuppAntidiag] at ht
    simp only [Finset.mem_product, Finset.mem_finsuppAntidiag]
    refine ⟨ht.2.1, ?_, fun i hi => ht.1.2 (Finsupp.mem_support_iff.mpr fun h0 => by
      simp [Finsupp.mem_support_iff, h0] at hi)⟩
    have hadd : (∑ i ∈ s, (t.1 - t.2) i) + ∑ i ∈ s, t.2 i = ∑ i ∈ s, t.1 i := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => Nat.sub_add_cancel (ht.2.2 i)
    change ∑ i ∈ s, (t.1 - t.2) i = b
    have h1 : ∑ i ∈ s, t.1 i = a + b := ht.1.1
    have h2 : ∑ i ∈ s, t.2 i = a := ht.2.1.1
    omega
  · ext i
    · rfl
    · exact Nat.add_sub_cancel_left _ _
  · simp only [Finset.mem_sigma, Finset.mem_filter] at ht
    refine Sigma.ext ?_ (heq_of_eq rfl)
    ext i
    exact Nat.add_sub_of_le (ht.2.2 i)
  · congr 1
    ext i
    exact (Nat.add_sub_cancel_left _ _).symm

/-- Reindexes a triple sum over `u ∈ S a`, `w ∈ S b`, `j ≤ min u w` by `k = ∑ j`, `c = u - j`,
`d = w - j`, and `j ∈ S k`. -/
theorem Finset.sum_finsuppAntidiag_triple {ι G : Type*} [Fintype ι] [DecidableEq ι]
    [AddCommMonoid G] (a b : ℕ) (f : (ι →₀ ℕ) → (ι →₀ ℕ) → (ι →₀ ℕ) → G) :
    ∑ u ∈ (Finset.univ : Finset ι).finsuppAntidiag a,
      ∑ w ∈ (Finset.univ : Finset ι).finsuppAntidiag b,
        ∑ j ∈ Fintype.piFinset (fun i => Finset.range (min (u i) (w i) + 1)),
          f u w (Finsupp.equivFunOnFinite.symm j) =
    ∑ k ∈ Finset.range (min a b + 1),
      ∑ d ∈ (Finset.univ : Finset ι).finsuppAntidiag (b - k),
        ∑ c ∈ (Finset.univ : Finset ι).finsuppAntidiag (a - k),
          ∑ j ∈ (Finset.univ : Finset ι).finsuppAntidiag k,
            f (c + j) (d + j) j := by
  let S (r : ℕ) := (Finset.univ : Finset ι).finsuppAntidiag r
  rw [← Finset.sum_product',
    Finset.sum_sigma' (f := fun (x : (ι →₀ ℕ) × (ι →₀ ℕ)) (j : ι → ℕ) =>
      f x.1 x.2 (Finsupp.equivFunOnFinite.symm j))]
  conv_rhs =>
    rw [Finset.sum_sigma' (f := fun (k : ℕ) (d : ι →₀ ℕ) =>
          ∑ c ∈ S (a - k), ∑ j ∈ S k, f (c + j) (d + j) j),
      Finset.sum_sigma' (f := fun (kd : Σ _ : ℕ, ι →₀ ℕ) (c : ι →₀ ℕ) =>
          ∑ j ∈ S kd.1, f (c + j) (kd.2 + j) j),
      Finset.sum_sigma' (f := fun (kdc : Σ _ : (Σ _ : ℕ, ι →₀ ℕ), ι →₀ ℕ) (j : ι →₀ ℕ) =>
          f (kdc.2 + j) (kdc.1.2 + j) j)]
  refine Finset.sum_nbij'
    (fun s => ⟨⟨⟨∑ i, s.2 i, s.1.2 - Finsupp.equivFunOnFinite.symm s.2⟩,
        s.1.1 - Finsupp.equivFunOnFinite.symm s.2⟩, Finsupp.equivFunOnFinite.symm s.2⟩)
    (fun t => ⟨(t.1.2 + t.2, t.1.1.2 + t.2), fun i => t.2 i⟩)
    (fun s hs => ?_) (fun t ht => ?_) (fun s hs => ?_) (fun t ht => ?_) (fun s hs => ?_)
  · simp only [Finset.mem_sigma, Finset.mem_product, Finset.mem_finsuppAntidiag,
      Finset.subset_univ, and_true, Fintype.mem_piFinset, Finset.mem_range] at hs
    have hju : ∀ i, s.2 i ≤ s.1.1 i :=
      fun i => (Nat.lt_succ_iff.mp (hs.2 i)).trans (min_le_left _ _)
    have hjw : ∀ i, s.2 i ≤ s.1.2 i :=
      fun i => (Nat.lt_succ_iff.mp (hs.2 i)).trans (min_le_right _ _)
    have hka : ∑ i, s.2 i ≤ a := hs.1.1 ▸ Finset.sum_le_sum fun i _ => hju i
    have hkb : ∑ i, s.2 i ≤ b := hs.1.2 ▸ Finset.sum_le_sum fun i _ => hjw i
    simp only [Finset.mem_sigma, Finset.mem_range, S, Finset.mem_finsuppAntidiag,
      Finset.subset_univ, and_true, Finsupp.coe_tsub, Pi.sub_apply]
    refine ⟨⟨⟨Nat.lt_succ_of_le (le_min hka hkb), ?_⟩, ?_⟩, rfl⟩
    · change ∑ i, (s.1.2 i - s.2 i) = b - ∑ i, s.2 i
      have hadd : (∑ i, (s.1.2 i - s.2 i)) + ∑ i, s.2 i = b := by
        rw [← Finset.sum_add_distrib, ← hs.1.2]
        exact Finset.sum_congr rfl fun i _ => Nat.sub_add_cancel (hjw i)
      omega
    · change ∑ i, (s.1.1 i - s.2 i) = a - ∑ i, s.2 i
      have hadd : (∑ i, (s.1.1 i - s.2 i)) + ∑ i, s.2 i = a := by
        rw [← Finset.sum_add_distrib, ← hs.1.1]
        exact Finset.sum_congr rfl fun i _ => Nat.sub_add_cancel (hju i)
      omega
  · simp only [Finset.mem_sigma, Finset.mem_range, S, Finset.mem_finsuppAntidiag,
      Finset.subset_univ, and_true] at ht
    have hkm : t.1.1.1 ≤ min a b := Nat.lt_succ_iff.mp ht.1.1.1
    simp only [Finset.mem_sigma, Finset.mem_product, Finset.mem_finsuppAntidiag,
      Finset.subset_univ, and_true, Finsupp.coe_add, Pi.add_apply, Finset.sum_add_distrib,
      Fintype.mem_piFinset, Finset.mem_range]
    refine ⟨⟨by rw [ht.1.2, ht.2]; omega, by rw [ht.1.1.2, ht.2]; omega⟩, fun i => by omega⟩
  · simp only [Finset.mem_sigma, Fintype.mem_piFinset, Finset.mem_range] at hs
    refine Sigma.ext (Prod.ext ?_ ?_) (heq_of_eq rfl)
    · ext i
      exact Nat.sub_add_cancel ((Nat.lt_succ_iff.mp (hs.2 i)).trans (min_le_left _ _))
    · ext i
      exact Nat.sub_add_cancel ((Nat.lt_succ_iff.mp (hs.2 i)).trans (min_le_right _ _))
  · simp only [Finset.mem_sigma, S, Finset.mem_finsuppAntidiag] at ht
    refine Sigma.ext (Sigma.ext (Sigma.ext ht.2.1 ?_) ?_) ?_
    · exact heq_of_eq (by ext i; simp)
    · exact heq_of_eq (by ext i; simp)
    · exact heq_of_eq (by ext i; simp)
  · simp only [Finset.mem_sigma, Fintype.mem_piFinset, Finset.mem_range] at hs
    have h1 : s.1.1 - Finsupp.equivFunOnFinite.symm s.2 + Finsupp.equivFunOnFinite.symm s.2 =
        s.1.1 := by
      ext i
      exact Nat.sub_add_cancel ((Nat.lt_succ_iff.mp (hs.2 i)).trans (min_le_left _ _))
    have h2 : s.1.2 - Finsupp.equivFunOnFinite.symm s.2 + Finsupp.equivFunOnFinite.symm s.2 =
        s.1.2 := by
      ext i
      exact Nat.sub_add_cancel ((Nat.lt_succ_iff.mp (hs.2 i)).trans (min_le_right _ _))
    rw [h1, h2]

/-- For any prime `p` and nonzero `m`, `p` does not divide `m.choose (p ^ m.factorization p)`. -/
theorem Nat.not_dvd_choose_ordProj {p m : ℕ} (hp : p.Prime) (hm : m ≠ 0) :
    ¬ p ∣ m.choose (p ^ m.factorization p) := by
  have : Fact p.Prime := ⟨hp⟩
  have hmod := Choose.choose_pow_mul_pow_mul_modEq_choose_nat (k := m.factorization p)
    (a := m / p ^ m.factorization p) (b := 1) (p := p)
  rw [Nat.mul_div_cancel' (Nat.ordProj_dvd m p), mul_one, Nat.choose_one_right] at hmod
  exact fun hd => Nat.not_dvd_ordCompl hp hm
    (Nat.dvd_of_mod_eq_zero (Eq.trans hmod.symm (Nat.mod_eq_zero_of_dvd hd)))
