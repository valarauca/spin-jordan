/-
Copyright (c) 2026 Spin-Jordan Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ForMathlib.LinearAlgebra.CyclicModule.RegularNorm
import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Data.Finset.NoncommProd
import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.NumberTheory.Wilson
import Mathlib.RingTheory.Polynomial.Pochhammer

/-!
# Forward Differences, Binomial-Product Polynomials, and Legendre–Wilson Congruences

General `ForMathlib` finite-difference, combinatorial, and number-theoretic identities built
directly on Mathlib's `fwdDiff` and `descPochhammer` over `ℤ` (no custom difference operator,
no `ℚ` detour):
* `AddMonoidHom.map_fwdDiff_iter`, `sub_one_pow_mul_pow_eq_fwdDiff_iter`,
  `fwdDiff_iter_eq_sub_of_choose_nsmul_eq_zero`, and `fwdDiff_iter_eq_zero_of_periodic` over
  arbitrary `[AddCommMonoid M] [AddCommGroup G]`.
* `fwdDiff_iter_comp_natCast`, `fwdDiff_iter_prod_choose_pow_eq_zero`, and
  `mul_fwdDiff_iter_prod_choose_pow` for arbitrary finite products of binomial powers
  over `[Ring R]`.
* `natCast_choose_add_of_choose_eq_zero` and `natCast_multinomial_eq_zero_of_choose_eq_zero`
  over `[NonAssocSemiring R]`.
* `MvPolynomial.coeff_sum_C_mul_X_pow` over `[CommSemiring A]` and arbitrary `s : Finset ι`.
* General Legendre–Lucas factorization `mul_choose_eq`, `factorial_mul_eq`,
  `natCast_factorial_mul_div_eq_one` (`[Semiring R]`), and Wilson prime-square congruence
  `natCast_factorial_sq_div_factorial_pow_div` (`[Ring R]`).
-/

section ForwardDiff

/-- Additive homomorphisms commute with iterated forward differences. -/
theorem AddMonoidHom.map_fwdDiff_iter {M G H : Type*} [AddCommMonoid M]
    [AddCommGroup G] [AddCommGroup H] (L : G →+ H) (h : M) (f : M → G) (m : ℕ) (y : M) :
    L ((fwdDiff h)^[m] f y) = (fwdDiff h)^[m] (fun x => L (f x)) y := by
  induction m generalizing y with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', fwdDiff, fwdDiff, map_sub,
      ih, ih]

/-- Operator bridge `(g - 1) ^ m * g ^ k = (fwdDiff 1)^[m] (fun n => g ^ n) k` over `[Ring A]`. -/
theorem sub_one_pow_mul_pow_eq_fwdDiff_iter {A : Type*} [Ring A] (g : A) (m k : ℕ) :
    (g - 1) ^ m * g ^ k = (fwdDiff (1 : ℕ))^[m] (fun n => g ^ n) k := by
  induction m generalizing k with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', fwdDiff, ← ih, ← ih, pow_succ, pow_succ', mul_assoc,
      sub_one_mul, mul_sub]

section PeriodicFwdDiff

variable {M G : Type*} [AddCommMonoid M] [AddCommGroup G] {n : ℕ} (hn : 1 ≤ n)
  (hchoose : ∀ k, 0 < k → k < n → ∀ g : G, n.choose k • g = 0) (h : M)
include hn hchoose

/-- Under vanishing middle binomial `nsmul`s in `G`, `(fwdDiff h)^[n] f y = f (y + n • h) - f y`. -/
theorem fwdDiff_iter_eq_sub_of_choose_nsmul_eq_zero (f : M → G) (y : M) :
    (fwdDiff h)^[n] f y = f (y + n • h) - f y := by
  let T : AddMonoid.End (M → G) :=
    { toFun := fun g x => g (x + h)
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hT_pow : ∀ m (g : M → G) (x : M), (T ^ m) g x = g (x + m • h) := fun m => by
    induction m with
    | zero => intro _ _; simp
    | succ m ih =>
      intro g x
      rw [pow_succ']
      change T ((T ^ m) g) x = g (x + (m + 1) • h)
      rw [show T ((T ^ m) g) x = (T ^ m) g (x + h) from rfl, ih, succ_nsmul', add_assoc]
  have hT_sub : ∀ m (g : M → G), ((T - 1) ^ m) g = (fwdDiff h)^[m] g := fun m => by
    induction m with
    | zero => intro _; rfl
    | succ m ih =>
      intro g
      rw [pow_succ', Function.iterate_succ_apply']
      change (T - 1) (((T - 1) ^ m) g) = fwdDiff h ((fwdDiff h)^[m] g)
      rw [ih]
      rfl
  have hT_choose : ∀ k, 0 < k → k < n → (n.choose k : AddMonoid.End (M → G)) = 0 :=
    fun k hk0 hkn => AddMonoidHom.ext fun g => funext fun x => hchoose k hk0 hkn (g x)
  have hpow := sub_one_pow_eq_pow_sub_one_of_choose_eq_zero T hn hT_choose
  have happ := congrFun (congrArg (fun E : AddMonoid.End (M → G) => E f) hpow) y
  rw [hT_sub] at happ
  change (fwdDiff h)^[n] f y = (T ^ n) f y - f y at happ
  rwa [hT_pow] at happ

/-- Vanishing of iterated forward differences of order `m ≥ n` on `n • h`-periodic functions
into an abelian group with vanishing middle binomial `nsmul`s. -/
theorem fwdDiff_iter_eq_zero_of_periodic {m : ℕ} {f : M → G}
    (hper : ∀ x, f (x + n • h) = f x) (hnm : n ≤ m) (y : M) :
    (fwdDiff h)^[m] f y = 0 := by
  have h0 : (fwdDiff h)^[n] f = 0 := funext fun x => by
    rw [fwdDiff_iter_eq_sub_of_choose_nsmul_eq_zero hn hchoose h f x, hper x, sub_self]
    rfl
  have hfix : fwdDiff h (0 : M → G) = 0 := funext fun _ => sub_self 0
  rw [show m = (m - n) + n by omega, Function.iterate_add_apply, h0]
  exact congrFun (Function.iterate_fixed hfix (m - n)) y

end PeriodicFwdDiff

/-- Forward difference of step `1` commutes with `Nat.cast : ℕ → R`. -/
theorem fwdDiff_iter_comp_natCast {R G : Type*} [AddCommMonoidWithOne R] [AddCommGroup G]
    (f : R → G) (m k : ℕ) :
    (fwdDiff (1 : ℕ))^[m] (fun n : ℕ => f (n : R)) k = (fwdDiff (1 : R))^[m] f (k : R) := by
  induction m generalizing k with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', fwdDiff, fwdDiff, ih, ih,
      Nat.cast_add, Nat.cast_one]

section ProdChoosePow

variable {ι : Type*} (s : Finset ι) (d e : ι → ℕ)

/-- A finite product of powers of `descPochhammer ℤ (d i)` is monic of degree `∑ i ∈ s, e i * d i`,
and its `m`-th forward difference computes `(∏ i, (d i)! ^ e i) * (fwdDiff 1)^[m] (∏ i, choose)`. -/
theorem prod_descPochhammer_fwdDiff_spec (m k : ℕ) :
    let P : Polynomial ℤ := ∏ i ∈ s, (descPochhammer ℤ (d i)) ^ e i
    P.Monic ∧ P.natDegree = ∑ i ∈ s, e i * d i ∧
      ((∏ i ∈ s, (d i).factorial ^ e i : ℕ) : ℤ) *
          (fwdDiff (1 : ℕ))^[m] (fun n => ((∏ i ∈ s, n.choose (d i) ^ e i : ℕ) : ℤ)) k =
        (fwdDiff (1 : ℤ))^[m] (fun x : ℤ => P.eval x) (k : ℤ) := by
  intro P
  let c : ℤ := ((∏ i ∈ s, (d i).factorial ^ e i : ℕ) : ℤ)
  let g : ℕ → ℤ := fun n => ((∏ i ∈ s, n.choose (d i) ^ e i : ℕ) : ℤ)
  have hmonic : ∀ i ∈ s, ((descPochhammer ℤ (d i)) ^ e i).Monic :=
    fun i _ => (monic_descPochhammer ℤ (d i)).pow (e i)
  refine ⟨Polynomial.monic_prod_of_monic _ _ hmonic, ?_, ?_⟩
  · rw [Polynomial.natDegree_prod_of_monic _ _ hmonic]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [(monic_descPochhammer ℤ (d i)).natDegree_pow, descPochhammer_natDegree]
  · have heval : c • g = fun n : ℕ => P.eval (n : ℤ) := funext fun n => by
      change c * g n = P.eval (n : ℤ)
      rw [Polynomial.eval_prod]
      simp only [c, g, Polynomial.eval_pow, descPochhammer_eval_eq_descFactorial,
        Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul, mul_pow, Finset.prod_mul_distrib,
        Nat.cast_prod, Nat.cast_pow]
    have hsmul := congrFun (fwdDiff_iter_const_smul (1 : ℕ) c g m) k
    simp only [Pi.smul_apply, smul_eq_mul] at hsmul
    rw [← hsmul, heval]
    exact fwdDiff_iter_comp_natCast (fun x : ℤ => P.eval x) m k

/-- Forward differences of order strictly above `∑ i ∈ s, e i * d i` annihilate any finite
product of binomial powers over an arbitrary `[Ring R]`. -/
theorem fwdDiff_iter_prod_choose_pow_eq_zero {R : Type*} [Ring R]
    {m : ℕ} (hm : ∑ i ∈ s, e i * d i < m) (k : ℕ) :
    (fwdDiff (1 : ℕ))^[m] (fun n => ((∏ i ∈ s, n.choose (d i) ^ e i : ℕ) : R)) k = 0 := by
  obtain ⟨_, hdeg, hdiff⟩ := prod_descPochhammer_fwdDiff_spec s d e m k
  rw [Polynomial.fwdDiff_iter_eq_zero_of_degree_lt (hdeg ▸ hm)] at hdiff
  have hc0 : ((∏ i ∈ s, (d i).factorial ^ e i : ℕ) : ℤ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ =>
      pow_ne_zero _ (Nat.factorial_ne_zero _))
  have hZ0 := (mul_eq_zero.mp hdiff).resolve_left hc0
  have hnat : ∀ a : ℕ, (Int.castRingHom R).toAddMonoidHom (a : ℤ) = (a : R) := fun a => by simp
  have hcast := AddMonoidHom.map_fwdDiff_iter (Int.castRingHom R).toAddMonoidHom 1
    (fun n => ((∏ i ∈ s, n.choose (d i) ^ e i : ℕ) : ℤ)) m k
  rw [hZ0, map_zero] at hcast
  simpa only [hnat] using hcast.symm

/-- Exact leading-order forward difference of an arbitrary finite product of binomial powers
over an arbitrary `[Ring R]`. -/
theorem mul_fwdDiff_iter_prod_choose_pow {R : Type*} [Ring R] (k : ℕ) :
    ((∏ i ∈ s, (d i).factorial ^ e i : ℕ) : R) *
        (fwdDiff (1 : ℕ))^[∑ i ∈ s, e i * d i]
          (fun n => ((∏ i ∈ s, n.choose (d i) ^ e i : ℕ) : R)) k =
      ((∑ i ∈ s, e i * d i).factorial : R) := by
  obtain ⟨hmonic, hdeg, hdiff⟩ := prod_descPochhammer_fwdDiff_spec s d e (∑ i ∈ s, e i * d i) k
  have hfac := congrFun (Polynomial.fwdDiff_iter_degree_eq_factorial
    (∏ i ∈ s, (descPochhammer ℤ (d i)) ^ e i)) (k : ℤ)
  rw [hdeg, hmonic.leadingCoeff] at hfac
  have hnat : ∀ a : ℕ, (Int.castRingHom R).toAddMonoidHom (a : ℤ) = (a : R) := fun a => by simp
  have hcast := congrArg (Int.castRingHom R) (hdiff.trans (by simpa using hfac))
  rw [map_mul] at hcast
  have hmap := AddMonoidHom.map_fwdDiff_iter (Int.castRingHom R).toAddMonoidHom 1
    (fun n => ((∏ i ∈ s, n.choose (d i) ^ e i : ℕ) : ℤ)) (∑ i ∈ s, e i * d i) k
  change (Int.castRingHom R) _ = _ at hmap
  rw [hmap] at hcast
  simpa only [hnat, map_natCast] using hcast

end ProdChoosePow

end ForwardDiff

section CombinatorialCongruences

section BinomialVanishing

variable {R : Type*} [NonAssocSemiring R] {n : ℕ} (hn : n ≠ 0)
  (hchoose : ∀ r, 0 < r → r < n → (n.choose r : R) = 0)
include hn hchoose

/-- Vandermonde `n`-step recurrence for all `k j : ℕ` over `[NonAssocSemiring R]` when middle
binomials of `n ≠ 0` vanish. -/
theorem natCast_choose_add_of_choose_eq_zero (k j : ℕ) :
    ((k + n).choose j : R) = (k.choose j : R) + if n ≤ j then (k.choose (j - n) : R) else 0 := by
  rw [Nat.add_choose_eq, Nat.cast_sum,
    ← Finset.add_sum_erase _ _ ((Finset.mem_antidiagonal (a := (j, 0))).mpr (add_zero j))]
  simp only [Nat.choose_zero_right, mul_one]
  congr 1
  have hterm : ∀ x ∈ (Finset.antidiagonal j).erase (j, 0), x ≠ (j - n, n) →
      ((k.choose x.1 * n.choose x.2 : ℕ) : R) = 0 := fun ⟨a, b⟩ hx hne => by
    have hmem := Finset.mem_erase.mp hx
    have hsum : a + b = j := Finset.mem_antidiagonal.mp hmem.2
    rw [Nat.cast_mul]
    rcases lt_trichotomy b n with hlt | rfl | hgt
    · rcases Nat.eq_zero_or_pos b with rfl | hb0
      · exact absurd (by simp [show a = j by omega]) hmem.1
      · rw [hchoose b hb0 hlt, mul_zero]
    · exact absurd (by simp [show a = j - b by omega]) hne
    · rw [Nat.choose_eq_zero_of_lt hgt, Nat.cast_zero, mul_zero]
  split_ifs with hnj
  · rw [Finset.sum_eq_single (j - n, n) (fun x hx hne => hterm x hx hne) fun h =>
      absurd (Finset.mem_erase.mpr ⟨fun heq => hn (congrArg Prod.snd heq),
        Finset.mem_antidiagonal.mpr (Nat.sub_add_cancel hnj)⟩) h]
    simp
  · exact Finset.sum_eq_zero fun x hx => hterm x hx fun heq => hnj (by
      have hsum := Finset.mem_antidiagonal.mp (Finset.mem_erase.mp hx).2
      have h2 := congrArg Prod.snd heq
      omega)

/-- Multinomial coefficients summing to `n ≠ 0` with every part `< n` vanish in any
`[NonAssocSemiring R]` whose middle binomials of `n` vanish. -/
theorem natCast_multinomial_eq_zero_of_choose_eq_zero {ι : Type*} {s : Finset ι} {f : ι → ℕ}
    (hsum : ∑ i ∈ s, f i = n) (hlt : ∀ i ∈ s, f i < n) :
    (Nat.multinomial s f : R) = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact absurd hsum.symm (by simpa using hn)
  | insert a s ha ih =>
    rw [Finset.sum_insert ha] at hsum
    rw [Nat.multinomial_insert ha, hsum, Nat.cast_mul]
    rcases Nat.eq_zero_or_pos (f a) with hfa | hfa
    · rw [hfa, zero_add] at hsum
      rw [ih hsum fun i hi => hlt i (Finset.mem_insert_of_mem hi), mul_zero]
    · rw [hchoose (f a) hfa (hlt a (Finset.mem_insert_self a s)), zero_mul]

end BinomialVanishing

open scoped Classical in
/-- Exact monomial coefficient of `(∑ i ∈ s, C (v i) * X i) ^ m` over arbitrary `[CommSemiring A]`
and arbitrary `s : Finset ι`. -/
theorem MvPolynomial.coeff_sum_C_mul_X_pow {ι A : Type*} [CommSemiring A] (s : Finset ι)
    (v : ι → A) (m : ℕ) (α : ι →₀ ℕ) :
    ((∑ i ∈ s, MvPolynomial.C (v i) * MvPolynomial.X i) ^ m).coeff α =
      if α.support ⊆ s ∧ α.degree = m then
        (Nat.multinomial s α : A) * ∏ i ∈ s, (v i) ^ α i
      else 0 := by
  rw [Finset.sum_pow_eq_sum_piAntidiag, MvPolynomial.coeff_sum]
  have hmem : (⇑α : ι → ℕ) ∈ s.piAntidiag m ↔ α.support ⊆ s ∧ α.degree = m := by
    rw [Finset.mem_piAntidiag]
    constructor
    · rintro ⟨hsum, hsupp⟩
      have hsub : α.support ⊆ s := fun i hi => hsupp i (Finsupp.mem_support_iff.mp hi)
      refine ⟨hsub, ?_⟩
      change α.sum (fun _ e => e) = m
      rwa [Finsupp.sum, Finset.sum_subset hsub fun i _ hi => Finsupp.notMem_support_iff.mp hi]
    · rintro ⟨hsub, hdeg⟩
      refine ⟨?_, fun i hi => hsub (Finsupp.mem_support_iff.mpr hi)⟩
      change α.sum (fun _ e => e) = m at hdeg
      rwa [Finsupp.sum, Finset.sum_subset hsub fun i _ hi =>
        Finsupp.notMem_support_iff.mp hi] at hdeg
  have hterm : ∀ k ∈ s.piAntidiag m,
      ((Nat.multinomial s k : MvPolynomial ι A) *
        ∏ i ∈ s, (MvPolynomial.C (v i) * MvPolynomial.X i) ^ k i).coeff α =
      if k = ⇑α then (Nat.multinomial s k : A) * ∏ i ∈ s, (v i) ^ k i else 0 := fun k hk => by
    let fk : ι →₀ ℕ := Finsupp.onFinset s k (Finset.mem_piAntidiag.mp hk).2
    have hprod : (Nat.multinomial s k : MvPolynomial ι A) *
          ∏ i ∈ s, (MvPolynomial.C (v i) * MvPolynomial.X i) ^ k i =
        MvPolynomial.monomial fk ((Nat.multinomial s k : A) * ∏ i ∈ s, (v i) ^ k i) := by
      rw [MvPolynomial.monomial_eq, map_mul, map_natCast, map_prod, mul_assoc]
      congr 1
      simp only [mul_pow, Finset.prod_mul_distrib, ← map_pow]
      congr 1
      rw [Finsupp.prod, Finset.prod_subset Finsupp.support_onFinset_subset fun i _ hi => by
        simp [fk, Finsupp.notMem_support_iff.mp hi]]
      exact Finset.prod_congr rfl fun i _ => rfl
    rw [hprod, MvPolynomial.coeff_monomial]
    refine if_congr ?_ rfl rfl
    exact ⟨fun h => funext fun i => by simpa [fk] using congrArg (fun f : ι →₀ ℕ => f i) h,
      fun h => Finsupp.ext fun i => by simpa [fk] using congrFun h i⟩
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq', if_congr hmem rfl rfl]

/-- Absorption identity `(m * p).choose p = m * (m * p - 1).choose (p - 1)` for `1 ≤ p`. -/
theorem mul_choose_eq (m : ℕ) {p : ℕ} (hp : 1 ≤ p) :
    (m * p).choose p = m * (m * p - 1).choose (p - 1) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [Nat.choose_eq_zero_of_lt hp]
  · have hmp : 1 ≤ m * p := Nat.mul_pos hm hp
    have h := Nat.add_one_mul_choose_eq (m * p - 1) (p - 1)
    rw [Nat.sub_add_cancel hmp, Nat.sub_add_cancel hp] at h
    exact Nat.eq_of_mul_eq_mul_right hp (by linarith)

/-- Legendre-type factorial factorization
`(k * p)! = p! ^ k * k! * ∏ b < k, ((b + 1) * p - 1).choose (p - 1)` for all `k` and `1 ≤ p`. -/
theorem factorial_mul_eq (k : ℕ) {p : ℕ} (hp : 1 ≤ p) :
    (k * p).factorial =
      p.factorial ^ k * k.factorial *
        ∏ b ∈ Finset.range k, ((b + 1) * p - 1).choose (p - 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hch := Nat.choose_mul_factorial_mul_factorial
      (show p ≤ (k + 1) * p by rw [Nat.succ_mul]; omega)
    rw [show (k + 1) * p - p = k * p by rw [Nat.succ_mul]; omega,
      mul_choose_eq (k + 1) hp, ih] at hch
    rw [← hch, Finset.prod_range_succ, pow_succ, Nat.factorial_succ]
    ring

/-- Over any `[Semiring R]` with `p.Prime` and `(p : R) = 0`, the Legendre quotient
`(k * p)! / (p! ^ k * k!)` is congruent to `1` for every `k : ℕ`. -/
theorem natCast_factorial_mul_div_eq_one {R : Type*} [Semiring R] {p : ℕ}
    (hp : p.Prime) (hp0 : (p : R) = 0) (k : ℕ) :
    (((k * p).factorial / (p.factorial ^ k * k.factorial) : ℕ) : R) = 1 := by
  have : Fact p.Prime := ⟨hp⟩
  rw [factorial_mul_eq k hp.one_le,
    Nat.mul_div_right _ (Nat.mul_pos (pow_pos (Nat.factorial_pos p) k) (Nat.factorial_pos k))]
  have hfactor : ∀ b : ℕ, ((b + 1) * p - 1).choose (p - 1) ≡ 1 [MOD p] := fun b => by
    have heq : (b + 1) * p - 1 = b * p + (p - 1) := by
      rw [Nat.succ_mul]
      have := hp.pos
      omega
    rw [heq]
    have hluc := Choose.choose_modEq_choose_mod_mul_choose_div_nat
      (n := b * p + (p - 1)) (k := p - 1) (p := p)
    have hlt : p - 1 < p := Nat.sub_lt hp.pos Nat.one_pos
    rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hlt, Nat.choose_self,
      Nat.div_eq_of_lt hlt, Nat.choose_zero_right, one_mul] at hluc
    exact hluc
  have hprod_mod : (∏ b ∈ Finset.range k, ((b + 1) * p - 1).choose (p - 1)) ≡ 1 [MOD p] := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Finset.prod_range_succ]
      simpa using ih.mul (hfactor k)
  have hrem : (∏ b ∈ Finset.range k, ((b + 1) * p - 1).choose (p - 1)) % p = 1 :=
    Eq.trans hprod_mod (Nat.mod_eq_of_lt hp.one_lt)
  rw [← Nat.div_add_mod (∏ b ∈ Finset.range k, ((b + 1) * p - 1).choose (p - 1)) p, hrem,
    Nat.cast_add, Nat.cast_mul, hp0, zero_mul, zero_add, Nat.cast_one]

/-- Exact quotient `((k * p)! / p! ^ k) / k = (k - 1)! * ∏ b < k, ((b + 1) * p - 1).choose (p - 1)`
for all `1 ≤ k` and `1 ≤ p`. -/
theorem factorial_mul_div_div {k p : ℕ} (hk : 1 ≤ k) (hp : 1 ≤ p) :
    ((k * p).factorial / p.factorial ^ k) / k =
      (k - 1).factorial * ∏ b ∈ Finset.range k, ((b + 1) * p - 1).choose (p - 1) := by
  rw [factorial_mul_eq k hp, mul_assoc,
    Nat.mul_div_right _ (pow_pos (Nat.factorial_pos p) k),
    ← Nat.mul_factorial_pred (by omega), mul_assoc, Nat.mul_div_right _ hk]

/-- Exact divisibility identity `(k * p)! = p! ^ k * (k * (((k * p)! / p! ^ k) / k))`
for all `1 ≤ k` and `1 ≤ p`. -/
theorem factorial_mul_eq_mul_div_div {k p : ℕ} (hk : 1 ≤ k) (hp : 1 ≤ p) :
    (k * p).factorial =
      p.factorial ^ k * (k * (((k * p).factorial / p.factorial ^ k) / k)) := by
  rw [factorial_mul_div_div hk hp, factorial_mul_eq k hp,
    ← Nat.mul_factorial_pred (n := k) (by omega)]
  ring

/-- Wilson's congruence cast into any `[Ring R]` with `p.Prime` and `(p : R) = 0`:
`((p - 1)! : R) = -1`. -/
theorem natCast_factorial_sub_one_eq_neg_one {R : Type*} [Ring R] {p : ℕ}
    (hp : p.Prime) (hp0 : (p : R) = 0) : (((p - 1).factorial : ℕ) : R) = -1 := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨q, hq⟩ := (ZMod.natCast_eq_zero_iff _ _).mp
    (by rw [Nat.cast_add, Nat.cast_one, ZMod.wilsons_lemma p, neg_add_cancel] :
      (((p - 1).factorial + 1 : ℕ) : ZMod p) = 0)
  exact eq_neg_of_add_eq_zero_left <| by
    rw [← Nat.cast_one (R := R), ← Nat.cast_add, hq, Nat.cast_mul, hp0, zero_mul]

/-- Wilson prime-square congruence over any `[Ring R]` with `p.Prime` and `(p : R) = 0`:
`((((p ^ 2)! / p! ^ p) / p : ℕ) : R) = -1`. -/
theorem natCast_factorial_sq_div_factorial_pow_div {R : Type*} [Ring R] {p : ℕ}
    (hp : p.Prime) (hp0 : (p : R) = 0) :
    ((((p ^ 2).factorial / p.factorial ^ p) / p : ℕ) : R) = -1 := by
  rw [sq, factorial_mul_div_div hp.one_le hp.one_le, Nat.cast_mul]
  have hprod : ((∏ b ∈ Finset.range p, ((b + 1) * p - 1).choose (p - 1) : ℕ) : R) = 1 := by
    have h1 := natCast_factorial_mul_div_eq_one hp hp0 p
    rwa [factorial_mul_eq p hp.one_le, Nat.mul_div_right _
      (Nat.mul_pos (pow_pos (Nat.factorial_pos p) p) (Nat.factorial_pos p))] at h1
  rw [hprod, mul_one, natCast_factorial_sub_one_eq_neg_one hp hp0]

/-- Orthogonal power law in any `[Semiring A]`: if `a * b = 0` and `b * a = 0`, then
`(a + b) ^ n = a ^ n + b ^ n` for every `n ≠ 0`. -/
theorem add_pow_eq_add_pow_of_mul_eq_zero {A : Type*} [Semiring A] {a b : A}
    (hab : a * b = 0) (hba : b * a = 0) {n : ℕ} (hn : n ≠ 0) :
    (a + b) ^ n = a ^ n + b ^ n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ' (a + b) (m + 1), ih (Nat.succ_ne_zero m), pow_succ' a (m + 1),
      pow_succ' b (m + 1), add_mul, mul_add, mul_add, pow_succ' b m, ← mul_assoc a b, hab, zero_mul,
      add_zero, pow_succ' a m, ← mul_assoc b a, hba, zero_mul, zero_add]

/-- Square-zero elementary-symmetric power expansion in any `[Semiring A]`: for pairwise-commuting
elements with `f i ^ 2 = 0` on `s`, `(∑ i ∈ s, f i) ^ k = k! * ∑ t ∈ s.powersetCard k, ∏_{t} f`. -/
theorem Finset.sum_pow_eq_factorial_mul_sum_powersetCard_of_sq_eq_zero {ι A : Type*} [Semiring A]
    (s : Finset ι) (f : ι → A) (hcomm : ∀ i j, Commute (f i) (f j))
    (hsq : ∀ i ∈ s, f i ^ 2 = 0) (k : ℕ) :
    (∑ i ∈ s, f i) ^ k = (k.factorial : A) *
      ∑ t ∈ s.powersetCard k, t.noncommProd f fun i _ j _ _ => hcomm i j := by
  classical
  let P (u : Finset ι) : A := u.noncommProd f fun a _ b _ _ => hcomm a b
  change (∑ i ∈ s, f i) ^ k = (k.factorial : A) * ∑ t ∈ s.powersetCard k, P t
  induction k with
  | zero => simp [show P ∅ = 1 from Finset.noncommProd_empty f _]
  | succ k ih =>
    rw [pow_succ', ih, ← mul_assoc, (Nat.cast_commute k.factorial _).symm.eq, mul_assoc,
      Finset.sum_mul, Finset.sum_congr rfl fun _ _ => Finset.mul_sum _ _ _, Finset.sum_comm]
    have hinner : ∀ t ∈ s.powersetCard k,
        ∑ i ∈ s, f i * P t = ∑ i ∈ s \ t, P (insert i t) := fun t _ => by
      rw [← Finset.sum_subset Finset.sdiff_subset fun i his hi => by
        have hit : i ∈ t := by simpa [his] using hi
        rw [show P t = P (insert i (t.erase i)) from
            Finset.noncommProd_congr (Finset.insert_erase hit).symm (fun _ _ => rfl) _,
          show P (insert i (t.erase i)) = f i * P (t.erase i) from
            Finset.noncommProd_insert_of_notMem _ _ _ _ (Finset.notMem_erase i t),
          ← mul_assoc, ← sq, hsq i his, zero_mul]]
      exact Finset.sum_congr rfl fun i hi =>
        (Finset.noncommProd_insert_of_notMem _ _ _ _ (Finset.mem_sdiff.mp hi).2).symm
    have hstep : ∑ t ∈ s.powersetCard k, ∑ i ∈ s \ t, P (insert i t) =
        ∑ u ∈ s.powersetCard (k + 1), ∑ _i ∈ u, P u := by
      rw [Finset.sum_sigma' (s.powersetCard k) (fun t => s \ t) fun t i => P (insert i t),
        Finset.sum_sigma' (s.powersetCard (k + 1)) (fun u => u) fun u _ => P u]
      refine Finset.sum_nbij' (fun p => ⟨insert p.2 p.1, p.2⟩) (fun q => ⟨q.1.erase q.2, q.2⟩)
        (fun p hp => by
          simp only [Finset.mem_sigma, Finset.mem_powersetCard, Finset.mem_sdiff] at hp ⊢
          exact ⟨⟨Finset.insert_subset hp.2.1 hp.1.1,
            by rw [Finset.card_insert_of_notMem hp.2.2, hp.1.2]⟩, Finset.mem_insert_self _ _⟩)
        (fun q hq => by
          simp only [Finset.mem_sigma, Finset.mem_powersetCard, Finset.mem_sdiff] at hq ⊢
          exact ⟨⟨(Finset.erase_subset _ _).trans hq.1.1,
            by rw [Finset.card_erase_of_mem hq.2, hq.1.2]; omega⟩,
            hq.1.1 hq.2, Finset.notMem_erase _ _⟩)
        (fun p hp => Sigma.ext (Finset.erase_insert (Finset.mem_sdiff.mp
          (Finset.mem_sigma.mp hp).2).2) (by simp))
        (fun q hq => Sigma.ext (Finset.insert_erase (Finset.mem_sigma.mp hq).2) (by simp))
        (fun _ _ => rfl)
    rw [Finset.sum_congr rfl hinner, hstep,
      Finset.sum_congr rfl fun u hu => by
        rw [Finset.sum_const, (Finset.mem_powersetCard.mp hu).2, nsmul_eq_mul],
      ← Finset.mul_sum, ← mul_assoc, ← Nat.cast_mul, mul_comm k.factorial, ← Nat.factorial_succ]

/-- For any nonempty finite type `ι`, summing over `(card ι - 1)`-element subsets is equivalent
to summing over erased singletons `univ.erase r`. -/
theorem Fintype.sum_powersetCard_card_sub_one {ι M : Type*} [Fintype ι] [Nonempty ι]
    [DecidableEq ι] [AddCommMonoid M] (g : Finset ι → M) :
    ∑ t ∈ (Finset.univ : Finset ι).powersetCard (Fintype.card ι - 1), g t =
      ∑ r : ι, g (Finset.univ.erase r) := by
  have himg : (Finset.univ : Finset ι).powersetCard (Fintype.card ι - 1) =
      Finset.univ.image fun r : ι => Finset.univ.erase r := by
    ext t
    simp only [Finset.mem_powersetCard, Finset.subset_univ, true_and, Finset.mem_image,
      Finset.mem_univ]
    refine ⟨fun ht => ?_, fun ⟨r, hr⟩ => by
      rw [← hr, Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ]⟩
    obtain ⟨r, hr⟩ := Finset.card_eq_one.mp (show tᶜ.card = 1 by
      have := Fintype.card_pos (α := ι); rw [Finset.card_compl, ht]; omega)
    exact ⟨r, Finset.ext fun x => by
      simpa using not_iff_comm.mp
        (show x ∉ t ↔ x = r by rw [← Finset.mem_compl, hr, Finset.mem_singleton])⟩
  rw [himg, Finset.sum_image fun r₁ _ r₂ _ h => (by
    simpa using (h ▸ Finset.notMem_erase r₂ Finset.univ :
      r₂ ∉ (Finset.univ : Finset ι).erase r₁) : r₂ = r₁).symm]

/-- Prime divisibility of high-order forward differences of filtered binomial-power products:
whenever every active index satisfies `d i < p ^ e` and `p ^ e ≤ m`, `p` divides the `m`-th
forward difference over `ℤ`. -/
theorem dvd_fwdDiff_iter_prod_choose_pow {ι : Type*} {p e m : ℕ} (hp : p.Prime)
    (s : Finset ι) (P : ι → Prop) [DecidablePred P] (d α : ι → ℕ)
    (hem : p ^ e ≤ m) (hd : ∀ i ∈ s, P i → d i < p ^ e) :
    (p : ℤ) ∣ (fwdDiff (1 : ℕ))^[m]
      (fun k => ∏ i ∈ s, (if P i then (k.choose (d i) : ℤ) else 0) ^ α i) 0 := by
  refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp ?_
  have hmap := AddMonoidHom.map_fwdDiff_iter (Int.castRingHom (ZMod p)).toAddMonoidHom 1
    (fun k => ∏ i ∈ s, (if P i then (k.choose (d i) : ℤ) else 0) ^ α i) m 0
  refine hmap.trans ?_
  refine fwdDiff_iter_eq_zero_of_periodic (Nat.one_le_pow e p hp.pos)
    (fun r hr0 hr x => by
      rw [nsmul_eq_mul, choose_prime_pow_eq_zero_of_natCast_eq_zero hp (ZMod.natCast_self p)
        e r hr0 hr, zero_mul]) (1 : ℕ) (fun k => ?_) hem 0
  simp only [RingHom.toAddMonoidHom_eq_coe, AddMonoidHom.coe_ofClass, map_prod, map_pow,
    smul_eq_mul, mul_one]
  refine Finset.prod_congr rfl fun i hi => congrArg (· ^ α i) ?_
  split_ifs with hPi
  · simp only [map_natCast]
    simpa [Nat.not_le.mpr (hd i hi hPi)] using natCast_choose_add_of_choose_eq_zero (R := ZMod p)
      (pow_ne_zero e hp.ne_zero)
      (choose_prime_pow_eq_zero_of_natCast_eq_zero hp (ZMod.natCast_self p) e) k (d i)
  · simp

end CombinatorialCongruences
