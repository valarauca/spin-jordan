module

public import OddPBarrier.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.GroupTheory.QuotientGroup.Finite

set_option linter.style.header false

/-!
# Gauss-Congruence Circularity Barrier and Frobenius-Twist Triviality

Formalizes two barriers from the odd-characteristic half-spin investigation:

1. **Gauss-congruence circularity** (`results/half-spin-oddp-gauss-reduction.md` §2 Step 1,
   Prop. 3.1 & Cor. 3.2, `57de803`, accepted in `papers/oddp-parity-note/oddp-parity-note.md` §7,
   `a392de0`):
   For any odd prime `p`, `N ≥ 1`, `q = p ^ N`, `q' = p ^ (N - 1)`, and any finite multiset `Z` of
   `2q`-th roots of unity in a characteristic-0 field `K`:
   * **Step 1 (sharper)** (`gauss_step1_even_nNeg`): if `Z.prod = 1` and `q` is odd, then
     `n_- = #{z ∈ Z : z^q = -1}` is even and `Φ(Z) ≡ |Z| [ZMOD 4]`.
   * **Prop. 3.1(a)** (`gauss_prop31_a`): `Φ(Z) = e_0(Z) + D_N(Z)`, where `e_0(Z)` counts roots
     with `z^{q'} = ±1` and `D_N(Z)` counts the top-layer roots (`z^q = ±1, z^{q'} ≠ ±1`).
   * **Prop. 3.1(b)** (`gauss_prop31_b`): if `Z` is stable under a subgroup `H ≤ (ZMod (2*q))ˣ`
     of order `(p - 1) * p ^ (N - 1) / g` (`g ∣ p - 1`), then for every `1 ≤ a ≤ N` the exact-order
     counts `n_a^+` and `n_a^-` are divisible by `(p - 1) / g * p ^ (a - 1)`, and at `a = N`
     `((p - 1) * p ^ (N - 1)) ∣ g * D_N(Z)`.
   * **Prop. 3.1(c)** (`gauss_prop31_c`): the cyclotomic trace of `∑_{z ∈ Z} z^{q'}` equals
     `p * e_0(Z) - Φ(Z)` identically.
   * **Prop. 3.1(d)** (`gauss_prop31_d`, `gauss_prop31_d_of_orbit`): for any orbit size `g`
     dividing `p - 1` and trace sum `S_{q/p}` satisfying `(p - 1) * S_{q/p} = g * (p * e_0 - Φ)`,
     we have `(p - 1) * (g * Φ - S_{q/p}) = g * p * D_N`, and for any `H`-stable multiset `Z` of
     `2q`-th roots of unity, `p^N ∣ (g * Φ(Z) - S_{q/p})` unconditionally.
   * **Cor. 3.2** (`gauss_cor32_circularity`): in `ℚ`, `T = S_{q/p} / g = (p * e_0 - Φ) / (p - 1)`
     is an exact affine function of `Φ` (with `T = Φ ↔ D_N = 0`), and for fixed `e_0`,
     `S_{q/p} mod p^N` and `Φ mod p^N` determine each other.

2. **Frobenius-twist triviality** (`COD-340`, `papers/oddp-parity-note/oddp-parity-note.md` §7,
   `a392de0`): over a field `K` of characteristic `p`, applying `frobenius K p` entrywise to the
   standard-basis matrix of `jordanBlock K d` — and hence to any direct sum of Jordan blocks in
   Jordan normal form — leaves it identically unchanged, because every entry is `0` or `1`.
-/

@[expose] public section

namespace OddPBarrier

open Module SpinJordan

section GaussCircularity

variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

/-- For an element `w : K` with `w ^ (2 * p) = 1` (`p` odd), the `Gal(ℚ(ζ_p)/ℚ)`-trace of `w`
is `(w ^ p) * ∑_{j = 1}^{p - 1} (w ^ (p + 1)) ^ j`. -/
def cyclotomicTrace (p : ℕ) (w : K) : K :=
  w ^ p * ∑ j ∈ Finset.Ico 1 p, (w ^ (p + 1)) ^ j

omit [CharZero K] in
/-- Exact value of `cyclotomicTrace p w` for any `2p`-th root of unity `w` (`p` odd):
`(p - 1) * w ^ p` when `w = ±1`, and `-w ^ p` otherwise. -/
theorem cyclotomicTrace_eq_of_pow_two_mul_eq_one {p : ℕ} (hp_odd : Odd p) {w : K}
    (hw : w ^ (2 * p) = 1) :
    cyclotomicTrace p w =
      if w = 1 ∨ w = -1 then ((p - 1 : ℕ) : K) * w ^ p else -(w ^ p) := by
  have hp_pos : 1 ≤ p := by rcases hp_odd with ⟨k, rfl⟩; omega
  have hwp_sq : (w ^ p) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm p 2]
    exact hw
  have hwp_pm : w ^ p = 1 ∨ w ^ p = -1 := sq_eq_one_iff.mp hwp_sq
  set ω : K := w ^ (p + 1)
  have hω_pow : ω ^ p = 1 := by
    dsimp [ω]
    rw [← pow_mul]
    have hmul : (p + 1) * p = 2 * p * ((p + 1) / 2) := by
      rcases hp_odd with ⟨k, rfl⟩
      have : (2 * k + 1 + 1) / 2 = k + 1 := by omega
      rw [this]; ring
    rw [hmul, pow_mul, hw, one_pow]
  have hω_iff : ω = 1 ↔ w = 1 ∨ w = -1 := by
    constructor
    · intro hω1
      have hmul : w = w ^ p := by
        calc w = w * 1 := (mul_one w).symm
          _ = w * (w ^ p) ^ 2 := by rw [hwp_sq]
          _ = ω * w ^ p := by dsimp [ω]; ring
          _ = 1 * w ^ p := by rw [hω1]
          _ = w ^ p := one_mul _
      rw [hmul]
      exact hwp_pm
    · rintro (rfl | rfl)
      · simp [ω]
      · dsimp [ω]
        have heven : Even (p + 1) := hp_odd.add_one
        exact heven.neg_one_pow
  by_cases hpm : w = 1 ∨ w = -1
  · simp only [hpm, ↓reduceIte, cyclotomicTrace]
    have hω1 : ω = 1 := hω_iff.mpr hpm
    have hsum : ∑ j ∈ Finset.Ico 1 p, ω ^ j = ((p - 1 : ℕ) : K) := by
      simp [hω1]
    rw [hsum, mul_comm]
  · simp only [hpm, ↓reduceIte, cyclotomicTrace]
    have hωne : ω ≠ 1 := fun h ↦ hpm (hω_iff.mp h)
    have hgeom : (ω - 1) * ∑ j ∈ Finset.range p, ω ^ j = 0 := by
      rw [mul_comm, geom_sum_mul, hω_pow, sub_self]
    have hsum0 : ∑ j ∈ Finset.range p, ω ^ j = 0 :=
      (mul_eq_zero.mp hgeom).resolve_left (sub_ne_zero.mpr hωne)
    have hsplit : ∑ j ∈ Finset.range p, ω ^ j = 1 + ∑ j ∈ Finset.Ico 1 p, ω ^ j := by
      have h0 : (0 : ℕ) ∈ Finset.range p := Finset.mem_range.mpr hp_pos
      rw [← Finset.add_sum_erase _ _ h0, pow_zero]
      congr 1
      refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
      ext j
      simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_Ico]
      omega
    have hsum : ∑ j ∈ Finset.Ico 1 p, ω ^ j = -1 := by
      rw [hsplit] at hsum0
      exact eq_neg_of_add_eq_zero_right hsum0
    rw [hsum, mul_neg_one]

/-- Integer count `Φ(Z) = #{z ∈ Z : z^q = 1} - #{z ∈ Z : z^q = -1}`. -/
noncomputable def rootPhi (q : ℕ) (Z : Multiset K) : ℤ :=
  ((Z.filter fun z ↦ z ^ q = 1).card : ℤ) - ((Z.filter fun z ↦ z ^ q = -1).card : ℤ)

/-- Integer count `e_0(Z) = #{z ∈ Z : z^{q'} = 1} - #{z ∈ Z : z^{q'} = -1}`. -/
noncomputable def rootE0 (q' : ℕ) (Z : Multiset K) : ℤ :=
  ((Z.filter fun z ↦ z ^ q' = 1).card : ℤ) - ((Z.filter fun z ↦ z ^ q' = -1).card : ℤ)

/-- Top-layer difference `D_N(Z) = #{z : z^q = 1, z^{q'} ≠ 1} - #{z : z^q = -1, z^{q'} ≠ -1}`. -/
noncomputable def rootDN (q q' : ℕ) (Z : Multiset K) : ℤ :=
  ((Z.filter fun z ↦ z ^ q = 1 ∧ z ^ q' ≠ 1).card : ℤ) -
    ((Z.filter fun z ↦ z ^ q = -1 ∧ z ^ q' ≠ -1).card : ℤ)

/-- **Proposition 3.1(a)** (`results/half-spin-oddp-gauss-reduction.md` §3, `57de803`):
for odd `p`, `q = p * q'`, and any finite multiset `Z` of `2q`-th roots of unity,
`Φ(Z) = e_0(Z) + D_N(Z)` and `((Φ(Z) : ℤ) : K) = ∑_{z ∈ Z} z ^ q`. -/
theorem gauss_prop31_a {p q' : ℕ} (hp_odd : Odd p) (Z : Multiset K)
    (hZ : ∀ z ∈ Z, z ^ (2 * (p * q')) = 1) :
    rootPhi (p * q') Z = rootE0 q' Z + rootDN (p * q') q' Z ∧
      ((rootPhi (p * q') Z : ℤ) : K) = (Z.map fun z ↦ z ^ (p * q')).sum := by
  have h1_imp : ∀ z : K, z ^ q' = 1 → z ^ (p * q') = 1 := fun z hz ↦ by
    rw [mul_comm, pow_mul, hz, one_pow]
  have hm1_imp : ∀ z : K, z ^ q' = -1 → z ^ (p * q') = -1 := fun z hz ↦ by
    rw [mul_comm, pow_mul, hz, hp_odd.neg_one_pow]
  have hpos_split : (Z.filter fun z ↦ z ^ (p * q') = 1).card =
      (Z.filter fun z ↦ z ^ q' = 1).card +
      (Z.filter fun z ↦ z ^ (p * q') = 1 ∧ z ^ q' ≠ 1).card := by
    have hcard := Multiset.filter_add_not (p := fun z : K ↦ z ^ q' = 1)
      (Z.filter fun z ↦ z ^ (p * q') = 1)
    have h1 : (Z.filter fun z ↦ z ^ (p * q') = 1).filter (fun z ↦ z ^ q' = 1) =
        Z.filter (fun z ↦ z ^ q' = 1) := by
      rw [Multiset.filter_filter]
      refine Multiset.filter_congr fun z _ ↦ ⟨fun h ↦ h.1, fun h ↦ ⟨h, h1_imp z h⟩⟩
    have h2 : (Z.filter fun z ↦ z ^ (p * q') = 1).filter (fun z ↦ ¬ z ^ q' = 1) =
        Z.filter (fun z ↦ z ^ (p * q') = 1 ∧ z ^ q' ≠ 1) := by
      rw [Multiset.filter_filter]
      exact Multiset.filter_congr fun _ _ ↦ and_comm
    rw [h1, h2] at hcard
    simpa [Multiset.card_add] using (congrArg Multiset.card hcard).symm
  have hneg_split : (Z.filter fun z ↦ z ^ (p * q') = -1).card =
      (Z.filter fun z ↦ z ^ q' = -1).card +
      (Z.filter fun z ↦ z ^ (p * q') = -1 ∧ z ^ q' ≠ -1).card := by
    have hcard := Multiset.filter_add_not (p := fun z : K ↦ z ^ q' = -1)
      (Z.filter fun z ↦ z ^ (p * q') = -1)
    have h1 : (Z.filter fun z ↦ z ^ (p * q') = -1).filter (fun z ↦ z ^ q' = -1) =
        Z.filter (fun z ↦ z ^ q' = -1) := by
      rw [Multiset.filter_filter]
      refine Multiset.filter_congr fun z _ ↦ ⟨fun h ↦ h.1, fun h ↦ ⟨h, hm1_imp z h⟩⟩
    have h2 : (Z.filter fun z ↦ z ^ (p * q') = -1).filter (fun z ↦ ¬ z ^ q' = -1) =
        Z.filter (fun z ↦ z ^ (p * q') = -1 ∧ z ^ q' ≠ -1) := by
      rw [Multiset.filter_filter]
      exact Multiset.filter_congr fun _ _ ↦ and_comm
    rw [h1, h2] at hcard
    simpa [Multiset.card_add] using (congrArg Multiset.card hcard).symm
  refine ⟨?_, ?_⟩
  · dsimp [rootPhi, rootE0, rootDN]
    rw [hpos_split, hneg_split]
    push_cast
    ring
  · have hsum_split : Z = Z.filter (fun z ↦ z ^ (p * q') = 1) +
        Z.filter (fun z ↦ z ^ (p * q') = -1) := by
      have h := Multiset.filter_add_not (p := fun z : K ↦ z ^ (p * q') = 1) Z
      have hneg : Z.filter (fun z ↦ ¬ z ^ (p * q') = 1) =
          Z.filter (fun z ↦ z ^ (p * q') = -1) := by
        refine Multiset.filter_congr fun z hz ↦ ?_
        have hsq : (z ^ (p * q')) ^ 2 = 1 := by
          rw [← pow_mul, mul_comm _ 2]
          exact hZ z hz
        rcases sq_eq_one_iff.mp hsq with h1 | hm1
        · constructor
          · intro hne; exact absurd h1 hne
          · intro h1'; exfalso
            have : (1 : K) = -1 := h1.symm.trans h1'
            have : (2 : K) = 0 := by linear_combination this
            exact two_ne_zero this
        · constructor
          · intro _; exact hm1
          · intro _ h1
            have : (1 : K) = -1 := h1.symm.trans hm1
            have : (2 : K) = 0 := by linear_combination this
            exact two_ne_zero this
      rw [← hneg]
      exact h.symm
    conv_rhs => rw [hsum_split]
    rw [Multiset.map_add, Multiset.sum_add]
    have hs1 : ((Z.filter fun z ↦ z ^ (p * q') = 1).map fun z ↦ z ^ (p * q')).sum =
        ((Z.filter fun z ↦ z ^ (p * q') = 1).card : K) := by
      have heq : (Z.filter fun z ↦ z ^ (p * q') = 1).map (fun z ↦ z ^ (p * q')) =
          (Z.filter fun z ↦ z ^ (p * q') = 1).map (fun _ ↦ (1 : K)) :=
        Multiset.map_congr rfl fun z hz ↦ (Multiset.mem_filter.mp hz).2
      rw [heq, Multiset.map_const', Multiset.sum_replicate, nsmul_eq_mul, mul_one]
    have hs2 : ((Z.filter fun z ↦ z ^ (p * q') = -1).map fun z ↦ z ^ (p * q')).sum =
        -(((Z.filter fun z ↦ z ^ (p * q') = -1).card : K)) := by
      have heq : (Z.filter fun z ↦ z ^ (p * q') = -1).map (fun z ↦ z ^ (p * q')) =
          (Z.filter fun z ↦ z ^ (p * q') = -1).map (fun _ ↦ (-1 : K)) :=
        Multiset.map_congr rfl fun z hz ↦ (Multiset.mem_filter.mp hz).2
      rw [heq, Multiset.map_const', Multiset.sum_replicate, nsmul_eq_mul, mul_neg_one]
    rw [hs1, hs2]
    dsimp [rootPhi]
    push_cast
    ring

/-- **Proposition 3.1(c)** (`results/half-spin-oddp-gauss-reduction.md` §3, `57de803`):
for odd `p`, `q = p * q'`, and any finite multiset `Z` of `2q`-th roots of unity,
`∑_{z ∈ Z} Tr_{ℚ(ζ_p)/ℚ}(z^{q'}) = p * e_0(Z) - Φ(Z)`. -/
theorem gauss_prop31_c {p q' : ℕ} (hp_odd : Odd p) (Z : Multiset K)
    (hZ : ∀ z ∈ Z, z ^ (2 * (p * q')) = 1) :
    (Z.map fun z ↦ cyclotomicTrace p (z ^ q')).sum =
      (((p : ℤ) * rootE0 q' Z - rootPhi (p * q') Z : ℤ) : K) := by
  have hp_pos : 1 ≤ p := by rcases hp_odd with ⟨k, rfl⟩; omega
  have hsplit : Z = Z.filter (fun z ↦ z ^ q' = 1 ∨ z ^ q' = -1) +
      Z.filter (fun z ↦ ¬ (z ^ q' = 1 ∨ z ^ q' = -1)) :=
    (Multiset.filter_add_not _ Z).symm
  have hterm : ∀ z ∈ Z, cyclotomicTrace p (z ^ q') =
      if z ^ q' = 1 ∨ z ^ q' = -1 then ((p - 1 : ℕ) : K) * z ^ (p * q') else -(z ^ (p * q')) := by
    intro z hz
    have hpow : (z ^ q') ^ (2 * p) = 1 := by
      rw [← pow_mul]
      have : q' * (2 * p) = 2 * (p * q') := by ring
      rw [this]
      exact hZ z hz
    have htr := cyclotomicTrace_eq_of_pow_two_mul_eq_one hp_odd hpow
    rw [← pow_mul, mul_comm q' p] at htr
    exact htr
  have hmap : Z.map (fun z ↦ cyclotomicTrace p (z ^ q')) =
      Z.map (fun z ↦ if z ^ q' = 1 ∨ z ^ q' = -1 then
        ((p : K) * z ^ (p * q') - z ^ (p * q')) else -(z ^ (p * q'))) := by
    refine Multiset.map_congr rfl fun z hz ↦ ?_
    rw [hterm z hz]
    by_cases hpm : z ^ q' = 1 ∨ z ^ q' = -1
    · simp only [hpm, ↓reduceIte, Nat.cast_sub hp_pos, Nat.cast_one]
      ring
    · simp only [hpm, ↓reduceIte]
  rw [hmap]
  have hlin : (Z.map fun z ↦ if z ^ q' = 1 ∨ z ^ q' = -1 then
        ((p : K) * z ^ (p * q') - z ^ (p * q')) else -(z ^ (p * q'))).sum =
      (p : K) * ((Z.filter fun z ↦ z ^ q' = 1 ∨ z ^ q' = -1).map fun z ↦ z ^ (p * q')).sum -
      (Z.map fun z ↦ z ^ (p * q')).sum := by
    have hadd : ∀ z : K,
        (if z ^ q' = 1 ∨ z ^ q' = -1 then
          ((p : K) * z ^ (p * q') - z ^ (p * q')) else -(z ^ (p * q'))) =
        (if z ^ q' = 1 ∨ z ^ q' = -1 then (p : K) * z ^ (p * q') else 0) + -(z ^ (p * q')) := by
      intro z; by_cases h : z ^ q' = 1 ∨ z ^ q' = -1 <;> simp [h, sub_eq_add_neg]
    have hsum_add : ∀ (S : Multiset K) (f g : K → K),
        (S.map fun z ↦ f z + g z).sum = (S.map f).sum + (S.map g).sum := by
      intro S f g
      induction S using Multiset.induction_on with
      | empty => simp
      | cons a s ih => simp [ih]; ring
    have hsum_neg : ∀ (S : Multiset K) (f : K → K),
        (S.map fun z ↦ -(f z)).sum = -(S.map f).sum := by
      intro S f
      induction S using Multiset.induction_on with
      | empty => simp
      | cons a s ih => simp [ih]; ring
    simp_rw [hadd]
    rw [hsum_add, hsum_neg, ← sub_eq_add_neg]
    congr 1
    conv_lhs => rw [hsplit]
    rw [Multiset.map_add, Multiset.sum_add]
    have h1 : ((Z.filter fun z ↦ z ^ q' = 1 ∨ z ^ q' = -1).map fun z ↦
          if z ^ q' = 1 ∨ z ^ q' = -1 then (p : K) * z ^ (p * q') else 0).sum =
        (p : K) * ((Z.filter fun z ↦ z ^ q' = 1 ∨ z ^ q' = -1).map fun z ↦ z ^ (p * q')).sum := by
      have heq : (Z.filter fun z ↦ z ^ q' = 1 ∨ z ^ q' = -1).map (fun z ↦
            if z ^ q' = 1 ∨ z ^ q' = -1 then (p : K) * z ^ (p * q') else 0) =
          ((Z.filter fun z ↦ z ^ q' = 1 ∨ z ^ q' = -1).map fun z ↦ z ^ (p * q')).map
            (fun x ↦ (p : K) * x) := by
        rw [Multiset.map_map]
        refine Multiset.map_congr rfl fun z hz ↦ ?_
        simp [(Multiset.mem_filter.mp hz).2]
      rw [heq, Multiset.sum_map_mul_left, Multiset.map_id']
    have h2 : ((Z.filter fun z ↦ ¬ (z ^ q' = 1 ∨ z ^ q' = -1)).map fun z ↦
          if z ^ q' = 1 ∨ z ^ q' = -1 then (p : K) * z ^ (p * q') else 0).sum = 0 := by
      have heq : (Z.filter fun z ↦ ¬ (z ^ q' = 1 ∨ z ^ q' = -1)).map (fun z ↦
            if z ^ q' = 1 ∨ z ^ q' = -1 then (p : K) * z ^ (p * q') else 0) =
          (Z.filter fun z ↦ ¬ (z ^ q' = 1 ∨ z ^ q' = -1)).map (fun _ ↦ (0 : K)) := by
        refine Multiset.map_congr rfl fun z hz ↦ ?_
        simp [(Multiset.mem_filter.mp hz).2]
      rw [heq, Multiset.map_const', Multiset.sum_replicate, smul_zero]
    rw [h1, h2, add_zero]
  rw [hlin, ← (gauss_prop31_a hp_odd Z hZ).2]
  have he0_eq : ((Z.filter fun z ↦ z ^ q' = 1 ∨ z ^ q' = -1).map fun z ↦ z ^ (p * q')).sum =
      ((rootE0 q' Z : ℤ) : K) := by
    let Z0 := Z.filter fun z ↦ z ^ q' = 1 ∨ z ^ q' = -1
    have hZ0 : Z0 = Z.filter (fun z ↦ z ^ q' = 1) + Z.filter (fun z ↦ z ^ q' = -1) := by
      have h := Multiset.filter_add_not (p := fun z : K ↦ z ^ q' = 1) Z0
      have h1 : Z0.filter (fun z ↦ z ^ q' = 1) = Z.filter (fun z ↦ z ^ q' = 1) := by
        dsimp [Z0]
        rw [Multiset.filter_filter]
        refine Multiset.filter_congr fun z _ ↦ ⟨fun h ↦ h.1, fun h ↦ ⟨h, Or.inl h⟩⟩
      have h2 : Z0.filter (fun z ↦ ¬ z ^ q' = 1) = Z.filter (fun z ↦ z ^ q' = -1) := by
        dsimp [Z0]
        rw [Multiset.filter_filter]
        refine Multiset.filter_congr fun z _ ↦ ?_
        constructor
        · rintro ⟨hne, h1 | hm1⟩
          · exact absurd h1 hne
          · exact hm1
        · intro hm1
          refine ⟨fun h1 ↦ ?_, Or.inr hm1⟩
          have : (1 : K) = -1 := h1.symm.trans hm1
          have : (2 : K) = 0 := by linear_combination this
          exact two_ne_zero this
      rw [h1, h2] at h
      exact h.symm
    change (Z0.map fun z ↦ z ^ (p * q')).sum = _
    rw [hZ0, Multiset.map_add, Multiset.sum_add]
    have hs1 : ((Z.filter fun z ↦ z ^ q' = 1).map fun z ↦ z ^ (p * q')).sum =
        ((Z.filter fun z ↦ z ^ q' = 1).card : K) := by
      have heq : (Z.filter fun z ↦ z ^ q' = 1).map (fun z ↦ z ^ (p * q')) =
          (Z.filter fun z ↦ z ^ q' = 1).map (fun _ ↦ (1 : K)) :=
        Multiset.map_congr rfl fun z hz ↦ by
          rw [mul_comm, pow_mul, (Multiset.mem_filter.mp hz).2, one_pow]
      rw [heq, Multiset.map_const', Multiset.sum_replicate, nsmul_eq_mul, mul_one]
    have hs2 : ((Z.filter fun z ↦ z ^ q' = -1).map fun z ↦ z ^ (p * q')).sum =
        -(((Z.filter fun z ↦ z ^ q' = -1).card : K)) := by
      have heq : (Z.filter fun z ↦ z ^ q' = -1).map (fun z ↦ z ^ (p * q')) =
          (Z.filter fun z ↦ z ^ q' = -1).map (fun _ ↦ (-1 : K)) :=
        Multiset.map_congr rfl fun z hz ↦ by
          rw [mul_comm, pow_mul, (Multiset.mem_filter.mp hz).2, hp_odd.neg_one_pow]
      rw [heq, Multiset.map_const', Multiset.sum_replicate, nsmul_eq_mul, mul_neg_one]
    rw [hs1, hs2]
    dsimp [rootE0]
    push_cast
    ring
  rw [he0_eq]
  push_cast
  ring

/-- **Proposition 3.1(d) & Tautological Gauss Congruence**
(`results/half-spin-oddp-gauss-reduction.md` §3, `57de803`):
if `Φ = e_0 + D_N` and `(p - 1) * S_{q/p} = g * (p * e_0 - Φ)`, then:
1. `(p - 1) * (g * Φ - S_{q/p}) = g * p * D_N`, and
2. orbit divisibility `((p - 1) * p ^ (N - 1)) ∣ g * D_N` (which holds for every Galois-stable
   multiset in `μ_{2q}`) automatically implies the Gauss congruence `p ^ N ∣ (g * Φ - S_{q/p})`. -/
theorem gauss_prop31_d {p N g : ℕ} (hp : 2 ≤ p) (hN : 1 ≤ N)
    {Φ e₀ D_N S_prev : ℤ}
    (hPhi : Φ = e₀ + D_N)
    (hS : ((p : ℤ) - 1) * S_prev = (g : ℤ) * ((p : ℤ) * e₀ - Φ)) :
    ((p : ℤ) - 1) * ((g : ℤ) * Φ - S_prev) = (g : ℤ) * (p : ℤ) * D_N ∧
      ((((p : ℤ) - 1) * (p : ℤ) ^ (N - 1)) ∣ ((g : ℤ) * D_N) →
        ((p : ℤ) ^ N) ∣ ((g : ℤ) * Φ - S_prev)) := by
  have hdiff : ((p : ℤ) - 1) * ((g : ℤ) * Φ - S_prev) = (g : ℤ) * (p : ℤ) * D_N := by
    calc ((p : ℤ) - 1) * ((g : ℤ) * Φ - S_prev)
        = ((p : ℤ) - 1) * ((g : ℤ) * Φ) - ((p : ℤ) - 1) * S_prev := by ring
      _ = ((p : ℤ) - 1) * ((g : ℤ) * Φ) - (g : ℤ) * ((p : ℤ) * e₀ - Φ) := by rw [hS]
      _ = (g : ℤ) * (p : ℤ) * (Φ - e₀) := by ring
      _ = (g : ℤ) * (p : ℤ) * D_N := by rw [hPhi]; ring
  refine ⟨hdiff, ?_⟩
  rintro ⟨c, hc⟩
  have hp1_ne : ((p : ℤ) - 1) ≠ 0 := by omega
  have hpow : (p : ℤ) * (p : ℤ) ^ (N - 1) = (p : ℤ) ^ N := by
    conv_rhs => rw [← Nat.sub_add_cancel hN, pow_succ']
  have hmul : ((p : ℤ) - 1) * ((g : ℤ) * Φ - S_prev) = ((p : ℤ) - 1) * ((p : ℤ) ^ N * c) := by
    calc ((p : ℤ) - 1) * ((g : ℤ) * Φ - S_prev)
        = (p : ℤ) * ((g : ℤ) * D_N) := by rw [hdiff]; ring
      _ = (p : ℤ) * (((p : ℤ) - 1) * (p : ℤ) ^ (N - 1) * c) := by rw [hc]
      _ = ((p : ℤ) - 1) * (((p : ℤ) * (p : ℤ) ^ (N - 1)) * c) := by ring
      _ = ((p : ℤ) - 1) * ((p : ℤ) ^ N * c) := by rw [hpow]
  exact ⟨c, mul_left_cancel₀ hp1_ne hmul⟩

/-- **Corollary 3.2 (Circularity of the Gauss-congruence reduction)**
(`results/half-spin-oddp-gauss-reduction.md` §3, `57de803`):
1. In `ℚ`, `T = S_{q/p} / g` is an exact affine function of `Φ`: `T = (p * e_0 - Φ) / (p - 1)`,
   and `T = Φ ↔ D_N = 0`.
2. For fixed `e_0` and any prime `p` with `g ∣ p - 1` (`g ≥ 1`), two candidate values `Φ₁, Φ₂`
   give congruent orbit traces `S₁ ≡ S₂ (mod p^N)` if and only if `Φ₁ ≡ Φ₂ (mod p^N)`. Thus
   knowing `T mod p^N` is algebraically equivalent to already knowing `Φ mod p^N`. -/
theorem gauss_cor32_circularity {p N g : ℕ} (hp : p.Prime) (hg_pos : 0 < g) (hg_dvd : g ∣ p - 1)
    {Φ e₀ D_N S_prev : ℤ}
    (hPhi : Φ = e₀ + D_N)
    (hS : ((p : ℤ) - 1) * S_prev = (g : ℤ) * ((p : ℤ) * e₀ - Φ)) :
    ((S_prev : ℚ) / (g : ℚ) = ((p : ℚ) * (e₀ : ℚ) - (Φ : ℚ)) / ((p : ℚ) - 1)) ∧
      ((S_prev : ℚ) / (g : ℚ) = (Φ : ℚ) ↔ D_N = 0) ∧
      (∀ Φ₁ Φ₂ S₁ S₂ : ℤ,
        ((p : ℤ) - 1) * S₁ = (g : ℤ) * ((p : ℤ) * e₀ - Φ₁) →
        ((p : ℤ) - 1) * S₂ = (g : ℤ) * ((p : ℤ) * e₀ - Φ₂) →
        (((p : ℤ) ^ N) ∣ (S₁ - S₂) ↔ ((p : ℤ) ^ N) ∣ (Φ₁ - Φ₂))) := by
  have hp2 : 2 ≤ p := hp.two_le
  have hp1_q : ((p : ℚ) - 1) ≠ 0 := by
    have : (1 : ℚ) < (p : ℚ) := by exact_mod_cast hp.one_lt
    linarith
  have hg_q : (g : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hg_pos.ne'
  have hS_q : ((p : ℚ) - 1) * (S_prev : ℚ) = (g : ℚ) * ((p : ℚ) * (e₀ : ℚ) - (Φ : ℚ)) := by
    exact_mod_cast hS
  have hT : (S_prev : ℚ) / (g : ℚ) = ((p : ℚ) * (e₀ : ℚ) - (Φ : ℚ)) / ((p : ℚ) - 1) := by
    rw [div_eq_div_iff hg_q hp1_q]
    linarith
  refine ⟨hT, ?_, ?_⟩
  · rw [hT, div_eq_iff hp1_q]
    have hPhi_q : (Φ : ℚ) = (e₀ : ℚ) + (D_N : ℚ) := by exact_mod_cast hPhi
    have hp_q : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    constructor
    · intro h
      have h0 : (p : ℚ) * (D_N : ℚ) = 0 := by linear_combination -(h + (p : ℚ) * hPhi_q)
      have hDq : (D_N : ℚ) = 0 := (mul_eq_zero.mp h0).resolve_left hp_q
      exact_mod_cast hDq
    · intro h0
      rw [h0, Int.cast_zero, add_zero] at hPhi_q
      rw [hPhi_q]
      ring
  · intro Φ₁ Φ₂ S₁ S₂ hS₁ hS₂
    have hsub : ((p : ℤ) - 1) * (S₁ - S₂) = -(g : ℤ) * (Φ₁ - Φ₂) := by linarith
    have hcop_p1 : IsCoprime ((p : ℤ) ^ N) ((p : ℤ) - 1) := by
      have h1 : IsCoprime (p : ℤ) ((p : ℤ) - 1) := ⟨1, -1, by ring⟩
      exact h1.pow_left
    have hcop_g : IsCoprime ((p : ℤ) ^ N) (g : ℤ) := by
      obtain ⟨k, hk⟩ := hg_dvd
      have hgk : (g : ℤ) * (k : ℤ) = (p : ℤ) - 1 := by
        have : (g * k : ℕ) = p - 1 := hk.symm
        omega
      have hcop_gk : IsCoprime ((p : ℤ) ^ N) ((g : ℤ) * (k : ℤ)) := by rwa [hgk]
      exact hcop_gk.of_mul_right_left
    constructor
    · intro hdiv
      have hmul : ((p : ℤ) ^ N) ∣ (-(g : ℤ) * (Φ₁ - Φ₂)) := by
        rw [← hsub]
        exact dvd_mul_of_dvd_right hdiv _
      rw [neg_mul] at hmul
      exact hcop_g.dvd_of_dvd_mul_left (dvd_neg.mp hmul)
    · intro hdiv
      have hmul : ((p : ℤ) ^ N) ∣ (((p : ℤ) - 1) * (S₁ - S₂)) := by
        rw [hsub]
        exact dvd_mul_of_dvd_right hdiv _
      exact hcop_p1.dvd_of_dvd_mul_left hmul

/-- **Step 1 (sharper)** (`results/half-spin-oddp-gauss-reduction.md` §2 Step 1, `57de803`):
for odd `q` and any finite multiset `Z` of `2q`-th roots of unity in a characteristic-0 field `K`
with `Z.prod = 1`, the count `n_- = #{z ∈ Z : z ^ q = -1}` is even and `Φ(Z) ≡ |Z| [ZMOD 4]`. -/
theorem gauss_step1_even_nNeg {q : ℕ} (Z : Multiset K)
    (hZ : ∀ z ∈ Z, z ^ (2 * q) = 1) (hprod : Z.prod = 1) :
    Even (Z.filter fun z ↦ z ^ q = -1).card ∧
      rootPhi q Z ≡ (Z.card : ℤ) [ZMOD 4] := by
  have hsplit : Z = Z.filter (fun z ↦ z ^ q = 1) + Z.filter (fun z ↦ z ^ q = -1) := by
    have h := Multiset.filter_add_not (p := fun z : K ↦ z ^ q = 1) Z
    have hneg : Z.filter (fun z ↦ ¬ z ^ q = 1) = Z.filter (fun z ↦ z ^ q = -1) := by
      refine Multiset.filter_congr fun z hz ↦ ?_
      have hsq : (z ^ q) ^ 2 = 1 := by rw [← pow_mul, mul_comm q 2]; exact hZ z hz
      rcases sq_eq_one_iff.mp hsq with h1 | hm1
      · constructor
        · intro hne; exact absurd h1 hne
        · intro h1'; exfalso
          have : (2 : K) = 0 := by linear_combination h1.symm.trans h1'
          exact two_ne_zero this
      · exact ⟨fun _ ↦ hm1, fun _ h1 ↦
          two_ne_zero (α := K) (by linear_combination h1.symm.trans hm1)⟩
    rw [← hneg]; exact h.symm
  have hpow : (Z.map fun z ↦ z ^ q).prod = 1 := by
    rw [Multiset.prod_map_pow, Multiset.map_id', hprod, one_pow]
  have hneg_pow : (-1 : K) ^ (Z.filter fun z ↦ z ^ q = -1).card = 1 := by
    rw [hsplit, Multiset.map_add, Multiset.prod_add] at hpow
    have h1 : ((Z.filter fun z ↦ z ^ q = 1).map fun z ↦ z ^ q).prod = 1 := by
      have heq : (Z.filter fun z ↦ z ^ q = 1).map (fun z ↦ z ^ q) =
          (Z.filter fun z ↦ z ^ q = 1).map (fun _ ↦ (1 : K)) :=
        Multiset.map_congr rfl fun z hz ↦ (Multiset.mem_filter.mp hz).2
      rw [heq, Multiset.map_const', Multiset.prod_replicate, one_pow]
    have h2 : ((Z.filter fun z ↦ z ^ q = -1).map fun z ↦ z ^ q).prod =
        (-1 : K) ^ (Z.filter fun z ↦ z ^ q = -1).card := by
      have heq : (Z.filter fun z ↦ z ^ q = -1).map (fun z ↦ z ^ q) =
          (Z.filter fun z ↦ z ^ q = -1).map (fun _ ↦ (-1 : K)) :=
        Multiset.map_congr rfl fun z hz ↦ (Multiset.mem_filter.mp hz).2
      rw [heq, Multiset.map_const', Multiset.prod_replicate]
    rw [h1, h2, one_mul] at hpow
    exact hpow
  have heven : Even (Z.filter fun z ↦ z ^ q = -1).card := by
    by_contra hnot
    have hodd : Odd (Z.filter fun z ↦ z ^ q = -1).card := Nat.not_even_iff_odd.mp hnot
    rw [hodd.neg_one_pow] at hneg_pow
    exact two_ne_zero (by linear_combination -hneg_pow : (2 : K) = 0)
  refine ⟨heven, ?_⟩
  obtain ⟨k, hk⟩ := heven
  have hcard : Z.card = (Z.filter fun z ↦ z ^ q = 1).card + (Z.filter fun z ↦ z ^ q = -1).card := by
    conv_lhs => rw [hsplit]
    rw [Multiset.card_add]
  rw [Int.modEq_iff_dvd]
  refine ⟨(k : ℤ), ?_⟩
  dsimp [rootPhi]
  rw [hcard, hk]
  push_cast
  ring

private lemma card_ker_unitsMap_two_mul_prime_pow {p N a : ℕ} [Fact p.Prime]
    (ha : 1 ≤ a) (haN : a ≤ N) :
    let hm : 2 * p ^ a ∣ 2 * p ^ N := Nat.mul_dvd_mul_left 2 (Nat.pow_dvd_pow p haN)
    let π : (ZMod (2 * p ^ N))ˣ →* (ZMod (2 * p ^ a))ˣ :=
      Units.map (ZMod.castHom hm (ZMod (2 * p ^ a))).toMonoidHom
    Nat.card (MonoidHom.ker π) = p ^ (N - a) := by
  intro hm π
  have hp : p.Prime := Fact.out
  have hpa_pos : 0 < p ^ a := pow_pos hp.pos a
  have h2pa_gt1 : 1 < 2 * p ^ a := by have := hp.two_le; nlinarith [Nat.pow_pos hp.pos (n := a)]
  have hmul : 2 * p ^ N = (2 * p ^ a) * p ^ (N - a) := by
    rw [mul_assoc, ← pow_add, Nat.add_sub_cancel' haN]
  have : NeZero (2 * p ^ N) := ⟨mul_ne_zero (by decide) (pow_ne_zero N hp.ne_zero)⟩
  have : NeZero (2 * p ^ a) := ⟨mul_ne_zero (by decide) (pow_ne_zero a hp.ne_zero)⟩
  have hcop_mk : ∀ k : Fin (p ^ (N - a)), Nat.Coprime (1 + k.1 * (2 * p ^ a)) (2 * p ^ N) := by
    intro k
    refine Nat.Coprime.mul_right ?_ ?_
    · rw [Nat.coprime_comm]
      exact Nat.prime_two.coprime_iff_not_dvd.mpr fun h2 ↦ by
        have h2' : 2 ∣ k.1 * (2 * p ^ a) := dvd_mul_of_dvd_right (dvd_mul_right 2 (p ^ a)) k.1
        have h1 : 2 ∣ 1 := (Nat.dvd_add_left h2').mp h2
        exact absurd (Nat.le_of_dvd one_pos h1) (by decide)
    · refine Nat.Coprime.pow_right N ?_
      rw [Nat.coprime_comm]
      exact hp.coprime_iff_not_dvd.mpr fun hpd ↦ by
        have hp_pa : p ∣ p ^ a := dvd_pow_self p (by omega)
        have hp' : p ∣ k.1 * (2 * p ^ a) :=
          dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hp_pa 2) k.1
        have h1 : p ∣ 1 := (Nat.dvd_add_left hp').mp hpd
        exact hp.not_dvd_one h1
  let e : MonoidHom.ker π ≃ Fin (p ^ (N - a)) :=
    { toFun := fun u ↦ ⟨(u.1 : ZMod (2 * p ^ N)).val / (2 * p ^ a), by
        have hlt : (u.1 : ZMod (2 * p ^ N)).val < (2 * p ^ a) * p ^ (N - a) :=
          hmul ▸ ZMod.val_lt (u.1 : ZMod (2 * p ^ N))
        exact Nat.div_lt_of_lt_mul (mul_comm (2 * p ^ a) _ ▸ hlt)⟩
      invFun := fun k ↦
        ⟨ZMod.unitOfCoprime (1 + k.1 * (2 * p ^ a)) (hcop_mk k), by
          rw [MonoidHom.mem_ker]
          apply Units.ext
          change ZMod.castHom hm (ZMod (2 * p ^ a))
              (((1 + k.1 * (2 * p ^ a) : ℕ) : ZMod (2 * p ^ N))) = 1
          rw [map_natCast]
          simp [Nat.cast_add, Nat.cast_mul]⟩
      left_inv := fun u ↦ by
        apply Subtype.ext; apply Units.ext
        simp only [ZMod.coe_unitOfCoprime]
        have hu_ker : ZMod.castHom hm (ZMod (2 * p ^ a)) (u.1 : ZMod (2 * p ^ N)) = 1 :=
          congrArg Units.val (MonoidHom.mem_ker.mp u.2)
        have hcast : (((u.1 : ZMod (2 * p ^ N)).val : ℕ) : ZMod (2 * p ^ a)) = 1 := by
          rw [← map_natCast (ZMod.castHom hm (ZMod (2 * p ^ a))), ZMod.natCast_zmod_val, hu_ker]
        have hmod : (u.1 : ZMod (2 * p ^ N)).val % (2 * p ^ a) = 1 := by
          have := congrArg ZMod.val hcast
          rw [ZMod.val_natCast, ← Nat.cast_one, ZMod.val_natCast_of_lt h2pa_gt1] at this
          exact this
        have hdiv : 1 + (u.1 : ZMod (2 * p ^ N)).val / (2 * p ^ a) * (2 * p ^ a) =
            (u.1 : ZMod (2 * p ^ N)).val := by
          have h := Nat.div_add_mod (u.1 : ZMod (2 * p ^ N)).val (2 * p ^ a)
          rw [hmod] at h
          linarith
        rw [hdiv, ZMod.natCast_zmod_val]
      right_inv := fun k ↦ by
        apply Fin.ext
        dsimp only
        rw [ZMod.coe_unitOfCoprime]
        have hlt : 1 + k.1 * (2 * p ^ a) < 2 * p ^ N := by
          rw [hmul]
          have hk : k.1 + 1 ≤ p ^ (N - a) := k.2
          nlinarith
        rw [ZMod.val_natCast_of_lt hlt, Nat.add_mul_div_right _ _ (by positivity),
          Nat.div_eq_of_lt h2pa_gt1, zero_add] }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_fin]

private lemma count_map_of_injOn {α : Type*} [DecidableEq α] (Z : Multiset α) (f : α → α)
    (hinj : ∀ x ∈ Z, ∀ y ∈ Z, f x = f y → x = y) {z : α} (hz : z ∈ Z) :
    (Z.map f).count (f z) = Z.count z := by
  induction Z using Multiset.induction_on with
  | empty => simp at hz
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.count_cons, Multiset.count_cons]
    have hinj_s : ∀ x ∈ s, ∀ y ∈ s, f x = f y → x = y :=
      fun x hx y hy ↦ hinj x (Multiset.mem_cons_of_mem hx) y (Multiset.mem_cons_of_mem hy)
    have hiff : f z = f a ↔ z = a :=
      ⟨fun h ↦ hinj z hz a (Multiset.mem_cons_self a s) h, congrArg f⟩
    by_cases hzs : z ∈ s
    · rw [ih hinj_s hzs]; simp [hiff]
    · have hza : z = a := (Multiset.mem_cons.mp hz).resolve_right hzs
      subst hza
      have hnot : f z ∉ s.map f := by
        rw [Multiset.mem_map]
        rintro ⟨y, hys, hyf⟩
        exact hzs ((hinj y (Multiset.mem_cons_of_mem hys) z (Multiset.mem_cons_self z s) hyf) ▸
          hys)
      rw [Multiset.count_eq_zero.mpr hzs, Multiset.count_eq_zero.mpr hnot]
      simp

omit [DecidableEq K] in
private lemma dvd_card_filter_orderOf_of_subgroup_stable {p N a g m : ℕ} [Fact p.Prime]
    (hp_odd : Odd p) (ha : 1 ≤ a) (haN : a ≤ N) (hg_pos : 0 < g) (hg_dvd : g ∣ p - 1)
    (hm : m = p ^ a ∨ m = 2 * p ^ a)
    (H : Subgroup (ZMod (2 * p ^ N))ˣ)
    (hH : g * Nat.card H = (p - 1) * p ^ (N - 1))
    (Z : Multiset K) (hZ : ∀ z ∈ Z, z ^ (2 * p ^ N) = 1)
    (hH_stable : ∀ u ∈ H, Z.map (fun z ↦ z ^ (u : ZMod (2 * p ^ N)).val) = Z) :
    ((p - 1) / g * p ^ (a - 1)) ∣ (Z.filter fun z ↦ orderOf z = m).card := by
  classical
  have hp : p.Prime := Fact.out
  have : NeZero (2 * p ^ N) := ⟨mul_ne_zero (by decide) (pow_ne_zero N hp.ne_zero)⟩
  have : NeZero (2 * p ^ a) := ⟨mul_ne_zero (by decide) (pow_ne_zero a hp.ne_zero)⟩
  have hm_dvd_2pa : m ∣ 2 * p ^ a := by
    rcases hm with rfl | rfl
    · exact dvd_mul_left _ _
    · exact dvd_rfl
  have h2pa_dvd : 2 * p ^ a ∣ 2 * p ^ N := Nat.mul_dvd_mul_left 2 (Nat.pow_dvd_pow p haN)
  let π : (ZMod (2 * p ^ N))ˣ →* (ZMod (2 * p ^ a))ˣ :=
    Units.map (ZMod.castHom h2pa_dvd (ZMod (2 * p ^ a))).toMonoidHom
  let φ : H →* (ZMod (2 * p ^ a))ˣ := π.comp H.subtype
  -- Step 1: `(p - 1) / g * p ^ (a - 1) ∣ Nat.card φ.range`
  have hcard_range_dvd : ((p - 1) / g * p ^ (a - 1)) ∣ Nat.card φ.range := by
    have hker_dvd : Nat.card φ.ker ∣ p ^ (N - a) := by
      let ψ : φ.ker →* π.ker :=
        { toFun := fun u ↦ ⟨u.1.1, MonoidHom.mem_ker.mp u.2⟩
          map_one' := rfl
          map_mul' := fun _ _ ↦ rfl }
      have hψ_inj : Function.Injective ψ := fun x y hxy ↦
        Subtype.ext (Subtype.ext (congrArg (Subtype.val : π.ker → _) hxy))
      have hcard_eq : Nat.card φ.ker = Nat.card ψ.range :=
        Nat.card_congr (Equiv.ofBijective (fun x ↦ ⟨ψ x, ⟨x, rfl⟩⟩)
          ⟨fun _ _ h ↦ hψ_inj (congrArg Subtype.val h), fun ⟨_, x, hx⟩ ↦ ⟨x, Subtype.ext hx⟩⟩)
      rw [hcard_eq, ← card_ker_unitsMap_two_mul_prime_pow (N := N) ha haN]
      exact Subgroup.card_subgroup_dvd_card ψ.range
    have hfit : Nat.card H = Nat.card φ.range * Nat.card φ.ker := by
      have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup φ.ker
      rw [Nat.card_congr (QuotientGroup.quotientKerEquivRange φ).toEquiv] at h1
      exact h1
    obtain ⟨d, hd⟩ := hker_dvd
    have hpow_split : p ^ (N - 1) = p ^ (a - 1) * p ^ (N - a) := by
      rw [← pow_add, show a - 1 + (N - a) = N - 1 by omega]
    have hker_pos : 0 < Nat.card φ.ker := by
      rw [Nat.card_pos_iff]; exact ⟨⟨1, one_mem _⟩, inferInstance⟩
    have hmul : g * (Nat.card φ.range * Nat.card φ.ker) =
        (p - 1) * p ^ (a - 1) * (Nat.card φ.ker * d) := by
      rw [← hfit, hH, hpow_split, hd]; ring
    have hmul2 : g * Nat.card φ.range = (p - 1) * p ^ (a - 1) * d :=
      Nat.eq_of_mul_eq_mul_right hker_pos (by linarith)
    have hgd : g * ((p - 1) / g) = p - 1 := Nat.mul_div_cancel' hg_dvd
    have hmul3 : g * Nat.card φ.range = g * (((p - 1) / g * p ^ (a - 1)) * d) := by
      rw [hmul2]
      nth_rw 1 [← hgd]
      ring
    exact ⟨d, Nat.eq_of_mul_eq_mul_left hg_pos hmul3⟩
  -- Step 2: `Nat.card φ.range ∣ (Z.filter (orderOf · = m)).card` via free action on `S`
  refine dvd_trans hcard_range_dvd ?_
  let S : Finset K := Z.toFinset.filter (fun z ↦ orderOf z = m)
  have hfilter_card : (Z.filter fun z ↦ orderOf z = m).card = ∑ z ∈ S, Z.count z := by
    rw [← Multiset.toFinset_sum_count_eq]
    have hto : (Z.filter fun z ↦ orderOf z = m).toFinset = S := by
      ext z; simp [S]
    rw [hto]
    refine Finset.sum_congr rfl fun z hz ↦ ?_
    exact Multiset.count_filter_of_pos (Finset.mem_filter.mp hz).2
  rw [hfilter_card]
  have hm_gt1 : 1 < m := by
    have := hp.one_lt
    have hpa : 1 < p ^ a := one_lt_pow₀ this (by omega)
    rcases hm with rfl | rfl <;> omega
  have hunit_pow : ∀ (z : K), z ≠ 0 → ∀ (k₁ k₂ : ℕ),
      z ^ k₁ = z ^ k₂ ↔ k₁ ≡ k₂ [MOD orderOf z] := fun z hz k₁ k₂ ↦ by
    let uz : Kˣ := Units.mk0 z hz
    have hord : orderOf uz = orderOf z := (orderOf_units (y := uz)).symm
    rw [← hord, ← pow_eq_pow_iff_modEq, Units.ext_iff, Units.val_pow_eq_pow_val,
      Units.val_pow_eq_pow_val]
    rfl
  have hne_zero_of_ord : ∀ (z : K), orderOf z = m → z ≠ 0 := fun z hzm h0 ↦ by
    subst h0
    have h1 : (0 : K) ^ m = 1 := hzm ▸ pow_orderOf_eq_one (0 : K)
    rw [zero_pow (by omega : m ≠ 0)] at h1
    exact zero_ne_one h1
  have hpow_mod : ∀ (z : K), orderOf z = m → ∀ (k₁ k₂ : ℕ),
      k₁ ≡ k₂ [MOD 2 * p ^ a] → z ^ k₁ = z ^ k₂ := by
    intro z hzm k₁ k₂ hmod
    have hmod_m : k₁ ≡ k₂ [MOD orderOf z] := hzm ▸ hmod.of_dvd hm_dvd_2pa
    exact (hunit_pow z (hne_zero_of_ord z hzm) k₁ k₂).mpr hmod_m
  have hval_mod : ∀ (u : H), ((u.1 : ZMod (2 * p ^ N)).val) ≡
      (((φ u : (ZMod (2 * p ^ a))ˣ) : ZMod (2 * p ^ a)).val) [MOD 2 * p ^ a] := by
    intro u
    have hcast : ((u.1 : ZMod (2 * p ^ N)).val : ZMod (2 * p ^ a)) =
        ((φ u : (ZMod (2 * p ^ a))ˣ) : ZMod (2 * p ^ a)) := by
      rw [← map_natCast (ZMod.castHom h2pa_dvd (ZMod (2 * p ^ a))), ZMod.natCast_zmod_val]
      rfl
    rw [Nat.ModEq, ← ZMod.val_natCast, hcast, Nat.mod_eq_of_lt (ZMod.val_lt _)]
  let act : φ.range → K → K := fun v z ↦ z ^ ((v.1 : ZMod (2 * p ^ a)).val)
  have hact_eq_u : ∀ (u : H) (z : K), orderOf z = m →
      act ⟨φ u, ⟨u, rfl⟩⟩ z = z ^ (u.1 : ZMod (2 * p ^ N)).val := fun u z hzm ↦
    (hpow_mod z hzm _ _ (hval_mod u)).symm
  have hact_mem : ∀ (v : φ.range) {z : K}, z ∈ S → act v z ∈ S := by
    rintro ⟨v, u, rfl⟩ z hz
    have hzZ : z ∈ Z := Multiset.mem_toFinset.mp (Finset.mem_filter.mp hz).1
    have hzm : orderOf z = m := (Finset.mem_filter.mp hz).2
    rw [hact_eq_u u z hzm]
    refine Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr ?_, ?_⟩
    · rw [← hH_stable u.1 u.2]
      exact Multiset.mem_map.mpr ⟨z, hzZ, rfl⟩
    · rw [← hact_eq_u u z hzm]
      have hcop : Nat.Coprime (((φ u : (ZMod (2 * p ^ a))ˣ) : ZMod (2 * p ^ a)).val) (2 * p ^ a) :=
        ZMod.val_coe_unit_coprime (φ u)
      have hcop_m : Nat.Coprime (((φ u : (ZMod (2 * p ^ a))ˣ) : ZMod (2 * p ^ a)).val) m :=
        hcop.coprime_dvd_right hm_dvd_2pa
      have hval_ne : (((φ u : (ZMod (2 * p ^ a))ˣ) : ZMod (2 * p ^ a)).val) ≠ 0 := by
        intro h0
        rw [h0, Nat.coprime_zero_left] at hcop_m
        omega
      dsimp only [act]
      rw [orderOf_pow' z hval_ne, hzm, Nat.gcd_comm, hcop_m.gcd_eq_one, Nat.div_one]
  have hact_one : ∀ {z : K}, z ∈ S → act 1 z = z := by
    intro z _
    have h2pa_gt1 : 1 < 2 * p ^ a := by
      have := hp.two_le; have := pow_pos hp.pos a; nlinarith
    dsimp only [act]
    change z ^ (1 : ZMod (2 * p ^ a)).val = z
    rw [← Nat.cast_one, ZMod.val_natCast_of_lt h2pa_gt1, pow_one]
  have hact_mul : ∀ (v₁ v₂ : φ.range) {z : K}, z ∈ S →
      act (v₁ * v₂) z = act v₁ (act v₂ z) := by
    intro v₁ v₂ z hz
    have hzm : orderOf z = m := (Finset.mem_filter.mp hz).2
    dsimp only [act]
    rw [← pow_mul, mul_comm ((v₂.1 : ZMod (2 * p ^ a)).val)]
    refine hpow_mod z hzm _ _ ?_
    change ((v₁.1 * v₂.1 : (ZMod (2 * p ^ a))ˣ) : ZMod (2 * p ^ a)).val ≡
      (v₁.1 : ZMod (2 * p ^ a)).val * (v₂.1 : ZMod (2 * p ^ a)).val [MOD 2 * p ^ a]
    rw [Units.val_mul, ZMod.val_mul, Nat.ModEq, Nat.mod_mod]
  have hact_inj : ∀ {z : K}, z ∈ S → Function.Injective (fun v : φ.range ↦ act v z) := by
    intro z hz v₁ v₂ heq
    have hzm : orderOf z = m := (Finset.mem_filter.mp hz).2
    have hmod_m : (v₁.1 : ZMod (2 * p ^ a)).val ≡ (v₂.1 : ZMod (2 * p ^ a)).val [MOD m] :=
      hzm ▸ (hunit_pow z (hne_zero_of_ord z hzm) _ _).mp heq
    have hmod_2pa : (v₁.1 : ZMod (2 * p ^ a)).val ≡
        (v₂.1 : ZMod (2 * p ^ a)).val [MOD 2 * p ^ a] := by
      rcases hm with rfl | rfl
      · have hcop1 : Nat.Coprime (v₁.1 : ZMod (2 * p ^ a)).val 2 :=
          (ZMod.val_coe_unit_coprime v₁.1).coprime_dvd_right (dvd_mul_right 2 (p ^ a))
        have hcop2 : Nat.Coprime (v₂.1 : ZMod (2 * p ^ a)).val 2 :=
          (ZMod.val_coe_unit_coprime v₂.1).coprime_dvd_right (dvd_mul_right 2 (p ^ a))
        have hmod2 : (v₁.1 : ZMod (2 * p ^ a)).val ≡ (v₂.1 : ZMod (2 * p ^ a)).val [MOD 2] := by
          rw [Nat.ModEq]
          have h1 : (v₁.1 : ZMod (2 * p ^ a)).val % 2 = 1 := by
            have := Nat.Prime.coprime_iff_not_dvd Nat.prime_two |>.mp hcop1.symm; omega
          have h2 : (v₂.1 : ZMod (2 * p ^ a)).val % 2 = 1 := by
            have := Nat.Prime.coprime_iff_not_dvd Nat.prime_two |>.mp hcop2.symm; omega
          omega
        have hcop2p : Nat.Coprime 2 (p ^ a) :=
          Nat.Coprime.pow_right a (Nat.prime_two.coprime_iff_not_dvd.mpr fun h2p ↦ by
            obtain ⟨t, ht⟩ := hp_odd; omega)
        exact (Nat.modEq_and_modEq_iff_modEq_mul hcop2p).mp ⟨hmod2, hmod_m⟩
      · exact hmod_m
    apply Subtype.ext; apply Units.ext
    rw [← ZMod.natCast_zmod_val (v₁.1 : ZMod (2 * p ^ a)),
      ← ZMod.natCast_zmod_val (v₂.1 : ZMod (2 * p ^ a))]
    exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr hmod_2pa
  have hcount_inv : ∀ (v : φ.range) {z : K}, z ∈ S → Z.count (act v z) = Z.count z := by
    rintro ⟨v, u, rfl⟩ z hz
    have hzZ : z ∈ Z := Multiset.mem_toFinset.mp (Finset.mem_filter.mp hz).1
    have hzm : orderOf z = m := (Finset.mem_filter.mp hz).2
    rw [hact_eq_u u z hzm]
    have hinj : ∀ x ∈ Z, ∀ y ∈ Z,
        x ^ (u.1 : ZMod (2 * p ^ N)).val = y ^ (u.1 : ZMod (2 * p ^ N)).val → x = y := by
      intro x hx y hy hxy
      let k := ((u.1⁻¹ : (ZMod (2 * p ^ N))ˣ) : ZMod (2 * p ^ N)).val
      have h2pN_gt1 : 1 < 2 * p ^ N := by
        have := hp.two_le; have := pow_pos hp.pos N; nlinarith
      have hmul1 : (u.1 : ZMod (2 * p ^ N)).val * k ≡ 1 [MOD 2 * p ^ N] := by
        rw [Nat.ModEq, ← ZMod.val_natCast, Nat.cast_mul, ZMod.natCast_zmod_val,
          ZMod.natCast_zmod_val, ← Units.val_mul, mul_inv_cancel, Units.val_one,
          ← Nat.cast_one, ZMod.val_natCast_of_lt h2pN_gt1, Nat.mod_eq_of_lt h2pN_gt1]
      have hinv_pow : ∀ w ∈ Z, (w ^ (u.1 : ZMod (2 * p ^ N)).val) ^ k = w := by
        intro w hw
        have hw_ne : w ≠ 0 := fun h0 ↦ by
          have h1 := hZ w hw
          rw [h0, zero_pow (by positivity : 2 * p ^ N ≠ 0)] at h1
          exact zero_ne_one h1
        rw [← pow_mul]
        have hq : orderOf w ∣ 2 * p ^ N := orderOf_dvd_of_pow_eq_one (hZ w hw)
        have hmod : (u.1 : ZMod (2 * p ^ N)).val * k ≡ 1 [MOD orderOf w] := hmul1.of_dvd hq
        have h1 := (hunit_pow w hw_ne ((u.1 : ZMod (2 * p ^ N)).val * k) 1).mpr hmod
        rwa [pow_one] at h1
      rw [← hinv_pow x hx, ← hinv_pow y hy, hxy]
    have h1 := count_map_of_injOn Z (fun x ↦ x ^ (u.1 : ZMod (2 * p ^ N)).val) hinj hzZ
    rwa [hH_stable u.1 u.2] at h1
  -- Strong induction on `G`-invariant subsets `T ⊆ S`
  have hgen : ∀ n : ℕ, ∀ T : Finset K, T.card = n → T ⊆ S →
      (∀ v : φ.range, ∀ z ∈ T, act v z ∈ T) → Nat.card φ.range ∣ ∑ z ∈ T, Z.count z := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro T hcard hTS hTinv
      rcases T.eq_empty_or_nonempty with rfl | ⟨z₀, hz₀⟩
      · simp
      let O : Finset K := Finset.univ.image (fun v : φ.range ↦ act v z₀)
      have hO_sub : O ⊆ T := by
        intro z hz
        rcases Finset.mem_image.mp hz with ⟨v, _, rfl⟩
        exact hTinv v z₀ hz₀
      have hz₀S : z₀ ∈ S := hTS hz₀
      have hO_card : O.card = Nat.card φ.range := by
        rw [Finset.card_image_of_injective _ (hact_inj hz₀S), Finset.card_univ,
          Nat.card_eq_fintype_card]
      have hO_ne : O.Nonempty := ⟨z₀, Finset.mem_image.mpr ⟨1, Finset.mem_univ _, hact_one hz₀S⟩⟩
      have hO_sum : ∑ z ∈ O, Z.count z = Nat.card φ.range * Z.count z₀ := by
        have hconst : ∀ z ∈ O, Z.count z = Z.count z₀ := by
          intro z hz
          rcases Finset.mem_image.mp hz with ⟨v, _, rfl⟩
          exact hcount_inv v hz₀S
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, hO_card]
      have hrest_inv : ∀ v : φ.range, ∀ z ∈ T \ O, act v z ∈ T \ O := by
        intro v z hz
        rw [Finset.mem_sdiff] at hz ⊢
        refine ⟨hTinv v z hz.1, fun hmem ↦ hz.2 ?_⟩
        rcases Finset.mem_image.mp hmem with ⟨w, _, hw⟩
        refine Finset.mem_image.mpr ⟨v⁻¹ * w, Finset.mem_univ _, ?_⟩
        rw [hact_mul v⁻¹ w hz₀S, hw, ← hact_mul v⁻¹ v (hTS hz.1), inv_mul_cancel,
          hact_one (hTS hz.1)]
      have hlt : (T \ O).card < n := by
        rw [← hcard, Finset.card_sdiff, Finset.inter_eq_left.mpr hO_sub]
        have := Finset.card_pos.mpr hO_ne
        have := Finset.card_le_card hO_sub
        omega
      have hdiv_rest : Nat.card φ.range ∣ ∑ z ∈ T \ O, Z.count z :=
        ih (T \ O).card hlt (T \ O) rfl (Finset.sdiff_subset.trans hTS) hrest_inv
      have hsplit : ∑ z ∈ T, Z.count z = (∑ z ∈ T \ O, Z.count z) + ∑ z ∈ O, Z.count z := by
        rw [← Finset.sum_sdiff hO_sub]
      rw [hsplit, hO_sum]
      exact dvd_add hdiv_rest (dvd_mul_right _ _)
  exact hgen S.card S rfl Finset.Subset.rfl (fun v _ hz ↦ hact_mem v hz)

/-- **Proposition 3.1(b) (Orbit divisibility)**
(`results/half-spin-oddp-gauss-reduction.md` §3, `57de803`):
for odd prime `p`, `1 ≤ a ≤ N`, `q = p ^ N`, `g ∣ p - 1` (`g > 0`), and any finite multiset `Z`
of `2q`-th roots of unity in a characteristic-0 field `K` stable under a subgroup
`H ≤ (ZMod (2 * q))ˣ` of order `(p - 1) * p ^ (N - 1) / g`:
1. `(p - 1) / g * p ^ (a - 1)` divides both `n_a^+ = #{z ∈ Z : orderOf z = p^a}` and
   `n_a^- = #{z ∈ Z : orderOf z = 2 * p^a}`;
2. at `a = N`, `((p - 1) * p ^ (N - 1)) ∣ g * D_N(Z)`. -/
theorem gauss_prop31_b {p N g : ℕ} [Fact p.Prime] (hp_odd : Odd p) (hN : 1 ≤ N)
    (hg_pos : 0 < g) (hg_dvd : g ∣ p - 1)
    (H : Subgroup (ZMod (2 * p ^ N))ˣ)
    (hH : g * Nat.card H = (p - 1) * p ^ (N - 1))
    (Z : Multiset K) (hZ : ∀ z ∈ Z, z ^ (2 * p ^ N) = 1)
    (hH_stable : ∀ u ∈ H, Z.map (fun z ↦ z ^ (u : ZMod (2 * p ^ N)).val) = Z) :
    (∀ a, 1 ≤ a → a ≤ N →
      ((p - 1) / g * p ^ (a - 1)) ∣ (Z.filter fun z ↦ orderOf z = p ^ a).card ∧
      ((p - 1) / g * p ^ (a - 1)) ∣ (Z.filter fun z ↦ orderOf z = 2 * p ^ a).card) ∧
    (((p : ℤ) - 1) * (p : ℤ) ^ (N - 1)) ∣
      ((g : ℤ) * rootDN (p ^ N) (p ^ (N - 1)) Z) := by
  have hp : p.Prime := Fact.out
  have hdiv : ∀ a, 1 ≤ a → a ≤ N →
      ((p - 1) / g * p ^ (a - 1)) ∣ (Z.filter fun z ↦ orderOf z = p ^ a).card ∧
      ((p - 1) / g * p ^ (a - 1)) ∣ (Z.filter fun z ↦ orderOf z = 2 * p ^ a).card :=
    fun a ha haN ↦
      ⟨dvd_card_filter_orderOf_of_subgroup_stable hp_odd ha haN hg_pos hg_dvd (Or.inl rfl)
        H hH Z hZ hH_stable,
       dvd_card_filter_orderOf_of_subgroup_stable hp_odd ha haN hg_pos hg_dvd (Or.inr rfl)
        H hH Z hZ hH_stable⟩
  refine ⟨hdiv, ?_⟩
  have hpow_lt : p ^ (N - 1) < p ^ N := Nat.pow_lt_pow_right hp.one_lt (by omega)
  have hpos_eq : (Z.filter fun z ↦ z ^ (p ^ N) = 1 ∧ z ^ (p ^ (N - 1)) ≠ 1) =
      Z.filter (fun z ↦ orderOf z = p ^ N) := by
    refine Multiset.filter_congr fun z _ ↦ ⟨?_, ?_⟩
    · rintro ⟨h1, hne⟩
      obtain ⟨k, hkN, hord⟩ := (Nat.dvd_prime_pow hp).mp (orderOf_dvd_of_pow_eq_one h1)
      by_cases hlt : k < N
      · exfalso
        have hdvd : orderOf z ∣ p ^ (N - 1) := by rw [hord]; exact Nat.pow_dvd_pow p (by omega)
        exact hne (orderOf_dvd_iff_pow_eq_one.mp hdvd)
      · rw [hord, show k = N by omega]
    · intro hord
      refine ⟨hord ▸ pow_orderOf_eq_one z, fun h1 ↦ ?_⟩
      have hdvd : p ^ N ∣ p ^ (N - 1) := hord ▸ orderOf_dvd_of_pow_eq_one h1
      exact absurd (Nat.le_of_dvd (pow_pos hp.pos _) hdvd) (by omega)
  have hneg_eq : (Z.filter fun z ↦ z ^ (p ^ N) = -1 ∧ z ^ (p ^ (N - 1)) ≠ -1) =
      Z.filter (fun z ↦ orderOf z = 2 * p ^ N) := by
    refine Multiset.filter_congr fun z hz ↦ ⟨?_, ?_⟩
    · rintro ⟨hm1, hne⟩
      have hdvd : orderOf z ∣ 2 * p ^ N := orderOf_dvd_of_pow_eq_one (hZ z hz)
      have h2dvd : 2 ∣ orderOf z := by
        by_contra hnot2
        have hcop : Nat.Coprime (orderOf z) 2 :=
          (Nat.prime_two.coprime_iff_not_dvd.mpr hnot2).symm
        have h1 : z ^ (p ^ N) = 1 :=
          orderOf_dvd_iff_pow_eq_one.mp (hcop.dvd_of_dvd_mul_left hdvd)
        exact two_ne_zero (α := K) (by linear_combination h1.symm.trans hm1)
      obtain ⟨r, hr⟩ := h2dvd
      have hrdvd : r ∣ p ^ N := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) (hr ▸ hdvd)
      obtain ⟨k, hkN, rfl⟩ := (Nat.dvd_prime_pow hp).mp hrdvd
      by_cases hlt : k < N
      · exfalso
        have h2k : orderOf z ∣ 2 * p ^ (N - 1) := by
          rw [hr]; exact Nat.mul_dvd_mul_left 2 (Nat.pow_dvd_pow p (by omega))
        have hsq : (z ^ (p ^ (N - 1))) ^ 2 = 1 := by
          rw [← pow_mul, mul_comm _ 2]
          exact orderOf_dvd_iff_pow_eq_one.mp h2k
        rcases sq_eq_one_iff.mp hsq with h1 | hm1'
        · have hq1 : z ^ (p ^ N) = 1 := by
            rw [show p ^ N = p ^ (N - 1) * p by rw [← pow_succ, Nat.sub_add_cancel hN],
              pow_mul, h1, one_pow]
          exact two_ne_zero (α := K) (by linear_combination hq1.symm.trans hm1)
        · exact hne hm1'
      · rw [hr, show k = N by omega]
    · intro hord
      have hsq : (z ^ (p ^ N)) ^ 2 = 1 := by
        rw [← pow_mul, mul_comm _ 2, ← hord]; exact pow_orderOf_eq_one z
      have hne1 : z ^ (p ^ N) ≠ 1 := fun h1 ↦ by
        have hdvd : 2 * p ^ N ∣ p ^ N := hord ▸ orderOf_dvd_of_pow_eq_one h1
        have hle := Nat.le_of_dvd (pow_pos hp.pos N) hdvd
        have := pow_pos hp.pos N
        omega
      have hm1 : z ^ (p ^ N) = -1 := (sq_eq_one_iff.mp hsq).resolve_left hne1
      refine ⟨hm1, fun hm1' ↦ ?_⟩
      have h1 : z ^ (2 * p ^ (N - 1)) = 1 := by
        rw [mul_comm, pow_mul, hm1', neg_one_sq]
      have hdvd : 2 * p ^ N ∣ 2 * p ^ (N - 1) := hord ▸ orderOf_dvd_of_pow_eq_one h1
      have hle := Nat.le_of_dvd (mul_pos (by decide) (pow_pos hp.pos (N - 1))) hdvd
      omega
  obtain ⟨h1, h2⟩ := hdiv N hN le_rfl
  obtain ⟨c1, hc1⟩ := h1
  obtain ⟨c2, hc2⟩ := h2
  have hp1 : 1 ≤ p := hp.one_le
  set qg : ℕ := (p - 1) / g
  have hgd : g * qg = p - 1 := Nat.mul_div_cancel' hg_dvd
  have hgdZ : (g : ℤ) * (qg : ℤ) = (p : ℤ) - 1 := by
    have : ((g * qg : ℕ) : ℤ) = ((p - 1 : ℕ) : ℤ) := congrArg Nat.cast hgd
    rw [Nat.cast_mul, Nat.cast_sub hp1, Nat.cast_one] at this
    exact this
  refine ⟨(c1 : ℤ) - (c2 : ℤ), ?_⟩
  dsimp [rootDN]
  rw [hpos_eq, hneg_eq, hc1, hc2]
  push_cast
  linear_combination ((p : ℤ) ^ (N - 1) * ((c1 : ℤ) - (c2 : ℤ))) * hgdZ

/-- **Proposition 3.1(d) (Unconditional tautological Gauss congruence from orbit stability)**
(`results/half-spin-oddp-gauss-reduction.md` §3, `57de803`):
combining Prop. 3.1(a), (b), (c), and (d), for *every* `H`-stable multiset `Z` of `2q`-th roots
of unity (`q = p ^ N`, `|H| = (p - 1) p^(N - 1) / g`, `g ∣ p - 1`) and integer `S_prev`
satisfying `(p - 1) * S_prev = g * (p * e_0(Z) - Φ(Z))`, the Gauss congruence
`p ^ N ∣ (g * Φ(Z) - S_prev)` holds automatically. -/
theorem gauss_prop31_d_of_orbit {p N g : ℕ} [Fact p.Prime] (hp_odd : Odd p) (hN : 1 ≤ N)
    (hg_pos : 0 < g) (hg_dvd : g ∣ p - 1)
    (H : Subgroup (ZMod (2 * p ^ N))ˣ)
    (hH : g * Nat.card H = (p - 1) * p ^ (N - 1))
    (Z : Multiset K) (hZ : ∀ z ∈ Z, z ^ (2 * p ^ N) = 1)
    (hH_stable : ∀ u ∈ H, Z.map (fun z ↦ z ^ (u : ZMod (2 * p ^ N)).val) = Z)
    {S_prev : ℤ}
    (hS : ((p : ℤ) - 1) * S_prev =
      (g : ℤ) * ((p : ℤ) * rootE0 (p ^ (N - 1)) Z - rootPhi (p ^ N) Z)) :
    ((p : ℤ) ^ N) ∣ ((g : ℤ) * rootPhi (p ^ N) Z - S_prev) := by
  have hp : p.Prime := Fact.out
  have hpow : p * p ^ (N - 1) = p ^ N := by
    conv_rhs => rw [← Nat.sub_add_cancel hN, pow_succ']
  have hZ' : ∀ z ∈ Z, z ^ (2 * (p * p ^ (N - 1))) = 1 := by rwa [hpow]
  have ha := (gauss_prop31_a hp_odd Z hZ').1
  rw [hpow] at ha
  have hb := (gauss_prop31_b hp_odd hN hg_pos hg_dvd H hH Z hZ hH_stable).2
  exact (gauss_prop31_d hp.two_le hN ha hS).2 hb

end GaussCircularity

section FrobeniusTwist

variable {K : Type*} [Field K]

/-- Entrywise Frobenius twist of a square matrix over a field of characteristic `p`. -/
def frobTwistMatrix (p : ℕ) [Fact p.Prime] [CharP K p] {n : ℕ} (A : Matrix (Fin n) (Fin n) K) :
    Matrix (Fin n) (Fin n) K :=
  A.map (frobenius K p)

/-- **Frobenius-twist triviality on Jordan blocks (`COD-340`, `oddp-parity-note.md` §7,
`a392de0`)**: in characteristic `p`, applying `frobenius K p` entrywise to the standard-basis
matrix of `jordanBlock K d` leaves it identically unchanged, because every entry is `0` or `1`. -/
theorem frobTwist_jordanBlock_matrix (p : ℕ) [Fact p.Prime] [CharP K p] (d : ℕ) :
    frobTwistMatrix p
        (LinearMap.toMatrix (Pi.basisFun K (Fin d)) (Pi.basisFun K (Fin d)) (jordanBlock K d)) =
      LinearMap.toMatrix (Pi.basisFun K (Fin d)) (Pi.basisFun K (Fin d)) (jordanBlock K d) := by
  ext i j
  simp only [frobTwistMatrix, Matrix.map_apply, LinearMap.toMatrix_apply, Pi.basisFun_repr,
    Pi.basisFun_apply]
  change frobenius K p (jordanBlock K d (Pi.single j 1) i) = jordanBlock K d (Pi.single j 1) i
  have hentry : jordanBlock K d (Pi.single j (1 : K)) i = 0 ∨
      jordanBlock K d (Pi.single j (1 : K)) i = 1 := by
    simp only [jordanBlock, LinearMap.add_apply, Module.End.one_apply, Pi.add_apply, shift,
      LinearMap.pi_apply]
    by_cases h1 : i = j
    · subst h1
      by_cases hlt : i.1 + 1 < d
      · have hne : (⟨i.1 + 1, hlt⟩ : Fin d) ≠ i := fun h ↦ by
          have := congrArg Fin.val h; dsimp at this; omega
        simp [hlt, Pi.single_eq_of_ne hne]
      · simp [hlt]
    · simp only [Pi.single_eq_of_ne h1, zero_add]
      by_cases hlt : i.1 + 1 < d
      · simp only [hlt, ↓reduceDIte, LinearMap.proj_apply]
        by_cases h2 : (⟨i.1 + 1, hlt⟩ : Fin d) = j
        · simp [h2]
        · simp [Pi.single_eq_of_ne h2]
      · simp [hlt]
  rcases hentry with h0 | h1
  · rw [h0, map_zero]
  · rw [h1, map_one]

/-- Corollary: Frobenius twisting a Jordan block fixes its matrix and hence leaves its `blockCount`
unchanged (`COD-340`, `papers/oddp-parity-note/oddp-parity-note.md` §7, `a392de0`). -/
theorem blockCount_frobTwist_jordanBlock (p : ℕ) [Fact p.Prime] [CharP K p] (d c : ℕ) :
    blockCount
        (Matrix.toLin (Pi.basisFun K (Fin d)) (Pi.basisFun K (Fin d))
          (frobTwistMatrix p
            (LinearMap.toMatrix (Pi.basisFun K (Fin d)) (Pi.basisFun K (Fin d))
              (jordanBlock K d)))) c =
      blockCount (jordanBlock K d) c := by
  rw [frobTwist_jordanBlock_matrix p d, Matrix.toLin_toMatrix]

/-- **Frobenius-twist triviality on any unipotent operator in Jordan normal form** (`COD-340`,
`papers/oddp-parity-note/oddp-parity-note.md` §7, `a392de0`): for any direct sum
`f = ⨁_{j : Fin t} J_{a j}` of Jordan blocks, applying `frobenius K p` entrywise to each block's
matrix leaves `blockCount` identically unchanged. -/
theorem blockCount_frobTwist_piMap_jordanBlock (p : ℕ) [Fact p.Prime] [CharP K p]
    {t : ℕ} (a : Fin t → ℕ) (c : ℕ) :
    blockCount
        (LinearMap.piMap fun j : Fin t ↦
          Matrix.toLin (Pi.basisFun K (Fin (a j))) (Pi.basisFun K (Fin (a j)))
            (frobTwistMatrix p
              (LinearMap.toMatrix (Pi.basisFun K (Fin (a j))) (Pi.basisFun K (Fin (a j)))
                (jordanBlock K (a j))))) c =
      blockCount (LinearMap.piMap fun j : Fin t ↦ jordanBlock K (a j)) c := by
  rw [blockCount_piMap, blockCount_piMap]
  exact Finset.sum_congr rfl fun j _ ↦ blockCount_frobTwist_jordanBlock p (a j) c

end FrobeniusTwist

end OddPBarrier
