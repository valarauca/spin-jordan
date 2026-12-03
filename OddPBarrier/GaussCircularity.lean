module

public import OddPBarrier.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Algebra.Field.ZMod

set_option linter.style.header false

/-!
# Gauss-Congruence Circularity Barrier and Frobenius-Twist Triviality

Formalizes two barriers from the odd-characteristic half-spin investigation:

1. **Gauss-congruence circularity** (`results/half-spin-oddp-gauss-reduction.md` Prop. 3.1 &
   Cor. 3.2, `57de803`, accepted in `papers/oddp-parity-note/oddp-parity-note.md` §7, `a392de0`):
   For any odd prime `p`, `N ≥ 1`, `q = p ^ N`, `q' = p ^ (N - 1)`, and any finite multiset `Z` of
   `2q`-th roots of unity in a characteristic-0 field `K`:
   * **Prop. 3.1(a)** (`gauss_prop31_a`): `Φ(Z) = e_0(Z) + D_N(Z)`, where `e_0(Z)` counts roots
     with `z^{q'} = ±1` and `D_N(Z)` counts the top-layer roots (`z^q = ±1, z^{q'} ≠ ±1`).
   * **Prop. 3.1(c)** (`gauss_prop31_c`): the cyclotomic trace of `∑_{z ∈ Z} z^{q'}` equals
     `p * e_0(Z) - Φ(Z)` identically.
   * **Prop. 3.1(d)** (`gauss_prop31_d`, `gauss_congruence_tautological`): for any orbit size `g`
     dividing `p - 1` and trace sum `S_{q/p}` satisfying `(p - 1) * S_{q/p} = g * (p * e_0 - Φ)`,
     we have `(p - 1) * (g * Φ - S_{q/p}) = g * p * D_N`. Hence orbit divisibility
     `((p - 1) * p^(N - 1)) ∣ g * D_N` forces the Gauss congruence `p^N ∣ (g * Φ - S_{q/p})` for
     *every* Galois-stable multiset in `μ_{2q}`, using nothing about `A(C_q)` beyond hypothesis (H).
   * **Cor. 3.2** (`gauss_cor32_circularity`): in `ℚ`, `T = S_{q/p} / g = (p * e_0 - Φ) / (p - 1)`
     is an exact affine function of `Φ` (with `T = Φ ↔ D_N = 0`), and for fixed `e_0`,
     `S_{q/p} mod p^N` and `Φ mod p^N` determine each other (`gauss_cor32_mod_equiv`).

2. **Frobenius-twist triviality** (`COD-340`, `papers/oddp-parity-note/oddp-parity-note.md` §7,
   `a392de0`): over a field `K` of characteristic `p`, applying `frobenius K p` entrywise to the
   standard-basis matrix of `jordanBlock K d` leaves it identically unchanged, because every entry
   is `0` or `1`. Hence Frobenius twisting acts trivially on Jordan types of unipotent operators.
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

/-- Corollary: Frobenius twisting any unipotent operator in Jordan normal form fixes its matrix
and hence leaves its `blockCount` unchanged (`COD-340`). -/
theorem blockCount_frobTwist_jordanBlock (p : ℕ) [Fact p.Prime] [CharP K p] (d c : ℕ) :
    blockCount
        (Matrix.toLin (Pi.basisFun K (Fin d)) (Pi.basisFun K (Fin d))
          (frobTwistMatrix p
            (LinearMap.toMatrix (Pi.basisFun K (Fin d)) (Pi.basisFun K (Fin d))
              (jordanBlock K d)))) c =
      blockCount (jordanBlock K d) c := by
  rw [frobTwist_jordanBlock_matrix p d, Matrix.toLin_toMatrix]

end FrobeniusTwist

end OddPBarrier
