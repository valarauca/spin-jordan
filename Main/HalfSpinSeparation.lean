/-
Copyright (c) 2026 Spin-Jordan Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Core.HalfSpin.SiegelLift
import Main.CharThreeParity
import Main.CharZeroParity
import Main.ParityFamilies
import TauCeti.RepresentationTheory.Spin.Polarization.Split.Even

/-!
# Half-Spin Non-Isomorphism on `spinGroup (TauCeti.splitEvenForm K n)`

Thin Layer 4 entry point exposing:
* `Main.HalfSpinNotIso`: non-isomorphism of the even and odd half-spin representations `S⁺` and
  `S⁻` of `spinGroup (TauCeti.splitEvenForm K n)` over an arbitrary `[CommRing K]`.
* `Main.halfSpin_not_iso_of_blockCount_odd_zero`: direct specialization of
  `Core.HalfSpin.not_nonempty_equiv_halfSpin_of_partition`.
* `Main.halfSpin_not_iso_of_partition_exteriorParity` and `Main.halfSpin_not_iso_of_exteriorParity`:
  odd-prime (`p ≠ 2`) multi-block and single-block exterior-parity separation.
* Unconditional headlines:
  - `Main.halfSpin_not_iso_charZero` (all even `n`, char `0`),
  - `Main.halfSpin_not_iso_charThree` (all even `n`, char `3`),
  - `Main.halfSpin_not_iso_charFive_even_le_36` (`5 ^ k * n` for even `n ≤ 36`, char `5`),
  - `Main.halfSpin_not_iso_corollary9` (`p ^ k * d` for even `d` in `Main.Corollary9EvenBand p d`,
    all odd primes `p ≠ 2`).

Boundary note: at `n = 0`, `dim S⁺ = 1 ≠ 0 = dim S⁻` (already separated by dimension); for all
positive even `n ≥ 2`, `dim S⁺ = dim S⁻ = 2 ^ (n - 1)` is the equidimensional representation-
theoretic regime.
-/

open LinearMap Module Module.End

namespace Main

universe u

/-- Non-isomorphism of the even and odd half-spin representations `S⁺` and `S⁻` of
`spinGroup (TauCeti.splitEvenForm K n)` over any `[CommRing K]`. At `n = 0`, `dim S⁺ = 1` and
`dim S⁻ = 0` (separated by dimension); for all positive even `n ≥ 2`,
`dim S⁺ = dim S⁻ = 2 ^ (n - 1)`. -/
def HalfSpinNotIso (K : Type u) [CommRing K] (n : ℕ) : Prop :=
  ¬ Nonempty (Representation.Equiv
    (TauCeti.spinPlusSubrep (TauCeti.splitEvenPolarization K n)
      (TauCeti.splitEvenPolarization_line K n)).toRepresentation
    (TauCeti.spinMinusSubrep (TauCeti.splitEvenPolarization K n)
      (TauCeti.splitEvenPolarization_line K n)).toRepresentation)

/-- Split-even half-spin non-isomorphism from vanishing `1`-block count in all odd exterior powers
of a partition unipotent `LinearMap.piMap (fun i => JordanBlock.unip K (d i))`. -/
theorem halfSpin_not_iso_of_blockCount_odd_zero {K : Type u} [Field K] [Invertible (2 : K)]
    {k : ℕ} (d : Fin k → ℕ)
    (hodd : ∀ a : ℕ, Odd a →
      blockCount
        (exteriorPower.map a (LinearMap.piMap fun i => JordanBlock.unip K (d i)) - 1) 1 = 0) :
    HalfSpinNotIso K (∑ i, d i) := by
  have : Module.Finite K (TauCeti.splitEvenPolarization K (∑ i, d i)).W :=
    Module.Finite.of_basis (TauCeti.splitEvenBasis K (∑ i, d i))
  have hfin : ∑ i, d i = Module.finrank K (TauCeti.splitEvenPolarization K (∑ i, d i)).W := by
    rw [Module.finrank_eq_card_basis (TauCeti.splitEvenBasis K (∑ i, d i)), Fintype.card_fin]
  exact Core.HalfSpin.not_nonempty_equiv_halfSpin_of_partition
    (TauCeti.splitEvenPolarization K (∑ i, d i))
    (TauCeti.splitEvenPolarization_line K (∑ i, d i)) d hfin hodd

/-- Odd-prime (`p ≠ 2`) multi-block partition half-spin separation from `Main.ExteriorParity`.
At `∑ i, d i = 0`, `dim S⁺ = 1 ≠ 0 = dim S⁻`; for positive even `∑ i, d i ≥ 2`,
`dim S⁺ = dim S⁻ = 2 ^ (∑ i, d i - 1)`. -/
theorem halfSpin_not_iso_of_partition_exteriorParity {K : Type u} [Field K]
    {p : ℕ} [Fact p.Prime] [CharP K p] (hp2 : p ≠ 2)
    {k : ℕ} (d : Fin k → ℕ)
    (heven : ∀ i, Even (d i)) (hd : ∀ i, ExteriorParity K p (d i)) :
    HalfSpinNotIso K (∑ i, d i) := by
  have h2ne : (2 : K) ≠ 0 := by
    intro h
    have hdvd : p ∣ 2 := (CharP.cast_eq_zero_iff K p 2).mp (by simpa using h)
    exact hp2 (le_antisymm (Nat.le_of_dvd (by decide) hdvd) (Fact.out : p.Prime).two_le)
  let : Invertible (2 : K) := invertibleOfNonzero h2ne
  let D : Module.End K (∀ i : Fin k, Fin (d i) → K) :=
    LinearMap.piMap fun i => JordanBlock.shift K (d i)
  have hD : IsNilpotent D :=
    ⟨∑ i, d i, Core.piMap_shift_pow_eq_zero fun i =>
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)⟩
  have hblock : ∀ c, blockCount D c ≠ 0 → ∃ i, d i ≠ 0 ∧ c = d i := fun c hc => by
    rw [blockCount_piMap] at hc
    obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hc
    rw [blockCount_shift] at hi
    split_ifs at hi with hdi
    · exact ⟨i, hdi⟩
    · exact absurd rfl hi
  refine halfSpin_not_iso_of_blockCount_odd_zero d fun a ha => ?_
  have hpar := (Core.exteriorExpAlg K).hasParity_of_jordanBlock (δ := 0) hD
    (fun c hc => by
      obtain ⟨i, _, rfl⟩ := hblock c hc
      rcases heven i with ⟨m, hm⟩
      omega)
    (fun c hc m => by
      obtain ⟨i, _, rfl⟩ := hblock c hc
      rw [Core.exteriorExpAlg_map]
      exact hd i m) a
  rw [Core.exteriorExpAlg_map, show (1 : Module.End K _) + D =
      LinearMap.piMap fun i => JordanBlock.unip K (d i) from
      LinearMap.ext fun _ => funext fun _ => rfl] at hpar
  by_contra hne
  have hmod := hpar 1 Nat.one_pos (Nat.Prime.not_dvd_one Fact.out) hne
  rcases ha with ⟨m, rfl⟩
  omega

/-- Odd-prime (`p ≠ 2`) single-block half-spin separation from `Main.ExteriorParity`.
At `d = 0`, `dim S⁺ = 1 ≠ 0 = dim S⁻`; for positive even `d ≥ 2`,
`dim S⁺ = dim S⁻ = 2 ^ (d - 1)`. -/
theorem halfSpin_not_iso_of_exteriorParity {K : Type u} [Field K]
    {p : ℕ} [Fact p.Prime] [CharP K p] (hp2 : p ≠ 2)
    {d : ℕ} (heven : Even d) (hd : ExteriorParity K p d) :
    HalfSpinNotIso K d := by
  simpa using halfSpin_not_iso_of_partition_exteriorParity (K := K) hp2
    (fun _ : Fin 1 => d) (fun _ => heven) (fun _ => hd)

/-- Unconditional characteristic-`0` half-spin non-isomorphism for all even `n`.
At `n = 0`, `dim S⁺ = 1 ≠ 0 = dim S⁻` (dimension-separated); for positive even `n ≥ 2`,
`dim S⁺ = dim S⁻ = 2 ^ (n - 1)`. -/
theorem halfSpin_not_iso_charZero {K : Type u} [Field K] [CharZero K]
    {n : ℕ} (hn : Even n) :
    HalfSpinNotIso K n := by
  let : Invertible (2 : K) := invertibleOfNonzero two_ne_zero
  let D : Module.End K (∀ _ : Fin 1, Fin n → K) :=
    LinearMap.piMap fun _ : Fin 1 => JordanBlock.shift K n
  have hD : IsNilpotent D :=
    ⟨n, Core.piMap_shift_pow_eq_zero fun _ => le_rfl⟩
  have hpar : ∀ c, blockCount D c ≠ 0 → c % 2 = 0 % 2 := fun c hc => by
    rw [blockCount_piMap] at hc
    obtain ⟨_, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hc
    rw [blockCount_shift] at hi
    split_ifs at hi with hcn
    · rcases hn with ⟨m, rfl⟩
      omega
    · exact absurd rfl hi
  simpa using halfSpin_not_iso_of_blockCount_odd_zero (K := K) (fun _ : Fin 1 => n) fun a ha => by
    by_contra hne
    have h1 : (1 : Module.End K _) + D = LinearMap.piMap fun _ : Fin 1 => JordanBlock.unip K n :=
      LinearMap.ext fun _ => funext fun _ => rfl
    have hmod := charZero_exteriorPower_parity hD hpar a 1 (h1.symm ▸ hne)
    rcases ha with ⟨m, rfl⟩
    omega

/-- Unconditional characteristic-`3` half-spin non-isomorphism for all even `n`.
At `n = 0`, `dim S⁺ = 1 ≠ 0 = dim S⁻` (dimension-separated); for positive even `n ≥ 2`,
`dim S⁺ = dim S⁻ = 2 ^ (n - 1)`. -/
theorem halfSpin_not_iso_charThree {K : Type u} [Field K] [CharP K 3]
    {n : ℕ} (hn : Even n) :
    HalfSpinNotIso K n :=
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  halfSpin_not_iso_of_exteriorParity (by decide) hn (exteriorParity_char3 n)

/-- Unconditional characteristic-`5` half-spin non-isomorphism for `5 ^ k * n` whenever `n ≤ 36`
is even (`n = 0` is dimension-separated; positive even `n ≥ 2` is equidimensional). -/
theorem halfSpin_not_iso_charFive_even_le_36 {K : Type u} [Field K] [CharP K 5]
    {n : ℕ} (hn : Even n) (hn36 : n ≤ 36) (k : ℕ) :
    HalfSpinNotIso K (5 ^ k * n) :=
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hne11 : n ≠ 11 := by rcases hn with ⟨m, rfl⟩; omega
  halfSpin_not_iso_of_exteriorParity (by decide) (hn.mul_left _)
    (exteriorParity_mul_prime_pow (by decide) (exteriorParity_char5_le_36 hn36 hne11) k)

/-- **Corollary 9 (All Odd Primes Half-Spin Non-Isomorphism):** unconditional separation of `S⁺`
and `S⁻` in dimension `p ^ k * d` for every odd prime `p ≠ 2`, every `k : ℕ`, and every even `d`
in the four satisfiable even-`d` Corollary 9 families (`Main.Corollary9EvenBand p d`; `d = 0` is
dimension-separated; positive even `d ≥ 2` is equidimensional with
`dim S⁺ = dim S⁻ = 2 ^ (p ^ k * d - 1)`). -/
theorem halfSpin_not_iso_corollary9 {K : Type u} [Field K]
    {p : ℕ} [Fact p.Prime] [CharP K p] (hp2 : p ≠ 2)
    {d : ℕ} (hd_even : Even d) (hd : Corollary9EvenBand p d) (k : ℕ) :
    HalfSpinNotIso K (p ^ k * d) :=
  halfSpin_not_iso_of_exteriorParity hp2 (hd_even.mul_left _)
    (exteriorParity_mul_prime_pow hp2 (exteriorParity_corollary9 hp2 (Or.inl hd)) k)

end Main
