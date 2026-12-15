/-
Copyright (c) 2026 Spin-Jordan Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Core.HalfSpin.PolarizationEquiv
import Core.HalfSpin.SiegelLift
import Main.CharThreeParity
import Main.CharZeroParity
import Main.ParityFamilies
import Main.TowerParityFamilies
import TauCeti.RepresentationTheory.Spin.Polarization.Split.Even

/-!
# Unipotent Half-Spin Separation: Existential Realizations and Universal `∀ u` Headlines

Thin Layer 4 entry point exposing both:
1. Existential split-even partition realizations (`Main.ExistsUnipHalfSpinSeparated` and
   `Main.exists_unip_halfSpin_separated_*`) on `spinGroup (TauCeti.splitEvenForm K (∑ i, d i))`;
2. Universal `∀ u` very-even `⟨u⟩`-separation headlines over independent universes `{K : Type u}`
   and `{V : Type v}`, arbitrary finite-dimensional `(V, Q)`, arbitrary even polarization `P`
   (`P.line = ⊥`, no explicit `Q.Nondegenerate`), and arbitrary very-even unipotent
   `u : spinGroup Q` (handling both lifts `±u`, with no unipotency assumption on
   `TauCeti.spinRep Q P u`):
   - `Main.halfSpin_not_conjugate_charZero` (all very-even unipotents, char `0`, no explicit
     `[Invertible (2 : K)]`),
   - `Main.halfSpin_not_conjugate_of_exteriorParity` (general `Main.ExteriorParity K p` bridge),
   - `Main.halfSpin_not_conjugate_charThree` (all very-even unipotents, char `3`),
   - `Main.halfSpin_not_conjugate_charFive_even_le_36` (`m = 5 ^ e * d` with `d ≤ 36`, char `5`),
   - `Main.halfSpin_not_conjugate_corollary9` (`m = p ^ e * d` with `Main.Corollary9EvenBand p d`,
     all odd primes).

Boundary note: at `∑ i, d i = 0` (resp. `Module.finrank K V = 0`), `dim S⁺ = 1 ≠ 0 = dim S⁻`
(already separated by dimension, while `spinGroup Q = {±1}` still non-trivially realizes both
signs `c = ±1`); for all positive even `∑ i, d i ≥ 2` (resp. `Module.finrank K V = 2 * l ≥ 2`),
`dim S⁺ = dim S⁻ = 2 ^ (l - 1)` is the equidimensional representation-theoretic regime where
`u = 1` does not separate `S⁺` from `S⁻`.
-/

open LinearMap Module Module.End

namespace Main

universe u v

/-- Existence of a full-space unipotent element
`u : spinGroup (TauCeti.splitEvenForm K (∑ i, d i))` that stabilizes the split Lagrangian with
Jordan partition `d : Fin k → ℕ` and separates `S⁺` from `S⁻` at `u` itself
(`Core.HalfSpin.HalfSpinNotConjugateAt`). At `∑ i, d i = 0`, `dim S⁺ = 1 ≠ 0 = dim S⁻`
(dimension-separated); for positive even `∑ i, d i ≥ 2`, `dim S⁺ = dim S⁻ = 2 ^ (∑ i, d i - 1)`
is equidimensional and `u = 1` fails to separate. -/
def ExistsUnipHalfSpinSeparated (K : Type u) [CommRing K] [Invertible (2 : K)]
    {k : ℕ} (d : Fin k → ℕ) : Prop :=
  Core.HalfSpin.ExistsUnipHalfSpinSeparatedOn
    (TauCeti.splitEvenPolarization K (∑ i, d i))
    (TauCeti.splitEvenPolarization_line K (∑ i, d i)) d

/-- Split-even single-element unipotent half-spin separation from vanishing `1`-block count in all
odd exterior powers of `LinearMap.piMap (fun i => JordanBlock.unip K (d i))`. -/
theorem exists_unip_halfSpin_separated_of_blockCount_odd_zero {K : Type u} [Field K]
    [Invertible (2 : K)] {k : ℕ} (d : Fin k → ℕ)
    (hodd : ∀ a : ℕ, Odd a →
      blockCount
        (exteriorPower.map a (LinearMap.piMap fun i => JordanBlock.unip K (d i)) - 1) 1 = 0) :
    ExistsUnipHalfSpinSeparated K d := by
  have : Module.Finite K (TauCeti.splitEvenPolarization K (∑ i, d i)).W :=
    Module.Finite.of_basis (TauCeti.splitEvenBasis K (∑ i, d i))
  have hfin : ∑ i, d i = Module.finrank K (TauCeti.splitEvenPolarization K (∑ i, d i)).W := by
    rw [Module.finrank_eq_card_basis (TauCeti.splitEvenBasis K (∑ i, d i)), Fintype.card_fin]
  exact Core.HalfSpin.exists_unipotent_halfSpinNotConjugateAt_of_partition
    (TauCeti.splitEvenPolarization K (∑ i, d i))
    (TauCeti.splitEvenPolarization_line K (∑ i, d i)) d hfin hodd

/-- Odd-prime multi-block partition unipotent half-spin separation from `Main.ExteriorParity`.
Dimension-separated at `∑ i, d i = 0`; equidimensional (`dim S⁺ = dim S⁻ = 2 ^ (∑ i, d i - 1)`)
for every positive even sum `∑ i, d i ≥ 2`. -/
theorem exists_unip_halfSpin_separated_of_partition_exteriorParity {K : Type u} [Field K]
    {p : ℕ} [Fact p.Prime] [CharP K p] [Invertible (2 : K)] {k : ℕ} (d : Fin k → ℕ)
    (heven : ∀ i, Even (d i)) (hd : ∀ i, ExteriorParity K p (d i)) :
    ExistsUnipHalfSpinSeparated K d :=
  let ⟨hD, hblock, h1⟩ := Core.piMap_shift_unip_data (K := K) d
  exists_unip_halfSpin_separated_of_blockCount_odd_zero d fun a ⟨m, hm⟩ => h1 ▸
    (exteriorPower_hasParity_of_exteriorParity (δ := 0) hD
      (fun c hc => by obtain ⟨i, _, rfl⟩ := (hblock c).mp hc; exact Nat.even_iff.mp (heven i))
      (fun c hc => by obtain ⟨i, _, rfl⟩ := (hblock c).mp hc; exact hd i) a).blockCount_eq_zero
      (Nat.Prime.not_dvd_one Fact.out) (by omega)

/-- Unconditional characteristic-`0` unipotent half-spin separation for all even partitions
`d : Fin k → ℕ` (dimension-separated at `∑ i, d i = 0`; equidimensional for `∑ i, d i ≥ 2`). -/
theorem exists_unip_halfSpin_separated_charZero {K : Type u} [Field K] [CharZero K]
    {k : ℕ} (d : Fin k → ℕ) (hd : ∀ i, Even (d i)) :
    ExistsUnipHalfSpinSeparated K d :=
  let ⟨hD, hblock, h1⟩ := Core.piMap_shift_unip_data (K := K) d
  exists_unip_halfSpin_separated_of_blockCount_odd_zero d fun a ⟨m, hm⟩ => h1 ▸
    HasParity.blockCount_eq_zero (p := 0) (ε := a * (0 + 1) + 1)
      (fun c _ _ hne => charZero_exteriorPower_parity hD
        (fun c hc => by obtain ⟨i, _, rfl⟩ := (hblock c).mp hc; exact Nat.even_iff.mp (hd i))
        a c hne) (by decide) (by omega)

/-- Unconditional characteristic-`3` unipotent half-spin separation for all even partitions
`d : Fin k → ℕ`. At `∑ i, d i = 0`, `dim S⁺ = 1 ≠ 0 = dim S⁻` (dimension-separated); for positive
even `∑ i, d i ≥ 2`, `dim S⁺ = dim S⁻ = 2 ^ (∑ i, d i - 1)` is equidimensional. -/
theorem exists_unip_halfSpin_separated_charThree {K : Type u} [Field K] [CharP K 3]
    [Invertible (2 : K)] {k : ℕ} (d : Fin k → ℕ) (hd : ∀ i, Even (d i)) :
    ExistsUnipHalfSpinSeparated K d :=
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  exists_unip_halfSpin_separated_of_partition_exteriorParity d hd fun i =>
    exteriorParity_char3 (d i)

/-- Unconditional characteristic-`5` unipotent half-spin separation for all partitions
`fun i => 5 ^ e i * d i` with even `d i ≤ 36`. At `∑ i, 5 ^ e i * d i = 0`,
`dim S⁺ = 1 ≠ 0 = dim S⁻` (dimension-separated); for positive even sum,
`dim S⁺ = dim S⁻ = 2 ^ (∑ i, 5 ^ e i * d i - 1)` is equidimensional. -/
theorem exists_unip_halfSpin_separated_charFive_even_le_36 {K : Type u} [Field K] [CharP K 5]
    [Invertible (2 : K)] {m : ℕ} (d e : Fin m → ℕ)
    (hd : ∀ i, Even (d i)) (hle : ∀ i, d i ≤ 36) :
    ExistsUnipHalfSpinSeparated K (fun i => 5 ^ e i * d i) :=
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  exists_unip_halfSpin_separated_of_partition_exteriorParity (fun i => 5 ^ e i * d i)
    (fun i => (hd i).mul_left _) fun i =>
      exteriorParity_mul_prime_pow (by decide)
        (exteriorParity_char5_le_36 (hle i) (by rcases hd i with ⟨t, ht⟩; omega)) (e i)

/-- **Tower-Settled All-Odd-Primes Multi-Block Unipotent Half-Spin Separation:** unconditional
single-element `⟨u⟩`-separation of `S⁺` and `S⁻` for every odd prime `p` (`[CharP K p]` and
`[Invertible (2 : K)]`) and every even block-size vector `d : Fin m → ℕ` in `Main.TowerSettled p`.
At `∑ i, d i = 0`, `dim S⁺ = 1 ≠ 0 = dim S⁻` (dimension-separated); for positive even sum,
`dim S⁺ = dim S⁻ = 2 ^ (∑ i, d i - 1)` is equidimensional. -/
theorem exists_unip_halfSpin_separated_towerSettled {K : Type u} [Field K]
    {p : ℕ} [Fact p.Prime] [CharP K p] [Invertible (2 : K)]
    {m : ℕ} (d : Fin m → ℕ)
    (hd : ∀ i, Even (d i)) (htower : ∀ i, TowerSettled p (d i)) :
    ExistsUnipHalfSpinSeparated K d := by
  have hp2 : p ≠ 2 := fun h =>
    (isUnit_of_invertible (2 : K)).ne_zero (by simpa [h] using CharP.cast_eq_zero K p)
  exact exists_unip_halfSpin_separated_of_partition_exteriorParity d hd fun i =>
    exteriorParity_of_towerSettled hp2 (htower i)

/-- **Corollary 9 (All Odd Primes Multi-Block Unipotent Half-Spin Separation):** unconditional
single-element `⟨u⟩`-separation of `S⁺` and `S⁻` for every odd prime `p`, every exponent vector
`e : Fin m → ℕ`, and every even block-size vector `d : Fin m → ℕ` in the four satisfiable even-`d`
Corollary 9 families (`Main.Corollary9EvenBand p (d i)`). At `∑ i, p ^ e i * d i = 0`,
`dim S⁺ = 1 ≠ 0 = dim S⁻` (dimension-separated); for positive even sum,
`dim S⁺ = dim S⁻ = 2 ^ (∑ i, p ^ e i * d i - 1)` is equidimensional. -/
theorem exists_unip_halfSpin_separated_corollary9 {K : Type u} [Field K]
    {p : ℕ} [Fact p.Prime] [CharP K p] [Invertible (2 : K)]
    {m : ℕ} (d e : Fin m → ℕ)
    (hd : ∀ i, Even (d i)) (hband : ∀ i, Corollary9EvenBand p (d i)) :
    ExistsUnipHalfSpinSeparated K (fun i => p ^ e i * d i) :=
  exists_unip_halfSpin_separated_towerSettled (fun i => p ^ e i * d i)
    (fun i => (hd i).mul_left _) fun i => .mulPrimePow (e i) (.corollary9 (Or.inl (hband i)))

section UniversalHalfSpin

variable {K : Type u} {V : Type v} [Field K] [AddCommGroup V] [Module K V] [Module.Finite K V]
  {Q : QuadraticForm K V}

/-- **Universal Characteristic-`0` Very-Even Half-Spin Separation**: over any `[Field K]` with
`[CharZero K]` (omitting redundant `[Invertible (2 : K)]`), any finite-dimensional `(V, Q)`, any
even polarization `P` (`P.line = ⊥`, no explicit `Q.Nondegenerate`), and any `u : spinGroup Q`
whose vector action is even-block unipotent (handling both lifts `±u`, without assuming unipotency
on `TauCeti.spinRep Q P u`), the half-spin representations `S⁺` and `S⁻` are not conjugate at `u`.
At `Module.finrank K V = 0`, `dim S⁺ = 1 ≠ 0 = dim S⁻` (dimension-separated); for positive even
`Module.finrank K V = 2 * l ≥ 2`, `dim S⁺ = dim S⁻ = 2 ^ (l - 1)` is equidimensional. -/
theorem halfSpin_not_conjugate_charZero [CharZero K]
    (P : TauCeti.SpinPolarizationData Q) (hline : P.line = ⊥) (u : spinGroup Q)
    (hu : IsEvenUnipotent (CliffordAlgebra.spinVectorAction Q u).toLinearMap) :
    Core.HalfSpin.HalfSpinNotConjugateAt P hline u :=
  Core.HalfSpin.halfSpinNotConjugateAt_of_veryEven_of_nilpotent_odd_zero P hline u hu
    fun D hD _ hbc a ⟨m, hm⟩ =>
      HasParity.blockCount_eq_zero (p := 0) (ε := a * (0 + 1) + 1)
        (fun c _ _ hne => charZero_exteriorPower_parity hD
          (fun c hc => Nat.even_iff.mp (hu.even_of_blockCount_ne_zero (by rw [hbc c]; omega)))
          a c hne) (by decide) (by omega)

section PrimeChar

variable [Invertible (2 : K)] (P : TauCeti.SpinPolarizationData Q) (hline : P.line = ⊥)
  (u : spinGroup Q) (hu : IsEvenUnipotent (CliffordAlgebra.spinVectorAction Q u).toLinearMap)
include hline hu

/-- **Universal Prime-Characteristic Exterior-Parity Half-Spin Separation**: for any prime `p` with
`[CharP K p]` and `[Invertible (2 : K)]`, any even polarization `P` (`P.line = ⊥`), and any
even-block unipotent `u : spinGroup Q` (covering both lifts `±u`), `Main.ExteriorParity K p m` on
every occurring Jordan block size implies `HalfSpinNotConjugateAt P hline u` (dimension-separated
at `Module.finrank K V = 0`, equidimensional for positive even `Module.finrank K V = 2 * l ≥ 2`). -/
theorem halfSpin_not_conjugate_of_exteriorParity
    {p : ℕ} [Fact p.Prime] [CharP K p]
    (hep : ∀ m, blockCount ((CliffordAlgebra.spinVectorAction Q u).toLinearMap - 1) m ≠ 0 →
      ExteriorParity K p m) :
    Core.HalfSpin.HalfSpinNotConjugateAt P hline u :=
  Core.HalfSpin.halfSpinNotConjugateAt_of_veryEven_of_nilpotent_odd_zero P hline u hu
    fun D hD _ hbc a ⟨m, hm⟩ =>
      (exteriorPower_hasParity_of_exteriorParity (δ := 0) hD
        (fun c hc => Nat.even_iff.mp (hu.even_of_blockCount_ne_zero (by rw [hbc c]; omega)))
        (fun c hc => hep c (by rw [hbc c]; omega)) a).blockCount_eq_zero
        (Nat.Prime.not_dvd_one Fact.out) (by omega)

/-- **Universal Characteristic-`3` Very-Even Half-Spin Separation**: unconditional `⟨u⟩`-separation
for every even-block unipotent `u : spinGroup Q` and even polarization `P` (`P.line = ⊥`),
dimension-separated at `Module.finrank K V = 0` and equidimensional for `Module.finrank K V ≥ 2`. -/
theorem halfSpin_not_conjugate_charThree [CharP K 3] :
    Core.HalfSpin.HalfSpinNotConjugateAt P hline u :=
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  halfSpin_not_conjugate_of_exteriorParity P hline u hu fun m _ => exteriorParity_char3 m

/-- **Universal Characteristic-`5` Very-Even Half-Spin Separation (`m = 5 ^ e * d`, `d ≤ 36`)**:
unconditional `⟨u⟩`-separation whenever each occurring block size factors as `5 ^ e * d` with
`d ≤ 36` (`d ≠ 11` follows from `hu`). Dimension-separated at `Module.finrank K V = 0` and
equidimensional for positive even `Module.finrank K V = 2 * l ≥ 2`. -/
theorem halfSpin_not_conjugate_charFive_even_le_36 [CharP K 5]
    (hm : ∀ m, blockCount ((CliffordAlgebra.spinVectorAction Q u).toLinearMap - 1) m ≠ 0 →
      ∃ e d, m = 5 ^ e * d ∧ d ≤ 36) :
    Core.HalfSpin.HalfSpinNotConjugateAt P hline u :=
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  halfSpin_not_conjugate_of_exteriorParity P hline u hu fun m hmbc => by
    obtain ⟨e, d, rfl, hd36⟩ := hm m hmbc
    have hd11 : d ≠ 11 := fun h11 =>
      hmbc (hu.odd_blockCount_eq_zero _ (h11 ▸ (by decide : Odd 5).pow.mul (by decide)))
    exact exteriorParity_mul_prime_pow (by decide) (exteriorParity_char5_le_36 hd36 hd11) e

/-- **Universal Tower-Settled Very-Even Half-Spin Separation**: unconditional `⟨u⟩`-separation for
any prime `p` with `[CharP K p] [Invertible (2 : K)]` (automatically `p ≠ 2`), independent universes
`{K : Type u} {V : Type v}`, arbitrary finite-dimensional `(V, Q)`, arbitrary even polarization `P`
(`P.line = ⊥`, no explicit `Q.Nondegenerate`), and arbitrary even-block unipotent `u : spinGroup Q`
(covering both lifts `±u`) whose occurring Jordan block sizes satisfy `Main.TowerSettled p m`.
At `Module.finrank K V = 0`, `dim S⁺ = 1 ≠ 0 = dim S⁻` (dimension-separated); for positive even
`Module.finrank K V = 2 * l ≥ 2`, `dim S⁺ = dim S⁻ = 2 ^ (l - 1)` is equidimensional. -/
theorem halfSpin_not_conjugate_towerSettled
    {p : ℕ} [Fact p.Prime] [CharP K p]
    (hm : ∀ m, blockCount ((CliffordAlgebra.spinVectorAction Q u).toLinearMap - 1) m ≠ 0 →
      TowerSettled p m) :
    Core.HalfSpin.HalfSpinNotConjugateAt P hline u := by
  have hp2 : p ≠ 2 := fun h =>
    (isUnit_of_invertible (2 : K)).ne_zero (by simpa [h] using CharP.cast_eq_zero K p)
  exact halfSpin_not_conjugate_of_exteriorParity P hline u hu fun m hmbc =>
    exteriorParity_of_towerSettled hp2 (hm m hmbc)

/-- **Corollary 9 (Universal All-Odd-Primes Very-Even Half-Spin Separation)**: unconditional
`⟨u⟩`-separation for any prime `p` with `[CharP K p] [Invertible (2 : K)]` (automatically `p ≠ 2`),
even polarization `P` (`P.line = ⊥`), and even-block unipotent `u : spinGroup Q` whose occurring
block sizes factor as `p ^ e * d` with `Main.Corollary9EvenBand p d` (dimension-separated at
`Module.finrank K V = 0`, equidimensional for positive even `Module.finrank K V = 2 * l ≥ 2`). -/
theorem halfSpin_not_conjugate_corollary9
    {p : ℕ} [Fact p.Prime] [CharP K p]
    (hm : ∀ m, blockCount ((CliffordAlgebra.spinVectorAction Q u).toLinearMap - 1) m ≠ 0 →
      ∃ e d, m = p ^ e * d ∧ Corollary9EvenBand p d) :
    Core.HalfSpin.HalfSpinNotConjugateAt P hline u :=
  halfSpin_not_conjugate_towerSettled P hline u hu fun m hmbc => by
    obtain ⟨e, d, rfl, hband⟩ := hm m hmbc
    exact .mulPrimePow e (.corollary9 (Or.inl hband))

end PrimeChar

end UniversalHalfSpin

end Main
