/-
Copyright (c) 2026 Spin-Jordan Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ForMathlib.RepresentationTheory.Symmetric.SpechtCentralIdempotent
import Mathlib.Data.Nat.Factorial.NatCast

/-!
# Hook-Length Bounds and Two-Row `p`-Core Partitions

Establishes universal Young-diagram hook-length bounds and unit / non-divisibility criteria for
hook-length products over arbitrary semirings, characteristic-`p` rings (via Mathlib's
`CharP.isUnit_natCast_iff`), and commutative rings where `p` is nilpotent (via Mathlib's
`IsUnit.natCast_of_isNilpotent_of_coprime`). Specializes these to the two-row partitions
`Nat.Partition.twoRowPartition n k hk` and packages the combined two-row and conjugate
`OrthogonalIdempotents` family of defect-0 Specht central idempotents.
-/

namespace YoungDiagram

/-- Every cell of a Young diagram has hook length at most the top-left hook length. -/
theorem hookLength_le_hookLength_zero (D : YoungDiagram) (c : ℕ × ℕ) :
    D.hookLength c ≤ D.hookLength (0, 0) := by
  have hrow : D.rowLen c.1 ≤ D.rowLen 0 := D.rowLen_anti 0 c.1 (Nat.zero_le _)
  have hcol : D.colLen c.2 ≤ D.colLen 0 := D.colLen_anti 0 c.2 (Nat.zero_le _)
  simp only [hookLength, armLength, legLength]
  omega

/-- For any nonempty Young diagram, the top-left hook length is `rowLen 0 + colLen 0 - 1`. -/
theorem hookLength_zero_eq (D : YoungDiagram) (h0 : (0, 0) ∈ D) :
    D.hookLength (0, 0) = D.rowLen 0 + D.colLen 0 - 1 := by
  have hrow : 0 < D.rowLen 0 := mem_iff_lt_rowLen.mp h0
  have hcol : 0 < D.colLen 0 := mem_iff_lt_colLen.mp h0
  simp only [hookLength, armLength, legLength]
  omega

/-- Every cell of a Young diagram has hook length at most `D.rowLen 0 + D.colLen 0 - 1`. -/
theorem hookLength_le_rowLen_add_colLen_sub_one (D : YoungDiagram) {c : ℕ × ℕ} (hc : c ∈ D) :
    D.hookLength c ≤ D.rowLen 0 + D.colLen 0 - 1 := by
  have h0 : (0, 0) ∈ D := D.up_left_mem (Nat.zero_le _) (Nat.zero_le _) hc
  exact (D.hookLength_le_hookLength_zero c).trans_eq (D.hookLength_zero_eq h0)

/-- If every hook length of `D` casts to a unit in a semiring `R`, then so does their product. -/
theorem isUnit_prod_hookLength_of_forall {R : Type*} [Semiring R] (D : YoungDiagram)
    (h : ∀ c ∈ D.cells, IsUnit (D.hookLength c : R)) :
    IsUnit ((∏ c ∈ D.cells, D.hookLength c : ℕ) : R) := by
  refine Finset.prod_induction _ (fun m : ℕ => IsUnit (m : R)) ?_ ?_ h
  · intro a b ha hb
    rw [Nat.cast_mul]
    exact ha.mul hb
  · simp

/-- Over any semiring `R`, if `B!` is a unit and `D.rowLen 0 + D.colLen 0 - 1 ≤ B`, then the
product of all hook lengths of `D` is a unit in `R`. -/
theorem isUnit_prod_hookLength_of_factorial {R : Type*} [Semiring R] (D : YoungDiagram) {B : ℕ}
    (hle : D.rowLen 0 + D.colLen 0 - 1 ≤ B) (hB : IsUnit (B.factorial : R)) :
    IsUnit ((∏ c ∈ D.cells, D.hookLength c : ℕ) : R) := by
  refine D.isUnit_prod_hookLength_of_forall fun c hc => ?_
  have hc' : c ∈ D := by simpa using hc
  obtain ⟨q, hq⟩ := Nat.dvd_factorial (D.hookLength_pos c)
    ((D.hookLength_le_rowLen_add_colLen_sub_one hc').trans hle)
  rw [hq, Nat.cast_mul] at hB
  exact ((Nat.cast_commute _ _).isUnit_mul_iff.mp hB).1

/-- A prime exceeding every hook length of `D` does not divide the product of its hook lengths. -/
theorem not_dvd_prod_hookLength_of_forall_lt (D : YoungDiagram) {p : ℕ} (hp : p.Prime)
    (hlt : ∀ c ∈ D.cells, D.hookLength c < p) :
    ¬ p ∣ ∏ c ∈ D.cells, D.hookLength c := by
  rw [hp.prime.dvd_finsetProd_iff]
  rintro ⟨c, hc, hdvd⟩
  exact Nat.not_dvd_of_pos_of_lt (D.hookLength_pos c) (hlt c hc) hdvd

/-- Subtraction-free non-divisibility criterion: if `p` is prime and `D.rowLen 0 + D.colLen 0 ≤ p`,
then `p` does not divide the product of the hook lengths of `D`. -/
theorem not_dvd_prod_hookLength_of_rowLen_add_colLen_le (D : YoungDiagram) {p : ℕ}
    (hp : p.Prime) (hle : D.rowLen 0 + D.colLen 0 ≤ p) :
    ¬ p ∣ ∏ c ∈ D.cells, D.hookLength c := by
  refine D.not_dvd_prod_hookLength_of_forall_lt hp fun c hc => ?_
  have hc' : c ∈ D := by simpa using hc
  have h0 : (0, 0) ∈ D := D.up_left_mem (Nat.zero_le _) (Nat.zero_le _) hc'
  have hrow : 0 < D.rowLen 0 := mem_iff_lt_rowLen.mp h0
  have hcol : 0 < D.colLen 0 := mem_iff_lt_colLen.mp h0
  have hbound := D.hookLength_le_rowLen_add_colLen_sub_one hc'
  omega

end YoungDiagram

namespace Nat.Partition

section GeneralHookProd

/-- Over any semiring `R`, if every hook length of `μ` is a unit in `R`, so is `μ.hookProd`. -/
theorem isUnit_hookProd_of_forall {R : Type*} [Semiring R] {n : ℕ} (μ : n.Partition)
    (h : ∀ c ∈ (YoungDiagram.ofPartition μ).cells,
      IsUnit ((YoungDiagram.ofPartition μ).hookLength c : R)) :
    IsUnit (μ.hookProd : R) :=
  (YoungDiagram.ofPartition μ).isUnit_prod_hookLength_of_forall h

/-- Over any semiring `R`, if `B!` is a unit and `rowLen 0 + colLen 0 - 1 ≤ B` for `μ`, then
`μ.hookProd` is a unit in `R`. -/
theorem isUnit_hookProd_of_factorial {R : Type*} [Semiring R] {n B : ℕ} {μ : n.Partition}
    (hle : (YoungDiagram.ofPartition μ).rowLen 0 + (YoungDiagram.ofPartition μ).colLen 0 - 1 ≤ B)
    (hB : IsUnit (B.factorial : R)) : IsUnit (μ.hookProd : R) :=
  (YoungDiagram.ofPartition μ).isUnit_prod_hookLength_of_factorial hle hB

/-- Subtraction-free non-divisibility criterion for `μ.hookProd`. -/
theorem not_dvd_hookProd_of_rowLen_add_colLen_le {n p : ℕ} (hp : p.Prime) {μ : n.Partition}
    (hle : (YoungDiagram.ofPartition μ).rowLen 0 + (YoungDiagram.ofPartition μ).colLen 0 ≤ p) :
    ¬ p ∣ μ.hookProd :=
  (YoungDiagram.ofPartition μ).not_dvd_prod_hookLength_of_rowLen_add_colLen_le hp hle

/-- Over any characteristic-`p` ring (`p` prime), `μ.hookProd` is a unit whenever
`p ∤ μ.hookProd`. -/
theorem isUnit_hookProd_of_charP {R : Type*} [Ring R] {n p : ℕ} [CharP R p] (hp : p.Prime)
    {μ : n.Partition} (hndvd : ¬ p ∣ μ.hookProd) : IsUnit (μ.hookProd : R) :=
  (CharP.isUnit_natCast_iff hp).mpr hndvd

/-- Over any commutative ring `R` in which prime `p` is nilpotent, `μ.hookProd` is a unit whenever
`p ∤ μ.hookProd`. -/
theorem isUnit_hookProd_of_isNilpotent {R : Type*} [CommRing R] {n p : ℕ}
    (hnil : IsNilpotent (p : R)) (hp : p.Prime) {μ : n.Partition} (hndvd : ¬ p ∣ μ.hookProd) :
    IsUnit (μ.hookProd : R) :=
  IsUnit.natCast_of_isNilpotent_of_coprime hnil (hp.coprime_iff_not_dvd.mpr hndvd)

end GeneralHookProd

section TwoRow

/-- The two-row partition `(n - k, k)` of `n` (with `2 * k ≤ n`), recovering `indiscrete n` at
`k = 0`. -/
def twoRowPartition (n k : ℕ) (hk : 2 * k ≤ n) : n.Partition :=
  Nat.Partition.ofSums n {n - k, k} (by simp; omega)

@[simp]
theorem twoRowPartition_zero (n : ℕ) :
    twoRowPartition n 0 (Nat.zero_le n) = indiscrete n := by
  apply Nat.Partition.ext
  by_cases hn : n = 0
  · subst hn; simp [twoRowPartition]
  · have h0 : Multiset.filter (fun x : ℕ => ¬x = 0) {0} = 0 :=
      Multiset.eq_zero_of_forall_notMem (by simp)
    simp [twoRowPartition, hn, Multiset.insert_eq_cons, h0]

@[simp]
theorem twoRowPartition_parts_of_pos {n k : ℕ} (hk : 2 * k ≤ n) (hk0 : 0 < k) :
    (twoRowPartition n k hk).parts = {n - k, k} := by
  have h1 : n - k ≠ 0 := by omega
  have h2 : k ≠ 0 := hk0.ne'
  simp [twoRowPartition, Multiset.filter_eq_self, h1, h2]

theorem sort_parts_twoRowPartition_of_pos {n k : ℕ} (hk : 2 * k ≤ n) (hk0 : 0 < k) :
    (twoRowPartition n k hk).parts.sort (· ≥ ·) = [n - k, k] := by
  rw [twoRowPartition_parts_of_pos hk hk0, Multiset.insert_eq_cons,
    Multiset.sort_cons _ _ _ (by simp; omega), Multiset.sort_singleton]

/-- Every row length of the Young diagram of `twoRowPartition n k hk` is given uniformly by
`[n - k, k].getD i 0`. -/
theorem rowLen_ofPartition_twoRowPartition {n k : ℕ} (hk : 2 * k ≤ n) (i : ℕ) :
    (YoungDiagram.ofPartition (twoRowPartition n k hk)).rowLen i = [n - k, k].getD i 0 := by
  rw [YoungDiagram.rowLen_ofPartition]
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · rw [twoRowPartition_zero]
    by_cases hn : n = 0
    · subst hn
      have h0 : (indiscrete 0).parts = 0 := by simp
      rw [h0, Multiset.sort_zero]
      cases i with
      | zero => rfl
      | succ j => cases j <;> rfl
    · rw [indiscrete_parts hn, Multiset.sort_singleton]
      cases i with
      | zero => simp
      | succ j => cases j <;> rfl
  · rw [sort_parts_twoRowPartition_of_pos hk hk0]

@[simp]
theorem rowLen_ofPartition_twoRowPartition_zero {n k : ℕ} (hk : 2 * k ≤ n) :
    (YoungDiagram.ofPartition (twoRowPartition n k hk)).rowLen 0 = n - k :=
  rowLen_ofPartition_twoRowPartition hk 0

@[simp]
theorem rowLen_ofPartition_twoRowPartition_one {n k : ℕ} (hk : 2 * k ≤ n) :
    (YoungDiagram.ofPartition (twoRowPartition n k hk)).rowLen 1 = k :=
  rowLen_ofPartition_twoRowPartition hk 1

theorem colLen_zero_ofPartition_twoRowPartition_le {n k : ℕ} (hk : 2 * k ≤ n) :
    (YoungDiagram.ofPartition (twoRowPartition n k hk)).colLen 0 ≤ 2 := by
  rw [YoungDiagram.colLen_zero_ofPartition, twoRowPartition, ofSums_parts]
  exact (Multiset.card_le_card (Multiset.filter_le _ _)).trans (by simp)

/-- Every partition `μ` of `n` whose Young diagram has at most two rows (`colLen 0 ≤ 2`) is a
two-row partition `twoRowPartition n k hk`. -/
theorem exists_twoRowPartition_of_colLen_le_two {n : ℕ} {μ : n.Partition}
    (hcol : (YoungDiagram.ofPartition μ).colLen 0 ≤ 2) :
    ∃ k, ∃ hk : 2 * k ≤ n, μ = twoRowPartition n k hk := by
  rw [YoungDiagram.colLen_zero_ofPartition] at hcol
  have hlen : (μ.parts.sort (· ≥ ·)).length ≤ 2 := by
    simpa [Multiset.length_sort] using hcol
  have hcoe : (μ.parts.sort (· ≥ ·) : Multiset ℕ) = μ.parts := Multiset.sort_eq _ _
  have hsorted : (μ.parts.sort (· ≥ ·)).Pairwise (· ≥ ·) := Multiset.pairwise_sort _ _
  match hsort : μ.parts.sort (· ≥ ·) with
  | [] =>
    have h0 : μ.parts = 0 := by rw [← hcoe, hsort]; rfl
    have hn : n = 0 := by rw [← μ.parts_sum, h0]; rfl
    subst hn
    refine ⟨0, Nat.zero_le 0, Nat.Partition.ext ?_⟩
    simp
  | [a] =>
    have ha : μ.parts = {a} := by rw [← hcoe, hsort]; rfl
    have hsum : a = n := by simpa [ha] using μ.parts_sum
    have hpos : 0 < a := μ.parts_pos (by simp [ha])
    refine ⟨0, Nat.zero_le n, Nat.Partition.ext ?_⟩
    rw [twoRowPartition_zero, indiscrete_parts (by omega), ha, hsum]
  | [a, b] =>
    rw [hsort] at hsorted
    have hba : b ≤ a := (List.pairwise_cons.mp hsorted).1 b (by simp)
    have hab : μ.parts = {a, b} := by rw [← hcoe, hsort]; rfl
    have hsum : a + b = n := by simpa [hab] using μ.parts_sum
    have hbpos : 0 < b := μ.parts_pos (by simp [hab])
    refine ⟨b, by omega, Nat.Partition.ext ?_⟩
    rw [twoRowPartition_parts_of_pos (by omega) hbpos, hab, show n - b = a by omega]
  | _ :: _ :: _ :: _ =>
    rw [hsort] at hlen
    simp at hlen

theorem hookLength_ofPartition_twoRowPartition_le {n k : ℕ} (hk : 2 * k ≤ n) {c : ℕ × ℕ}
    (hc : c ∈ YoungDiagram.ofPartition (twoRowPartition n k hk)) :
    (YoungDiagram.ofPartition (twoRowPartition n k hk)).hookLength c ≤ n - k + 1 := by
  have hbound :=
    (YoungDiagram.ofPartition (twoRowPartition n k hk)).hookLength_le_rowLen_add_colLen_sub_one hc
  have hrow := rowLen_ofPartition_twoRowPartition_zero hk
  have hcol := colLen_zero_ofPartition_twoRowPartition_le hk
  omega

/-- Over any semiring `R`, `(twoRowPartition n k hk).hookProd` is a unit whenever `(n - k + 1)!`
is a unit in `R`. -/
theorem isUnit_hookProd_twoRowPartition {R : Type*} [Semiring R] {n k : ℕ} (hk : 2 * k ≤ n)
    (hfac : IsUnit ((n - k + 1).factorial : R)) :
    IsUnit ((twoRowPartition n k hk).hookProd : R) :=
  isUnit_hookProd_of_factorial (by
    have hrow := rowLen_ofPartition_twoRowPartition_zero hk
    have hcol := colLen_zero_ofPartition_twoRowPartition_le hk
    omega) hfac

section TwoRowPrimeBound

variable {n k p : ℕ} (hp : p.Prime) (hk : 2 * k ≤ n) (hlt : n - k + 1 < p)
include hp hlt

/-- If `p` is prime and `n - k + 1 < p`, then `p` does not divide
`(twoRowPartition n k hk).hookProd`. -/
theorem not_dvd_hookProd_twoRowPartition :
    ¬ p ∣ (twoRowPartition n k hk).hookProd :=
  not_dvd_hookProd_of_rowLen_add_colLen_le hp <| by
    have hrow := rowLen_ofPartition_twoRowPartition_zero hk
    have hcol := colLen_zero_ofPartition_twoRowPartition_le hk
    omega

/-- Over any characteristic-`p` ring (`p` prime), `(twoRowPartition n k hk).hookProd` is a unit
whenever `n - k + 1 < p`. -/
theorem isUnit_hookProd_twoRowPartition_of_charP {R : Type*} [Ring R] [CharP R p] :
    IsUnit ((twoRowPartition n k hk).hookProd : R) :=
  isUnit_hookProd_of_charP hp (not_dvd_hookProd_twoRowPartition hp hk hlt)

/-- Over any commutative ring `R` with `p` prime and nilpotent, `(twoRowPartition n k hk).hookProd`
is a unit whenever `n - k + 1 < p`. -/
theorem isUnit_hookProd_twoRowPartition_of_isNilpotent {R : Type*} [CommRing R]
    (hnil : IsNilpotent (p : R)) :
    IsUnit ((twoRowPartition n k hk).hookProd : R) :=
  isUnit_hookProd_of_isNilpotent hnil hp (not_dvd_hookProd_twoRowPartition hp hk hlt)

end TwoRowPrimeBound

section PrimeSpecialization

variable {k p : ℕ} (hp : p.Prime) (hk2 : 2 ≤ k) (hk : 2 * k ≤ p)
include hp hk2

/-- Specialization to `n = p`: every two-row partition `(p - k, k)` with `2 ≤ k` and `2 * k ≤ p`
is a `p`-core. -/
theorem not_dvd_hookProd_twoRowPartition_prime :
    ¬ p ∣ (twoRowPartition p k hk).hookProd :=
  not_dvd_hookProd_twoRowPartition hp hk (by omega)

/-- Specialization to `n = p` over any characteristic-`p` ring (`p` prime). -/
theorem isUnit_hookProd_twoRowPartition_prime_of_charP {R : Type*} [Ring R] [CharP R p] :
    IsUnit ((twoRowPartition p k hk).hookProd : R) :=
  isUnit_hookProd_of_charP hp (not_dvd_hookProd_twoRowPartition_prime hp hk2 hk)

/-- Specialization to `n = p` over any commutative ring where prime `p` is nilpotent. -/
theorem isUnit_hookProd_twoRowPartition_prime_of_isNilpotent {R : Type*} [CommRing R]
    (hnil : IsNilpotent (p : R)) :
    IsUnit ((twoRowPartition p k hk).hookProd : R) :=
  isUnit_hookProd_of_isNilpotent hnil hp (not_dvd_hookProd_twoRowPartition_prime hp hk2 hk)

end PrimeSpecialization

/-- Distinct second-row lengths yield distinct two-row partitions. -/
theorem twoRowPartition_injective {n k₁ k₂ : ℕ} (h₁ : 2 * k₁ ≤ n) (h₂ : 2 * k₂ ≤ n)
    (heq : twoRowPartition n k₁ h₁ = twoRowPartition n k₂ h₂) : k₁ = k₂ := by
  have h := congrArg (fun μ : n.Partition => (YoungDiagram.ofPartition μ).rowLen 1) heq
  simpa only [rowLen_ofPartition_twoRowPartition_one] using h

/-- Sharp conjugate-disjointness for two-row partitions: `(n - k₁, k₁)` is never conjugate to
`(n - k₂, k₂)` whenever `2 < n - k₁`. -/
theorem twoRowPartition_ne_conjugate_twoRowPartition {n k₁ k₂ : ℕ}
    (h₁ : 2 * k₁ ≤ n) (h₂ : 2 * k₂ ≤ n) (hgt : 2 < n - k₁) :
    twoRowPartition n k₁ h₁ ≠ (twoRowPartition n k₂ h₂).conjugate := by
  intro heq
  have hrow := congrArg (fun μ : n.Partition => (YoungDiagram.ofPartition μ).rowLen 0) heq
  rw [rowLen_ofPartition_twoRowPartition_zero, YoungDiagram.ofPartition_conjugate,
    YoungDiagram.rowLen_transpose] at hrow
  have hcol := colLen_zero_ofPartition_twoRowPartition_le h₂
  omega

/-- Combined family of two-row partitions `(n - k i, k i)` (`Sum.inl`) and their conjugates
(`Sum.inr`). -/
def twoRowOrConjugate {ι : Type*} {n : ℕ} (k : ι → ℕ) (hk : ∀ i, 2 * k i ≤ n) :
    ι ⊕ ι → n.Partition :=
  Sum.elim (fun i => twoRowPartition n (k i) (hk i))
    (fun i => (twoRowPartition n (k i) (hk i)).conjugate)

theorem twoRowOrConjugate_injective {ι : Type*} {n : ℕ} {k : ι → ℕ}
    (hk : ∀ i, 2 * k i ≤ n) (hinj : Function.Injective k) (hgt : ∀ i, 2 < n - k i) :
    Function.Injective (twoRowOrConjugate k hk) := by
  rintro (i | i) (j | j) h
  · exact congrArg Sum.inl (hinj (twoRowPartition_injective (hk i) (hk j) h))
  · exact absurd h (twoRowPartition_ne_conjugate_twoRowPartition (hk i) (hk j) (hgt i))
  · exact absurd h.symm (twoRowPartition_ne_conjugate_twoRowPartition (hk j) (hk i) (hgt j))
  · have h' : twoRowPartition n (k i) (hk i) = twoRowPartition n (k j) (hk j) := by
      simpa [twoRowOrConjugate] using congrArg Nat.Partition.conjugate h
    exact congrArg Sum.inr (hinj (twoRowPartition_injective (hk i) (hk j) h'))

theorem isUnit_hookProd_twoRowOrConjugate {R ι : Type*} [Semiring R] {n : ℕ} {k : ι → ℕ}
    (hk : ∀ i, 2 * k i ≤ n)
    (hu : ∀ i, IsUnit ((twoRowPartition n (k i) (hk i)).hookProd : R)) (s : ι ⊕ ι) :
    IsUnit ((twoRowOrConjugate k hk s).hookProd : R) := by
  cases s with
  | inl i => exact hu i
  | inr i => simpa [twoRowOrConjugate] using hu i

/-- Combined `OrthogonalIdempotents` family of Specht central idempotents for an injective family
of two-row partitions (with `2 < n - k i`) and their conjugates. -/
theorem orthogonalIdempotents_twoRowOrConjugate (R : Type*) [CommRing R] {ι : Type*} {n : ℕ}
    (k : ι → ℕ) (hk : ∀ i, 2 * k i ≤ n) (hinj : Function.Injective k) (hgt : ∀ i, 2 < n - k i)
    (hu : ∀ i, IsUnit ((twoRowPartition n (k i) (hk i)).hookProd : R)) :
    OrthogonalIdempotents (fun s : ι ⊕ ι =>
      (twoRowOrConjugate k hk s).spechtCentralIdempotent R
        (isUnit_hookProd_twoRowOrConjugate hk hu s)) :=
  orthogonalIdempotents_spechtCentralIdempotent R (twoRowOrConjugate k hk)
    (isUnit_hookProd_twoRowOrConjugate hk hu) (twoRowOrConjugate_injective hk hinj hgt)

/-- `k ∈ Finset.range (n / 2 + 1)` if and only if `2 * k ≤ n`. -/
theorem mem_range_half_iff {n k : ℕ} : k ∈ Finset.range (n / 2 + 1) ↔ 2 * k ≤ n := by
  rw [Finset.mem_range]
  omega

/-- A finite set of defect-0 two-row partitions `(n - k, k)` (`2 * k ≤ n`) whose hook products
are units in `R`. -/
structure TwoRowDefectZero (R : Type*) [Semiring R] (n : ℕ) where
  indices : Finset ℕ
  two_mul_le : ∀ k ∈ indices, 2 * k ≤ n
  isUnit_hookProd : ∀ k (hk : k ∈ indices),
    IsUnit ((twoRowPartition n k (two_mul_le k hk)).hookProd : R)

namespace TwoRowDefectZero

theorem indices_subset_range_half {R : Type*} [Semiring R] {n : ℕ} (S : TwoRowDefectZero R n) :
    S.indices ⊆ Finset.range (n / 2 + 1) :=
  fun k hk => mem_range_half_iff.mpr (S.two_mul_le k hk)

/-- The Specht central idempotent `e_{(n - k, k)} ∈ R[S_n]` for `k ∈ S.indices`. -/
noncomputable def idempotent {R : Type*} [CommRing R] {n : ℕ} (S : TwoRowDefectZero R n)
    (k : S.indices) : MonoidAlgebra R (Equiv.Perm (Fin n)) :=
  (twoRowPartition n k.1 (S.two_mul_le k.1 k.2)).spechtCentralIdempotent R
    (S.isUnit_hookProd k.1 k.2)

/-- The complementary central idempotent `1 - ∑ k ∈ S.indices, e_{(n - k, k)}` in `R[S_n]`. -/
noncomputable def complIdempotent {R : Type*} [CommRing R] {n : ℕ} (S : TwoRowDefectZero R n) :
    MonoidAlgebra R (Equiv.Perm (Fin n)) :=
  1 - ∑ k : S.indices, S.idempotent k

end TwoRowDefectZero

end TwoRow

end Nat.Partition
