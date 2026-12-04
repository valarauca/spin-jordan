module

public import OddPJordan.LayerFunctors
public import OddPJordan.HellerShift

set_option linter.style.header false

/-!
# Boolean-Lattice Rank Fact (Q6) and Theorem 2 (`Ten_{C_p}^{C_{p²}}(J_2)`)

This module formalizes two load-bearing proved and verified results from the `COD-338`
odd-characteristic Jordan-block investigation:

1. **Boolean-Lattice Rank Fact (`Q6` / Lemma R2.2a / Theorem 5.3)**
   (`results/half-spin-oddp-n1-extend.md` §5, `632c10a`; verified in
   `results/half-spin-oddp-n1-factcheck-extend.md` rows 15–17, `632c10a`):
   in the graded truncated polynomial ring `A_n = K[y_1, …, y_n]/(y_1², …, y_n²)`, modeled as
   `BoolAlg K n := Finset (Fin n) → K`, we prove the graded string splitting lemma (Lemma 5.1),
   the graded string decomposition of `A_n` for `n ≤ p` (Proposition 5.2), and Theorem 5.3:
   for every prime `p`, `0 ≤ a ≤ p - 1`, and `j + a ≤ p`, multiplication by `e_a` from degree `j`
   to degree `j + a` in `A_p` is injective when `2 * j + a ≤ p` and surjective when
   `2 * j + a ≥ p`.

2. **Theorem 2 (`Ten_{C_p}^{C_{p²}}(J_2) ≡ J_{p² - p + 2} mod I_p`)**
   (`results/half-spin-oddp-adams-extend-r2.md` §3, Theorem R2.2, `3bb4c16`; verified in
   `results/half-spin-oddp-adams-factcheck-extend-r2.md` row 3, `3bb4c16`, and independently
   rechecked in `results/half-spin-oddp-tx-referee.md` §2, `87c68b4`):
   using the `Δ`-adic layer criterion (`deltaLayer_blockCount` from `OddPJordan.LayerFunctors`),
   Theorem 5.3, the homogeneous degree filtration on each layer `gr^a(A_p)`, and the trace
   obstruction ruling out split `J_1` summands in `gr^a(A_p)` for `0 ≤ a ≤ p - 2`, we prove that
   for every odd prime `p` and every field `K` of characteristic `p`,
   `SameModIp p (tenJ2Op K p) (jordanBlock K (p ^ 2 - p + 2))`.
-/

@[expose] public section

namespace OddPJordan

open Module SpinJordan OddPBarrier

/-! ### 1. The Boolean truncated polynomial algebra `BoolAlg K n` -/

section BoolAlg

variable {K : Type*} [Field K]

/-- The truncated polynomial ring `K[y_0, …, y_{n-1}] / (y_0², …, y_{n-1}²)` modeled as
`Finset (Fin n) → K`, where `S : Finset (Fin n)` indexes the squarefree monomial `∏_{i ∈ S} y_i`. -/
abbrev BoolAlg (K : Type*) (n : ℕ) := Finset (Fin n) → K

/-- Squarefree monomial basis vector `y_S = ∏_{i ∈ S} y_i`. -/
def boolMon (K : Type*) [Field K] {n : ℕ} (S : Finset (Fin n)) : BoolAlg K n :=
  Pi.single S 1

private theorem boolMon_eq_zero_of_ne {n : ℕ} {S T : Finset (Fin n)} (h : T ≠ S) :
    boolMon K S T = 0 := by
  simp [boolMon, h]

/-- Multiplicative unit `1 = y_∅` in `BoolAlg K n`. -/
def boolOne (K : Type*) [Field K] (n : ℕ) : BoolAlg K n :=
  boolMon K (∅ : Finset (Fin n))

/-- Multiplication in `BoolAlg K n`: `(f * g)_U = ∑_{S ⊆ U} f_S g_{U \ S}`. -/
def boolMul {n : ℕ} (f g : BoolAlg K n) : BoolAlg K n :=
  fun U ↦ ∑ S ∈ U.powerset, f S * g (U \ S)

/-- Left multiplication by `f` as a `K`-linear endomorphism of `BoolAlg K n`. -/
def boolMulLin {n : ℕ} (f : BoolAlg K n) : Module.End K (BoolAlg K n) where
  toFun g := boolMul f g
  map_add' g₁ g₂ := by
    funext U
    simp only [boolMul, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c g := by
    funext U
    simp only [boolMul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun S _ ↦ by ring

/-- The `k`-th elementary symmetric sum `e_k = ∑_{|S| = k} y_S` in `BoolAlg K n`. -/
def elemSym (K : Type*) [Field K] (n k : ℕ) : BoolAlg K n :=
  fun S ↦ if S.card = k then 1 else 0

/-- The homogeneous degree-`d` subspace `(A_n)_d = span {y_S : |S| = d}`. -/
def boolHomog (K : Type*) [Field K] (n d : ℕ) : Submodule K (BoolAlg K n) where
  carrier := {f | ∀ S, S.card ≠ d → f S = 0}
  add_mem' ha hb S hS := by simp [ha S hS, hb S hS]
  zero_mem' S _ := rfl
  smul_mem' c f hf S hS := by simp [hf S hS]

/-- Elements of `BoolAlg K n` supported in degrees `≥ k`. -/
def boolDegGe (K : Type*) [Field K] (n k : ℕ) : Submodule K (BoolAlg K n) where
  carrier := {f | ∀ S, S.card < k → f S = 0}
  add_mem' ha hb S hS := by simp [ha S hS, hb S hS]
  zero_mem' S _ := rfl
  smul_mem' c f hf S hS := by simp [hf S hS]

/-- Projection of `BoolAlg K n` onto its homogeneous degree-`d` component. -/
def boolProjHomog (K : Type*) [Field K] (n d : ℕ) : BoolAlg K n →ₗ[K] boolHomog K n d where
  toFun f := ⟨fun S ↦ if S.card = d then f S else 0, fun S hS ↦ by simp [hS]⟩
  map_add' f g := Subtype.ext (funext fun S ↦ by by_cases h : S.card = d <;> simp [h])
  map_smul' c f := Subtype.ext (funext fun S ↦ by by_cases h : S.card = d <;> simp [h])

theorem boolMul_add {n : ℕ} (f g₁ g₂ : BoolAlg K n) :
    boolMul f (g₁ + g₂) = boolMul f g₁ + boolMul f g₂ :=
  (boolMulLin f).map_add g₁ g₂

theorem add_boolMul {n : ℕ} (f₁ f₂ g : BoolAlg K n) :
    boolMul (f₁ + f₂) g = boolMul f₁ g + boolMul f₂ g := by
  funext U
  simp only [boolMul, Pi.add_apply, add_mul, Finset.sum_add_distrib]

theorem boolMul_zero {n : ℕ} (f : BoolAlg K n) : boolMul f 0 = 0 :=
  (boolMulLin f).map_zero

theorem zero_boolMul {n : ℕ} (g : BoolAlg K n) : boolMul 0 g = 0 := by
  funext U; simp [boolMul]

theorem boolMul_smul {n : ℕ} (c : K) (f g : BoolAlg K n) :
    boolMul f (c • g) = c • boolMul f g :=
  (boolMulLin f).map_smul c g

theorem smul_boolMul {n : ℕ} (c : K) (f g : BoolAlg K n) :
    boolMul (c • f) g = c • boolMul f g := by
  funext U
  simp only [boolMul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun S _ ↦ by ring

theorem boolMul_comm {n : ℕ} (f g : BoolAlg K n) : boolMul f g = boolMul g f := by
  funext U
  simp only [boolMul]
  refine Finset.sum_bij (fun S _ ↦ U \ S) ?_ ?_ ?_ ?_
  · intro S _; rw [Finset.mem_powerset]; exact Finset.sdiff_subset
  · intro S₁ h₁ S₂ h₂ hEq
    rw [Finset.mem_powerset] at h₁ h₂
    rw [← Finset.sdiff_sdiff_eq_self h₁, ← Finset.sdiff_sdiff_eq_self h₂, hEq]
  · intro T hT
    rw [Finset.mem_powerset] at hT
    exact ⟨U \ T, Finset.mem_powerset.mpr Finset.sdiff_subset, Finset.sdiff_sdiff_eq_self hT⟩
  · intro S hS
    rw [Finset.mem_powerset] at hS
    rw [Finset.sdiff_sdiff_eq_self hS, mul_comm]

theorem boolMul_mon {n : ℕ} (S T : Finset (Fin n)) :
    boolMul (boolMon K S) (boolMon K T) =
      if Disjoint S T then boolMon K (S ∪ T) else 0 := by
  funext U
  simp only [boolMul, boolMon]
  by_cases hdisj : Disjoint S T
  · simp only [hdisj, ↓reduceIte]
    by_cases hU : U = S ∪ T
    · subst hU
      rw [Pi.single_eq_same, Finset.sum_eq_single S]
      · rw [Pi.single_eq_same, Finset.union_sdiff_cancel_left hdisj, Pi.single_eq_same, mul_one]
      · intro R _ hRS; rw [Pi.single_eq_of_ne hRS, zero_mul]
      · intro h; exact absurd (Finset.mem_powerset.mpr Finset.subset_union_left) h
    · rw [Pi.single_eq_of_ne hU]
      refine Finset.sum_eq_zero fun R hR ↦ ?_
      by_cases hRS : R = S
      · subst hRS
        rw [Finset.mem_powerset] at hR
        have hne : U \ R ≠ T := by
          intro heq
          apply hU
          rw [← heq, Finset.union_sdiff_of_subset hR]
        rw [Pi.single_eq_of_ne hne, mul_zero]
      · rw [Pi.single_eq_of_ne hRS, zero_mul]
  · simp only [hdisj, ↓reduceIte, Pi.zero_apply]
    refine Finset.sum_eq_zero fun R hR ↦ ?_
    by_cases hRS : R = S
    · subst hRS
      have hne : U \ R ≠ T := fun heq ↦ hdisj (by rw [← heq]; exact Finset.disjoint_sdiff)
      rw [Pi.single_eq_of_ne hne, mul_zero]
    · rw [Pi.single_eq_of_ne hRS, zero_mul]

theorem boolMul_one {n : ℕ} (f : BoolAlg K n) : boolMul f (boolOne K n) = f := by
  funext U
  simp only [boolMul, boolOne, boolMon]
  rw [Finset.sum_eq_single U]
  · simp
  · intro S hS hSU
    rw [Finset.mem_powerset] at hS
    have hne : U \ S ≠ ∅ := by
      intro h; apply hSU; exact Finset.Subset.antisymm hS (Finset.sdiff_eq_empty_iff_subset.mp h)
    rw [Pi.single_eq_of_ne hne, mul_zero]
  · intro h; exact absurd (Finset.mem_powerset.mpr Finset.Subset.rfl) h

theorem one_boolMul {n : ℕ} (f : BoolAlg K n) : boolMul (boolOne K n) f = f := by
  rw [boolMul_comm, boolMul_one]

theorem boolMul_assoc {n : ℕ} (f g h : BoolAlg K n) :
    boolMul (boolMul f g) h = boolMul f (boolMul g h) := by
  have hmon : ∀ S T R : Finset (Fin n),
      boolMul (boolMul (boolMon K S) (boolMon K T)) (boolMon K R) =
        boolMul (boolMon K S) (boolMul (boolMon K T) (boolMon K R)) := by
    intro S T R
    rw [boolMul_mon, boolMul_mon]
    split_ifs with hST hTR
    · rw [boolMul_mon, boolMul_mon]
      have hiff : Disjoint (S ∪ T) R ↔ Disjoint S (T ∪ R) := by
        simp only [Finset.disjoint_union_left, Finset.disjoint_union_right, hST, hTR,
          true_and, and_true]
      by_cases hSR : Disjoint S R
      · have h1 : Disjoint (S ∪ T) R := Finset.disjoint_union_left.mpr ⟨hSR, hTR⟩
        have h2 : Disjoint S (T ∪ R) := Finset.disjoint_union_right.mpr ⟨hST, hSR⟩
        simp [h1, h2, Finset.union_assoc]
      · have h1 : ¬ Disjoint (S ∪ T) R := fun hc ↦ hSR (Finset.disjoint_union_left.mp hc).1
        have h2 : ¬ Disjoint S (T ∪ R) := fun hc ↦ hSR (Finset.disjoint_union_right.mp hc).2
        simp [h1, h2]
    · rw [boolMul_mon, boolMul_zero]
      have h1 : ¬ Disjoint (S ∪ T) R := fun hc ↦ hTR (Finset.disjoint_union_left.mp hc).2
      simp [h1]
    · rw [zero_boolMul, boolMul_mon]
      have h2 : ¬ Disjoint S (T ∪ R) := fun hc ↦ hST (Finset.disjoint_union_right.mp hc).1
      simp [h2]
    · rw [zero_boolMul, boolMul_zero]
  have hexp : ∀ u : BoolAlg K n, u = ∑ S : Finset (Fin n), u S • boolMon K S := fun u ↦ by
    funext T; simp [boolMon, Finset.sum_apply, Pi.single_apply]
  have hsum_l : ∀ (s : Finset (Finset (Fin n))) (φ : Finset (Fin n) → BoolAlg K n)
      (b : BoolAlg K n),
      boolMul (∑ x ∈ s, φ x) b = ∑ x ∈ s, boolMul (φ x) b := by
    intro s φ b
    rw [boolMul_comm, ← show boolMulLin b (∑ x ∈ s, φ x) = boolMul b (∑ x ∈ s, φ x) from rfl,
      map_sum]
    refine Finset.sum_congr rfl fun x _ ↦ boolMul_comm b (φ x)
  have hsum_r : ∀ (s : Finset (Finset (Fin n))) (a : BoolAlg K n)
      (φ : Finset (Fin n) → BoolAlg K n),
      boolMul a (∑ x ∈ s, φ x) = ∑ x ∈ s, boolMul a (φ x) := fun s a φ ↦
    map_sum (boolMulLin a) φ s
  conv_lhs => rw [hexp f, hexp g, hexp h]
  conv_rhs => rw [hexp f, hexp g, hexp h]
  simp only [hsum_l, hsum_r, smul_boolMul, boolMul_smul]
  refine Finset.sum_congr rfl fun S _ ↦ Finset.sum_congr rfl fun T _ ↦
    Finset.sum_congr rfl fun R _ ↦ ?_
  rw [hmon S T R]

theorem boolMulLin_mul {n : ℕ} (f g : BoolAlg K n) :
    boolMulLin f * boolMulLin g = boolMulLin (boolMul f g) := by
  refine LinearMap.ext fun h ↦ ?_
  change boolMul f (boolMul g h) = boolMul (boolMul f g) h
  exact (boolMul_assoc f g h).symm

theorem boolMulLin_comm {n : ℕ} (f g : BoolAlg K n) :
    Commute (boolMulLin f) (boolMulLin g) := by
  change boolMulLin f * boolMulLin g = boolMulLin g * boolMulLin f
  rw [boolMulLin_mul, boolMulLin_mul, boolMul_comm]

theorem boolMulLin_one (n : ℕ) : boolMulLin (boolOne K n) = 1 :=
  LinearMap.ext one_boolMul

theorem boolMul_elemSym_one (n k : ℕ) :
    boolMul (elemSym K n 1) (elemSym K n k) = ((k + 1 : ℕ) : K) • elemSym K n (k + 1) := by
  funext U
  simp only [boolMul, elemSym, Pi.smul_apply, smul_eq_mul]
  by_cases hU : U.card = k + 1
  · simp only [hU, ↓reduceIte, mul_one]
    have hcard : ∀ S ∈ U.powerset,
        (if S.card = 1 then (1 : K) else 0) * (if (U \ S).card = k then 1 else 0) =
          if S.card = 1 then 1 else 0 := fun S hS ↦ by
      by_cases h1 : S.card = 1
      · have hsub : S ⊆ U := Finset.mem_powerset.mp hS
        have hdiff : (U \ S).card = k := by
          rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, hU, h1]; omega
        simp [h1, hdiff]
      · simp [h1]
    rw [Finset.sum_congr rfl hcard, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hflt : (U.powerset.filter fun S ↦ S.card = 1).card = k + 1 := by
      have hbij : (U.powerset.filter fun S ↦ S.card = 1).card = U.card := by
        symm
        refine Finset.card_bij (fun a _ ↦ ({a} : Finset (Fin n))) ?_ ?_ ?_
        · intro a ha
          rw [Finset.mem_filter, Finset.mem_powerset, Finset.singleton_subset_iff]
          exact ⟨ha, Finset.card_singleton a⟩
        · intro a₁ _ a₂ _ h; exact Finset.singleton_injective h
        · intro S hS
          rw [Finset.mem_filter, Finset.mem_powerset] at hS
          obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hS.2
          exact ⟨a, Finset.singleton_subset_iff.mp hS.1, rfl⟩
      rw [hbij, hU]
    rw [hflt]
  · simp only [hU, ↓reduceIte, mul_zero]
    refine Finset.sum_eq_zero fun S hS ↦ ?_
    have hsub : S ⊆ U := Finset.mem_powerset.mp hS
    by_cases h1 : S.card = 1
    · have hne : (U \ S).card ≠ k := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, h1]
        have hle : 1 ≤ U.card := by rw [← h1]; exact Finset.card_le_card hsub
        omega
      simp [h1, hne]
    · simp [h1]

theorem boolMulLin_elemSym_one_pow (n k : ℕ) :
    boolMulLin (elemSym K n 1) ^ k = ((k.factorial : ℕ) : K) • boolMulLin (elemSym K n k) := by
  induction k with
  | zero =>
    have h0 : elemSym K n 0 = boolOne K n := by
      funext S; simp [elemSym, boolOne, boolMon, Pi.single_apply, Finset.card_eq_zero]
    rw [pow_zero, Nat.factorial_zero, Nat.cast_one, one_smul, h0, boolMulLin_one]
  | succ k ih =>
    rw [pow_succ', ih, mul_smul_comm, boolMulLin_mul, boolMul_elemSym_one]
    have hsm : boolMulLin (((k + 1 : ℕ) : K) • elemSym K n (k + 1)) =
        ((k + 1 : ℕ) : K) • boolMulLin (elemSym K n (k + 1)) :=
      LinearMap.ext fun g ↦ smul_boolMul _ _ g
    rw [hsm, smul_smul, Nat.factorial_succ, Nat.cast_mul, mul_comm]

theorem boolMul_mem_boolHomog {n a b : ℕ} {f g : BoolAlg K n}
    (hf : f ∈ boolHomog K n a) (hg : g ∈ boolHomog K n b) :
    boolMul f g ∈ boolHomog K n (a + b) := by
  intro U hU
  refine Finset.sum_eq_zero fun S hS ↦ ?_
  by_cases hSa : S.card = a
  · have hsub : S ⊆ U := Finset.mem_powerset.mp hS
    have hne : (U \ S).card ≠ b := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, hSa]
      have hle : a ≤ U.card := by rw [← hSa]; exact Finset.card_le_card hsub
      omega
    rw [hg _ hne, mul_zero]
  · rw [hf _ hSa, zero_mul]

theorem elemSym_mem_boolHomog (n k : ℕ) : elemSym K n k ∈ boolHomog K n k := by
  intro S hS; simp [elemSym, hS]

/-- Multiplication by `e_a` restricted from degree `j` to degree `j + a` in `BoolAlg K n`. -/
def boolMulHomog (K : Type*) [Field K] (n a j : ℕ) :
    boolHomog K n j →ₗ[K] boolHomog K n (j + a) where
  toFun f := ⟨boolMul (elemSym K n a) f.1, by
    rw [add_comm]
    exact boolMul_mem_boolHomog (elemSym_mem_boolHomog n a) f.2⟩
  map_add' f g := Subtype.ext (boolMul_add _ _ _)
  map_smul' c f := Subtype.ext (boolMul_smul _ _ _)

end BoolAlg

/-! ### 2. Graded string decomposition and Theorem 5.3 (Boolean-Lattice Rank Fact) -/

section BooleanRank

variable {K : Type*} [Field K]

/-- Upward nilpotent shift `e_t ↦ e_{t+1}` (`e_{L-1} ↦ 0`) on a string `Fin L → K`. -/
def stringShift (K : Type*) [Field K] (L : ℕ) : Module.End K (Fin L → K) where
  toFun v t := if h : 0 < t.1 then v ⟨t.1 - 1, by omega⟩ else 0
  map_add' u v := by funext t; by_cases h : 0 < t.1 <;> simp [h]
  map_smul' c v := by funext t; by_cases h : 0 < t.1 <;> simp [h]

theorem stringShift_single (L : ℕ) (t : Fin L) :
    stringShift K L (Pi.single t (1 : K)) =
      if h : t.1 + 1 < L then Pi.single ⟨t.1 + 1, h⟩ 1 else 0 := by
  funext s
  by_cases h : t.1 + 1 < L
  · simp only [h, ↓reduceDIte, stringShift, LinearMap.coe_mk, AddHom.coe_mk]
    by_cases hs : 0 < s.1
    · simp only [hs, ↓reduceDIte, Pi.single_apply]
      have hiff : (⟨s.1 - 1, by omega⟩ : Fin L) = t ↔ s = ⟨t.1 + 1, h⟩ := by
        constructor
        · intro heq; apply Fin.ext; have := congrArg Fin.val heq; dsimp at this ⊢; omega
        · intro heq; apply Fin.ext; have := congrArg Fin.val heq; dsimp at this ⊢; omega
      simp [hiff]
    · simp only [hs, ↓reduceDIte]
      have hne : s ≠ ⟨t.1 + 1, h⟩ := by
        intro heq; have := congrArg Fin.val heq; dsimp at this; omega
      rw [Pi.single_eq_of_ne hne]
  · simp only [h, ↓reduceDIte, Pi.zero_apply, stringShift, LinearMap.coe_mk, AddHom.coe_mk]
    by_cases hs : 0 < s.1
    · simp only [hs, ↓reduceDIte]
      have hne : (⟨s.1 - 1, by omega⟩ : Fin L) ≠ t := by
        intro heq; have := congrArg Fin.val heq; dsimp at this; omega
      rw [Pi.single_eq_of_ne hne]
    · simp [hs]

theorem stringShift_pow_single (L a : ℕ) (t : Fin L) :
    (stringShift K L ^ a) (Pi.single t (1 : K)) =
      if h : t.1 + a < L then Pi.single ⟨t.1 + a, h⟩ 1 else 0 := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [pow_succ', Module.End.mul_apply, ih]
    by_cases h1 : t.1 + a < L
    · simp only [h1, ↓reduceDIte, stringShift_single]
      by_cases h2 : t.1 + (a + 1) < L
      · have h2' : t.1 + a + 1 < L := by omega
        simp only [h2, h2', ↓reduceDIte]
        congr 1
      · have h2' : ¬ (t.1 + a + 1 < L) := by omega
        simp only [h2, h2', ↓reduceDIte]
    · have h2 : ¬ (t.1 + (a + 1) < L) := by omega
      simp [h1, h2]

/-- A graded string decomposition of `(BoolAlg K n, boolMulLin (elemSym K n 1))`: a direct sum
of strings `S[lo α, lo α + len α - 1]` of positive lengths `len α` intertwining `stringShift` with
multiplication by `e_1`. -/
structure GradedStringDecomp (K : Type*) [Field K] (n : ℕ) where
  ι : Type
  [fintype : Fintype ι]
  [decEq : DecidableEq ι]
  lo : ι → ℕ
  len : ι → ℕ
  len_pos : ∀ α, 1 ≤ len α
  equiv : (∀ α : ι, Fin (len α) → K) ≃ₗ[K] BoolAlg K n
  deg_compat : ∀ (α : ι) (t : Fin (len α)),
    equiv (Pi.single α (Pi.single t 1)) ∈ boolHomog K n (lo α + t.1)
  shift_compat : ∀ v,
    equiv (LinearMap.piMap (fun α ↦ stringShift K (len α)) v) =
      boolMulLin (elemSym K n 1) (equiv v)

attribute [instance] GradedStringDecomp.fintype GradedStringDecomp.decEq

/-- **Lemma 5.1 (non-`p`-divisible case)**: for `L ≥ 2` with `(L : K) ≠ 0`, the graded string
`S[i, i + L - 1] ⊗ K[y]/(y²)` splits as `S[i, i + L] ⊕ S[i + 1, i + L - 1]`. -/
noncomputable def stringSplitNonzero (K : Type*) [Field K] (L : ℕ) (hL2 : 2 ≤ L)
    (hLK : (L : K) ≠ 0) :
    ((Fin (L + 1) → K) × (Fin (L - 1) → K)) ≃ₗ[K] ((Fin L → K) × (Fin L → K)) := by
  let toF : ((Fin (L + 1) → K) × (Fin (L - 1) → K)) →ₗ[K] ((Fin L → K) × (Fin L → K)) :=
    { toFun := fun ab ↦
        (fun t ↦ ab.1 ⟨t.1, by omega⟩ + if h : 0 < t.1 then ab.2 ⟨t.1 - 1, by omega⟩ else 0,
         fun t ↦ ((t.1 + 1 : ℕ) : K) * ab.1 ⟨t.1 + 1, by omega⟩ +
           if h : t.1 < L - 1 then (((t.1 + 1 : ℕ) : K) - (L : K)) * ab.2 ⟨t.1, h⟩ else 0)
      map_add' := fun x y ↦ Prod.ext
        (funext fun t ↦ by
          by_cases h : 0 < t.1
          · simp [h]; ring
          · simp [h])
        (funext fun t ↦ by
          by_cases h : t.1 < L - 1
          · simp [h]; ring
          · simp [h]; ring)
      map_smul' := fun c x ↦ Prod.ext
        (funext fun t ↦ by
          by_cases h : 0 < t.1
          · simp [h]; ring
          · simp [h])
        (funext fun t ↦ by
          by_cases h : t.1 < L - 1
          · simp [h]; ring
          · simp [h]; ring) }
  let invF : ((Fin L → K) × (Fin L → K)) →ₗ[K] ((Fin (L + 1) → K) × (Fin (L - 1) → K)) :=
    { toFun := fun uv ↦
        (fun m ↦
          if h0 : m.1 = 0 then uv.1 ⟨0, by omega⟩
          else if hm : m.1 < L then
            (L : K)⁻¹ * (uv.2 ⟨m.1 - 1, by omega⟩ -
              (((m.1 : ℕ) : K) - (L : K)) * uv.1 ⟨m.1, hm⟩)
          else (L : K)⁻¹ * uv.2 ⟨L - 1, by omega⟩,
         fun m ↦ (L : K)⁻¹ * (((m.1 + 1 : ℕ) : K) * uv.1 ⟨m.1 + 1, by omega⟩ -
           uv.2 ⟨m.1, by omega⟩))
      map_add' := fun x y ↦ Prod.ext
        (funext fun m ↦ by
          by_cases h0 : m.1 = 0
          · simp only [h0, ↓reduceDIte, Prod.fst_add, Pi.add_apply]
          · by_cases hm : m.1 < L
            · simp only [h0, hm, ↓reduceDIte, Prod.fst_add, Prod.snd_add, Pi.add_apply]; ring
            · simp only [h0, hm, ↓reduceDIte, Prod.fst_add, Prod.snd_add, Pi.add_apply]; ring)
        (funext fun m ↦ by simp; ring)
      map_smul' := fun c x ↦ Prod.ext
        (funext fun m ↦ by
          by_cases h0 : m.1 = 0
          · simp only [h0, ↓reduceDIte, Prod.smul_fst, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
          · by_cases hm : m.1 < L
            · simp only [h0, hm, ↓reduceDIte, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply,
                smul_eq_mul, RingHom.id_apply]; ring
            · simp only [h0, hm, ↓reduceDIte, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply,
                smul_eq_mul, RingHom.id_apply]; ring)
        (funext fun m ↦ by simp; ring) }
  refine LinearEquiv.ofLinearMap toF invF ?_ ?_
  · refine LinearMap.ext fun uv ↦ Prod.ext (funext fun t ↦ ?_) (funext fun t ↦ ?_)
    · simp only [LinearMap.comp_apply, LinearMap.id_apply, toF, invF, LinearMap.coe_mk,
        AddHom.coe_mk]
      by_cases ht0 : t.1 = 0
      · have hfin : (⟨0, by omega⟩ : Fin L) = t := Fin.ext ht0.symm
        simp [ht0, hfin]
      · have hpos : 0 < t.1 := by omega
        have hlt : t.1 < L := t.2
        have hfin1 : (⟨t.1 - 1 + 1, by omega⟩ : Fin L) = t := Fin.ext (by dsimp; omega)
        have hcast : (((t.1 - 1 + 1 : ℕ) : K)) = (t.1 : K) := by
          congr 1; omega
        simp only [ht0, hlt, hpos, ↓reduceDIte, hfin1, hcast]
        field_simp [hLK]
        ring
    · simp only [LinearMap.comp_apply, LinearMap.id_apply, toF, invF, LinearMap.coe_mk,
        AddHom.coe_mk]
      have hne0 : t.1 + 1 ≠ 0 := by omega
      by_cases hlt : t.1 < L - 1
      · have hlt' : t.1 + 1 < L := by omega
        have hfin : (⟨t.1 + 1 - 1, by omega⟩ : Fin L) = t := Fin.ext rfl
        simp only [hne0, hlt', hlt, ↓reduceDIte, hfin]
        field_simp [hLK]
        ring
      · have hnot : ¬ (t.1 + 1 < L) := by omega
        have hteq : t.1 = L - 1 := by omega
        have hfin : (⟨L - 1, by omega⟩ : Fin L) = t := Fin.ext hteq.symm
        have hcast : ((t.1 + 1 : ℕ) : K) = (L : K) := by congr 1; omega
        simp only [hne0, hnot, hlt, ↓reduceDIte, hfin, hcast, add_zero]
        field_simp [hLK]
  · refine LinearMap.ext fun ab ↦ Prod.ext (funext fun m ↦ ?_) (funext fun m ↦ ?_)
    · simp only [LinearMap.comp_apply, LinearMap.id_apply, toF, invF, LinearMap.coe_mk,
        AddHom.coe_mk]
      by_cases h0 : m.1 = 0
      · have hfin : (⟨0, by omega⟩ : Fin (L + 1)) = m := Fin.ext h0.symm
        simp [h0, hfin]
      · by_cases hm : m.1 < L
        · have hpos : 0 < m.1 := by omega
          have hlt' : m.1 - 1 < L - 1 := by omega
          have hfin1 : (⟨m.1 - 1 + 1, by omega⟩ : Fin (L + 1)) = m := Fin.ext (by dsimp; omega)
          have hfin2 : (⟨m.1, by omega⟩ : Fin (L + 1)) = m := Fin.ext rfl
          have hcast : (((m.1 - 1 + 1 : ℕ) : K)) = (m.1 : K) := by congr 1; omega
          simp only [h0, hm, hpos, hlt', ↓reduceDIte, hfin1, hfin2, hcast]
          field_simp [hLK]
          ring
        · have hmeq : m.1 = L := by omega
          have hnot : ¬ (L - 1 < L - 1) := by omega
          have hfin1 : (⟨L - 1 + 1, by omega⟩ : Fin (L + 1)) = m := Fin.ext (by dsimp; omega)
          have hcast : (((L - 1 + 1 : ℕ) : K)) = (L : K) := by congr 1; omega
          simp only [h0, hm, hnot, ↓reduceDIte, hfin1, hcast, add_zero]
          field_simp [hLK]
    · simp only [LinearMap.comp_apply, LinearMap.id_apply, toF, invF, LinearMap.coe_mk,
        AddHom.coe_mk]
      have hpos : 0 < m.1 + 1 := by omega
      have hlt : m.1 < L - 1 := m.2
      have hfin : (⟨m.1 + 1 - 1, by omega⟩ : Fin (L - 1)) = m := Fin.ext rfl
      simp only [hpos, hlt, ↓reduceDIte, hfin]
      field_simp [hLK]
      ring

theorem stringSplitNonzero_intertwine (L : ℕ) (hL2 : 2 ≤ L) (hLK : (L : K) ≠ 0)
    (ab : (Fin (L + 1) → K) × (Fin (L - 1) → K)) :
    let uv := stringSplitNonzero K L hL2 hLK ab
    stringSplitNonzero K L hL2 hLK
        (stringShift K (L + 1) ab.1, stringShift K (L - 1) ab.2) =
      (stringShift K L uv.1, stringShift K L uv.2 + uv.1) := by
  refine Prod.ext (funext fun t ↦ ?_) (funext fun t ↦ ?_)
  · dsimp only [stringSplitNonzero, LinearEquiv.coe_ofLinearMap, LinearMap.coe_mk, AddHom.coe_mk,
      stringShift]
    by_cases ht0 : 0 < t.1
    · by_cases ht1 : 0 < t.1 - 1
      · simp only [ht0, ht1, ↓reduceDIte]
      · have ht_eq : t.1 = 1 := by omega
        simp [ht_eq]
    · simp [ht0]
  · dsimp only [stringSplitNonzero, LinearEquiv.coe_ofLinearMap, LinearMap.coe_mk, AddHom.coe_mk,
      stringShift, Pi.add_apply]
    by_cases ht0 : 0 < t.1
    · by_cases hlt : t.1 < L - 1
      · have hpos1 : 0 < t.1 + 1 := by omega
        have hlt1 : t.1 - 1 < L - 1 := by omega
        have hfin1 : (⟨t.1 + 1 - 1, by omega⟩ : Fin (L + 1)) = ⟨t.1, by omega⟩ := Fin.ext rfl
        have hfin2 : (⟨t.1 - 1 + 1, by omega⟩ : Fin (L + 1)) = ⟨t.1, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        have hcast : ((t.1 - 1 + 1 : ℕ) : K) = (t.1 : K) := by congr 1; omega
        simp only [ht0, hlt, hpos1, hlt1, ↓reduceDIte, hfin1, hfin2, hcast, Nat.cast_add,
          Nat.cast_one]
        ring
      · have hteq : t.1 = L - 1 := by omega
        have hpos1 : 0 < t.1 + 1 := by omega
        have hlt1 : t.1 - 1 < L - 1 := by omega
        have hfin1 : (⟨t.1 + 1 - 1, by omega⟩ : Fin (L + 1)) = ⟨t.1, by omega⟩ := Fin.ext rfl
        have hfin2 : (⟨t.1 - 1 + 1, by omega⟩ : Fin (L + 1)) = ⟨t.1, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        have hcast1 : ((t.1 - 1 + 1 : ℕ) : K) = (t.1 : K) := by congr 1; omega
        have hcastL : ((t.1 : ℕ) : K) + 1 = (L : K) := by
          rw [← Nat.cast_one (R := K), ← Nat.cast_add]; congr 1; omega
        simp only [ht0, hlt, hpos1, hlt1, ↓reduceDIte, hfin1, hfin2, hcast1, Nat.cast_add,
          Nat.cast_one, add_zero]
        linear_combination -ab.2 ⟨t.1 - 1, hlt1⟩ * hcastL
    · have hteq : t.1 = 0 := by omega
      have hpos1 : 0 < t.1 + 1 := by omega
      have hlt : t.1 < L - 1 := by omega
      have hfin : (⟨t.1 + 1 - 1, by omega⟩ : Fin (L + 1)) = ⟨t.1, by omega⟩ := Fin.ext rfl
      simp only [hpos1, ht0, hlt, ↓reduceDIte, hfin]
      simp [hteq]

/-- **Lemma 5.1 (`L = 1` case)**: `S[i, i] ⊗ K[y]/(y²) ≃ S[i, i + 1]`. -/
noncomputable def stringSplitOne (K : Type*) [Field K] :
    (Fin 2 → K) ≃ₗ[K] ((Fin 1 → K) × (Fin 1 → K)) where
  toFun a := (fun _ ↦ a 0, fun _ ↦ a 1)
  invFun uv t := if t.1 = 0 then uv.1 0 else uv.2 0
  map_add' _ _ := Prod.ext rfl rfl
  map_smul' _ _ := Prod.ext rfl rfl
  left_inv a := funext fun t ↦ by
    fin_cases t <;> rfl
  right_inv uv := Prod.ext (funext fun t ↦ by fin_cases t; rfl) (funext fun t ↦ by fin_cases t; rfl)

theorem stringSplitOne_intertwine (a : Fin 2 → K) :
    let uv := stringSplitOne K a
    stringSplitOne K (stringShift K 2 a) =
      (stringShift K 1 uv.1, stringShift K 1 uv.2 + uv.1) := by
  refine Prod.ext (funext fun t ↦ ?_) (funext fun t ↦ ?_)
  · fin_cases t; rfl
  · fin_cases t; simp [stringSplitOne, stringShift]

/-- **Lemma 5.1 (`L = p` case in characteristic `p`)**: `S[i, i + p - 1] ⊗ K[y]/(y²) ≃
S[i, i + p - 1] ⊕ S[i + 1, i + p]`. -/
noncomputable def stringSplitPrime (K : Type*) [Field K] (p : ℕ) :
    ((Fin p → K) × (Fin p → K)) ≃ₗ[K] ((Fin p → K) × (Fin p → K)) where
  toFun ab := (ab.1, fun t ↦
    ab.2 t + if h : t.1 + 1 < p then ((t.1 + 1 : ℕ) : K) * ab.1 ⟨t.1 + 1, h⟩ else 0)
  invFun uv := (uv.1, fun t ↦
    uv.2 t - if h : t.1 + 1 < p then ((t.1 + 1 : ℕ) : K) * uv.1 ⟨t.1 + 1, h⟩ else 0)
  map_add' x y := Prod.ext rfl (funext fun t ↦ by
    by_cases h : t.1 + 1 < p
    · simp only [h, ↓reduceDIte, Prod.fst_add, Prod.snd_add, Pi.add_apply]; ring
    · simp only [h, ↓reduceDIte, Prod.snd_add, Pi.add_apply, add_zero])
  map_smul' c x := Prod.ext rfl (funext fun t ↦ by
    by_cases h : t.1 + 1 < p
    · simp only [h, ↓reduceDIte, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul,
        RingHom.id_apply]; ring
    · simp only [h, ↓reduceDIte, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
        add_zero])
  left_inv ab := Prod.ext rfl (funext fun t ↦ by by_cases h : t.1 + 1 < p <;> simp [h])
  right_inv uv := Prod.ext rfl (funext fun t ↦ by by_cases h : t.1 + 1 < p <;> simp [h])

theorem stringSplitPrime_intertwine (p : ℕ) [Fact p.Prime] [CharP K p]
    (ab : (Fin p → K) × (Fin p → K)) :
    let uv := stringSplitPrime K p ab
    stringSplitPrime K p (stringShift K p ab.1, stringShift K p ab.2) =
      (stringShift K p uv.1, stringShift K p uv.2 + uv.1) := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  refine Prod.ext rfl (funext fun t ↦ ?_)
  dsimp only [stringSplitPrime, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
    stringShift, Pi.add_apply]
  by_cases ht0 : 0 < t.1
  · by_cases hlt : t.1 + 1 < p
    · have hlt1 : t.1 - 1 + 1 < p := by omega
      have hpos1 : 0 < t.1 + 1 := by omega
      have hfin1 : (⟨t.1 + 1 - 1, by omega⟩ : Fin p) = t := Fin.ext rfl
      have hfin2 : (⟨t.1 - 1 + 1, hlt1⟩ : Fin p) = t := Fin.ext (by dsimp; omega)
      have hcast : ((t.1 - 1 + 1 : ℕ) : K) = (t.1 : K) := by congr 1; omega
      simp only [ht0, hlt, hlt1, hpos1, ↓reduceDIte, hfin1, hfin2, hcast, Nat.cast_add,
        Nat.cast_one]
      ring
    · have hlt1 : t.1 - 1 + 1 < p := by omega
      have hfin2 : (⟨t.1 - 1 + 1, hlt1⟩ : Fin p) = t := Fin.ext (by dsimp; omega)
      have hcast : ((t.1 - 1 + 1 : ℕ) : K) + 1 = (p : K) := by
        rw [← Nat.cast_one (R := K), ← Nat.cast_add]; congr 1; omega
      have hp0 : (p : K) = 0 := CharP.cast_eq_zero K p
      simp only [ht0, hlt, hlt1, ↓reduceDIte, hfin2, add_zero]
      linear_combination -ab.1 t * (hcast.trans hp0)
  · have hteq : t.1 = 0 := by omega
    have hlt : t.1 + 1 < p := by omega
    have hpos1 : 0 < t.1 + 1 := by omega
    have hfin : (⟨t.1 + 1 - 1, by omega⟩ : Fin p) = t := Fin.ext rfl
    simp only [ht0, hlt, hpos1, ↓reduceDIte, hfin]
    simp [hteq]

/-- Splitting `BoolAlg K (n + 1) ≃ₗ BoolAlg K n × BoolAlg K n` according to membership of
`Fin.last n`. -/
noncomputable def boolAlgSuccEquiv (K : Type*) [Field K] (n : ℕ) :
    (BoolAlg K n × BoolAlg K n) ≃ₗ[K] BoolAlg K (n + 1) := by
  let splitF : BoolAlg K (n + 1) →ₗ[K] BoolAlg K n × BoolAlg K n :=
    { toFun := fun f ↦
        (fun S ↦ f (S.map Fin.castSuccEmb),
         fun S ↦ f (insert (Fin.last n) (S.map Fin.castSuccEmb)))
      map_add' := fun _ _ ↦ Prod.ext rfl rfl
      map_smul' := fun _ _ ↦ Prod.ext rfl rfl }
  let joinF : BoolAlg K n × BoolAlg K n →ₗ[K] BoolAlg K (n + 1) :=
    { toFun := fun fg U ↦
        let S : Finset (Fin n) := Finset.univ.filter fun i ↦ i.castSucc ∈ U
        if Fin.last n ∈ U then fg.2 S else fg.1 S
      map_add' := fun x y ↦ funext fun U ↦ by by_cases h : Fin.last n ∈ U <;> simp [h]
      map_smul' := fun c x ↦ funext fun U ↦ by by_cases h : Fin.last n ∈ U <;> simp [h] }
  have hfilter_map : ∀ S : Finset (Fin n),
      (Finset.univ.filter fun i : Fin n ↦ i.castSucc ∈ S.map Fin.castSuccEmb) = S := fun S ↦ by
    ext i; simp [Finset.mem_map]
  have hlast_notMem : ∀ S : Finset (Fin n), Fin.last n ∉ S.map Fin.castSuccEmb := fun S h ↦ by
    obtain ⟨i, _, hi⟩ := Finset.mem_map.mp h
    exact Fin.castSucc_ne_last i hi
  have hfilter_ins : ∀ S : Finset (Fin n),
      (Finset.univ.filter fun i : Fin n ↦
        i.castSucc ∈ insert (Fin.last n) (S.map Fin.castSuccEmb)) = S := fun S ↦ by
    ext i
    simp [Finset.mem_insert, Finset.mem_map, Fin.castSucc_ne_last]
  have hreconstruct_no : ∀ U : Finset (Fin (n + 1)), Fin.last n ∉ U →
      (Finset.univ.filter fun i : Fin n ↦ i.castSucc ∈ U).map Fin.castSuccEmb = U := fun U hU ↦ by
    ext x
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Fin.castSuccEmb_apply]
    constructor
    · rintro ⟨i, hi, rfl⟩; exact hi
    · intro hx
      have hne : x ≠ Fin.last n := fun h ↦ hU (h ▸ hx)
      exact ⟨x.castPred hne, by simpa using hx, Fin.castSucc_castPred x hne⟩
  have hreconstruct_yes : ∀ U : Finset (Fin (n + 1)), Fin.last n ∈ U →
      insert (Fin.last n)
        ((Finset.univ.filter fun i : Fin n ↦ i.castSucc ∈ U).map Fin.castSuccEmb) = U :=
    fun U hU ↦ by
      ext x
      simp only [Finset.mem_insert, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        Fin.castSuccEmb_apply]
      constructor
      · rintro (rfl | ⟨i, hi, rfl⟩)
        · exact hU
        · exact hi
      · intro hx
        by_cases hne : x = Fin.last n
        · exact Or.inl hne
        · exact Or.inr ⟨x.castPred hne, by simpa using hx, Fin.castSucc_castPred x hne⟩
  refine LinearEquiv.ofLinearMap joinF splitF ?_ ?_
  · refine LinearMap.ext fun f ↦ funext fun U ↦ ?_
    simp only [LinearMap.comp_apply, LinearMap.id_apply, joinF, splitF, LinearMap.coe_mk,
      AddHom.coe_mk]
    by_cases hU : Fin.last n ∈ U
    · simp only [hU, ↓reduceIte, hreconstruct_yes U hU]
    · simp only [hU, ↓reduceIte, hreconstruct_no U hU]
  · refine LinearMap.ext fun fg ↦ Prod.ext (funext fun S ↦ ?_) (funext fun S ↦ ?_)
    · simp only [LinearMap.comp_apply, LinearMap.id_apply, joinF, splitF, LinearMap.coe_mk,
        AddHom.coe_mk, hlast_notMem S, ↓reduceIte, hfilter_map S]
    · simp only [LinearMap.comp_apply, LinearMap.id_apply, joinF, splitF, LinearMap.coe_mk,
        AddHom.coe_mk, Finset.mem_insert_self, ↓reduceIte, hfilter_ins S]

theorem boolAlgSuccEquiv_homog {n d : ℕ} {f g : BoolAlg K n}
    (hf : f ∈ boolHomog K n d) (hg : g ∈ boolHomog K n (d - 1)) (hd : d = 0 → g = 0) :
    boolAlgSuccEquiv K n (f, g) ∈ boolHomog K (n + 1) d := by
  intro U hU
  dsimp only [boolAlgSuccEquiv, LinearEquiv.coe_ofLinearMap, LinearMap.coe_mk, AddHom.coe_mk]
  let S : Finset (Fin n) := Finset.univ.filter fun i ↦ i.castSucc ∈ U
  by_cases hlast : Fin.last n ∈ U
  · simp only [hlast, ↓reduceIte]
    by_cases hd0 : d = 0
    · rw [hd hd0]; rfl
    · have hcard : S.card + 1 = U.card := by
        have hrec : insert (Fin.last n) (S.map Fin.castSuccEmb) = U := by
          ext x
          simp only [Finset.mem_insert, Finset.mem_map, Finset.mem_filter, Finset.mem_univ,
            true_and, Fin.castSuccEmb_apply, S]
          constructor
          · rintro (rfl | ⟨i, hi, rfl⟩)
            · exact hlast
            · exact hi
          · intro hx
            by_cases hne : x = Fin.last n
            · exact Or.inl hne
            · exact Or.inr ⟨x.castPred hne, by simpa using hx, Fin.castSucc_castPred x hne⟩
        have hnot : Fin.last n ∉ S.map Fin.castSuccEmb := fun h ↦ by
          obtain ⟨i, _, hi⟩ := Finset.mem_map.mp h; exact Fin.castSucc_ne_last i hi
        rw [← hrec, Finset.card_insert_of_notMem hnot, Finset.card_map]
      exact hg S (by omega)
  · simp only [hlast, ↓reduceIte]
    have hcard : S.card = U.card := by
      have hrec : S.map Fin.castSuccEmb = U := by
        ext x
        simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
          Fin.castSuccEmb_apply, S]
        constructor
        · rintro ⟨i, hi, rfl⟩; exact hi
        · intro hx
          have hne : x ≠ Fin.last n := fun h ↦ hlast (h ▸ hx)
          exact ⟨x.castPred hne, by simpa using hx, Fin.castSucc_castPred x hne⟩
      rw [← hrec, Finset.card_map]
    exact hf S (by omega)

theorem boolAlgSuccEquiv_mul_e1 (n : ℕ) (fg : BoolAlg K n × BoolAlg K n) :
    boolMulLin (elemSym K (n + 1) 1) (boolAlgSuccEquiv K n fg) =
      boolAlgSuccEquiv K n
        (boolMulLin (elemSym K n 1) fg.1, boolMulLin (elemSym K n 1) fg.2 + fg.1) := by
  have heq : ∀ U : Finset (Fin (n + 1)),
      boolMul (elemSym K (n + 1) 1) (boolAlgSuccEquiv K n fg) U =
        ∑ a ∈ U, boolAlgSuccEquiv K n fg (U.erase a) := fun U ↦ by
    simp only [boolMul, elemSym]
    have h1 : ∀ S ∈ U.powerset,
        (if S.card = 1 then (1 : K) else 0) * boolAlgSuccEquiv K n fg (U \ S) =
          if S.card = 1 then boolAlgSuccEquiv K n fg (U \ S) else 0 := fun S _ ↦ by
      by_cases h : S.card = 1 <;> simp [h]
    rw [Finset.sum_congr rfl h1, ← Finset.sum_filter]
    symm
    refine Finset.sum_bij (fun a _ ↦ ({a} : Finset (Fin (n + 1)))) ?_ ?_ ?_ ?_
    · intro a ha
      rw [Finset.mem_filter, Finset.mem_powerset, Finset.singleton_subset_iff]
      exact ⟨ha, Finset.card_singleton a⟩
    · intro a₁ _ a₂ _ h; exact Finset.singleton_injective h
    · intro S hS
      rw [Finset.mem_filter, Finset.mem_powerset] at hS
      obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hS.2
      exact ⟨a, Finset.singleton_subset_iff.mp hS.1, rfl⟩
    · intro a _; rw [Finset.sdiff_singleton_eq_erase]
  have heq_n : ∀ (h : BoolAlg K n) (S : Finset (Fin n)),
      boolMul (elemSym K n 1) h S = ∑ a ∈ S, h (S.erase a) := fun h S ↦ by
    simp only [boolMul, elemSym]
    have h1 : ∀ R ∈ S.powerset,
        (if R.card = 1 then (1 : K) else 0) * h (S \ R) =
          if R.card = 1 then h (S \ R) else 0 := fun R _ ↦ by
      by_cases hc : R.card = 1 <;> simp [hc]
    rw [Finset.sum_congr rfl h1, ← Finset.sum_filter]
    symm
    refine Finset.sum_bij (fun a _ ↦ ({a} : Finset (Fin n))) ?_ ?_ ?_ ?_
    · intro a ha
      rw [Finset.mem_filter, Finset.mem_powerset, Finset.singleton_subset_iff]
      exact ⟨ha, Finset.card_singleton a⟩
    · intro a₁ _ a₂ _ h; exact Finset.singleton_injective h
    · intro R hR
      rw [Finset.mem_filter, Finset.mem_powerset] at hR
      obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hR.2
      exact ⟨a, Finset.singleton_subset_iff.mp hR.1, rfl⟩
    · intro a _; rw [Finset.sdiff_singleton_eq_erase]
  funext U
  change boolMul (elemSym K (n + 1) 1) (boolAlgSuccEquiv K n fg) U = _
  rw [heq U]
  dsimp only [boolAlgSuccEquiv, LinearEquiv.coe_ofLinearMap, LinearMap.coe_mk, AddHom.coe_mk]
  let S : Finset (Fin n) := Finset.univ.filter fun i ↦ i.castSucc ∈ U
  by_cases hlast : Fin.last n ∈ U
  · simp only [hlast, ↓reduceIte, Pi.add_apply]
    change _ = boolMul (elemSym K n 1) fg.2 S + fg.1 S
    rw [heq_n fg.2 S, ← Finset.add_sum_erase _ _ hlast, add_comm]
    congr 1
    · symm
      refine Finset.sum_bij (fun a _ ↦ a.castSucc) ?_ ?_ ?_ ?_
      · intro a ha
        rw [Finset.mem_erase]
        exact ⟨Fin.castSucc_ne_last a, (Finset.mem_filter.mp ha).2⟩
      · intro a₁ _ a₂ _ h; exact Fin.castSucc_injective n h
      · intro b hb
        rw [Finset.mem_erase] at hb
        exact ⟨b.castPred hb.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hb.2⟩,
          Fin.castSucc_castPred b hb.1⟩
      · intro a _
        have hmem : Fin.last n ∈ U.erase a.castSucc :=
          Finset.mem_erase.mpr ⟨(Fin.castSucc_ne_last a).symm, hlast⟩
        simp only [hmem, ↓reduceIte]
        exact congrArg fg.2 (by ext i; simp [S, Finset.mem_erase, Fin.castSucc_inj])
    · have hnot : Fin.last n ∉ U.erase (Fin.last n) := Finset.notMem_erase _ _
      simp only [hnot, ↓reduceIte]
      have hS_eq : (Finset.univ.filter fun i : Fin n ↦ i.castSucc ∈ U.erase (Fin.last n)) = S := by
        ext i; simp [S, Finset.mem_erase, Fin.castSucc_ne_last]
      rw [hS_eq]
  · simp only [hlast, ↓reduceIte]
    change _ = boolMul (elemSym K n 1) fg.1 S
    rw [heq_n fg.1 S]
    symm
    refine Finset.sum_bij (fun a _ ↦ a.castSucc) ?_ ?_ ?_ ?_
    · intro a ha; exact (Finset.mem_filter.mp ha).2
    · intro a₁ _ a₂ _ h; exact Fin.castSucc_injective n h
    · intro b hb
      have hne : b ≠ Fin.last n := fun h ↦ hlast (h ▸ hb)
      exact ⟨b.castPred hne, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hb⟩,
        Fin.castSucc_castPred b hne⟩
    · intro a _
      have hnot : Fin.last n ∉ U.erase a.castSucc := fun h ↦ hlast (Finset.mem_of_mem_erase h)
      simp only [hnot, ↓reduceIte]
      have hS_eq : S.erase a =
          Finset.univ.filter fun i : Fin n ↦ i.castSucc ∈ U.erase a.castSucc := by
        ext i; simp [S, Finset.mem_erase, Fin.castSucc_inj]
      rw [hS_eq]

/-- Inductive step of **Proposition 5.2**: given a graded string decomposition of `BoolAlg K n`
whose strings all have length `L ≤ p`, build a graded string decomposition of `BoolAlg K (n + 1)`
by applying Lemma 5.1 to each string. -/
noncomputable def gradedStringDecompStep (p : ℕ) [Fact p.Prime] [CharP K p] (n : ℕ)
    (D : GradedStringDecomp K n) (hL_le : ∀ α, D.len α ≤ p) :
    Σ' (D' : GradedStringDecomp K (n + 1)),
      ∀ β : D'.ι, ∃ α : D.ι,
        (D.len α = 1 ∧ D'.lo β = D.lo α ∧ D'.len β = 2) ∨
        (2 ≤ D.len α ∧ D.len α < p ∧
          ((D'.lo β = D.lo α ∧ D'.len β = D.len α + 1) ∨
           (D'.lo β = D.lo α + 1 ∧ D'.len β = D.len α - 1))) ∨
        (D.len α = p ∧
          ((D'.lo β = D.lo α ∧ D'.len β = p) ∨
           (D'.lo β = D.lo α + 1 ∧ D'.len β = p))) := by
  have hp : p.Prime := Fact.out
  have hp2 : 2 ≤ p := hp.two_le
  -- Index type for the children of each string `α`: `Fin 1` if `len α = 1`, `Fin 2` if `len α ≥ 2`.
  let Child (α : D.ι) : Type := Fin (if D.len α = 1 then 1 else 2)
  let lo' : (Σ α : D.ι, Child α) → ℕ := fun ⟨α, c⟩ ↦
    if D.len α = 1 then D.lo α else if c.1 = 0 then D.lo α else D.lo α + 1
  let len' : (Σ α : D.ι, Child α) → ℕ := fun ⟨α, c⟩ ↦
    if D.len α = 1 then 2
    else if D.len α = p then p
    else if c.1 = 0 then D.len α + 1 else D.len α - 1
  have hlen'_pos : ∀ β, 1 ≤ len' β := fun ⟨α, c⟩ ↦ by
    have hpos := D.len_pos α
    by_cases h1 : D.len α = 1
    · simp [len', h1]
    · by_cases hpL : D.len α = p
      · have hp1 : p ≠ 1 := by omega
        simp only [len', hpL, hp1, ↓reduceIte]; omega
      · by_cases hc0 : c.1 = 0
        · simp only [len', h1, hpL, hc0, ↓reduceIte]; omega
        · simp only [len', h1, hpL, hc0, ↓reduceIte]; omega
  -- Per-string equivalence `(∀ c : Child α, Fin (len' ⟨α, c⟩) → K) ≃ₗ (Fin (D.len α) → K)²`.
  have hstr : ∀ α : D.ι,
      Σ' (eα : (∀ c : Child α, Fin (len' ⟨α, c⟩) → K) ≃ₗ[K]
          ((Fin (D.len α) → K) × (Fin (D.len α) → K))),
        (∀ (c : Child α) (t : Fin (len' ⟨α, c⟩)),
          (∀ s : Fin (D.len α), (eα (Pi.single c (Pi.single t 1))).1 s ≠ 0 →
            D.lo α + s.1 = lo' ⟨α, c⟩ + t.1) ∧
          (∀ s : Fin (D.len α), (eα (Pi.single c (Pi.single t 1))).2 s ≠ 0 →
            D.lo α + s.1 + 1 = lo' ⟨α, c⟩ + t.1)) ∧
        (∀ v, eα (LinearMap.piMap (fun c ↦ stringShift K (len' ⟨α, c⟩)) v) =
          (stringShift K (D.len α) (eα v).1,
            stringShift K (D.len α) (eα v).2 + (eα v).1)) := fun α ↦ by
    by_cases h1 : D.len α = 1
    · -- `L = 1`: `Child α = Fin 1`, `len' = 2`.
      let c0 : Child α := ⟨0, by simp [h1]⟩
      have hc_eq : ∀ c : Child α, c = c0 := fun c ↦ Fin.ext (by
        have hlt := c.2; simp only [h1, ↓reduceIte] at hlt; dsimp [c0]; omega)
      have hlen0 : len' ⟨α, c0⟩ = 2 := by simp [len', h1]
      let eDom : (∀ c : Child α, Fin (len' ⟨α, c⟩) → K) ≃ₗ[K] (Fin 2 → K) :=
        { toFun := fun v t ↦ v c0 ⟨t.1, by rw [hlen0]; exact t.2⟩
          invFun := fun a c t ↦ a ⟨t.1, by
            have := t.2; simp only [len', h1, ↓reduceIte] at this; exact this⟩
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl
          left_inv := fun v ↦ funext fun c ↦ by
            have hc := hc_eq c; subst hc; funext t; rfl
          right_inv := fun a ↦ funext fun t ↦ rfl }
      let eCod : ((Fin 1 → K) × (Fin 1 → K)) ≃ₗ[K]
          ((Fin (D.len α) → K) × (Fin (D.len α) → K)) :=
        LinearEquiv.prodCongr
          (LinearEquiv.funCongrLeft K K (finCongr h1))
          (LinearEquiv.funCongrLeft K K (finCongr h1))
      let eα := eDom.trans ((stringSplitOne K).trans eCod)
      refine ⟨eα, fun c t ↦ ?_, fun v ↦ ?_⟩
      · have hc := hc_eq c; subst hc
        have hlo : lo' ⟨α, c0⟩ = D.lo α := by simp [lo', h1]
        have ht2 : t.1 < 2 := Nat.lt_of_lt_of_eq t.2 hlen0
        constructor
        · intro s hs
          have hs0 : s.1 = 0 := by omega
          have hval : (eα (Pi.single c0 (Pi.single t 1))).1 s =
              (Pi.single t (1 : K) : Fin (len' ⟨α, c0⟩) → K) ⟨0, by rw [hlen0]; omega⟩ := by
            simp [eα, eDom, stringSplitOne, eCod]
          rw [hval, Pi.single_apply] at hs
          have ht0 : t.1 = 0 := by
            by_contra hne
            have hneq : (⟨0, by rw [hlen0]; omega⟩ : Fin (len' ⟨α, c0⟩)) ≠ t :=
              fun h ↦ hne (congrArg Fin.val h).symm
            simp [hneq] at hs
          omega
        · intro s hs
          have hs0 : s.1 = 0 := by omega
          have hval : (eα (Pi.single c0 (Pi.single t 1))).2 s =
              (Pi.single t (1 : K) : Fin (len' ⟨α, c0⟩) → K) ⟨1, by rw [hlen0]; omega⟩ := by
            simp [eα, eDom, stringSplitOne, eCod]
          rw [hval, Pi.single_apply] at hs
          have ht1 : t.1 = 1 := by
            by_contra hne
            have hneq : (⟨1, by rw [hlen0]; omega⟩ : Fin (len' ⟨α, c0⟩)) ≠ t :=
              fun h ↦ hne (congrArg Fin.val h).symm
            simp [hneq] at hs
          omega
      · have hdom : eDom (LinearMap.piMap (fun c ↦ stringShift K (len' ⟨α, c⟩)) v) =
            stringShift K 2 (eDom v) := by
          funext t
          dsimp only [eDom, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, stringShift]
          change (if h : 0 < t.1 then _ else 0) = _
          by_cases h0 : 0 < t.1 <;> simp [h0]
        change eCod (stringSplitOne K (eDom (LinearMap.piMap _ v))) = _
        rw [hdom, stringSplitOne_intertwine (eDom v)]
        refine Prod.ext (funext fun s ↦ ?_) (funext fun s ↦ ?_)
        · have hs0 : s.1 = 0 := by omega
          have hnot : ¬ (0 < s.1) := by omega
          simp [eCod, stringShift, hnot]
        · have hs0 : s.1 = 0 := by omega
          have hnot : ¬ (0 < s.1) := by omega
          have h0 : (finCongr h1 s) = 0 := Fin.ext (by dsimp; omega)
          simp [eCod, eα, stringShift, hnot, h0]
    · by_cases hpL : D.len α = p
      · -- `L = p`: `Child α = Fin 2`, both children have `len' = p`.
        let c0 : Child α := ⟨0, by simp [h1]⟩
        let c1 : Child α := ⟨1, by simp [h1]⟩
        have hp1_ne : p ≠ 1 := by omega
        have hlen0 : len' ⟨α, c0⟩ = p := by simp [len', hpL, hp1_ne]
        have hlen1 : len' ⟨α, c1⟩ = p := by simp [len', hpL, hp1_ne]
        have hlo0 : lo' ⟨α, c0⟩ = D.lo α := by simp [lo', h1, c0]
        have hlo1 : lo' ⟨α, c1⟩ = D.lo α + 1 := by simp [lo', h1, c1]
        have hne01 : c0 ≠ c1 := fun h ↦ by have := congrArg Fin.val h; dsimp [c0, c1] at this; omega
        have hc_cases : ∀ c : Child α, c = c0 ∨ c = c1 := fun c ↦ by
          have hlt := c.2; simp only [h1, ↓reduceIte] at hlt
          by_cases h0 : c.1 = 0
          · left; exact Fin.ext h0
          · right; exact Fin.ext (by dsimp [c1]; omega)
        let eDom : (∀ c : Child α, Fin (len' ⟨α, c⟩) → K) ≃ₗ[K]
            ((Fin p → K) × (Fin p → K)) :=
          { toFun := fun v ↦
              (fun t ↦ v c0 ⟨t.1, by rw [hlen0]; exact t.2⟩,
               fun t ↦ v c1 ⟨t.1, by rw [hlen1]; exact t.2⟩)
            invFun := fun ab c t ↦
              if c.1 = 0 then
                ab.1 ⟨t.1, by
                  have := t.2; simp only [len', hpL, hp1_ne, ↓reduceIte] at this; exact this⟩
              else
                ab.2 ⟨t.1, by
                  have := t.2; simp only [len', hpL, hp1_ne, ↓reduceIte] at this; exact this⟩
            map_add' := fun _ _ ↦ Prod.ext rfl rfl
            map_smul' := fun _ _ ↦ Prod.ext rfl rfl
            left_inv := fun v ↦ funext fun c ↦ by
              rcases hc_cases c with rfl | rfl
              · funext t; simp only [show c0.1 = 0 from rfl, ↓reduceIte]
              · funext t; simp only [show c1.1 ≠ 0 from Nat.one_ne_zero, ↓reduceIte]
            right_inv := fun ab ↦ Prod.ext
              (funext fun t ↦ by simp [c0]) (funext fun t ↦ by simp [c1]) }
        let eCod : ((Fin p → K) × (Fin p → K)) ≃ₗ[K]
            ((Fin (D.len α) → K) × (Fin (D.len α) → K)) :=
          LinearEquiv.prodCongr
            (LinearEquiv.funCongrLeft K K (finCongr hpL))
            (LinearEquiv.funCongrLeft K K (finCongr hpL))
        let eα := eDom.trans ((stringSplitPrime K p).trans eCod)
        refine ⟨eα, fun c t ↦ ?_, fun v ↦ ?_⟩
        · rcases hc_cases c with rfl | rfl
          · constructor
            · intro s hs
              have hval : (eα (Pi.single c0 (Pi.single t 1))).1 s =
                  (Pi.single t (1 : K) : Fin (len' ⟨α, c0⟩) → K)
                    ⟨s.1, by rw [hlen0, ← hpL]; exact s.2⟩ := by
                simp [eα, eDom, stringSplitPrime, eCod]
              rw [hval, Pi.single_apply] at hs
              have hst : s.1 = t.1 := by
                by_contra hne
                have hneq : (⟨s.1, by rw [hlen0, ← hpL]; exact s.2⟩ : Fin (len' ⟨α, c0⟩)) ≠ t :=
                  fun h ↦ hne (congrArg Fin.val h)
                simp [hneq] at hs
              rw [hlo0, hst]
            · intro s hs
              have hval : (eα (Pi.single c0 (Pi.single t 1))).2 s =
                  if h : s.1 + 1 < p then
                    ((s.1 + 1 : ℕ) : K) *
                      (Pi.single t (1 : K) : Fin (len' ⟨α, c0⟩) → K)
                        ⟨s.1 + 1, by rw [hlen0]; exact h⟩
                  else 0 := by
                simp [eα, eDom, stringSplitPrime, eCod, Pi.single_eq_of_ne hne01.symm]
              rw [hval] at hs
              split_ifs at hs with hlt
              · have hst : s.1 + 1 = t.1 := by
                  by_contra hne
                  have hneq : (⟨s.1 + 1, by rw [hlen0]; exact hlt⟩ : Fin (len' ⟨α, c0⟩)) ≠ t :=
                    fun h ↦ hne (congrArg Fin.val h)
                  simp [Pi.single_eq_of_ne hneq] at hs
                rw [hlo0]; omega
              · exact absurd rfl hs
          · constructor
            · intro s hs
              have hval : (eα (Pi.single c1 (Pi.single t 1))).1 s = 0 := by
                simp [eα, eDom, stringSplitPrime, eCod, Pi.single_eq_of_ne hne01]
              exact absurd hval hs
            · intro s hs
              have hval : (eα (Pi.single c1 (Pi.single t 1))).2 s =
                  (Pi.single t (1 : K) : Fin (len' ⟨α, c1⟩) → K)
                    ⟨s.1, by rw [hlen1, ← hpL]; exact s.2⟩ := by
                simp [eα, eDom, stringSplitPrime, eCod, Pi.single_eq_of_ne hne01]
              rw [hval, Pi.single_apply] at hs
              have hst : s.1 = t.1 := by
                by_contra hne
                have hneq : (⟨s.1, by rw [hlen1, ← hpL]; exact s.2⟩ : Fin (len' ⟨α, c1⟩)) ≠ t :=
                  fun h ↦ hne (congrArg Fin.val h)
                simp [hneq] at hs
              rw [hlo1, hst]; omega
        · have hdom : eDom (LinearMap.piMap (fun c ↦ stringShift K (len' ⟨α, c⟩)) v) =
              (stringShift K p (eDom v).1, stringShift K p (eDom v).2) := by
            refine Prod.ext (funext fun t ↦ ?_) (funext fun t ↦ ?_) <;>
            · dsimp only [eDom, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, stringShift]
              change (if h : 0 < t.1 then _ else 0) = _
              by_cases h0 : 0 < t.1 <;> simp [h0]
          change eCod (stringSplitPrime K p (eDom (LinearMap.piMap _ v))) = _
          rw [hdom, stringSplitPrime_intertwine p (eDom v)]
          refine Prod.ext (funext fun s ↦ ?_) (funext fun s ↦ ?_)
          · dsimp only [eCod, eα, LinearEquiv.trans_apply, LinearEquiv.prodCongr_apply,
              LinearEquiv.funCongrLeft_apply, LinearMap.funLeft_apply, stringShift,
              LinearMap.coe_mk, AddHom.coe_mk]
            have hval : (finCongr hpL s).1 = s.1 := rfl
            by_cases hs0 : 0 < s.1
            · simp only [hval, hs0, ↓reduceDIte]
              rfl
            · simp only [hval, hs0, ↓reduceDIte]
          · dsimp only [eCod, eα, LinearEquiv.trans_apply, LinearEquiv.prodCongr_apply,
              LinearEquiv.funCongrLeft_apply, LinearMap.funLeft_apply, stringShift,
              LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply]
            have hval : (finCongr hpL s).1 = s.1 := rfl
            by_cases hs0 : 0 < s.1
            · simp only [hval, hs0, ↓reduceDIte]
              rfl
            · simp only [hval, hs0, ↓reduceDIte]
      · -- `2 ≤ L < p`: `Child α = Fin 2`, lengths `L + 1` and `L - 1`.
        have hL2 : 2 ≤ D.len α := by have := D.len_pos α; omega
        have hLlt : D.len α < p := by have := hL_le α; omega
        have hLK : ((D.len α : ℕ) : K) ≠ 0 := by
          intro h0
          have hdvd : p ∣ D.len α := (CharP.cast_eq_zero_iff K p (D.len α)).mp h0
          exact absurd (Nat.le_of_dvd (D.len_pos α) hdvd) (by omega)
        let c0 : Child α := ⟨0, by simp [h1]⟩
        let c1 : Child α := ⟨1, by simp [h1]⟩
        have hlen0 : len' ⟨α, c0⟩ = D.len α + 1 := by simp [len', h1, hpL, c0]
        have hlen1 : len' ⟨α, c1⟩ = D.len α - 1 := by simp [len', h1, hpL, c1]
        have hlo0 : lo' ⟨α, c0⟩ = D.lo α := by simp [lo', h1, c0]
        have hlo1 : lo' ⟨α, c1⟩ = D.lo α + 1 := by simp [lo', h1, c1]
        have hne01 : c0 ≠ c1 := fun h ↦ by have := congrArg Fin.val h; dsimp [c0, c1] at this; omega
        have hc_cases : ∀ c : Child α, c = c0 ∨ c = c1 := fun c ↦ by
          have hlt := c.2; simp only [h1, ↓reduceIte] at hlt
          by_cases h0 : c.1 = 0
          · left; exact Fin.ext h0
          · right; exact Fin.ext (by dsimp [c1]; omega)
        let eDom : (∀ c : Child α, Fin (len' ⟨α, c⟩) → K) ≃ₗ[K]
            ((Fin (D.len α + 1) → K) × (Fin (D.len α - 1) → K)) :=
          { toFun := fun v ↦
              (fun t ↦ v c0 ⟨t.1, by rw [hlen0]; exact t.2⟩,
               fun t ↦ v c1 ⟨t.1, by rw [hlen1]; exact t.2⟩)
            invFun := fun ab c t ↦
              if hb : c.1 = 0 then
                ab.1 ⟨t.1, by
                  have := t.2; simp only [len', h1, hpL, hb, ↓reduceIte] at this; exact this⟩
              else
                ab.2 ⟨t.1, by
                  have := t.2; simp only [len', h1, hpL, hb, ↓reduceIte] at this; exact this⟩
            map_add' := fun _ _ ↦ Prod.ext rfl rfl
            map_smul' := fun _ _ ↦ Prod.ext rfl rfl
            left_inv := fun v ↦ funext fun c ↦ by
              rcases hc_cases c with rfl | rfl
              · funext t; simp only [show c0.1 = 0 from rfl, ↓reduceDIte]
              · funext t; simp only [show c1.1 ≠ 0 from Nat.one_ne_zero, ↓reduceDIte]
            right_inv := fun ab ↦ Prod.ext
              (funext fun t ↦ by simp [c0]) (funext fun t ↦ by simp [c1]) }
        let eα := eDom.trans (stringSplitNonzero K (D.len α) hL2 hLK)
        refine ⟨eα, fun c t ↦ ?_, fun v ↦ ?_⟩
        · rcases hc_cases c with rfl | rfl
          · constructor
            · intro s hs
              have hval : (eα (Pi.single c0 (Pi.single t 1))).1 s =
                  (Pi.single t (1 : K) : Fin (len' ⟨α, c0⟩) → K) ⟨s.1, by rw [hlen0]; omega⟩ := by
                simp [eα, eDom, stringSplitNonzero, Pi.single_eq_of_ne hne01.symm]
              rw [hval, Pi.single_apply] at hs
              have hst : s.1 = t.1 := by
                by_contra hne
                have hneq : (⟨s.1, by rw [hlen0]; omega⟩ : Fin (len' ⟨α, c0⟩)) ≠ t :=
                  fun h ↦ hne (congrArg Fin.val h)
                simp [hneq] at hs
              rw [hlo0, hst]
            · intro s hs
              have hval : (eα (Pi.single c0 (Pi.single t 1))).2 s =
                  ((s.1 + 1 : ℕ) : K) *
                    (Pi.single t (1 : K) : Fin (len' ⟨α, c0⟩) → K)
                      ⟨s.1 + 1, by rw [hlen0]; omega⟩ := by
                simp [eα, eDom, stringSplitNonzero, Pi.single_eq_of_ne hne01.symm]
              rw [hval] at hs
              have hst : s.1 + 1 = t.1 := by
                by_contra hne
                have hneq : (⟨s.1 + 1, by rw [hlen0]; omega⟩ : Fin (len' ⟨α, c0⟩)) ≠ t :=
                  fun h ↦ hne (congrArg Fin.val h)
                simp [Pi.single_eq_of_ne hneq] at hs
              rw [hlo0]; omega
          · constructor
            · intro s hs
              have hval : (eα (Pi.single c1 (Pi.single t 1))).1 s =
                  if h : 0 < s.1 then
                    (Pi.single t (1 : K) : Fin (len' ⟨α, c1⟩) → K) ⟨s.1 - 1, by rw [hlen1]; omega⟩
                  else 0 := by
                simp [eα, eDom, stringSplitNonzero, Pi.single_eq_of_ne hne01]
              rw [hval] at hs
              split_ifs at hs with hpos
              · have hst : s.1 - 1 = t.1 := by
                  by_contra hne
                  have hneq : (⟨s.1 - 1, by rw [hlen1]; omega⟩ : Fin (len' ⟨α, c1⟩)) ≠ t :=
                    fun h ↦ hne (congrArg Fin.val h)
                  simp [Pi.single_eq_of_ne hneq] at hs
                rw [hlo1]; omega
              · exact absurd rfl hs
            · intro s hs
              have hval : (eα (Pi.single c1 (Pi.single t 1))).2 s =
                  if h : s.1 < D.len α - 1 then
                    (((s.1 + 1 : ℕ) : K) - (D.len α : K)) *
                      (Pi.single t (1 : K) : Fin (len' ⟨α, c1⟩) → K) ⟨s.1, by rw [hlen1]; exact h⟩
                  else 0 := by
                simp [eα, eDom, stringSplitNonzero, Pi.single_eq_of_ne hne01]
              rw [hval] at hs
              split_ifs at hs with hlt
              · have hst : s.1 = t.1 := by
                  by_contra hne
                  have hneq : (⟨s.1, by rw [hlen1]; exact hlt⟩ : Fin (len' ⟨α, c1⟩)) ≠ t :=
                    fun h ↦ hne (congrArg Fin.val h)
                  simp [Pi.single_eq_of_ne hneq] at hs
                rw [hlo1, hst]; omega
              · exact absurd rfl hs
        · have hdom : eDom (LinearMap.piMap (fun c ↦ stringShift K (len' ⟨α, c⟩)) v) =
              (stringShift K (D.len α + 1) (eDom v).1, stringShift K (D.len α - 1) (eDom v).2) := by
            refine Prod.ext (funext fun t ↦ ?_) (funext fun t ↦ ?_) <;>
            · dsimp only [eDom, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, stringShift]
              change (if h : 0 < t.1 then _ else 0) = _
              by_cases h0 : 0 < t.1 <;> simp [h0]
          change stringSplitNonzero K (D.len α) hL2 hLK (eDom (LinearMap.piMap _ v)) = _
          rw [hdom]
          exact stringSplitNonzero_intertwine (D.len α) hL2 hLK (eDom v)
  -- Assemble across all `α : D.ι`.
  let eCurry : (∀ β : (Σ α : D.ι, Child α), Fin (len' β) → K) ≃ₗ[K]
      (∀ α : D.ι, ∀ c : Child α, Fin (len' ⟨α, c⟩) → K) :=
    { toFun := fun v α c ↦ v ⟨α, c⟩
      invFun := fun v β ↦ v β.1 β.2
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let eSplitPi : (∀ α : D.ι, (Fin (D.len α) → K) × (Fin (D.len α) → K)) ≃ₗ[K]
      ((∀ α : D.ι, Fin (D.len α) → K) × (∀ α : D.ι, Fin (D.len α) → K)) :=
    { toFun := fun w ↦ (fun α ↦ (w α).1, fun α ↦ (w α).2)
      invFun := fun fg α ↦ (fg.1 α, fg.2 α)
      map_add' := fun _ _ ↦ Prod.ext rfl rfl
      map_smul' := fun _ _ ↦ Prod.ext rfl rfl
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let eAll : (∀ β : (Σ α : D.ι, Child α), Fin (len' β) → K) ≃ₗ[K] BoolAlg K (n + 1) :=
    eCurry.trans
      ((LinearEquiv.piCongrRight fun α ↦ (hstr α).1).trans
        (eSplitPi.trans ((LinearEquiv.prodCongr D.equiv D.equiv).trans (boolAlgSuccEquiv K n))))
  have hdeg : ∀ (β : Σ α : D.ι, Child α) (t : Fin (len' β)),
      eAll (Pi.single β (Pi.single t 1)) ∈ boolHomog K (n + 1) (lo' β + t.1) := by
    rintro ⟨α, c⟩ t
    have hcur : eCurry (Pi.single ⟨α, c⟩ (Pi.single t 1)) =
        Pi.single α (Pi.single c (Pi.single t 1)) := by
      funext α' c'
      by_cases hα : α' = α
      · subst hα
        by_cases hc : c' = c
        · subst hc; simp [eCurry]
        · have hne : (⟨α', c'⟩ : Σ α, Child α) ≠ ⟨α', c⟩ :=
            fun h ↦ hc (eq_of_heq (Sigma.mk.inj h).2)
          simp [eCurry, Pi.single_eq_of_ne hne, Pi.single_eq_of_ne hc]
      · have hne : (⟨α', c'⟩ : Σ α, Child α) ≠ ⟨α, c⟩ := fun h ↦ hα (Sigma.mk.inj h).1
        simp [eCurry, Pi.single_eq_of_ne hne, Pi.single_eq_of_ne hα]
    let uv := (hstr α).1 (Pi.single c (Pi.single t 1))
    have hpair : (LinearEquiv.prodCongr D.equiv D.equiv)
        (eSplitPi (LinearEquiv.piCongrRight (fun α' ↦ (hstr α').1)
          (eCurry (Pi.single ⟨α, c⟩ (Pi.single t 1))))) =
        (D.equiv (Pi.single α uv.1), D.equiv (Pi.single α uv.2)) := by
      rw [hcur]
      refine Prod.ext (congrArg D.equiv (funext fun α' ↦ ?_))
        (congrArg D.equiv (funext fun α' ↦ ?_)) <;>
      · by_cases hα : α' = α
        · subst hα; simp [uv]
        · simp [Pi.single_eq_of_ne hα]
    change boolAlgSuccEquiv K n
      ((LinearEquiv.prodCongr D.equiv D.equiv)
        (eSplitPi (LinearEquiv.piCongrRight (fun α' ↦ (hstr α').1)
          (eCurry (Pi.single ⟨α, c⟩ (Pi.single t 1)))))) ∈ _
    rw [hpair]
    have hmem1 : D.equiv (Pi.single α uv.1) ∈ boolHomog K n (lo' ⟨α, c⟩ + t.1) := by
      have hexp : Pi.single (M := fun α' : D.ι ↦ Fin (D.len α') → K) α uv.1 =
          ∑ s : Fin (D.len α), uv.1 s •
            Pi.single (M := fun α' : D.ι ↦ Fin (D.len α') → K) α (Pi.single s (1 : K)) := by
        funext α' s'
        by_cases hα : α' = α
        · subst hα
          simp [Finset.sum_apply, Pi.single_apply]
        · simp [Finset.sum_apply, Pi.single_eq_of_ne hα]
      rw [hexp, map_sum]
      refine Submodule.sum_mem _ fun s _ ↦ ?_
      rw [map_smul]
      by_cases hs : uv.1 s = 0
      · rw [hs, zero_smul]; exact Submodule.zero_mem _
      · rw [← ((hstr α).2.1 c t).1 s hs]
        exact Submodule.smul_mem _ _ (D.deg_compat α s)
    have hmem2 : D.equiv (Pi.single α uv.2) ∈ boolHomog K n (lo' ⟨α, c⟩ + t.1 - 1) := by
      have hexp : Pi.single (M := fun α' : D.ι ↦ Fin (D.len α') → K) α uv.2 =
          ∑ s : Fin (D.len α), uv.2 s •
            Pi.single (M := fun α' : D.ι ↦ Fin (D.len α') → K) α (Pi.single s (1 : K)) := by
        funext α' s'
        by_cases hα : α' = α
        · subst hα
          simp [Finset.sum_apply, Pi.single_apply]
        · simp [Finset.sum_apply, Pi.single_eq_of_ne hα]
      rw [hexp, map_sum]
      refine Submodule.sum_mem _ fun s _ ↦ ?_
      rw [map_smul]
      by_cases hs : uv.2 s = 0
      · rw [hs, zero_smul]; exact Submodule.zero_mem _
      · have heq := ((hstr α).2.1 c t).2 s hs
        rw [show lo' ⟨α, c⟩ + t.1 - 1 = D.lo α + s.1 by omega]
        exact Submodule.smul_mem _ _ (D.deg_compat α s)
    have hd0 : lo' ⟨α, c⟩ + t.1 = 0 → D.equiv (Pi.single α uv.2) = 0 := fun h0 ↦ by
      have huv2 : uv.2 = 0 := funext fun s ↦ by
        by_contra hs
        have := ((hstr α).2.1 c t).2 s hs
        omega
      rw [huv2, Pi.single_zero, map_zero]
    exact boolAlgSuccEquiv_homog hmem1 hmem2 hd0
  have hshift : ∀ v, eAll (LinearMap.piMap (fun β ↦ stringShift K (len' β)) v) =
      boolMulLin (elemSym K (n + 1) 1) (eAll v) := fun v ↦ by
    change boolAlgSuccEquiv K n
        (D.equiv (fun α ↦ ((hstr α).1 (LinearMap.piMap (fun c ↦ stringShift K (len' ⟨α, c⟩))
            (fun c ↦ v ⟨α, c⟩))).1),
         D.equiv (fun α ↦ ((hstr α).1 (LinearMap.piMap (fun c ↦ stringShift K (len' ⟨α, c⟩))
            (fun c ↦ v ⟨α, c⟩))).2)) = _
    rw [show eAll v = boolAlgSuccEquiv K n
        (D.equiv (fun α ↦ ((hstr α).1 (fun c ↦ v ⟨α, c⟩)).1),
         D.equiv (fun α ↦ ((hstr α).1 (fun c ↦ v ⟨α, c⟩)).2)) from rfl]
    rw [boolAlgSuccEquiv_mul_e1]
    refine congrArg (boolAlgSuccEquiv K n) (Prod.ext ?_ ?_)
    · dsimp only
      rw [← D.shift_compat]
      congr 1; funext α
      exact congrArg Prod.fst ((hstr α).2.2 (fun c ↦ v ⟨α, c⟩))
    · dsimp only
      rw [← D.shift_compat, ← map_add]
      congr 1; funext α
      exact congrArg Prod.snd ((hstr α).2.2 (fun c ↦ v ⟨α, c⟩))
  refine ⟨⟨Σ α : D.ι, Child α, lo', len', hlen'_pos, eAll, hdeg, hshift⟩, fun ⟨α, c⟩ ↦ ⟨α, ?_⟩⟩
  by_cases h1 : D.len α = 1
  · left; exact ⟨h1, by simp [lo', h1], by simp [len', h1]⟩
  · by_cases hpL : D.len α = p
    · right; right
      have hp1_ne : p ≠ 1 := by omega
      refine ⟨hpL, ?_⟩
      by_cases hc0 : c.1 = 0
      · left; exact ⟨by dsimp only [lo']; simp [h1, hc0], by dsimp only [len']; simp [hpL, hp1_ne]⟩
      · right; exact ⟨by dsimp only [lo']; simp [h1, hc0], by dsimp only [len']; simp [hpL, hp1_ne]⟩
    · right; left
      refine ⟨by have := D.len_pos α; omega, by have := hL_le α; omega, ?_⟩
      by_cases hc0 : c.1 = 0
      · left
        exact ⟨by dsimp only [lo']; simp [h1, hc0], by dsimp only [len']; simp [h1, hpL, hc0]⟩
      · right
        exact ⟨by dsimp only [lo']; simp [h1, hc0], by dsimp only [len']; simp [h1, hpL, hc0]⟩

/-- **Proposition 5.2 (part 1, `n < p`)**: for every `n < p`, `BoolAlg K n` admits a graded string
decomposition in which every string `S[lo α, hi α]` is symmetric around `n / 2`
(`2 * lo α + len α = n + 1`) and satisfies `len α ≤ n + 1`. -/
noncomputable def gradedStringDecompLt (p : ℕ) [Fact p.Prime] [CharP K p] :
    ∀ n : ℕ, n < p →
      Σ' (D : GradedStringDecomp K n), ∀ α : D.ι,
        2 * D.lo α + D.len α = n + 1 ∧ D.len α ≤ n + 1
  | 0, _ => by
    let e0 : (Unit → Fin 1 → K) ≃ₗ[K] BoolAlg K 0 :=
      { toFun := fun v S ↦ v () 0
        invFun := fun f _ _ ↦ f ∅
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        left_inv := fun v ↦ funext fun u ↦ funext fun t ↦ by cases u; fin_cases t; rfl
        right_inv := fun f ↦ funext fun S ↦ by rw [Subsingleton.elim S ∅] }
    refine ⟨⟨Unit, fun _ ↦ 0, fun _ ↦ 1, fun _ ↦ le_rfl, e0, fun _ t S hS ↦ ?_, fun v ↦ ?_⟩,
      fun _ ↦ ⟨rfl, le_rfl⟩⟩
    · have hS0 : S = ∅ := Subsingleton.elim S ∅
      subst hS0; exact absurd (by simp) hS
    · funext S
      have hS0 : S = ∅ := Subsingleton.elim S ∅
      subst hS0
      change stringShift K 1 (v ()) 0 = boolMul (elemSym K 0 1) (e0 v) ∅
      simp [stringShift, boolMul, elemSym]
  | n + 1, hn => by
    obtain ⟨D, hinv⟩ := gradedStringDecompLt p n (by omega)
    have hle : ∀ α, D.len α ≤ p := fun α ↦ by have := (hinv α).2; omega
    obtain ⟨D', hrel⟩ := gradedStringDecompStep p n D hle
    refine ⟨D', fun β ↦ ?_⟩
    obtain ⟨α, hα⟩ := hrel β
    have ⟨hsym, hlen⟩ := hinv α
    rcases hα with ⟨h1, hlo, hl⟩ | ⟨h2, hlt, (⟨hlo, hl⟩ | ⟨hlo, hl⟩)⟩ | ⟨hpL, _⟩
    · exact ⟨by omega, by omega⟩
    · exact ⟨by omega, by omega⟩
    · exact ⟨by omega, by omega⟩
    · omega

/-- **Proposition 5.2 (part 2, `n = p`)**: `BoolAlg K p` admits a graded string decomposition in
which every string `(lo, len)` (top degree `hi = lo + len - 1`) satisfies one of:
- `lo + hi = p` (`2 * lo + len = p + 1`),
- `(lo, len) = (0, p)` (i.e. `S[0, p - 1]`), or
- `(lo, len) = (1, p)` (i.e. `S[1, p]`). -/
noncomputable def gradedStringDecompPrime (K : Type*) [Field K] (p : ℕ) [Fact p.Prime] [CharP K p] :
    Σ' (D : GradedStringDecomp K p), ∀ α : D.ι,
      (2 * D.lo α + D.len α = p + 1) ∨
      (D.lo α = 0 ∧ D.len α = p) ∨
      (D.lo α = 1 ∧ D.len α = p) := by
  have hp : p.Prime := Fact.out
  obtain ⟨D, hinv⟩ := gradedStringDecompLt (K := K) p (p - 1) (by have := hp.pos; omega)
  have hle : ∀ α, D.len α ≤ p := fun α ↦ by have := (hinv α).2; have := hp.pos; omega
  obtain ⟨D', hrel⟩ := gradedStringDecompStep p (p - 1) D hle
  have hp_eq : p - 1 + 1 = p := Nat.sub_add_cancel hp.one_le
  let eCast : BoolAlg K (p - 1 + 1) ≃ₗ[K] BoolAlg K p :=
    LinearEquiv.funCongrLeft K K
      { toFun := fun S ↦ S.map (finCongr hp_eq.symm).toEmbedding
        invFun := fun S ↦ S.map (finCongr hp_eq).toEmbedding
        left_inv := fun S ↦ by ext x; simp
        right_inv := fun S ↦ by ext x; simp }
  let Dp : GradedStringDecomp K p :=
    { ι := D'.ι
      lo := D'.lo
      len := D'.len
      len_pos := D'.len_pos
      equiv := D'.equiv.trans eCast
      deg_compat := fun α t S hS ↦ by
        have hcard : (S.map (finCongr hp_eq.symm).toEmbedding).card = S.card := Finset.card_map _
        exact D'.deg_compat α t (S.map (finCongr hp_eq.symm).toEmbedding) (by omega)
      shift_compat := fun v ↦ by
        funext U
        change D'.equiv (LinearMap.piMap _ v) (U.map (finCongr hp_eq.symm).toEmbedding) =
          boolMul (elemSym K p 1) (eCast (D'.equiv v)) U
        rw [D'.shift_compat]
        change boolMul (elemSym K (p - 1 + 1) 1) (D'.equiv v)
            (U.map (finCongr hp_eq.symm).toEmbedding) =
          boolMul (elemSym K p 1) (eCast (D'.equiv v)) U
        simp only [boolMul, elemSym]
        refine Finset.sum_bij (fun S _ ↦ S.map (finCongr hp_eq).toEmbedding) ?_ ?_ ?_ ?_
        · intro S hS
          rw [Finset.mem_powerset] at hS ⊢
          intro x hx
          obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hx
          have hyU := hS hy
          obtain ⟨z, hz, hzEq⟩ := Finset.mem_map.mp hyU
          have : z = finCongr hp_eq y := by
            have := congrArg (finCongr hp_eq) hzEq
            simpa using this
          simpa only [Equiv.coe_toEmbedding, ← this] using hz
        · intro S₁ _ S₂ _ hEq
          ext y
          have := Finset.ext_iff.mp hEq (finCongr hp_eq y)
          simpa using this
        · intro T hT
          rw [Finset.mem_powerset] at hT
          refine ⟨T.map (finCongr hp_eq.symm).toEmbedding, ?_, ?_⟩
          · rw [Finset.mem_powerset]; exact Finset.map_subset_map.mpr hT
          · ext x; simp
        · intro S hS
          rw [Finset.card_map]
          congr 1
          change D'.equiv v (U.map (finCongr hp_eq.symm).toEmbedding \ S) =
            D'.equiv v ((U \ S.map (finCongr hp_eq).toEmbedding).map
              (finCongr hp_eq.symm).toEmbedding)
          have hset : U.map (finCongr hp_eq.symm).toEmbedding \ S =
              (U \ S.map (finCongr hp_eq).toEmbedding).map (finCongr hp_eq.symm).toEmbedding := by
            ext y
            simp only [Finset.mem_sdiff, Finset.mem_map, Equiv.coe_toEmbedding]
            constructor
            · rintro ⟨⟨x, hxU, rfl⟩, hyS⟩
              refine ⟨x, ⟨hxU, ?_⟩, rfl⟩
              rintro ⟨z, hzS, hzx⟩
              have hzy : z = (finCongr hp_eq.symm) x := by
                rw [← hzx]; simp
              exact hyS (hzy ▸ hzS)
            · rintro ⟨x, ⟨hxU, hxS⟩, rfl⟩
              refine ⟨⟨x, hxU, rfl⟩, fun hy ↦ hxS ⟨(finCongr hp_eq.symm) x, hy, by simp⟩⟩
          rw [hset] }
  refine ⟨Dp, fun β ↦ ?_⟩
  obtain ⟨α, hα⟩ := hrel β
  have ⟨hsym, hlen⟩ := hinv α
  have h1p : 1 ≤ p := hp.one_le
  rcases hα with ⟨h1, hlo, hl⟩ | ⟨h2, hlt, (⟨hlo, hl⟩ | ⟨hlo, hl⟩)⟩ | ⟨hpL, (⟨hlo, hl⟩ | ⟨hlo, hl⟩)⟩
  · left; dsimp [Dp]; omega
  · left; dsimp [Dp]; omega
  · left; dsimp [Dp]; omega
  · right; left; dsimp [Dp]; omega
  · right; right; dsimp [Dp]; omega

/-- Coordinates of a homogeneous element in a `GradedStringDecomp`: `equiv v ∈ boolHomog K n d`
iff `v α t = 0` whenever `lo α + t ≠ d`. -/
private theorem gradedStringDecomp_mem_homog {n d : ℕ} (D : GradedStringDecomp K n)
    (v : ∀ α : D.ι, Fin (D.len α) → K) :
    D.equiv v ∈ boolHomog K n d ↔ ∀ α (t : Fin (D.len α)), D.lo α + t.1 ≠ d → v α t = 0 := by
  have hexp_any : ∀ u : (∀ α : D.ι, Fin (D.len α) → K),
      u = ∑ α : D.ι, ∑ t : Fin (D.len α), u α t • Pi.single α (Pi.single t (1 : K)) := fun u ↦ by
    funext α t
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single α]
    · rw [Finset.sum_eq_single t]
      · simp
      · intro s _ hst; simp [Pi.single_eq_of_ne (Ne.symm hst)]
      · intro h; exact absurd (Finset.mem_univ t) h
    · intro β _ hβα
      refine Finset.sum_eq_zero fun s _ ↦ ?_
      rw [Pi.single_eq_of_ne (Ne.symm hβα)]; simp
    · intro h; exact absurd (Finset.mem_univ α) h
  constructor
  · intro hv α₀ t₀ hne
    -- Project `D.equiv v` onto degree `d' := D.lo α₀ + t₀.1 ≠ d` (where `D.equiv v` vanishes).
    let d' := D.lo α₀ + t₀.1
    let v' : ∀ α : D.ι, Fin (D.len α) → K :=
      fun α t ↦ if D.lo α + t.1 = d' then v α t else 0
    have hv'_homog : D.equiv v' ∈ boolHomog K n d' := by
      rw [hexp_any v', map_sum]
      refine Submodule.sum_mem _ fun α _ ↦ ?_
      rw [map_sum]
      refine Submodule.sum_mem _ fun t _ ↦ ?_
      rw [map_smul]
      by_cases ht : D.lo α + t.1 = d'
      · rw [← ht]; exact Submodule.smul_mem _ _ (D.deg_compat α t)
      · simp [v', ht]
    have hrest_zero : ∀ S : Finset (Fin n), S.card = d' → D.equiv (v - v') S = 0 := fun S hS ↦ by
      rw [hexp_any (v - v'), map_sum]
      simp only [Finset.sum_apply]
      refine Finset.sum_eq_zero fun α _ ↦ ?_
      rw [map_sum]; simp only [Finset.sum_apply]
      refine Finset.sum_eq_zero fun t _ ↦ ?_
      rw [map_smul, Pi.smul_apply]
      by_cases ht : D.lo α + t.1 = d'
      · simp [v', ht]
      · rw [D.deg_compat α t S (by omega), smul_zero]
    have hv'_zero : D.equiv v' = 0 := by
      funext S
      by_cases hS : S.card = d'
      · have h1 : D.equiv v S = 0 := hv S (by omega)
        have h2 : D.equiv (v - v') S = 0 := hrest_zero S hS
        rw [map_sub, Pi.sub_apply, h1, zero_sub, neg_eq_zero] at h2
        exact h2
      · exact hv'_homog S hS
    have hv'0 : v' = 0 := D.equiv.injective (by rw [hv'_zero, map_zero])
    have := congrFun (congrFun hv'0 α₀) t₀
    simpa [v', d'] using this
  · intro hv
    rw [hexp_any v, map_sum]
    refine Submodule.sum_mem _ fun α _ ↦ ?_
    rw [map_sum]
    refine Submodule.sum_mem _ fun t _ ↦ ?_
    rw [map_smul]
    by_cases ht : D.lo α + t.1 = d
    · rw [← ht]; exact Submodule.smul_mem _ _ (D.deg_compat α t)
    · rw [hv α t ht, zero_smul]; exact Submodule.zero_mem _

private theorem prime_not_dvd_factorial {p a : ℕ} (hp : p.Prime) (ha : a < p) :
    ¬ p ∣ a.factorial := by
  induction a with
  | zero => simpa using hp.not_dvd_one
  | succ a ih =>
    rw [Nat.factorial_succ, hp.dvd_mul]
    rintro (h | h)
    · exact absurd (Nat.le_of_dvd (by omega) h) (by omega)
    · exact ih (by omega) h

/-- **Theorem 5.3 / Lemma R2.2a (Injective half)** (`results/half-spin-oddp-n1-extend.md` §5,
`632c10a`; verified in `results/half-spin-oddp-n1-factcheck-extend.md` rows 15–17, `632c10a`):
for any prime `p`, field `K` of characteristic `p`, `0 ≤ a ≤ p - 1`, and `2 * j + a ≤ p`,
multiplication by `e_a` from `(A_p)_j` to `(A_p)_{j + a}` is injective. -/
theorem boolean_rank_inj (p : ℕ) [Fact p.Prime] [CharP K p] {a j : ℕ}
    (ha : a ≤ p - 1) (h2ja : 2 * j + a ≤ p) :
    Function.Injective (boolMulHomog K p a j) := by
  have hp : p.Prime := Fact.out
  obtain ⟨D, hspec⟩ := gradedStringDecompPrime (K := K) p
  rw [injective_iff_map_eq_zero]
  intro f hf
  have hpow : (boolMulLin (elemSym K p 1) ^ a) f.1 = 0 := by
    rw [boolMulLin_elemSym_one_pow, LinearMap.smul_apply]
    have h0 : boolMulLin (elemSym K p a) f.1 = 0 := congrArg Subtype.val hf
    rw [h0, smul_zero]
  obtain ⟨v, hv⟩ := D.equiv.surjective f.1
  have hv_homog : ∀ α (t : Fin (D.len α)), D.lo α + t.1 ≠ j → v α t = 0 :=
    (gradedStringDecomp_mem_homog D v).mp (hv ▸ f.2)
  have hshift_pow : ∀ (k : ℕ) (w : ∀ α : D.ι, Fin (D.len α) → K),
      D.equiv (LinearMap.piMap (fun α ↦ stringShift K (D.len α) ^ k) w) =
        (boolMulLin (elemSym K p 1) ^ k) (D.equiv w) := by
    intro k
    induction k with
    | zero => intro w; rfl
    | succ k ih =>
      intro w
      rw [pow_succ', Module.End.mul_apply, ← ih]
      have hpi : LinearMap.piMap (fun α ↦ stringShift K (D.len α) ^ (k + 1)) w =
          LinearMap.piMap (fun α ↦ stringShift K (D.len α))
            (LinearMap.piMap (fun α ↦ stringShift K (D.len α) ^ k) w) := by
        funext α
        change (stringShift K (D.len α) ^ (k + 1)) (w α) =
          stringShift K (D.len α) ((stringShift K (D.len α) ^ k) (w α))
        rw [pow_succ', Module.End.mul_apply]
      rw [hpi, D.shift_compat]
  have hpi0 : LinearMap.piMap (fun α ↦ stringShift K (D.len α) ^ a) v = 0 := by
    apply D.equiv.injective
    rw [hshift_pow a v, hv, hpow, map_zero]
  have hv0 : v = 0 := by
    funext α t
    by_cases ht : D.lo α + t.1 = j
    · -- Check that `t.1 + a < D.len α` using the string endpoint invariant `hspec α`.
      have hreach : t.1 + a < D.len α := by
        rcases hspec α with hsym | ⟨hlo, hlen⟩ | ⟨hlo, hlen⟩
        · omega
        · omega
        · omega
      have hα0 : (stringShift K (D.len α) ^ a) (v α) = 0 := congrFun hpi0 α
      have hsingle : v α = v α t • Pi.single t (1 : K) := by
        funext s
        by_cases hst : s = t
        · subst hst; simp
        · rw [Pi.smul_apply, Pi.single_eq_of_ne hst, smul_zero]
          exact hv_homog α s (by have : s.1 ≠ t.1 := fun h ↦ hst (Fin.ext h); omega)
      rw [hsingle, map_smul, stringShift_pow_single] at hα0
      simp only [hreach, ↓reduceDIte] at hα0
      have hval := congrFun hα0 ⟨t.1 + a, hreach⟩
      simpa using hval
    · exact hv_homog α t ht
  apply Subtype.ext
  change f.1 = 0
  rw [← hv, hv0, map_zero]

/-- **Theorem 5.3 / Lemma R2.2a (Surjective half)** (`results/half-spin-oddp-n1-extend.md` §5,
`632c10a`; verified in `results/half-spin-oddp-n1-factcheck-extend.md` rows 15–17, `632c10a`):
for any prime `p`, field `K` of characteristic `p`, `0 ≤ a ≤ p - 1`, `j + a ≤ p`, and
`2 * j + a ≥ p`, multiplication by `e_a` from `(A_p)_j` to `(A_p)_{j + a}` is surjective. -/
theorem boolean_rank_surj (p : ℕ) [Fact p.Prime] [CharP K p] {a j : ℕ}
    (ha : a ≤ p - 1) (_hja : j + a ≤ p) (h2ja : p ≤ 2 * j + a) :
    Function.Surjective (boolMulHomog K p a j) := by
  have hp : p.Prime := Fact.out
  have hfac_ne : ((a.factorial : ℕ) : K) ≠ 0 := by
    intro h0
    have hdvd : p ∣ a.factorial := (CharP.cast_eq_zero_iff K p a.factorial).mp h0
    exact prime_not_dvd_factorial hp (by have := hp.pos; omega) hdvd
  obtain ⟨D, hspec⟩ := gradedStringDecompPrime (K := K) p
  intro g
  obtain ⟨w, hw⟩ := D.equiv.surjective g.1
  have hw_homog : ∀ α (s : Fin (D.len α)), D.lo α + s.1 ≠ j + a → w α s = 0 :=
    (gradedStringDecomp_mem_homog D w).mp (hw ▸ g.2)
  -- Define preimage coordinates `v α t = w α (t + a)` (so `z^a (D.equiv v) = g.1`).
  let v : ∀ α : D.ι, Fin (D.len α) → K := fun α t ↦
    if h : t.1 + a < D.len α then w α ⟨t.1 + a, h⟩ else 0
  have hv_mem : D.equiv v ∈ boolHomog K p j := by
    rw [gradedStringDecomp_mem_homog]
    intro α t hne
    dsimp only [v]
    split_ifs with hlt
    · exact hw_homog α ⟨t.1 + a, hlt⟩ (by dsimp; omega)
    · rfl
  have hshift_pow : ∀ (k : ℕ) (u : ∀ α : D.ι, Fin (D.len α) → K),
      D.equiv (LinearMap.piMap (fun α ↦ stringShift K (D.len α) ^ k) u) =
        (boolMulLin (elemSym K p 1) ^ k) (D.equiv u) := by
    intro k
    induction k with
    | zero => intro u; rfl
    | succ k ih =>
      intro u
      rw [pow_succ', Module.End.mul_apply, ← ih]
      have hpi : LinearMap.piMap (fun α ↦ stringShift K (D.len α) ^ (k + 1)) u =
          LinearMap.piMap (fun α ↦ stringShift K (D.len α))
            (LinearMap.piMap (fun α ↦ stringShift K (D.len α) ^ k) u) := by
        funext α
        change (stringShift K (D.len α) ^ (k + 1)) (u α) =
          stringShift K (D.len α) ((stringShift K (D.len α) ^ k) (u α))
        rw [pow_succ', Module.End.mul_apply]
      rw [hpi, D.shift_compat]
  have hz_eq : (boolMulLin (elemSym K p 1) ^ a) (D.equiv v) = g.1 := by
    rw [← hshift_pow a v, ← hw]
    congr 1
    funext α s
    have hv_exp : v α = ∑ t : Fin (D.len α), v α t • Pi.single t (1 : K) := by
      funext t; simp [Finset.sum_apply, Pi.single_apply]
    change (stringShift K (D.len α) ^ a) (v α) s = w α s
    rw [hv_exp, map_sum]
    simp only [map_smul, stringShift_pow_single, Finset.sum_apply]
    by_cases hs : D.lo α + s.1 = j + a
    · have ha_le : a ≤ s.1 := by
        rcases hspec α with hsym | ⟨hlo, hlen⟩ | ⟨hlo, hlen⟩
        · omega
        · omega
        · omega
      let t₀ : Fin (D.len α) := ⟨s.1 - a, by omega⟩
      rw [Finset.sum_eq_single t₀]
      · have hlt : t₀.1 + a < D.len α := by dsimp [t₀]; omega
        have hfin : (⟨t₀.1 + a, hlt⟩ : Fin (D.len α)) = s := Fin.ext (by dsimp [t₀]; omega)
        simp only [hlt, ↓reduceDIte, hfin, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one,
          v]
      · intro t _ htt₀
        by_cases hlt : t.1 + a < D.len α
        · simp only [hlt, ↓reduceDIte, Pi.smul_apply, smul_eq_mul]
          have hne : s ≠ ⟨t.1 + a, hlt⟩ := fun h ↦ htt₀ (Fin.ext (by
            have := congrArg Fin.val h; dsimp [t₀] at this ⊢; omega))
          rw [Pi.single_eq_of_ne hne, mul_zero]
        · simp [hlt]
      · intro h; exact absurd (Finset.mem_univ t₀) h
    · rw [hw_homog α s hs]
      refine Finset.sum_eq_zero fun t _ ↦ ?_
      by_cases hlt : t.1 + a < D.len α
      · simp only [hlt, ↓reduceDIte, Pi.smul_apply, smul_eq_mul]
        by_cases hst : s = ⟨t.1 + a, hlt⟩
        · subst hst
          dsimp only [v]
          simp only [hlt, ↓reduceDIte, hw_homog α ⟨t.1 + a, hlt⟩ hs, zero_mul]
        · rw [Pi.single_eq_of_ne hst, mul_zero]
      · simp [hlt]
  refine ⟨⟨((a.factorial : ℕ) : K) • D.equiv v, Submodule.smul_mem _ _ hv_mem⟩, Subtype.ext ?_⟩
  change boolMulLin (elemSym K p a) (((a.factorial : ℕ) : K) • D.equiv v) = g.1
  rw [map_smul, ← LinearMap.smul_apply, ← boolMulLin_elemSym_one_pow]
  exact hz_eq

end BooleanRank

/-! ### 3. Linear-algebra freeness helpers over `K[C_p]` -/

section FreeCpHelpers

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

private theorem finrank_eq_sum_blockCount_of_pow_eq_zero {u : Module.End K V} {B : ℕ}
    (hu : (u - 1) ^ B = 0) :
    finrank K V = ∑ c ∈ Finset.Icc 1 B, c * blockCount u c := by
  have h0 := rankSeq_eq_sum_blockCount_of_pow_eq_zero hu 0 (Nat.zero_le B)
  have hr0 : rankSeq u 0 = finrank K V := by
    rw [rankSeq, pow_zero, Module.End.one_eq_id, LinearMap.range_id, finrank_top]
  simpa only [hr0, zero_add, Nat.sub_zero] using h0

private theorem finrank_ker_eq_sum_blockCount_of_pow_eq_zero {u : Module.End K V} {B : ℕ}
    (hu : (u - 1) ^ B = 0) (hB : 1 ≤ B) :
    finrank K (LinearMap.ker (u - 1)) = ∑ c ∈ Finset.Icc 1 B, blockCount u c := by
  have h0 := finrank_eq_sum_blockCount_of_pow_eq_zero hu
  have h1 := rankSeq_eq_sum_blockCount_of_pow_eq_zero hu 1 hB
  have hr1 : rankSeq u 1 = finrank K (LinearMap.range (u - 1)) := by rw [rankSeq, pow_one]
  have h1_ext : ∑ c ∈ Finset.Icc 2 B, (c - 1) * blockCount u c =
      ∑ c ∈ Finset.Icc 1 B, (c - 1) * blockCount u c := by
    have hmem : 1 ∈ Finset.Icc 1 B := Finset.mem_Icc.mpr ⟨le_rfl, hB⟩
    rw [← Finset.add_sum_erase _ _ hmem, Nat.sub_self, zero_mul, zero_add]
    refine Finset.sum_congr (by ext c; simp only [Finset.mem_Icc, Finset.mem_erase]; omega)
      (fun _ _ ↦ rfl)
  have hrn := LinearMap.finrank_range_add_finrank_ker (u - 1)
  have hsum : ∑ c ∈ Finset.Icc 1 B, (c - 1) * blockCount u c +
      ∑ c ∈ Finset.Icc 1 B, blockCount u c = ∑ c ∈ Finset.Icc 1 B, c * blockCount u c := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c hc ↦ ?_
    have hc1 : 1 ≤ c := (Finset.mem_Icc.mp hc).1
    have hmul : (c - 1) * blockCount u c + blockCount u c = (c - 1 + 1) * blockCount u c := by ring
    rw [hmul, Nat.sub_add_cancel hc1]
  rw [hr1, h1_ext] at h1
  omega

private theorem blockCount_eq_zero_of_mul_finrank_ker_le {u : Module.End K V} {B : ℕ}
    (hu : (u - 1) ^ B = 0) (hB : 1 ≤ B)
    (hle : B * finrank K (LinearMap.ker (u - 1)) ≤ finrank K V) (c : ℕ) (hc : c ≠ B) :
    blockCount u c = 0 := by
  by_cases hc0 : c = 0
  · subst hc0; simp [blockCount]
  · by_cases hgt : B < c
    · exact blockCount_eq_zero_of_sub_one_pow_eq_zero hu hgt
    · have hmem : c ∈ Finset.Icc 1 B := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have hdim := finrank_eq_sum_blockCount_of_pow_eq_zero hu
      have hker := finrank_ker_eq_sum_blockCount_of_pow_eq_zero hu hB
      have hdiff : ∑ d ∈ Finset.Icc 1 B, (B - d) * blockCount u d = 0 := by
        have hadd : ∑ d ∈ Finset.Icc 1 B, (B - d) * blockCount u d +
            ∑ d ∈ Finset.Icc 1 B, d * blockCount u d =
            B * ∑ d ∈ Finset.Icc 1 B, blockCount u d := by
          rw [← Finset.sum_add_distrib, Finset.mul_sum]
          refine Finset.sum_congr rfl fun d hd ↦ ?_
          have hdB : d ≤ B := (Finset.mem_Icc.mp hd).2
          have : (B - d) * blockCount u d + d * blockCount u d = (B - d + d) * blockCount u d := by
            ring
          rw [this, Nat.sub_add_cancel hdB]
        rw [hdim, hker] at hle
        omega
      have hterm := (Finset.sum_eq_zero_iff.mp hdiff) c hmem
      have hBc : 0 < B - c := by omega
      exact (mul_eq_zero.mp hterm).resolve_left hBc.ne'

private theorem blockCount_eq_zero_of_mul_rank_pred_ge {u : Module.End K V} {B : ℕ}
    (hu : (u - 1) ^ B = 0) (hB : 1 ≤ B)
    (hge : finrank K V ≤ B * rankSeq u (B - 1)) (c : ℕ) (hc : c ≠ B) :
    blockCount u c = 0 := by
  by_cases hc0 : c = 0
  · subst hc0; simp [blockCount]
  · by_cases hgt : B < c
    · exact blockCount_eq_zero_of_sub_one_pow_eq_zero hu hgt
    · have hdim := finrank_eq_sum_blockCount_of_pow_eq_zero hu
      have htop : rankSeq u (B - 1) = blockCount u B := by
        rw [rankSeq_eq_sum_blockCount_of_pow_eq_zero hu (B - 1) (Nat.sub_le B 1),
          Nat.sub_add_cancel hB, Finset.Icc_self, Finset.sum_singleton]
        have : B - (B - 1) = 1 := by omega
        rw [this, one_mul]
      have hBmem : B ∈ Finset.Icc 1 B := Finset.mem_Icc.mpr ⟨hB, le_rfl⟩
      rw [← Finset.add_sum_erase _ _ hBmem] at hdim
      rw [htop] at hge
      have hrest : ∑ d ∈ (Finset.Icc 1 B).erase B, d * blockCount u d = 0 := by omega
      have hterm := (Finset.sum_eq_zero_iff.mp hrest) c
        (Finset.mem_erase.mpr ⟨hc, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩)
      exact (mul_eq_zero.mp hterm).resolve_left hc0

private theorem finrank_ker_free_eq {u : Module.End K V} {B : ℕ}
    (hu : (u - 1) ^ B = 0) (hB : 1 ≤ B) (hfree : ∀ c, c ≠ B → blockCount u c = 0) :
    B * finrank K (LinearMap.ker (u - 1)) = finrank K V ∧
      LinearMap.ker (u - 1) = LinearMap.range ((u - 1) ^ (B - 1)) ∧
      B * rankSeq u (B - 1) = finrank K V := by
  have hdim := finrank_eq_sum_blockCount_of_pow_eq_zero hu
  have hker := finrank_ker_eq_sum_blockCount_of_pow_eq_zero hu hB
  have hBmem : B ∈ Finset.Icc 1 B := Finset.mem_Icc.mpr ⟨hB, le_rfl⟩
  rw [Finset.sum_eq_single B (fun d _ hd ↦ by rw [hfree d hd, mul_zero])
    (fun h ↦ absurd hBmem h)] at hdim
  rw [Finset.sum_eq_single B (fun d _ hd ↦ hfree d hd) (fun h ↦ absurd hBmem h)] at hker
  have htop : rankSeq u (B - 1) = blockCount u B := by
    rw [rankSeq_eq_sum_blockCount_of_pow_eq_zero hu (B - 1) (Nat.sub_le B 1),
      Nat.sub_add_cancel hB, Finset.Icc_self, Finset.sum_singleton]
    have : B - (B - 1) = 1 := by omega
    rw [this, one_mul]
  have hle : LinearMap.range ((u - 1) ^ (B - 1)) ≤ LinearMap.ker (u - 1) := by
    rintro _ ⟨x, rfl⟩
    rw [LinearMap.mem_ker, ← Module.End.mul_apply, ← pow_succ', Nat.sub_add_cancel hB, hu,
      LinearMap.zero_apply]
  have hfin : finrank K (LinearMap.range ((u - 1) ^ (B - 1))) =
      finrank K (LinearMap.ker (u - 1)) := by
    change rankSeq u (B - 1) = _; rw [htop, hker]
  exact ⟨by rw [hker, hdim], (Submodule.eq_of_le_of_finrank_eq hle hfin).symm, by rw [htop, hdim]⟩

/-- Subadditivity of `dim ker N` across an `N`-invariant subspace `W ≤ V`. -/
private theorem finrank_ker_le_add_quot (N : Module.End K V) (W : Submodule K V)
    (hW : ∀ w ∈ W, N w ∈ W) :
    let NW : Module.End K W := LinearMap.restrict N hW
    let NQ : Module.End K (V ⧸ W) :=
      Submodule.mapQ W W N (fun x hx ↦ by simpa using hW x hx)
    finrank K (LinearMap.ker N) ≤
      finrank K (LinearMap.ker NW) + finrank K (LinearMap.ker NQ) := by
  intro NW NQ
  let φ : LinearMap.ker N →ₗ[K] LinearMap.ker NQ :=
    LinearMap.codRestrict (LinearMap.ker NQ) (W.mkQ.comp (LinearMap.ker N).subtype) fun x ↦ by
      rw [LinearMap.mem_ker]
      change Submodule.mapQ W W N _ (Submodule.Quotient.mk x.1) = 0
      rw [Submodule.mapQ_apply, LinearMap.mem_ker.mp x.2]
      exact Submodule.Quotient.mk_zero W
  have hker_le : finrank K (LinearMap.ker φ) ≤ finrank K (LinearMap.ker NW) := by
    let ψ : LinearMap.ker φ →ₗ[K] LinearMap.ker NW :=
      { toFun := fun x ↦
          ⟨⟨x.1.1, by
            have hx : W.mkQ x.1.1 = 0 := congrArg Subtype.val (LinearMap.mem_ker.mp x.2)
            exact (Submodule.Quotient.mk_eq_zero W).mp hx⟩,
           Subtype.ext (LinearMap.mem_ker.mp x.1.2)⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    have hψ_inj : Function.Injective ψ := by
      intro x y hEq
      apply Subtype.ext; apply Subtype.ext
      exact congrArg (fun z : LinearMap.ker NW ↦ z.1.1) hEq
    exact LinearMap.finrank_le_finrank_of_injective hψ_inj
  have hrn := LinearMap.finrank_range_add_finrank_ker φ
  have hrg : finrank K (LinearMap.range φ) ≤ finrank K (LinearMap.ker NQ) :=
    Submodule.finrank_le (LinearMap.range φ)
  omega

/-- Over `K[C_B]`, the quotient of a free module `V` by a free submodule `W` is free. -/
private theorem free_quotient_of_free_sub (u : Module.End K V) {B : ℕ} (hB : 1 ≤ B)
    (hu : (u - 1) ^ B = 0) (W : Submodule K V) (hW : ∀ w ∈ W, u w ∈ W)
    (hfreeV : ∀ c, c ≠ B → blockCount u c = 0)
    (hfreeW : ∀ c, c ≠ B → blockCount (LinearMap.restrict u hW) c = 0) :
    let uQ : Module.End K (V ⧸ W) :=
      Submodule.mapQ W W u (fun x hx ↦ by simpa using hW x hx)
    (∀ c, c ≠ B → blockCount uQ c = 0) ∧
      B * finrank K (LinearMap.ker (uQ - 1)) = finrank K (V ⧸ W) := by
  intro uQ
  have hW_sub : ∀ w ∈ W, (u - 1) w ∈ W := fun w hw ↦
    Submodule.sub_mem W (hW w hw) hw
  have huW : (LinearMap.restrict u hW - 1) ^ B = 0 := by
    refine LinearMap.ext fun w ↦ Subtype.ext ?_
    have hiter : ∀ (k : ℕ) (x : W), (((LinearMap.restrict u hW - 1) ^ k) x).1 =
        (((u - 1) ^ k) x.1) := by
      intro k; induction k with
      | zero => intro x; rfl
      | succ k ih =>
        intro x
        rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, ← ih]
        rfl
    rw [hiter B w, hu, LinearMap.zero_apply]; rfl
  have hQ_pow : ∀ (k : ℕ) (x : V),
      ((uQ - 1) ^ k) (Submodule.Quotient.mk x) = Submodule.Quotient.mk (((u - 1) ^ k) x) := by
    intro k; induction k with
    | zero => intro x; rfl
    | succ k ih =>
      intro x
      rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, ih]
      change Submodule.mapQ W W u _ (Submodule.Quotient.mk _) - Submodule.Quotient.mk _ =
        Submodule.Quotient.mk (u _ - _)
      rw [Submodule.mapQ_apply, ← Submodule.Quotient.mk_sub]
      rfl
  have huQ : (uQ - 1) ^ B = 0 := by
    refine LinearMap.ext fun q ↦ ?_
    induction q using Submodule.Quotient.induction_on with
    | H x =>
      rw [hQ_pow B x, hu, LinearMap.zero_apply, LinearMap.zero_apply]
      exact Submodule.Quotient.mk_zero W
  obtain ⟨_, hkerV, hrgV⟩ := finrank_ker_free_eq hu hB hfreeV
  obtain ⟨_, hkerW, hrgW⟩ := finrank_ker_free_eq huW hB hfreeW
  -- Compute `rank ((uQ - 1) ^ (B - 1)) = rank ((u - 1) ^ (B - 1)) - rank ((uW - 1) ^ (B - 1))`.
  let ψ : LinearMap.range ((u - 1) ^ (B - 1)) →ₗ[K] (V ⧸ W) :=
    W.mkQ.comp (LinearMap.range ((u - 1) ^ (B - 1))).subtype
  have hrg_ψ : LinearMap.range ψ = LinearMap.range ((uQ - 1) ^ (B - 1)) := by
    ext q
    constructor
    · rintro ⟨⟨_, ⟨x, rfl⟩⟩, rfl⟩
      exact ⟨Submodule.Quotient.mk x, hQ_pow (B - 1) x⟩
    · rintro ⟨q₀, rfl⟩
      induction q₀ using Submodule.Quotient.induction_on with
      | H x => exact ⟨⟨((u - 1) ^ (B - 1)) x, ⟨x, rfl⟩⟩, (hQ_pow (B - 1) x).symm⟩
  have hker_ψ : finrank K (LinearMap.ker ψ) = rankSeq (LinearMap.restrict u hW) (B - 1) := by
    have hiter : ∀ (k : ℕ) (x : W), (((LinearMap.restrict u hW - 1) ^ k) x).1 =
        (((u - 1) ^ k) x.1) := by
      intro k; induction k with
      | zero => intro x; rfl
      | succ k ih =>
        intro x
        rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, ← ih]
        rfl
    let eKer : LinearMap.ker ψ ≃ₗ[K] LinearMap.range ((LinearMap.restrict u hW - 1) ^ (B - 1)) :=
      { toFun := fun x ↦
          have hxW : x.1.1 ∈ W := (Submodule.Quotient.mk_eq_zero W).mp (LinearMap.mem_ker.mp x.2)
          have hxker : (⟨x.1.1, hxW⟩ : W) ∈ LinearMap.ker (LinearMap.restrict u hW - 1) := by
            rw [LinearMap.mem_ker]
            apply Subtype.ext
            have h1 : x.1.1 ∈ LinearMap.ker (u - 1) := by rw [hkerV]; exact x.1.2
            exact LinearMap.mem_ker.mp h1
          ⟨⟨x.1.1, hxW⟩, by rw [← hkerW]; exact hxker⟩
        invFun := fun y ↦
          ⟨⟨y.1.1, by
            obtain ⟨w, hw⟩ := y.2
            exact ⟨w.1, by rw [← hiter (B - 1) w, hw]⟩⟩,
           by
            rw [LinearMap.mem_ker]
            exact (Submodule.Quotient.mk_eq_zero W).mpr y.1.2⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    exact eKer.finrank_eq
  have hrn := LinearMap.finrank_range_add_finrank_ker ψ
  rw [hrg_ψ, hker_ψ] at hrn
  have hdimQ : finrank K (V ⧸ W) + finrank K W = finrank K V :=
    Submodule.finrank_quotient_add_finrank W
  have hge : finrank K (V ⧸ W) ≤ B * rankSeq uQ (B - 1) := by
    have hmul := congrArg (B * ·) hrn
    rw [mul_add, hrgW] at hmul
    change finrank K (V ⧸ W) ≤ B * finrank K (LinearMap.range ((uQ - 1) ^ (B - 1)))
    have hrgV' : B * finrank K (LinearMap.range ((u - 1) ^ (B - 1))) = finrank K V := hrgV
    omega
  have hfreeQ := blockCount_eq_zero_of_mul_rank_pred_ge huQ hB hge
  exact ⟨hfreeQ, (finrank_ker_free_eq huQ hB hfreeQ).1⟩

end FreeCpHelpers

/-! ### 4. Theorem 2: `Ten_{C_p}^{C_{p²}}(J_2) ≡ J_{p² - p + 2} (mod I_p)` -/

section Theorem2

variable {K : Type*} [Field K]

/-- Cyclic shift permutation `i ↦ i + 1 (mod p)` on `Fin p`. -/
def cycPerm (p : ℕ) (hp : 0 < p) : Equiv.Perm (Fin p) where
  toFun i := ⟨(i.1 + 1) % p, Nat.mod_lt _ hp⟩
  invFun i := ⟨(i.1 + p - 1) % p, Nat.mod_lt _ hp⟩
  left_inv i := Fin.ext (by
    dsimp only
    by_cases h : i.1 + 1 = p
    · rw [h, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega)]; omega
    · have hlt : i.1 + 1 < p := by omega
      rw [Nat.mod_eq_of_lt hlt, show i.1 + 1 + p - 1 = i.1 + p by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt i.2])
  right_inv i := Fin.ext (by
    dsimp only
    by_cases h0 : i.1 = 0
    · rw [h0, zero_add, Nat.mod_eq_of_lt (by omega : p - 1 < p), Nat.sub_add_cancel hp,
        Nat.mod_self]
    · have h1 : i.1 + p - 1 = (i.1 - 1) + p := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : i.1 - 1 < p),
        Nat.sub_add_cancel (by omega : 1 ≤ i.1), Nat.mod_eq_of_lt i.2])

theorem cycPerm_pow (p : ℕ) (hp : 0 < p) (k : ℕ) (i : Fin p) :
    ((cycPerm p hp ^ k) i).1 = (i.1 + k) % p := by
  induction k with
  | zero => simp [Nat.mod_eq_of_lt i.2]
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply]
    change (((cycPerm p hp ^ k) i).1 + 1) % p = _
    rw [ih, Nat.mod_add_mod, add_assoc]

theorem cycPerm_pow_self (p : ℕ) (hp : 0 < p) : cycPerm p hp ^ p = 1 := by
  ext i
  rw [cycPerm_pow, Nat.add_mod_right, Nat.mod_eq_of_lt i.2]
  rfl

/-- Cyclic shift algebra automorphism `σ : y_i ↦ y_{i + 1}` on `BoolAlg K p`. -/
def boolShift (K : Type*) [Field K] (p : ℕ) [Fact p.Prime] : Module.End K (BoolAlg K p) where
  toFun f U := f (U.map (cycPerm p (Fact.out : p.Prime).pos).symm.toEmbedding)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem boolShift_mon (p : ℕ) [Fact p.Prime] (S : Finset (Fin p)) :
    boolShift K p (boolMon K S) =
      boolMon K (S.map (cycPerm p (Fact.out : p.Prime).pos).toEmbedding) := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  funext U
  simp only [boolShift, LinearMap.coe_mk, AddHom.coe_mk, boolMon, Pi.single_apply]
  have hiff : U.map (cycPerm p hp).symm.toEmbedding = S ↔ U = S.map (cycPerm p hp).toEmbedding := by
    constructor
    · intro h; rw [← h]; ext x; simp
    · intro h; rw [h]; ext x; simp
  simp [hiff]

theorem boolShift_mul (p : ℕ) [Fact p.Prime] (f g : BoolAlg K p) :
    boolShift K p (boolMul f g) = boolMul (boolShift K p f) (boolShift K p g) := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  let σ := cycPerm p hp
  funext U
  change ∑ S ∈ (U.map σ.symm.toEmbedding).powerset, f S * g (U.map σ.symm.toEmbedding \ S) =
    ∑ T ∈ U.powerset, f (T.map σ.symm.toEmbedding) * g ((U \ T).map σ.symm.toEmbedding)
  symm
  refine Finset.sum_bij (fun T _ ↦ T.map σ.symm.toEmbedding) ?_ ?_ ?_ ?_
  · intro T hT
    rw [Finset.mem_powerset] at hT ⊢
    exact Finset.map_subset_map.mpr hT
  · intro T₁ _ T₂ _ hEq
    ext x
    have := Finset.ext_iff.mp hEq (σ.symm x)
    simpa using this
  · intro S hS
    rw [Finset.mem_powerset] at hS
    refine ⟨S.map σ.toEmbedding, ?_, ?_⟩
    · rw [Finset.mem_powerset]
      intro x hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hx
      obtain ⟨z, hz, hzEq⟩ := Finset.mem_map.mp (hS hy)
      have : z = σ y := by have := congrArg σ hzEq; simpa using this
      simpa only [Equiv.coe_toEmbedding, ← this] using hz
    · ext x; simp
  · intro T _
    congr 2
    ext y
    simp only [Finset.mem_sdiff, Finset.mem_map, Equiv.coe_toEmbedding]
    constructor
    · rintro ⟨x, ⟨hxU, hxT⟩, rfl⟩
      exact ⟨⟨x, hxU, rfl⟩, fun ⟨z, hzT, hzEq⟩ ↦ hxT ((σ.symm.injective hzEq) ▸ hzT)⟩
    · rintro ⟨⟨x, hxU, rfl⟩, hxT⟩
      exact ⟨x, ⟨hxU, fun h ↦ hxT ⟨x, h, rfl⟩⟩, rfl⟩

theorem boolShift_pow (p : ℕ) [Fact p.Prime] (k : ℕ) (f : BoolAlg K p) (U : Finset (Fin p)) :
    (boolShift K p ^ k) f U =
      f (U.map ((cycPerm p (Fact.out : p.Prime).pos ^ k).symm).toEmbedding) := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  induction k generalizing f U with
  | zero =>
    simp only [pow_zero, Module.End.one_apply]
    congr 1; ext x; simp
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply]
    change (boolShift K p ^ k) f (U.map (cycPerm p hp).symm.toEmbedding) = _
    rw [ih]
    congr 1; ext x
    simp only [Finset.mem_map, Equiv.coe_toEmbedding, pow_succ']
    constructor
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩; exact ⟨z, hz, rfl⟩
    · rintro ⟨z, hz, rfl⟩; exact ⟨(cycPerm p hp).symm z, ⟨z, hz, rfl⟩, rfl⟩

theorem boolShift_pow_p (p : ℕ) [Fact p.Prime] : boolShift K p ^ p = 1 := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  refine LinearMap.ext fun f ↦ funext fun U ↦ ?_
  rw [boolShift_pow, cycPerm_pow_self p hp]
  simp only [Module.End.one_apply]
  congr 1; ext x; simp

theorem boolShift_elemSym (p : ℕ) [Fact p.Prime] (k : ℕ) :
    boolShift K p (elemSym K p k) = elemSym K p k := by
  funext U
  simp [boolShift, elemSym]

theorem boolShift_comm_elemSym (p : ℕ) [Fact p.Prime] (k : ℕ) :
    Commute (boolShift K p) (boolMulLin (elemSym K p k)) := by
  refine LinearMap.ext fun f ↦ ?_
  change boolShift K p (boolMul (elemSym K p k) f) =
    boolMul (elemSym K p k) (boolShift K p f)
  rw [boolShift_mul, boolShift_elemSym]

theorem boolShift_preserves_homog (p : ℕ) [Fact p.Prime] (d : ℕ)
    (f : BoolAlg K p) (hf : f ∈ boolHomog K p d) :
    boolShift K p f ∈ boolHomog K p d := fun U hU ↦ by
  apply hf
  simpa using hU

/-- The tensor-induction operator `u(f) = (1 + y_0) * σ(f)` modeling `Ten_{C_p}^{C_{p²}}(J_2)`
on `BoolAlg K p` (`results/half-spin-oddp-adams-extend-r2.md` §3, `3bb4c16`). -/
def tenJ2Op (K : Type*) [Field K] (p : ℕ) [Fact p.Prime] : Module.End K (BoolAlg K p) :=
  boolMulLin (boolOne K p + boolMon K ({⟨0, (Fact.out : p.Prime).pos⟩} : Finset (Fin p))) *
    boolShift K p

theorem tenJ2Op_pow_le (p : ℕ) [Fact p.Prime] :
    ∀ (k : ℕ), k ≤ p →
      tenJ2Op K p ^ k =
        boolMulLin (fun S : Finset (Fin p) ↦ if ∀ i ∈ S, i.1 < k then 1 else 0) *
          (boolShift K p ^ k) := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  let y0 : BoolAlg K p := boolMon K ({⟨0, hp⟩} : Finset (Fin p))
  intro k hk
  induction k with
  | zero =>
    have h0 : (fun S : Finset (Fin p) ↦ if ∀ i ∈ S, i.1 < 0 then (1 : K) else 0) =
        boolOne K p := by
      funext S
      simp only [boolOne, boolMon, Pi.single_apply, Nat.not_lt_zero, imp_false]
      by_cases hS : S = ∅
      · subst hS; simp
      · obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hS
        have hnot : ¬ (∀ j ∈ S, j ∉ S) := fun h ↦ h i hi hi
        simp [hS, show ¬ ∀ j ∈ S, False from fun h ↦ h i hi]
    rw [pow_zero, pow_zero, h0, boolMulLin_one, mul_one]
  | succ k ih =>
    let Pk : BoolAlg K p := fun S ↦ if ∀ i ∈ S, i.1 < k then 1 else 0
    let Pk1 : BoolAlg K p := fun S ↦ if ∀ i ∈ S, i.1 < k + 1 then 1 else 0
    rw [pow_succ', ih (by omega), pow_succ']
    refine LinearMap.ext fun f ↦ ?_
    change boolMul (boolOne K p + y0) (boolShift K p (boolMul Pk ((boolShift K p ^ k) f))) =
      boolMul Pk1 (boolShift K p ((boolShift K p ^ k) f))
    rw [boolShift_mul, ← boolMul_assoc]
    congr 1
    -- Prove `boolMul (1 + y_0) (boolShift Pk) = Pk1`.
    funext U
    rw [add_boolMul, Pi.add_apply, one_boolMul]
    have hσP : ∀ T : Finset (Fin p),
        boolShift K p Pk T =
          if (⟨0, hp⟩ : Fin p) ∉ T ∧ ∀ j ∈ T, j.1 < k + 1 then 1 else 0 := fun T ↦ by
      change (if ∀ i ∈ T.map (cycPerm p hp).symm.toEmbedding, i.1 < k then 1 else 0) = _
      have hiff : (∀ i ∈ T.map (cycPerm p hp).symm.toEmbedding, i.1 < k) ↔
          ((⟨0, hp⟩ : Fin p) ∉ T ∧ ∀ j ∈ T, j.1 < k + 1) := by
        simp only [Finset.mem_map, Equiv.coe_toEmbedding, forall_exists_index, and_imp,
          forall_apply_eq_imp_iff₂]
        constructor
        · intro h
          refine ⟨fun h0 ↦ ?_, fun j hj ↦ ?_⟩
          · have hlt := h ⟨0, hp⟩ h0
            change (0 + p - 1) % p < k at hlt
            rw [zero_add, Nat.mod_eq_of_lt (by omega)] at hlt
            omega
          · have hlt := h j hj
            change (j.1 + p - 1) % p < k at hlt
            by_cases hj0 : j.1 = 0
            · omega
            · have h1 : j.1 + p - 1 = (j.1 - 1) + p := by omega
              rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hlt
              omega
        · rintro ⟨h0, h⟩ j hj
          have hjne : j.1 ≠ 0 := fun h' ↦ h0 (by
            have hjeq : j = ⟨0, hp⟩ := Fin.ext h'
            rwa [← hjeq])
          have hlt := h j hj
          change (j.1 + p - 1) % p < k
          have h1 : j.1 + p - 1 = (j.1 - 1) + p := by omega
          rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          omega
      simp only [hiff]
    have hy0_mul : boolMul y0 (boolShift K p Pk) U =
        if (⟨0, hp⟩ : Fin p) ∈ U then boolShift K p Pk (U.erase ⟨0, hp⟩) else 0 := by
      simp only [boolMul, y0, boolMon]
      by_cases h0 : (⟨0, hp⟩ : Fin p) ∈ U
      · simp only [h0, ↓reduceIte]
        rw [Finset.sum_eq_single ({⟨0, hp⟩} : Finset (Fin p))]
        · rw [Pi.single_eq_same, one_mul, Finset.sdiff_singleton_eq_erase]
        · intro S _ hS; rw [Pi.single_eq_of_ne hS, zero_mul]
        · intro h
          exact absurd (Finset.mem_powerset.mpr (Finset.singleton_subset_iff.mpr h0)) h
      · simp only [h0, ↓reduceIte]
        refine Finset.sum_eq_zero fun S hS ↦ ?_
        have hne : S ≠ {⟨0, hp⟩} := fun heq ↦
          h0 (Finset.singleton_subset_iff.mp (heq ▸ Finset.mem_powerset.mp hS))
        rw [Pi.single_eq_of_ne hne, zero_mul]
    rw [hy0_mul, hσP U]
    by_cases h0 : (⟨0, hp⟩ : Fin p) ∈ U
    · simp only [h0, not_true_eq_false, false_and, ↓reduceIte, zero_add]
      rw [hσP (U.erase ⟨0, hp⟩)]
      simp only [Finset.notMem_erase, not_false_eq_true, true_and, Pk1]
      have hiff : (∀ j ∈ U.erase ⟨0, hp⟩, j.1 < k + 1) ↔ (∀ j ∈ U, j.1 < k + 1) := by
        constructor
        · intro h j hj
          by_cases hj0 : j = ⟨0, hp⟩
          · subst hj0; dsimp; omega
          · exact h j (Finset.mem_erase.mpr ⟨hj0, hj⟩)
        · intro h j hj; exact h j (Finset.mem_of_mem_erase hj)
      simp only [hiff]
    · simp only [h0, not_false_eq_true, true_and, ↓reduceIte, add_zero, Pk1]

/-- `tenJ2Op ^ p` is multiplication by `∏_i (1 + y_i) = ∑_S y_S`. -/
theorem tenJ2Op_pow_p (p : ℕ) [Fact p.Prime] :
    tenJ2Op K p ^ p = boolMulLin (fun _ : Finset (Fin p) ↦ (1 : K)) := by
  have h := tenJ2Op_pow_le (K := K) p p le_rfl
  rw [boolShift_pow_p, mul_one] at h
  rw [h]
  congr 1; funext S; simp [Fin.is_lt]

/-- `Δ = tenJ2Op ^ p - 1` is multiplication by `c - 1 = ∑_{S ≠ ∅} y_S`. -/
theorem tenJ2Op_delta_eq (p : ℕ) [Fact p.Prime] :
    tenJ2Op K p ^ p - 1 = boolMulLin (fun S : Finset (Fin p) ↦ if S = ∅ then 0 else 1) := by
  rw [tenJ2Op_pow_p, ← boolMulLin_one]
  refine LinearMap.ext fun f ↦ funext fun U ↦ ?_
  change boolMul (fun _ ↦ (1 : K)) f U - boolMul (boolOne K p) f U =
    boolMul (fun S ↦ if S = ∅ then 0 else 1) f U
  simp only [boolMul, boolOne, boolMon, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  by_cases hS : S = ∅
  · subst hS; simp
  · rw [Pi.single_eq_of_ne hS]; simp [hS]

/-- Step 1 of Theorem 2 (`results/half-spin-oddp-adams-extend-r2.md` §3):
`range (Δ ^ a) = range (boolMulLin e_a)` for `0 ≤ a ≤ p - 1`, and `Δ ^ p = 0`. -/
theorem tenJ2Op_delta_pow_range (p : ℕ) [Fact p.Prime] [CharP K p] :
    (∀ a ≤ p - 1,
      LinearMap.range ((tenJ2Op K p ^ p - 1) ^ a) = LinearMap.range (boolMulLin (elemSym K p a))) ∧
    (tenJ2Op K p ^ p - 1) ^ p = 0 := by
  have hp : p.Prime := Fact.out
  let c1 : BoolAlg K p := fun S ↦ if S = ∅ then 0 else 1
  let e1 : BoolAlg K p := elemSym K p 1
  let ep : BoolAlg K p := elemSym K p p
  let w : BoolAlg K p := fun S ↦ if S.card ≤ p - 2 then ((S.card + 1 : ℕ) : K)⁻¹ else 0
  have hΔ : tenJ2Op K p ^ p - 1 = boolMulLin c1 := tenJ2Op_delta_eq p
  have hc1_eq : c1 = boolMul e1 w + ep := by
    funext U
    simp only [c1, e1, ep, elemSym, Pi.add_apply, boolMul]
    have h1 : ∀ S ∈ U.powerset,
        (if S.card = 1 then (1 : K) else 0) * w (U \ S) =
          if S.card = 1 then w (U \ S) else 0 := fun S _ ↦ by
      by_cases h : S.card = 1 <;> simp [h]
    rw [Finset.sum_congr rfl h1, ← Finset.sum_filter]
    have hsum_eq : ∑ S ∈ U.powerset.filter (fun S ↦ S.card = 1), w (U \ S) =
        ∑ a ∈ U, w (U.erase a) := by
      symm
      refine Finset.sum_bij (fun a _ ↦ ({a} : Finset (Fin p))) ?_ ?_ ?_ ?_
      · intro a ha
        rw [Finset.mem_filter, Finset.mem_powerset, Finset.singleton_subset_iff]
        exact ⟨ha, Finset.card_singleton a⟩
      · intro a₁ _ a₂ _ h; exact Finset.singleton_injective h
      · intro S hS
        rw [Finset.mem_filter, Finset.mem_powerset] at hS
        obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hS.2
        exact ⟨a, Finset.singleton_subset_iff.mp hS.1, rfl⟩
      · intro a _; rw [Finset.sdiff_singleton_eq_erase]
    rw [hsum_eq]
    by_cases hU0 : U = ∅
    · subst hU0; simp [hp.ne_zero.symm]
    · have hU_pos : 1 ≤ U.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hU0)
      have hU_le : U.card ≤ p := by simpa using Finset.card_le_univ U
      by_cases hUp : U.card = p
      · simp only [hU0, hUp, ↓reduceIte]
        have hzero : ∑ a ∈ U, w (U.erase a) = 0 := by
          refine Finset.sum_eq_zero fun a ha ↦ ?_
          have hcard : (U.erase a).card = p - 1 := by rw [Finset.card_erase_of_mem ha, hUp]
          have hnot : ¬ (U.erase a).card ≤ p - 2 := by have := hp.two_le; omega
          simp [w, hnot]
        rw [hzero, zero_add]
      · simp only [hU0, hUp, ↓reduceIte, add_zero]
        have hterm : ∀ a ∈ U, w (U.erase a) = ((U.card : ℕ) : K)⁻¹ := fun a ha ↦ by
          have hcard : (U.erase a).card = U.card - 1 := Finset.card_erase_of_mem ha
          have hle2 : (U.erase a).card ≤ p - 2 := by omega
          dsimp only [w]
          simp only [hle2, ↓reduceIte]
          rw [hcard, Nat.sub_add_cancel hU_pos]
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
        have hne : ((U.card : ℕ) : K) ≠ 0 := by
          intro h0
          have hdvd : p ∣ U.card := (CharP.cast_eq_zero_iff K p U.card).mp h0
          exact absurd (Nat.le_of_dvd hU_pos hdvd) (by omega)
        exact (mul_inv_cancel₀ hne).symm
  -- `boolMulLin w` is invertible since `w = 1 + nilp` with `nilp` strictly raising degree.
  have hw_bij : Function.Bijective (boolMulLin w) := by
    let nilp : BoolAlg K p := w - boolOne K p
    have hnilp_deg : ∀ S : Finset (Fin p), S.card = 0 → nilp S = 0 := fun S hS ↦ by
      have hS0 : S = ∅ := Finset.card_eq_zero.mp hS
      subst hS0
      simp [nilp, w, boolOne, boolMon]
    have hnilp_pow : ∀ (k : ℕ) (f : BoolAlg K p) (U : Finset (Fin p)),
        U.card < k → (boolMulLin nilp ^ k) f U = 0 := by
      intro k
      induction k with
      | zero => intro _ _ h; omega
      | succ k ih =>
        intro f U hU
        rw [pow_succ', Module.End.mul_apply]
        refine Finset.sum_eq_zero fun S hS ↦ ?_
        by_cases hS0 : S.card = 0
        · rw [hnilp_deg S hS0, zero_mul]
        · have hsub : S ⊆ U := Finset.mem_powerset.mp hS
          have hlt : (U \ S).card < k := by
            rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub]
            have hle : S.card ≤ U.card := Finset.card_le_card hsub
            omega
          rw [ih f (U \ S) hlt, mul_zero]
    have hnilp_zero : boolMulLin nilp ^ (p + 1) = 0 := by
      refine LinearMap.ext fun f ↦ funext fun U ↦ hnilp_pow (p + 1) f U ?_
      have : U.card ≤ p := by simpa using Finset.card_le_univ U
      omega
    have hw_eq : boolMulLin w = 1 + boolMulLin nilp := by
      refine LinearMap.ext fun f ↦ ?_
      change boolMul w f = f + boolMul (w - boolOne K p) f
      have : w = boolOne K p + (w - boolOne K p) := by abel
      conv_lhs => rw [this]
      rw [add_boolMul, one_boolMul]
    have hinj : Function.Injective (boolMulLin w) := by
      rw [injective_iff_map_eq_zero]
      intro f hf
      have hstep : ∀ k : ℕ, (boolMulLin nilp ^ k) f = (-1 : K) ^ k • f := by
        intro k; induction k with
        | zero => simp
        | succ k ih =>
          rw [pow_succ', Module.End.mul_apply, ih, map_smul]
          have hnf : boolMulLin nilp f = -f := by
            rw [hw_eq, LinearMap.add_apply, Module.End.one_apply] at hf
            exact eq_neg_of_add_eq_zero_right hf
          rw [hnf, pow_succ', smul_neg, neg_one_mul, neg_smul]
      have h0 := hstep (p + 1)
      rw [hnilp_zero, LinearMap.zero_apply] at h0
      have hne : ((-1 : K) ^ (p + 1)) ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
      exact (smul_eq_zero.mp h0.symm).resolve_left hne
    exact ⟨hinj, (LinearMap.injective_iff_surjective (f := boolMulLin w)).mp hinj⟩
  have he1_ep : boolMul e1 ep = 0 := by
    funext U
    refine Finset.sum_eq_zero fun S hS ↦ ?_
    have hsub : S ⊆ U := Finset.mem_powerset.mp hS
    have hU : U.card ≤ p := by simpa using Finset.card_le_univ U
    by_cases h1 : S.card = 1
    · have hne : (U \ S).card ≠ p := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, h1]; have := hp.pos; omega
      simp [ep, elemSym, hne]
    · simp [e1, elemSym, h1]
  have hep_ep : boolMul ep ep = 0 := by
    funext U
    refine Finset.sum_eq_zero fun S hS ↦ ?_
    have hsub : S ⊆ U := Finset.mem_powerset.mp hS
    have hU : U.card ≤ p := by simpa using Finset.card_le_univ U
    by_cases hpS : S.card = p
    · have hne : (U \ S).card ≠ p := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, hpS]; have := hp.pos; omega
      simp [ep, elemSym, hne]
    · simp [ep, elemSym, hpS]
  have hΔ_eq : boolMulLin c1 = boolMulLin e1 * boolMulLin w + boolMulLin ep := by
    refine LinearMap.ext fun f ↦ ?_
    change boolMul c1 f = boolMul e1 (boolMul w f) + boolMul ep f
    rw [hc1_eq, add_boolMul, boolMul_assoc]
  have hΔ_pow_ge2 : ∀ a : ℕ, 2 ≤ a →
      boolMulLin c1 ^ a = boolMulLin e1 ^ a * boolMulLin w ^ a := by
    have hmul0 : boolMulLin (0 : BoolAlg K p) = 0 := LinearMap.ext fun f ↦ zero_boolMul f
    have hkill_ew_ep : (boolMulLin e1 * boolMulLin w) * boolMulLin ep = 0 := by
      rw [mul_assoc, boolMulLin_mul, boolMul_comm w ep, ← boolMulLin_mul, ← mul_assoc,
        boolMulLin_mul, he1_ep, hmul0, zero_mul]
    have h2 : boolMulLin c1 ^ 2 = (boolMulLin e1 * boolMulLin w) ^ 2 := by
      rw [sq, sq, hΔ_eq, add_mul, mul_add, mul_add]
      have hkill2 : boolMulLin ep * (boolMulLin e1 * boolMulLin w) = 0 := by
        rw [← mul_assoc, boolMulLin_mul, boolMul_comm ep e1, he1_ep, hmul0, zero_mul]
      have hkill3 : boolMulLin ep * boolMulLin ep = 0 := by
        rw [boolMulLin_mul, hep_ep, hmul0]
      rw [hkill_ew_ep, hkill2, hkill3, add_zero, add_zero, add_zero]
    intro a ha
    have hcomm_ew : Commute (boolMulLin e1) (boolMulLin w) := boolMulLin_comm e1 w
    have hstep : ∀ k : ℕ, boolMulLin c1 ^ (k + 2) = (boolMulLin e1 * boolMulLin w) ^ (k + 2) := by
      intro k; induction k with
      | zero => exact h2
      | succ k ih =>
        have hexp : k + 1 + 2 = (k + 2) + 1 := by omega
        rw [hexp, pow_succ (boolMulLin c1), pow_succ (boolMulLin e1 * boolMulLin w), ih, hΔ_eq,
          mul_add]
        have hkill : (boolMulLin e1 * boolMulLin w) ^ (k + 2) * boolMulLin ep = 0 := by
          rw [pow_succ, mul_assoc, hkill_ew_ep, mul_zero]
        rw [hkill, add_zero]
    have hrew := hstep (a - 2)
    rw [Nat.sub_add_cancel ha, hcomm_ew.mul_pow] at hrew
    exact hrew
  have hw_pow_surj : ∀ a : ℕ, Function.Surjective (boolMulLin w ^ a) := fun a ↦ by
    induction a with
    | zero => exact Function.surjective_id
    | succ a ih => rw [pow_succ']; exact hw_bij.2.comp ih
  refine ⟨fun a ha ↦ ?_, ?_⟩
  · rw [hΔ]
    by_cases ha0 : a = 0
    · subst ha0
      have h0 : elemSym K p 0 = boolOne K p := by
        funext S; simp [elemSym, boolOne, boolMon, Pi.single_apply, Finset.card_eq_zero]
      rw [pow_zero, h0, boolMulLin_one]
    · by_cases ha1 : a = 1
      · subst ha1
        rw [pow_one]
        let u₀ : BoolAlg K p := boolMon K (Finset.univ.erase ⟨0, hp.pos⟩)
        have he1_u0 : boolMul e1 u₀ = ep := by
          funext U
          simp only [boolMul, e1, ep, u₀, elemSym, boolMon]
          by_cases hU : U = Finset.univ
          · subst hU
            have hcard : (Finset.univ : Finset (Fin p)).card = p := by simp
            simp only [hcard, ↓reduceIte]
            rw [Finset.sum_eq_single ({⟨0, hp.pos⟩} : Finset (Fin p))]
            · simp [Finset.sdiff_singleton_eq_erase]
            · intro S _ hS
              by_cases h1 : S.card = 1
              · obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp h1
                have hx0 : x ≠ ⟨0, hp.pos⟩ := fun h ↦ hS (by rw [h])
                have hne : Finset.univ \ {x} ≠ Finset.univ.erase ⟨0, hp.pos⟩ := by
                  intro heq
                  have hmem : (⟨0, hp.pos⟩ : Fin p) ∈ Finset.univ \ {x} :=
                    Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, Finset.notMem_singleton.mpr hx0.symm⟩
                  rw [heq] at hmem
                  exact Finset.notMem_erase _ _ hmem
                rw [Pi.single_eq_of_ne hne, mul_zero]
              · simp [h1]
            · intro h; exact absurd (Finset.mem_powerset.mpr (Finset.subset_univ _)) h
          · have hcard : U.card ≠ p := fun hc ↦ hU (Finset.eq_univ_of_card U (by simpa using hc))
            simp only [hcard, ↓reduceIte]
            refine Finset.sum_eq_zero fun S hS ↦ ?_
            by_cases h1 : S.card = 1
            · have hne : U \ S ≠ Finset.univ.erase ⟨0, hp.pos⟩ := by
                intro heq
                have hle : (U \ S).card ≤ U.card - 1 := by
                  rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.mem_powerset.mp hS), h1]
                have h2 : (Finset.univ.erase (⟨0, hp.pos⟩ : Fin p)).card = p - 1 := by simp
                have hUle : U.card ≤ p := by simpa using Finset.card_le_univ U
                rw [heq, h2] at hle; omega
              rw [Pi.single_eq_of_ne hne, mul_zero]
            · simp [h1]
        -- Clean direct computation of `boolMul c1 u₀ = ep` (valid for all primes `p`!):
        have hc1_u0' : boolMul c1 u₀ = ep := by
          funext U
          simp only [boolMul, c1, ep, u₀, elemSym, boolMon]
          by_cases hU : U = Finset.univ
          · subst hU
            have hcard : (Finset.univ : Finset (Fin p)).card = p := by simp
            simp only [hcard, ↓reduceIte]
            rw [Finset.sum_eq_single ({⟨0, hp.pos⟩} : Finset (Fin p))]
            · simp [Finset.sdiff_singleton_eq_erase]
            · intro S _ hS
              have hne : Finset.univ \ S ≠ Finset.univ.erase ⟨0, hp.pos⟩ := by
                intro heq
                apply hS
                have h1 : Finset.univ \ (Finset.univ \ S) = S :=
                  Finset.sdiff_sdiff_eq_self (Finset.subset_univ S)
                rw [heq] at h1
                rw [← h1]
                ext x; simp
              rw [Pi.single_eq_of_ne hne, mul_zero]
            · intro h; exact absurd (Finset.mem_powerset.mpr (Finset.subset_univ _)) h
          · have hcard : U.card ≠ p := fun hc ↦ hU (Finset.eq_univ_of_card U (by simpa using hc))
            simp only [hcard, ↓reduceIte]
            refine Finset.sum_eq_zero fun S hS ↦ ?_
            by_cases hS0 : S = ∅
            · subst hS0; simp
            · have hne : U \ S ≠ Finset.univ.erase ⟨0, hp.pos⟩ := by
                intro heq
                have hSpos : 1 ≤ S.card :=
                  Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hS0)
                have hle : (U \ S).card ≤ U.card - 1 := by
                  rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.mem_powerset.mp hS)]
                  omega
                have h2 : (Finset.univ.erase (⟨0, hp.pos⟩ : Fin p)).card = p - 1 := by simp
                have hUle : U.card ≤ p := by simpa using Finset.card_le_univ U
                rw [heq, h2] at hle; omega
              rw [Pi.single_eq_of_ne hne, mul_zero]
        apply le_antisymm
        · rintro _ ⟨f, rfl⟩
          have hep_f : boolMul ep f = f ∅ • ep := by
            funext U
            simp only [boolMul, ep, elemSym, Pi.smul_apply, smul_eq_mul]
            by_cases hU : U.card = p
            · simp only [hU, ↓reduceIte, mul_one]
              rw [Finset.sum_eq_single U]
              · simp [hU]
              · intro S hS hSU
                have hsub : S ⊆ U := Finset.mem_powerset.mp hS
                have hlt : S.card < p := by
                  have := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hSU⟩)
                  omega
                simp [hlt.ne]
              · intro h; exact absurd (Finset.mem_powerset.mpr Finset.Subset.rfl) h
            · simp only [hU, ↓reduceIte, mul_zero]
              refine Finset.sum_eq_zero fun S hS ↦ ?_
              have hle : S.card ≤ U.card := Finset.card_le_card (Finset.mem_powerset.mp hS)
              have hUle : U.card ≤ p := by simpa using Finset.card_le_univ U
              have hne : S.card ≠ p := by omega
              simp [hne]
          refine ⟨boolMul w f + f ∅ • u₀, ?_⟩
          change boolMul e1 (boolMul w f + f ∅ • u₀) = boolMul c1 f
          rw [hc1_eq, add_boolMul, boolMul_assoc, boolMul_add, boolMul_smul, he1_u0, hep_f]
        · rintro _ ⟨g, rfl⟩
          obtain ⟨f, hf⟩ := hw_bij.2 g
          have hep_f : boolMul ep f = f ∅ • ep := by
            funext U
            simp only [boolMul, ep, elemSym, Pi.smul_apply, smul_eq_mul]
            by_cases hU : U.card = p
            · simp only [hU, ↓reduceIte, mul_one]
              rw [Finset.sum_eq_single U]
              · simp [hU]
              · intro S hS hSU
                have hsub : S ⊆ U := Finset.mem_powerset.mp hS
                have hlt : S.card < p := by
                  have := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hSU⟩)
                  omega
                simp [hlt.ne]
              · intro h; exact absurd (Finset.mem_powerset.mpr Finset.Subset.rfl) h
            · simp only [hU, ↓reduceIte, mul_zero]
              refine Finset.sum_eq_zero fun S hS ↦ ?_
              have hle : S.card ≤ U.card := Finset.card_le_card (Finset.mem_powerset.mp hS)
              have hUle : U.card ≤ p := by simpa using Finset.card_le_univ U
              have hne : S.card ≠ p := by omega
              simp [hne]
          refine ⟨f - f ∅ • u₀, ?_⟩
          change boolMul c1 (f - f ∅ • u₀) = boolMul e1 g
          rw [show boolMul c1 (f - f ∅ • u₀) = boolMul c1 f - f ∅ • boolMul c1 u₀ from by
            change boolMulLin c1 (f - f ∅ • u₀) = boolMulLin c1 f - f ∅ • boolMulLin c1 u₀
            rw [map_sub, map_smul]]
          rw [hc1_u0', hc1_eq, add_boolMul, boolMul_assoc, hep_f, add_sub_cancel_right]
          exact congrArg (boolMul e1) hf
      · -- `2 ≤ a ≤ p - 1`: `c1 ^ a = e1 ^ a * w ^ a = a! • e_a * w ^ a`.
        have ha2 : 2 ≤ a := by omega
        rw [hΔ_pow_ge2 a ha2, boolMulLin_elemSym_one_pow]
        have hfac_ne : ((a.factorial : ℕ) : K) ≠ 0 := by
          intro h0
          have hdvd : p ∣ a.factorial := (CharP.cast_eq_zero_iff K p a.factorial).mp h0
          exact prime_not_dvd_factorial hp (by omega) hdvd
        apply le_antisymm
        · rintro _ ⟨f, rfl⟩
          exact ⟨((a.factorial : ℕ) : K) • (boolMulLin w ^ a) f, by
            simp [Module.End.mul_apply, map_smul]⟩
        · rintro _ ⟨g, rfl⟩
          obtain ⟨f, hf⟩ := hw_pow_surj a (((a.factorial : ℕ) : K)⁻¹ • g)
          refine ⟨f, ?_⟩
          rw [Module.End.mul_apply, LinearMap.smul_apply, hf, map_smul, smul_smul,
            mul_inv_cancel₀ hfac_ne, one_smul]
  · rw [hΔ, hΔ_pow_ge2 p hp.two_le, boolMulLin_elemSym_one_pow]
    have hp0 : ((p.factorial : ℕ) : K) = 0 :=
      (CharP.cast_eq_zero_iff K p p.factorial).mpr (Nat.dvd_factorial hp.pos le_rfl)
    rw [hp0, zero_smul, zero_mul]

/-- `tenJ2Op K p` is unipotent: `(tenJ2Op K p - 1) ^ (p ^ 2) = 0`. -/
theorem tenJ2Op_sub_one_pow_sq (p : ℕ) [Fact p.Prime] [CharP K p] :
    (tenJ2Op K p - 1) ^ (p ^ 2) = 0 := by
  rw [sq, pow_mul]
  have h1 := sub_one_pow_prime_pow (K := K) p (tenJ2Op K p) 1
  rw [pow_one] at h1
  rw [h1]
  exact (tenJ2Op_delta_pow_range (K := K) p).2

theorem tenJ2Op_isUnipotent (p : ℕ) [Fact p.Prime] [CharP K p] :
    IsUnipotent (tenJ2Op K p) :=
  ⟨p ^ 2, tenJ2Op_sub_one_pow_sq p⟩

/-- `boolShift` acts freely on `boolHomog K p d` for every `0 < d < p`. -/
private theorem boolShift_homog_free (p : ℕ) [Fact p.Prime] [CharP K p] {d : ℕ}
    (hd1 : 1 ≤ d) (hdp : d < p) :
    let uH : Module.End K (boolHomog K p d) :=
      LinearMap.restrict (boolShift K p) (boolShift_preserves_homog p d)
    ∀ c, c ≠ p → blockCount uH c = 0 := by
  intro uH
  have hp : p.Prime := Fact.out
  let I := {S : Finset (Fin p) // S.card = d}
  let σ := cycPerm p hp.pos
  let τ : Equiv.Perm I :=
    { toFun := fun S ↦ ⟨S.1.map σ.toEmbedding, by simp [S.2]⟩
      invFun := fun S ↦ ⟨S.1.map σ.symm.toEmbedding, by simp [S.2]⟩
      left_inv := fun S ↦ Subtype.ext (by ext x; simp)
      right_inv := fun S ↦ Subtype.ext (by ext x; simp) }
  let e : boolHomog K p d ≃ₗ[K] (I → K) :=
    { toFun := fun f S ↦ f.1 S.1
      invFun := fun g ↦
        ⟨fun S ↦ if h : S.card = d then g ⟨S, h⟩ else 0, fun S h ↦ by simp [h]⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun f ↦ Subtype.ext (funext fun S ↦ by
        by_cases h : S.card = d
        · simp [h]
        · simp [h, f.2 S h])
      right_inv := fun g ↦ funext fun S ↦ by simp [S.2] }
  have hconj : ∀ f, e (uH f) = permOp K τ (e f) := fun f ↦ funext fun S ↦ rfl
  have hτ_pow : ∀ (k : ℕ) (S : I), ((τ ^ k) S).1 = S.1.map (σ ^ k).toEmbedding := by
    intro k; induction k with
    | zero =>
      intro S; ext x
      simp only [pow_zero, Finset.mem_map, Equiv.coe_toEmbedding, Equiv.Perm.one_apply,
        exists_eq_right]
    | succ k ih =>
      intro S
      rw [pow_succ', Equiv.Perm.mul_apply]
      change ((τ ^ k) S).1.map σ.toEmbedding = _
      rw [ih S]
      ext x
      simp only [Finset.mem_map, Equiv.coe_toEmbedding, pow_succ', Equiv.Perm.mul_apply]
      constructor
      · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩; exact ⟨y, hy, rfl⟩
      · rintro ⟨y, hy, rfl⟩; exact ⟨(σ ^ k) y, ⟨y, hy, rfl⟩, rfl⟩
  have hτp : τ ^ p = 1 := by
    refine Equiv.ext fun S ↦ Subtype.ext ?_
    rw [hτ_pow, cycPerm_pow_self p hp.pos]
    ext x
    simp only [Finset.mem_map, Equiv.coe_toEmbedding, Equiv.Perm.one_apply, exists_eq_right]
  have hfree_perm : ∀ (S : I) (t : Fin p), 0 < t.1 → (τ ^ t.1) S ≠ S := by
    intro S t ht hfix
    have hcop : Nat.Coprime t.1 p :=
      (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt ht t.2)).symm
    have hbez : ∃ a : ℕ, (a * t.1) % p = 1 := by
      have hg := Nat.gcd_eq_gcd_ab t.1 p
      rw [hcop.gcd_eq_one, Nat.cast_one] at hg
      let a_int : ℤ := Nat.gcdA t.1 p
      have hp_int : (p : ℤ) > 0 := by exact_mod_cast hp.pos
      let a : ℕ := (a_int % (p : ℤ)).toNat
      refine ⟨a, ?_⟩
      have ha_cast : (a : ℤ) = a_int % (p : ℤ) :=
        Int.toNat_of_nonneg (Int.emod_nonneg a_int hp_int.ne')
      have hmod : ((a * t.1 : ℕ) : ℤ) % (p : ℤ) = 1 := by
        rw [Nat.cast_mul, ha_cast, Int.mul_emod, Int.emod_emod, ← Int.mul_emod]
        have h2 : a_int * (t.1 : ℤ) = 1 - (p : ℤ) * Nat.gcdB t.1 p := by linarith
        rw [h2, sub_eq_add_neg,
          show -(↑p * Nat.gcdB t.1 p) = (p : ℤ) * (-Nat.gcdB t.1 p) by ring,
          Int.add_mul_emod_self_left,
          Int.emod_eq_of_lt zero_le_one (by exact_mod_cast hp.one_lt)]
      exact_mod_cast hmod
    obtain ⟨a, ha⟩ := hbez
    have hstab : ∀ k : ℕ, (τ ^ (k * t.1)) S = S := by
      intro k; induction k with
      | zero => simp
      | succ k ih => rw [Nat.succ_mul, pow_add, Equiv.Perm.mul_apply, hfix, ih]
    have hfix1 : τ S = S := by
      have h1 := hstab a
      have hmod : τ ^ (a * t.1) = τ ^ ((a * t.1) % p) := by
        conv_lhs => rw [← Nat.div_add_mod (a * t.1) p]
        rw [pow_add, pow_mul, hτp, one_pow, one_mul]
      rwa [hmod, ha, pow_one] at h1
    obtain ⟨a₀, ha₀⟩ : S.1.Nonempty := Finset.card_pos.mp (by rw [S.2]; omega)
    have hall : S.1 = Finset.univ := by
      ext x
      simp only [Finset.mem_univ, iff_true]
      have hiter : ∀ k : ℕ, (σ ^ k) a₀ ∈ S.1 := fun k ↦ by
        have hSk : (τ ^ k) S = S := by
          induction k with
          | zero => simp
          | succ k ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, hfix1]
        rw [← congrArg Subtype.val hSk, hτ_pow]
        exact Finset.mem_map.mpr ⟨a₀, ha₀, rfl⟩
      let dist := (x.1 + p - a₀.1) % p
      have hreach : (σ ^ dist) a₀ = x := by
        apply Fin.ext
        rw [cycPerm_pow]
        dsimp [dist]
        rw [Nat.add_mod_mod, show a₀.1 + (x.1 + p - a₀.1) = x.1 + p by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt x.2]
      rw [← hreach]
      exact hiter dist
    have : d = p := by rw [← S.2, hall]; simp
    omega
  have hM_pow : permOp K τ ^ (p ^ 1) = 1 := by
    rw [pow_one]
    have hpow : ∀ k (v : I → K) (S : I), (permOp K τ ^ k) v S = v ((τ ^ k)⁻¹ S) := by
      intro k; induction k with
      | zero => intro v S; simp [Equiv.Perm.one_apply]
      | succ k ih =>
        intro v S
        rw [pow_succ', Module.End.mul_apply]
        change (permOp K τ ^ k) v (τ⁻¹ S) = _
        rw [ih, pow_succ', mul_inv_rev, Equiv.Perm.mul_apply]
    refine LinearMap.ext fun v ↦ funext fun S ↦ ?_
    rw [hpow, hτp, inv_one, Equiv.Perm.one_apply, Module.End.one_apply]
  have hM_single : ∀ S : I,
      permOp K τ (Pi.single S (1 : K)) = (1 : K) • Pi.single (τ S) (1 : K) := by
    intro S
    rw [one_smul]
    funext T
    dsimp only [permOp, LinearMap.coe_mk, AddHom.coe_mk]
    by_cases h : T = τ S
    · subst h; simp
    · have hne : τ.symm T ≠ S := fun h' ↦ h (by rw [← h', Equiv.apply_symm_apply])
      simp [h, hne]
  have hno_fix : ∀ S : I, τ S ≠ S := fun S h ↦
    hfree_perm S ⟨1, hp.one_lt⟩ Nat.one_pos (by simpa using h)
  intro c hc
  rw [blockCount_conj' uH (permOp K τ) e hconj c]
  have hbc := blockCount_monomial_perm (K := K) p 1 τ (by simpa using hτp) (permOp K τ) hM_pow
    (fun _ ↦ 1) (fun _ ↦ one_ne_zero) hM_single (fun _ _ ↦ rfl)
    (fun S ↦ Or.inl fun t ht ↦ hfree_perm S ⟨t.1, by simpa using t.2⟩ ht) c
  by_cases hc1 : c = 1
  · subst hc1
    have h1 := hbc.2 (by simpa using hp.one_lt)
    rw [h1, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro S _
    exact hno_fix S
  · exact hbc.1 hc1 (by simpa using hc)

/-- Step 2 of Theorem 2 (`results/half-spin-oddp-adams-extend-r2.md` §3):
the top `Δ`-adic layer `gr^(p-1)(A_p)` is isomorphic to `J_2`. -/
private theorem tenJ2Op_top_layer (p : ℕ) [Fact p.Prime] [CharP K p] (s : ℕ) :
    blockCount (deltaLayerMap p (tenJ2Op K p) (p - 1)) s =
      blockCount (jordanBlock K 2) s := by
  have hp : p.Prime := Fact.out
  obtain ⟨hrange, hΔp⟩ := tenJ2Op_delta_pow_range (K := K) p
  have hnum : LinearMap.range ((tenJ2Op K p ^ p - 1) ^ (p - 1)) =
      LinearMap.range (boolMulLin (elemSym K p (p - 1))) := hrange (p - 1) le_rfl
  have hden : LinearMap.range ((tenJ2Op K p ^ p - 1) ^ (p - 1 + 1)) = ⊥ := by
    rw [Nat.sub_add_cancel hp.one_le, hΔp, LinearMap.range_zero]
  let ep1 : BoolAlg K p := elemSym K p (p - 1)
  let ep : BoolAlg K p := elemSym K p p
  let y0 : BoolAlg K p := boolMon K ({⟨0, hp.pos⟩} : Finset (Fin p))
  -- Compute `boolMul ep1 f = f ∅ • ep1 + (∑ i, f {i}) • ep`.
  have hmul_ep1 : ∀ f : BoolAlg K p,
      boolMul ep1 f = f ∅ • ep1 + (∑ i : Fin p, f {i}) • ep := fun f ↦ by
    funext U
    simp only [boolMul, ep1, ep, elemSym, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hUle : U.card ≤ p := by simpa using Finset.card_le_univ U
    by_cases hUp : U.card = p
    · have hne : p ≠ p - 1 := by have := hp.pos; omega
      simp only [hUp, hne, ↓reduceIte, mul_zero, zero_add, mul_one]
      have hUuniv : U = Finset.univ := Finset.eq_univ_of_card U (by simpa using hUp)
      subst hUuniv
      have h1 : ∀ S ∈ (Finset.univ : Finset (Fin p)).powerset,
          (if S.card = p - 1 then (1 : K) else 0) * f (Finset.univ \ S) =
            if S.card = p - 1 then f (Finset.univ \ S) else 0 := fun S _ ↦ by
        by_cases h : S.card = p - 1 <;> simp [h]
      rw [Finset.sum_congr rfl h1, ← Finset.sum_filter]
      symm
      refine Finset.sum_bij (fun i _ ↦ (Finset.univ : Finset (Fin p)).erase i) ?_ ?_ ?_ ?_
      · intro i _
        rw [Finset.mem_filter, Finset.mem_powerset]
        exact ⟨Finset.subset_univ _, by simp⟩
      · intro i₁ _ i₂ _ hEq
        by_contra hne
        have hmem : i₁ ∈ Finset.univ.erase i₂ := Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩
        rw [← hEq] at hmem
        exact Finset.notMem_erase _ _ hmem
      · intro S hS
        rw [Finset.mem_filter, Finset.mem_powerset] at hS
        have hcomp : (Finset.univ \ S).card = 1 := by
          rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ S)]
          simp [hS.2]; omega
        obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hcomp
        refine ⟨i, Finset.mem_univ i, ?_⟩
        ext x
        have h1 : x ∈ Finset.univ \ S ↔ x = i := by rw [hi, Finset.mem_singleton]
        simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at h1
        simp [Finset.mem_erase, ← h1]
      · intro i _
        congr 1; ext x; simp [eq_comm]
    · by_cases hUp1 : U.card = p - 1
      · have hne : p - 1 ≠ p := by have := hp.pos; omega
        simp only [hUp1, hne, ↓reduceIte, mul_one, mul_zero, add_zero]
        rw [Finset.sum_eq_single U]
        · simp [hUp1]
        · intro S hS hSU
          have hsub : S ⊆ U := Finset.mem_powerset.mp hS
          have hlt : S.card < p - 1 := by
            have := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hSU⟩)
            omega
          simp [hlt.ne]
        · intro h; exact absurd (Finset.mem_powerset.mpr Finset.Subset.rfl) h
      · simp only [hUp, hUp1, ↓reduceIte, mul_zero, add_zero]
        refine Finset.sum_eq_zero fun S hS ↦ ?_
        have hle : S.card ≤ U.card := Finset.card_le_card (Finset.mem_powerset.mp hS)
        have hne : S.card ≠ p - 1 := by omega
        simp [hne]
  -- Action of `tenJ2Op` on `ep1` and `ep`: `u ep1 = ep1 + ep`, `u ep = ep`.
  have hu_ep1 : tenJ2Op K p ep1 = ep1 + ep := by
    change boolMul (boolOne K p + y0) (boolShift K p ep1) = ep1 + ep
    rw [boolShift_elemSym, add_boolMul, one_boolMul]
    congr 1
    rw [boolMul_comm, hmul_ep1 y0]
    have hy0_empty : y0 ∅ = 0 := by
      simp [y0, boolMon]
    have hy0_sum : ∑ i : Fin p, y0 {i} = 1 := by
      rw [Finset.sum_eq_single ⟨0, hp.pos⟩]
      · dsimp only [y0, boolMon]; exact Pi.single_eq_same _ _
      · intro i _ hi
        exact boolMon_eq_zero_of_ne (fun h ↦ hi (Finset.singleton_injective h))
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hy0_empty, zero_smul, zero_add, hy0_sum, one_smul]
  have hu_ep : tenJ2Op K p ep = ep := by
    change boolMul (boolOne K p + y0) (boolShift K p ep) = ep
    rw [boolShift_elemSym, add_boolMul, one_boolMul]
    have hy0_ep : boolMul y0 ep = 0 := by
      funext U
      refine Finset.sum_eq_zero fun S hS ↦ ?_
      by_cases hS0 : S = {⟨0, hp.pos⟩}
      · subst hS0
        have hsub : ({⟨0, hp.pos⟩} : Finset (Fin p)) ⊆ U := Finset.mem_powerset.mp hS
        have hUle : U.card ≤ p := by simpa using Finset.card_le_univ U
        have hne : (U \ {⟨0, hp.pos⟩}).card ≠ p := by
          rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, Finset.card_singleton]
          have := hp.pos; omega
        change y0 _ * (if (U \ _).card = p then 1 else 0) = 0
        simp only [hne, ↓reduceIte, mul_zero]
      · rw [show y0 S = 0 from boolMon_eq_zero_of_ne hS0, zero_mul]
    rw [hy0_ep, add_zero]
  -- Explicit `LinearEquiv` `DeltaLayer p (tenJ2Op K p) (p - 1) ≃ₗ (Fin 2 → K)`.
  let s₀ : Finset (Fin p) := Finset.univ.erase ⟨0, hp.pos⟩
  have hs₀_card : s₀.card = p - 1 := by simp [s₀]
  have hep1_s0 : ep1 s₀ = 1 := by simp [ep1, elemSym, hs₀_card]
  have hep_s0 : ep s₀ = 0 := by
    have : p - 1 ≠ p := by have := hp.pos; omega
    simp [ep, elemSym, hs₀_card, this]
  have hep1_univ : ep1 Finset.univ = 0 := by
    have : p ≠ p - 1 := by have := hp.pos; omega
    simp [ep1, elemSym, this]
  have hep_univ : ep Finset.univ = 1 := by simp [ep, elemSym]
  let toJ2 : LinearMap.range ((tenJ2Op K p ^ p - 1) ^ (p - 1)) →ₗ[K] (Fin 2 → K) :=
    { toFun := fun v t ↦ if t.1 = 0 then v.1 Finset.univ else v.1 s₀
      map_add' := fun _ _ ↦ funext fun t ↦ by
        by_cases h : t.1 = 0 <;> simp only [h, ↓reduceIte, Pi.add_apply, Submodule.coe_add]
      map_smul' := fun _ _ ↦ funext fun t ↦ by
        by_cases h : t.1 = 0 <;>
          simp only [h, ↓reduceIte, Pi.smul_apply, Submodule.coe_smul, RingHom.id_apply,
            smul_eq_mul] }
  have hker : LinearMap.ker toJ2 =
      (LinearMap.range ((tenJ2Op K p ^ p - 1) ^ (p - 1 + 1))).comap
        (LinearMap.range ((tenJ2Op K p ^ p - 1) ^ (p - 1))).subtype := by
    rw [hden, Submodule.comap_bot, Submodule.ker_subtype]
    ext v
    rw [LinearMap.mem_ker, Submodule.mem_bot]
    constructor
    · intro hv
      have hmem : v.1 ∈ LinearMap.range (boolMulLin ep1) := hnum ▸ v.2
      obtain ⟨f, hf⟩ := hmem
      have h0 : v.1 Finset.univ = 0 := by simpa [toJ2] using congrFun hv 0
      have h1 : v.1 s₀ = 0 := by simpa [toJ2] using congrFun hv 1
      have hveq : v.1 = f ∅ • ep1 + (∑ i : Fin p, f {i}) • ep := by
        rw [← hf]; exact hmul_ep1 f
      have hf0 : f ∅ = 0 := by
        have := congrFun hveq s₀
        simpa [h1, hep1_s0, hep_s0] using this.symm
      have hfsum : ∑ i : Fin p, f {i} = 0 := by
        have := congrFun hveq Finset.univ
        simpa [h0, hep1_univ, hep_univ] using this.symm
      apply Subtype.ext
      rw [hveq, hf0, hfsum, zero_smul, zero_smul, add_zero]; rfl
    · intro hv; rw [hv, map_zero]
  have hsurj : Function.Surjective toJ2 := by
    intro w
    let v : BoolAlg K p := w 1 • ep1 + w 0 • ep
    have hv_mem : v ∈ LinearMap.range ((tenJ2Op K p ^ p - 1) ^ (p - 1)) := by
      rw [hnum]
      refine ⟨w 1 • boolOne K p + w 0 • y0, ?_⟩
      change boolMul ep1 (w 1 • boolOne K p + w 0 • y0) = v
      rw [boolMul_add, boolMul_smul, boolMul_smul, boolMul_one]
      have hy0_mul : boolMul ep1 y0 = ep := by
        rw [hmul_ep1 y0]
        have hy0_empty : y0 ∅ = 0 := by
          simp [y0, boolMon]
        have hy0_sum : ∑ i : Fin p, y0 {i} = 1 := by
          rw [Finset.sum_eq_single ⟨0, hp.pos⟩]
          · dsimp only [y0, boolMon]; exact Pi.single_eq_same _ _
          · intro i _ hi
            exact boolMon_eq_zero_of_ne (fun h ↦ hi (Finset.singleton_injective h))
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hy0_empty, zero_smul, zero_add, hy0_sum, one_smul]
      rw [hy0_mul]
    refine ⟨⟨v, hv_mem⟩, funext fun t ↦ ?_⟩
    fin_cases t
    · simp [toJ2, v, hep1_univ, hep_univ]
    · simp [toJ2, v, hep1_s0, hep_s0]
  let e : DeltaLayer p (tenJ2Op K p) (p - 1) ≃ₗ[K] (Fin 2 → K) :=
    (Submodule.quotEquivOfEq _ _ hker.symm).trans (LinearMap.quotKerEquivOfSurjective toJ2 hsurj)
  have hconj : ∀ z, e (deltaLayerMap p (tenJ2Op K p) (p - 1) z) = jordanBlock K 2 (e z) := by
    intro z
    induction z using Submodule.Quotient.induction_on with
    | H v =>
      have hmem : v.1 ∈ LinearMap.range (boolMulLin ep1) := hnum ▸ v.2
      obtain ⟨f, hf⟩ := hmem
      have hveq : v.1 = f ∅ • ep1 + (∑ i : Fin p, f {i}) • ep := by
        rw [← hf]; exact hmul_ep1 f
      have huv : tenJ2Op K p v.1 = f ∅ • ep1 + (f ∅ + ∑ i : Fin p, f {i}) • ep := by
        rw [hveq, map_add, map_smul, map_smul, hu_ep1, hu_ep]
        rw [smul_add, add_assoc, ← add_smul]
      funext t
      change toJ2 ⟨tenJ2Op K p v.1, _⟩ t = jordanBlock K 2 (toJ2 v) t
      fin_cases t
      · simp only [toJ2, LinearMap.coe_mk, AddHom.coe_mk, ↓reduceIte, jordanBlock, shift,
          LinearMap.add_apply, Pi.add_apply]
        rw [huv, hveq]
        simp [hep1_univ, hep_univ, hep1_s0, hep_s0, add_comm]
      · simp only [toJ2, LinearMap.coe_mk, AddHom.coe_mk, jordanBlock, shift,
          LinearMap.add_apply, Pi.add_apply]
        rw [huv, hveq]
        simp [hep1_s0, hep_s0]
  exact blockCount_conj' _ _ e hconj s

private theorem boolProjHomog_mul_elemSym (p : ℕ) [Fact p.Prime] (b k : ℕ) (g : BoolAlg K p) :
    (boolProjHomog K p k (boolMul (elemSym K p b) g)).1 =
      if b ≤ k then boolMul (elemSym K p b) (boolProjHomog K p (k - b) g).1 else 0 := by
  funext U
  by_cases hbk : b ≤ k
  · simp only [hbk, ↓reduceIte, boolProjHomog, LinearMap.coe_mk, AddHom.coe_mk]
    by_cases hUk : U.card = k
    · simp only [hUk, ↓reduceIte, boolMul, elemSym]
      refine Finset.sum_congr rfl fun S hS ↦ ?_
      by_cases hSb : S.card = b
      · have hsub : S ⊆ U := Finset.mem_powerset.mp hS
        have hdiff : (U \ S).card = k - b := by
          rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, hUk, hSb]
        simp [hSb, hdiff]
      · simp [hSb]
    · simp only [hUk, ↓reduceIte]
      symm
      refine Finset.sum_eq_zero fun S hS ↦ ?_
      by_cases hSb : S.card = b
      · have hsub : S ⊆ U := Finset.mem_powerset.mp hS
        have hle : b ≤ U.card := by rw [← hSb]; exact Finset.card_le_card hsub
        have hne : (U \ S).card ≠ k - b := by
          rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, hSb]; omega
        simp [elemSym, hSb, hne]
      · simp [elemSym, hSb]
  · simp only [hbk, ↓reduceIte, boolProjHomog, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply]
    by_cases hUk : U.card = k
    · simp only [hUk, ↓reduceIte]
      refine Finset.sum_eq_zero fun S hS ↦ ?_
      have hle : S.card ≤ U.card := Finset.card_le_card (Finset.mem_powerset.mp hS)
      have hne : S.card ≠ b := by omega
      simp [elemSym, hne]
    · simp [hUk]

private theorem elemSym_ideal_homog (p : ℕ) [Fact p.Prime] (b k : ℕ) (f : BoolAlg K p)
    (hf : f ∈ LinearMap.range (boolMulLin (elemSym K p b))) :
    (boolProjHomog K p k f).1 ∈ LinearMap.range (boolMulLin (elemSym K p b)) := by
  obtain ⟨g, rfl⟩ := hf
  change (boolProjHomog K p k (boolMul (elemSym K p b) g)).1 ∈ _
  rw [boolProjHomog_mul_elemSym]
  split_ifs with hbk
  · exact ⟨(boolProjHomog K p (k - b) g).1, rfl⟩
  · exact Submodule.zero_mem _

private theorem elemSym_ideal_degGe (p : ℕ) [Fact p.Prime] (b : ℕ) (f : BoolAlg K p)
    (hf : f ∈ LinearMap.range (boolMulLin (elemSym K p b))) : f ∈ boolDegGe K p b := by
  obtain ⟨g, rfl⟩ := hf
  intro U hU
  refine Finset.sum_eq_zero fun S hS ↦ ?_
  have hle : S.card ≤ U.card := Finset.card_le_card (Finset.mem_powerset.mp hS)
  have hne : S.card ≠ b := by omega
  simp [elemSym, hne]

private theorem elemSym_ideal_proj_same (p : ℕ) [Fact p.Prime] (b : ℕ) (g : BoolAlg K p) :
    (boolProjHomog K p b (boolMul (elemSym K p b) g)).1 = g ∅ • elemSym K p b := by
  rw [boolProjHomog_mul_elemSym]
  simp only [le_refl, ↓reduceIte]
  have h0 : (boolProjHomog K p (b - b) g).1 = g ∅ • boolOne K p := by
    have hbb : b - b = 0 := Nat.sub_self b
    funext S
    change (if S.card = b - b then g S else 0) = g ∅ * boolOne K p S
    rw [hbb]
    by_cases hS : S = ∅
    · subst hS; simp [boolOne, boolMon]
    · have hc : S.card ≠ 0 := fun h' ↦ hS (Finset.card_eq_zero.mp h')
      simp [hc, boolOne, boolMon, Pi.single_eq_of_ne hS]
  rw [h0, boolMul_smul, boolMul_one]

/-- Degree-`k` homogeneous piece of the ideal `I_b = e_b A_p`. -/
private def elemSymHom (K : Type*) [Field K] (p b k : ℕ) [Fact p.Prime] :
    Submodule K (boolHomog K p k) :=
  (LinearMap.range (boolMulLin (elemSym K p b))).comap (boolHomog K p k).subtype

private theorem boolShift_preserves_elemSymHom (p : ℕ) [Fact p.Prime] (b k : ℕ)
    (h : boolHomog K p k) (hh : h ∈ elemSymHom K p b k) :
    LinearMap.restrict (boolShift K p) (boolShift_preserves_homog p k) h ∈ elemSymHom K p b k := by
  obtain ⟨g, hg⟩ := hh
  change boolMul (elemSym K p b) g = h.1 at hg
  refine ⟨boolShift K p g, ?_⟩
  change boolMul (elemSym K p b) (boolShift K p g) = boolShift K p h.1
  rw [← hg]
  exact (LinearMap.congr_fun (boolShift_comm_elemSym (K := K) p b) g).symm

private def uHomOp (K : Type*) [Field K] (p k : ℕ) [Fact p.Prime] :
    Module.End K (boolHomog K p k) :=
  LinearMap.restrict (boolShift K p) (boolShift_preserves_homog p k)

private def uElemSymHom (K : Type*) [Field K] (p b k : ℕ) [Fact p.Prime] :
    Module.End K (elemSymHom K p b k) :=
  LinearMap.restrict (uHomOp K p k) (boolShift_preserves_elemSymHom p b k)

private theorem uHomOp_sub_one_pow (p : ℕ) [Fact p.Prime] [CharP K p] (k : ℕ) :
    (uHomOp K p k - 1) ^ p = 0 := by
  refine LinearMap.ext fun h ↦ Subtype.ext ?_
  have hiter : ∀ (t : ℕ) (x : boolHomog K p k),
      (((uHomOp K p k - 1) ^ t) x).1 = ((boolShift K p - 1) ^ t) x.1 := by
    intro t; induction t with
    | zero => intro x; rfl
    | succ t ih =>
      intro x
      rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, ← ih]
      rfl
  rw [hiter p h]
  have h1 := sub_one_pow_prime_pow (K := K) p (boolShift K p) 1
  rw [pow_one, boolShift_pow_p, sub_self] at h1
  rw [h1]; rfl

private theorem uElemSymHom_sub_one_pow (p : ℕ) [Fact p.Prime] [CharP K p] (b k : ℕ) :
    (uElemSymHom K p b k - 1) ^ p = 0 := by
  refine LinearMap.ext fun h ↦ Subtype.ext ?_
  have hiter : ∀ (t : ℕ) (x : elemSymHom K p b k),
      (((uElemSymHom K p b k - 1) ^ t) x).1 = ((uHomOp K p k - 1) ^ t) x.1 := by
    intro t; induction t with
    | zero => intro x; rfl
    | succ t ih =>
      intro x
      rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, ← ih]
      rfl
  rw [hiter p h, uHomOp_sub_one_pow p k]; rfl

/-- For `0 ≤ b ≤ p - 1` and `b < k < p`, `elemSymHom K p b k` is free over `K[C_p]`. -/
private theorem uElemSymHom_free (p : ℕ) [Fact p.Prime] [CharP K p] {b k : ℕ}
    (hb : b ≤ p - 1) (hbk : b < k) (hkp : k < p) :
    ∀ c, c ≠ p → blockCount (uElemSymHom K p b k) c = 0 := by
  let eEq : boolHomog K p (k - b + b) ≃ₗ[K] boolHomog K p k :=
    LinearEquiv.ofEq _ _ (by rw [Nat.sub_add_cancel hbk.le])
  let φb : boolHomog K p (k - b) →ₗ[K] boolHomog K p k :=
    eEq.toLinearMap.comp (boolMulHomog K p b (k - b))
  have hφb_rg : LinearMap.range φb = elemSymHom K p b k := by
    ext h
    constructor
    · rintro ⟨g, rfl⟩; exact ⟨g.1, rfl⟩
    · rintro ⟨g, hg⟩
      refine ⟨boolProjHomog K p (k - b) g, Subtype.ext ?_⟩
      change boolMul (elemSym K p b) (boolProjHomog K p (k - b) g).1 = h.1
      have h1 := boolProjHomog_mul_elemSym (K := K) p b k g
      simp only [hbk.le, ↓reduceIte] at h1
      rw [← h1, show boolMul (elemSym K p b) g = h.1 from hg]
      funext U
      change (if U.card = k then h.1 U else 0) = h.1 U
      by_cases hU : U.card = k
      · simp [hU]
      · simp [hU, h.2 U hU]
  have hφb_comm : ∀ g, φb (uHomOp K p (k - b) g) = uHomOp K p k (φb g) := fun g ↦ Subtype.ext (by
    change boolMul (elemSym K p b) (boolShift K p g.1) =
      boolShift K p (boolMul (elemSym K p b) g.1)
    exact (LinearMap.congr_fun (boolShift_comm_elemSym (K := K) p b) g.1).symm)
  by_cases hle : 2 * (k - b) + b ≤ p
  · have hinj : Function.Injective φb :=
      eEq.injective.comp (boolean_rank_inj (K := K) p (a := b) (j := k - b) hb hle)
    let eI : boolHomog K p (k - b) ≃ₗ[K] elemSymHom K p b k :=
      (LinearEquiv.ofInjective φb hinj).trans (LinearEquiv.ofEq _ _ hφb_rg)
    have heI_map : ∀ g, eI (uHomOp K p (k - b) g) = uElemSymHom K p b k (eI g) :=
      fun g ↦ Subtype.ext (hφb_comm g)
    intro c hc
    rw [← blockCount_conj' _ _ eI heI_map c]
    exact boolShift_homog_free p (by omega) (by omega) c hc
  · have hsurj : Function.Surjective φb :=
      eEq.surjective.comp
        (boolean_rank_surj (K := K) p (a := b) (j := k - b) hb (by omega) (by omega))
    have htop : elemSymHom K p b k = ⊤ := by rw [← hφb_rg, LinearMap.range_eq_top.mpr hsurj]
    let eI : elemSymHom K p b k ≃ₗ[K] boolHomog K p k :=
      (LinearEquiv.ofEq _ _ htop).trans Submodule.topEquiv
    have heI_map : ∀ h, eI (uElemSymHom K p b k h) = uHomOp K p k (eI h) := fun _ ↦ rfl
    intro c hc
    rw [blockCount_conj' _ _ eI heI_map c]
    exact boolShift_homog_free p (by omega) hkp c hc

/-- Degree-`k` graded piece of `I_a / I_{a+1}`. -/
private abbrev GrHom (K : Type*) [Field K] (p a k : ℕ) [Fact p.Prime] :=
  elemSymHom K p a k ⧸ (elemSymHom K p (a + 1) k).comap (elemSymHom K p a k).subtype

private def uGrHom (K : Type*) [Field K] (p a k : ℕ) [Fact p.Prime] :
    Module.End K (GrHom K p a k) :=
  Submodule.mapQ ((elemSymHom K p (a + 1) k).comap (elemSymHom K p a k).subtype)
    ((elemSymHom K p (a + 1) k).comap (elemSymHom K p a k).subtype)
    (uElemSymHom K p a k) (fun h hh ↦ boolShift_preserves_elemSymHom p (a + 1) k h.1 hh)

/-- Step 3B & 3C of Theorem 2: in degree `a + 1`, `GrHom` has dimension `p - 1` and fixed-point
subspace of dimension `≤ 1`; in degree `a`, `GrHom` has dimension `1`. -/
private theorem uGrHom_a1_and_a (p : ℕ) [Fact p.Prime] [CharP K p] {a : ℕ} (ha : a ≤ p - 2) :
    finrank K (GrHom K p a (a + 1)) = p - 1 ∧
    finrank K (LinearMap.ker (uGrHom K p a (a + 1) - 1)) ≤ 1 ∧
    finrank K (GrHom K p a a) = 1 := by
  have hp : p.Prime := Fact.out
  have hp2 : 2 ≤ p := hp.two_le
  -- Degree `a + 1`: `elemSymHom a (a + 1) ≃ₗ boolHomog 1`.
  let eEq1 : boolHomog K p (1 + a) ≃ₗ[K] boolHomog K p (a + 1) :=
    LinearEquiv.ofEq _ _ (by rw [add_comm])
  let φ1 : boolHomog K p 1 →ₗ[K] boolHomog K p (a + 1) :=
    eEq1.toLinearMap.comp (boolMulHomog K p a 1)
  have hφ1_inj : Function.Injective φ1 :=
    eEq1.injective.comp (boolean_rank_inj (K := K) p (a := a) (j := 1) (by omega) (by omega))
  have hφ1_rg : LinearMap.range φ1 = elemSymHom K p a (a + 1) := by
    ext h
    constructor
    · rintro ⟨g, rfl⟩; exact ⟨g.1, rfl⟩
    · rintro ⟨g, hg⟩
      refine ⟨boolProjHomog K p 1 g, Subtype.ext ?_⟩
      change boolMul (elemSym K p a) (boolProjHomog K p 1 g).1 = h.1
      have h1 := boolProjHomog_mul_elemSym (K := K) p a (a + 1) g
      have hle : a ≤ a + 1 := Nat.le_succ a
      simp only [hle, ↓reduceIte] at h1
      have hproj1 : (boolProjHomog K p (a + 1 - a) g).1 = (boolProjHomog K p 1 g).1 := by
        funext U
        change (if U.card = a + 1 - a then g U else 0) = if U.card = 1 then g U else 0
        rw [show a + 1 - a = 1 by omega]
      rw [hproj1] at h1
      rw [← h1, show boolMul (elemSym K p a) g = h.1 from hg]
      funext U
      change (if U.card = a + 1 then h.1 U else 0) = h.1 U
      by_cases hU : U.card = a + 1
      · simp [hU]
      · simp [hU, h.2 U hU]
  let e1 : boolHomog K p 1 ≃ₗ[K] elemSymHom K p a (a + 1) :=
    (LinearEquiv.ofInjective φ1 hφ1_inj).trans (LinearEquiv.ofEq _ _ hφ1_rg)
  have he1_map : ∀ g, e1 (uHomOp K p 1 g) = uElemSymHom K p a (a + 1) (e1 g) := fun g ↦
    Subtype.ext (Subtype.ext (by
      change boolMul (elemSym K p a) (boolShift K p g.1) =
        boolShift K p (boolMul (elemSym K p a) g.1)
      exact (LinearMap.congr_fun (boolShift_comm_elemSym (K := K) p a) g.1).symm))
  have hdim1 : finrank K (boolHomog K p 1) = p := by
    let eB1 : boolHomog K p 1 ≃ₗ[K] (Fin p → K) :=
      { toFun := fun f i ↦ f.1 {i}
        invFun := fun v ↦
          ⟨fun S ↦ if h : S.card = 1 then v (Finset.card_eq_one.mp h).choose else 0,
           fun S hS ↦ by simp [hS]⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        left_inv := fun f ↦ Subtype.ext (funext fun S ↦ by
          by_cases h1 : S.card = 1
          · simp only [h1, ↓reduceDIte]
            rw [← (Finset.card_eq_one.mp h1).choose_spec]
          · simp [h1, f.2 S h1])
        right_inv := fun v ↦ funext fun i ↦ by
          have h1 : ({i} : Finset (Fin p)).card = 1 := Finset.card_singleton i
          simp only [h1, ↓reduceDIte]
          have hi : (Finset.card_eq_one.mp h1).choose = i :=
            Finset.singleton_injective (Finset.card_eq_one.mp h1).choose_spec.symm
          rw [hi] }
    rw [eB1.finrank_eq, Module.finrank_fin_fun]
  have hfree1 := boolShift_homog_free (K := K) p le_rfl hp.one_lt
  have hker1_dim : finrank K (LinearMap.ker (uHomOp K p 1 - 1)) = 1 := by
    have h1 := (finrank_ker_free_eq (uHomOp_sub_one_pow (K := K) p 1) hp.one_le hfree1).1
    rw [hdim1] at h1
    have hp0 : 0 < p := hp.pos
    nlinarith
  let e1_elt : boolHomog K p 1 := ⟨elemSym K p 1, elemSym_mem_boolHomog p 1⟩
  have he1_ker : e1_elt ∈ LinearMap.ker (uHomOp K p 1 - 1) := by
    rw [LinearMap.mem_ker]
    apply Subtype.ext
    change boolShift K p (elemSym K p 1) - elemSym K p 1 = 0
    rw [boolShift_elemSym, sub_self]
  have he1_ne : e1_elt ≠ 0 := by
    intro h0
    have hval := congrFun (congrArg Subtype.val h0) {⟨0, hp.pos⟩}
    simp [e1_elt, elemSym] at hval
  have hker1_eq : LinearMap.ker (uHomOp K p 1 - 1) = Submodule.span K {e1_elt} := by
    have hle : Submodule.span K {e1_elt} ≤ LinearMap.ker (uHomOp K p 1 - 1) :=
      Submodule.span_le.mpr (Set.singleton_subset_iff.mpr he1_ker)
    exact (Submodule.eq_of_le_of_finrank_eq hle
      (by rw [finrank_span_singleton he1_ne, hker1_dim])).symm
  have hsub_eq : (elemSymHom K p (a + 1) (a + 1)).comap (elemSymHom K p a (a + 1)).subtype =
      (LinearMap.ker (uHomOp K p 1 - 1)).map e1.toLinearMap := by
    ext y
    obtain ⟨g, rfl⟩ := e1.surjective y
    rw [Submodule.mem_comap, Submodule.coe_subtype, Submodule.mem_map]
    have ha1_ne : ((a + 1 : ℕ) : K) ≠ 0 := by
      intro h0
      have hdvd : p ∣ a + 1 := (CharP.cast_eq_zero_iff K p (a + 1)).mp h0
      exact absurd (Nat.le_of_dvd (by omega) hdvd) (by omega)
    have he1_img : (e1 e1_elt).1.1 = ((a + 1 : ℕ) : K) • elemSym K p (a + 1) := by
      change boolMul (elemSym K p a) (elemSym K p 1) = _
      rw [boolMul_comm, boolMul_elemSym_one]
    constructor
    · rintro ⟨f, hf⟩
      have hval : (e1 g).1.1 = f ∅ • elemSym K p (a + 1) := by
        have hself : (boolProjHomog K p (a + 1) (e1 g).1.1).1 = (e1 g).1.1 := by
          funext U
          change (if U.card = a + 1 then (e1 g).1.1 U else 0) = (e1 g).1.1 U
          by_cases hU : U.card = a + 1
          · simp [hU]
          · simp [hU, (e1 g).1.2 U hU]
        rw [← hself, ← show boolMul (elemSym K p (a + 1)) f = (e1 g).1.1 from hf]
        exact elemSym_ideal_proj_same p (a + 1) f
      have hg_eq : g = (f ∅ * ((a + 1 : ℕ) : K)⁻¹) • e1_elt := by
        apply e1.injective; apply Subtype.ext; apply Subtype.ext
        rw [map_smul, SetLike.val_smul, SetLike.val_smul, he1_img, smul_smul, hval,
          mul_assoc, inv_mul_cancel₀ ha1_ne, mul_one]
      refine ⟨g, ?_, rfl⟩
      rw [hker1_eq, hg_eq]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
    · rintro ⟨g', hg', hEq⟩
      have hgg' : g' = g := e1.injective hEq
      subst hgg'
      rw [hker1_eq, Submodule.mem_span_singleton] at hg'
      obtain ⟨c, rfl⟩ := hg'
      refine ⟨(c * ((a + 1 : ℕ) : K)) • boolOne K p, ?_⟩
      change boolMul (elemSym K p (a + 1)) ((c * ((a + 1 : ℕ) : K)) • boolOne K p) =
        (e1 (c • e1_elt)).1.1
      rw [boolMul_smul, boolMul_one, map_smul, SetLike.val_smul, SetLike.val_smul,
        he1_img, smul_smul]
  let eQ1 : (boolHomog K p 1 ⧸ LinearMap.ker (uHomOp K p 1 - 1)) ≃ₗ[K] GrHom K p a (a + 1) :=
    Submodule.Quotient.equiv _ _ e1 hsub_eq.symm
  let eAll : GrHom K p a (a + 1) ≃ₗ[K] LinearMap.range (uHomOp K p 1 - 1) :=
    eQ1.symm.trans (uHomOp K p 1 - 1).quotKerEquivRange
  have hdim_Gr1 : finrank K (GrHom K p a (a + 1)) = p - 1 := by
    have h1 := Submodule.finrank_quotient_add_finrank (LinearMap.ker (uHomOp K p 1 - 1))
    rw [eQ1.finrank_eq, hker1_dim, hdim1] at h1
    omega
  have hker_Gr1 : finrank K (LinearMap.ker (uGrHom K p a (a + 1) - 1)) ≤ 1 := by
    have hmap : ∀ q, eAll ((uGrHom K p a (a + 1) - 1) q) =
        LinearMap.restrict (uHomOp K p 1 - 1) (fun x hx ↦ by
          obtain ⟨y, rfl⟩ := hx; exact ⟨(uHomOp K p 1 - 1) y, rfl⟩) (eAll q) := by
      intro q
      obtain ⟨q', rfl⟩ := eQ1.surjective q
      induction q' using Submodule.Quotient.induction_on with
      | H g =>
        apply Subtype.ext
        have h1 : (uGrHom K p a (a + 1) - 1) (eQ1 (Submodule.Quotient.mk g)) =
            eQ1 (Submodule.Quotient.mk ((uHomOp K p 1 - 1) g)) := by
          change uGrHom K p a (a + 1) (Submodule.Quotient.mk (e1 g)) -
              Submodule.Quotient.mk (e1 g) =
            Submodule.Quotient.mk (e1 ((uHomOp K p 1 - 1) g))
          rw [show uGrHom K p a (a + 1) (Submodule.Quotient.mk (e1 g)) =
              Submodule.Quotient.mk (uElemSymHom K p a (a + 1) (e1 g)) from rfl,
            ← he1_map g, ← Submodule.Quotient.mk_sub, ← map_sub]
          rfl
        rw [h1]
        simp [eAll]
    let ι : LinearMap.ker (uGrHom K p a (a + 1) - 1) →ₗ[K] LinearMap.ker (uHomOp K p 1 - 1) :=
      { toFun := fun x ↦ ⟨(eAll x.1).1, by
          rw [LinearMap.mem_ker]
          have h1 := hmap x.1
          rw [LinearMap.mem_ker.mp x.2, map_zero] at h1
          exact (congrArg Subtype.val h1).symm⟩
        map_add' := fun _ _ ↦ Subtype.ext (by simp [map_add])
        map_smul' := fun _ _ ↦ Subtype.ext (by simp [map_smul]) }
    have hι_inj : Function.Injective ι := fun x y hEq ↦ by
      have h1 : (eAll x.1).1 = (eAll y.1).1 :=
        congrArg (Subtype.val : LinearMap.ker (uHomOp K p 1 - 1) → boolHomog K p 1) hEq
      exact Subtype.ext (eAll.injective (Subtype.ext h1))
    have hle := LinearMap.finrank_le_finrank_of_injective hι_inj
    omega
  -- Degree `a`: `finrank (GrHom K p a a) = 1`.
  have ha_dim : finrank K (GrHom K p a a) = 1 := by
    have hIaa : elemSymHom K p a a =
        Submodule.span K {⟨elemSym K p a, elemSym_mem_boolHomog p a⟩} := by
      ext h
      rw [Submodule.mem_span_singleton]
      constructor
      · rintro ⟨g, hg⟩
        refine ⟨g ∅, Subtype.ext ?_⟩
        have hself : (boolProjHomog K p a h.1).1 = h.1 := by
          funext U
          change (if U.card = a then h.1 U else 0) = h.1 U
          by_cases hU : U.card = a
          · simp [hU]
          · simp [hU, h.2 U hU]
        rw [← hself, ← show boolMul (elemSym K p a) g = h.1 from hg]
        exact (elemSym_ideal_proj_same p a g).symm
      · rintro ⟨c, rfl⟩
        exact ⟨c • boolOne K p, (by
          change boolMul (elemSym K p a) (c • boolOne K p) = c • elemSym K p a
          rw [boolMul_smul, boolMul_one])⟩
    have hIa1a : elemSymHom K p (a + 1) a = ⊥ := by
      rw [eq_bot_iff]
      rintro h ⟨g, hg⟩
      rw [Submodule.mem_bot]
      apply Subtype.ext; funext U
      by_cases hU : U.card = a
      · exact elemSym_ideal_degGe p (a + 1) h.1 ⟨g, hg⟩ U (by omega)
      · exact h.2 U hU
    have hea_ne : (⟨elemSym K p a, elemSym_mem_boolHomog p a⟩ : boolHomog K p a) ≠ 0 := by
      intro h0
      let S₀ : Finset (Fin p) := Finset.univ.filter fun i : Fin p ↦ i.1 < a
      have hS₀ : S₀.card = a := by
        have hbij : S₀.card = (Finset.univ : Finset (Fin a)).card := by
          symm
          refine Finset.card_bij (fun i _ ↦ (⟨i.1, by omega⟩ : Fin p)) ?_ ?_ ?_
          · intro i _; simp only [S₀, Finset.mem_filter, Finset.mem_univ, true_and]; exact i.2
          · intro i₁ _ i₂ _ h
            exact Fin.ext (congrArg (Fin.val : Fin p → ℕ) h)
          · intro j hj
            have hlt : j.1 < a := (Finset.mem_filter.mp hj).2
            exact ⟨⟨j.1, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩
        simpa using hbij
      have hval := congrFun (congrArg Subtype.val h0) S₀
      simp [elemSym, hS₀] at hval
    have hdim_Iaa : finrank K (elemSymHom K p a a) = 1 := by
      rw [hIaa]; exact finrank_span_singleton hea_ne
    have hcomap_bot : (elemSymHom K p (a + 1) a).comap (elemSymHom K p a a).subtype = ⊥ := by
      rw [hIa1a, Submodule.comap_bot, Submodule.ker_subtype]
    have hq := Submodule.finrank_quotient_add_finrank
      ((elemSymHom K p (a + 1) a).comap (elemSymHom K p a a).subtype)
    have hbot0 : finrank K ((elemSymHom K p (a + 1) a).comap (elemSymHom K p a a).subtype) = 0 := by
      rw [hcomap_bot, finrank_bot]
    rw [hbot0, add_zero, hdim_Iaa] at hq
    exact hq
  exact ⟨hdim_Gr1, hker_Gr1, ha_dim⟩

/-- Step 3D (Trace Obstruction) helper: `tr (y_0 * e_a) = (a + 1) • e_{a+1}`, while
`tr ((σ - 1) v) = 0` and `tr (e_{a+1}) = 0`, forcing any `u`-invariant class mod `I_{a+1}`
to vanish in degree `a`. -/
private theorem tenJ2Op_trace_obstruction (p : ℕ) [Fact p.Prime] [CharP K p] {a : ℕ}
    (ha : a ≤ p - 2) (c0 c1 : K) (h : BoolAlg K p)
    (heq : c0 • boolMul (boolMon K ({⟨0, (Fact.out : p.Prime).pos⟩} : Finset (Fin p)))
        (elemSym K p a) + (boolShift K p - 1) h = c1 • elemSym K p (a + 1)) :
    c0 = 0 := by
  have hp : p.Prime := Fact.out
  have hp2 : 2 ≤ p := hp.two_le
  let y0 : BoolAlg K p := boolMon K ({⟨0, hp.pos⟩} : Finset (Fin p))
  let tr : Module.End K (BoolAlg K p) := ∑ t : Fin p, boolShift K p ^ t.1
  have htr_eq := congrArg tr heq
  have htr_shift_sub : ∀ v : BoolAlg K p, tr ((boolShift K p - 1) v) = 0 := fun v ↦ by
    have h1 : tr * (boolShift K p - 1) = 0 := by
      have hsum := sum_pow_eq_sub_one_pow_pred (K := K) p 1 (boolShift K p)
      rw [Fin.sum_univ_eq_sum_range, pow_one] at hsum
      have htr_e : tr = (boolShift K p - 1) ^ (p - 1) := by
        dsimp only [tr]; rw [Fin.sum_univ_eq_sum_range]; exact hsum
      rw [htr_e, ← pow_succ, Nat.sub_add_cancel hp.one_le]
      have h2 := sub_one_pow_prime_pow (K := K) p (boolShift K p) 1
      rw [pow_one, boolShift_pow_p, sub_self] at h2
      exact h2
    rw [← Module.End.mul_apply, h1, LinearMap.zero_apply]
  have htr_ea1 : tr (elemSym K p (a + 1)) = 0 := by
    have hfix : ∀ t : ℕ, (boolShift K p ^ t) (elemSym K p (a + 1)) = elemSym K p (a + 1) := by
      intro t; induction t with
      | zero => simp
      | succ t ih => rw [pow_succ', Module.End.mul_apply, ih, boolShift_elemSym]
    simp only [tr, LinearMap.coe_sum, Finset.sum_apply, hfix, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin]
    rw [← Nat.cast_smul_eq_nsmul K, CharP.cast_eq_zero K p, zero_smul]
  have htr_y0 : tr y0 = elemSym K p 1 := by
    have hy0_pow : ∀ t : Fin p, (boolShift K p ^ t.1) y0 = boolMon K ({t} : Finset (Fin p)) := by
      intro t
      funext U
      rw [boolShift_pow]
      simp only [y0, boolMon, Pi.single_apply]
      let π := cycPerm p hp.pos ^ t.1
      have h0t : π ⟨0, hp.pos⟩ = t := by
        apply Fin.ext; rw [cycPerm_pow]; simp [Nat.mod_eq_of_lt t.2]
      have hiff : U.map π.symm.toEmbedding = {⟨0, hp.pos⟩} ↔ U = {t} := by
        constructor
        · intro hU
          ext x
          have hx := Finset.ext_iff.mp hU (π.symm x)
          simp only [Finset.mem_map, Equiv.coe_toEmbedding, EmbeddingLike.apply_eq_iff_eq,
            exists_eq_right, Finset.mem_singleton] at hx
          rw [hx, Finset.mem_singleton, Equiv.symm_apply_eq, h0t]
        · intro hU; subst hU; ext x
          simp only [Finset.mem_map, Equiv.coe_toEmbedding, Finset.mem_singleton, exists_eq_left]
          rw [← h0t, Equiv.symm_apply_apply]
          exact eq_comm
      change (if U.map π.symm.toEmbedding = {⟨0, hp.pos⟩} then (1 : K) else 0) =
        if U = {t} then 1 else 0
      simp only [hiff]
    funext U
    simp only [tr, LinearMap.coe_sum, Finset.sum_apply, hy0_pow, boolMon, elemSym]
    by_cases h1 : U.card = 1
    · obtain ⟨t₀, rfl⟩ := Finset.card_eq_one.mp h1
      simp only [Finset.card_singleton, ↓reduceIte]
      rw [Finset.sum_eq_single t₀]
      · exact Pi.single_eq_same _ _
      · intro t _ htt₀
        have hne : ({t₀} : Finset (Fin p)) ≠ {t} :=
          fun h' ↦ htt₀ (Finset.singleton_injective h').symm
        simp [hne]
      · intro h'; exact absurd (Finset.mem_univ t₀) h'
    · simp only [h1, ↓reduceIte]
      refine Finset.sum_eq_zero fun t _ ↦ ?_
      have hne : U ≠ ({t} : Finset (Fin p)) := fun h' ↦ h1 (by rw [h', Finset.card_singleton])
      simp [hne]
  have htr_y0_ea : tr (boolMul y0 (elemSym K p a)) =
      ((a + 1 : ℕ) : K) • elemSym K p (a + 1) := by
    have hpow_mul : ∀ t : ℕ, (boolShift K p ^ t) (boolMul y0 (elemSym K p a)) =
        boolMul ((boolShift K p ^ t) y0) (elemSym K p a) := by
      intro t; induction t with
      | zero => simp
      | succ t ih =>
        rw [pow_succ', Module.End.mul_apply, ih, boolShift_mul, boolShift_elemSym]
        rfl
    simp only [tr, LinearMap.coe_sum, Finset.sum_apply, hpow_mul]
    have hsum_mul : (∑ t : Fin p, boolMul ((boolShift K p ^ t.1) y0) (elemSym K p a)) =
        boolMul (tr y0) (elemSym K p a) := by
      funext U
      simp only [tr, LinearMap.coe_sum, Finset.sum_apply, boolMul, Finset.sum_mul]
      rw [Finset.sum_comm]
    rw [hsum_mul, htr_y0, boolMul_elemSym_one]
  rw [map_add, map_smul, map_smul, htr_shift_sub, add_zero, htr_ea1, smul_zero,
    htr_y0_ea, smul_smul] at htr_eq
  let S₀ : Finset (Fin p) := Finset.univ.filter fun i : Fin p ↦ i.1 < a + 1
  have hS₀ : S₀.card = a + 1 := by
    have hbij : S₀.card = (Finset.univ : Finset (Fin (a + 1))).card := by
      symm
      refine Finset.card_bij (fun i _ ↦ (⟨i.1, by omega⟩ : Fin p)) ?_ ?_ ?_
      · intro i _; simp only [S₀, Finset.mem_filter, Finset.mem_univ, true_and]; exact i.2
      · intro i₁ _ i₂ _ h'; exact Fin.ext (congrArg (Fin.val : Fin p → ℕ) h')
      · intro j hj
        have hlt : j.1 < a + 1 := (Finset.mem_filter.mp hj).2
        exact ⟨⟨j.1, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩
    simpa using hbij
  have hval := congrFun htr_eq S₀
  simp only [Pi.smul_apply, smul_eq_mul, elemSym, hS₀, ↓reduceIte, mul_one,
    Pi.zero_apply] at hval
  have ha1_ne : ((a + 1 : ℕ) : K) ≠ 0 := by
    intro h0
    have hdvd : p ∣ a + 1 := (CharP.cast_eq_zero_iff K p (a + 1)).mp h0
    exact absurd (Nat.le_of_dvd (by omega) hdvd) (by omega)
  exact (mul_eq_zero.mp hval).resolve_right ha1_ne

/-- Step 3 of Theorem 2 (`results/half-spin-oddp-adams-extend-r2.md` §3):
for every `0 ≤ a ≤ p - 2`, the `Δ`-adic layer `gr^a(A_p)` is free over `K[C_p]`. -/
private theorem tenJ2Op_lower_layer_free (p : ℕ) [Fact p.Prime] [CharP K p] {a : ℕ}
    (ha : a ≤ p - 2) :
    ∀ c, c ≠ p → blockCount (deltaLayerMap p (tenJ2Op K p) a) c = 0 := by
  have hp : p.Prime := Fact.out
  have hp2 : 2 ≤ p := hp.two_le
  obtain ⟨hrange, _⟩ := tenJ2Op_delta_pow_range (K := K) p
  let Δ := tenJ2Op K p ^ p - 1
  let I : ℕ → Submodule K (BoolAlg K p) := fun b ↦ LinearMap.range (boolMulLin (elemSym K p b))
  have hRa : LinearMap.range (Δ ^ a) = I a := hrange a (by omega)
  have hRa1 : LinearMap.range (Δ ^ (a + 1)) = I (a + 1) := hrange (a + 1) (by omega)
  have hI_le : I (a + 1) ≤ I a := by
    rw [← hRa, ← hRa1]
    rintro _ ⟨x, rfl⟩
    exact ⟨Δ x, by rw [pow_succ, Module.End.mul_apply]⟩
  have hu_inv : ∀ b ≤ p - 1, ∀ x ∈ I b, tenJ2Op K p x ∈ I b := fun b hb x hx ↦ by
    dsimp only [I] at hx ⊢
    rw [← hrange b hb] at hx ⊢
    obtain ⟨y, rfl⟩ := hx
    refine ⟨tenJ2Op K p y, ?_⟩
    have hcomm : Commute (Δ ^ b) (tenJ2Op K p) := (commute_pow_sub_one (tenJ2Op K p) p).pow_left b
    exact LinearMap.congr_fun hcomm y
  let Q := I a ⧸ (I (a + 1)).comap (I a).subtype
  let uI : Module.End K (I a) := LinearMap.restrict (tenJ2Op K p) (hu_inv a (by omega))
  let uQ : Module.End K Q :=
    Submodule.mapQ ((I (a + 1)).comap (I a).subtype) ((I (a + 1)).comap (I a).subtype)
      uI (fun x hx ↦ hu_inv (a + 1) (by omega) x.1 hx)
  let eNum : LinearMap.range (Δ ^ a) ≃ₗ[K] I a := LinearEquiv.ofEq _ _ hRa
  let eQ : DeltaLayer p (tenJ2Op K p) a ≃ₗ[K] Q :=
    Submodule.Quotient.equiv _ _ eNum (by
      ext x
      simp only [Submodule.mem_map, Submodule.mem_comap, Submodule.coe_subtype, eNum]
      constructor
      · rintro ⟨y, hy, hEq⟩
        have hval : y.1 = x.1 := congrArg Subtype.val hEq
        rwa [← hval, ← hRa1]
      · intro hx
        set v := x.1
        have hx0 : v ∈ LinearMap.range (Δ ^ a) := by
          have hv : v ∈ I a := x.2
          rwa [← hRa] at hv
        have hx1 : v ∈ LinearMap.range (Δ ^ (a + 1)) := by rwa [hRa1]
        exact ⟨⟨v, hx0⟩, hx1, rfl⟩)
  have heQ_map : ∀ z, eQ (deltaLayerMap p (tenJ2Op K p) a z) = uQ (eQ z) := by
    intro z
    induction z using Submodule.Quotient.induction_on with
    | H v =>
      change Submodule.Quotient.mk (eNum ⟨tenJ2Op K p v.1, _⟩) =
        Submodule.Quotient.mk (uI (eNum v))
      rfl
  have huQ_pow : (uQ - 1) ^ p = 0 := by
    have hiter : ∀ (k : ℕ) (x : I a),
        ((uQ - 1) ^ k) (Submodule.Quotient.mk x) =
          Submodule.Quotient.mk (((uI - 1) ^ k) x) := by
      intro k; induction k with
      | zero => intro x; rfl
      | succ k ih =>
        intro x
        rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, ih]
        change uQ (Submodule.Quotient.mk _) - Submodule.Quotient.mk _ =
          Submodule.Quotient.mk (uI _ - _)
        rw [show uQ (Submodule.Quotient.mk (((uI - 1) ^ k) x)) =
            Submodule.Quotient.mk (uI (((uI - 1) ^ k) x)) from rfl,
          ← Submodule.Quotient.mk_sub]
        rfl
    have huI_val : ∀ (k : ℕ) (x : I a), (((uI - 1) ^ k) x).1 = ((tenJ2Op K p - 1) ^ k) x.1 := by
      intro k; induction k with
      | zero => intro x; rfl
      | succ k ih =>
        intro x
        rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, ← ih]
        rfl
    refine LinearMap.ext fun q ↦ ?_
    induction q using Submodule.Quotient.induction_on with
    | H x =>
      rw [hiter p x, LinearMap.zero_apply, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap,
        Submodule.coe_subtype, huI_val p x]
      have h1 := sub_one_pow_prime_pow (K := K) p (tenJ2Op K p) 1
      rw [pow_one] at h1
      rw [h1, ← hRa1]
      set v := x.1
      have hx' : v ∈ LinearMap.range (Δ ^ a) := by
        have hv : v ∈ I a := x.2
        rwa [← hRa] at hv
      obtain ⟨y, hy⟩ := hx'
      exact ⟨y, by rw [pow_succ', Module.End.mul_apply, hy]⟩
  -- Degree-filtration action lemmas for `tenJ2Op`.
  let y0 : BoolAlg K p := boolMon K ({⟨0, hp.pos⟩} : Finset (Fin p))
  have hy0_deg : ∀ (k : ℕ) (f : BoolAlg K p), f ∈ boolDegGe K p k →
      boolMul y0 f ∈ boolDegGe K p (k + 1) := fun k f hf U hU ↦ by
    refine Finset.sum_eq_zero fun S hS ↦ ?_
    by_cases hS0 : S = {⟨0, hp.pos⟩}
    · subst hS0
      have hsub : ({⟨0, hp.pos⟩} : Finset (Fin p)) ⊆ U := Finset.mem_powerset.mp hS
      have h1 : 1 ≤ U.card :=
        Finset.one_le_card.mpr ⟨⟨0, hp.pos⟩, hsub (Finset.mem_singleton_self _)⟩
      have hlt : (U \ {⟨0, hp.pos⟩}).card < k := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, Finset.card_singleton]; omega
      rw [hf _ hlt, mul_zero]
    · rw [show y0 S = 0 from boolMon_eq_zero_of_ne hS0, zero_mul]
  have hσ_degGe : ∀ (k : ℕ) (f : BoolAlg K p), f ∈ boolDegGe K p k →
      boolShift K p f ∈ boolDegGe K p k := fun k f hf U hU ↦ by
    apply hf; simpa using hU
  have hu_degGe : ∀ (k : ℕ) (f : BoolAlg K p), f ∈ boolDegGe K p k →
      tenJ2Op K p f ∈ boolDegGe K p k := fun k f hf ↦ by
    change boolMul (boolOne K p + y0) (boolShift K p f) ∈ boolDegGe K p k
    rw [add_boolMul, one_boolMul]
    refine Submodule.add_mem _ (hσ_degGe k f hf) ?_
    intro U hU
    exact hy0_deg k (boolShift K p f) (hσ_degGe k f hf) U (by omega)
  have hproj_u : ∀ (k : ℕ) (f : BoolAlg K p), f ∈ boolDegGe K p k →
      boolProjHomog K p k (tenJ2Op K p f) =
        uHomOp K p k (boolProjHomog K p k f) := fun k f hf ↦ by
    apply Subtype.ext; funext U
    change (if U.card = k then boolMul (boolOne K p + y0) (boolShift K p f) U else 0) = _
    rw [add_boolMul, one_boolMul, Pi.add_apply]
    by_cases hUk : U.card = k
    · have hy0z : boolMul y0 (boolShift K p f) U = 0 :=
        hy0_deg k (boolShift K p f) (hσ_degGe k f hf) U (by omega)
      simp only [hUk, ↓reduceIte, hy0z, add_zero]
      change (boolShift K p f) U =
        if (U.map (cycPerm p hp.pos).symm.toEmbedding).card = k then (boolShift K p f) U else 0
      simp [hUk]
    · simp only [hUk, ↓reduceIte]
      symm
      change (if (U.map (cycPerm p hp.pos).symm.toEmbedding).card = k then _ else 0) = 0
      simp [hUk]
  -- Descending `uQ`-invariant filtration `F k ≤ Q`.
  let mkQ_a := ((I (a + 1)).comap (I a).subtype).mkQ
  let F (k : ℕ) : Submodule K Q := ((boolDegGe K p k).comap (I a).subtype).map mkQ_a
  have hF_anti : ∀ k, F (k + 1) ≤ F k := fun k ↦
    Submodule.map_mono (Submodule.comap_mono fun f hf U hU ↦ hf U (by omega))
  have hF_inv : ∀ k, ∀ q ∈ F k, uQ q ∈ F k := by
    rintro k _ ⟨x, hx, rfl⟩
    exact ⟨uI x, hu_degGe k x.1 hx, rfl⟩
  have hFa_top : F a = ⊤ := by
    rw [eq_top_iff]
    intro q _
    induction q using Submodule.Quotient.induction_on with
    | H x => exact ⟨x, elemSym_ideal_degGe p a x.1 x.2, rfl⟩
  have hFp_bot : F p = ⊥ := by
    rw [eq_bot_iff]
    rintro _ ⟨x, hx, rfl⟩
    rw [Submodule.mem_bot]
    change Submodule.Quotient.mk x = 0
    rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, Submodule.coe_subtype]
    have hx_hom : x.1 ∈ boolHomog K p p := fun U hU ↦ by
      have hUle : U.card ≤ p := by simpa using Finset.card_le_univ U
      exact hx U (by omega)
    have hsurj := boolean_rank_surj (K := K) p (a := a + 1) (j := p - (a + 1))
      (by omega) (by omega) (by omega)
    obtain ⟨g, hg⟩ := hsurj ⟨x.1, by rw [Nat.sub_add_cancel (by omega)]; exact hx_hom⟩
    exact ⟨g.1, congrArg Subtype.val hg⟩
  -- Graded pieces `F k ⧸ F (k + 1) ≃ₗ GrHom K p a k`.
  have hGr_equiv : ∀ k,
      ∃ (e : (F k ⧸ (F (k + 1)).comap (F k).subtype) ≃ₗ[K] GrHom K p a k),
        ∀ z, e (Submodule.mapQ ((F (k + 1)).comap (F k).subtype)
          ((F (k + 1)).comap (F k).subtype) (LinearMap.restrict uQ (hF_inv k))
          (fun x hx ↦ hF_inv (k + 1) x.1 hx) z) = uGrHom K p a k (e z) := by
    intro k
    let Jk : Submodule K (I a) := (boolDegGe K p k).comap (I a).subtype
    let ψ : Jk →ₗ[K] GrHom K p a k :=
      { toFun := fun x ↦
          Submodule.Quotient.mk (⟨boolProjHomog K p k x.1.1,
            elemSym_ideal_homog p a k x.1.1 x.1.2⟩ : elemSymHom K p a k)
        map_add' := fun x y ↦ by
          rw [← Submodule.Quotient.mk_add]; congr 1; apply Subtype.ext; exact map_add _ _ _
        map_smul' := fun c x ↦ by
          rw [RingHom.id_apply, ← Submodule.Quotient.mk_smul]; congr 1; apply Subtype.ext
          exact map_smul _ _ _ }
    let πJ : Jk →ₗ[K] F k :=
      LinearMap.codRestrict (F k) (mkQ_a.comp Jk.subtype) fun x ↦ ⟨x.1, x.2, rfl⟩
    have hπJ_surj : Function.Surjective πJ := by
      rintro ⟨_, ⟨x, hx, rfl⟩⟩; exact ⟨⟨x, hx⟩, rfl⟩
    have hker_le : LinearMap.ker πJ ≤ LinearMap.ker ψ := by
      intro x hx
      rw [LinearMap.mem_ker] at hx ⊢
      have h0 : mkQ_a x.1 = 0 := congrArg Subtype.val hx
      have hx1 : x.1.1 ∈ I (a + 1) :=
        (Submodule.Quotient.mk_eq_zero ((I (a + 1)).comap (I a).subtype)).mp h0
      dsimp only [ψ, LinearMap.coe_mk, AddHom.coe_mk]
      rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, Submodule.coe_subtype]
      exact elemSym_ideal_homog p (a + 1) k x.1.1 hx1
    let φ : F k →ₗ[K] GrHom K p a k :=
      (Submodule.liftQ (LinearMap.ker πJ) ψ hker_le).comp
        (LinearMap.quotKerEquivOfSurjective πJ hπJ_surj).symm.toLinearMap
    have hφ_apply : ∀ x : Jk, φ (πJ x) = ψ x := fun x ↦ by
      dsimp only [φ, LinearMap.comp_apply, LinearEquiv.coe_coe]
      have h1 : (LinearMap.quotKerEquivOfSurjective πJ hπJ_surj).symm (πJ x) =
          Submodule.Quotient.mk x := by
        apply (LinearMap.quotKerEquivOfSurjective πJ hπJ_surj).injective
        rw [LinearEquiv.apply_symm_apply]; rfl
      rw [h1]; rfl
    have hφ_surj : Function.Surjective φ := by
      intro q
      induction q using Submodule.Quotient.induction_on with
      | H h =>
        have hdeg : h.1.1 ∈ boolDegGe K p k := fun U hU ↦ h.1.2 U (by omega)
        let x : Jk := ⟨⟨h.1.1, h.2⟩, hdeg⟩
        refine ⟨πJ x, ?_⟩
        rw [hφ_apply x]
        dsimp only [ψ, LinearMap.coe_mk, AddHom.coe_mk]
        congr 1; apply Subtype.ext; apply Subtype.ext; funext U
        change (if U.card = k then h.1.1 U else 0) = h.1.1 U
        by_cases hU : U.card = k
        · simp [hU]
        · simp [hU, h.1.2 U hU]
    have hφ_ker : LinearMap.ker φ = (F (k + 1)).comap (F k).subtype := by
      ext y
      obtain ⟨x, rfl⟩ := hπJ_surj y
      rw [LinearMap.mem_ker, hφ_apply x, Submodule.mem_comap, Submodule.coe_subtype]
      constructor
      · intro h0
        dsimp only [ψ, LinearMap.coe_mk, AddHom.coe_mk] at h0
        rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, Submodule.coe_subtype] at h0
        let h_k : BoolAlg K p := (boolProjHomog K p k x.1.1).1
        have h_k_mem1 : h_k ∈ I (a + 1) := h0
        have h_k_mema : h_k ∈ I a := hI_le h_k_mem1
        let x' : I a := ⟨x.1.1 - h_k, Submodule.sub_mem _ x.1.2 h_k_mema⟩
        have hx'_deg : x'.1 ∈ boolDegGe K p (k + 1) := fun U hU ↦ by
          by_cases hUk : U.card = k
          · simp [x', h_k, boolProjHomog, hUk]
          · have hlt : U.card < k := by omega
            have hx0 : x.1.1 U = 0 := x.2 U hlt
            simp [x', h_k, boolProjHomog, hUk, hx0]
        refine ⟨x', hx'_deg, ?_⟩
        change Submodule.Quotient.mk x' = Submodule.Quotient.mk x.1
        rw [Submodule.Quotient.eq]
        change x'.1 - x.1.1 ∈ I (a + 1)
        have : x'.1 - x.1.1 = -h_k := by dsimp [x']; abel
        rw [this]; exact Submodule.neg_mem _ h_k_mem1
      · rintro ⟨x', hx', hEq⟩
        dsimp only [ψ, LinearMap.coe_mk, AddHom.coe_mk]
        rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, Submodule.coe_subtype]
        have hdiff : x'.1 - x.1.1 ∈ I (a + 1) :=
          (Submodule.Quotient.eq ((I (a + 1)).comap (I a).subtype)).mp hEq
        have hproj_diff : (boolProjHomog K p k (x'.1 - x.1.1)).1 ∈ I (a + 1) :=
          elemSym_ideal_homog p (a + 1) k _ hdiff
        have hproj_x' : (boolProjHomog K p k x'.1).1 = 0 := by
          funext U
          change (if U.card = k then x'.1 U else 0) = 0
          by_cases hUk : U.card = k
          · have hx'0 : x'.1 U = 0 := hx' U (by omega)
            simp [hUk, hx'0]
          · simp [hUk]
        have heq : (boolProjHomog K p k (x'.1 - x.1.1)).1 = -(boolProjHomog K p k x.1.1).1 := by
          rw [map_sub, Submodule.coe_sub, hproj_x', zero_sub]
        rw [heq] at hproj_diff
        have hmem : (boolProjHomog K p k x.1.1).1 ∈ I (a + 1) := by
          simpa using Submodule.neg_mem _ hproj_diff
        exact hmem
    let e := (Submodule.quotEquivOfEq _ _ hφ_ker.symm).trans
      (LinearMap.quotKerEquivOfSurjective φ hφ_surj)
    refine ⟨e, fun z ↦ ?_⟩
    induction z using Submodule.Quotient.induction_on with
    | H y =>
      obtain ⟨x, rfl⟩ := hπJ_surj y
      let ux : Jk := ⟨uI x.1, hu_degGe k x.1.1 x.2⟩
      have hstep : LinearMap.restrict uQ (hF_inv k) (πJ x) = πJ ux := rfl
      change φ (LinearMap.restrict uQ (hF_inv k) (πJ x)) = uGrHom K p a k (φ (πJ x))
      rw [hstep, hφ_apply ux, hφ_apply x]
      change Submodule.Quotient.mk
          (⟨boolProjHomog K p k (tenJ2Op K p x.1.1),
            elemSym_ideal_homog p a k _ (hu_inv a (by omega) x.1.1 x.1.2)⟩ : elemSymHom K p a k) =
        Submodule.Quotient.mk
          (⟨uHomOp K p k (boolProjHomog K p k x.1.1),
            boolShift_preserves_elemSymHom p a k _
              (elemSym_ideal_homog p a k x.1.1 x.1.2)⟩ : elemSymHom K p a k)
      congr 1; apply Subtype.ext
      exact hproj_u k x.1.1 x.2
  -- Step 3A: For `a + 2 ≤ k ≤ p`, `p * finrank (ker ((uQ - 1)|_{F k})) ≤ finrank (F k)`.
  have hstep_dim_ker : ∀ k : ℕ,
      finrank K (LinearMap.ker (LinearMap.restrict uQ (hF_inv k) - 1)) ≤
        finrank K (LinearMap.ker (LinearMap.restrict uQ (hF_inv (k + 1)) - 1)) +
          finrank K (LinearMap.ker (uGrHom K p a k - 1)) ∧
      finrank K (F k) = finrank K (F (k + 1)) + finrank K (GrHom K p a k) := by
    intro k
    let W : Submodule K (F k) := (F (k + 1)).comap (F k).subtype
    let uFk : Module.End K (F k) := LinearMap.restrict uQ (hF_inv k)
    have hW_inv : ∀ w ∈ W, (uFk - 1) w ∈ W := fun w hw ↦
      Submodule.sub_mem _ (hF_inv (k + 1) w.1 hw) hw
    have hker_le := finrank_ker_le_add_quot (uFk - 1) W hW_inv
    dsimp only at hker_le
    let eW : W ≃ₗ[K] F (k + 1) :=
      { toFun := fun w ↦ ⟨w.1.1, w.2⟩
        invFun := fun y ↦ ⟨⟨y.1, hF_anti k y.2⟩, y.2⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    have hkerW : finrank K (LinearMap.ker (LinearMap.restrict (uFk - 1) hW_inv)) =
        finrank K (LinearMap.ker (LinearMap.restrict uQ (hF_inv (k + 1)) - 1)) := by
      let eK : LinearMap.ker (LinearMap.restrict (uFk - 1) hW_inv) ≃ₗ[K]
          LinearMap.ker (LinearMap.restrict uQ (hF_inv (k + 1)) - 1) :=
        { toFun := fun x ↦ ⟨eW x.1, Subtype.ext (congrArg (fun z : W ↦ z.1.1)
            (LinearMap.mem_ker.mp x.2))⟩
          invFun := fun y ↦ ⟨eW.symm y.1, by
            have hy : uQ y.1.1 - y.1.1 = 0 := congrArg (Subtype.val : F (k + 1) → Q) y.2
            exact Subtype.ext (Subtype.ext hy)⟩
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      exact eK.finrank_eq
    obtain ⟨eGr, heGr⟩ := hGr_equiv k
    have hkerGr : finrank K (LinearMap.ker (Submodule.mapQ W W (uFk - 1)
          (fun x hx ↦ hW_inv x hx))) =
        finrank K (LinearMap.ker (uGrHom K p a k - 1)) := by
      have hmap_sub : ∀ z, eGr (Submodule.mapQ W W (uFk - 1)
          (fun x hx ↦ hW_inv x hx) z) = (uGrHom K p a k - 1) (eGr z) := by
        intro z
        induction z using Submodule.Quotient.induction_on with
        | H y =>
          have h1 := heGr (Submodule.Quotient.mk y)
          change eGr (Submodule.Quotient.mk (uFk y - y)) = uGrHom K p a k (eGr _) - eGr _
          rw [Submodule.Quotient.mk_sub, map_sub]
          exact congrArg (· - eGr (Submodule.Quotient.mk y)) h1
      let eK : LinearMap.ker (Submodule.mapQ W W (uFk - 1) (fun x hx ↦ hW_inv x hx)) ≃ₗ[K]
          LinearMap.ker (uGrHom K p a k - 1) :=
        { toFun := fun x ↦ ⟨eGr x.1, by
            rw [LinearMap.mem_ker, ← hmap_sub, LinearMap.mem_ker.mp x.2, map_zero]⟩
          invFun := fun y ↦ ⟨eGr.symm y.1, by
            rw [LinearMap.mem_ker]; apply eGr.injective
            rw [hmap_sub, eGr.apply_symm_apply, map_zero, LinearMap.mem_ker.mp y.2]⟩
          map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _)
          map_smul' := fun _ _ ↦ Subtype.ext (map_smul _ _ _)
          left_inv := fun x ↦ Subtype.ext (eGr.symm_apply_apply _)
          right_inv := fun y ↦ Subtype.ext (eGr.apply_symm_apply _) }
      exact eK.finrank_eq
    have hdim_split : finrank K (F k ⧸ W) + finrank K W = finrank K (F k) :=
      Submodule.finrank_quotient_add_finrank W
    rw [eW.finrank_eq, eGr.finrank_eq] at hdim_split
    rw [hkerW, hkerGr] at hker_le
    exact ⟨hker_le, by omega⟩
  have hbound_ge : ∀ (m k : ℕ), k = p - m → m ≤ p - (a + 2) →
      p * finrank K (LinearMap.ker (LinearMap.restrict uQ (hF_inv k) - 1)) ≤ finrank K (F k) := by
    intro m
    induction m with
    | zero =>
      intro k hk _
      have hkp : k = p := by omega
      clear hk
      subst k
      have _ : Subsingleton (F p) := by rw [hFp_bot]; infer_instance
      have h0 : finrank K (F p) = 0 := Module.finrank_zero_of_subsingleton
      have hk0 : finrank K (LinearMap.ker (LinearMap.restrict uQ (hF_inv p) - 1)) = 0 :=
        Module.finrank_zero_of_subsingleton
      rw [h0, hk0, mul_zero]
    | succ m ih =>
      intro k hk hm
      have hih := ih (k + 1) (by omega) (by omega)
      have hka2 : a + 2 ≤ k := by omega
      have hkp : k < p := by omega
      obtain ⟨hker_le, hdim_split⟩ := hstep_dim_ker k
      have hfree_a := uElemSymHom_free (K := K) p (b := a) (k := k) (by omega) (by omega) hkp
      have hfree_a1 := uElemSymHom_free (K := K) p (b := a + 1) (k := k) (by omega) (by omega) hkp
      let W_hom : Submodule K (elemSymHom K p a k) :=
        (elemSymHom K p (a + 1) k).comap (elemSymHom K p a k).subtype
      have hW_hom_inv : ∀ w ∈ W_hom, uElemSymHom K p a k w ∈ W_hom := fun w hw ↦
        boolShift_preserves_elemSymHom p (a + 1) k w.1 hw
      have hfree_Whom : ∀ c, c ≠ p →
          blockCount (LinearMap.restrict (uElemSymHom K p a k) hW_hom_inv) c = 0 := by
        let eWhom : W_hom ≃ₗ[K] elemSymHom K p (a + 1) k :=
          { toFun := fun w ↦ ⟨w.1.1, w.2⟩
            invFun := fun y ↦ ⟨⟨y.1, hI_le y.2⟩, y.2⟩
            map_add' := fun _ _ ↦ rfl
            map_smul' := fun _ _ ↦ rfl
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl }
        intro c hc
        rw [blockCount_conj' _ (uElemSymHom K p (a + 1) k) eWhom (fun _ ↦ rfl) c]
        exact hfree_a1 c hc
      have hGr_free := (free_quotient_of_free_sub (uElemSymHom K p a k) hp.one_le
        (uElemSymHom_sub_one_pow p a k) W_hom hW_hom_inv hfree_a hfree_Whom).2
      have hGr_free' : p * finrank K (LinearMap.ker (uGrHom K p a k - 1)) =
          finrank K (GrHom K p a k) := hGr_free
      calc p * finrank K (LinearMap.ker (LinearMap.restrict uQ (hF_inv k) - 1))
          ≤ p * (finrank K (LinearMap.ker (LinearMap.restrict uQ (hF_inv (k + 1)) - 1)) +
              finrank K (LinearMap.ker (uGrHom K p a k - 1))) :=
            Nat.mul_le_mul_left p hker_le
        _ = p * finrank K (LinearMap.ker (LinearMap.restrict uQ (hF_inv (k + 1)) - 1)) +
              p * finrank K (LinearMap.ker (uGrHom K p a k - 1)) := mul_add _ _ _
        _ ≤ finrank K (F (k + 1)) + finrank K (GrHom K p a k) := by
            rw [hGr_free']; exact Nat.add_le_add_right hih _
        _ = finrank K (F k) := hdim_split.symm
  have hbound_a2 : p * finrank K (LinearMap.ker (LinearMap.restrict uQ (hF_inv (a + 2)) - 1)) ≤
      finrank K (F (a + 2)) := hbound_ge (p - (a + 2)) (a + 2) (by omega) le_rfl
  obtain ⟨ha1_dim, ha1_ker, ha_dim⟩ := uGrHom_a1_and_a (K := K) p ha
  -- Step 3D (Trace Obstruction): `ker (uQ - 1) ≤ F (a + 1)`.
  have hker_le_Fa1 : LinearMap.ker (uQ - 1) ≤ F (a + 1) := by
    intro q hq
    induction q using Submodule.Quotient.induction_on with
    | H x =>
      obtain ⟨g, hg⟩ := x.2
      have hproj_a : (boolProjHomog K p a x.1).1 = g ∅ • elemSym K p a := by
        rw [← show boolMul (elemSym K p a) g = x.1 from hg]
        exact elemSym_ideal_proj_same p a g
      have hg0 : g ∅ = 0 := by
        have hux : (tenJ2Op K p - 1) x.1 ∈ I (a + 1) := by
          rw [LinearMap.mem_ker] at hq
          have hq' : Submodule.Quotient.mk (uI x) - Submodule.Quotient.mk x = (0 : Q) := hq
          rw [← Submodule.Quotient.mk_sub, Submodule.Quotient.mk_eq_zero] at hq'
          exact hq'
        let f_rest : BoolAlg K p := x.1 - g ∅ • elemSym K p a
        have hf_rest_deg : f_rest ∈ boolDegGe K p (a + 1) := fun U hU ↦ by
          by_cases hUa : U.card = a
          · have h1 := congrFun hproj_a U
            simp only [boolProjHomog, LinearMap.coe_mk, AddHom.coe_mk, hUa, ↓reduceIte] at h1
            simp [f_rest, h1]
          · have hlt : U.card < a := by omega
            have hx0 : x.1 U = 0 := elemSym_ideal_degGe p a x.1 x.2 U hlt
            simp [f_rest, hx0, elemSym, hUa]
        have hproj_ux : (boolProjHomog K p (a + 1) ((tenJ2Op K p - 1) x.1)).1 =
            g ∅ • boolMul y0 (elemSym K p a) +
              (boolShift K p - 1) (boolProjHomog K p (a + 1) f_rest).1 := by
          have hx_split : x.1 = g ∅ • elemSym K p a + f_rest := by dsimp [f_rest]; abel
          rw [hx_split, map_add, map_add, Submodule.coe_add]
          congr 1
          · rw [map_smul, map_smul, SetLike.val_smul]
            congr 1
            have hua : (tenJ2Op K p - 1) (elemSym K p a) = boolMul y0 (elemSym K p a) := by
              change boolMul (boolOne K p + y0) (boolShift K p (elemSym K p a)) - elemSym K p a = _
              rw [boolShift_elemSym, add_boolMul, one_boolMul, add_sub_cancel_left]
            rw [hua]
            have hhom : boolMul y0 (elemSym K p a) ∈ boolHomog K p (a + 1) := by
              rw [add_comm]
              refine boolMul_mem_boolHomog (fun S hS ↦ ?_) (elemSym_mem_boolHomog p a)
              exact boolMon_eq_zero_of_ne (fun h ↦ hS (by rw [h, Finset.card_singleton]))
            funext U
            change (if U.card = a + 1 then boolMul y0 (elemSym K p a) U else 0) = _
            by_cases hU : U.card = a + 1
            · simp [hU]
            · simp [hU, hhom U hU]
          · rw [LinearMap.sub_apply, Module.End.one_apply, map_sub, Submodule.coe_sub]
            have h1 := hproj_u (a + 1) f_rest hf_rest_deg
            rw [congrArg Subtype.val h1]
            rfl
        obtain ⟨k_elt, hk_elt⟩ := elemSym_ideal_homog p (a + 1) (a + 1) _ hux
        have hrhs : (boolProjHomog K p (a + 1) ((tenJ2Op K p - 1) x.1)).1 =
            k_elt ∅ • elemSym K p (a + 1) := by
          have hself : (boolProjHomog K p (a + 1)
              (boolProjHomog K p (a + 1) ((tenJ2Op K p - 1) x.1)).1).1 =
              (boolProjHomog K p (a + 1) ((tenJ2Op K p - 1) x.1)).1 := by
            funext U
            change (if U.card = a + 1 then
                (if U.card = a + 1 then ((tenJ2Op K p - 1) x.1) U else 0) else 0) =
              (if U.card = a + 1 then ((tenJ2Op K p - 1) x.1) U else 0)
            by_cases hU : U.card = a + 1 <;> simp [hU]
          rw [← hself, ← show boolMul (elemSym K p (a + 1)) k_elt = _ from hk_elt]
          exact elemSym_ideal_proj_same p (a + 1) k_elt
        exact tenJ2Op_trace_obstruction p ha (g ∅) (k_elt ∅)
          (boolProjHomog K p (a + 1) f_rest).1 (hproj_ux.symm.trans hrhs)
      refine ⟨x, fun U hU ↦ ?_, rfl⟩
      by_cases hUa : U.card = a
      · have h1 := congrFun hproj_a U
        simp only [boolProjHomog, LinearMap.coe_mk, AddHom.coe_mk, hUa, ↓reduceIte, hg0,
          zero_smul, Pi.zero_apply] at h1
        exact h1
      · exact elemSym_ideal_degGe p a x.1 x.2 U (by omega)
  -- Step 3E: Combine `hbound_a2`, `ha1_dim`, `ha1_ker`, `ha_dim`, and `hker_le_Fa1`.
  obtain ⟨hker_a1_le, hdim_Fa1_raw⟩ := hstep_dim_ker (a + 1)
  change finrank K (LinearMap.ker (LinearMap.restrict uQ (hF_inv (a + 1)) - 1)) ≤
      finrank K (LinearMap.ker (LinearMap.restrict uQ (hF_inv (a + 2)) - 1)) +
        finrank K (LinearMap.ker (uGrHom K p a (a + 1) - 1)) at hker_a1_le
  change finrank K (F (a + 1)) = finrank K (F (a + 2)) +
      finrank K (GrHom K p a (a + 1)) at hdim_Fa1_raw
  obtain ⟨_, hdim_Fa_raw⟩ := hstep_dim_ker a
  have hkerQ_le : finrank K (LinearMap.ker (uQ - 1)) ≤
      finrank K (LinearMap.ker (LinearMap.restrict uQ (hF_inv (a + 1)) - 1)) := by
    let ι : LinearMap.ker (uQ - 1) →ₗ[K]
        LinearMap.ker (LinearMap.restrict uQ (hF_inv (a + 1)) - 1) :=
      { toFun := fun x ↦ ⟨⟨x.1, hker_le_Fa1 x.2⟩, Subtype.ext (LinearMap.mem_ker.mp x.2)⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    have hι_inj : Function.Injective ι := fun x y h ↦
      Subtype.ext (congrArg (fun z : LinearMap.ker (LinearMap.restrict uQ (hF_inv (a + 1)) - 1) ↦
        z.1.1) h)
    exact LinearMap.finrank_le_finrank_of_injective hι_inj
  have hdim_Q : finrank K Q = finrank K (F (a + 1)) + 1 := by
    rw [hFa_top, finrank_top, ha_dim] at hdim_Fa_raw
    exact hdim_Fa_raw
  have hdim_Fa1 : finrank K (F (a + 1)) = finrank K (F (a + 2)) + (p - 1) := by
    rw [ha1_dim] at hdim_Fa1_raw
    exact hdim_Fa1_raw
  have hmul_Q : p * finrank K (LinearMap.ker (uQ - 1)) ≤ finrank K Q := by
    have hk1 : finrank K (LinearMap.ker (uQ - 1)) ≤
        finrank K (LinearMap.ker (LinearMap.restrict uQ (hF_inv (a + 2)) - 1)) + 1 :=
      calc finrank K (LinearMap.ker (uQ - 1))
          ≤ finrank K (LinearMap.ker (LinearMap.restrict uQ (hF_inv (a + 1)) - 1)) := hkerQ_le
        _ ≤ finrank K (LinearMap.ker (LinearMap.restrict uQ (hF_inv (a + 2)) - 1)) +
              finrank K (LinearMap.ker (uGrHom K p a (a + 1) - 1)) := hker_a1_le
        _ ≤ finrank K (LinearMap.ker (LinearMap.restrict uQ (hF_inv (a + 2)) - 1)) + 1 :=
            Nat.add_le_add_left ha1_ker _
    have hmul : p * finrank K (LinearMap.ker (uQ - 1)) ≤
        p * finrank K (LinearMap.ker (LinearMap.restrict uQ (hF_inv (a + 2)) - 1)) + p := by
      calc p * finrank K (LinearMap.ker (uQ - 1))
          ≤ p * (finrank K (LinearMap.ker (LinearMap.restrict uQ (hF_inv (a + 2)) - 1)) + 1) :=
            Nat.mul_le_mul_left p hk1
        _ = p * finrank K (LinearMap.ker (LinearMap.restrict uQ (hF_inv (a + 2)) - 1)) + p := by
            ring
    have hp1 : 1 ≤ p := hp.one_le
    omega
  intro c hc
  rw [blockCount_conj' _ uQ eQ heQ_map c]
  exact blockCount_eq_zero_of_mul_finrank_ker_le huQ_pow hp.one_le hmul_Q c hc

/-- **Theorem 2 (`Ten_{C_p}^{C_{p²}}(J_2)`)** (`results/half-spin-oddp-adams-extend-r2.md` §3,
Theorem R2.2, `3bb4c16`; verified in `results/half-spin-oddp-adams-factcheck-extend-r2.md` row 3,
`3bb4c16`, and independently rechecked in `results/half-spin-oddp-tx-referee.md` §2, `87c68b4`):
for every odd prime `p` and every field `K` of characteristic `p`, the only non-`p`-divisible
Jordan block of `tenJ2Op K p` is a single block of size `p² - p + 2`. -/
theorem theorem2_ten_J2_blockCount (p : ℕ) [Fact p.Prime] [CharP K p] (hp_odd : Odd p)
    (c : ℕ) (hc : ¬ p ∣ c) :
    blockCount (tenJ2Op K p) c = if c = p ^ 2 - p + 2 then 1 else 0 := by
  have hp : p.Prime := Fact.out
  have hp3 : 3 ≤ p := by
    have h2 := hp.two_le
    rcases hp_odd with ⟨t, ht⟩
    omega
  have hsq : p * (p - 1) + p = p ^ 2 := by
    rw [sq, ← Nat.mul_add_one, Nat.sub_add_cancel hp.one_le]
  have htarget : p ^ 2 - p + 2 = p * (p - 1) + 2 := by omega
  let a := c / p
  let s := c % p
  have hc_eq : c = p * a + s := (Nat.div_add_mod c p).symm
  have hs_lt : s < p := Nat.mod_lt c hp.pos
  have hs1 : 1 ≤ s := by
    by_contra h0
    have : s = 0 := by omega
    exact hc (by rw [hc_eq, this, add_zero]; exact dvd_mul_right p a)
  rw [hc_eq, ← deltaLayer_blockCount p (tenJ2Op_isUnipotent p) a hs1 (by omega)]
  by_cases ha_lt : a ≤ p - 2
  · rw [tenJ2Op_lower_layer_free p ha_lt s (by omega)]
    have hne : p * a + s ≠ p ^ 2 - p + 2 := by
      rw [htarget]
      have hle : p * a + p ≤ p * (p - 1) := by
        have : p * (a + 1) ≤ p * (p - 1) := Nat.mul_le_mul_left p (by omega)
        rw [mul_add, mul_one] at this; exact this
      omega
    simp [hne]
  · by_cases ha_eq : a = p - 1
    · rw [ha_eq, tenJ2Op_top_layer p s, blockCount_jordanBlock K (by omega : 0 < 2) s]
      by_cases hs2 : s = 2
      · have h1 : p * (p - 1) + 2 = p ^ 2 - p + 2 := htarget.symm
        simp [hs2, h1]
      · have hne : p * (p - 1) + s ≠ p ^ 2 - p + 2 := by rw [htarget]; omega
        simp [hs2, hne]
    · have ha_ge : p ≤ a := by omega
      have hpa : p ^ 2 ≤ p * a := by rw [sq]; exact Nat.mul_le_mul_left p ha_ge
      have hgt : p ^ 2 < p * a + s := by omega
      rw [deltaLayer_blockCount p (tenJ2Op_isUnipotent p) a hs1 (by omega),
        blockCount_eq_zero_of_sub_one_pow_eq_zero (tenJ2Op_sub_one_pow_sq p) hgt]
      have hne : p * a + s ≠ p ^ 2 - p + 2 := by rw [htarget]; omega
      simp [hne]

/-- **Theorem 2 (`SameModIp` form)**: for every odd prime `p` and field `K` of characteristic `p`,
`Ten_{C_p}^{C_{p²}}(J_2) ≡ J_{p² - p + 2} (mod I_p)`. -/
theorem theorem2_ten_J2 (p : ℕ) [Fact p.Prime] [CharP K p] (hp_odd : Odd p) :
    SameModIp p (tenJ2Op K p) (jordanBlock K (p ^ 2 - p + 2)) := by
  intro c hc
  rw [theorem2_ten_J2_blockCount p hp_odd c hc, blockCount_jordanBlock K (by omega) c]

end Theorem2

end OddPJordan
