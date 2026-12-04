module

public import OddPBarrier.Restriction
public import Mathlib.LinearAlgebra.Matrix.ToLin

set_option linter.style.header false

/-!
# Barrier B-A (Lie-Algebra / Primitive-Hopf Filter) and Gysin Offset Arithmetic

Formalizes verified obstructions from the odd-characteristic half-spin investigation:

1. **Graded `c_1`-string offset parity** (`results/half-spin-oddp-lefschetz-note.md` §2, `55b3c39`;
   verified in `results/proof-barrier-investigation-check.md` §4, `c8db08b`):
   * **`graded_block_offset_parity`**: for a graded `c_1`-string of length `m` starting at weight
     `w` inside `Λ^a(J_d)`, its offset `o = 2w + m - 1 - a(d - 1)` satisfies
     `o ≡ m - (a(d - 1) + 1) (mod 2)`. When `d` is even, centered strings (`o = 0`) necessarily
     satisfy the target parity `m ≡ a + 1 (mod 2)`, while wrong-parity strings have odd offset.
   * **`extWeight`, `extWeightSubspace`, `derivationExt_shift_mem_weightSubspace`,
     `graded_string_top_bottom_weight`**: links `gradedOffset` directly to the weight grading on
     `⋀[K]^a (Fin d → K)` under `derivationExt a (shift K d)`, showing `D` lowers weight by `1`.

2. **Gysin offset arithmetic** (`results/proof-barrier-investigation.md` Row 5, `c8db08b`; verified
   in `results/proof-barrier-investigation-check.md` C10, `c8db08b`):
   * **`gysin_offset_arithmetic`**: in the Gysin exact sequence
     `0 → Λ^p(J_{d - 1})[+p] → Λ^p(J_d) → Λ^(p - 1)(J_{d - 1})[+(p - 1)] → 0`,
     centered blocks of the sub `Λ^p(J_{d - 1})` sit at offset `+p` and centered blocks of the
     quotient `Λ^(p - 1)(J_{d - 1})` sit at offset `p - d`. At `(p, d) = (5, 12)` and `(3, 14)`,
     the quotient offsets `-7` and `-11` are not divisible by `p`, showing the split sequence
     violates Conjecture A and naive split-Gysin induction fails.
   * Note: only Row 5's verified offset arithmetic is formalized here; Rows 1, 3, 4, and 6 of
     `results/proof-barrier-investigation.md` were refuted, overclaimed, or unsupported in
     `results/proof-barrier-investigation-check.md` (C1–C15) and are intentionally excluded.

3. **General Lie derivation structure**:
   * **`derivationExt_pow_prime`**: in characteristic `p` (prime),
     `(derivationExt r N) ^ p = derivationExt r (N ^ p)` for every `r` and every endomorphism `N`.
   * **`derivationExtHodgeEquiv`, `blockCount_one_add_derivationExt_sub`**: sign-free Hodge
     duality `⋀^r (Fin d → K) ≃ₗ ⋀^(d - r) (Fin d → K)` intertwining `derivationExt r (shift K d)`
     and `derivationExt (d - r) (shift K d)` for all `r ≤ d` and all fields `K`.

4. **Barrier B-A (Lie-algebra / primitive-Hopf filter)**
   (`papers/oddp-parity-note/oddp-parity-note.md` §7, `a392de0`;
   `results/half-spin-oddp-tx-referee.md` §5, `87c68b4`;
   `results/half-spin-oddp-lefschetz-note.md` §2, `55b3c39`):
   * **`barrier_BA_lie_fails_char3`**: over any field `K` of characteristic `3`, on `Λ^3(K^6)`:
     - the Lie derivation `D = derivationExt 3 (shift K 6)` satisfies `D ^ 7 = 0` and has exact
       Jordan type `2 J_7 ⊕ J_6` (`blockCount (1 + D) 7 = 2`, `blockCount (1 + D) 6 = 1`, all
       other counts `0`), violating the parity law `P(6)` in odd degree `3`
       (`¬ HasParity 3 (1 + D) 0`);
     - meanwhile, the group-like action `U = extMap 3 (jordanBlock K 6)` satisfies `1 ≤ rankSeq U 7`
       while `rankSeq (1 + D) 7 = 0`, so `1 + D` and `U` have genuinely different Jordan types.
   * **`barrier_BA_lie_halfSpin_equal_J8_char3`**: over any field `K` of characteristic `3`, on
     `J_8`, the Lie half-spin modules `Λ^ev(J_8)` and `Λ^odd(J_8)` under
     `1 + derivationExt _ (shift K 8)` have identical Jordan type `4 J_1 ⊕ 2 J_8 ⊕ 12 J_9` and are
     isomorphic as `K[D]`-modules (`S⁺ ≅ S⁻` under the primitive Hopf action, whereas the group
     action separates `S⁺` and `S⁻` on `J_8 = J_{3^2 - 1}`).
   Thus any proof of `P(d)` or `(S)` that transfers verbatim to the primitive Hopf algebra
   `K[D]/(D^q)` is blocked.
-/

@[expose] public section

namespace OddPBarrier

open Module SpinJordan

section OffsetArithmetic

/-- The offset `o(w, m; a, d) = 2w + m - 1 - a(d - 1)` of a graded `c_1`-string of length `m`
starting at weight `w` inside `Λ^a(J_d)` (`results/half-spin-oddp-lefschetz-note.md` §2,
`55b3c39`). -/
def gradedOffset (w m a d : ℤ) : ℤ :=
  2 * w + m - 1 - a * (d - 1)

/-- **Graded `c_1`-string offset parity** (`results/half-spin-oddp-lefschetz-note.md` §2, `55b3c39`;
verified in `results/proof-barrier-investigation-check.md` §4, `c8db08b`):
`o(w, m; a, d) ≡ m - (a * (d - 1) + 1) [ZMOD 2]`.
In particular, when `d` is even, `o` is even iff `m` and `a + 1` have the same parity. -/
theorem graded_block_offset_parity (w m a d : ℤ) :
    gradedOffset w m a d ≡ m - (a * (d - 1) + 1) [ZMOD 2] ∧
      (Even d → (Even (gradedOffset w m a d) ↔ (m % 2 = (a + 1) % 2))) := by
  refine ⟨?_, ?_⟩
  · rw [Int.modEq_iff_dvd]
    refine ⟨-w, ?_⟩
    dsimp [gradedOffset]
    ring
  · rintro ⟨k, rfl⟩
    dsimp [gradedOffset]
    have hlin : 2 * w + m - 1 - a * (k + k - 1) = 2 * (w - a * k) + m + a - 1 := by ring
    rw [hlin]
    constructor
    · rintro ⟨t, ht⟩
      omega
    · intro hmod
      exact ⟨w - a * k + (m + a - 1) / 2, by omega⟩

/-- **Gysin offset arithmetic** (`results/proof-barrier-investigation.md` Row 5, `c8db08b`; verified
in `results/proof-barrier-investigation-check.md` C10, `c8db08b`):
1. A centered string in the Gysin sub `Λ^p(J_{d - 1})` (`gradedOffset w m p (d - 1) = 0`), shifted
   in weight by `+p`, sits at offset `+p` inside `Λ^p(J_d)`.
2. A centered string in the Gysin quotient `Λ^(p - 1)(J_{d - 1})`
   (`gradedOffset w m (p - 1) (d - 1) = 0`), shifted in weight by `+(p - 1)`, sits at offset
   `p - d` inside `Λ^p(J_d)`.
3. At the verified witness pairs `(p, d) = (5, 12)` and `(3, 14)`, the quotient offsets `-7` and
   `-11` are not divisible by `p`. -/
theorem gysin_offset_arithmetic (w m p d : ℤ) :
    (gradedOffset w m p (d - 1) = 0 → gradedOffset (w + p) m p d = p) ∧
    (gradedOffset w m (p - 1) (d - 1) = 0 → gradedOffset (w + (p - 1)) m p d = p - d) ∧
    ¬ ((5 : ℤ) ∣ (5 - 12 : ℤ)) ∧
    ¬ ((3 : ℤ) ∣ (3 - 14 : ℤ)) := by
  refine ⟨fun hsub ↦ ?_, fun hquot ↦ ?_, by decide, by decide⟩
  · dsimp [gradedOffset] at hsub ⊢
    linarith
  · dsimp [gradedOffset] at hquot ⊢
    linarith

end OffsetArithmetic

section WeightGradingAndHodge

variable {K : Type*} [Field K]

/-- Weight `∑ i ∈ S, i` of a basis subset `S` of `⋀^a (Fin d → K)`. -/
def extWeight {d a : ℕ} (S : Set.powersetCard (Fin d) a) : ℕ :=
  ∑ i ∈ S.1, i.1

/-- The weight-`w` homogeneous subspace of `⋀[K]^a (Fin d → K)`. -/
noncomputable def extWeightSubspace (K : Type*) [Field K] (a d w : ℕ) :
    Submodule K (⋀[K]^a (Fin d → K)) :=
  Submodule.span K
    ((fun S ↦ (Pi.basisFun K (Fin d)).exteriorPower a S) ''
      {S : Set.powersetCard (Fin d) a | extWeight S = w})

/-- Subset obtained from `S` by replacing `x ∈ S` with `x - m ∉ S` (`1 ≤ m ≤ x`). -/
def shiftPowSubset {d a m : ℕ} (hm : 1 ≤ m) (S : Set.powersetCard (Fin d) a) (x : Fin d)
    (hx : x ∈ S.1) (hmx : m ≤ x.1) (hnot : (⟨x.1 - m, by omega⟩ : Fin d) ∉ S.1) :
    Set.powersetCard (Fin d) a :=
  ⟨insert ⟨x.1 - m, by omega⟩ (S.1.erase x), by
    change (insert (⟨x.1 - m, by omega⟩ : Fin d) (S.1.erase x)).card = a
    have hnot' : (⟨x.1 - m, by omega⟩ : Fin d) ∉ S.1.erase x :=
      fun h ↦ hnot (Finset.mem_of_mem_erase h)
    rw [Finset.card_insert_of_notMem hnot', Finset.card_erase_of_mem hx, S.2]
    have hpos : 1 ≤ S.1.card := Finset.one_le_card.mpr ⟨x, hx⟩
    have : 1 ≤ a := by rw [← S.2]; exact hpos
    omega⟩

/-- Number of elements of `S` strictly between `x - m` and `x` (the permutation sign exponent
when moving `x` down by `m` inside an increasing wedge). -/
def shiftSwapCount {d a : ℕ} (m : ℕ) (S : Set.powersetCard (Fin d) a) (x : Fin d) : ℕ :=
  (S.1.filter fun y ↦ x.1 - m < y.1 ∧ y.1 < x.1).card

lemma extWeight_shiftPowSubset {d a m : ℕ} (hm : 1 ≤ m) (S : Set.powersetCard (Fin d) a)
    (x : Fin d) (hx : x ∈ S.1) (hmx : m ≤ x.1)
    (hnot : (⟨x.1 - m, by omega⟩ : Fin d) ∉ S.1) :
    extWeight (shiftPowSubset hm S x hx hmx hnot) + m = extWeight S := by
  dsimp [extWeight, shiftPowSubset]
  have hnot' : (⟨x.1 - m, by omega⟩ : Fin d) ∉ S.1.erase x :=
    fun h ↦ hnot (Finset.mem_of_mem_erase h)
  rw [Finset.sum_insert hnot']
  have hsum := Finset.add_sum_erase S.1 (fun i : Fin d ↦ i.1) hx
  dsimp at hsum ⊢
  omega

private lemma shift_pow_basis {d m : ℕ} (i : Fin d) :
    (shift K d ^ m) (Pi.basisFun K (Fin d) i) =
      if h : m ≤ i.1 then Pi.basisFun K (Fin d) ⟨i.1 - m, by omega⟩ else 0 := by
  funext j
  rw [shift_pow_apply]
  simp only [Pi.basisFun_apply]
  by_cases hi : m ≤ i.1
  · simp only [hi, ↓reduceDIte]
    by_cases hlt : j.1 + m < d
    · simp only [hlt, ↓reduceDIte]
      by_cases hji : j.1 + m = i.1
      · have h1 : (⟨j.1 + m, hlt⟩ : Fin d) = i := Fin.ext hji
        have h2 : j = ⟨i.1 - m, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [h1, h2, Pi.single_eq_same, Pi.single_eq_same]
      · have h1 : (⟨j.1 + m, hlt⟩ : Fin d) ≠ i := fun h ↦ hji (congrArg Fin.val h)
        have h2 : j ≠ ⟨i.1 - m, by omega⟩ := fun h ↦
          hji (by have := congrArg Fin.val h; dsimp at this; omega)
        rw [Pi.single_eq_of_ne h1, Pi.single_eq_of_ne h2]
    · simp only [hlt, ↓reduceDIte]
      have h2 : j ≠ ⟨i.1 - m, by omega⟩ := fun h ↦ by
        have := congrArg Fin.val h; dsimp at this; have := i.2; omega
      rw [Pi.single_eq_of_ne h2]
  · simp only [hi, ↓reduceDIte, Pi.zero_apply]
    split_ifs with hlt
    · have h1 : (⟨j.1 + m, hlt⟩ : Fin d) ≠ i := fun h ↦ by
        have := congrArg Fin.val h; dsimp at this; omega
      rw [Pi.single_eq_of_ne h1]
    · rfl

private def bubbleFun {d a : ℕ} (e : Fin a → Fin d) (j : Fin a) (y : Fin d)
    (k : ℕ) (_ : k ≤ j.1) : Fin a → Fin d := fun i ↦
  if i.1 = j.1 - k then y
  else if j.1 - k < i.1 ∧ i.1 ≤ j.1 then e ⟨i.1 - 1, by omega⟩
  else e i

private lemma ιMulti_bubbleFun {d a : ℕ} (b : Fin d → (Fin d → K)) (e : Fin a → Fin d)
    (j : Fin a) (y : Fin d) :
    ∀ (k : ℕ) (hk : k ≤ j.1),
      exteriorPower.ιMulti K a (Function.update (b ∘ e) j (b y)) =
        ((-1 : ℤ) ^ k) • exteriorPower.ιMulti K a (b ∘ bubbleFun e j y k hk) := by
  intro k
  induction k with
  | zero =>
    intro hk
    rw [pow_zero, one_smul]
    congr 1
    funext i
    simp only [Function.comp_apply, bubbleFun, Nat.sub_zero]
    by_cases hij : i = j
    · subst hij; simp
    · have hval : i.1 ≠ j.1 := fun h ↦ hij (Fin.ext h)
      rw [Function.update_of_ne hij, Function.comp_apply]
      simp only [hval, ↓reduceIte]
      split_ifs with h
      · exact absurd h.1 (not_lt_of_ge h.2)
      · rfl
  | succ k ih =>
    intro hk
    have hk' : k ≤ j.1 := by omega
    rw [ih hk', pow_succ, mul_smul]
    congr 1
    let p : Fin a := ⟨j.1 - (k + 1), by omega⟩
    let q : Fin a := ⟨j.1 - k, by omega⟩
    have hpq : p ≠ q := fun h ↦ by
      have := congrArg Fin.val h; dsimp [p, q] at this; omega
    have hcomp : b ∘ bubbleFun e j y (k + 1) hk =
        (b ∘ bubbleFun e j y k hk') ∘ Equiv.swap p q := by
      funext i
      simp only [Function.comp_apply]
      congr 1
      by_cases hip : i = p
      · subst hip
        rw [Equiv.swap_apply_left]
        simp [bubbleFun, p, q]
      · by_cases hiq : i = q
        · subst hiq
          rw [Equiv.swap_apply_right]
          have h1 : q.1 ≠ j.1 - (k + 1) := by dsimp [q]; omega
          have h2 : j.1 - (k + 1) < q.1 ∧ q.1 ≤ j.1 := by dsimp [q]; omega
          have h3 : p.1 ≠ j.1 - k := by dsimp [p]; omega
          have h4 : ¬ (j.1 - k < p.1 ∧ p.1 ≤ j.1) := by dsimp [p]; omega
          simp only [bubbleFun, h1, h2, h3, h4, ↓reduceIte, and_self]
          congr 1
        · rw [Equiv.swap_apply_of_ne_of_ne hip hiq]
          have h1 : i.1 ≠ j.1 - (k + 1) := fun h ↦ hip (Fin.ext h)
          have h2 : i.1 ≠ j.1 - k := fun h ↦ hiq (Fin.ext h)
          have hiff : (j.1 - (k + 1) < i.1 ∧ i.1 ≤ j.1) ↔ (j.1 - k < i.1 ∧ i.1 ≤ j.1) := by omega
          simp only [bubbleFun, h1, h2, ↓reduceIte, hiff]
    rw [hcomp, (exteriorPower.ιMulti K a).map_swap _ hpq, neg_one_zsmul, neg_neg]

/-- Action of `derivationExt a (shift K d ^ m)` on the standard exterior basis. -/
theorem derivationExt_shift_pow_basis {d a m : ℕ} (hm : 1 ≤ m)
    (S : Set.powersetCard (Fin d) a) :
    derivationExt a (shift K d ^ m) ((Pi.basisFun K (Fin d)).exteriorPower a S) =
      ∑ x ∈ S.1.attach,
        if h : m ≤ x.1.1 ∧ (⟨x.1.1 - m, by omega⟩ : Fin d) ∉ S.1 then
          ((-1 : ℤ) ^ shiftSwapCount m S x.1) •
            (Pi.basisFun K (Fin d)).exteriorPower a (shiftPowSubset hm S x.1 x.2 h.1 h.2)
        else 0 := by
  let b := Pi.basisFun K (Fin d)
  let e : Fin a ↪o Fin d := Set.powersetCard.ofFinEmbEquiv.symm S
  have he_mem : ∀ j : Fin a, e j ∈ S.1 := fun j ↦ by
    have := Finset.orderEmbOfFin_mem S.1 S.2 j
    exact this
  have he_img : Finset.univ.image (fun j : Fin a ↦ e j) = S.1 := by
    ext z
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨j, rfl⟩; exact he_mem j
    · intro hz
      have hrg : Set.range (S.1.orderEmbOfFin S.2) = (S.1 : Set (Fin d)) :=
        Finset.range_orderEmbOfFin S.1 S.2
      have hmem : z ∈ Set.range (S.1.orderEmbOfFin S.2) := by rw [hrg]; exact hz
      rcases hmem with ⟨j, hj⟩
      exact ⟨j, hj⟩
  rw [exteriorPower.basis_apply, exteriorPower.ιMulti_family, derivationExt_ιMulti]
  refine Finset.sum_bij (fun j _ ↦ ⟨e j, he_mem j⟩) (fun _ _ ↦ Finset.mem_attach _ _)
    (fun j₁ _ j₂ _ h ↦ e.injective (congrArg Subtype.val h))
    (fun x _ ↦ by
      have hmem : x.1 ∈ Finset.univ.image (fun j : Fin a ↦ e j) := he_img.symm ▸ x.2
      rcases Finset.mem_image.mp hmem with ⟨j, _, hj⟩
      exact ⟨j, Finset.mem_univ _, Subtype.ext hj⟩)
    (fun j _ ↦ ?_)
  dsimp only
  simp only [Function.comp_apply, shift_pow_basis]
  by_cases hmx : m ≤ (e j).1
  · rw [dite_eq_left hmx]
    set y : Fin d := ⟨(e j).1 - m, by omega⟩
    by_cases hmemy : y ∈ S.1
    · have hnot : ¬ (m ≤ (e j).1 ∧ y ∉ S.1) := fun h ↦ h.2 hmemy
      rw [dite_eq_right hnot]
      have hmem_img : y ∈ Finset.univ.image (fun i : Fin a ↦ e i) := he_img.symm ▸ hmemy
      rcases Finset.mem_image.mp hmem_img with ⟨i, _, hi⟩
      have hij : i ≠ j := by
        intro heq; subst heq
        have : y.1 = (e i).1 := congrArg Fin.val hi.symm
        dsimp [y] at this; omega
      exact (exteriorPower.ιMulti K a).map_eq_zero_of_eq _ (i := i) (j := j)
        (by rw [Function.update_of_ne hij, Function.update_self]; exact congrArg b hi) hij
    · have hcond : m ≤ (e j).1 ∧ y ∉ S.1 := ⟨hmx, hmemy⟩
      rw [dite_eq_left hcond]
      set F : Finset (Fin a) := Finset.univ.filter fun i : Fin a ↦ y.1 < (e i).1 ∧ (e i).1 < (e j).1
      set k : ℕ := F.card
      have hk_eq : k = shiftSwapCount m S (e j) := by
        rw [shiftSwapCount]
        refine Finset.card_bij (fun i _ ↦ e i) ?_ (fun _ _ _ _ h ↦ e.injective h) ?_
        · intro i hi
          rw [Finset.mem_filter] at hi ⊢
          exact ⟨he_mem i, hi.2⟩
        · intro z hz
          rw [Finset.mem_filter] at hz
          have hz' : z ∈ Finset.univ.image (fun i : Fin a ↦ e i) := he_img.symm ▸ hz.1
          rcases Finset.mem_image.mp hz' with ⟨i, _, rfl⟩
          exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz.2⟩, rfl⟩
      have hk_le : k ≤ j.1 := by
        have hsub : F ⊆ Finset.univ.filter fun i : Fin a ↦ i.1 < j.1 := by
          intro i hi
          rw [Finset.mem_filter] at hi ⊢
          refine ⟨Finset.mem_univ _, ?_⟩
          have hlt : e i < e j := hi.2.2
          exact e.lt_iff_lt.mp hlt
        calc k ≤ (Finset.univ.filter fun i : Fin a ↦ i.1 < j.1).card := Finset.card_le_card hsub
          _ = j.1 := by
            refine Finset.card_bij (fun i _ ↦ i.1) ?_
              (fun _ _ _ _ h ↦ Fin.ext h) ?_ |>.trans (Finset.card_range j.1)
            · intro i hi; exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
            · intro t ht
              have hlt : t < j.1 := Finset.mem_range.mp ht
              exact ⟨⟨t, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, rfl⟩
      have hF_eq : F = Finset.univ.filter fun i : Fin a ↦ j.1 - k ≤ i.1 ∧ i.1 < j.1 := by
        let G : Finset (Fin a) := Finset.univ.filter fun i : Fin a ↦ j.1 - k ≤ i.1 ∧ i.1 < j.1
        have hG_card : G.card = k := by
          refine Finset.card_bij (fun i _ ↦ i.1 - (j.1 - k)) ?_ ?_ ?_ |>.trans (Finset.card_range k)
          · intro i hi
            have := (Finset.mem_filter.mp hi).2
            exact Finset.mem_range.mpr (by omega)
          · intro i₁ hi₁ i₂ hi₂ h
            have h1 := (Finset.mem_filter.mp hi₁).2
            have h2 := (Finset.mem_filter.mp hi₂).2
            apply Fin.ext; omega
          · intro t ht
            have hlt : t < k := Finset.mem_range.mp ht
            refine ⟨⟨j.1 - k + t, by omega⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, by dsimp; omega⟩
        have hFG : F ⊆ G ∨ G ⊆ F := by
          by_cases hall : ∀ i ∈ F, j.1 - k ≤ i.1
          · left
            intro i hi
            have hhi := (Finset.mem_filter.mp hi).2
            have hilt : i.1 < j.1 := e.lt_iff_lt.mp hhi.2
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hall i hi, hilt⟩
          · push Not at hall
            rcases hall with ⟨i₀, hi₀, hi₀lt⟩
            right
            intro i hi
            have hhi := (Finset.mem_filter.mp hi).2
            have hi₀F := (Finset.mem_filter.mp hi₀).2
            have hilt : i₀ < i := by exact Nat.lt_of_lt_of_le hi₀lt hhi.1
            have he1 : y.1 < (e i).1 := lt_trans hi₀F.1 (e.strictMono hilt)
            have he2 : (e i).1 < (e j).1 := e.strictMono hhi.2
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, he1, he2⟩
        rcases hFG with h1 | h2
        · exact Finset.eq_of_subset_of_card_le h1 (by rw [hG_card])
        · exact (Finset.eq_of_subset_of_card_le h2 (by rw [hG_card])).symm
      let T := shiftPowSubset hm S (e j) (he_mem j) hmx hmemy
      let f : Fin a → Fin d := bubbleFun (fun i ↦ e i) j y k hk_le
      have hf_lt : ∀ i : Fin a, i.1 < j.1 - k → (e i).1 < y.1 := by
        intro i hi
        have hnotF : i ∉ F := by
          rw [hF_eq, Finset.mem_filter]; intro h; omega
        have hilt : (e i).1 < (e j).1 := e.strictMono (show i < j from by omega)
        have hne : e i ≠ y := fun h ↦ hmemy (h ▸ he_mem i)
        have hvalne : (e i).1 ≠ y.1 := fun h ↦ hne (Fin.ext h)
        by_contra hge
        have hgt : y.1 < (e i).1 := by omega
        exact hnotF (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt, hilt⟩)
      have hf_gt : ∀ i : Fin a, j.1 - k ≤ i.1 → i.1 < j.1 → y.1 < (e i).1 := by
        intro i h1 h2
        have hmemF : i ∈ F := by rw [hF_eq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2⟩
        exact (Finset.mem_filter.mp hmemF).2.1
      have hf_mono : StrictMono f := by
        intro i₁ i₂ hlt
        change (f i₁).1 < (f i₂).1
        dsimp only [f, bubbleFun]
        by_cases h1 : i₁.1 = j.1 - k
        · have h2ne : i₂.1 ≠ j.1 - k := by omega
          simp only [h1, h2ne, ↓reduceIte]
          split_ifs with h2
          · exact hf_gt ⟨i₂.1 - 1, by omega⟩ (by dsimp; omega) (by dsimp; omega)
          · have hgt : j.1 < i₂.1 := by omega
            exact lt_trans (by dsimp [y]; omega : y.1 < (e j).1) (e.strictMono hgt)
        · have h1' : i₁.1 < j.1 - k ∨ (j.1 - k < i₁.1 ∧ i₁.1 ≤ j.1) ∨ j.1 < i₁.1 := by omega
          rcases h1' with ha | hb | hc
          · have h1n : ¬ (j.1 - k < i₁.1 ∧ i₁.1 ≤ j.1) := by omega
            simp only [h1, h1n, ↓reduceIte]
            split_ifs with h2a h2b
            · exact hf_lt i₁ ha
            · exact lt_trans (hf_lt i₁ ha)
                (hf_gt ⟨i₂.1 - 1, by omega⟩ (by dsimp; omega) (by dsimp; omega))
            · exact e.strictMono hlt
          · simp only [h1, hb, ↓reduceIte, and_self]
            have h2ne : i₂.1 ≠ j.1 - k := by omega
            simp only [h2ne, ↓reduceIte]
            split_ifs with h2b
            · exact e.strictMono (Fin.mk_lt_mk.mpr (by omega))
            · have hgt : j.1 < i₂.1 := by omega
              exact e.strictMono (Fin.mk_lt_mk.mpr (by omega))
          · have h1n : ¬ (j.1 - k < i₁.1 ∧ i₁.1 ≤ j.1) := by omega
            have h2ne : i₂.1 ≠ j.1 - k := by omega
            have h2n : ¬ (j.1 - k < i₂.1 ∧ i₂.1 ≤ j.1) := by omega
            simp only [h1, h1n, h2ne, h2n, ↓reduceIte]
            exact e.strictMono hlt
      have hf_mem : ∀ i : Fin a, f i ∈ T.1 := by
        intro i
        dsimp only [T, shiftPowSubset, f, bubbleFun]
        split_ifs with h1 h2
        · exact Finset.mem_insert_self y _
        · refine Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨?_, he_mem _⟩)
          intro heq
          have : (⟨i.1 - 1, by omega⟩ : Fin a) = j := e.injective heq
          have := congrArg Fin.val this; dsimp at this; omega
        · refine Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨?_, he_mem _⟩)
          intro heq
          have : i = j := e.injective heq
          subst this; omega
      have hbas : b.exteriorPower a T = exteriorPower.ιMulti K a (b ∘ f) := by
        rw [exteriorPower.basis_apply, exteriorPower.ιMulti_family]
        congr 1
        funext i
        simp only [Function.comp_apply, Set.powersetCard.ofFinEmbEquiv_symm_apply]
        have := Finset.orderEmbOfFin_unique (s := T.1) T.2 hf_mem hf_mono
        rw [congrFun this i]
      rw [ιMulti_bubbleFun b (fun i ↦ e i) j y k hk_le, ← hbas, hk_eq]
  · rw [dite_eq_right hmx, dite_eq_right (fun h ↦ hmx h.1)]
    exact (exteriorPower.ιMulti K a).map_coord_zero j (Function.update_self j 0 _)

/-- For `m = 1`, `derivationExt a (shift K d)` acts on the standard exterior basis with sign `+1`
on every valid single-step lower move. -/
theorem derivationExt_shift_basis {d a : ℕ} (S : Set.powersetCard (Fin d) a) :
    derivationExt a (shift K d) ((Pi.basisFun K (Fin d)).exteriorPower a S) =
      ∑ x ∈ S.1.attach,
        if h : 1 ≤ x.1.1 ∧ (⟨x.1.1 - 1, by omega⟩ : Fin d) ∉ S.1 then
          (Pi.basisFun K (Fin d)).exteriorPower a (shiftPowSubset le_rfl S x.1 x.2 h.1 h.2)
        else 0 := by
  have h := derivationExt_shift_pow_basis (K := K) (d := d) (a := a) (m := 1) le_rfl S
  rw [pow_one] at h
  rw [h]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  split_ifs with hx
  · have hzero : shiftSwapCount 1 S x.1 = 0 := by
      rw [shiftSwapCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro y _
      omega
    rw [hzero, pow_zero, one_smul]
  · rfl

/-- `derivationExt a (shift K d)` lowers weight by `1`: it maps weight `w + 1` into weight `w`. -/
theorem derivationExt_shift_mem_weightSubspace {a d w : ℕ} {v : ⋀[K]^a (Fin d → K)}
    (hv : v ∈ extWeightSubspace K a d (w + 1)) :
    derivationExt a (shift K d) v ∈ extWeightSubspace K a d w := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
  · rintro _ ⟨S, hSw, rfl⟩
    rw [derivationExt_shift_basis]
    refine Submodule.sum_mem _ fun x _ ↦ ?_
    split_ifs with hx
    · refine Submodule.subset_span ⟨shiftPowSubset le_rfl S x.1 x.2 hx.1 hx.2, ?_, rfl⟩
      have hw := extWeight_shiftPowSubset le_rfl S x.1 x.2 hx.1 hx.2
      change extWeight S = w + 1 at hSw
      change extWeight _ = w
      omega
    · exact Submodule.zero_mem _
  · rw [map_zero]; exact Submodule.zero_mem _
  · intro x y _ _ hx hy; rw [map_add]; exact Submodule.add_mem _ hx hy
  · intro c x _ hx; rw [map_smul]; exact Submodule.smul_mem _ c hx

/-- `derivationExt a (shift K d)` annihilates the weight-`0` subspace. -/
theorem derivationExt_shift_weightZero {a d : ℕ} {v : ⋀[K]^a (Fin d → K)}
    (hv : v ∈ extWeightSubspace K a d 0) :
    derivationExt a (shift K d) v = 0 := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
  · rintro _ ⟨S, hSw, rfl⟩
    rw [derivationExt_shift_basis]
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    split_ifs with hx
    · exfalso
      have hw := extWeight_shiftPowSubset le_rfl S x.1 x.2 hx.1 hx.2
      change extWeight S = 0 at hSw
      omega
    · rfl
  · exact map_zero _
  · intro x y _ _ hx hy; rw [map_add, hx, hy, add_zero]
  · intro c x _ hx; rw [map_smul, hx, smul_zero]

/-- **Module-level link to `gradedOffset`** (`results/half-spin-oddp-lefschetz-note.md` §2,
`55b3c39`): if `v ∈ extWeightSubspace K a d wTop` satisfies `D^(m - 1) v ≠ 0`, then `m - 1 ≤ wTop`,
`D^(m - 1) v` sits in weight `wBot = wTop - (m - 1)`, and the sum of top and bottom weights minus
`a(d - 1)` equals `gradedOffset wBot m a d`. -/
theorem graded_string_top_bottom_weight {a d wTop m : ℕ} {v : ⋀[K]^a (Fin d → K)}
    (hm : 1 ≤ m) (hv : v ∈ extWeightSubspace K a d wTop)
    (hne : (derivationExt a (shift K d) ^ (m - 1)) v ≠ 0) :
    m - 1 ≤ wTop ∧
      (derivationExt a (shift K d) ^ (m - 1)) v ∈ extWeightSubspace K a d (wTop - (m - 1)) ∧
      ((wTop - (m - 1) : ℕ) : ℤ) + (wTop : ℤ) - (a : ℤ) * ((d : ℤ) - 1) =
        gradedOffset ((wTop - (m - 1) : ℕ) : ℤ) (m : ℤ) (a : ℤ) (d : ℤ) := by
  have hpow : ∀ k, ∀ w, ∀ u : ⋀[K]^a (Fin d → K), u ∈ extWeightSubspace K a d w →
      (derivationExt a (shift K d) ^ k) u ≠ 0 →
      k ≤ w ∧ (derivationExt a (shift K d) ^ k) u ∈ extWeightSubspace K a d (w - k) := by
    intro k
    induction k with
    | zero =>
      intro w u hu _
      exact ⟨Nat.zero_le w, by simpa using hu⟩
    | succ k ih =>
      intro w u hu hne'
      rw [pow_succ, Module.End.mul_apply] at hne'
      rcases w with _ | w
      · exact absurd (by rw [derivationExt_shift_weightZero hu, map_zero]) hne'
      · have h1 := derivationExt_shift_mem_weightSubspace hu
        obtain ⟨hle, hmem⟩ := ih w _ h1 hne'
        refine ⟨by omega, ?_⟩
        rw [pow_succ, Module.End.mul_apply, Nat.succ_sub_succ]
        exact hmem
  obtain ⟨hle, hmem⟩ := hpow (m - 1) wTop v hv hne
  refine ⟨hle, hmem, ?_⟩
  dsimp [gradedOffset]
  have hcast : ((wTop - (m - 1) : ℕ) : ℤ) = (wTop : ℤ) - ((m : ℤ) - 1) := by
    have : ((wTop - (m - 1) : ℕ) : ℤ) = (wTop : ℤ) - ((m - 1 : ℕ) : ℤ) := Int.ofNat_sub hle
    have : ((m - 1 : ℕ) : ℤ) = (m : ℤ) - 1 := Int.ofNat_sub hm
    omega
  rw [hcast]
  ring

private lemma derivationExt_pow_ιMulti {M : Type*} [AddCommGroup M] [Module K M]
    (k r : ℕ) (N : Module.End K M) (v : Fin r → M) :
    ((derivationExt r N) ^ k) (exteriorPower.ιMulti K r v) =
      ∑ g : Fin k → Fin r,
        exteriorPower.ιMulti K r
          (fun i ↦ (N ^ (Finset.univ.filter fun t : Fin k ↦ g t = i).card) (v i)) := by
  induction k with
  | zero =>
    simp
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply, ih, map_sum]
    simp_rw [derivationExt_ιMulti]
    rw [← Fintype.sum_prod_type']
    let φ : (Fin k → Fin r) × Fin r ≃ (Fin (k + 1) → Fin r) :=
      { toFun := fun p ↦ Fin.snoc p.1 p.2
        invFun := fun g ↦ (fun t ↦ g t.castSucc, g (Fin.last k))
        left_inv := fun ⟨f, j⟩ ↦ Prod.ext (funext fun t ↦ by simp) (by simp)
        right_inv := fun g ↦ funext fun t ↦ by
          refine Fin.lastCases ?_ (fun s ↦ ?_) t
          · simp [Fin.snoc_last]
          · simp [Fin.snoc_castSucc] }
    refine Fintype.sum_equiv φ _ _ fun ⟨f, j⟩ ↦ ?_
    congr 1
    funext i
    have hcard : (Finset.univ.filter fun t : Fin (k + 1) ↦ φ (f, j) t = i).card =
        (Finset.univ.filter fun t : Fin k ↦ f t = i).card + (if j = i then 1 else 0) := by
      set S := Finset.univ.filter fun t : Fin (k + 1) ↦ φ (f, j) t = i
      let S' := (Finset.univ.filter fun t : Fin k ↦ f t = i).map Fin.castSuccEmb
      have hS'_card : S'.card = (Finset.univ.filter fun t : Fin k ↦ f t = i).card :=
        Finset.card_map _
      have hnot : Fin.last k ∉ S' := by
        simp only [S', Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
          Fin.coe_castSuccEmb, not_exists, not_and]
        intro t _ h; exact Fin.castSucc_ne_last t h
      by_cases hji : j = i
      · subst hji
        have hSeq : S = insert (Fin.last k) S' := by
          ext t
          simp only [S, S', Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_map, Fin.coe_castSuccEmb]
          refine Fin.lastCases ?_ (fun s ↦ ?_) t
          · simp [φ, Fin.snoc_last]
          · constructor
            · intro hs; right; exact ⟨s, by simpa [φ, Fin.snoc_castSucc] using hs, rfl⟩
            · rintro (h | ⟨s', hs', heq⟩)
              · exact absurd h (Fin.castSucc_ne_last s)
              · have : s' = s := Fin.castSucc_injective k heq
                subst this; simpa [φ, Fin.snoc_castSucc] using hs'
        rw [hSeq, Finset.card_insert_of_notMem hnot, hS'_card, ite_eq_left rfl]
      · have hSeq : S = S' := by
          ext t
          simp only [S, S', Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
            Fin.coe_castSuccEmb]
          refine Fin.lastCases ?_ (fun s ↦ ?_) t
          · simp [φ, Fin.snoc_last, hji, Fin.castSucc_ne_last]
          · constructor
            · intro hs; exact ⟨s, by simpa [φ, Fin.snoc_castSucc] using hs, rfl⟩
            · rintro ⟨s', hs', heq⟩
              have : s' = s := Fin.castSucc_injective k heq
              subst this; simpa [φ, Fin.snoc_castSucc] using hs'
        rw [hSeq, hS'_card, ite_eq_right hji, add_zero]
    rw [hcard]
    by_cases hij : i = j
    · subst hij
      rw [Function.update_self, ite_eq_left rfl, pow_succ', Module.End.mul_apply]
    · have hji : j ≠ i := Ne.symm hij
      rw [Function.update_of_ne hij, ite_eq_right hji, add_zero]

private lemma sum_fun_prime_eq_const (p r : ℕ) [Fact p.Prime] [CharP K p]
    {V : Type*} [AddCommGroup V] [Module K V]
    (F : (Fin r → ℕ) → V) :
    ∑ g : Fin p → Fin r, F (fun i ↦ (Finset.univ.filter fun t : Fin p ↦ g t = i).card) =
      ∑ j : Fin r, F (fun i ↦ if i = j then p else 0) := by
  classical
  have hp : p.Prime := Fact.out
  have : NeZero p := ⟨hp.ne_zero⟩
  let zEquiv : ZMod p ≃ Fin p :=
    { toFun := fun a ↦ ⟨a.val, a.val_lt⟩
      invFun := fun i ↦ (i.1 : ZMod p)
      left_inv := fun a ↦ ZMod.natCast_zmod_val a
      right_inv := fun i ↦ Fin.ext (ZMod.val_natCast_of_lt i.2) }
  let fnEquiv : (ZMod p → Fin r) ≃ (Fin p → Fin r) :=
    Equiv.arrowCongr zEquiv (Equiv.refl (Fin r))
  let term : (ZMod p → Fin r) → V :=
    fun g ↦ F (fun i ↦ (Finset.univ.filter fun t : ZMod p ↦ g t = i).card)
  have hreindex : (∑ g : Fin p → Fin r,
      F (fun i ↦ (Finset.univ.filter fun t : Fin p ↦ g t = i).card)) =
      ∑ g : ZMod p → Fin r, term g := by
    symm
    refine Fintype.sum_equiv fnEquiv _ _ fun g ↦ ?_
    dsimp only [term]
    congr 1; funext i
    refine Finset.card_bij (fun t _ ↦ zEquiv t) (fun t ht ↦ ?_)
      (fun _ _ _ _ h ↦ zEquiv.injective h) (fun t ht ↦ ?_)
    · rw [Finset.mem_filter] at ht ⊢
      exact ⟨Finset.mem_univ _, by simpa [fnEquiv] using ht.2⟩
    · rw [Finset.mem_filter] at ht
      exact ⟨zEquiv.symm t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        simpa [fnEquiv] using ht.2⟩, zEquiv.apply_symm_apply t⟩
  rw [hreindex]
  let isConst : (ZMod p → Fin r) → Prop := fun g ↦ ∀ t : ZMod p, g t = g 0
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ isConst]
  have hconst_sum : ∑ g ∈ Finset.univ.filter isConst, term g =
      ∑ j : Fin r, F (fun i ↦ if i = j then p else 0) := by
    refine Finset.sum_bij (fun g _ ↦ g 0) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
    · intro g₁ hg₁ g₂ hg₂ h0
      funext t
      rw [(Finset.mem_filter.mp hg₁).2 t, (Finset.mem_filter.mp hg₂).2 t, h0]
    · intro j _
      exact ⟨fun _ ↦ j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ ↦ rfl⟩, rfl⟩
    · intro g hg
      have hgc : ∀ t : ZMod p, g t = g 0 := (Finset.mem_filter.mp hg).2
      dsimp only [term]
      congr 1; funext i
      by_cases hi : i = g 0
      · subst hi
        have hfilt : (Finset.univ.filter fun t : ZMod p ↦ g t = g 0) = Finset.univ := by
          ext t; simp [hgc t]
        rw [hfilt, Finset.card_univ, ZMod.card, ite_eq_left rfl]
      · have hfilt : (Finset.univ.filter fun t : ZMod p ↦ g t = i) = ∅ := by
          ext t; simp [hgc t, Ne.symm hi]
        rw [hfilt, Finset.card_empty, ite_eq_right hi]
  have hnonconst_sum : ∑ g ∈ Finset.univ.filter (fun g ↦ ¬ isConst g), term g = 0 := by
    let rel : (ZMod p → Fin r) → (ZMod p → Fin r) → Prop :=
      fun g₁ g₂ ↦ ∃ a : ZMod p, ∀ t, g₁ (t + a) = g₂ t
    have hrel_equiv : Equivalence rel :=
      { refl := fun g ↦ ⟨0, fun t ↦ by simp⟩
        symm := fun {g₁ g₂} ⟨a, ha⟩ ↦ ⟨-a, fun t ↦ by simpa using (ha (t + -a)).symm⟩
        trans := fun {g₁ g₂ g₃} ⟨a, ha⟩ ⟨b, hb⟩ ↦ ⟨b + a, fun t ↦ by
          rw [← add_assoc, ha, hb]⟩ }
    let _ : Setoid (ZMod p → Fin r) := ⟨rel, hrel_equiv⟩
    set S := Finset.univ.filter (fun g : ZMod p → Fin r ↦ ¬ isConst g)
    rw [← Finset.sum_fiberwise_of_maps_to (s := S) (t := S.image Quotient.mk')
      (g := Quotient.mk') (fun x hx ↦ Finset.mem_image_of_mem _ hx)]
    refine Finset.sum_eq_zero fun q hq ↦ ?_
    rcases Finset.mem_image.mp hq with ⟨g₀, hg₀S, rfl⟩
    have hg₀nc : ¬ isConst g₀ := (Finset.mem_filter.mp hg₀S).2
    have hterm_eq : ∀ g ∈ S.filter (fun x ↦ Quotient.mk' x = Quotient.mk' g₀),
        term g = term g₀ := by
      intro g hg
      have hrel : rel g g₀ := Quotient.exact (Finset.mem_filter.mp hg).2
      rcases hrel with ⟨a, ha⟩
      dsimp only [term]
      congr 1; funext i
      refine Finset.card_bij (fun t _ ↦ t - a) (fun t ht ↦ ?_)
        (fun _ _ _ _ h ↦ sub_left_injective h) (fun t ht ↦ ?_)
      · rw [Finset.mem_filter] at ht ⊢
        exact ⟨Finset.mem_univ _, by rw [← ha (t - a), sub_add_cancel]; exact ht.2⟩
      · rw [Finset.mem_filter] at ht
        refine ⟨t + a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, add_sub_cancel_right t a⟩
        rw [ha]; exact ht.2
    rw [Finset.sum_congr rfl hterm_eq, Finset.sum_const]
    have hcard_p : (S.filter (fun x ↦ Quotient.mk' x = Quotient.mk' g₀)).card = p := by
      trans (Finset.univ : Finset (ZMod p)).card
      swap
      · rw [Finset.card_univ, ZMod.card]
      symm
      refine Finset.card_bij (fun a _ ↦ fun t : ZMod p ↦ g₀ (t + a)) ?_ ?_ ?_
      · intro a _
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · intro hc
          apply hg₀nc
          intro t
          have h1 := hc (t - a)
          have h2 := hc (-a)
          simp only [sub_add_cancel, neg_add_cancel] at h1 h2
          rw [h1, ← h2]
        · exact Quotient.sound ⟨-a, fun t ↦ by simp⟩
      · intro a₁ _ a₂ _ heq
        by_contra hne
        set c : ZMod p := a₁ - a₂
        have hc0 : c ≠ 0 := sub_ne_zero.mpr hne
        have hper : ∀ t : ZMod p, g₀ (t + c) = g₀ t := fun t ↦ by
          have h := congrFun heq (t - a₂)
          simpa [c, sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using h
        have hnat : ∀ n : ℕ, g₀ ((n : ZMod p) * c) = g₀ 0 := fun n ↦ by
          induction n with
          | zero => simp
          | succ n ih =>
            rw [Nat.cast_succ, add_mul, one_mul, hper, ih]
        apply hg₀nc
        intro t
        have hstep := hnat ((t * c⁻¹).val)
        rw [ZMod.natCast_zmod_val, mul_assoc, inv_mul_cancel₀ hc0, mul_one] at hstep
        exact hstep
      · intro g hg
        have hrel : rel g g₀ := Quotient.exact (Finset.mem_filter.mp hg).2
        rcases hrel with ⟨a, ha⟩
        refine ⟨-a, Finset.mem_univ _, ?_⟩
        funext t
        have := ha (t + -a)
        simpa using this.symm
    rw [hcard_p, ← Nat.cast_smul_eq_nsmul K, CharP.cast_eq_zero K p, zero_smul]
  rw [hconst_sum, hnonconst_sum, add_zero]

/-- **Frobenius-Leibniz rule for `derivationExt`** in characteristic `p` (prime):
`(derivationExt r N) ^ p = derivationExt r (N ^ p)` for every `r` and every endomorphism `N`. -/
theorem derivationExt_pow_prime (p : ℕ) [Fact p.Prime] [CharP K p]
    {M : Type*} [AddCommGroup M] [Module K M] (r : ℕ) (N : Module.End K M) :
    (derivationExt r N) ^ p = derivationExt r (N ^ p) := by
  apply exteriorPower.linearMap_ext
  apply AlternatingMap.ext
  intro v
  change ((derivationExt r N) ^ p) (exteriorPower.ιMulti K r v) =
    derivationExt r (N ^ p) (exteriorPower.ιMulti K r v)
  rw [derivationExt_pow_ιMulti, derivationExt_ιMulti,
    sum_fun_prime_eq_const (K := K) p r (fun c ↦ exteriorPower.ιMulti K r fun i ↦ (N ^ c i) (v i))]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  congr 1
  funext i
  by_cases hi : i = j
  · subst hi; simp
  · simp [hi]

/-- Complement-and-reverse involution on `r`-subsets of `Fin d` (`r ≤ d`). -/
def hodgeSubset {d r : ℕ} (_hr : r ≤ d) (S : Set.powersetCard (Fin d) r) :
    Set.powersetCard (Fin d) (d - r) :=
  ⟨S.1ᶜ.image Fin.rev, by
    change (S.1ᶜ.image Fin.rev).card = d - r
    rw [Finset.card_image_of_injective _ Fin.rev_injective,
      Finset.card_compl, Fintype.card_fin, S.2]⟩

lemma hodgeSubset_invol {d r : ℕ} (_hr : r ≤ d) (S : Set.powersetCard (Fin d) r) :
    (hodgeSubset (Nat.sub_le d r) (hodgeSubset _hr S)).1 = S.1 := by
  ext i
  simp only [hodgeSubset, Finset.mem_image, Finset.mem_compl]
  constructor
  · rintro ⟨j, hj, rfl⟩
    by_contra hi
    exact hj ⟨Fin.rev j, hi, Fin.rev_rev j⟩
  · intro hi
    refine ⟨Fin.rev i, ?_, Fin.rev_rev i⟩
    rintro ⟨k, hk, hrev⟩
    exact hk (by have := Fin.rev_injective hrev; subst this; exact hi)

/-- Explicit sign-free Hodge duality equivalence
`⋀[K]^r (Fin d → K) ≃ₗ[K] ⋀[K]^(d - r) (Fin d → K)`. -/
noncomputable def derivationExtHodgeEquiv (K : Type*) [Field K] {d r : ℕ} (hr : r ≤ d) :
    (⋀[K]^r (Fin d → K)) ≃ₗ[K] (⋀[K]^(d - r) (Fin d → K)) :=
  ((Pi.basisFun K (Fin d)).exteriorPower r).equiv
    ((Pi.basisFun K (Fin d)).exteriorPower (d - r))
    { toFun := hodgeSubset hr
      invFun := fun T ↦ ⟨(hodgeSubset (Nat.sub_le d r) T).1, by
        change (hodgeSubset (Nat.sub_le d r) T).1.card = r
        rw [(hodgeSubset (Nat.sub_le d r) T).2, Nat.sub_sub_self hr]⟩
      left_inv := fun S ↦ Subtype.ext (hodgeSubset_invol hr S)
      right_inv := fun T ↦ Subtype.ext (hodgeSubset_invol (Nat.sub_le d r) T) }

/-- Sign-free Hodge duality intertwines `derivationExt r (shift K d)` and
`derivationExt (d - r) (shift K d)` on the nose. -/
theorem derivationExtHodgeEquiv_comm {d r : ℕ} (hr : r ≤ d) (x : ⋀[K]^r (Fin d → K)) :
    derivationExtHodgeEquiv K hr (derivationExt r (shift K d) x) =
      derivationExt (d - r) (shift K d) (derivationExtHodgeEquiv K hr x) := by
  let b := Pi.basisFun K (Fin d)
  have heq : (derivationExtHodgeEquiv K hr).toLinearMap.comp (derivationExt r (shift K d)) =
      (derivationExt (d - r) (shift K d)).comp (derivationExtHodgeEquiv K hr).toLinearMap := by
    apply (b.exteriorPower r).ext
    intro S
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
    have hE : ∀ T : Set.powersetCard (Fin d) r,
        derivationExtHodgeEquiv K hr (b.exteriorPower r T) =
          b.exteriorPower (d - r) (hodgeSubset hr T) := fun T ↦ by
      rw [derivationExtHodgeEquiv, Basis.equiv_apply]
      rfl
    rw [hE S, derivationExt_shift_basis, derivationExt_shift_basis, map_sum]
    set T := hodgeSubset hr S
    have hL : (∑ x ∈ S.1.attach,
        derivationExtHodgeEquiv K hr
          (if h : 1 ≤ x.1.1 ∧ (⟨x.1.1 - 1, by omega⟩ : Fin d) ∉ S.1 then
            b.exteriorPower r (shiftPowSubset le_rfl S x.1 x.2 h.1 h.2)
          else 0)) =
        ∑ x ∈ (Finset.univ : Finset (Fin d)),
          if h : x ∈ S.1 ∧ 1 ≤ x.1 ∧ (⟨x.1 - 1, by omega⟩ : Fin d) ∉ S.1 then
            b.exteriorPower (d - r) (hodgeSubset hr (shiftPowSubset le_rfl S x h.1 h.2.1 h.2.2))
          else 0 := by
      have h1 : ∀ x : {z // z ∈ S.1},
          derivationExtHodgeEquiv K hr
            (if h : 1 ≤ x.1.1 ∧ (⟨x.1.1 - 1, by omega⟩ : Fin d) ∉ S.1 then
              b.exteriorPower r (shiftPowSubset le_rfl S x.1 x.2 h.1 h.2)
            else 0) =
          if h : 1 ≤ x.1.1 ∧ (⟨x.1.1 - 1, by omega⟩ : Fin d) ∉ S.1 then
            b.exteriorPower (d - r) (hodgeSubset hr (shiftPowSubset le_rfl S x.1 x.2 h.1 h.2))
          else 0 := fun x ↦ by
        split_ifs with hx
        · exact hE _
        · exact map_zero _
      rw [Finset.sum_congr rfl fun x _ ↦ h1 x]
      rw [← Finset.sum_subset (Finset.subset_univ S.1)]
      · symm
        refine Finset.sum_bij (fun x hx ↦ ⟨x, hx⟩) (fun _ _ ↦ Finset.mem_attach _ _)
          (fun _ _ _ _ h ↦ congrArg Subtype.val h) (fun x _ ↦ ⟨x.1, x.2, rfl⟩) (fun x hx ↦ ?_)
        simp only [hx, true_and]
      · intro x _ hx; simp [hx]
    have hR : (∑ y ∈ T.1.attach,
        if h : 1 ≤ y.1.1 ∧ (⟨y.1.1 - 1, by omega⟩ : Fin d) ∉ T.1 then
          b.exteriorPower (d - r) (shiftPowSubset le_rfl T y.1 y.2 h.1 h.2)
        else 0) =
        ∑ y ∈ (Finset.univ : Finset (Fin d)),
          if h : y ∈ T.1 ∧ 1 ≤ y.1 ∧ (⟨y.1 - 1, by omega⟩ : Fin d) ∉ T.1 then
            b.exteriorPower (d - r) (shiftPowSubset le_rfl T y h.1 h.2.1 h.2.2)
          else 0 := by
      rw [← Finset.sum_subset (Finset.subset_univ T.1)]
      · symm
        refine Finset.sum_bij (fun y hy ↦ ⟨y, hy⟩) (fun _ _ ↦ Finset.mem_attach _ _)
          (fun _ _ _ _ h ↦ congrArg Subtype.val h) (fun y _ ↦ ⟨y.1, y.2, rfl⟩) (fun y hy ↦ ?_)
        simp only [hy, true_and]
      · intro y _ hy; simp [hy]
    rw [hL, hR]
    let stepL : Finset (Fin d) :=
      Finset.univ.filter fun x : Fin d ↦
        x ∈ S.1 ∧ 1 ≤ x.1 ∧ (⟨x.1 - 1, by omega⟩ : Fin d) ∉ S.1
    let stepR : Finset (Fin d) :=
      Finset.univ.filter fun y : Fin d ↦
        y ∈ T.1 ∧ 1 ≤ y.1 ∧ (⟨y.1 - 1, by omega⟩ : Fin d) ∉ T.1
    rw [← Finset.sum_subset (Finset.subset_univ stepL) (fun x _ hx ↦ by
      have : ¬ (x ∈ S.1 ∧ 1 ≤ x.1 ∧ (⟨x.1 - 1, by omega⟩ : Fin d) ∉ S.1) := by
        simpa [stepL] using hx
      simp [this])]
    rw [← Finset.sum_subset (Finset.subset_univ stepR) (fun y _ hy ↦ by
      have : ¬ (y ∈ T.1 ∧ 1 ≤ y.1 ∧ (⟨y.1 - 1, by omega⟩ : Fin d) ∉ T.1) := by
        simpa [stepR] using hy
      simp [this])]
    have hmemT : ∀ z : Fin d, z ∈ T.1 ↔ z.rev ∉ S.1 := fun z ↦ by
      simp only [T, hodgeSubset, Finset.mem_image, Finset.mem_compl]
      constructor
      · rintro ⟨w, hw, rfl⟩; simpa [Fin.rev_rev] using hw
      · intro hz; exact ⟨z.rev, hz, Fin.rev_rev z⟩
    refine Finset.sum_bij
      (fun x hx ↦
        let hx' := (Finset.mem_filter.mp hx).2
        (⟨x.1 - 1, by omega⟩ : Fin d).rev) ?_ ?_ ?_ ?_
    · intro x hx
      have hx' := (Finset.mem_filter.mp hx).2
      have hx1 : 1 ≤ x.1 := hx'.2.1
      set y : Fin d := (⟨x.1 - 1, by omega⟩ : Fin d).rev
      have hy_val : y.1 = d - x.1 := by dsimp [y]; omega
      have hy1 : 1 ≤ y.1 := by have := x.2; omega
      have hy_pred : (⟨y.1 - 1, by omega⟩ : Fin d) = x.rev :=
        Fin.ext (by change y.1 - 1 = x.rev.1; rw [hy_val, Fin.val_rev]; omega)
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_, hy1, ?_⟩
      · rw [hmemT]; simpa [y, Fin.rev_rev] using hx'.2.2
      · rw [hy_pred, hmemT, Fin.rev_rev]; exact not_not.mpr hx'.1
    · intro x₁ hx₁ x₂ hx₂ heq
      have h1 := (Finset.mem_filter.mp hx₁).2.2.1
      have h2 := (Finset.mem_filter.mp hx₂).2.2.1
      have hfin := Fin.rev_injective heq
      have hval := congrArg Fin.val hfin
      dsimp at hval
      exact Fin.ext (by omega)
    · intro y hy
      have hy' := (Finset.mem_filter.mp hy).2
      have hy1 : 1 ≤ y.1 := hy'.2.1
      set x : Fin d := (⟨y.1 - 1, by omega⟩ : Fin d).rev
      have hx_val : x.1 = d - y.1 := by dsimp [x]; omega
      have hx1 : 1 ≤ x.1 := by have := y.2; omega
      have hx_pred : (⟨x.1 - 1, by omega⟩ : Fin d) = y.rev :=
        Fin.ext (by change x.1 - 1 = y.rev.1; rw [hx_val, Fin.val_rev]; omega)
      have hx_in : x ∈ stepL := by
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_, hx1, ?_⟩
        · have hy_not := hy'.2.2
          rw [hmemT] at hy_not
          exact not_not.mp hy_not
        · rw [hx_pred]
          exact (hmemT y).mp hy'.1
      refine ⟨x, hx_in, ?_⟩
      dsimp only
      rw [hx_pred, Fin.rev_rev]
    · intro x hx
      have hx' := (Finset.mem_filter.mp hx).2
      have hx1 : 1 ≤ x.1 := hx'.2.1
      set y : Fin d := (⟨x.1 - 1, by omega⟩ : Fin d).rev
      have hy_val : y.1 = d - x.1 := by dsimp [y]; omega
      have hy1 : 1 ≤ y.1 := by have := x.2; omega
      have hy_pred : (⟨y.1 - 1, by omega⟩ : Fin d) = x.rev :=
        Fin.ext (by change y.1 - 1 = x.rev.1; rw [hy_val, Fin.val_rev]; omega)
      have hy_cond : y ∈ T.1 ∧ 1 ≤ y.1 ∧ (⟨y.1 - 1, by omega⟩ : Fin d) ∉ T.1 := by
        refine ⟨?_, hy1, ?_⟩
        · rw [hmemT]; simpa [y, Fin.rev_rev] using hx'.2.2
        · rw [hy_pred, hmemT, Fin.rev_rev]; exact not_not.mpr hx'.1
      rw [dite_eq_left hx', dite_eq_left hy_cond]
      congr 1
      apply Subtype.ext
      ext z
      have hz_lhs : z ∈ (hodgeSubset hr (shiftPowSubset le_rfl S x hx'.1 hx1 hx'.2.2)).1 ↔
          z.rev ∉ (shiftPowSubset le_rfl S x hx'.1 hx1 hx'.2.2).1 := by
        simp only [hodgeSubset, Finset.mem_image, Finset.mem_compl]
        constructor
        · rintro ⟨w, hw, rfl⟩; simpa [Fin.rev_rev] using hw
        · intro hz; exact ⟨z.rev, hz, Fin.rev_rev z⟩
      rw [hz_lhs]
      simp only [shiftPowSubset, Finset.mem_insert, Finset.mem_erase, not_or, not_and_or,
        not_not, hmemT]
      have hz1 : z = (⟨y.1 - 1, by omega⟩ : Fin d) ↔ z.rev = x := by
        rw [hy_pred]; exact ⟨fun h ↦ by rw [h, Fin.rev_rev], fun h ↦ by rw [← h, Fin.rev_rev]⟩
      have hz2 : z = y ↔ z.rev = (⟨x.1 - 1, by omega⟩ : Fin d) := by
        dsimp [y]
        exact ⟨fun h ↦ by rw [h, Fin.rev_rev], fun h ↦ by rw [← h, Fin.rev_rev]⟩
      rw [hz1, ← hz2]
      by_cases hzx : z.rev = x
      · have hne : z ≠ y := by
          intro h; subst h
          have : (⟨x.1 - 1, by omega⟩ : Fin d) = x := by
            simpa [y, Fin.rev_rev] using hzx
          have := congrArg Fin.val this; dsimp at this; omega
        simp [hzx, hne]
      · by_cases hzy : z = y
        · subst hzy
          have hrev_ne : y.rev ≠ x := by
            intro h
            have := congrArg Fin.val h; dsimp [y] at this; omega
          simp [hrev_ne]
        · simp [hzx, hzy]
  exact LinearMap.congr_fun heq x

/-- **Lie Hodge duality for Jordan block counts**: for any field `K`, any `r ≤ d`, and any `c`,
`1 + derivationExt r (shift K d)` and `1 + derivationExt (d - r) (shift K d)` have identical
Jordan block counts. -/
theorem blockCount_one_add_derivationExt_sub {d r : ℕ} (hr : r ≤ d) (c : ℕ) :
    blockCount (1 + derivationExt r (shift K d)) c =
      blockCount (1 + derivationExt (d - r) (shift K d)) c := by
  refine blockCount_conj' _ _ (derivationExtHodgeEquiv K hr) (fun x ↦ ?_) c
  simp only [LinearMap.add_apply, Module.End.one_apply, map_add, derivationExtHodgeEquiv_comm]

/-- Hyperplane inclusion `J_d ↪ J_{d + 1}` sending `e_i ↦ e_{i.castSucc}` (killing the last
coordinate). -/
private def gysinIncl (K : Type*) [Field K] (d : ℕ) :
    (Fin d → K) →ₗ[K] (Fin (d + 1) → K) where
  toFun v := Fin.snoc v 0
  map_add' u v := by
    funext j
    refine Fin.lastCases ?_ (fun i ↦ ?_) j
    · simp
    · simp
  map_smul' c v := by
    funext j
    refine Fin.lastCases ?_ (fun i ↦ ?_) j
    · simp
    · simp

private lemma gysinIncl_basis {d : ℕ} (i : Fin d) :
    gysinIncl K d (Pi.basisFun K (Fin d) i) = Pi.basisFun K (Fin (d + 1)) i.castSucc := by
  funext j
  refine Fin.lastCases ?_ (fun k ↦ ?_) j
  · simp only [gysinIncl, LinearMap.coe_mk, AddHom.coe_mk, Fin.snoc_last, Pi.basisFun_apply]
    exact (Pi.single_eq_of_ne (M := fun _ ↦ K) (Fin.castSucc_lt_last i).ne' (1 : K)).symm
  · simp only [gysinIncl, LinearMap.coe_mk, AddHom.coe_mk, Fin.snoc_castSucc, Pi.basisFun_apply]
    by_cases h : k = i
    · subst h; simp
    · have h' : k.castSucc ≠ i.castSucc := fun heq ↦ h (Fin.castSucc_injective d heq)
      simp [h, h']

private lemma gysinIncl_shift {d : ℕ} (v : Fin d → K) :
    shift K (d + 1) (gysinIncl K d v) = gysinIncl K d (shift K d v) := by
  funext j
  have hsh : ∀ (m : ℕ) (w : Fin m → K) (t : Fin m),
      shift K m w t = if h : t.1 + 1 < m then w ⟨t.1 + 1, h⟩ else 0 := fun m w t ↦ by
    simpa using shift_pow_apply K m 1 w t
  rw [hsh]
  refine Fin.lastCases ?_ (fun i ↦ ?_) j
  · simp [gysinIncl]
  · simp only [gysinIncl, LinearMap.coe_mk, AddHom.coe_mk, Fin.snoc_castSucc, hsh]
    have hlt1 : i.castSucc.1 + 1 < d + 1 := by simp
    rw [dite_eq_left hlt1]
    by_cases hlt : i.1 + 1 < d
    · rw [dite_eq_left hlt]
      have heq : (⟨i.castSucc.1 + 1, hlt1⟩ : Fin (d + 1)) = (⟨i.1 + 1, hlt⟩ : Fin d).castSucc :=
        Fin.ext rfl
      rw [heq, Fin.snoc_castSucc]
    · rw [dite_eq_right hlt]
      have heq : (⟨i.castSucc.1 + 1, hlt1⟩ : Fin (d + 1)) = Fin.last d :=
        Fin.ext (by simp; omega)
      rw [heq, Fin.snoc_last]

private lemma gysinIncl_jordanBlock {d : ℕ} (v : Fin d → K) :
    jordanBlock K (d + 1) (gysinIncl K d v) = gysinIncl K d (jordanBlock K d v) := by
  simp only [jordanBlock, LinearMap.add_apply, Module.End.one_apply, map_add, gysinIncl_shift]

private def gysinLiftSubset {d a : ℕ} (T : Set.powersetCard (Fin d) a) :
    Set.powersetCard (Fin (d + 1)) a :=
  ⟨T.1.image Fin.castSucc, by
    change (T.1.image Fin.castSucc).card = a
    rw [Finset.card_image_of_injective _ (Fin.castSucc_injective d), T.2]⟩

private def gysinDropLast {d r : ℕ} (S : Set.powersetCard (Fin (d + 1)) (r + 1))
    (h : Fin.last d ∈ S.1) : Set.powersetCard (Fin d) r :=
  ⟨Finset.univ.filter fun i : Fin d ↦ i.castSucc ∈ S.1, by
    change (Finset.univ.filter fun i : Fin d ↦ i.castSucc ∈ S.1).card = r
    have himg : (Finset.univ.filter fun i : Fin d ↦ i.castSucc ∈ S.1).image Fin.castSucc =
        S.1.erase (Fin.last d) := by
      ext j
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
      refine Fin.lastCases ?_ (fun i ↦ ?_) j
      · simp [(Fin.castSucc_lt_last _).ne]
      · exact ⟨fun ⟨k, hk, hki⟩ ↦ ⟨(Fin.castSucc_lt_last i).ne,
            by rw [Fin.castSucc_injective d hki] at hk; exact hk⟩,
          fun ⟨_, hi⟩ ↦ ⟨i, hi, rfl⟩⟩
    have hcard := congrArg Finset.card himg
    rw [Finset.card_image_of_injective _ (Fin.castSucc_injective d),
      Finset.card_erase_of_mem h, S.2] at hcard
    omega⟩

private def gysinAddLast {d r : ℕ} (T : Set.powersetCard (Fin d) r) :
    Set.powersetCard (Fin (d + 1)) (r + 1) :=
  ⟨insert (Fin.last d) (T.1.image Fin.castSucc), by
    change (insert (Fin.last d) (T.1.image Fin.castSucc)).card = r + 1
    have hnot : Fin.last d ∉ T.1.image Fin.castSucc := by
      simp only [Finset.mem_image, not_exists, not_and]
      intro i _; exact (Fin.castSucc_lt_last i).ne
    rw [Finset.card_insert_of_notMem hnot,
      Finset.card_image_of_injective _ (Fin.castSucc_injective d), T.2]⟩

private lemma gysinDropLast_addLast {d r : ℕ} (T : Set.powersetCard (Fin d) r)
    (h : Fin.last d ∈ (gysinAddLast T).1) :
    gysinDropLast (gysinAddLast T) h = T := by
  apply Subtype.ext; ext i
  simp only [gysinDropLast, gysinAddLast, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_insert, Finset.mem_image]
  constructor
  · rintro (hEq | ⟨j, hj, hji⟩)
    · exact absurd hEq (Fin.castSucc_lt_last i).ne
    · rwa [← Fin.castSucc_injective d hji]
  · intro hi; exact Or.inr ⟨i, hi, rfl⟩

private lemma gysinAddLast_dropLast {d r : ℕ} (S : Set.powersetCard (Fin (d + 1)) (r + 1))
    (h : Fin.last d ∈ S.1) :
    gysinAddLast (gysinDropLast S h) = S := by
  apply Subtype.ext; ext j
  simp only [gysinAddLast, gysinDropLast, Finset.mem_insert, Finset.mem_image, Finset.mem_filter,
    Finset.mem_univ, true_and]
  refine Fin.lastCases ?_ (fun i ↦ ?_) j
  · simp [h]
  · simp only [(Fin.castSucc_lt_last i).ne, false_or]
    exact ⟨fun ⟨k, hk, hki⟩ ↦ by rwa [← Fin.castSucc_injective d hki], fun hi ↦ ⟨i, hi, rfl⟩⟩

private lemma gysinLiftSubset_emb {d a : ℕ} (T : Set.powersetCard (Fin d) a) (i : Fin a) :
    Set.powersetCard.ofFinEmbEquiv.symm (gysinLiftSubset T) i =
      (Set.powersetCard.ofFinEmbEquiv.symm T i).castSucc := by
  simp only [Set.powersetCard.ofFinEmbEquiv_symm_apply]
  have hmem : ∀ k : Fin a, (T.1.orderEmbOfFin T.2 k).castSucc ∈ (gysinLiftSubset T).1 :=
    fun k ↦ Finset.mem_image.mpr ⟨_, Finset.orderEmbOfFin_mem T.1 T.2 k, rfl⟩
  have hmono : StrictMono (fun k : Fin a ↦ (T.1.orderEmbOfFin T.2 k).castSucc) :=
    fun k₁ k₂ hlt ↦ Fin.castSucc_lt_castSucc_iff.mpr ((T.1.orderEmbOfFin T.2).strictMono hlt)
  exact congrFun (Finset.orderEmbOfFin_unique (s := (gysinLiftSubset T).1)
    (gysinLiftSubset T).2 hmem hmono).symm i

private lemma gysinAddLast_emb {d r : ℕ} (T : Set.powersetCard (Fin d) r) (j : Fin (r + 1)) :
    Set.powersetCard.ofFinEmbEquiv.symm (gysinAddLast T) j =
      Fin.append (fun i ↦ (Set.powersetCard.ofFinEmbEquiv.symm T i).castSucc)
        (fun _ : Fin 1 ↦ Fin.last d) j := by
  simp only [Set.powersetCard.ofFinEmbEquiv_symm_apply]
  let f : Fin (r + 1) → Fin (d + 1) :=
    Fin.append (fun i ↦ (T.1.orderEmbOfFin T.2 i).castSucc) (fun _ : Fin 1 ↦ Fin.last d)
  have hmem : ∀ k : Fin (r + 1), f k ∈ (gysinAddLast T).1 := fun k ↦ by
    refine Fin.lastCases ?_ (fun i ↦ ?_) k
    · change Fin.append _ _ (Fin.natAdd r 0) ∈ _
      rw [Fin.append_right]; exact Finset.mem_insert_self _ _
    · change Fin.append _ _ (Fin.castAdd 1 i) ∈ _
      rw [Fin.append_left]
      exact Finset.mem_insert_of_mem (Finset.mem_image.mpr
        ⟨_, Finset.orderEmbOfFin_mem T.1 T.2 i, rfl⟩)
  have hmono : StrictMono f := by
    intro a b
    refine Fin.lastCases ?_ (fun a' ↦ ?_) a
    · intro hab; exfalso; exact not_lt_of_ge (Fin.le_last b) hab
    · refine Fin.lastCases ?_ (fun b' ↦ ?_) b
      · intro _
        change Fin.append _ _ (Fin.castAdd 1 a') < Fin.append _ _ (Fin.natAdd r 0)
        rw [Fin.append_left, Fin.append_right]
        exact Fin.castSucc_lt_last _
      · intro hab
        change Fin.append _ _ (Fin.castAdd 1 a') < Fin.append _ _ (Fin.castAdd 1 b')
        rw [Fin.append_left, Fin.append_left]
        exact Fin.castSucc_lt_castSucc_iff.mpr
          ((T.1.orderEmbOfFin T.2).strictMono (Fin.castSucc_lt_castSucc_iff.mp hab))
  exact congrFun (Finset.orderEmbOfFin_unique (s := (gysinAddLast T).1)
    (gysinAddLast T).2 hmem hmono).symm j

private noncomputable def gysinMapIncl (K : Type*) [Field K] (d r : ℕ) :
    (⋀[K]^(r + 1) (Fin d → K)) →ₗ[K] (⋀[K]^(r + 1) (Fin (d + 1) → K)) :=
  exteriorPower.map (r + 1) (gysinIncl K d)

private noncomputable def gysinMapProj (K : Type*) [Field K] (d r : ℕ) :
    (⋀[K]^(r + 1) (Fin (d + 1) → K)) →ₗ[K] (⋀[K]^r (Fin d → K)) :=
  ((Pi.basisFun K (Fin (d + 1))).exteriorPower (r + 1)).constr K fun S ↦
    if h : Fin.last d ∈ S.1 then
      (Pi.basisFun K (Fin d)).exteriorPower r (gysinDropLast S h)
    else 0

private lemma gysinMapIncl_basis (d r : ℕ) (T : Set.powersetCard (Fin d) (r + 1)) :
    gysinMapIncl K d r ((Pi.basisFun K (Fin d)).exteriorPower (r + 1) T) =
      (Pi.basisFun K (Fin (d + 1))).exteriorPower (r + 1) (gysinLiftSubset T) := by
  simp only [gysinMapIncl, exteriorPower.basis_apply, exteriorPower.ιMulti_family,
    exteriorPower.map_apply_ιMulti]
  congr 1; funext i
  simp only [Function.comp_apply, gysinIncl_basis, gysinLiftSubset_emb]

private lemma gysinMapProj_basis (d r : ℕ) (S : Set.powersetCard (Fin (d + 1)) (r + 1)) :
    gysinMapProj K d r ((Pi.basisFun K (Fin (d + 1))).exteriorPower (r + 1) S) =
      if h : Fin.last d ∈ S.1 then
        (Pi.basisFun K (Fin d)).exteriorPower r (gysinDropLast S h)
      else 0 := by
  rw [gysinMapProj, Basis.constr_basis]

private lemma gysinMapProj_addLast (d r : ℕ) (T : Set.powersetCard (Fin d) r) :
    gysinMapProj K d r ((Pi.basisFun K (Fin (d + 1))).exteriorPower (r + 1) (gysinAddLast T)) =
      (Pi.basisFun K (Fin d)).exteriorPower r T := by
  have hmem : Fin.last d ∈ (gysinAddLast T).1 := Finset.mem_insert_self _ _
  rw [gysinMapProj_basis, dite_eq_left hmem, gysinDropLast_addLast]

private lemma gysinMapProj_lift (d r : ℕ) (T : Set.powersetCard (Fin d) (r + 1)) :
    gysinMapProj K d r ((Pi.basisFun K (Fin (d + 1))).exteriorPower (r + 1) (gysinLiftSubset T)) =
      0 := by
  have hnot : Fin.last d ∉ (gysinLiftSubset T).1 := by
    simp only [gysinLiftSubset, Finset.mem_image, not_exists, not_and]
    intro i _; exact (Fin.castSucc_lt_last i).ne
  rw [gysinMapProj_basis, dite_eq_right hnot]

private lemma gysinMapIncl_injective (d r : ℕ) : Function.Injective (gysinMapIncl K d r) := by
  classical
  let B := (Pi.basisFun K (Fin (d + 1))).exteriorPower (r + 1)
  let Br1 := (Pi.basisFun K (Fin d)).exteriorPower (r + 1)
  rw [injective_iff_map_eq_zero]
  intro x hx
  rw [← Br1.sum_repr x] at hx ⊢
  rw [map_sum] at hx
  have hx' : ∑ T : Set.powersetCard (Fin d) (r + 1),
      (Br1.repr x T) • B (gysinLiftSubset T) = 0 := by
    refine Eq.trans (Finset.sum_congr rfl fun T _ ↦ ?_) hx
    rw [map_smul]; exact (congrArg _ (gysinMapIncl_basis d r T)).symm
  have hcoeff : ∀ T, Br1.repr x T = 0 := fun T ↦ by
    have h0 := congrArg (fun v ↦ B.repr v (gysinLiftSubset T)) hx'
    rw [map_sum, Finsupp.finsetSum_apply, map_zero, Finsupp.zero_apply] at h0
    rw [Finset.sum_eq_single T] at h0
    · simpa [map_smul, Basis.repr_self] using h0
    · intro U _ hUT
      have hne : gysinLiftSubset U ≠ gysinLiftSubset T := fun hEq ↦ hUT (by
        apply Subtype.ext; ext i
        have := congrArg (fun S ↦ i.castSucc ∈ S.1) hEq
        simpa [gysinLiftSubset] using this)
      rw [map_smul, Basis.repr_self, Finsupp.smul_apply,
        Finsupp.single_eq_of_ne hne.symm, smul_zero]
    · intro hnot; exact absurd (Finset.mem_univ T) hnot
  simp [hcoeff]

private lemma gysinMapProj_surjective (d r : ℕ) : Function.Surjective (gysinMapProj K d r) := by
  let B := (Pi.basisFun K (Fin (d + 1))).exteriorPower (r + 1)
  let Br := (Pi.basisFun K (Fin d)).exteriorPower r
  intro y
  refine ⟨∑ T : Set.powersetCard (Fin d) r, (Br.repr y T) • B (gysinAddLast T), ?_⟩
  rw [map_sum]
  have hsum : ∑ T : Set.powersetCard (Fin d) r,
      gysinMapProj K d r ((Br.repr y T) • B (gysinAddLast T)) =
      ∑ T : Set.powersetCard (Fin d) r, (Br.repr y T) • Br T :=
    Finset.sum_congr rfl fun T _ ↦ by rw [map_smul]; exact congrArg _ (gysinMapProj_addLast d r T)
  rw [hsum]
  exact Br.sum_repr y

private lemma gysin_range_eq_ker (d r : ℕ) :
    LinearMap.range (gysinMapIncl K d r) = LinearMap.ker (gysinMapProj K d r) := by
  classical
  let B := (Pi.basisFun K (Fin (d + 1))).exteriorPower (r + 1)
  let Br1 := (Pi.basisFun K (Fin d)).exteriorPower (r + 1)
  let Br := (Pi.basisFun K (Fin d)).exteriorPower r
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    rw [LinearMap.mem_ker, ← Br1.sum_repr x, map_sum, map_sum]
    refine Finset.sum_eq_zero fun T _ ↦ ?_
    rw [map_smul, map_smul, gysinMapIncl_basis, gysinMapProj_lift, smul_zero]
  · intro y hy
    rw [LinearMap.mem_ker] at hy
    rw [← B.sum_repr y] at hy ⊢
    have hkill : ∀ S : Set.powersetCard (Fin (d + 1)) (r + 1),
        Fin.last d ∈ S.1 → B.repr y S = 0 := fun S hS ↦ by
      rw [map_sum] at hy
      have h0 := congrArg (fun v ↦ Br.repr v (gysinDropLast S hS)) hy
      rw [map_sum, Finsupp.finsetSum_apply, map_zero, Finsupp.zero_apply] at h0
      rw [Finset.sum_eq_single S] at h0
      · rw [map_smul, show gysinMapProj K d r (B S) = Br (gysinDropLast S hS) by
            rw [gysinMapProj_basis, dite_eq_left hS],
          map_smul, Basis.repr_self, Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul,
          mul_one] at h0
        exact h0
      · intro U _ hUS
        rw [map_smul, show gysinMapProj K d r (B U) =
            if h : Fin.last d ∈ U.1 then Br (gysinDropLast U h) else 0 from
          gysinMapProj_basis d r U]
        split_ifs with hU
        · have hne : gysinDropLast U hU ≠ gysinDropLast S hS := fun hEq ↦ hUS (by
            rw [← gysinAddLast_dropLast U hU, ← gysinAddLast_dropLast S hS, hEq])
          rw [map_smul, Basis.repr_self, Finsupp.smul_apply, Finsupp.single_eq_of_ne hne.symm,
            smul_zero]
        · simp
      · intro hnot; exact absurd (Finset.mem_univ S) hnot
    refine Submodule.sum_mem _ fun S _ ↦ ?_
    by_cases hS : Fin.last d ∈ S.1
    · rw [hkill S hS, zero_smul]; exact Submodule.zero_mem _
    · let TS : Set.powersetCard (Fin d) (r + 1) :=
        ⟨Finset.univ.filter fun i : Fin d ↦ i.castSucc ∈ S.1, by
          change (Finset.univ.filter fun i : Fin d ↦ i.castSucc ∈ S.1).card = r + 1
          have himg : (Finset.univ.filter fun i : Fin d ↦ i.castSucc ∈ S.1).image
              Fin.castSucc = S.1 := by
            ext j
            simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
            refine Fin.lastCases ?_ (fun i ↦ ?_) j
            · simp [hS, (Fin.castSucc_lt_last _).ne]
            · exact ⟨fun ⟨k, hk, hki⟩ ↦ by rwa [← Fin.castSucc_injective d hki],
                fun hi ↦ ⟨i, hi, rfl⟩⟩
          have hcard := congrArg Finset.card himg
          rw [Finset.card_image_of_injective _ (Fin.castSucc_injective d), S.2] at hcard
          exact hcard⟩
      have hS_eq : S = gysinLiftSubset TS := by
        apply Subtype.ext; ext j
        simp only [gysinLiftSubset, TS, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
          true_and]
        refine Fin.lastCases ?_ (fun i ↦ ?_) j
        · simp [hS, (Fin.castSucc_lt_last _).ne]
        · exact ⟨fun hi ↦ ⟨i, hi, rfl⟩,
            fun ⟨k, hk, hki⟩ ↦ by rwa [← Fin.castSucc_injective d hki]⟩
      refine ⟨(B.repr y S) • Br1 TS, ?_⟩
      rw [map_smul, gysinMapIncl_basis, ← hS_eq]

private lemma gysinMapIncl_derivationExt (d r : ℕ) (x : ⋀[K]^(r + 1) (Fin d → K)) :
    gysinMapIncl K d r (derivationExt (r + 1) (shift K d) x) =
      derivationExt (r + 1) (shift K (d + 1)) (gysinMapIncl K d r x) := by
  have hcomp : (gysinMapIncl K d r).comp (derivationExt (r + 1) (shift K d)) =
      (derivationExt (r + 1) (shift K (d + 1))).comp (gysinMapIncl K d r) := by
    apply exteriorPower.linearMap_ext; apply AlternatingMap.ext; intro v
    change gysinMapIncl K d r
        (derivationExt (r + 1) (shift K d) (exteriorPower.ιMulti K (r + 1) v)) =
      derivationExt (r + 1) (shift K (d + 1))
        (gysinMapIncl K d r (exteriorPower.ιMulti K (r + 1) v))
    simp only [gysinMapIncl, derivationExt_ιMulti, map_sum, exteriorPower.map_apply_ιMulti]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    congr 1; funext i
    by_cases hij : i = j
    · subst hij; simp [gysinIncl_shift]
    · simp [hij]
  exact LinearMap.congr_fun hcomp x

private lemma gysinMapIncl_extMap (d r : ℕ) (x : ⋀[K]^(r + 1) (Fin d → K)) :
    gysinMapIncl K d r (extMap (r + 1) (jordanBlock K d) x) =
      extMap (r + 1) (jordanBlock K (d + 1)) (gysinMapIncl K d r x) := by
  have hcomp : (gysinMapIncl K d r).comp (extMap (r + 1) (jordanBlock K d)) =
      (extMap (r + 1) (jordanBlock K (d + 1))).comp (gysinMapIncl K d r) := by
    apply exteriorPower.linearMap_ext; apply AlternatingMap.ext; intro v
    change gysinMapIncl K d r
        (extMap (r + 1) (jordanBlock K d) (exteriorPower.ιMulti K (r + 1) v)) =
      extMap (r + 1) (jordanBlock K (d + 1))
        (gysinMapIncl K d r (exteriorPower.ιMulti K (r + 1) v))
    simp only [gysinMapIncl, extMap, exteriorPower.map_apply_ιMulti]
    congr 1; funext i; exact (gysinIncl_jordanBlock (v i)).symm
  exact LinearMap.congr_fun hcomp x

private lemma gysinMapProj_derivationExt (d r : ℕ) (x : ⋀[K]^(r + 1) (Fin (d + 1) → K)) :
    gysinMapProj K d r (derivationExt (r + 1) (shift K (d + 1)) x) =
      derivationExt r (shift K d) (gysinMapProj K d r x) := by
  classical
  let B := (Pi.basisFun K (Fin (d + 1))).exteriorPower (r + 1)
  let Br := (Pi.basisFun K (Fin d)).exteriorPower r
  have hcomp : (gysinMapProj K d r).comp (derivationExt (r + 1) (shift K (d + 1))) =
      (derivationExt r (shift K d)).comp (gysinMapProj K d r) := by
    apply B.ext; intro S
    simp only [LinearMap.comp_apply]
    by_cases hS : Fin.last d ∈ S.1
    · rw [gysinMapProj_basis, dite_eq_left hS]
      set T := gysinDropLast S hS
      rw [derivationExt_shift_basis, derivationExt_shift_basis, map_sum]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_attach S.1 ⟨Fin.last d, hS⟩)]
      have hlast0 : gysinMapProj K d r (if h : 1 ≤ (Fin.last d).1 ∧
            (⟨(Fin.last d).1 - 1, by omega⟩ : Fin (d + 1)) ∉ S.1 then
          B (shiftPowSubset le_rfl S (Fin.last d) hS h.1 h.2) else 0) = 0 := by
        split_ifs with hc
        · rw [gysinMapProj_basis]
          have hnot_last : Fin.last d ∉
              (shiftPowSubset le_rfl S (Fin.last d) hS hc.1 hc.2).1 := by
            simp only [shiftPowSubset, Finset.mem_insert, Finset.mem_erase, not_or, not_and]
            refine ⟨fun hEq ↦ ?_, fun hne _ ↦ hne rfl⟩
            have := congrArg Fin.val hEq
            dsimp at this; omega
          rw [dite_eq_right hnot_last]
        · exact map_zero _
      rw [hlast0, zero_add]
      refine Finset.sum_bij (fun x hx ↦
        ⟨⟨x.1.1, by
          have hne : x.1 ≠ Fin.last d := fun hEq ↦
            (Finset.mem_erase.mp hx).1 (Subtype.ext hEq)
          have hval : x.1.1 ≠ d := fun h ↦ hne (Fin.ext h)
          have := x.1.2; omega⟩, by
          simp only [T, gysinDropLast, Finset.mem_filter, Finset.mem_univ, true_and]
          exact x.2⟩) ?_ ?_ ?_ ?_
      · intro x _; exact Finset.mem_attach _ _
      · intro x₁ _ x₂ _ hEq
        exact Subtype.ext (Fin.ext (congrArg (fun z ↦ z.1.1) hEq))
      · intro i _
        have hi_inS : i.1.castSucc ∈ S.1 := (Finset.mem_filter.mp i.2).2
        refine ⟨⟨i.1.castSucc, hi_inS⟩, Finset.mem_erase.mpr ⟨?_, Finset.mem_attach _ _⟩,
          Subtype.ext (Fin.ext rfl)⟩
        intro hEq
        exact (Fin.castSucc_lt_last i.1).ne (congrArg Subtype.val hEq)
      · intro x hx
        dsimp only
        have hx_ne : x.1 ≠ Fin.last d := fun hEq ↦
          (Finset.mem_erase.mp hx).1 (Subtype.ext hEq)
        have hx_val : x.1.1 ≠ d := fun h ↦ hx_ne (Fin.ext h)
        set i : Fin d := ⟨x.1.1, by have := x.1.2; omega⟩
        have hcond : (1 ≤ x.1.1 ∧ (⟨x.1.1 - 1, by omega⟩ : Fin (d + 1)) ∉ S.1) ↔
            (1 ≤ i.1 ∧ (⟨i.1 - 1, by omega⟩ : Fin d) ∉ T.1) := by
          simp only [T, gysinDropLast, Finset.mem_filter, Finset.mem_univ, true_and]; rfl
        by_cases hc : 1 ≤ x.1.1 ∧ (⟨x.1.1 - 1, by omega⟩ : Fin (d + 1)) ∉ S.1
        · have hc' : 1 ≤ i.1 ∧ (⟨i.1 - 1, by omega⟩ : Fin d) ∉ T.1 := hcond.mp hc
          rw [dite_eq_left hc, dite_eq_left hc', gysinMapProj_basis]
          have hlast_in : Fin.last d ∈ (shiftPowSubset le_rfl S x.1 x.2 hc.1 hc.2).1 := by
            simp only [shiftPowSubset, Finset.mem_insert, Finset.mem_erase]
            exact Or.inr ⟨hx_ne.symm, hS⟩
          rw [dite_eq_left hlast_in]
          congr 1; apply Subtype.ext; ext k
          simp only [gysinDropLast, shiftPowSubset, Finset.mem_filter, Finset.mem_univ,
            true_and, Finset.mem_insert, Finset.mem_erase]
          constructor
          · rintro (hEq | ⟨hne, hk⟩)
            · left; exact Fin.ext (congrArg (Fin.val : Fin (d + 1) → ℕ) hEq)
            · right
              refine ⟨fun hk_eq ↦ hne (Fin.ext (by change k.1 = x.1.1; rw [hk_eq])), ?_⟩
              simp only [T, gysinDropLast, Finset.mem_filter, Finset.mem_univ, true_and]
              exact hk
          · rintro (rfl | ⟨hne, hk⟩)
            · left; exact Fin.ext rfl
            · right
              refine ⟨fun hk_eq ↦ hne (Fin.ext (congrArg (Fin.val : Fin (d + 1) → ℕ) hk_eq)), ?_⟩
              exact (Finset.mem_filter.mp hk).2
        · have hc' : ¬ (1 ≤ i.1 ∧ (⟨i.1 - 1, by omega⟩ : Fin d) ∉ T.1) :=
            fun h ↦ hc (hcond.mpr h)
          rw [dite_eq_right hc, dite_eq_right hc', map_zero]
    · rw [gysinMapProj_basis, dite_eq_right hS, map_zero]
      have hmem_range : B S ∈ LinearMap.range (gysinMapIncl K d r) := by
        rw [gysin_range_eq_ker, LinearMap.mem_ker, gysinMapProj_basis, dite_eq_right hS]
      rcases hmem_range with ⟨z, hz⟩
      rw [← hz, ← gysinMapIncl_derivationExt d r z]
      have : gysinMapIncl K d r (derivationExt (r + 1) (shift K d) z) ∈
          LinearMap.ker (gysinMapProj K d r) := by
        rw [← gysin_range_eq_ker]; exact LinearMap.mem_range_self _ _
      exact LinearMap.mem_ker.mp this
  exact LinearMap.congr_fun hcomp x

private lemma gysinMapProj_extMap (d r : ℕ) (x : ⋀[K]^(r + 1) (Fin (d + 1) → K)) :
    gysinMapProj K d r (extMap (r + 1) (jordanBlock K (d + 1)) x) =
      extMap r (jordanBlock K d) (gysinMapProj K d r x) := by
  classical
  let bd := Pi.basisFun K (Fin d)
  let bd1 := Pi.basisFun K (Fin (d + 1))
  let B := bd1.exteriorPower (r + 1)
  let Br := bd.exteriorPower r
  have hwedge_last : ∀ T : Set.powersetCard (Fin d) r,
      B (gysinAddLast T) = exteriorPower.wedge K (Fin (d + 1) → K) r 1
        (exteriorPower.map r (gysinIncl K d) (Br T))
        (exteriorPower.ιMulti K 1 (fun _ ↦ bd1 (Fin.last d))) := fun T ↦ by
    simp only [B, Br, exteriorPower.basis_apply, exteriorPower.ιMulti_family,
      exteriorPower.map_apply_ιMulti, exteriorPower.wedge_ιMulti]
    congr 1; funext j
    simp only [Function.comp_apply]
    rw [gysinAddLast_emb T j]
    refine Fin.lastCases ?_ (fun i ↦ ?_) j
    · change bd1 (Fin.append _ _ (Fin.natAdd r 0)) =
        Fin.append _ _ (Fin.natAdd r 0)
      rw [Fin.append_right, Fin.append_right]
    · change bd1 (Fin.append _ _ (Fin.castAdd 1 i)) =
        Fin.append _ _ (Fin.castAdd 1 i)
      rw [Fin.append_left, Fin.append_left]
      exact (gysinIncl_basis (K := K) _).symm
  have hπ_wedge_last : ∀ z : ⋀[K]^r (Fin d → K),
      gysinMapProj K d r (exteriorPower.wedge K (Fin (d + 1) → K) r 1
        (exteriorPower.map r (gysinIncl K d) z)
        (exteriorPower.ιMulti K 1 (fun _ ↦ bd1 (Fin.last d)))) = z := fun z ↦ by
    rw [← Br.sum_repr z]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]
    refine Finset.sum_congr rfl fun T _ ↦ ?_
    rw [← hwedge_last T, gysinMapProj_addLast]
  have hext_w : ∀ (f : Module.End K (Fin (d + 1) → K))
      (u : ⋀[K]^r (Fin (d + 1) → K)) (v : ⋀[K]^1 (Fin (d + 1) → K)),
      extMap (r + 1) f (exteriorPower.wedge K (Fin (d + 1) → K) r 1 u v) =
        exteriorPower.wedge K (Fin (d + 1) → K) r 1 (extMap r f u) (extMap 1 f v) := by
    intro f
    have hbilin : (exteriorPower.wedge K (Fin (d + 1) → K) r 1).compr₂ (extMap (r + 1) f) =
        (exteriorPower.wedge K (Fin (d + 1) → K) r 1).compl₁₂ (extMap r f) (extMap 1 f) := by
      apply exteriorPower.linearMap_ext; apply AlternatingMap.ext; intro u'
      apply exteriorPower.linearMap_ext; apply AlternatingMap.ext; intro v'
      change extMap (r + 1) f (exteriorPower.wedge K (Fin (d + 1) → K) r 1
          (exteriorPower.ιMulti K r u') (exteriorPower.ιMulti K 1 v')) =
        exteriorPower.wedge K (Fin (d + 1) → K) r 1
          (extMap r f (exteriorPower.ιMulti K r u')) (extMap 1 f (exteriorPower.ιMulti K 1 v'))
      simp only [exteriorPower.wedge_ιMulti, extMap, exteriorPower.map_apply_ιMulti]
      congr 1; funext j
      refine Fin.lastCases ?_ (fun i ↦ ?_) j
      · change f (Fin.append u' v' (Fin.natAdd r 0)) =
          Fin.append (f ∘ u') (f ∘ v') (Fin.natAdd r 0)
        rw [Fin.append_right, Fin.append_right]; rfl
      · change f (Fin.append u' v' (Fin.castAdd 1 i)) =
          Fin.append (f ∘ u') (f ∘ v') (Fin.castAdd 1 i)
        rw [Fin.append_left, Fin.append_left]; rfl
    exact fun u v ↦ LinearMap.congr_fun (LinearMap.congr_fun hbilin u) v
  have hwnat : ∀ (u : ⋀[K]^r (Fin d → K)) (v : ⋀[K]^1 (Fin d → K)),
      gysinMapIncl K d r (exteriorPower.wedge K (Fin d → K) r 1 u v) =
        exteriorPower.wedge K (Fin (d + 1) → K) r 1
          (exteriorPower.map r (gysinIncl K d) u)
          (exteriorPower.map 1 (gysinIncl K d) v) := by
    have hbilin : (exteriorPower.wedge K (Fin d → K) r 1).compr₂ (gysinMapIncl K d r) =
        (exteriorPower.wedge K (Fin (d + 1) → K) r 1).compl₁₂
          (exteriorPower.map r (gysinIncl K d)) (exteriorPower.map 1 (gysinIncl K d)) := by
      apply exteriorPower.linearMap_ext; apply AlternatingMap.ext; intro u'
      apply exteriorPower.linearMap_ext; apply AlternatingMap.ext; intro v'
      change gysinMapIncl K d r (exteriorPower.wedge K (Fin d → K) r 1
          (exteriorPower.ιMulti K r u') (exteriorPower.ιMulti K 1 v')) =
        exteriorPower.wedge K (Fin (d + 1) → K) r 1
          (exteriorPower.map r (gysinIncl K d) (exteriorPower.ιMulti K r u'))
          (exteriorPower.map 1 (gysinIncl K d) (exteriorPower.ιMulti K 1 v'))
      simp only [gysinMapIncl, exteriorPower.wedge_ιMulti, exteriorPower.map_apply_ιMulti]
      congr 1; funext j
      refine Fin.lastCases ?_ (fun i ↦ ?_) j
      · change gysinIncl K d (Fin.append u' v' (Fin.natAdd r 0)) =
          Fin.append _ _ (Fin.natAdd r 0)
        rw [Fin.append_right, Fin.append_right]; rfl
      · change gysinIncl K d (Fin.append u' v' (Fin.castAdd 1 i)) =
          Fin.append _ _ (Fin.castAdd 1 i)
        rw [Fin.append_left, Fin.append_left]; rfl
    exact fun u v ↦ LinearMap.congr_fun (LinearMap.congr_fun hbilin u) v
  have hcomp : (gysinMapProj K d r).comp (extMap (r + 1) (jordanBlock K (d + 1))) =
      (extMap r (jordanBlock K d)).comp (gysinMapProj K d r) := by
    apply B.ext; intro S
    simp only [LinearMap.comp_apply]
    by_cases hS : Fin.last d ∈ S.1
    · rw [gysinMapProj_basis, dite_eq_left hS]
      set T := gysinDropLast S hS
      have hS_eq : S = gysinAddLast T := (gysinAddLast_dropLast S hS).symm
      rw [hS_eq, hwedge_last T, hext_w]
      have hmap_r : extMap r (jordanBlock K (d + 1)) (exteriorPower.map r (gysinIncl K d) (Br T)) =
          exteriorPower.map r (gysinIncl K d) (extMap r (jordanBlock K d) (Br T)) := by
        have hlin : (extMap r (jordanBlock K (d + 1))).comp (exteriorPower.map r (gysinIncl K d)) =
            (exteriorPower.map r (gysinIncl K d)).comp (extMap r (jordanBlock K d)) := by
          apply exteriorPower.linearMap_ext; apply AlternatingMap.ext; intro v
          change extMap r (jordanBlock K (d + 1))
              (exteriorPower.map r (gysinIncl K d) (exteriorPower.ιMulti K r v)) =
            exteriorPower.map r (gysinIncl K d)
              (extMap r (jordanBlock K d) (exteriorPower.ιMulti K r v))
          simp only [extMap, exteriorPower.map_apply_ιMulti]
          congr 1; funext i; exact gysinIncl_jordanBlock (v i)
        exact LinearMap.congr_fun hlin (Br T)
      let wPrev : Fin d → K := if h0 : 0 < d then bd ⟨d - 1, by omega⟩ else 0
      have hjb_last : jordanBlock K (d + 1) (bd1 (Fin.last d)) =
          bd1 (Fin.last d) + gysinIncl K d wPrev := by
        simp only [jordanBlock, LinearMap.add_apply, Module.End.one_apply]
        congr 1
        have hsh := shift_pow_basis (K := K) (d := d + 1) (m := 1) (Fin.last d)
        rw [pow_one] at hsh
        rw [hsh]
        by_cases h0 : 0 < d
        · have h1 : 1 ≤ (Fin.last d).1 := h0
          simp only [h1, h0, ↓reduceDIte, wPrev]
          rw [gysinIncl_basis]; congr 1
        · have h1 : ¬ (1 ≤ (Fin.last d).1) := h0
          simp only [h1, h0, ↓reduceDIte, wPrev, map_zero]
      have hext1 : extMap 1 (jordanBlock K (d + 1))
            (exteriorPower.ιMulti K 1 (fun _ ↦ bd1 (Fin.last d))) =
          exteriorPower.ιMulti K 1 (fun _ ↦ bd1 (Fin.last d)) +
            exteriorPower.map 1 (gysinIncl K d) (exteriorPower.ιMulti K 1 (fun _ ↦ wPrev)) := by
        rw [extMap, exteriorPower.map_apply_ιMulti, exteriorPower.map_apply_ιMulti]
        have hadd : ((jordanBlock K (d + 1)) ∘ fun _ : Fin 1 ↦ bd1 (Fin.last d)) =
            Function.update (fun _ : Fin 1 ↦ bd1 (Fin.last d)) 0
              (bd1 (Fin.last d) + gysinIncl K d wPrev) := by
          funext i; fin_cases i; simp [hjb_last]
        rw [hadd, (exteriorPower.ιMulti K 1).map_update_add]
        congr 1
      rw [hmap_r, hext1, map_add, map_add, hπ_wedge_last]
      have hmem : exteriorPower.wedge K (Fin (d + 1) → K) r 1
          (exteriorPower.map r (gysinIncl K d) (extMap r (jordanBlock K d) (Br T)))
          (exteriorPower.map 1 (gysinIncl K d) (exteriorPower.ιMulti K 1 (fun _ ↦ wPrev))) ∈
          LinearMap.range (gysinMapIncl K d r) :=
        ⟨exteriorPower.wedge K (Fin d → K) r 1 (extMap r (jordanBlock K d) (Br T))
          (exteriorPower.ιMulti K 1 (fun _ ↦ wPrev)), hwnat _ _⟩
      rw [gysin_range_eq_ker] at hmem
      rw [LinearMap.mem_ker.mp hmem, add_zero]
    · rw [gysinMapProj_basis, dite_eq_right hS, map_zero]
      have hmem_range : B S ∈ LinearMap.range (gysinMapIncl K d r) := by
        rw [gysin_range_eq_ker, LinearMap.mem_ker, gysinMapProj_basis, dite_eq_right hS]
      rcases hmem_range with ⟨z, hz⟩
      rw [← hz, ← gysinMapIncl_extMap d r z]
      have : gysinMapIncl K d r (extMap (r + 1) (jordanBlock K d) z) ∈
          LinearMap.ker (gysinMapProj K d r) := by
        rw [← gysin_range_eq_ker]; exact LinearMap.mem_range_self _ _
      exact LinearMap.mem_ker.mp this
  exact LinearMap.congr_fun hcomp x

/-- **Equivariant Gysin Short Exact Sequence on `Λ^(r + 1)(J_{d + 1})`**
(`results/proof-barrier-investigation.md` Row 5 & `results/proof-barrier-investigation-check.md`
C10, `c8db08b`): for any field `K` and any `d, r : ℕ`, there is a short exact sequence
`0 → ⋀^(r + 1)(J_d) → ⋀^(r + 1)(J_{d + 1}) → ⋀^r(J_d) → 0`
equivariant for BOTH the Lie derivation `derivationExt _ (shift K _)` AND the group-like Jordan
action `extMap _ (jordanBlock K _)`. Together with `gysin_offset_arithmetic`, this formalizes the
exact Gysin sequence underlying Row 5. -/
theorem gysin_short_exact_jordanBlock (d r : ℕ) :
    ∃ (ι : (⋀[K]^(r + 1) (Fin d → K)) →ₗ[K] (⋀[K]^(r + 1) (Fin (d + 1) → K)))
      (π : (⋀[K]^(r + 1) (Fin (d + 1) → K)) →ₗ[K] (⋀[K]^r (Fin d → K))),
      Function.Injective ι ∧
      Function.Surjective π ∧
      LinearMap.range ι = LinearMap.ker π ∧
      (∀ x, ι (derivationExt (r + 1) (shift K d) x) =
        derivationExt (r + 1) (shift K (d + 1)) (ι x)) ∧
      (∀ x, π (derivationExt (r + 1) (shift K (d + 1)) x) =
        derivationExt r (shift K d) (π x)) ∧
      (∀ x, ι (extMap (r + 1) (jordanBlock K d) x) =
        extMap (r + 1) (jordanBlock K (d + 1)) (ι x)) ∧
      (∀ x, π (extMap (r + 1) (jordanBlock K (d + 1)) x) =
        extMap r (jordanBlock K d) (π x)) :=
  ⟨gysinMapIncl K d r, gysinMapProj K d r, gysinMapIncl_injective d r, gysinMapProj_surjective d r,
    gysin_range_eq_ker d r, gysinMapIncl_derivationExt d r, gysinMapProj_derivationExt d r,
    gysinMapIncl_extMap d r, gysinMapProj_extMap d r⟩

end WeightGradingAndHodge

section WeightMatrixCertificates

variable {K : Type*} [Field K]

/-- Strictly increasing lists of length `r` with elements in `[start, d)` summing to `w`. -/
private def incTuplesFrom (start d : ℕ) : ℕ → ℕ → List (List ℕ)
  | 0, 0 => [[]]
  | 0, _ + 1 => []
  | r + 1, w =>
    (List.range (d - start)).flatMap fun k ↦
      let x := start + k
      if x ≤ w then
        (incTuplesFrom (x + 1) d r (w - x)).map (x :: ·)
      else []

/-- Strictly increasing `r`-tuples in `Fin d` of total weight `w`. -/
private def incTuples (r d w : ℕ) : List (List ℕ) :=
  incTuplesFrom 0 d r w

/-- Insert `a` into a strictly increasing `List ℕ`. -/
private def insertSorted (a : ℕ) : List ℕ → List ℕ
  | [] => [a]
  | b :: bs => if a < b then a :: b :: bs else b :: insertSorted a bs

/-- Entry `(Lout, Lin)` in `ZMod 3` of `derivationExt r (shift K d ^ m)` in the weight basis. -/
private def lieStepEntry (m : ℕ) (Lout Lin : List ℕ) : ZMod 3 :=
  match Lin.find? (fun x ↦
    decide (m ≤ x ∧ x - m ∉ Lin ∧ Lout = insertSorted (x - m) (Lin.erase x))) with
  | none => 0
  | some x =>
    if (Lin.filter (fun y ↦ decide (x - m < y ∧ y < x))).length % 2 = 0 then 1 else 2

/-- Weight-`w` block matrix in `ZMod 3` of `derivationExt r (shift K d ^ m)` mapping weight
`w + m` to weight `w`. -/
private def lieStepMat (r d m w : ℕ) :
    Matrix (Fin (incTuples r d w).length) (Fin (incTuples r d (w + m)).length) (ZMod 3) :=
  fun i j ↦ lieStepEntry m (incTuples r d w)[i] (incTuples r d (w + m))[j]

private lemma mem_incTuplesFrom_iff (start d r w : ℕ) (L : List ℕ) :
    L ∈ incTuplesFrom start d r w ↔
      L.length = r ∧ L.Pairwise (· < ·) ∧ (∀ x ∈ L, start ≤ x ∧ x < d) ∧ L.sum = w := by
  induction r generalizing start w L with
  | zero =>
    cases w with
    | zero =>
      simp only [incTuplesFrom, List.mem_singleton]
      constructor
      · rintro rfl; simp
      · rintro ⟨hlen, _, _, _⟩; exact List.eq_nil_of_length_eq_zero hlen
    | succ w =>
      simp only [incTuplesFrom, List.not_mem_nil, false_iff, not_and]
      intro hlen _ _ hsum
      have := List.eq_nil_of_length_eq_zero hlen
      subst this; simp at hsum
  | succ r ih =>
    simp only [incTuplesFrom, List.mem_flatMap, List.mem_range]
    constructor
    · rintro ⟨k, hk, hmem⟩
      split_ifs at hmem with hle
      · rcases List.mem_map.mp hmem with ⟨tail, htail, rfl⟩
        obtain ⟨hlen, hpair, hbnd, hsum⟩ := (ih (start + k + 1) (w - (start + k)) tail).mp htail
        refine ⟨by simp [hlen], List.pairwise_cons.mpr ⟨fun y hy ↦ by
            have := hbnd y hy; omega, hpair⟩, ?_, by simp [hsum]; omega⟩
        intro z hz
        rcases List.mem_cons.mp hz with rfl | hzt
        · omega
        · have := hbnd z hzt; omega
      · simp at hmem
    · rintro ⟨hlen, hpair, hbnd, hsum⟩
      cases L with
      | nil => simp at hlen
      | cons x tail =>
        simp only [List.length_cons, Nat.succ.injEq, List.pairwise_cons,
          List.sum_cons] at hlen hpair hsum
        have hx := hbnd x (List.mem_cons_self ..)
        refine ⟨x - start, by omega, ?_⟩
        have hxs : start + (x - start) = x := by omega
        rw [hxs, ite_eq_left (by omega : x ≤ w)]
        refine List.mem_map.mpr ⟨tail, (ih (x + 1) (w - x) tail).mpr ?_, rfl⟩
        refine ⟨hlen, hpair.2, fun y hy ↦ ?_, by omega⟩
        exact ⟨by have := hpair.1 y hy; omega, (hbnd y (List.mem_cons_of_mem x hy)).2⟩

private lemma nodup_incTuplesFrom (start d r w : ℕ) : (incTuplesFrom start d r w).Nodup := by
  induction r generalizing start w with
  | zero => cases w <;> simp [incTuplesFrom]
  | succ r ih =>
    simp only [incTuplesFrom]
    refine List.nodup_flatMap.mpr ⟨fun k _ ↦ ?_, ?_⟩
    · split_ifs with hle
      · exact (ih (start + k + 1) (w - (start + k))).map (fun _ _ h ↦ (List.cons.inj h).2)
      · exact List.nodup_nil
    · refine List.Pairwise.imp_of_mem (fun {k₁ k₂} _ _ hne ↦ ?_) (List.nodup_range)
      intro L hL₁ hL₂
      dsimp only at hL₁ hL₂
      split_ifs at hL₁ with h1
      · split_ifs at hL₂ with h2
        · rcases List.mem_map.mp hL₁ with ⟨_, _, rfl⟩
          rcases List.mem_map.mp hL₂ with ⟨_, _, heq⟩
          have := (List.cons.inj heq).1
          omega
        · simp at hL₂
      · simp at hL₁

private lemma pairwise_lt_eq_of_mem_iff {L₁ L₂ : List ℕ}
    (h₁ : L₁.Pairwise (· < ·)) (h₂ : L₂.Pairwise (· < ·))
    (hmem : ∀ x, x ∈ L₁ ↔ x ∈ L₂) : L₁ = L₂ := by
  induction L₁ generalizing L₂ with
  | nil =>
    cases L₂ with
    | nil => rfl
    | cons b bs =>
      have := (hmem b).mpr (List.mem_cons_self ..)
      simp at this
  | cons a as ih =>
    cases L₂ with
    | nil =>
      have := (hmem a).mp (List.mem_cons_self ..)
      simp at this
    | cons b bs =>
      rw [List.pairwise_cons] at h₁ h₂
      have hab : a = b := by
        have ha : a ∈ b :: bs := (hmem a).mp (List.mem_cons_self ..)
        have hb : b ∈ a :: as := (hmem b).mpr (List.mem_cons_self ..)
        rcases List.mem_cons.mp ha with rfl | habs
        · rfl
        · rcases List.mem_cons.mp hb with rfl | hbas
          · rfl
          · have h1 := h₂.1 a habs
            have h2 := h₁.1 b hbas
            omega
      subst hab
      congr 1
      refine ih h₁.2 h₂.2 fun x ↦ ?_
      have hx := hmem x
      simp only [List.mem_cons] at hx
      constructor
      · intro hxa
        rcases hx.mp (Or.inr hxa) with rfl | hxb
        · exact absurd (h₁.1 x hxa) (lt_irrefl x)
        · exact hxb
      · intro hxb
        rcases hx.mpr (Or.inr hxb) with rfl | hxa
        · exact absurd (h₂.1 x hxb) (lt_irrefl x)
        · exact hxa

private lemma mem_insertSorted_iff (a : ℕ) (L : List ℕ) (z : ℕ) :
    z ∈ insertSorted a L ↔ z = a ∨ z ∈ L := by
  induction L with
  | nil => simp [insertSorted]
  | cons b bs ih =>
    dsimp only [insertSorted]
    split_ifs
    · simp [List.mem_cons]
    · simp only [List.mem_cons, ih]; tauto

private lemma insertSorted_pairwise {a : ℕ} {L : List ℕ} (hL : L.Pairwise (· < ·))
    (hnot : a ∉ L) : (insertSorted a L).Pairwise (· < ·) := by
  induction L with
  | nil => simp [insertSorted]
  | cons b bs ih =>
    rw [List.pairwise_cons] at hL
    have hab : a ≠ b := fun h ↦ hnot (h ▸ List.mem_cons_self ..)
    have hnot' : a ∉ bs := fun h ↦ hnot (List.mem_cons_of_mem b h)
    dsimp only [insertSorted]
    split_ifs with hlt
    · refine List.pairwise_cons.mpr ⟨fun y hy ↦ ?_, List.pairwise_cons.mpr hL⟩
      rcases List.mem_cons.mp hy with rfl | hyb
      · exact hlt
      · exact lt_trans hlt (hL.1 y hyb)
    · refine List.pairwise_cons.mpr ⟨fun y hy ↦ ?_, ih hL.2 hnot'⟩
      rcases (mem_insertSorted_iff a bs y).mp hy with rfl | hyb
      · omega
      · exact hL.1 y hyb

private def powersetToList {d r : ℕ} (S : Set.powersetCard (Fin d) r) : List ℕ :=
  List.ofFn fun i : Fin r ↦ (Set.powersetCard.ofFinEmbEquiv.symm S i).1

private lemma mem_powersetToList_iff {d r : ℕ} (S : Set.powersetCard (Fin d) r) (x : ℕ) :
    x ∈ powersetToList S ↔ ∃ h : x < d, (⟨x, h⟩ : Fin d) ∈ S.1 := by
  let e : Fin r ↪o Fin d := Set.powersetCard.ofFinEmbEquiv.symm S
  have hrg : Set.range (S.1.orderEmbOfFin S.2) = (S.1 : Set (Fin d)) :=
    Finset.range_orderEmbOfFin S.1 S.2
  simp only [powersetToList, List.mem_ofFn]
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨(e i).2, Finset.orderEmbOfFin_mem S.1 S.2 i⟩
  · rintro ⟨hx, hmem⟩
    have hmem' : (⟨x, hx⟩ : Fin d) ∈ Set.range (S.1.orderEmbOfFin S.2) := by
      rw [hrg]; exact hmem
    rcases hmem' with ⟨i, hi⟩
    exact ⟨i, congrArg Fin.val hi⟩

private lemma extWeight_lt {d r : ℕ} (S : Set.powersetCard (Fin d) r) :
    extWeight S < r * d + 1 := by
  have hle : extWeight S ≤ r * d := by
    calc extWeight S = ∑ i ∈ S.1, i.1 := rfl
      _ ≤ ∑ _i ∈ S.1, d := Finset.sum_le_sum fun i _ ↦ le_of_lt i.2
      _ = S.1.card * d := by simp
      _ = r * d := by rw [S.2]
  omega

private lemma powersetToList_mem {d r : ℕ} (S : Set.powersetCard (Fin d) r) :
    powersetToList S ∈ incTuples r d (extWeight S) := by
  rw [incTuples, mem_incTuplesFrom_iff]
  let e : Fin r ↪o Fin d := Set.powersetCard.ofFinEmbEquiv.symm S
  refine ⟨List.length_ofFn, ?_, ?_, ?_⟩
  · rw [List.pairwise_iff_getElem]
    intro i j hi hj hlt
    simp only [powersetToList, List.getElem_ofFn]
    exact e.strictMono (show (⟨i, by simpa [powersetToList] using hi⟩ : Fin r) <
      ⟨j, by simpa [powersetToList] using hj⟩ from hlt)
  · intro x hx
    rcases (mem_powersetToList_iff S x).mp hx with ⟨hxd, _⟩
    exact ⟨Nat.zero_le x, hxd⟩
  · rw [powersetToList, List.sum_ofFn, extWeight]
    refine Finset.sum_bij (fun i _ ↦ e i) (fun i _ ↦ Finset.orderEmbOfFin_mem S.1 S.2 i)
      (fun _ _ _ _ h ↦ e.injective h) ?_ (fun _ _ ↦ rfl)
    intro z hz
    have hrg : Set.range (S.1.orderEmbOfFin S.2) = (S.1 : Set (Fin d)) :=
      Finset.range_orderEmbOfFin S.1 S.2
    have hmem' : z ∈ Set.range (S.1.orderEmbOfFin S.2) := by rw [hrg]; exact hz
    rcases hmem' with ⟨i, hi⟩
    exact ⟨i, Finset.mem_univ _, hi⟩

private lemma powersetToList_injective {d r : ℕ} :
    Function.Injective (powersetToList (d := d) (r := r)) := by
  intro S₁ S₂ heq
  apply Subtype.ext
  ext x
  have h1 := mem_powersetToList_iff S₁ x.1
  have h2 := mem_powersetToList_iff S₂ x.1
  rw [heq] at h1
  constructor
  · intro hx
    obtain ⟨_, hm⟩ := h2.mp (h1.mpr ⟨x.2, hx⟩)
    exact hm
  · intro hx
    obtain ⟨_, hm⟩ := h1.mp (h2.mpr ⟨x.2, hx⟩)
    exact hm

private def listToPowerset {d r w : ℕ} (i : Fin (incTuples r d w).length) :
    Set.powersetCard (Fin d) r :=
  let L := (incTuples r d w)[i]
  have hL : L ∈ incTuplesFrom 0 d r w := List.getElem_mem i.2
  have hspec := (mem_incTuplesFrom_iff 0 d r w L).mp hL
  let s : Finset (Fin d) :=
    (L.attach.map fun x ↦ (⟨x.1, (hspec.2.2.1 x.1 x.2).2⟩ : Fin d)).toFinset
  ⟨s, by
    change s.card = r
    have hnod : (L.attach.map fun x ↦ (⟨x.1, (hspec.2.2.1 x.1 x.2).2⟩ : Fin d)).Nodup := by
      have hLnod : L.Nodup := hspec.2.1.imp ne_of_lt
      refine (List.nodup_attach.mpr hLnod).map ?_
      intro a b hab
      exact Subtype.ext (congrArg Fin.val hab)
    rw [List.toFinset_card_of_nodup hnod, List.length_map, List.length_attach, hspec.1]⟩

private lemma powersetToList_listToPowerset {d r w : ℕ} (i : Fin (incTuples r d w).length) :
    powersetToList (listToPowerset (d := d) (r := r) (w := w) i) = (incTuples r d w)[i] := by
  set L := (incTuples r d w)[i]
  have hspec := (mem_incTuplesFrom_iff 0 d r w L).mp (List.getElem_mem i.2)
  have hSmem := (mem_incTuplesFrom_iff 0 d r (extWeight (listToPowerset i))
    (powersetToList (listToPowerset i))).mp (powersetToList_mem (listToPowerset i))
  refine pairwise_lt_eq_of_mem_iff hSmem.2.1 hspec.2.1 fun x ↦ ?_
  rw [mem_powersetToList_iff]
  simp only [listToPowerset, List.mem_toFinset, List.mem_map, List.mem_attach, true_and,
    Subtype.exists]
  constructor
  · rintro ⟨hx, a, ha, hfin⟩
    have : a = x := congrArg Fin.val hfin
    subst this; exact ha
  · intro hx
    exact ⟨(hspec.2.2.1 x hx).2, x, hx, rfl⟩

private lemma extWeight_listToPowerset {d r w : ℕ} (i : Fin (incTuples r d w).length) :
    extWeight (listToPowerset (d := d) (r := r) (w := w) i) = w := by
  have hmem := powersetToList_mem (listToPowerset (d := d) (r := r) (w := w) i)
  rw [powersetToList_listToPowerset] at hmem
  have h1 := ((mem_incTuplesFrom_iff 0 d r _ _).mp hmem).2.2.2
  have h2 := ((mem_incTuplesFrom_iff 0 d r w _).mp (List.getElem_mem i.2)).2.2.2
  exact h1.symm.trans h2

private def extWeightIdxEquiv (r d : ℕ) :
    Set.powersetCard (Fin d) r ≃ Σ w : Fin (r * d + 1), Fin (incTuples r d w.1).length :=
  { toFun := fun S ↦
      ⟨⟨extWeight S, extWeight_lt S⟩,
        ⟨(incTuples r d (extWeight S)).idxOf (powersetToList S),
          List.idxOf_lt_length_iff.mpr (powersetToList_mem S)⟩⟩
    invFun := fun p ↦ listToPowerset p.2
    left_inv := fun S ↦ by
      apply powersetToList_injective
      dsimp only
      rw [powersetToList_listToPowerset, Fin.getElem_fin, List.getElem_idxOf]
    right_inv := fun ⟨w, i⟩ ↦ by
      have hw : extWeight (listToPowerset (d := d) (r := r) (w := w.1) i) = w.1 :=
        extWeight_listToPowerset i
      refine Sigma.ext (Fin.ext hw) ?_
      apply heq_of_eqRec_eq (by exact congrArg (fun u : Fin (r * d + 1) ↦
        Fin (incTuples r d u.1).length) (Fin.ext hw))
      have hidx : ∀ (u : Fin (r * d + 1)) (hu : u = w)
          (j : Fin (incTuples r d u.1).length),
          (incTuples r d u.1)[j] = (incTuples r d w.1)[i] →
          (congrArg (fun v : Fin (r * d + 1) ↦ Fin (incTuples r d v.1).length) hu) ▸ j = i := by
        rintro u rfl j hj
        have hnod := nodup_incTuplesFrom 0 d r u.1
        exact Fin.ext ((List.Nodup.getElem_inj_iff hnod).mp hj)
      refine hidx ⟨extWeight (listToPowerset i), extWeight_lt _⟩ (Fin.ext hw) _ ?_
      dsimp only
      rw [Fin.getElem_fin, List.getElem_idxOf, powersetToList_listToPowerset] }

/-- Weight-graded coordinate equivalence between `⋀[K]^r (Fin d → K)` and the direct sum of its
weight spaces indexed by `incTuples r d w`. -/
private noncomputable def extWeightEquiv (K : Type*) [Field K] (r d : ℕ) :
    (⋀[K]^r (Fin d → K)) ≃ₗ[K]
      (∀ w : Fin (r * d + 1), Fin (incTuples r d w.1).length → K) :=
  (((Pi.basisFun K (Fin d)).exteriorPower r).equivFun.trans
    (LinearEquiv.funCongrLeft K K (extWeightIdxEquiv r d).symm)).trans
    { toFun := fun f w i ↦ f ⟨w, i⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      invFun := fun g p ↦ g p.1 p.2
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

private lemma extWeightEquiv_basis (r d : ℕ) (S : Set.powersetCard (Fin d) r)
    (w : Fin (r * d + 1)) (i : Fin (incTuples r d w.1).length) :
    extWeightEquiv K r d ((Pi.basisFun K (Fin d)).exteriorPower r S) w i =
      if listToPowerset i = S then 1 else 0 := by
  change ((Pi.basisFun K (Fin d)).exteriorPower r).equivFun
    ((Pi.basisFun K (Fin d)).exteriorPower r S) (listToPowerset i) = _
  rw [Basis.equivFun_self]
  simp [eq_comm]

/-- Under `extWeightEquiv`, `derivationExt r (shift K d ^ m)` acts as a weight-`-m` shift with
blocks `(lieStepMat r d m w).map φ`. -/
private lemma extWeightEquiv_derivationExt_shift_pow [CharP K 3] (r d m : ℕ) (hm : 1 ≤ m)
    (x : ⋀[K]^r (Fin d → K)) (w : Fin (r * d + 1)) :
    extWeightEquiv K r d (derivationExt r (shift K d ^ m) x) w =
      if h : w.1 + m < r * d + 1 then
        ((lieStepMat r d m w.1).map (ZMod.castHom (dvd_refl 3) K)).mulVec
          (extWeightEquiv K r d x ⟨w.1 + m, h⟩)
      else 0 := by
  set φ : ZMod 3 →+* K := ZMod.castHom (dvd_refl 3) K
  let L₁ : (⋀[K]^r (Fin d → K)) →ₗ[K] (Fin (incTuples r d w.1).length → K) :=
    (LinearMap.proj w).comp ((extWeightEquiv K r d).toLinearMap.comp
      (derivationExt r (shift K d ^ m)))
  let L₂ : (⋀[K]^r (Fin d → K)) →ₗ[K] (Fin (incTuples r d w.1).length → K) :=
    if h : w.1 + m < r * d + 1 then
      ((lieStepMat r d m w.1).map φ).mulVecLin.comp
        ((LinearMap.proj (⟨w.1 + m, h⟩ : Fin (r * d + 1))).comp
          (extWeightEquiv K r d).toLinearMap)
    else 0
  suffices hL : L₁ = L₂ by
    have hx := LinearMap.congr_fun hL x
    dsimp only [L₁, L₂] at hx
    by_cases h : w.1 + m < r * d + 1
    · rw [dite_eq_left h] at hx ⊢; exact hx
    · rw [dite_eq_right h] at hx ⊢; exact hx
  apply ((Pi.basisFun K (Fin d)).exteriorPower r).ext
  intro S
  have hL2 : L₂ ((Pi.basisFun K (Fin d)).exteriorPower r S) =
      if h : w.1 + m < r * d + 1 then
        ((lieStepMat r d m w.1).map φ).mulVec
          (extWeightEquiv K r d ((Pi.basisFun K (Fin d)).exteriorPower r S) ⟨w.1 + m, h⟩)
      else 0 := by
    dsimp only [L₂]
    by_cases h : w.1 + m < r * d + 1
    · rw [dite_eq_left h, dite_eq_left h]; rfl
    · rw [dite_eq_right h, dite_eq_right h]; rfl
  rw [hL2]
  funext i
  change extWeightEquiv K r d
      (derivationExt r (shift K d ^ m) ((Pi.basisFun K (Fin d)).exteriorPower r S)) w i = _
  rw [derivationExt_shift_pow_basis hm S, map_sum]
  simp only [Finset.sum_apply]
  let T : Set.powersetCard (Fin d) r := listToPowerset i
  have hT_w : extWeight T = w.1 := extWeight_listToPowerset i
  have hLHS : (∑ z ∈ S.1.attach,
      extWeightEquiv K r d
        (if h : m ≤ z.1.1 ∧ (⟨z.1.1 - m, by omega⟩ : Fin d) ∉ S.1 then
          ((-1 : ℤ) ^ shiftSwapCount m S z.1) •
            (Pi.basisFun K (Fin d)).exteriorPower r (shiftPowSubset hm S z.1 z.2 h.1 h.2)
        else 0) w i) =
      ∑ z ∈ S.1.attach,
        if h : m ≤ z.1.1 ∧ (⟨z.1.1 - m, by omega⟩ : Fin d) ∉ S.1 then
          if T = shiftPowSubset hm S z.1 z.2 h.1 h.2 then
            ((-1 : ℤ) ^ shiftSwapCount m S z.1 : K)
          else 0
        else 0 := by
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    split_ifs with h1 h2
    · rw [map_zsmul, Pi.smul_apply, Pi.smul_apply, extWeightEquiv_basis, ite_eq_left h2]
      simp
    · rw [map_zsmul, Pi.smul_apply, Pi.smul_apply, extWeightEquiv_basis, ite_eq_right h2, smul_zero]
    · simp
  rw [hLHS]
  by_cases hwm : extWeight S = w.1 + m
  · have hlt : w.1 + m < r * d + 1 := by rw [← hwm]; exact extWeight_lt S
    rw [dite_eq_left hlt]
    set j : Fin (incTuples r d (w.1 + m)).length :=
      ⟨(incTuples r d (w.1 + m)).idxOf (powersetToList S),
        List.idxOf_lt_length_iff.mpr (hwm ▸ powersetToList_mem S)⟩
    have hj_eq : listToPowerset j = S := by
      apply powersetToList_injective
      rw [powersetToList_listToPowerset]
      dsimp only [j]
      rw [Fin.getElem_fin, List.getElem_idxOf]
    have hRHS : (((lieStepMat r d m w.1).map φ).mulVec
        (extWeightEquiv K r d ((Pi.basisFun K (Fin d)).exteriorPower r S) ⟨w.1 + m, hlt⟩)) i =
        φ (lieStepEntry m (incTuples r d w.1)[i] (incTuples r d (w.1 + m))[j]) := by
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, extWeightEquiv_basis]
      rw [Finset.sum_eq_single j]
      · rw [ite_eq_left hj_eq, mul_one]; rfl
      · intro j' _ hj'
        have hne : listToPowerset j' ≠ S := fun h ↦ hj' (by
          have : powersetToList (listToPowerset j') = powersetToList (listToPowerset j) := by
            rw [h, hj_eq]
          rw [powersetToList_listToPowerset, powersetToList_listToPowerset] at this
          have hnod := nodup_incTuplesFrom 0 d r (w.1 + m)
          exact Fin.ext ((List.Nodup.getElem_inj_iff hnod).mp this))
        rw [ite_eq_right hne, mul_zero]
      · intro hnot; exact absurd (Finset.mem_univ j) hnot
    rw [hRHS]
    set Lout := (incTuples r d w.1)[i]
    set Lin := (incTuples r d (w.1 + m))[j]
    have hLout_eq : powersetToList T = Lout := powersetToList_listToPowerset i
    have hLin_eq : powersetToList S = Lin := by
      rw [← hj_eq]; exact powersetToList_listToPowerset j
    have hLin_spec := (mem_incTuplesFrom_iff 0 d r (w.1 + m) Lin).mp (List.getElem_mem j.2)
    have hLout_spec := (mem_incTuplesFrom_iff 0 d r w.1 Lout).mp (List.getElem_mem i.2)
    have hpred : ∀ (z : Fin d) (hz : z ∈ S.1),
        (m ≤ z.1 ∧ (⟨z.1 - m, by omega⟩ : Fin d) ∉ S.1 ∧
          (∃ h : m ≤ z.1 ∧ (⟨z.1 - m, by omega⟩ : Fin d) ∉ S.1,
            T = shiftPowSubset hm S z hz h.1 h.2)) ↔
        (m ≤ z.1 ∧ z.1 - m ∉ Lin ∧ Lout = insertSorted (z.1 - m) (Lin.erase z.1)) := by
      intro z hz
      have hnot_iff : (⟨z.1 - m, by omega⟩ : Fin d) ∉ S.1 ↔ z.1 - m ∉ Lin := by
        rw [← hLin_eq, mem_powersetToList_iff]
        exact ⟨fun h ⟨_, hm'⟩ ↦ h hm', fun h hm' ↦ h ⟨by omega, hm'⟩⟩
      constructor
      · rintro ⟨hmz, hnot, _, hTeq⟩
        refine ⟨hmz, hnot_iff.mp hnot, ?_⟩
        have hLin_er_pair : (Lin.erase z.1).Pairwise (· < ·) :=
          hLin_spec.2.1.sublist (List.erase_sublist)
        have hnot_er : z.1 - m ∉ Lin.erase z.1 :=
          fun h ↦ (hnot_iff.mp hnot) (List.mem_of_mem_erase h)
        refine pairwise_lt_eq_of_mem_iff hLout_spec.2.1
          (insertSorted_pairwise hLin_er_pair hnot_er) fun y ↦ ?_
        rw [← hLout_eq, hTeq, mem_powersetToList_iff, mem_insertSorted_iff]
        have hLin_nod : Lin.Nodup := hLin_spec.2.1.imp ne_of_lt
        rw [hLin_nod.mem_erase_iff, ← hLin_eq, mem_powersetToList_iff]
        simp only [shiftPowSubset, Finset.mem_insert, Finset.mem_erase]
        constructor
        · rintro ⟨hy, h1 | ⟨hne, hmem⟩⟩
          · left; exact congrArg Fin.val h1
          · right; exact ⟨fun h ↦ hne (Fin.ext h), hy, hmem⟩
        · rintro (rfl | ⟨hne, hy, hmem⟩)
          · exact ⟨by omega, Or.inl rfl⟩
          · exact ⟨hy, Or.inr ⟨fun h ↦ hne (congrArg Fin.val h), hmem⟩⟩
      · rintro ⟨hmz, hnotL, hLout_is⟩
        have hnotS : (⟨z.1 - m, by omega⟩ : Fin d) ∉ S.1 := hnot_iff.mpr hnotL
        refine ⟨hmz, hnotS, ⟨hmz, hnotS⟩, ?_⟩
        apply powersetToList_injective
        rw [hLout_eq, hLout_is]
        have hLin_er_pair : (Lin.erase z.1).Pairwise (· < ·) :=
          hLin_spec.2.1.sublist (List.erase_sublist)
        have hnot_er : z.1 - m ∉ Lin.erase z.1 := fun h ↦ hnotL (List.mem_of_mem_erase h)
        have hS'_pair := ((mem_incTuplesFrom_iff 0 d r _ _).mp
          (powersetToList_mem (shiftPowSubset hm S z hz hmz hnotS))).2.1
        refine pairwise_lt_eq_of_mem_iff (insertSorted_pairwise hLin_er_pair hnot_er) hS'_pair
          fun y ↦ ?_
        rw [mem_insertSorted_iff, mem_powersetToList_iff]
        have hLin_nod : Lin.Nodup := hLin_spec.2.1.imp ne_of_lt
        rw [hLin_nod.mem_erase_iff, ← hLin_eq, mem_powersetToList_iff]
        simp only [shiftPowSubset, Finset.mem_insert, Finset.mem_erase]
        constructor
        · rintro (rfl | ⟨hne, hy, hmem⟩)
          · exact ⟨by omega, Or.inl rfl⟩
          · exact ⟨hy, Or.inr ⟨fun h ↦ hne (congrArg Fin.val h), hmem⟩⟩
        · rintro ⟨hy, h1 | ⟨hne, hmem⟩⟩
          · left; exact congrArg Fin.val h1
          · right; exact ⟨fun h ↦ hne (Fin.ext h), hy, hmem⟩
    have huniq : ∀ z₁ z₂ : {z // z ∈ S.1},
        (m ≤ z₁.1.1 ∧ (⟨z₁.1.1 - m, by omega⟩ : Fin d) ∉ S.1 ∧
          (∃ h : m ≤ z₁.1.1 ∧ (⟨z₁.1.1 - m, by omega⟩ : Fin d) ∉ S.1,
            T = shiftPowSubset hm S z₁.1 z₁.2 h.1 h.2)) →
        (m ≤ z₂.1.1 ∧ (⟨z₂.1.1 - m, by omega⟩ : Fin d) ∉ S.1 ∧
          (∃ h : m ≤ z₂.1.1 ∧ (⟨z₂.1.1 - m, by omega⟩ : Fin d) ∉ S.1,
            T = shiftPowSubset hm S z₂.1 z₂.2 h.1 h.2)) → z₁ = z₂ := by
      rintro z₁ z₂ ⟨_, _, h1, hT1⟩ ⟨_, _, h2, hT2⟩
      apply Subtype.ext
      by_contra hne
      have hz1T : z₁.1 ∉ T.1 := by
        rw [hT1]; simp only [shiftPowSubset, Finset.mem_insert, Finset.mem_erase, not_or]
        exact ⟨fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega, fun h ↦ h.1 rfl⟩
      have hz1T' : z₁.1 ∈ T.1 := by
        rw [hT2]; exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hne, z₁.2⟩)
      exact hz1T hz1T'
    dsimp only [lieStepEntry]
    let pfind : ℕ → Bool := fun x ↦
      decide (m ≤ x ∧ x - m ∉ Lin ∧ Lout = insertSorted (x - m) (Lin.erase x))
    cases hfind : Lin.find? pfind with
    | none =>
      rw [map_zero]
      refine Finset.sum_eq_zero fun z _ ↦ ?_
      split_ifs with h1 h2
      · exfalso
        have hmemL : z.1.1 ∈ Lin := by rw [← hLin_eq, mem_powersetToList_iff]; exact ⟨z.1.2, z.2⟩
        have hsat := (hpred z.1 z.2).mp ⟨h1.1, h1.2, h1, h2⟩
        have hf := List.find?_eq_none.mp hfind z.1.1 hmemL
        simp [pfind, hsat] at hf
      · rfl
      · rfl
    | some x =>
      have hx_mem : x ∈ Lin := List.mem_of_find?_eq_some hfind
      have hx_sat : m ≤ x ∧ x - m ∉ Lin ∧ Lout = insertSorted (x - m) (Lin.erase x) :=
        of_decide_eq_true (List.find?_some (p := pfind) hfind)
      have hx_d : x < d := (hLin_spec.2.2.1 x hx_mem).2
      have hxS : (⟨x, hx_d⟩ : Fin d) ∈ S.1 := by
        obtain ⟨_, hm'⟩ := (mem_powersetToList_iff S x).mp (hLin_eq.symm ▸ hx_mem)
        exact hm'
      obtain ⟨hmx, hnotS, hcond, hTeq⟩ := (hpred ⟨x, hx_d⟩ hxS).mpr hx_sat
      rw [Finset.sum_eq_single (⟨⟨x, hx_d⟩, hxS⟩ : {z // z ∈ S.1})]
      · rw [dite_eq_left hcond, ite_eq_left hTeq]
        have hcount : shiftSwapCount m S ⟨x, hx_d⟩ =
            (Lin.filter (fun y ↦ decide (x - m < y ∧ y < x))).length := by
          rw [shiftSwapCount]
          have hLin_nod : Lin.Nodup := hLin_spec.2.1.imp ne_of_lt
          rw [← List.toFinset_card_of_nodup (hLin_nod.filter _)]
          refine Finset.card_bij (fun y _ ↦ y.1) ?_ (fun _ _ _ _ h ↦ Fin.ext h) ?_
          · intro y hy
            rw [Finset.mem_filter] at hy
            rw [List.mem_toFinset, List.mem_filter]
            exact ⟨by rw [← hLin_eq, mem_powersetToList_iff]; exact ⟨y.2, hy.1⟩,
              decide_eq_true hy.2⟩
          · intro y hy
            rw [List.mem_toFinset, List.mem_filter] at hy
            obtain ⟨hyd, hyS⟩ := (mem_powersetToList_iff S y).mp (hLin_eq.symm ▸ hy.1)
            exact ⟨⟨y, hyd⟩, Finset.mem_filter.mpr ⟨hyS, of_decide_eq_true hy.2⟩, rfl⟩
        rw [hcount]
        dsimp only
        set c := (Lin.filter (fun y ↦ decide (x - m < y ∧ y < x))).length
        rcases Nat.mod_two_eq_zero_or_one c with hc | hc
        · rw [ite_eq_left hc, map_one, Int.cast_neg, Int.cast_one,
            (Nat.even_iff.mpr hc).neg_one_pow]
        · have hne0 : c % 2 ≠ 0 := by omega
          rw [ite_eq_right hne0, Int.cast_neg, Int.cast_one,
            (Nat.odd_iff.mpr hc).neg_one_pow]
          have h2 : (2 : ZMod 3) = -1 := by decide
          rw [h2, map_neg, map_one]
      · intro z _ hz
        split_ifs with h1 h2
        · exact absurd (huniq z ⟨⟨x, hx_d⟩, hxS⟩ ⟨h1.1, h1.2, h1, h2⟩ ⟨hmx, hnotS, hcond, hTeq⟩) hz
        · rfl
        · rfl
      · intro hnot; exact absurd (Finset.mem_attach _ _) hnot
  · have hLHS0 : (∑ z ∈ S.1.attach,
        if h : m ≤ z.1.1 ∧ (⟨z.1.1 - m, by omega⟩ : Fin d) ∉ S.1 then
          if T = shiftPowSubset hm S z.1 z.2 h.1 h.2 then
            ((-1 : ℤ) ^ shiftSwapCount m S z.1 : K)
          else 0
        else 0) = 0 := by
      refine Finset.sum_eq_zero fun z _ ↦ ?_
      split_ifs with h1 h2
      · exfalso
        have hw := extWeight_shiftPowSubset hm S z.1 z.2 h1.1 h1.2
        rw [← h2, hT_w] at hw
        exact hwm hw.symm
      · rfl
      · rfl
    rw [hLHS0]
    symm
    split_ifs with hlt
    · simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, extWeightEquiv_basis]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hne : listToPowerset j ≠ S := fun h ↦ hwm (by
        rw [← h]; exact extWeight_listToPowerset j)
      rw [ite_eq_right hne, mul_zero]
    · rfl

private noncomputable def submodulePiEquiv {N : ℕ} {P : Fin N → Type*}
    [∀ w, AddCommGroup (P w)] [∀ w, Module K (P w)]
    (S : ∀ w : Fin N, Submodule K (P w)) :
    (Submodule.pi Set.univ S : Submodule K (∀ w : Fin N, P w)) ≃ₗ[K] (∀ w : Fin N, S w) :=
  { toFun := fun v w ↦ ⟨v.1 w, v.2 w (Set.mem_univ w)⟩
    map_add' := fun _ _ ↦ rfl
    map_smul' := fun _ _ ↦ rfl
    invFun := fun v ↦ ⟨fun w ↦ (v w).1, fun w _ ↦ (v w).2⟩
    left_inv := fun _ ↦ rfl
    right_inv := fun _ ↦ rfl }

/-- Rank of a weight-`-k` shifting linear operator equals the sum of the ranks of its blocks. -/
private lemma finrank_range_gradedShift {N k : ℕ} {P : Fin N → Type*}
    [∀ w, AddCommGroup (P w)] [∀ w, Module K (P w)] [∀ w, FiniteDimensional K (P w)]
    (T : Module.End K (∀ w : Fin N, P w))
    (f : ∀ w : Fin N, (h : w.1 + k < N) → P ⟨w.1 + k, h⟩ →ₗ[K] P w)
    (hT : ∀ x w, T x w = if h : w.1 + k < N then f w h (x ⟨w.1 + k, h⟩) else 0) :
    finrank K (LinearMap.range T) =
      ∑ w : Fin N, if h : w.1 + k < N then finrank K (LinearMap.range (f w h)) else 0 := by
  classical
  let R : ∀ w : Fin N, Submodule K (P w) :=
    fun w ↦ if h : w.1 + k < N then LinearMap.range (f w h) else ⊥
  have hrg : LinearMap.range T = Submodule.pi Set.univ R := by
    ext y
    simp only [LinearMap.mem_range, Submodule.mem_pi, Set.mem_univ, forall_true_left]
    constructor
    · rintro ⟨x, rfl⟩ w
      rw [hT]
      dsimp only [R]
      split_ifs with h
      · exact ⟨x ⟨w.1 + k, h⟩, rfl⟩
      · exact Submodule.zero_mem ⊥
    · intro hy
      have hex : ∀ w : Fin N, (h : w.1 + k < N) → ∃ z : P ⟨w.1 + k, h⟩, f w h z = y w := by
        intro w h
        have hw := hy w
        dsimp only [R] at hw
        rw [dite_eq_left h] at hw
        exact hw
      choose z hz using hex
      refine ⟨fun u ↦ if hu : k ≤ u.1 then
          (show u = ⟨(⟨u.1 - k, by omega⟩ : Fin N).1 + k, by dsimp; omega⟩ from
            Fin.ext (by dsimp; omega)) ▸ z ⟨u.1 - k, by omega⟩ (by dsimp; omega)
        else 0, funext fun w ↦ ?_⟩
      rw [hT]
      by_cases h : w.1 + k < N
      · simp only [h, ↓reduceDIte]
        have hk : k ≤ (⟨w.1 + k, h⟩ : Fin N).1 := by dsimp; omega
        simp only [hk, ↓reduceDIte]
        have hval_aux : ∀ (a b : Fin N) (ha : a.1 + k < N) (hb : b.1 + k < N)
            (hab : a = b) (heq : (⟨b.1 + k, hb⟩ : Fin N) = ⟨a.1 + k, ha⟩),
            heq ▸ z a ha = z b hb := by
          rintro a _ ha hb rfl heq; rfl
        have hsub : (⟨(⟨w.1 + k, h⟩ : Fin N).1 - k, by omega⟩ : Fin N) = w :=
          Fin.ext (by dsimp; omega)
        rw [hval_aux _ w _ h hsub (Fin.ext (by dsimp; omega)), hz w h]
      · simp only [h, ↓reduceDIte]
        have hw := hy w
        dsimp only [R] at hw
        rw [dite_eq_right h] at hw
        exact hw.symm
  rw [hrg, (submodulePiEquiv R).finrank_eq, Module.finrank_pi_fintype]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  by_cases h : w.1 + k < N
  · rw [dite_eq_left h]
    exact (LinearEquiv.ofEq (R w) (LinearMap.range (f w h)) (dite_eq_left h)).finrank_eq
  · rw [dite_eq_right h]
    exact ((LinearEquiv.ofEq (R w) ⊥ (dite_eq_right h)).finrank_eq).trans (finrank_bot K (P w))

private def piCast {N : ℕ} {P : Fin N → Type*}
    [∀ w, AddCommGroup (P w)] [∀ w, Module K (P w)]
    {u v : Fin N} (h : u = v) : P u ≃ₗ[K] P v := by
  subst h
  exact LinearEquiv.refl K (P u)

/-- Kernel dimension of a weight-`-k` shifting linear operator equals the sum of kernel dimensions
over all weights. -/
private lemma finrank_ker_gradedShift {N k : ℕ} {P : Fin N → Type*}
    [∀ w, AddCommGroup (P w)] [∀ w, Module K (P w)] [∀ w, FiniteDimensional K (P w)]
    (T : Module.End K (∀ w : Fin N, P w))
    (f : ∀ w : Fin N, (h : w.1 + k < N) → P ⟨w.1 + k, h⟩ →ₗ[K] P w)
    (hT : ∀ x w, T x w = if h : w.1 + k < N then f w h (x ⟨w.1 + k, h⟩) else 0) :
    finrank K (LinearMap.ker T) =
      ∑ w : Fin N,
        if h : k ≤ w.1 then
          finrank K (LinearMap.ker (f ⟨w.1 - k, by omega⟩ (by dsimp; omega)))
        else finrank K (P w) := by
  let Ksub : ∀ w : Fin N, Submodule K (P w) := fun w ↦
    if h : k ≤ w.1 then
      (LinearMap.ker (f ⟨w.1 - k, by omega⟩ (by dsimp; omega))).map
        (piCast (K := K) (P := P) (Fin.ext (by dsimp; omega :
          (⟨w.1 - k, by omega⟩ : Fin N).1 + k = w.1))).toLinearMap
    else ⊤
  have hker : LinearMap.ker T = Submodule.pi Set.univ Ksub := by
    ext x
    simp only [LinearMap.mem_ker, Submodule.mem_pi, Set.mem_univ, forall_true_left]
    constructor
    · intro hx u
      dsimp only [Ksub]
      by_cases hu : k ≤ u.1
      · rw [dite_eq_left hu]
        simp only [Submodule.mem_map, LinearMap.mem_ker, LinearEquiv.coe_coe]
        let w : Fin N := ⟨u.1 - k, by omega⟩
        have hw : w.1 + k < N := by dsimp [w]; omega
        have heq : (⟨w.1 + k, hw⟩ : Fin N) = u := Fin.ext (by dsimp [w]; omega)
        have h0 := congrFun hx w
        rw [hT, dite_eq_left hw] at h0
        refine ⟨x ⟨w.1 + k, hw⟩, h0, ?_⟩
        have hpi : ∀ (a b : Fin N) (hab : a = b), piCast (K := K) (P := P) hab (x a) = x b := by
          rintro a _ rfl; rfl
        exact hpi _ u heq
      · rw [dite_eq_right hu]
        exact Submodule.mem_top
    · intro hx
      funext w
      rw [hT]
      by_cases hw : w.1 + k < N
      · rw [dite_eq_left hw]
        set u : Fin N := ⟨w.1 + k, hw⟩
        have hu : k ≤ u.1 := by dsimp [u]; omega
        have hxu := hx u
        dsimp only [Ksub] at hxu
        rw [dite_eq_left hu] at hxu
        rcases hxu with ⟨z, hz, hzx⟩
        have hsub : (⟨u.1 - k, by omega⟩ : Fin N) = w := Fin.ext (by dsimp [u]; omega)
        have hclose : ∀ (a b : Fin N) (ha : a.1 + k < N) (hb : b.1 + k < N) (hab : a = b)
            (heq : (⟨a.1 + k, ha⟩ : Fin N) = ⟨b.1 + k, hb⟩) (z' : P ⟨a.1 + k, ha⟩),
            f a ha z' = 0 → piCast (K := K) (P := P) heq z' = x ⟨b.1 + k, hb⟩ →
            f b hb (x ⟨b.1 + k, hb⟩) = 0 := by
          rintro a _ ha hb rfl heq z' hz' hzx'
          have : z' = x ⟨a.1 + k, ha⟩ := hzx'
          rw [← this]; exact hz'
        exact hclose _ w _ hw hsub _ z hz hzx
      · rw [dite_eq_right hw]
        rfl
  rw [hker, (submodulePiEquiv Ksub).finrank_eq, Module.finrank_pi_fintype]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  by_cases h : k ≤ w.1
  · rw [dite_eq_left h]
    exact ((LinearEquiv.ofEq (Ksub w) _ (dite_eq_left h)).finrank_eq).trans
      (LinearEquiv.finrank_map_eq _ _)
  · rw [dite_eq_right h]
    exact ((LinearEquiv.ofEq (Ksub w) ⊤ (dite_eq_right h)).finrank_eq).trans (finrank_top K (P w))

/-- Rank lower bound via a right-invertible `k × k` submatrix over `ZMod 3`. -/
private lemma finrank_range_mulVecLin_ge_of_rightInv [CharP K 3] {m n k : ℕ}
    (A : Matrix (Fin m) (Fin n) (ZMod 3)) (rows : Fin k → Fin m) (cols : Fin k → Fin n)
    (invB : Matrix (Fin k) (Fin k) (ZMod 3))
    (hinv : A.submatrix rows cols * invB = 1) :
    k ≤ finrank K (LinearMap.range (A.map (ZMod.castHom (dvd_refl 3) K)).mulVecLin) := by
  set φ : ZMod 3 →+* K := ZMod.castHom (dvd_refl 3) K
  let proj : (Fin m → K) →ₗ[K] (Fin k → K) :=
    { toFun := fun v i ↦ v (rows i)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let sect : (Fin k → K) →ₗ[K] (Fin n → K) :=
    { toFun := fun w ↦ ∑ j : Fin k, w j • Pi.single (cols j) (1 : K)
      map_add' := fun w₁ w₂ ↦ by
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun c w ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum, RingHom.id_apply] }
  have hsurj : Function.Surjective
      (proj.comp (LinearMap.range (A.map φ).mulVecLin).subtype) := by
    intro w
    set u : Fin n → K := sect ((invB.map φ).mulVecLin w)
    refine ⟨⟨(A.map φ).mulVecLin u, ⟨u, rfl⟩⟩, ?_⟩
    funext i
    simp only [LinearMap.comp_apply, Submodule.coe_subtype, proj, LinearMap.coe_mk,
      AddHom.coe_mk, Matrix.mulVecLin_apply]
    change ((A.map φ).mulVec (∑ j : Fin k, ((invB.map φ).mulVec w j) • Pi.single (cols j) 1))
      (rows i) = w i
    rw [Matrix.mulVec_sum]
    simp only [Finset.sum_apply, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul,
      Matrix.mulVec_single, Matrix.col_apply, Matrix.map_apply, MulOpposite.op_one, one_smul]
    change ∑ j : Fin k, (∑ t : Fin k, φ (invB j t) * w t) * φ (A (rows i) (cols j)) = w i
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    have hmul : ∀ t : Fin k,
        (∑ j : Fin k, φ (invB j t) * w t * φ (A (rows i) (cols j))) =
          (if i = t then 1 else 0) * w t := fun t ↦ by
      have hre : (∑ j : Fin k, φ (invB j t) * w t * φ (A (rows i) (cols j))) =
          (∑ j : Fin k, φ (A (rows i) (cols j) * invB j t)) * w t := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [map_mul]; ring
      rw [hre, ← map_sum]
      have h1 : (∑ j : Fin k, A (rows i) (cols j) * invB j t) =
          (1 : Matrix (Fin k) (Fin k) (ZMod 3)) i t := by
        simpa [Matrix.mul_apply, Matrix.submatrix_apply] using congrFun (congrFun hinv i) t
      rw [h1]
      by_cases hit : i = t
      · subst hit; simp
      · rw [Matrix.one_apply_ne hit, map_zero, zero_mul, ite_eq_right hit, zero_mul]
    simp_rw [hmul]
    simp
  have hle := LinearMap.finrank_le_finrank_of_surjective hsurj
  simpa using hle

/-- Rank upper bound via an explicit rank-`k` factorization `A = L * R` over `ZMod 3`. -/
private lemma finrank_range_mulVecLin_le_of_mul [CharP K 3] {m n k : ℕ}
    (A : Matrix (Fin m) (Fin n) (ZMod 3))
    (L : Matrix (Fin m) (Fin k) (ZMod 3)) (R : Matrix (Fin k) (Fin n) (ZMod 3))
    (hmul : A = L * R) :
    finrank K (LinearMap.range (A.map (ZMod.castHom (dvd_refl 3) K)).mulVecLin) ≤ k := by
  set φ : ZMod 3 →+* K := ZMod.castHom (dvd_refl 3) K
  have hmap : (L * R).map φ = L.map φ * R.map φ := by
    ext i j
    simp [Matrix.mul_apply, map_sum, map_mul]
  have hcomp : (A.map φ).mulVecLin = (L.map φ).mulVecLin.comp (R.map φ).mulVecLin := by
    rw [hmul, hmap]
    ext v i
    simp
  rw [hcomp]
  calc finrank K (LinearMap.range ((L.map φ).mulVecLin.comp (R.map φ).mulVecLin))
      ≤ finrank K (LinearMap.range (L.map φ).mulVecLin) :=
        Submodule.finrank_mono (LinearMap.range_comp_le_range _ _)
    _ ≤ finrank K (Fin k → K) := LinearMap.finrank_range_le _
    _ = k := by simp

/-- Rank lower bound `1` from a single nonzero `ZMod 3` entry. -/
private lemma finrank_range_mulVecLin_ge_one [CharP K 3] {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) (ZMod 3)) (i : Fin m) (j : Fin n) (hne : A i j ≠ 0) :
    1 ≤ finrank K (LinearMap.range (A.map (ZMod.castHom (dvd_refl 3) K)).mulVecLin) := by
  set φ : ZMod 3 →+* K := ZMod.castHom (dvd_refl 3) K
  have hnevec : (A.map φ).mulVecLin (Pi.single j 1) ≠ 0 := by
    intro h0
    have hi : φ (A i j) = 0 := by
      have h1 := congrFun h0 i
      simpa [Matrix.mulVec_single] using h1
    exact hne (φ.injective (by rw [hi, map_zero]))
  have : Nontrivial (LinearMap.range (A.map φ).mulVecLin) :=
    ⟨⟨⟨_, ⟨Pi.single j 1, rfl⟩⟩, 0, fun h ↦ hnevec (congrArg Subtype.val h)⟩⟩
  exact Module.finrank_pos (R := K) (M := LinearMap.range (A.map φ).mulVecLin)

/-- Kernel dimension lower bound `1` from a nonzero `ZMod 3` vector in `ker A`. -/
private lemma finrank_ker_mulVecLin_ge_one [CharP K 3] {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) (ZMod 3)) (v : Fin n → ZMod 3)
    (hker : A.mulVec v = 0) (j₀ : Fin n) (hne : v j₀ ≠ 0) :
    1 ≤ finrank K (LinearMap.ker (A.map (ZMod.castHom (dvd_refl 3) K)).mulVecLin) := by
  set φ : ZMod 3 →+* K := ZMod.castHom (dvd_refl 3) K
  have hmem : (fun j ↦ φ (v j)) ∈ LinearMap.ker (A.map φ).mulVecLin := by
    rw [LinearMap.mem_ker]
    funext i
    have h0 := congrFun hker i
    change ∑ j : Fin n, φ (A i j) * φ (v j) = 0
    simp only [← map_mul, ← map_sum]
    change φ (A.mulVec v i) = 0
    rw [h0]
    simp only [Pi.zero_apply, map_zero]
  have hnevec : (fun j ↦ φ (v j)) ≠ 0 := by
    intro h0
    exact hne (φ.injective (by rw [map_zero]; exact congrFun h0 j₀))
  have : Nontrivial (LinearMap.ker (A.map φ).mulVecLin) :=
    ⟨⟨⟨fun j ↦ φ (v j), hmem⟩, 0, fun h ↦ hnevec (congrArg Subtype.val h)⟩⟩
  exact Module.finrank_pos (R := K) (M := LinearMap.ker (A.map φ).mulVecLin)

private lemma finrank_range_mulVecLin_eq_zero [CharP K 3] {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) (ZMod 3)) (h0 : A = 0) :
    finrank K (LinearMap.range (A.map (ZMod.castHom (dvd_refl 3) K)).mulVecLin) = 0 := by
  subst h0
  have hmap : ((0 : Matrix (Fin m) (Fin n) (ZMod 3)).map (ZMod.castHom (dvd_refl 3) K)) = 0 := by
    ext i j; simp
  rw [hmap, Matrix.mulVecLin_zero, LinearMap.range_zero, finrank_bot]

private lemma finrank_range_mulVecLin_le_rows [CharP K 3] {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) (ZMod 3)) :
    finrank K (LinearMap.range (A.map (ZMod.castHom (dvd_refl 3) K)).mulVecLin) ≤ m := by
  calc finrank K (LinearMap.range (A.map (ZMod.castHom (dvd_refl 3) K)).mulVecLin)
      ≤ finrank K (Fin m → K) := Submodule.finrank_le _
    _ = m := by simp

private lemma finrank_range_mulVecLin_le_cols [CharP K 3] {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) (ZMod 3)) :
    finrank K (LinearMap.range (A.map (ZMod.castHom (dvd_refl 3) K)).mulVecLin) ≤ n := by
  calc finrank K (LinearMap.range (A.map (ZMod.castHom (dvd_refl 3) K)).mulVecLin)
      ≤ finrank K (Fin n → K) := LinearMap.finrank_range_le _
    _ = n := by simp

private def liePow5Mat (r d w : ℕ) :
    Matrix (Fin (incTuples r d w).length) (Fin (incTuples r d (w + 5)).length) (ZMod 3) :=
  (lieStepMat r d 1 w * lieStepMat r d 1 (w + 1)) * lieStepMat r d 3 (w + 2)

private def liePow6Mat (r d w : ℕ) :
    Matrix (Fin (incTuples r d w).length) (Fin (incTuples r d (w + 6)).length) (ZMod 3) :=
  lieStepMat r d 3 w * lieStepMat r d 3 (w + 3)

private def liePow7Mat (r d w : ℕ) :
    Matrix (Fin (incTuples r d w).length) (Fin (incTuples r d (w + 7)).length) (ZMod 3) :=
  lieStepMat r d 1 w * (lieStepMat r d 3 (w + 1) * lieStepMat r d 3 (w + 4))

private def liePow8Mat (r d w : ℕ) :
    Matrix (Fin (incTuples r d w).length) (Fin (incTuples r d (w + 8)).length) (ZMod 3) :=
  (lieStepMat r d 1 w * lieStepMat r d 1 (w + 1)) *
    (lieStepMat r d 3 (w + 2) * lieStepMat r d 3 (w + 5))

private lemma map_mul_mulVec [CharP K 3] {a b c : ℕ}
    (A : Matrix (Fin a) (Fin b) (ZMod 3)) (B : Matrix (Fin b) (Fin c) (ZMod 3))
    (v : Fin c → K) :
    (A.map (ZMod.castHom (dvd_refl 3) K)).mulVec
        ((B.map (ZMod.castHom (dvd_refl 3) K)).mulVec v) =
      ((A * B).map (ZMod.castHom (dvd_refl 3) K)).mulVec v := by
  set φ : ZMod 3 →+* K := ZMod.castHom (dvd_refl 3) K
  have hmap : (A * B).map φ = A.map φ * B.map φ := by
    ext i j; simp [Matrix.mul_apply, map_sum, map_mul]
  rw [hmap, Matrix.mulVec_mulVec]

private lemma extWeight_conj_pow_eq [CharP K 3] (r d k : ℕ)
    (M : ∀ w : ℕ,
      Matrix (Fin (incTuples r d w).length) (Fin (incTuples r d (w + k)).length) (ZMod 3))
    (hstep : ∀ x (w : Fin (r * d + 1)),
      extWeightEquiv K r d ((derivationExt r (shift K d) ^ k) x) w =
        if h : w.1 + k < r * d + 1 then
          ((M w.1).map (ZMod.castHom (dvd_refl 3) K)).mulVec
            (extWeightEquiv K r d x ⟨w.1 + k, h⟩)
        else 0) :
    rankSeq (1 + derivationExt r (shift K d)) k =
      ∑ w : Fin (r * d + 1),
        if w.1 + k < r * d + 1 then
          finrank K (LinearMap.range ((M w.1).map (ZMod.castHom (dvd_refl 3) K)).mulVecLin)
        else 0 := by
  let E := extWeightEquiv K r d
  let T : Module.End K (∀ w : Fin (r * d + 1), Fin (incTuples r d w.1).length → K) :=
    E.toLinearMap.comp ((derivationExt r (shift K d) ^ k).comp E.symm.toLinearMap)
  have hT : ∀ y w, T y w =
      if h : w.1 + k < r * d + 1 then
        ((M w.1).map (ZMod.castHom (dvd_refl 3) K)).mulVecLin (y ⟨w.1 + k, h⟩)
      else 0 := fun y w ↦ by
    change E ((derivationExt r (shift K d) ^ k) (E.symm y)) w = _
    rw [hstep (E.symm y) w, E.apply_symm_apply]
    rfl
  have hrank : rankSeq (1 + derivationExt r (shift K d)) k = finrank K (LinearMap.range T) := by
    rw [rankSeq, add_sub_cancel_left]
    have hrg : LinearMap.range T =
        (LinearMap.range (derivationExt r (shift K d) ^ k)).map E.toLinearMap := by
      ext y
      simp only [T, LinearMap.mem_range, Submodule.mem_map, LinearMap.comp_apply,
        LinearEquiv.coe_coe]
      constructor
      · rintro ⟨z, rfl⟩; exact ⟨_, ⟨E.symm z, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨z, rfl⟩, rfl⟩; exact ⟨E z, by rw [E.symm_apply_apply]⟩
    rw [hrg, LinearEquiv.finrank_map_eq]
  rw [hrank]
  exact finrank_range_gradedShift T
    (fun w _ ↦ ((M w.1).map (ZMod.castHom (dvd_refl 3) K)).mulVecLin) hT

private lemma extWeight_step_1 [CharP K 3] (r d : ℕ) (x : ⋀[K]^r (Fin d → K))
    (w : Fin (r * d + 1)) :
    extWeightEquiv K r d ((derivationExt r (shift K d) ^ 1) x) w =
      if h : w.1 + 1 < r * d + 1 then
        ((lieStepMat r d 1 w.1).map (ZMod.castHom (dvd_refl 3) K)).mulVec
          (extWeightEquiv K r d x ⟨w.1 + 1, h⟩)
      else 0 := by
  have h := extWeightEquiv_derivationExt_shift_pow (K := K) r d 1 le_rfl x w
  simpa only [pow_one] using h

private lemma extWeight_step_3 [CharP K 3] (r d : ℕ) (x : ⋀[K]^r (Fin d → K))
    (w : Fin (r * d + 1)) :
    extWeightEquiv K r d ((derivationExt r (shift K d) ^ 3) x) w =
      if h : w.1 + 3 < r * d + 1 then
        ((lieStepMat r d 3 w.1).map (ZMod.castHom (dvd_refl 3) K)).mulVec
          (extWeightEquiv K r d x ⟨w.1 + 3, h⟩)
      else 0 := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  rw [derivationExt_pow_prime 3]
  exact extWeightEquiv_derivationExt_shift_pow (K := K) r d 3 (by omega) x w

private lemma extWeight_step_comp [CharP K 3] (r d k₁ k₂ : ℕ)
    (M₁ : ∀ w : ℕ,
      Matrix (Fin (incTuples r d w).length) (Fin (incTuples r d (w + k₁)).length) (ZMod 3))
    (M₂ : ∀ w : ℕ,
      Matrix (Fin (incTuples r d w).length) (Fin (incTuples r d (w + k₂)).length) (ZMod 3))
    (h₁ : ∀ x (w : Fin (r * d + 1)),
      extWeightEquiv K r d ((derivationExt r (shift K d) ^ k₁) x) w =
        if h : w.1 + k₁ < r * d + 1 then
          ((M₁ w.1).map (ZMod.castHom (dvd_refl 3) K)).mulVec
            (extWeightEquiv K r d x ⟨w.1 + k₁, h⟩)
        else 0)
    (h₂ : ∀ x (w : Fin (r * d + 1)),
      extWeightEquiv K r d ((derivationExt r (shift K d) ^ k₂) x) w =
        if h : w.1 + k₂ < r * d + 1 then
          ((M₂ w.1).map (ZMod.castHom (dvd_refl 3) K)).mulVec
            (extWeightEquiv K r d x ⟨w.1 + k₂, h⟩)
        else 0)
    (x : ⋀[K]^r (Fin d → K)) (w : Fin (r * d + 1)) :
    extWeightEquiv K r d ((derivationExt r (shift K d) ^ (k₁ + k₂)) x) w =
      if h : w.1 + k₁ + k₂ < r * d + 1 then
        (((M₁ w.1) * (M₂ (w.1 + k₁))).map (ZMod.castHom (dvd_refl 3) K)).mulVec
          (extWeightEquiv K r d x ⟨w.1 + k₁ + k₂, h⟩)
      else 0 := by
  rw [pow_add, Module.End.mul_apply, h₁]
  by_cases h12 : w.1 + k₁ + k₂ < r * d + 1
  · have h1 : w.1 + k₁ < r * d + 1 := by omega
    have h2 : (⟨w.1 + k₁, h1⟩ : Fin (r * d + 1)).1 + k₂ < r * d + 1 := by dsimp; omega
    rw [dite_eq_left h12, dite_eq_left h1, h₂, dite_eq_left h2, map_mul_mulVec]
  · rw [dite_eq_right h12]
    by_cases h1 : w.1 + k₁ < r * d + 1
    · rw [dite_eq_left h1, h₂]
      have hnot : ¬ ((⟨w.1 + k₁, h1⟩ : Fin (r * d + 1)).1 + k₂ < r * d + 1) := by dsimp; omega
      rw [dite_eq_right hnot, Matrix.mulVec_zero]
    · rw [dite_eq_right h1]

private lemma rankSeq_lie_pow5 [CharP K 3] (r d : ℕ) :
    rankSeq (1 + derivationExt r (shift K d)) 5 =
      ∑ w : Fin (r * d + 1),
        if w.1 + 5 < r * d + 1 then
          finrank K (LinearMap.range
            ((liePow5Mat r d w.1).map (ZMod.castHom (dvd_refl 3) K)).mulVecLin)
        else 0 := by
  have h2 := extWeight_step_comp (K := K) r d 1 1 (lieStepMat r d 1) (lieStepMat r d 1)
    (extWeight_step_1 r d) (extWeight_step_1 r d)
  have h5 := extWeight_step_comp (K := K) r d 2 3
    (fun w ↦ lieStepMat r d 1 w * lieStepMat r d 1 (w + 1)) (lieStepMat r d 3)
    h2 (extWeight_step_3 r d)
  exact extWeight_conj_pow_eq (K := K) r d 5 (liePow5Mat r d) h5

private lemma rankSeq_lie_pow6 [CharP K 3] (r d : ℕ) :
    rankSeq (1 + derivationExt r (shift K d)) 6 =
      ∑ w : Fin (r * d + 1),
        if w.1 + 6 < r * d + 1 then
          finrank K (LinearMap.range
            ((liePow6Mat r d w.1).map (ZMod.castHom (dvd_refl 3) K)).mulVecLin)
        else 0 := by
  have h6 := extWeight_step_comp (K := K) r d 3 3 (lieStepMat r d 3) (lieStepMat r d 3)
    (extWeight_step_3 r d) (extWeight_step_3 r d)
  exact extWeight_conj_pow_eq (K := K) r d 6 (liePow6Mat r d) h6

private lemma rankSeq_lie_pow7 [CharP K 3] (r d : ℕ) :
    rankSeq (1 + derivationExt r (shift K d)) 7 =
      ∑ w : Fin (r * d + 1),
        if w.1 + 7 < r * d + 1 then
          finrank K (LinearMap.range
            ((liePow7Mat r d w.1).map (ZMod.castHom (dvd_refl 3) K)).mulVecLin)
        else 0 := by
  have h6 := extWeight_step_comp (K := K) r d 3 3 (lieStepMat r d 3) (lieStepMat r d 3)
    (extWeight_step_3 r d) (extWeight_step_3 r d)
  have h7 := extWeight_step_comp (K := K) r d 1 6 (lieStepMat r d 1) (liePow6Mat r d)
    (extWeight_step_1 r d) h6
  exact extWeight_conj_pow_eq (K := K) r d 7 (liePow7Mat r d) h7

private lemma rankSeq_lie_pow8 [CharP K 3] (r d : ℕ) :
    rankSeq (1 + derivationExt r (shift K d)) 8 =
      ∑ w : Fin (r * d + 1),
        if w.1 + 8 < r * d + 1 then
          finrank K (LinearMap.range
            ((liePow8Mat r d w.1).map (ZMod.castHom (dvd_refl 3) K)).mulVecLin)
        else 0 := by
  have h2 := extWeight_step_comp (K := K) r d 1 1 (lieStepMat r d 1) (lieStepMat r d 1)
    (extWeight_step_1 r d) (extWeight_step_1 r d)
  have h6 := extWeight_step_comp (K := K) r d 3 3 (lieStepMat r d 3) (lieStepMat r d 3)
    (extWeight_step_3 r d) (extWeight_step_3 r d)
  have h8 := extWeight_step_comp (K := K) r d 2 6
    (fun w ↦ lieStepMat r d 1 w * lieStepMat r d 1 (w + 1)) (liePow6Mat r d) h2 h6
  exact extWeight_conj_pow_eq (K := K) r d 8 (liePow8Mat r d) h8

private lemma finrank_ker_lie_eq_sum [CharP K 3] (r d : ℕ) :
    finrank K (LinearMap.ker (derivationExt r (shift K d))) =
      ∑ w : Fin (r * d + 1),
        if 1 ≤ w.1 then
          finrank K (LinearMap.ker
            ((lieStepMat r d 1 (w.1 - 1)).map (ZMod.castHom (dvd_refl 3) K)).mulVecLin)
        else (incTuples r d w.1).length := by
  let E := extWeightEquiv K r d
  let T : Module.End K (∀ w : Fin (r * d + 1), Fin (incTuples r d w.1).length → K) :=
    E.toLinearMap.comp ((derivationExt r (shift K d)).comp E.symm.toLinearMap)
  have hT : ∀ y w, T y w =
      if h : w.1 + 1 < r * d + 1 then
        ((lieStepMat r d 1 w.1).map (ZMod.castHom (dvd_refl 3) K)).mulVecLin (y ⟨w.1 + 1, h⟩)
      else 0 := fun y w ↦ by
    change E (derivationExt r (shift K d) (E.symm y)) w = _
    have h := extWeight_step_1 (K := K) r d (E.symm y) w
    rw [pow_one, E.apply_symm_apply] at h
    exact h
  have hker : finrank K (LinearMap.ker (derivationExt r (shift K d))) =
      finrank K (LinearMap.ker T) := by
    have hkeq : LinearMap.ker T =
        (LinearMap.ker (derivationExt r (shift K d))).map E.toLinearMap := by
      ext y
      simp only [T, LinearMap.mem_ker, Submodule.mem_map, LinearMap.comp_apply,
        LinearEquiv.coe_coe]
      constructor
      · intro hy
        refine ⟨E.symm y, ?_, E.apply_symm_apply y⟩
        exact E.injective (by rw [hy, map_zero])
      · rintro ⟨z, hz, rfl⟩
        rw [E.symm_apply_apply, hz, map_zero]
    rw [hkeq, LinearEquiv.finrank_map_eq]
  rw [hker]
  have hsum := finrank_ker_gradedShift T
    (fun w _ ↦ ((lieStepMat r d 1 w.1).map (ZMod.castHom (dvd_refl 3) K)).mulVecLin) hT
  rw [hsum]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  by_cases h : 1 ≤ w.1
  · rw [dite_eq_left h, ite_eq_left h]
  · rw [dite_eq_right h, ite_eq_right h, Module.finrank_fin_fun]

end WeightMatrixCertificates

section BarrierBA

variable {K : Type*} [Field K]

/-- Convenience 3-wedge in `⋀[K]^3 (Fin 6 → K)`. -/
private noncomputable def w3 (x y z : Fin 6 → K) : ⋀[K]^3 (Fin 6 → K) :=
  exteriorPower.ιMulti K 3 ![x, y, z]

private lemma w3_add_left (x₁ x₂ y z : Fin 6 → K) :
    w3 (x₁ + x₂) y z = w3 x₁ y z + w3 x₂ y z := by
  have h := (exteriorPower.ιMulti K 3).map_update_add ![x₁, y, z] 0 x₁ x₂
  have h0 : Function.update ![x₁, y, z] 0 (x₁ + x₂) = ![x₁ + x₂, y, z] := by
    funext i; fin_cases i <;> simp
  have h1 : Function.update ![x₁, y, z] 0 x₁ = ![x₁, y, z] := by
    funext i; fin_cases i <;> simp
  have h2 : Function.update ![x₁, y, z] 0 x₂ = ![x₂, y, z] := by
    funext i; fin_cases i <;> simp
  rw [h0, h1, h2] at h; exact h

private lemma w3_add_mid (x y₁ y₂ z : Fin 6 → K) :
    w3 x (y₁ + y₂) z = w3 x y₁ z + w3 x y₂ z := by
  have h := (exteriorPower.ιMulti K 3).map_update_add ![x, y₁, z] 1 y₁ y₂
  have h0 : Function.update ![x, y₁, z] 1 (y₁ + y₂) = ![x, y₁ + y₂, z] := by
    funext i; fin_cases i <;> simp
  have h1 : Function.update ![x, y₁, z] 1 y₁ = ![x, y₁, z] := by
    funext i; fin_cases i <;> simp
  have h2 : Function.update ![x, y₁, z] 1 y₂ = ![x, y₂, z] := by
    funext i; fin_cases i <;> simp
  rw [h0, h1, h2] at h; exact h

private lemma w3_add_right (x y z₁ z₂ : Fin 6 → K) :
    w3 x y (z₁ + z₂) = w3 x y z₁ + w3 x y z₂ := by
  have h := (exteriorPower.ιMulti K 3).map_update_add ![x, y, z₁] 2 z₁ z₂
  have h0 : Function.update ![x, y, z₁] 2 (z₁ + z₂) = ![x, y, z₁ + z₂] := by
    funext i; fin_cases i <;> simp
  have h1 : Function.update ![x, y, z₁] 2 z₁ = ![x, y, z₁] := by
    funext i; fin_cases i <;> simp
  have h2 : Function.update ![x, y, z₁] 2 z₂ = ![x, y, z₂] := by
    funext i; fin_cases i <;> simp
  rw [h0, h1, h2] at h; exact h

private lemma w3_zero_left (y z : Fin 6 → K) : w3 (0 : Fin 6 → K) y z = 0 :=
  (exteriorPower.ιMulti K 3).map_coord_zero 0 rfl

private lemma w3_zero_mid (x z : Fin 6 → K) : w3 x (0 : Fin 6 → K) z = 0 :=
  (exteriorPower.ιMulti K 3).map_coord_zero 1 rfl

private lemma w3_zero_right (x y : Fin 6 → K) : w3 x y (0 : Fin 6 → K) = 0 :=
  (exteriorPower.ιMulti K 3).map_coord_zero 2 rfl

private lemma w3_eq_zero_01 (x z : Fin 6 → K) : w3 x x z = 0 :=
  (exteriorPower.ιMulti K 3).map_eq_zero_of_eq _ (i := 0) (j := 1) rfl (by decide)

private lemma w3_eq_zero_02 (x y : Fin 6 → K) : w3 x y x = 0 :=
  (exteriorPower.ιMulti K 3).map_eq_zero_of_eq _ (i := 0) (j := 2) rfl (by decide)

private lemma w3_eq_zero_12 (x y : Fin 6 → K) : w3 x y y = 0 :=
  (exteriorPower.ιMulti K 3).map_eq_zero_of_eq _ (i := 1) (j := 2) rfl (by decide)

private lemma w3_swap01 (x y z : Fin 6 → K) : w3 y x z = -w3 x y z := by
  have h := (exteriorPower.ιMulti K 3).map_perm ![x, y, z] (Equiv.swap 0 1)
  have hsw : (![x, y, z] ∘ Equiv.swap (0 : Fin 3) 1) = ![y, x, z] := by
    funext i; fin_cases i <;> simp [Equiv.swap_apply_def]
  rw [hsw, Equiv.Perm.sign_swap (by decide : (0 : Fin 3) ≠ 1)] at h
  simpa [w3] using h

private lemma w3_swap12 (x y z : Fin 6 → K) : w3 x z y = -w3 x y z := by
  have h := (exteriorPower.ιMulti K 3).map_perm ![x, y, z] (Equiv.swap 1 2)
  have hsw : (![x, y, z] ∘ Equiv.swap (1 : Fin 3) 2) = ![x, z, y] := by
    funext i; fin_cases i <;> simp [Equiv.swap_apply_def]
  rw [hsw, Equiv.Perm.sign_swap (by decide : (1 : Fin 3) ≠ 2)] at h
  simpa [w3] using h

private lemma w3_swap02 (x y z : Fin 6 → K) : w3 z y x = -w3 x y z := by
  have h := (exteriorPower.ιMulti K 3).map_perm ![x, y, z] (Equiv.swap 0 2)
  have hsw : (![x, y, z] ∘ Equiv.swap (0 : Fin 3) 2) = ![z, y, x] := by
    funext i; fin_cases i <;> simp [Equiv.swap_apply_def]
  rw [hsw, Equiv.Perm.sign_swap (by decide : (0 : Fin 3) ≠ 2)] at h
  simpa [w3] using h

private lemma w3_cycle (x y z : Fin 6 → K) : w3 z x y = w3 x y z := by
  rw [w3_swap01, w3_swap12, neg_neg]

private lemma w3_perm_eq_zero (L : ⋀[K]^3 (Fin 6 → K) →ₗ[K] ⋀[K]^3 (Fin 6 → K))
    {x y z : Fin 6 → K} (h : L (w3 x y z) = 0)
    {a b c : Fin 6 → K} (ha : a = x ∨ a = y ∨ a = z)
    (hb : b = x ∨ b = y ∨ b = z) (hc : c = x ∨ c = y ∨ c = z) :
    L (w3 a b c) = 0 := by
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
    rcases hc with rfl | rfl | rfl
  all_goals first
    | exact (by rw [w3_eq_zero_01, map_zero])
    | exact (by rw [w3_eq_zero_02, map_zero])
    | exact (by rw [w3_eq_zero_12, map_zero])
    | exact h
    | exact (by rw [w3_swap01, map_neg, h, neg_zero])
    | exact (by rw [w3_swap12, map_neg, h, neg_zero])
    | exact (by rw [w3_swap02, map_neg, h, neg_zero])
    | exact (by rw [w3_cycle, h])
    | exact (by rw [← w3_cycle, h])

private lemma extMap_w3 (f : Module.End K (Fin 6 → K)) (x y z : Fin 6 → K) :
    extMap 3 f (w3 x y z) = w3 (f x) (f y) (f z) := by
  rw [extMap, w3, exteriorPower.map_apply_ιMulti, w3]
  congr 1
  funext i; fin_cases i <;> rfl

private lemma derivationExt_w3 (N : Module.End K (Fin 6 → K)) (x y z : Fin 6 → K) :
    derivationExt 3 N (w3 x y z) = w3 (N x) y z + w3 x (N y) z + w3 x y (N z) := by
  rw [w3, derivationExt_ιMulti, Fin.sum_univ_three]
  have h0 : Function.update ![x, y, z] 0 (N (![x, y, z] 0)) = ![N x, y, z] := by
    funext i; fin_cases i <;> simp
  have h1 : Function.update ![x, y, z] 1 (N (![x, y, z] 1)) = ![x, N y, z] := by
    funext i; fin_cases i <;> simp
  have h2 : Function.update ![x, y, z] 2 (N (![x, y, z] 2)) = ![x, y, N z] := by
    funext i; fin_cases i <;> simp
  rw [h0, h1, h2]
  rfl

/-- In characteristic `3`, `(derivationExt 3 N) ^ 3` obeys the Frobenius-Leibniz cube rule:
`D^3(x ∧ y ∧ z) = (N^3 x) ∧ y ∧ z + x ∧ (N^3 y) ∧ z + x ∧ y ∧ (N^3 z)`. -/
private lemma derivationExt_pow_three_w3 [CharP K 3] (N : Module.End K (Fin 6 → K))
    (x y z : Fin 6 → K) :
    ((derivationExt 3 N) ^ 3) (w3 x y z) =
      w3 ((N ^ 3) x) y z + w3 x ((N ^ 3) y) z + w3 x y ((N ^ 3) z) := by
  set D : Module.End K (⋀[K]^3 (Fin 6 → K)) := derivationExt 3 N
  have hDw : ∀ u v w, D (w3 u v w) = w3 (N u) v w + w3 u (N v) w + w3 u v (N w) :=
    derivationExt_w3 N
  have h3zero : ∀ v : ⋀[K]^3 (Fin 6 → K), v + v + v = 0 := fun v ↦ by
    have h1 : (3 : ℕ) • v = v + v + v := by
      calc (3 : ℕ) • v = (2 + 1) • v := rfl
        _ = 2 • v + v := by rw [add_nsmul, one_nsmul]
        _ = v + v + v := by rw [two_nsmul]
    rw [← h1, ← Nat.cast_smul_eq_nsmul K, CharP.cast_eq_zero K 3, zero_smul]
  have hD2 : (D ^ 2) (w3 x y z) =
      w3 ((N ^ 2) x) y z + w3 x ((N ^ 2) y) z + w3 x y ((N ^ 2) z) +
      (w3 (N x) (N y) z + w3 (N x) (N y) z) +
      (w3 (N x) y (N z) + w3 (N x) y (N z)) +
      (w3 x (N y) (N z) + w3 x (N y) (N z)) := by
    rw [sq, Module.End.mul_apply, hDw, map_add, map_add, hDw, hDw, hDw]
    have hN2 : ∀ u, N (N u) = (N ^ 2) u := fun u ↦ by rw [sq, Module.End.mul_apply]
    rw [hN2, hN2, hN2]
    abel
  have hN3 : ∀ u, N ((N ^ 2) u) = (N ^ 3) u := fun u ↦ by
    rw [← Module.End.mul_apply, ← pow_succ']
  have hN2' : ∀ u, N (N u) = (N ^ 2) u := fun u ↦ by rw [sq, Module.End.mul_apply]
  rw [pow_succ', Module.End.mul_apply, hD2]
  simp only [map_add, hDw, hN3, hN2']
  have hcancel : ∀ a b c d e f g h i j : ⋀[K]^3 (Fin 6 → K),
      (a + b + c) + (d + e + f) + (g + h + i) +
      ((b + d + j) + (b + d + j)) +
      ((c + j + g) + (c + j + g)) +
      ((j + f + h) + (j + f + h)) =
      a + e + i := fun a b c d e f g h i j ↦ by
    calc _ = (a + e + i) + (b + b + b) + (c + c + c) + (d + d + d) + (f + f + f) +
            (g + g + g) + (h + h + h) + (j + j + j) + (j + j + j) := by abel
      _ = a + e + i := by
        rw [h3zero b, h3zero c, h3zero d, h3zero f, h3zero g, h3zero h, h3zero j]
        abel
  exact hcancel _ _ _ _ _ _ _ _ _ _

/-- In characteristic `3`, for `N = shift K 6` (`N^6 = 0`),
`D^6(x ∧ y ∧ z) = 2 • ((N^3 x ∧ N^3 y ∧ z) + (N^3 x ∧ y ∧ N^3 z) + (x ∧ N^3 y ∧ N^3 z))`. -/
private lemma derivationExt_pow_six_w3 [CharP K 3] (x y z : Fin 6 → K) :
    ((derivationExt 3 (shift K 6)) ^ 6) (w3 x y z) =
      (2 : K) • (w3 ((shift K 6 ^ 3) x) ((shift K 6 ^ 3) y) z +
        w3 ((shift K 6 ^ 3) x) y ((shift K 6 ^ 3) z) +
        w3 x ((shift K 6 ^ 3) y) ((shift K 6 ^ 3) z)) := by
  set N := shift K 6
  have hN6 : N ^ 6 = 0 := by
    refine LinearMap.ext fun v ↦ funext fun i ↦ ?_
    change (shift K 6 ^ 6) v i = 0
    rw [shift_pow_apply]
    simp [not_lt.mpr (by omega : 6 ≤ i.1 + 6)]
  have hN33 : ∀ u, (N ^ 3) ((N ^ 3) u) = 0 := fun u ↦ by
    rw [← Module.End.mul_apply, ← pow_add, hN6, LinearMap.zero_apply]
  have hD6 : derivationExt 3 N ^ 6 = derivationExt 3 N ^ 3 * derivationExt 3 N ^ 3 := by
    rw [← pow_add]
  rw [hD6, Module.End.mul_apply,
    derivationExt_pow_three_w3, map_add, map_add,
    derivationExt_pow_three_w3, derivationExt_pow_three_w3, derivationExt_pow_three_w3,
    hN33, hN33, hN33, w3_zero_left, w3_zero_mid, w3_zero_right]
  rw [two_smul]
  abel

private lemma shift6_basis (i : Fin 6) :
    shift K 6 (Pi.basisFun K (Fin 6) i) =
      if h : 0 < i.1 then Pi.basisFun K (Fin 6) ⟨i.1 - 1, by omega⟩ else 0 := by
  funext j
  have h1 := shift_pow_apply K 6 1 (Pi.basisFun K (Fin 6) i) j
  rw [pow_one] at h1
  rw [h1]
  simp only [Pi.basisFun_apply]
  by_cases hi : 0 < i.1
  · simp only [hi, ↓reduceDIte]
    by_cases hlt : j.1 + 1 < 6
    · simp only [hlt, ↓reduceDIte]
      by_cases hji : j.1 + 1 = i.1
      · have h1' : (⟨j.1 + 1, hlt⟩ : Fin 6) = i := Fin.ext hji
        have h2' : j = ⟨i.1 - 1, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [h1', h2', Pi.single_eq_same, Pi.single_eq_same]
      · have h1' : (⟨j.1 + 1, hlt⟩ : Fin 6) ≠ i := fun h ↦ hji (congrArg Fin.val h)
        have h2' : j ≠ ⟨i.1 - 1, by omega⟩ := fun h ↦
          hji (by have := congrArg Fin.val h; dsimp at this; omega)
        rw [Pi.single_eq_of_ne h1', Pi.single_eq_of_ne h2']
    · simp only [hlt, ↓reduceDIte]
      have h2' : j ≠ ⟨i.1 - 1, by omega⟩ := fun h ↦ by
        have := congrArg Fin.val h; dsimp at this; have := i.2; omega
      rw [Pi.single_eq_of_ne h2']
  · simp only [hi, ↓reduceDIte, Pi.zero_apply]
    split_ifs with hlt
    · have h1' : (⟨j.1 + 1, hlt⟩ : Fin 6) ≠ i := fun h ↦ by
        have := congrArg Fin.val h; dsimp at this; omega
      rw [Pi.single_eq_of_ne h1']
    · rfl

private lemma shift6_pow3_basis (i : Fin 6) :
    (shift K 6 ^ 3) (Pi.basisFun K (Fin 6) i) =
      if h : 3 ≤ i.1 then Pi.basisFun K (Fin 6) ⟨i.1 - 3, by omega⟩ else 0 := by
  funext j
  rw [shift_pow_apply]
  simp only [Pi.basisFun_apply]
  by_cases hi : 3 ≤ i.1
  · simp only [hi, ↓reduceDIte]
    by_cases hlt : j.1 + 3 < 6
    · simp only [hlt, ↓reduceDIte]
      by_cases hji : j.1 + 3 = i.1
      · have h1' : (⟨j.1 + 3, hlt⟩ : Fin 6) = i := Fin.ext hji
        have h2' : j = ⟨i.1 - 3, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [h1', h2', Pi.single_eq_same, Pi.single_eq_same]
      · have h1' : (⟨j.1 + 3, hlt⟩ : Fin 6) ≠ i := fun h ↦ hji (congrArg Fin.val h)
        have h2' : j ≠ ⟨i.1 - 3, by omega⟩ := fun h ↦
          hji (by have := congrArg Fin.val h; dsimp at this; omega)
        rw [Pi.single_eq_of_ne h1', Pi.single_eq_of_ne h2']
    · simp only [hlt, ↓reduceDIte]
      have h2' : j ≠ ⟨i.1 - 3, by omega⟩ := fun h ↦ by
        have := congrArg Fin.val h; dsimp at this; have := i.2; omega
      rw [Pi.single_eq_of_ne h2']
  · simp only [hi, ↓reduceDIte, Pi.zero_apply]
    split_ifs with hlt
    · have h1' : (⟨j.1 + 3, hlt⟩ : Fin 6) ≠ i := fun h ↦ by
        have := congrArg Fin.val h; dsimp at this; omega
      rw [Pi.single_eq_of_ne h1']
    · rfl

private lemma w3_e012_ne_zero :
    w3 (Pi.basisFun K (Fin 6) 0) (Pi.basisFun K (Fin 6) 1) (Pi.basisFun K (Fin 6) 2) ≠ 0 := by
  let b := Pi.basisFun K (Fin 6)
  let S : Finset (Fin 6) := {0, 1, 2}
  have hcard : S.card = 3 := by decide
  let sS : Set.powersetCard (Fin 6) 3 := ⟨S, hcard⟩
  have heq : w3 (b 0) (b 1) (b 2) = b.exteriorPower 3 sS := by
    rw [exteriorPower.basis_apply, exteriorPower.ιMulti_family, w3]
    apply congrArg (exteriorPower.ιMulti K 3)
    funext i
    simp only [Function.comp_apply, Set.powersetCard.ofFinEmbEquiv_symm_apply, sS]
    have hmem : ∀ j : Fin 3, (⟨j.1, by omega⟩ : Fin 6) ∈ S := fun j ↦ by fin_cases j <;> decide
    have hmono : StrictMono (fun j : Fin 3 ↦ (⟨j.1, by omega⟩ : Fin 6)) := fun a b hab ↦ hab
    have hord := Finset.orderEmbOfFin_unique (s := S) hcard hmem hmono
    have hi := congrFun hord i
    rw [← hi]
    fin_cases i <;> rfl
  rw [heq]
  exact (b.exteriorPower 3).ne_zero sS

private lemma fin6_lt3 {i : Fin 6} (hi : i.1 < 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  rcases i with ⟨v, hv⟩
  interval_cases v <;> simp [Fin.ext_iff]

private lemma fin6_ge3 {i : Fin 6} (hi : 3 ≤ i.1) : i = 3 ∨ i = 4 ∨ i = 5 := by
  rcases i with ⟨v, hv⟩
  interval_cases v <;> simp [Fin.ext_iff]

/-- Rank certificates for `1 + derivationExt 3 (shift K 6)` in characteristic `3`. -/
private lemma rankSeq_lie_3_6_char3 [CharP K 3] :
    rankSeq (1 + derivationExt 3 (shift K 6)) 6 = 2 ∧
    5 ≤ rankSeq (1 + derivationExt 3 (shift K 6)) 5 := by
  set φ : ZMod 3 →+* K := ZMod.castHom (dvd_refl 3) K
  refine ⟨?_, ?_⟩
  · rw [rankSeq_lie_pow6]
    have hterm : ∀ w : Fin 19,
        (if w.1 + 6 < 19 then
          finrank K (LinearMap.range ((liePow6Mat 3 6 w.1).map φ).mulVecLin)
        else 0) = (if w.1 = 3 ∨ w.1 = 6 then 1 else 0) := by
      rintro ⟨v, hv⟩
      dsimp only
      interval_cases v
      · rw [ite_eq_left (by decide), ite_eq_right (by decide)]
        exact Nat.eq_zero_of_le_zero (finrank_range_mulVecLin_le_rows (liePow6Mat 3 6 0))
      · rw [ite_eq_left (by decide), ite_eq_right (by decide)]
        exact Nat.eq_zero_of_le_zero (finrank_range_mulVecLin_le_rows (liePow6Mat 3 6 1))
      · rw [ite_eq_left (by decide), ite_eq_right (by decide)]
        exact Nat.eq_zero_of_le_zero (finrank_range_mulVecLin_le_rows (liePow6Mat 3 6 2))
      · rw [ite_eq_left (by decide), ite_eq_left (by decide)]
        exact le_antisymm (finrank_range_mulVecLin_le_rows (liePow6Mat 3 6 3))
          (finrank_range_mulVecLin_ge_one (liePow6Mat 3 6 3) ⟨0, by decide⟩ ⟨0, by decide⟩
            (by decide))
      · rw [ite_eq_left (by decide), ite_eq_right (by decide)]
        exact finrank_range_mulVecLin_eq_zero (liePow6Mat 3 6 4) (by decide)
      · rw [ite_eq_left (by decide), ite_eq_right (by decide)]
        exact finrank_range_mulVecLin_eq_zero (liePow6Mat 3 6 5) (by decide)
      · rw [ite_eq_left (by decide), ite_eq_left (by decide)]
        exact le_antisymm (finrank_range_mulVecLin_le_cols (liePow6Mat 3 6 6))
          (finrank_range_mulVecLin_ge_one (liePow6Mat 3 6 6) ⟨0, by decide⟩ ⟨0, by decide⟩
            (by decide))
      · rw [ite_eq_left (by decide), ite_eq_right (by decide)]
        exact Nat.eq_zero_of_le_zero (finrank_range_mulVecLin_le_cols (liePow6Mat 3 6 7))
      · rw [ite_eq_left (by decide), ite_eq_right (by decide)]
        exact Nat.eq_zero_of_le_zero (finrank_range_mulVecLin_le_cols (liePow6Mat 3 6 8))
      · rw [ite_eq_left (by decide), ite_eq_right (by decide)]
        exact Nat.eq_zero_of_le_zero (finrank_range_mulVecLin_le_cols (liePow6Mat 3 6 9))
      · rw [ite_eq_left (by decide), ite_eq_right (by decide)]
        exact Nat.eq_zero_of_le_zero (finrank_range_mulVecLin_le_cols (liePow6Mat 3 6 10))
      · rw [ite_eq_left (by decide), ite_eq_right (by decide)]
        exact Nat.eq_zero_of_le_zero (finrank_range_mulVecLin_le_cols (liePow6Mat 3 6 11))
      · rw [ite_eq_left (by decide), ite_eq_right (by decide)]
        exact Nat.eq_zero_of_le_zero (finrank_range_mulVecLin_le_cols (liePow6Mat 3 6 12))
      all_goals rw [ite_eq_right (by decide), ite_eq_right (by decide)]
    rw [Finset.sum_congr rfl fun w _ ↦ hterm w]
    decide
  · rw [rankSeq_lie_pow5]
    let S : Finset (Fin 19) := {3, 4, 5, 6, 7}
    calc 5 = ∑ _w ∈ S, 1 := by decide
      _ ≤ ∑ w ∈ S,
            if w.1 + 5 < 19 then
              finrank K (LinearMap.range ((liePow5Mat 3 6 w.1).map φ).mulVecLin)
            else 0 := by
          refine Finset.sum_le_sum fun w hw ↦ ?_
          simp only [S, Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with rfl | rfl | rfl | rfl | rfl
          · rw [ite_eq_left (by decide)]
            exact finrank_range_mulVecLin_ge_one (liePow5Mat 3 6 3) ⟨0, by decide⟩ ⟨0, by decide⟩
              (by decide)
          · rw [ite_eq_left (by decide)]
            exact finrank_range_mulVecLin_ge_one (liePow5Mat 3 6 4) ⟨0, by decide⟩ ⟨0, by decide⟩
              (by decide)
          · rw [ite_eq_left (by decide)]
            exact finrank_range_mulVecLin_ge_one (liePow5Mat 3 6 5) ⟨0, by decide⟩ ⟨0, by decide⟩
              (by decide)
          · rw [ite_eq_left (by decide)]
            exact finrank_range_mulVecLin_ge_one (liePow5Mat 3 6 6) ⟨0, by decide⟩ ⟨0, by decide⟩
              (by decide)
          · rw [ite_eq_left (by decide)]
            exact finrank_range_mulVecLin_ge_one (liePow5Mat 3 6 7) ⟨0, by decide⟩ ⟨0, by decide⟩
              (by decide)
      _ ≤ _ := Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _

/-- **Barrier B-A (Lie-algebra / primitive-Hopf filter)**
(`papers/oddp-parity-note/oddp-parity-note.md` §7, `a392de0`;
`results/half-spin-oddp-tx-referee.md` §5, `87c68b4`;
`results/half-spin-oddp-lefschetz-note.md` §2, `55b3c39`):

Over any field `K` of characteristic `3`, on `Λ^3(K^6)` for the even Jordan block `J_6`:
1. The Lie derivation `D = derivationExt 3 (shift K 6)` satisfies `D ^ 7 = 0` and has exact
   Jordan type `2 J_7 ⊕ J_6` (`blockCount (1 + D) 7 = 2`, `blockCount (1 + D) 6 = 1`, all other
   block counts `0`), violating the parity law `P(6)` in odd degree `3`
   (`¬ HasParity 3 (1 + D) 0`).
2. The group-like action `U = extMap 3 (jordanBlock K 6)` satisfies `1 ≤ rankSeq U 7` while
   `rankSeq (1 + D) 7 = 0`, so `1 + D` and `U` have genuinely different Jordan types
   (`∃ c, blockCount U c ≠ blockCount (1 + D) c`).

Consequently, no proof of `P(d)` can transfer verbatim to the primitive Hopf algebra
`K[D]/(D^q)` without genuinely using the group-like coproduct. -/
theorem barrier_BA_lie_fails_char3 [CharP K 3] :
    let D := derivationExt 3 (shift K 6)
    let U := extMap 3 (jordanBlock K 6)
    D ^ 7 = 0 ∧
    rankSeq (1 + D) 7 = 0 ∧
    blockCount (1 + D) 7 = 2 ∧
    blockCount (1 + D) 6 = 1 ∧
    (∀ c, c ≠ 6 → c ≠ 7 → blockCount (1 + D) c = 0) ∧
    ¬ HasParity 3 (1 + D) 0 ∧
    1 ≤ rankSeq U 7 ∧
    ∃ c, blockCount U c ≠ blockCount (1 + D) c := by
  let b := Pi.basisFun K (Fin 6)
  let N : Module.End K (Fin 6 → K) := shift K 6
  let D : Module.End K (⋀[K]^3 (Fin 6 → K)) := derivationExt 3 N
  let U : Module.End K (⋀[K]^3 (Fin 6 → K)) := extMap 3 (jordanBlock K 6)
  have hDw : ∀ u v w, D (w3 u v w) = w3 (N u) v w + w3 u (N v) w + w3 u v (N w) :=
    derivationExt_w3 N
  have hNe : ∀ i : Fin 6, N (b i) =
      if h : 0 < i.1 then b ⟨i.1 - 1, by omega⟩ else 0 := shift6_basis
  have hN3e : ∀ i : Fin 6, (N ^ 3) (b i) =
      if h : 3 ≤ i.1 then b ⟨i.1 - 3, by omega⟩ else 0 := shift6_pow3_basis
  have hN0 : N (b 0) = 0 := by simp [hNe]
  have hN1 : N (b 1) = b 0 := by simp [hNe]
  have hN2 : N (b 2) = b 1 := by simp [hNe]
  have hN3 : N (b 3) = b 2 := by simp [hNe]
  have hN4 : N (b 4) = b 3 := by simp [hNe]
  have hN5 : N (b 5) = b 4 := by simp [hNe]
  have h30 : (N ^ 3) (b 0) = 0 := by simp [hN3e]
  have h31 : (N ^ 3) (b 1) = 0 := by simp [hN3e]
  have h32 : (N ^ 3) (b 2) = 0 := by simp [hN3e]
  have h33 : (N ^ 3) (b 3) = b 0 := by simp [hN3e]
  have h34 : (N ^ 3) (b 4) = b 1 := by simp [hN3e]
  have h35 : (N ^ 3) (b 5) = b 2 := by simp [hN3e]
  -- `D` kills every 3-wedge of vectors from `{b 0, b 1, b 2}`
  have hD_low : ∀ i j k : Fin 6, i.1 < 3 → j.1 < 3 → k.1 < 3 →
      D (w3 (b i) (b j) (b k)) = 0 := by
    intro i j k hi hj hk
    have h012 : D (w3 (b 0) (b 1) (b 2)) = 0 := by
      rw [hDw, hN0, hN1, hN2, w3_zero_left, w3_eq_zero_01, w3_eq_zero_12, zero_add, add_zero]
    have hlt : ∀ m : Fin 6, m.1 < 3 → b m = b 0 ∨ b m = b 1 ∨ b m = b 2 := fun m hm ↦ by
      rcases fin6_lt3 hm with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    exact w3_perm_eq_zero D h012 (hlt i hi) (hlt j hj) (hlt k hk)
  -- `D^7` kills `(b 3) ∧ (b 4) ∧ (b 5)`
  have hD7_345 : (D ^ 7) (w3 (b 3) (b 4) (b 5)) = 0 := by
    rw [pow_succ', Module.End.mul_apply, derivationExt_pow_six_w3, h33, h34, h35, map_smul]
    simp only [map_add, hDw, hN0, hN1, hN2, hN3, hN4, hN5,
      w3_zero_left, w3_eq_zero_01, w3_eq_zero_02, w3_eq_zero_12,
      zero_add, add_zero]
    rw [w3_swap12 (b 0) (b 4) (b 1), w3_swap01 (b 0) (b 3) (b 2),
      show -w3 (b 0) (b 4) (b 1) + (w3 (b 0) (b 3) (b 2) + w3 (b 0) (b 4) (b 1)) +
        -w3 (b 0) (b 3) (b 2) = 0 by abel, smul_zero]
  -- `D^7` kills every basis 3-wedge `b i ∧ b j ∧ b k`, hence `D^7 = 0`
  have hD7_basis : ∀ i j k : Fin 6, (D ^ 7) (w3 (b i) (b j) (b k)) = 0 := by
    intro i j k
    by_cases hij : i = j
    · subst hij; rw [w3_eq_zero_01, map_zero]
    by_cases hik : i = k
    · subst hik; rw [w3_eq_zero_02, map_zero]
    by_cases hjk : j = k
    · subst hjk; rw [w3_eq_zero_12, map_zero]
    by_cases hi3 : 3 ≤ i.1
    · by_cases hj3 : 3 ≤ j.1
      · by_cases hk3 : 3 ≤ k.1
        · have hge : ∀ m : Fin 6, 3 ≤ m.1 → b m = b 3 ∨ b m = b 4 ∨ b m = b 5 := fun m hm ↦ by
            rcases fin6_ge3 hm with rfl | rfl | rfl
            · exact Or.inl rfl
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr rfl)
          exact w3_perm_eq_zero (D ^ 7) hD7_345 (hge i hi3) (hge j hj3) (hge k hk3)
        · rw [pow_succ', Module.End.mul_apply, derivationExt_pow_six_w3, hN3e i, hN3e j, hN3e k]
          simp only [hi3, hj3, hk3, ↓reduceDIte, w3_zero_right, add_zero, map_smul]
          rw [hD_low ⟨i.1 - 3, by omega⟩ ⟨j.1 - 3, by omega⟩ k
            (by dsimp; omega) (by dsimp; omega) (by omega), smul_zero]
      · by_cases hk3 : 3 ≤ k.1
        · rw [pow_succ', Module.End.mul_apply, derivationExt_pow_six_w3, hN3e i, hN3e j, hN3e k]
          simp only [hi3, hj3, hk3, ↓reduceDIte, w3_zero_mid, zero_add, add_zero, map_smul]
          rw [hD_low ⟨i.1 - 3, by omega⟩ j ⟨k.1 - 3, by omega⟩
            (by dsimp; omega) (by omega) (by dsimp; omega), smul_zero]
        · rw [pow_succ', Module.End.mul_apply, derivationExt_pow_six_w3, hN3e i, hN3e j, hN3e k]
          simp only [hi3, hj3, hk3, ↓reduceDIte, w3_zero_mid, w3_zero_right, add_zero,
            smul_zero, map_zero]
    · by_cases hj3 : 3 ≤ j.1
      · by_cases hk3 : 3 ≤ k.1
        · rw [pow_succ', Module.End.mul_apply, derivationExt_pow_six_w3, hN3e i, hN3e j, hN3e k]
          simp only [hi3, hj3, hk3, ↓reduceDIte, w3_zero_left, zero_add, map_smul]
          rw [hD_low i ⟨j.1 - 3, by omega⟩ ⟨k.1 - 3, by omega⟩
            (by omega) (by dsimp; omega) (by dsimp; omega), smul_zero]
        · rw [pow_succ', Module.End.mul_apply, derivationExt_pow_six_w3, hN3e i, hN3e j, hN3e k]
          simp only [hi3, hj3, hk3, ↓reduceDIte, w3_zero_left, w3_zero_right, add_zero,
            smul_zero, map_zero]
      · rw [pow_succ', Module.End.mul_apply, derivationExt_pow_six_w3, hN3e i, hN3e j]
        simp only [hi3, hj3, ↓reduceDIte, w3_zero_left, w3_zero_mid, add_zero,
          smul_zero, map_zero]
  have hD7 : D ^ 7 = 0 := by
    apply (b.exteriorPower 3).ext
    intro S
    rw [exteriorPower.basis_apply, exteriorPower.ιMulti_family, LinearMap.zero_apply]
    let eS := Set.powersetCard.ofFinEmbEquiv.symm S
    have hfun : (b ∘ eS) = ![b (eS 0), b (eS 1), b (eS 2)] := by
      funext i; fin_cases i <;> rfl
    rw [hfun]
    exact hD7_basis (eS 0) (eS 1) (eS 2)
  have h2ne : (2 : K) ≠ 0 := by
    intro h0
    have hdvd : 3 ∣ 2 := (CharP.cast_eq_zero_iff K 3 2).mp (by simpa using h0)
    exact absurd hdvd (by decide)
  have hrank7_D : rankSeq (1 + D) 7 = 0 := by
    rw [rankSeq, add_sub_cancel_left, hD7, LinearMap.range_zero, finrank_bot]
  have hpow7 : ((1 + D) - 1) ^ 7 = 0 := by rw [add_sub_cancel_left]; exact hD7
  obtain ⟨hr6, hr5⟩ := rankSeq_lie_3_6_char3 (K := K)
  have hdim : rankSeq (1 + D) 0 = 20 := by
    rw [rankSeq, pow_zero, Module.End.one_eq_id, LinearMap.range_id, finrank_top,
      exteriorPower.finrank_eq, Module.finrank_fin_fun]
    decide
  have hsum0 := rankSeq_eq_sum_blockCount_of_pow_eq_zero hpow7 0 (by omega)
  have hsum5 := rankSeq_eq_sum_blockCount_of_pow_eq_zero hpow7 5 (by omega)
  have hsum6 := rankSeq_eq_sum_blockCount_of_pow_eq_zero hpow7 6 (by omega)
  dsimp only [Nat.reduceAdd, Nat.sub_zero] at hsum0 hsum5 hsum6
  change rankSeq (1 + D) 6 = 2 at hr6
  change 5 ≤ rankSeq (1 + D) 5 at hr5
  rw [hdim] at hsum0
  rw [hr6] at hsum6
  have hbc7_D : blockCount (1 + D) 7 = 2 := by
    have : ∑ c ∈ Finset.Icc 7 7, (c - 6) * blockCount (1 + D) c = blockCount (1 + D) 7 := by simp
    omega
  have hbc6_ge : 1 ≤ blockCount (1 + D) 6 := by
    have : ∑ c ∈ Finset.Icc 6 7, (c - 5) * blockCount (1 + D) c =
        blockCount (1 + D) 6 + 2 * blockCount (1 + D) 7 := by
      rw [show Finset.Icc 6 7 = {6, 7} by decide, Finset.sum_pair (by decide)]
      simp
    omega
  have hsum_expand : ∑ c ∈ Finset.Icc 1 7, c * blockCount (1 + D) c =
      blockCount (1 + D) 1 + 2 * blockCount (1 + D) 2 + 3 * blockCount (1 + D) 3 +
      4 * blockCount (1 + D) 4 + 5 * blockCount (1 + D) 5 + 6 * blockCount (1 + D) 6 +
      7 * blockCount (1 + D) 7 := by
    rw [show Finset.Icc 1 7 = {1, 2, 3, 4, 5, 6, 7} by decide]
    simp [add_assoc]
  have hbc6_D : blockCount (1 + D) 6 = 1 := by omega
  have hbc_other : ∀ c, c ≠ 6 → c ≠ 7 → blockCount (1 + D) c = 0 := by
    intro c hc6 hc7
    rcases lt_or_ge c 8 with hlt | hge
    · interval_cases c
      · simp [blockCount]
      all_goals omega
    · have hgt : ∀ j, 7 ≤ j → rankSeq (1 + D) j = 0 := fun j hj ↦ by
        obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hj
        rw [rankSeq, pow_add, hpow7, zero_mul, LinearMap.range_zero, finrank_bot]
      simp [blockCount, hgt (c - 1) (by omega), hgt c (by omega), hgt (c + 1) (by omega)]
  have hnot_par : ¬ HasParity 3 (1 + D) 0 := by
    intro hpar
    have h7 := hpar 7 (by decide) (by omega)
    exact absurd h7 (by decide)
  -- Group action: `((U - 1) ^ 7) (b 3 ∧ b 4 ∧ b 5) = 2 • (b 0 ∧ b 1 ∧ b 2) ≠ 0`
  let V : Module.End K (⋀[K]^3 (Fin 6 → K)) := U - 1
  have hU7_ne : (V ^ 7) (w3 (b 3) (b 4) (b 5)) ≠ 0 := by
    have hU3 : V ^ 3 = extMap 3 (jordanBlock K 6 ^ 3) - 1 := by
      have h := sub_one_pow_prime_pow 3 (e := 1) U
      rw [pow_one, extMap_pow] at h
      exact h
    have hj3 : jordanBlock K 6 ^ 3 = 1 + N ^ 3 := by
      have h := sub_one_pow_prime_pow 3 (e := 1) (jordanBlock K 6)
      rw [pow_one, jordanBlock_sub_one] at h
      exact eq_add_of_sub_eq' h.symm
    let T : Module.End K (⋀[K]^3 (Fin 6 → K)) := extMap 3 (1 + N ^ 3) - 1
    have hT_apply : ∀ x y z, T (w3 x y z) =
        w3 (x + (N ^ 3) x) (y + (N ^ 3) y) (z + (N ^ 3) z) - w3 x y z := fun x y z ↦ by
      simp only [T, LinearMap.sub_apply, Module.End.one_apply, extMap_w3, LinearMap.add_apply]
    have hT345 : T (w3 (b 3) (b 4) (b 5)) =
        w3 (b 3) (b 4) (b 2) + w3 (b 3) (b 1) (b 5) + w3 (b 3) (b 1) (b 2) +
        w3 (b 0) (b 4) (b 5) + w3 (b 0) (b 4) (b 2) + w3 (b 0) (b 1) (b 5) +
        w3 (b 0) (b 1) (b 2) := by
      rw [hT_apply, h33, h34, h35]
      simp only [w3_add_left, w3_add_mid, w3_add_right]
      abel
    have hT012 : T (w3 (b 0) (b 1) (b 2)) = 0 := by
      rw [hT_apply, h30, h31, h32, add_zero, add_zero, add_zero, sub_self]
    have hT015 : T (w3 (b 0) (b 1) (b 5)) = w3 (b 0) (b 1) (b 2) := by
      rw [hT_apply, h30, h31, h35, add_zero, add_zero, w3_add_right, add_sub_cancel_left]
    have hT042 : T (w3 (b 0) (b 4) (b 2)) = w3 (b 0) (b 1) (b 2) := by
      rw [hT_apply, h30, h34, h32, add_zero, add_zero, w3_add_mid, add_sub_cancel_left]
    have hT312 : T (w3 (b 3) (b 1) (b 2)) = w3 (b 0) (b 1) (b 2) := by
      rw [hT_apply, h33, h31, h32, add_zero, add_zero, w3_add_left, add_sub_cancel_left]
    have hT045 : T (w3 (b 0) (b 4) (b 5)) =
        w3 (b 0) (b 4) (b 2) + w3 (b 0) (b 1) (b 5) + w3 (b 0) (b 1) (b 2) := by
      rw [hT_apply, h30, h34, h35, add_zero]
      simp only [w3_add_mid, w3_add_right]
      abel
    have hT315 : T (w3 (b 3) (b 1) (b 5)) =
        w3 (b 3) (b 1) (b 2) + w3 (b 0) (b 1) (b 5) + w3 (b 0) (b 1) (b 2) := by
      rw [hT_apply, h33, h31, h35, add_zero]
      simp only [w3_add_left, w3_add_right]
      abel
    have hT342 : T (w3 (b 3) (b 4) (b 2)) =
        w3 (b 3) (b 1) (b 2) + w3 (b 0) (b 4) (b 2) + w3 (b 0) (b 1) (b 2) := by
      rw [hT_apply, h33, h34, h32, add_zero]
      simp only [w3_add_left, w3_add_mid]
      abel
    have h3zero : ∀ v : ⋀[K]^3 (Fin 6 → K), v + v + v = 0 := fun v ↦ by
      have h1 : (3 : ℕ) • v = v + v + v := by
        calc (3 : ℕ) • v = (2 + 1) • v := rfl
          _ = 2 • v + v := by rw [add_nsmul, one_nsmul]
          _ = v + v + v := by rw [two_nsmul]
      rw [← h1, ← Nat.cast_smul_eq_nsmul K, CharP.cast_eq_zero K 3, zero_smul]
    have hU6_345 : (V ^ 6) (w3 (b 3) (b 4) (b 5)) =
        (2 : K) • (w3 (b 0) (b 1) (b 5) + w3 (b 0) (b 4) (b 2) + w3 (b 3) (b 1) (b 2)) := by
      have hpow6 : V ^ 6 = V ^ 3 * V ^ 3 := by rw [← pow_add]
      rw [hpow6, hU3, hj3, Module.End.mul_apply]
      change T (T (w3 (b 3) (b 4) (b 5))) = _
      rw [hT345]
      simp only [map_add, hT342, hT315, hT312, hT045, hT042, hT015, hT012]
      rw [two_smul]
      have h6 : (w3 (b 0) (b 1) (b 2) + w3 (b 0) (b 1) (b 2) + w3 (b 0) (b 1) (b 2)) +
          (w3 (b 0) (b 1) (b 2) + w3 (b 0) (b 1) (b 2) + w3 (b 0) (b 1) (b 2)) = 0 := by
        rw [h3zero, add_zero]
      calc _ = (w3 (b 0) (b 1) (b 5) + w3 (b 0) (b 4) (b 2) + w3 (b 3) (b 1) (b 2)) +
            (w3 (b 0) (b 1) (b 5) + w3 (b 0) (b 4) (b 2) + w3 (b 3) (b 1) (b 2)) +
            ((w3 (b 0) (b 1) (b 2) + w3 (b 0) (b 1) (b 2) + w3 (b 0) (b 1) (b 2)) +
             (w3 (b 0) (b 1) (b 2) + w3 (b 0) (b 1) (b 2) + w3 (b 0) (b 1) (b 2))) := by abel
        _ = _ := by rw [h6, add_zero]
    have hV_apply : ∀ x y z, V (w3 x y z) =
        w3 (x + N x) (y + N y) (z + N z) - w3 x y z := fun x y z ↦ by
      simp only [V, U, LinearMap.sub_apply, Module.End.one_apply, extMap_w3, jordanBlock,
        LinearMap.add_apply, N]
    have hU_015 : V (w3 (b 0) (b 1) (b 5)) = w3 (b 0) (b 1) (b 4) := by
      rw [hV_apply, hN0, hN1, hN5, add_zero]
      simp only [w3_add_mid, w3_add_right, w3_eq_zero_01]
      abel
    have hU_042 : V (w3 (b 0) (b 4) (b 2)) =
        w3 (b 0) (b 4) (b 1) + w3 (b 0) (b 3) (b 2) + w3 (b 0) (b 3) (b 1) := by
      rw [hV_apply, hN0, hN4, hN2, add_zero]
      simp only [w3_add_mid, w3_add_right]
      abel
    have hU_312 : V (w3 (b 3) (b 1) (b 2)) =
        w3 (b 3) (b 0) (b 2) + w3 (b 3) (b 0) (b 1) + w3 (b 2) (b 0) (b 1) := by
      rw [hV_apply, hN3, hN1, hN2]
      simp only [w3_add_left, w3_add_mid, w3_add_right, w3_eq_zero_12,
        w3_eq_zero_02, add_zero, zero_add]
      abel
    rw [pow_succ', Module.End.mul_apply, hU6_345, map_smul,
      map_add, map_add, hU_015, hU_042, hU_312]
    have hsum : w3 (b 0) (b 1) (b 4) +
        (w3 (b 0) (b 4) (b 1) + w3 (b 0) (b 3) (b 2) + w3 (b 0) (b 3) (b 1)) +
        (w3 (b 3) (b 0) (b 2) + w3 (b 3) (b 0) (b 1) + w3 (b 2) (b 0) (b 1)) =
        w3 (b 0) (b 1) (b 2) := by
      rw [w3_swap12 (b 0) (b 4) (b 1), w3_swap01 (b 3) (b 0) (b 2), w3_swap01 (b 3) (b 0) (b 1),
        w3_cycle (b 0) (b 1) (b 2)]
      abel
    rw [hsum]
    exact smul_ne_zero h2ne w3_e012_ne_zero
  have hrank7_U : 1 ≤ rankSeq U 7 := by
    rw [rankSeq]
    have : Nontrivial (LinearMap.range (V ^ 7)) :=
      ⟨⟨⟨_, ⟨w3 (b 3) (b 4) (b 5), rfl⟩⟩, 0, fun h ↦ hU7_ne (congrArg Subtype.val h)⟩⟩
    exact Module.finrank_pos (R := K) (M := LinearMap.range (V ^ 7))
  have hbc_ne : ∃ c, blockCount U c ≠ blockCount (1 + D) c := by
    by_contra hall
    push Not at hall
    have hU_unip : IsUnipotent U := isUnipotent_extMap 3
      ⟨6, by
        rw [jordanBlock_sub_one]
        refine LinearMap.ext fun v ↦ funext fun i ↦ ?_
        rw [shift_pow_apply]; simp [not_lt.mpr (by omega : 6 ≤ i.1 + 6)]⟩ 3
    have hD_unip : IsUnipotent (1 + D) := ⟨7, by rw [add_sub_cancel_left]; exact hD7⟩
    obtain ⟨e, he⟩ := exists_linearEquiv_of_blockCount_eq hU_unip hD_unip hall
    have hr := rankSeq_conj U (1 + D) e (LinearMap.ext fun x ↦ (he x).symm) 7
    omega
  exact ⟨hD7, hrank7_D, hbc7_D, hbc6_D, hbc_other, hnot_par, hrank7_U, hbc_ne⟩

/-- The even exterior power Lie action `1 + D` on `ExtEven K (Fin d → K)`. -/
noncomputable def oneAddDerivationExtEven (K : Type*) [Field K] (d : ℕ) :
    Module.End K (ExtEven K (Fin d → K)) :=
  LinearMap.piMap fun r ↦ 1 + derivationExt r.1.1 (shift K d)

/-- The odd exterior power Lie action `1 + D` on `ExtOdd K (Fin d → K)`. -/
noncomputable def oneAddDerivationExtOdd (K : Type*) [Field K] (d : ℕ) :
    Module.End K (ExtOdd K (Fin d → K)) :=
  LinearMap.piMap fun r ↦ 1 + derivationExt r.1.1 (shift K d)

/-- In characteristic `3`, `(derivationExt r (shift K 8)) ^ 9 = 0` for every `r`. -/
private lemma derivationExt_shift8_pow_nine [CharP K 3] (r : ℕ) :
    (derivationExt r (shift K 8)) ^ 9 = 0 := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have h9 : (shift K 8) ^ 9 = 0 := by
    refine LinearMap.ext fun v ↦ funext fun i ↦ ?_
    rw [shift_pow_apply]
    simp [not_lt.mpr (by omega : 8 ≤ i.1 + 9)]
  calc (derivationExt r (shift K 8)) ^ 9
      = ((derivationExt r (shift K 8)) ^ 3) ^ 3 := by rw [← pow_mul]
    _ = (derivationExt r ((shift K 8) ^ 3)) ^ 3 := by rw [derivationExt_pow_prime 3]
    _ = derivationExt r (((shift K 8) ^ 3) ^ 3) := by rw [derivationExt_pow_prime 3]
    _ = derivationExt r ((shift K 8) ^ 9) := by rw [← pow_mul]
    _ = derivationExt r 0 := by rw [h9]
    _ = 0 := by
      apply exteriorPower.linearMap_ext
      apply AlternatingMap.ext
      intro v
      simp [derivationExt_ιMulti]

private lemma rankSeq_lie_2_8_char3 [CharP K 3] :
    3 ≤ rankSeq (1 + derivationExt 2 (shift K 8)) 8 := by
  set φ : ZMod 3 →+* K := ZMod.castHom (dvd_refl 3) K
  rw [rankSeq_lie_pow8]
  let S : Finset (Fin 17) := {1, 3, 5}
  calc 3 = ∑ _w ∈ S, 1 := by decide
    _ ≤ ∑ w ∈ S,
          if w.1 + 8 < 17 then
            finrank K (LinearMap.range ((liePow8Mat 2 8 w.1).map φ).mulVecLin)
          else 0 := by
        refine Finset.sum_le_sum fun w hw ↦ ?_
        simp only [S, Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl | rfl
        · rw [ite_eq_left (by decide)]
          exact finrank_range_mulVecLin_ge_one (liePow8Mat 2 8 1) ⟨0, by decide⟩ ⟨0, by decide⟩
            (by decide)
        · rw [ite_eq_left (by decide)]
          exact finrank_range_mulVecLin_ge_one (liePow8Mat 2 8 3) ⟨0, by decide⟩ ⟨0, by decide⟩
            (by decide)
        · rw [ite_eq_left (by decide)]
          exact finrank_range_mulVecLin_ge_one (liePow8Mat 2 8 5) ⟨0, by decide⟩ ⟨0, by decide⟩
            (by decide)
    _ ≤ _ := Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _

private lemma finrank_ker_mulVecLin_ge_one_col [CharP K 3] {m n k : ℕ}
    (A : Matrix (Fin m) (Fin n) (ZMod 3)) (B : Matrix (Fin n) (Fin k) (ZMod 3))
    (i₀ : Fin n) (j₀ : Fin k) (hne : B i₀ j₀ ≠ 0)
    (hker : A.mulVec (fun i ↦ B i j₀) = 0) :
    1 ≤ finrank K
      (LinearMap.ker (A.map (ZMod.castHom (dvd_refl 3) K)).mulVecLin) :=
  finrank_ker_mulVecLin_ge_one A (fun i ↦ B i j₀) hker i₀ hne

private lemma rankSeq_lie_3_8_char3 [CharP K 3] :
    6 ≤ rankSeq (1 + derivationExt 3 (shift K 8)) 8 ∧
    8 ≤ finrank K (LinearMap.ker (derivationExt 3 (shift K 8))) := by
  set φ : ZMod 3 →+* K := ZMod.castHom (dvd_refl 3) K
  have h8_ge : ∀ w : Fin 25, w ∈ ({3, 5, 6, 7, 8, 10} : Finset (Fin 25)) →
      1 ≤ finrank K (LinearMap.range ((liePow8Mat 3 8 w.1).map φ).mulVecLin) := by
    intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
    · exact finrank_range_mulVecLin_ge_one (liePow8Mat 3 8 3) ⟨0, by decide⟩ ⟨1, by decide⟩
        (by decide)
    · exact finrank_range_mulVecLin_ge_one (liePow8Mat 3 8 5) ⟨0, by decide⟩ ⟨0, by decide⟩
        (by decide)
    · exact finrank_range_mulVecLin_ge_one (liePow8Mat 3 8 6) ⟨0, by decide⟩ ⟨1, by decide⟩
        (by decide)
    · exact finrank_range_mulVecLin_ge_one (liePow8Mat 3 8 7) ⟨1, by decide⟩ ⟨0, by decide⟩
        (by decide)
    · exact finrank_range_mulVecLin_ge_one (liePow8Mat 3 8 8) ⟨0, by decide⟩ ⟨0, by decide⟩
        (by decide)
    · exact finrank_range_mulVecLin_ge_one (liePow8Mat 3 8 10) ⟨1, by decide⟩ ⟨0, by decide⟩
        (by decide)
  refine ⟨?_, ?_⟩
  · rw [rankSeq_lie_pow8]
    let S : Finset (Fin 25) := {3, 5, 6, 7, 8, 10}
    calc 6 = ∑ _w ∈ S, 1 := by decide
      _ ≤ ∑ w ∈ S,
            if w.1 + 8 < 25 then
              finrank K (LinearMap.range ((liePow8Mat 3 8 w.1).map φ).mulVecLin)
            else 0 := by
          refine Finset.sum_le_sum fun w hw ↦ ?_
          have hlt : w.1 + 8 < 25 := by
            simp only [S, Finset.mem_insert, Finset.mem_singleton] at hw
            rcases hw with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
          rw [ite_eq_left hlt]
          exact h8_ge w hw
      _ ≤ _ := Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
  · rw [finrank_ker_lie_eq_sum]
    let S : Finset (Fin 25) := {3, 5, 6, 7, 8, 9, 10, 12}
    calc 8 = ∑ _w ∈ S, 1 := by decide
      _ ≤ ∑ w ∈ S,
            if 1 ≤ w.1 then
              finrank K (LinearMap.ker ((lieStepMat 3 8 1 (w.1 - 1)).map φ).mulVecLin)
            else (incTuples 3 8 w.1).length := by
          refine Finset.sum_le_sum fun w hw ↦ ?_
          simp only [S, Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · rw [ite_eq_left (by decide)]
            exact finrank_ker_mulVecLin_ge_one_col (lieStepMat 3 8 1 2) (liePow8Mat 3 8 3)
              ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide) (by decide)
          · rw [ite_eq_left (by decide)]
            exact finrank_ker_mulVecLin_ge_one_col (lieStepMat 3 8 1 4) (liePow8Mat 3 8 5)
              ⟨0, by decide⟩ ⟨0, by decide⟩ (by decide) (by decide)
          · rw [ite_eq_left (by decide)]
            exact finrank_ker_mulVecLin_ge_one_col (lieStepMat 3 8 1 5) (liePow8Mat 3 8 6)
              ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide) (by decide)
          · rw [ite_eq_left (by decide)]
            exact finrank_ker_mulVecLin_ge_one_col (lieStepMat 3 8 1 6) (liePow8Mat 3 8 7)
              ⟨1, by decide⟩ ⟨0, by decide⟩ (by decide) (by decide)
          · rw [ite_eq_left (by decide)]
            exact finrank_ker_mulVecLin_ge_one_col (lieStepMat 3 8 1 7) (liePow8Mat 3 8 8)
              ⟨0, by decide⟩ ⟨0, by decide⟩ (by decide) (by decide)
          · rw [ite_eq_left (by decide)]
            exact finrank_ker_mulVecLin_ge_one (lieStepMat 3 8 1 8)
              (![0, 1, 1, 2, 1, 2] : Fin 6 → ZMod 3) (by decide) ⟨1, by decide⟩ (by decide)
          · rw [ite_eq_left (by decide)]
            exact finrank_ker_mulVecLin_ge_one_col (lieStepMat 3 8 1 9) (liePow8Mat 3 8 10)
              ⟨1, by decide⟩ ⟨0, by decide⟩ (by decide) (by decide)
          · rw [ite_eq_left (by decide)]
            exact finrank_ker_mulVecLin_ge_one (lieStepMat 3 8 1 11)
              (![1, 2, 2, 1, 2, 1] : Fin 6 → ZMod 3) (by decide) ⟨0, by decide⟩ (by decide)
      _ ≤ _ := Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _

private lemma rankSeq_lie_4_8_char3 [CharP K 3] :
    rankSeq (1 + derivationExt 4 (shift K 8)) 8 = 6 ∧
    14 ≤ rankSeq (1 + derivationExt 4 (shift K 8)) 7 := by
  set φ : ZMod 3 →+* K := ZMod.castHom (dvd_refl 3) K
  refine ⟨?_, ?_⟩
  · rw [rankSeq_lie_pow8]
    have hterm : ∀ w : Fin 33,
        (if w.1 + 8 < 33 then
          finrank K (LinearMap.range ((liePow8Mat 4 8 w.1).map φ).mulVecLin)
        else 0) =
        (if w.1 = 6 ∨ w.1 = 8 ∨ w.1 = 12 ∨ w.1 = 14 then 1 else if w.1 = 10 then 2 else 0) := by
      rintro ⟨v, hv⟩
      dsimp only
      interval_cases v
      · rw [ite_eq_left (by decide), ite_eq_right (by decide), ite_eq_right (by decide)]
        exact Nat.eq_zero_of_le_zero (finrank_range_mulVecLin_le_rows (liePow8Mat 4 8 0))
      · rw [ite_eq_left (by decide), ite_eq_right (by decide), ite_eq_right (by decide)]
        exact Nat.eq_zero_of_le_zero (finrank_range_mulVecLin_le_rows (liePow8Mat 4 8 1))
      · rw [ite_eq_left (by decide), ite_eq_right (by decide), ite_eq_right (by decide)]
        exact Nat.eq_zero_of_le_zero (finrank_range_mulVecLin_le_rows (liePow8Mat 4 8 2))
      · rw [ite_eq_left (by decide), ite_eq_right (by decide), ite_eq_right (by decide)]
        exact Nat.eq_zero_of_le_zero (finrank_range_mulVecLin_le_rows (liePow8Mat 4 8 3))
      · rw [ite_eq_left (by decide), ite_eq_right (by decide), ite_eq_right (by decide)]
        exact Nat.eq_zero_of_le_zero (finrank_range_mulVecLin_le_rows (liePow8Mat 4 8 4))
      · rw [ite_eq_left (by decide), ite_eq_right (by decide), ite_eq_right (by decide)]
        exact Nat.eq_zero_of_le_zero (finrank_range_mulVecLin_le_rows (liePow8Mat 4 8 5))
      · rw [ite_eq_left (by decide), ite_eq_left (by decide)]
        exact le_antisymm (finrank_range_mulVecLin_le_rows (liePow8Mat 4 8 6))
          (finrank_range_mulVecLin_ge_one (liePow8Mat 4 8 6) ⟨0, by decide⟩ ⟨0, by decide⟩
            (by decide))
      · rw [ite_eq_left (by decide), ite_eq_right (by decide), ite_eq_right (by decide)]
        exact finrank_range_mulVecLin_eq_zero (liePow8Mat 4 8 7) (by decide)
      · rw [ite_eq_left (by decide), ite_eq_left (by decide)]
        exact le_antisymm
          (finrank_range_mulVecLin_le_of_mul (liePow8Mat 4 8 8)
            (!![2; 1] : Matrix (Fin 2) (Fin 1) (ZMod 3))
            (!![1, 2, 2, 0, 1, 1, 2] : Matrix (Fin 1) (Fin 7) (ZMod 3)) (by decide))
          (finrank_range_mulVecLin_ge_one (liePow8Mat 4 8 8) ⟨0, by decide⟩ ⟨0, by decide⟩
            (by decide))
      · rw [ite_eq_left (by decide), ite_eq_right (by decide), ite_eq_right (by decide)]
        exact finrank_range_mulVecLin_eq_zero (liePow8Mat 4 8 9) (by decide)
      · rw [ite_eq_left (by decide), ite_eq_right (by decide), ite_eq_left (by decide)]
        exact le_antisymm
          (finrank_range_mulVecLin_le_of_mul (liePow8Mat 4 8 10)
            (!![2, 2; 1, 1; 2, 1; 0, 1; 0, 2] : Matrix (Fin 5) (Fin 2) (ZMod 3))
            (!![1, 2, 0, 1, 2; 0, 0, 1, 2, 1] : Matrix (Fin 2) (Fin 5) (ZMod 3)) (by decide))
          (finrank_range_mulVecLin_ge_of_rightInv (liePow8Mat 4 8 10)
            (![0, 2] : Fin 2 → Fin 5) (![0, 2] : Fin 2 → Fin 5)
            (!![1, 1; 1, 2] : Matrix (Fin 2) (Fin 2) (ZMod 3)) (by decide))
      · rw [ite_eq_left (by decide), ite_eq_right (by decide), ite_eq_right (by decide)]
        exact finrank_range_mulVecLin_eq_zero (liePow8Mat 4 8 11) (by decide)
      · rw [ite_eq_left (by decide), ite_eq_left (by decide)]
        exact le_antisymm
          (finrank_range_mulVecLin_le_of_mul (liePow8Mat 4 8 12)
            (!![2; 1; 1; 0; 2; 2; 1] : Matrix (Fin 7) (Fin 1) (ZMod 3))
            (!![1, 2] : Matrix (Fin 1) (Fin 2) (ZMod 3)) (by decide))
          (finrank_range_mulVecLin_ge_one (liePow8Mat 4 8 12) ⟨0, by decide⟩ ⟨0, by decide⟩
            (by decide))
      · rw [ite_eq_left (by decide), ite_eq_right (by decide), ite_eq_right (by decide)]
        exact finrank_range_mulVecLin_eq_zero (liePow8Mat 4 8 13) (by decide)
      · rw [ite_eq_left (by decide), ite_eq_left (by decide)]
        exact le_antisymm (finrank_range_mulVecLin_le_cols (liePow8Mat 4 8 14))
          (finrank_range_mulVecLin_ge_one (liePow8Mat 4 8 14) ⟨0, by decide⟩ ⟨0, by decide⟩
            (by decide))
      · rw [ite_eq_left (by decide), ite_eq_right (by decide), ite_eq_right (by decide)]
        exact Nat.eq_zero_of_le_zero (finrank_range_mulVecLin_le_cols (liePow8Mat 4 8 15))
      · rw [ite_eq_left (by decide), ite_eq_right (by decide), ite_eq_right (by decide)]
        exact Nat.eq_zero_of_le_zero (finrank_range_mulVecLin_le_cols (liePow8Mat 4 8 16))
      · rw [ite_eq_left (by decide), ite_eq_right (by decide), ite_eq_right (by decide)]
        exact Nat.eq_zero_of_le_zero (finrank_range_mulVecLin_le_cols (liePow8Mat 4 8 17))
      · rw [ite_eq_left (by decide), ite_eq_right (by decide), ite_eq_right (by decide)]
        exact Nat.eq_zero_of_le_zero (finrank_range_mulVecLin_le_cols (liePow8Mat 4 8 18))
      · rw [ite_eq_left (by decide), ite_eq_right (by decide), ite_eq_right (by decide)]
        exact Nat.eq_zero_of_le_zero (finrank_range_mulVecLin_le_cols (liePow8Mat 4 8 19))
      · rw [ite_eq_left (by decide), ite_eq_right (by decide), ite_eq_right (by decide)]
        exact Nat.eq_zero_of_le_zero (finrank_range_mulVecLin_le_cols (liePow8Mat 4 8 20))
      · rw [ite_eq_left (by decide), ite_eq_right (by decide), ite_eq_right (by decide)]
        exact Nat.eq_zero_of_le_zero (finrank_range_mulVecLin_le_cols (liePow8Mat 4 8 21))
      · rw [ite_eq_left (by decide), ite_eq_right (by decide), ite_eq_right (by decide)]
        exact Nat.eq_zero_of_le_zero (finrank_range_mulVecLin_le_cols (liePow8Mat 4 8 22))
      · rw [ite_eq_left (by decide), ite_eq_right (by decide), ite_eq_right (by decide)]
        exact Nat.eq_zero_of_le_zero (finrank_range_mulVecLin_le_cols (liePow8Mat 4 8 23))
      · rw [ite_eq_left (by decide), ite_eq_right (by decide), ite_eq_right (by decide)]
        exact Nat.eq_zero_of_le_zero (finrank_range_mulVecLin_le_cols (liePow8Mat 4 8 24))
      all_goals rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide)]
    rw [Finset.sum_congr rfl fun w _ ↦ hterm w]
    decide
  · rw [rankSeq_lie_pow7]
    let S : Finset (Fin 33) := {6, 7, 8, 9, 10, 11, 12, 13, 14, 15}
    let lb : Fin 33 → ℕ := fun w ↦ if w = 9 ∨ w = 10 ∨ w = 11 ∨ w = 12 then 2 else 1
    calc 14 = ∑ w ∈ S, lb w := by decide
      _ ≤ ∑ w ∈ S,
            if w.1 + 7 < 33 then
              finrank K (LinearMap.range ((liePow7Mat 4 8 w.1).map φ).mulVecLin)
            else 0 := by
          refine Finset.sum_le_sum fun w hw ↦ ?_
          simp only [S, Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · rw [ite_eq_left (by decide)]; dsimp only [lb]; rw [ite_eq_right (by decide)]
            exact finrank_range_mulVecLin_ge_one (liePow7Mat 4 8 6) ⟨0, by decide⟩ ⟨0, by decide⟩
              (by decide)
          · rw [ite_eq_left (by decide)]; dsimp only [lb]; rw [ite_eq_right (by decide)]
            exact finrank_range_mulVecLin_ge_one (liePow7Mat 4 8 7) ⟨0, by decide⟩ ⟨0, by decide⟩
              (by decide)
          · rw [ite_eq_left (by decide)]; dsimp only [lb]; rw [ite_eq_right (by decide)]
            exact finrank_range_mulVecLin_ge_one (liePow7Mat 4 8 8) ⟨0, by decide⟩ ⟨0, by decide⟩
              (by decide)
          · rw [ite_eq_left (by decide)]; dsimp only [lb]; rw [ite_eq_left (by decide)]
            exact finrank_range_mulVecLin_ge_of_rightInv (liePow7Mat 4 8 9)
              (![0, 1] : Fin 2 → Fin 3) (![0, 2] : Fin 2 → Fin 7)
              (!![0, 1; 1, 2] : Matrix (Fin 2) (Fin 2) (ZMod 3)) (by decide)
          · rw [ite_eq_left (by decide)]; dsimp only [lb]; rw [ite_eq_left (by decide)]
            exact finrank_range_mulVecLin_ge_of_rightInv (liePow7Mat 4 8 10)
              (![0, 2] : Fin 2 → Fin 5) (![0, 3] : Fin 2 → Fin 5)
              (!![2, 0; 1, 2] : Matrix (Fin 2) (Fin 2) (ZMod 3)) (by decide)
          · rw [ite_eq_left (by decide)]; dsimp only [lb]; rw [ite_eq_left (by decide)]
            exact finrank_range_mulVecLin_ge_of_rightInv (liePow7Mat 4 8 11)
              (![0, 3] : Fin 2 → Fin 5) (![0, 2] : Fin 2 → Fin 5)
              (!![2, 1; 0, 2] : Matrix (Fin 2) (Fin 2) (ZMod 3)) (by decide)
          · rw [ite_eq_left (by decide)]; dsimp only [lb]; rw [ite_eq_left (by decide)]
            exact finrank_range_mulVecLin_ge_of_rightInv (liePow7Mat 4 8 12)
              (![0, 1] : Fin 2 → Fin 7) (![0, 1] : Fin 2 → Fin 3)
              (!![0, 1; 1, 2] : Matrix (Fin 2) (Fin 2) (ZMod 3)) (by decide)
          · rw [ite_eq_left (by decide)]; dsimp only [lb]; rw [ite_eq_right (by decide)]
            exact finrank_range_mulVecLin_ge_one (liePow7Mat 4 8 13) ⟨0, by decide⟩ ⟨0, by decide⟩
              (by decide)
          · rw [ite_eq_left (by decide)]; dsimp only [lb]; rw [ite_eq_right (by decide)]
            exact finrank_range_mulVecLin_ge_one (liePow7Mat 4 8 14) ⟨0, by decide⟩ ⟨0, by decide⟩
              (by decide)
          · rw [ite_eq_left (by decide)]; dsimp only [lb]; rw [ite_eq_right (by decide)]
            exact finrank_range_mulVecLin_ge_one (liePow7Mat 4 8 15) ⟨0, by decide⟩ ⟨0, by decide⟩
              (by decide)
      _ ≤ _ := Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _

/-- Exact Jordan block counts of `1 + derivationExt r (shift K 8)` in characteristic `3` for
`r = 0, 1, 2, 3, 4`. -/
private lemma blockCount_lie_J8_low [CharP K 3] (c : ℕ) :
    blockCount (1 + derivationExt 0 (shift K 8)) c = (if c = 1 then 1 else 0) ∧
    blockCount (1 + derivationExt 1 (shift K 8)) c = (if c = 8 then 1 else 0) ∧
    blockCount (1 + derivationExt 2 (shift K 8)) c =
      (if c = 1 then 1 else 0) + (if c = 9 then 3 else 0) ∧
    blockCount (1 + derivationExt 3 (shift K 8)) c =
      (if c = 1 then 2 else 0) + (if c = 9 then 6 else 0) ∧
    blockCount (1 + derivationExt 4 (shift K 8)) c =
      (if c = 8 then 2 else 0) + (if c = 9 then 6 else 0) := by
  have hgt : ∀ r, ∀ j, 9 ≤ j → rankSeq (1 + derivationExt r (shift K 8)) j = 0 := fun r j hj ↦ by
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hj
    rw [rankSeq, add_sub_cancel_left, pow_add, derivationExt_shift8_pow_nine r, zero_mul,
      LinearMap.range_zero, finrank_bot]
  have hbc_ge10 : ∀ r, 10 ≤ c → blockCount (1 + derivationExt r (shift K 8)) c = 0 :=
    fun r hc ↦ by
      simp [blockCount, hgt r (c - 1) (by omega), hgt r c (by omega), hgt r (c + 1) (by omega)]
  have hpow9 : ∀ r, ((1 + derivationExt r (shift K 8)) - 1) ^ 9 = 0 := fun r ↦ by
    rw [add_sub_cancel_left]; exact derivationExt_shift8_pow_nine r
  have hsum9 : ∀ r,
      finrank K (⋀[K]^r (Fin 8 → K)) =
        ∑ k ∈ Finset.Icc 1 9, k * blockCount (1 + derivationExt r (shift K 8)) k := fun r ↦ by
    have h := rankSeq_eq_sum_blockCount_of_pow_eq_zero (hpow9 r) 0 (by omega)
    have h0 : rankSeq (1 + derivationExt r (shift K 8)) 0 = finrank K (⋀[K]^r (Fin 8 → K)) := by
      rw [rankSeq, pow_zero, Module.End.one_eq_id, LinearMap.range_id, finrank_top]
    rw [h0] at h
    simpa only [Nat.zero_add, Nat.sub_zero] using h
  have hIcc9 : ∀ f : ℕ → ℕ, ∑ k ∈ Finset.Icc 1 9, k * f k =
      f 1 + 2 * f 2 + 3 * f 3 + 4 * f 4 + 5 * f 5 + 6 * f 6 + 7 * f 7 + 8 * f 8 + 9 * f 9 :=
    fun f ↦ by
      rw [show Finset.Icc 1 9 = {1, 2, 3, 4, 5, 6, 7, 8, 9} by decide]
      simp [add_assoc]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have hD0 : derivationExt 0 (shift K 8) = 0 := by
      apply exteriorPower.linearMap_ext
      apply AlternatingMap.ext
      intro v
      simp [derivationExt_ιMulti]
    rw [hD0, add_zero, blockCount_one, exteriorPower.finrank_eq, Module.finrank_fin_fun]
    simp
  · have h1eq : (1 : Module.End K (⋀[K]^1 (Fin 8 → K))) + derivationExt 1 (shift K 8) =
        extMap 1 (jordanBlock K 8) := by
      apply exteriorPower.linearMap_ext
      apply AlternatingMap.ext
      intro v
      change exteriorPower.ιMulti K 1 v + derivationExt 1 (shift K 8) (exteriorPower.ιMulti K 1 v) =
        extMap 1 (jordanBlock K 8) (exteriorPower.ιMulti K 1 v)
      rw [derivationExt_ιMulti, Fin.sum_univ_one, extMap, exteriorPower.map_apply_ιMulti]
      have h1 : jordanBlock K 8 ∘ v = Function.update v 0 (v 0 + shift K 8 (v 0)) := by
        funext i; fin_cases i; simp [jordanBlock]
      have h2 : v = Function.update v 0 (v 0) := by
        funext i; fin_cases i; simp
      rw [h1, (exteriorPower.ιMulti K 1).map_update_add, ← h2]
    rw [h1eq, blockCount_extMap_one, blockCount_jordanBlock K (by decide : 0 < 8) c]
  · have hdim : finrank K (⋀[K]^2 (Fin 8 → K)) = 28 := by
      rw [exteriorPower.finrank_eq, Module.finrank_fin_fun]; decide
    have h0 := hsum9 2
    rw [hdim, hIcc9] at h0
    have hr8 := rankSeq_lie_2_8_char3 (K := K)
    have h8 := rankSeq_eq_sum_blockCount_of_pow_eq_zero (hpow9 2) 8 (by omega)
    dsimp only [Nat.reduceAdd] at h8
    have hbc9 : 3 ≤ blockCount (1 + derivationExt 2 (shift K 8)) 9 := by
      have : ∑ k ∈ Finset.Icc 9 9, (k - 8) * blockCount (1 + derivationExt 2 (shift K 8)) k =
          blockCount (1 + derivationExt 2 (shift K 8)) 9 := by simp
      omega
    rcases lt_or_ge c 10 with hlt | hge
    · interval_cases c
      · simp [blockCount]
      all_goals simp only [Nat.reduceEqDiff, ↓reduceIte, add_zero, zero_add]; omega
    · rw [hbc_ge10 2 hge]; split_ifs <;> omega
  · have hdim : finrank K (⋀[K]^3 (Fin 8 → K)) = 56 := by
      rw [exteriorPower.finrank_eq, Module.finrank_fin_fun]; decide
    have h0 := hsum9 3
    rw [hdim, hIcc9] at h0
    obtain ⟨hr8, hker⟩ := rankSeq_lie_3_8_char3 (K := K)
    have h8 := rankSeq_eq_sum_blockCount_of_pow_eq_zero (hpow9 3) 8 (by omega)
    dsimp only [Nat.reduceAdd] at h8
    have hbc9 : 6 ≤ blockCount (1 + derivationExt 3 (shift K 8)) 9 := by
      have : ∑ k ∈ Finset.Icc 9 9, (k - 8) * blockCount (1 + derivationExt 3 (shift K 8)) k =
          blockCount (1 + derivationExt 3 (shift K 8)) 9 := by simp
      omega
    have hker_eq : finrank K (LinearMap.ker (derivationExt 3 (shift K 8))) =
        ∑ k ∈ Finset.Icc 1 9, blockCount (1 + derivationExt 3 (shift K 8)) k := by
      have h1 := rankSeq_eq_sum_blockCount_of_pow_eq_zero (hpow9 3) 1 (by omega)
      dsimp only [Nat.reduceAdd] at h1
      have hrn := LinearMap.finrank_range_add_finrank_ker (derivationExt 3 (shift K 8))
      have hr1 : rankSeq (1 + derivationExt 3 (shift K 8)) 1 =
          finrank K (LinearMap.range (derivationExt 3 (shift K 8))) := by
        rw [rankSeq, add_sub_cancel_left, pow_one]
      have hIcc1 : ∑ k ∈ Finset.Icc 1 9, blockCount (1 + derivationExt 3 (shift K 8)) k =
          blockCount (1 + derivationExt 3 (shift K 8)) 1 +
          blockCount (1 + derivationExt 3 (shift K 8)) 2 +
          blockCount (1 + derivationExt 3 (shift K 8)) 3 +
          blockCount (1 + derivationExt 3 (shift K 8)) 4 +
          blockCount (1 + derivationExt 3 (shift K 8)) 5 +
          blockCount (1 + derivationExt 3 (shift K 8)) 6 +
          blockCount (1 + derivationExt 3 (shift K 8)) 7 +
          blockCount (1 + derivationExt 3 (shift K 8)) 8 +
          blockCount (1 + derivationExt 3 (shift K 8)) 9 := by
        rw [show Finset.Icc 1 9 = {1, 2, 3, 4, 5, 6, 7, 8, 9} by decide]; simp [add_assoc]
      have hIcc2 : ∑ k ∈ Finset.Icc 2 9, (k - 1) * blockCount (1 + derivationExt 3 (shift K 8)) k =
          blockCount (1 + derivationExt 3 (shift K 8)) 2 +
          2 * blockCount (1 + derivationExt 3 (shift K 8)) 3 +
          3 * blockCount (1 + derivationExt 3 (shift K 8)) 4 +
          4 * blockCount (1 + derivationExt 3 (shift K 8)) 5 +
          5 * blockCount (1 + derivationExt 3 (shift K 8)) 6 +
          6 * blockCount (1 + derivationExt 3 (shift K 8)) 7 +
          7 * blockCount (1 + derivationExt 3 (shift K 8)) 8 +
          8 * blockCount (1 + derivationExt 3 (shift K 8)) 9 := by
        rw [show Finset.Icc 2 9 = {2, 3, 4, 5, 6, 7, 8, 9} by decide]; simp [add_assoc]
      omega
    have hIcc1 : ∑ k ∈ Finset.Icc 1 9, blockCount (1 + derivationExt 3 (shift K 8)) k =
        blockCount (1 + derivationExt 3 (shift K 8)) 1 +
        blockCount (1 + derivationExt 3 (shift K 8)) 2 +
        blockCount (1 + derivationExt 3 (shift K 8)) 3 +
        blockCount (1 + derivationExt 3 (shift K 8)) 4 +
        blockCount (1 + derivationExt 3 (shift K 8)) 5 +
        blockCount (1 + derivationExt 3 (shift K 8)) 6 +
        blockCount (1 + derivationExt 3 (shift K 8)) 7 +
        blockCount (1 + derivationExt 3 (shift K 8)) 8 +
        blockCount (1 + derivationExt 3 (shift K 8)) 9 := by
      rw [show Finset.Icc 1 9 = {1, 2, 3, 4, 5, 6, 7, 8, 9} by decide]; simp [add_assoc]
    rcases lt_or_ge c 10 with hlt | hge
    · interval_cases c
      · simp [blockCount]
      all_goals simp only [Nat.reduceEqDiff, ↓reduceIte, add_zero, zero_add]; omega
    · rw [hbc_ge10 3 hge]; split_ifs <;> omega
  · have hdim : finrank K (⋀[K]^4 (Fin 8 → K)) = 70 := by
      rw [exteriorPower.finrank_eq, Module.finrank_fin_fun]; decide
    have h0 := hsum9 4
    rw [hdim, hIcc9] at h0
    obtain ⟨hr8, hr7⟩ := rankSeq_lie_4_8_char3 (K := K)
    have h8 := rankSeq_eq_sum_blockCount_of_pow_eq_zero (hpow9 4) 8 (by omega)
    have h7 := rankSeq_eq_sum_blockCount_of_pow_eq_zero (hpow9 4) 7 (by omega)
    dsimp only [Nat.reduceAdd] at h8 h7
    have hbc9 : blockCount (1 + derivationExt 4 (shift K 8)) 9 = 6 := by
      have : ∑ k ∈ Finset.Icc 9 9, (k - 8) * blockCount (1 + derivationExt 4 (shift K 8)) k =
          blockCount (1 + derivationExt 4 (shift K 8)) 9 := by simp
      omega
    have hbc8 : 2 ≤ blockCount (1 + derivationExt 4 (shift K 8)) 8 := by
      have : ∑ k ∈ Finset.Icc 8 9, (k - 7) * blockCount (1 + derivationExt 4 (shift K 8)) k =
          blockCount (1 + derivationExt 4 (shift K 8)) 8 +
          2 * blockCount (1 + derivationExt 4 (shift K 8)) 9 := by
        rw [show Finset.Icc 8 9 = {8, 9} by decide, Finset.sum_pair (by decide)]; simp
      omega
    rcases lt_or_ge c 10 with hlt | hge
    · interval_cases c
      · simp [blockCount]
      all_goals simp only [Nat.reduceEqDiff, ↓reduceIte, add_zero, zero_add]; omega
    · rw [hbc_ge10 4 hge]; split_ifs <;> omega

/-- **Barrier B-A (`S⁺ ≅ S⁻` half, type `(8, 8)` in char `3`)**
(`papers/oddp-parity-note/oddp-parity-note.md` §7, `a392de0`;
`results/half-spin-oddp-tx-referee.md` §5, `87c68b4`):

Over any field `K` of characteristic `3`, under the primitive Lie-algebra action
`1 + derivationExt r (shift K 8)` on `J_8`:
1. `Λ^ev(J_8)` and `Λ^odd(J_8)` have identical Jordan block counts
   `4 J_1 ⊕ 2 J_8 ⊕ 12 J_9`, and
2. there is an explicit `K[D]`-module isomorphism `ExtEven K (Fin 8 → K) ≃ₗ[K] ExtOdd K (Fin 8 → K)`
   intertwining `oneAddDerivationExtEven K 8` and `oneAddDerivationExtOdd K 8`.

In contrast, under the group-like action `extEven (jordanBlock K 8)` vs `extOdd (jordanBlock K 8)`,
half-spin separation holds (`J_8 = J_{3^2 - 1}`). Thus no proof of half-spin separation `(S)` can
transfer verbatim to the primitive Hopf algebra `K[D]/(D^q)`. -/
theorem barrier_BA_lie_halfSpin_equal_J8_char3 [CharP K 3] :
    (∀ c, blockCount (oneAddDerivationExtEven K 8) c =
      blockCount (oneAddDerivationExtOdd K 8) c) ∧
    (∀ c, blockCount (oneAddDerivationExtEven K 8) c =
      (if c = 1 then 4 else 0) + (if c = 8 then 2 else 0) + (if c = 9 then 12 else 0)) ∧
    ∃ e : ExtEven K (Fin 8 → K) ≃ₗ[K] ExtOdd K (Fin 8 → K),
      ∀ x, e (oneAddDerivationExtEven K 8 x) = oneAddDerivationExtOdd K 8 (e x) := by
  have hev : ∀ c, blockCount (oneAddDerivationExtEven K 8) c =
      (if c = 1 then 4 else 0) + (if c = 8 then 2 else 0) + (if c = 9 then 12 else 0) := by
    intro c
    rw [oneAddDerivationExtEven, blockCount_piMap]
    have hsum : ∑ r : {r : Fin (finrank K (Fin 8 → K) + 1) // Even r.1},
        blockCount (1 + derivationExt r.1.1 (shift K 8)) c =
        ∑ r ∈ ({0, 2, 4, 6, 8} : Finset ℕ),
          blockCount (1 + derivationExt r (shift K 8)) c := by
      refine Finset.sum_bij (fun r _ ↦ r.1.1) ?_ ?_ ?_ (fun _ _ ↦ rfl)
      · intro ⟨⟨v, hv⟩, he⟩ _
        have hv' : v < 9 := by
          have hdim : finrank K (Fin 8 → K) = 8 := Module.finrank_fin_fun K
          rw [hdim] at hv
          exact hv
        rcases he with ⟨k, hk⟩
        dsimp at hk
        simp only [Finset.mem_insert, Finset.mem_singleton]
        omega
      · intro r₁ _ r₂ _ h; exact Subtype.ext (Fin.ext h)
      · intro r hr
        simp only [Finset.mem_insert, Finset.mem_singleton] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl
        · exact ⟨⟨⟨0, by rw [Module.finrank_fin_fun]; omega⟩, ⟨0, rfl⟩⟩, Finset.mem_univ _, rfl⟩
        · exact ⟨⟨⟨2, by rw [Module.finrank_fin_fun]; omega⟩, ⟨1, rfl⟩⟩, Finset.mem_univ _, rfl⟩
        · exact ⟨⟨⟨4, by rw [Module.finrank_fin_fun]; omega⟩, ⟨2, rfl⟩⟩, Finset.mem_univ _, rfl⟩
        · exact ⟨⟨⟨6, by rw [Module.finrank_fin_fun]; omega⟩, ⟨3, rfl⟩⟩, Finset.mem_univ _, rfl⟩
        · exact ⟨⟨⟨8, by rw [Module.finrank_fin_fun]; omega⟩, ⟨4, rfl⟩⟩, Finset.mem_univ _, rfl⟩
    rw [hsum]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, OfNat.zero_ne_ofNat,
      Nat.reduceEqDiff, or_self, not_false_eq_true, Finset.sum_singleton]
    have h6 : blockCount (1 + derivationExt 6 (shift K 8)) c =
        blockCount (1 + derivationExt 2 (shift K 8)) c :=
      blockCount_one_add_derivationExt_sub (d := 8) (r := 6) (by omega) c
    have h8 : blockCount (1 + derivationExt 8 (shift K 8)) c =
        blockCount (1 + derivationExt 0 (shift K 8)) c :=
      blockCount_one_add_derivationExt_sub (d := 8) (r := 8) (by omega) c
    rw [h6, h8]
    obtain ⟨b0, _, b2, _, b4⟩ := blockCount_lie_J8_low (K := K) c
    rw [b0, b2, b4]
    split_ifs <;> omega
  have hodd : ∀ c, blockCount (oneAddDerivationExtOdd K 8) c =
      (if c = 1 then 4 else 0) + (if c = 8 then 2 else 0) + (if c = 9 then 12 else 0) := by
    intro c
    rw [oneAddDerivationExtOdd, blockCount_piMap]
    have hsum : ∑ r : {r : Fin (finrank K (Fin 8 → K) + 1) // Odd r.1},
        blockCount (1 + derivationExt r.1.1 (shift K 8)) c =
        ∑ r ∈ ({1, 3, 5, 7} : Finset ℕ),
          blockCount (1 + derivationExt r (shift K 8)) c := by
      refine Finset.sum_bij (fun r _ ↦ r.1.1) ?_ ?_ ?_ (fun _ _ ↦ rfl)
      · intro ⟨⟨v, hv⟩, ho⟩ _
        have hv' : v < 9 := by
          have hdim : finrank K (Fin 8 → K) = 8 := Module.finrank_fin_fun K
          rw [hdim] at hv
          exact hv
        rcases ho with ⟨k, hk⟩
        dsimp at hk
        simp only [Finset.mem_insert, Finset.mem_singleton]
        omega
      · intro r₁ _ r₂ _ h; exact Subtype.ext (Fin.ext h)
      · intro r hr
        simp only [Finset.mem_insert, Finset.mem_singleton] at hr
        rcases hr with rfl | rfl | rfl | rfl
        · exact ⟨⟨⟨1, by rw [Module.finrank_fin_fun]; omega⟩, ⟨0, rfl⟩⟩, Finset.mem_univ _, rfl⟩
        · exact ⟨⟨⟨3, by rw [Module.finrank_fin_fun]; omega⟩, ⟨1, rfl⟩⟩, Finset.mem_univ _, rfl⟩
        · exact ⟨⟨⟨5, by rw [Module.finrank_fin_fun]; omega⟩, ⟨2, rfl⟩⟩, Finset.mem_univ _, rfl⟩
        · exact ⟨⟨⟨7, by rw [Module.finrank_fin_fun]; omega⟩, ⟨3, rfl⟩⟩, Finset.mem_univ _, rfl⟩
    rw [hsum]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Nat.reduceEqDiff,
      or_self, not_false_eq_true, Finset.sum_singleton]
    have h5 : blockCount (1 + derivationExt 5 (shift K 8)) c =
        blockCount (1 + derivationExt 3 (shift K 8)) c :=
      blockCount_one_add_derivationExt_sub (d := 8) (r := 5) (by omega) c
    have h7 : blockCount (1 + derivationExt 7 (shift K 8)) c =
        blockCount (1 + derivationExt 1 (shift K 8)) c :=
      blockCount_one_add_derivationExt_sub (d := 8) (r := 7) (by omega) c
    rw [h5, h7]
    obtain ⟨_, b1, _, b3, _⟩ := blockCount_lie_J8_low (K := K) c
    rw [b1, b3]
    split_ifs <;> omega
  have heq : ∀ c, blockCount (oneAddDerivationExtEven K 8) c =
      blockCount (oneAddDerivationExtOdd K 8) c := fun c ↦ by rw [hev c, hodd c]
  have hunip_ev : IsUnipotent (oneAddDerivationExtEven K 8) := by
    refine ⟨9, ?_⟩
    have hpow : ∀ k, (oneAddDerivationExtEven K 8 - 1) ^ k =
        LinearMap.piMap fun r : {r : Fin (finrank K (Fin 8 → K) + 1) // Even r.1} ↦
          (derivationExt r.1.1 (shift K 8)) ^ k := by
      intro k
      induction k with
      | zero => refine LinearMap.ext fun x ↦ funext fun r ↦ ?_; simp
      | succ k ih =>
        rw [pow_succ, ih]
        refine LinearMap.ext fun x ↦ funext fun r ↦ ?_
        simp [oneAddDerivationExtEven, pow_succ, Module.End.mul_apply]
    rw [hpow 9]
    refine LinearMap.ext fun x ↦ funext fun r ↦ ?_
    simp [derivationExt_shift8_pow_nine r.1.1]
  have hunip_odd : IsUnipotent (oneAddDerivationExtOdd K 8) := by
    refine ⟨9, ?_⟩
    have hpow : ∀ k, (oneAddDerivationExtOdd K 8 - 1) ^ k =
        LinearMap.piMap fun r : {r : Fin (finrank K (Fin 8 → K) + 1) // Odd r.1} ↦
          (derivationExt r.1.1 (shift K 8)) ^ k := by
      intro k
      induction k with
      | zero => refine LinearMap.ext fun x ↦ funext fun r ↦ ?_; simp
      | succ k ih =>
        rw [pow_succ, ih]
        refine LinearMap.ext fun x ↦ funext fun r ↦ ?_
        simp [oneAddDerivationExtOdd, pow_succ, Module.End.mul_apply]
    rw [hpow 9]
    refine LinearMap.ext fun x ↦ funext fun r ↦ ?_
    simp [derivationExt_shift8_pow_nine r.1.1]
  exact ⟨heq, hev, exists_linearEquiv_of_blockCount_eq hunip_ev hunip_odd heq⟩

end BarrierBA

end OddPBarrier
