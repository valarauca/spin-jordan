module

public import OddPBarrier.Restriction

set_option linter.style.header false

/-!
# Barrier B-A (Lie-Algebra / Primitive-Hopf Filter) and Gysin Offset Arithmetic

Formalizes two verified obstructions from the odd-characteristic half-spin investigation:

1. **Graded `c_1`-string offset parity** (`results/half-spin-oddp-lefschetz-note.md` §2, `55b3c39`;
   verified in `results/proof-barrier-investigation-check.md` §4, uncommitted at `fbd0a2b`):
   * **`graded_block_offset_parity`**: for a graded `c_1`-string of length `m` starting at weight
     `w` inside `Λ^a(J_d)`, its offset `o = 2w + m - 1 - a(d - 1)` satisfies
     `o ≡ m - (a(d - 1) + 1) (mod 2)`. When `d` is even, centered strings (`o = 0`) necessarily
     satisfy the target parity `m ≡ a + 1 (mod 2)`, while wrong-parity strings have odd offset.

2. **Gysin offset arithmetic** (`results/proof-barrier-investigation.md` Row 5, verified in
   `results/proof-barrier-investigation-check.md` C10, uncommitted at `fbd0a2b`):
   * **`gysin_offset_arithmetic`**: in the Gysin exact sequence
     `0 → Λ^p(J_{d - 1})[+p] → Λ^p(J_d) → Λ^(p - 1)(J_{d - 1})[+(p - 1)] → 0`,
     centered blocks of the sub `Λ^p(J_{d - 1})` sit at offset `+p` and centered blocks of the
     quotient `Λ^(p - 1)(J_{d - 1})` sit at offset `p - d`. At `(p, d) = (5, 12)` and `(3, 14)`,
     the quotient offsets `-7` and `-11` are not divisible by `p`, showing the split sequence
     violates Conjecture A and naive split-Gysin induction fails.
   * Note: only Row 5's verified offset arithmetic is formalized here; Rows 1, 3, 4, and 6 of
     `results/proof-barrier-investigation.md` were refuted or marked unsupported in
     `results/proof-barrier-investigation-check.md` (C1–C14) and are intentionally excluded.

3. **Barrier B-A (Lie-algebra / primitive-Hopf filter)**
   (`papers/oddp-parity-note/oddp-parity-note.md` §7, `a392de0`;
   `results/half-spin-oddp-tx-referee.md` §5, `87c68b4`):
   * **`barrier_BA_lie_fails_char3`**: over any field `K` of characteristic `3`, on `Λ^3(K^6)`:
     - the Lie derivation `D = derivationExt 3 (shift K 6)` satisfies `D ^ 7 = 0` and
       `D ^ 6 (e_0 ∧ e_4 ∧ e_5) = 2 • (e_0 ∧ e_1 ∧ e_2) ≠ 0`, hence `1 ≤ blockCount (1 + D) 7`
       and `¬ HasParity 3 (1 + D) 0` (wrong-parity odd block `J_7` in odd degree `3` for even
       `d = 6`);
     - meanwhile, the group-like action `U = extMap 3 (jordanBlock K 6)` satisfies
       `(U - 1) ^ 7 (e_3 ∧ e_4 ∧ e_5) = 2 • (e_0 ∧ e_1 ∧ e_2) ≠ 0`, so `1 ≤ rankSeq U 7 ≠ 0 =
       rankSeq (1 + D) 7` and `∃ c, blockCount U c ≠ blockCount (1 + D) c`.
     Thus any proof of the parity law `P(d)` that transfers verbatim to the primitive Hopf algebra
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
verified in `results/proof-barrier-investigation-check.md` §4, uncommitted at `fbd0a2b`):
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

/-- **Gysin offset arithmetic** (`results/proof-barrier-investigation.md` Row 5, verified in
`results/proof-barrier-investigation-check.md` C10, uncommitted at `fbd0a2b`):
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

/-- **Barrier B-A (Lie-algebra / primitive-Hopf filter)**
(`papers/oddp-parity-note/oddp-parity-note.md` §7, `a392de0`;
`results/half-spin-oddp-tx-referee.md` §5, `87c68b4`):

Over any field `K` of characteristic `3`, on `Λ^3(K^6)` for the even Jordan block `J_6`:
1. The Lie derivation `D = derivationExt 3 (shift K 6)` satisfies `D ^ 7 = 0` and
   `1 ≤ blockCount (1 + D) 7`, violating the parity law `P(6)` in odd degree `3`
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
    1 ≤ blockCount (1 + D) 7 ∧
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
  -- `D^6 (b 0 ∧ b 4 ∧ b 5) = 2 • (b 0 ∧ b 1 ∧ b 2) ≠ 0`
  have h2ne : (2 : K) ≠ 0 := by
    intro h0
    have hdvd : 3 ∣ 2 := (CharP.cast_eq_zero_iff K 3 2).mp (by simpa using h0)
    exact absurd hdvd (by decide)
  have hD6_ne : (D ^ 6) (w3 (b 0) (b 4) (b 5)) ≠ 0 := by
    rw [derivationExt_pow_six_w3, h30, h34, h35, w3_zero_left, w3_zero_left, zero_add, zero_add]
    exact smul_ne_zero h2ne w3_e012_ne_zero
  have hrank7_D : rankSeq (1 + D) 7 = 0 := by
    rw [rankSeq, add_sub_cancel_left, hD7, LinearMap.range_zero, finrank_bot]
  have hrank8_D : rankSeq (1 + D) 8 = 0 := by
    rw [rankSeq, add_sub_cancel_left, show (8 : ℕ) = 7 + 1 by rfl, pow_add, hD7, zero_mul,
      LinearMap.range_zero, finrank_bot]
  have hrank6_D : 1 ≤ rankSeq (1 + D) 6 := by
    rw [rankSeq, add_sub_cancel_left]
    have : Nontrivial (LinearMap.range (D ^ 6)) :=
      ⟨⟨⟨_, ⟨w3 (b 0) (b 4) (b 5), rfl⟩⟩, 0, fun h ↦ hD6_ne (congrArg Subtype.val h)⟩⟩
    exact Module.finrank_pos (R := K) (M := LinearMap.range (D ^ 6))
  have hbc7_D : 1 ≤ blockCount (1 + D) 7 := by
    rw [blockCount, show 7 - 1 = 6 by rfl, hrank7_D, hrank8_D]
    omega
  have hnot_par : ¬ HasParity 3 (1 + D) 0 := by
    intro hpar
    have h7 := hpar 7 (by decide) (by omega)
    exact absurd h7 (by decide)
  -- Group action: `((U - 1) ^ 7) (b 3 ∧ b 4 ∧ b 5) = 2 • (b 0 ∧ b 1 ∧ b 2) ≠ 0`
  let V : Module.End K (⋀[K]^3 (Fin 6 → K)) := U - 1
  have hU7_ne : (V ^ 7) (w3 (b 3) (b 4) (b 5)) ≠ 0 := by
    have hU3 : V ^ 3 = extMap 3 (jordanBlock K 6 ^ 3) - 1 := by
      have h := sub_one_pow_prime_pow 3 (e := 1) U
      rw [pow_one, ← extMap_pow] at h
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
  exact ⟨hD7, hrank7_D, hbc7_D, hnot_par, hrank7_U, hbc_ne⟩

end BarrierBA

end OddPBarrier
