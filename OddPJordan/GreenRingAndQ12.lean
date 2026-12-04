module

public import OddPJordan.Theorem3And67
public import OddPBarrier.Restriction
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Analysis.InnerProductSpace.PiL2

set_option linter.style.header false

/-!
# Benson–Carlson `n_1(J_m ⊗ J_n)`, Fusion Ring `Gr(𝒞̄)` Spectral Decomposition, Q12, and `§7.2`

Formalizes the reviewed/proved results from `results/half-spin-oddp-solve.md` (`f21407e`) and
`results/half-spin-oddp-n1-contra.md` (`632c10a`):
1. **Benson–Carlson `n_1` formula (`solve.md` Lemma 6.1(c), `n1_tensor_jordanBlock_iff`)**:
   over any field `K` of prime characteristic `p`,
   `blockCount (TensorProduct.map (jordanBlock K m) (jordanBlock K n)) 1 =`
   `if m = n ∧ ¬ p ∣ m then 1 else 0`.
2. **Real fusion-ring spectral theorem (`n1-contra.md` §6.2 Prop. 6.2, `n1_contra_prop62`)**:
   the semisimplified Green ring `Gr(𝒞̄) ⊗ ℝ` at level `N` (basis `u_m` for `1 ≤ m ≤ p^N`, `p ∤ m`)
   carries the positive-definite symmetric trace `τ(x) = x(1)` satisfying `τ(u_m * u_n) = δ_{m,n}`
   and `τ((xy)z) = τ(y(xz))`, splits as `Gr(𝒞̄) ⊗ ℝ ≃ₐ[ℝ] ℝ^(p^(N-1)(p-1))` via real characters
   `χ_i`, satisfies `τ(x) = ∑ w_i χ_i(x)` with `w_i > 0`, and every `ℂ`-character is real-valued.
3. **Q12 level-`N` equivalence (`n1-contra.md` §6.3 Cor. 6.3, `n1_contra_cor63`)**:
   for odd prime `p` and `N ≥ 1`, `∏_{d even ≤ p^N} δ(d) ≠ 0` in `Gr(𝒞̄)` iff `S⁺ ≇ S⁻` for every
   all-even Lagrangian `L` at level `N`.
4. **`J_1`-algebra corollaries (`n1-contra.md` §7.2)**:
   - `n1_contra_sec72_hereditary`:
     `n_1(Λ^odd(L₁ ⊕ L₂)) = 0 → n_1(Λ^odd L₁) = 0 ∧ n_1(Λ^odd L₂) = 0`.
   - `n1_contra_sec72_mid_even`: if `dim L = 2m` with `m` odd (`dim L ≡ 2 mod 4`), then
     `Even (n_1(Λ^m L))` via the nondegenerate alternating pairing on `Ā^m(L)`.
-/

@[expose] public section

open Module OddPBarrier SpinJordan
open scoped TensorProduct Matrix

namespace OddPJordan

/-! ### 1. Benson–Carlson `n_1(J_m ⊗ J_n)` (`solve.md` Lemma 6.1(c)) -/

section BensonCarlsonN1

variable {K : Type*} [Field K]

/-- Helper: `(shiftOp K m) ^ t = 0` whenever `m ≤ t`. -/
private lemma shift_pow_ge_zero (m t : ℕ) (h : m ≤ t) : shift K m ^ t = 0 := by
  apply LinearMap.ext; intro v; funext i
  rw [shift_pow_apply]
  simp [not_lt.mpr (by omega : m ≤ i.1 + t)]

/-- Explicit matrix of `jordanBlock K m`: `1` on the diagonal and superdiagonal, `0` elsewhere. -/
private def jordanMat (K : Type*) [Field K] (m : ℕ) : Matrix (Fin m) (Fin m) K :=
  Matrix.of fun i j ↦ (if i = j then 1 else 0) + (if j.1 = i.1 + 1 then 1 else 0)

/-- Explicit inverse of `jordanMat K m`: upper-triangular alternating powers `(-1)^(j - i)`. -/
private def jordanInvMat (K : Type*) [Field K] (m : ℕ) : Matrix (Fin m) (Fin m) K :=
  Matrix.of fun i j ↦ if i.1 ≤ j.1 then (-1 : K) ^ (j.1 - i.1) else 0

private lemma jordanMat_mulVec (m : ℕ) (v : Fin m → K) :
    (jordanMat K m).mulVec v = jordanBlock K m v := by
  funext i
  simp only [Matrix.mulVec, dotProduct, jordanMat, Matrix.of_apply, add_mul, Finset.sum_add_distrib]
  have h1 : ∑ j : Fin m, (if i = j then (1 : K) else 0) * v j = v i := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj; simp [hj.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  have h2 : ∑ j : Fin m, (if j.1 = i.1 + 1 then (1 : K) else 0) * v j =
      if h : i.1 + 1 < m then v ⟨i.1 + 1, h⟩ else 0 := by
    by_cases h : i.1 + 1 < m
    · simp only [h, ↓reduceDIte]
      rw [Finset.sum_eq_single (⟨i.1 + 1, h⟩ : Fin m)]
      · simp
      · intro j _ hj
        have hne : j.1 ≠ i.1 + 1 := fun hEq ↦ hj (Fin.ext hEq)
        simp [hne]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · simp only [h, ↓reduceDIte]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hne : j.1 ≠ i.1 + 1 := fun hEq ↦ h (hEq ▸ j.2)
      simp [hne]
  rw [h1, h2]
  simp only [jordanBlock, LinearMap.add_apply, Module.End.one_apply, Pi.add_apply]
  congr 1
  simpa using (shift_pow_apply K m 1 v i).symm

private lemma jordanMat_mul_jordanInvMat (m : ℕ) :
    jordanMat K m * jordanInvMat K m = 1 := by
  ext i k
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [jordanMat, jordanInvMat, Matrix.of_apply, add_mul, Finset.sum_add_distrib]
  have h1 : ∑ j : Fin m,
      (if i = j then (1 : K) else 0) * (if j.1 ≤ k.1 then (-1 : K) ^ (k.1 - j.1) else 0) =
      if i.1 ≤ k.1 then (-1 : K) ^ (k.1 - i.1) else 0 := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj; simp [hj.symm]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  have h2 : ∑ j : Fin m,
      (if j.1 = i.1 + 1 then (1 : K) else 0) * (if j.1 ≤ k.1 then (-1 : K) ^ (k.1 - j.1) else 0) =
      if i.1 + 1 ≤ k.1 then (-1 : K) ^ (k.1 - (i.1 + 1)) else 0 := by
    by_cases hlt : i.1 + 1 < m
    · rw [Finset.sum_eq_single (⟨i.1 + 1, hlt⟩ : Fin m)]
      · simp
      · intro j _ hj
        have hne : j.1 ≠ i.1 + 1 := fun hEq ↦ hj (Fin.ext hEq)
        simp [hne]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · have hnot : ¬ i.1 + 1 ≤ k.1 := by omega
      simp only [hnot, ↓reduceIte]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hne : j.1 ≠ i.1 + 1 := fun hEq ↦ hlt (hEq ▸ j.2)
      simp [hne]
  rw [h1, h2]
  by_cases hik : i = k
  · subst hik
    have hnot : ¬ i.1 + 1 ≤ i.1 := by omega
    simp [hnot]
  · simp only [hik, ↓reduceIte]
    by_cases hle : i.1 ≤ k.1
    · have hle1 : i.1 + 1 ≤ k.1 := by
        have hne : i.1 ≠ k.1 := fun hEq ↦ hik (Fin.ext hEq)
        omega
      simp only [hle, hle1, ↓reduceIte]
      have hsub : k.1 - i.1 = (k.1 - (i.1 + 1)) + 1 := by omega
      rw [hsub, pow_succ]
      ring
    · have hnot1 : ¬ i.1 + 1 ≤ k.1 := by omega
      simp [hle, hnot1]

private lemma jordanInvMat_mul_jordanMat (m : ℕ) :
    jordanInvMat K m * jordanMat K m = 1 := by
  ext i k
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [jordanMat, jordanInvMat, Matrix.of_apply, mul_add, Finset.sum_add_distrib]
  have h1 : ∑ j : Fin m,
      (if i.1 ≤ j.1 then (-1 : K) ^ (j.1 - i.1) else 0) * (if j = k then (1 : K) else 0) =
      if i.1 ≤ k.1 then (-1 : K) ^ (k.1 - i.1) else 0 := by
    rw [Finset.sum_eq_single k]
    · simp
    · intro j _ hj; simp [hj]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  have h2 : ∑ j : Fin m,
      (if i.1 ≤ j.1 then (-1 : K) ^ (j.1 - i.1) else 0) * (if k.1 = j.1 + 1 then (1 : K) else 0) =
      if i.1 + 1 ≤ k.1 then (-1 : K) ^ (k.1 - 1 - i.1) else 0 := by
    by_cases hk0 : 0 < k.1
    · rw [Finset.sum_eq_single (⟨k.1 - 1, by omega⟩ : Fin m)]
      · have hiff : i.1 ≤ k.1 - 1 ↔ i.1 + 1 ≤ k.1 := by omega
        have hEq : k.1 = k.1 - 1 + 1 := by omega
        simp only [hiff, ← hEq, ↓reduceIte, mul_one]
      · intro j _ hj
        have hne : k.1 ≠ j.1 + 1 := fun hEq ↦ hj (Fin.ext (by dsimp; omega))
        simp [hne]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · have hnot : ¬ i.1 + 1 ≤ k.1 := by omega
      simp only [hnot, ↓reduceIte]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hne : k.1 ≠ j.1 + 1 := by omega
      simp [hne]
  rw [h1, h2]
  by_cases hik : i = k
  · subst hik
    have hnot : ¬ i.1 + 1 ≤ i.1 := by omega
    simp [hnot]
  · simp only [hik, ↓reduceIte]
    by_cases hle : i.1 ≤ k.1
    · have hle1 : i.1 + 1 ≤ k.1 := by
        have hne : i.1 ≠ k.1 := fun hEq ↦ hik (Fin.ext hEq)
        omega
      simp only [hle, hle1, ↓reduceIte]
      have hsub : k.1 - i.1 = (k.1 - 1 - i.1) + 1 := by omega
      rw [hsub, pow_succ]
      ring
    · have hnot1 : ¬ i.1 + 1 ≤ k.1 := by omega
      simp [hle, hnot1]

/-- `(jordanInvMat K m)ᵀ.toLin'` is linearly conjugate to `jordanBlock K m`. -/
private lemma exists_equiv_jordanInvMat_transpose (m : ℕ) :
    ∃ e : (Fin m → K) ≃ₗ[K] (Fin m → K),
      ∀ v, e (jordanBlock K m v) = Matrix.toLin' (jordanInvMat K m)ᵀ (e v) := by
  let fInv : Module.End K (Fin m → K) := Matrix.toLin' (jordanInvMat K m)
  let fTr : Module.End K (Fin m → K) := Matrix.toLin' (jordanInvMat K m)ᵀ
  have hrev_conj : ∃ er : (Fin m → K) ≃ₗ[K] (Fin m → K), ∀ v, er (fInv v) = fTr (er v) := by
    let rev : Fin m ≃ Fin m := Fin.revPerm
    let er : (Fin m → K) ≃ₗ[K] (Fin m → K) :=
      { toFun := fun v i ↦ v (rev i)
        invFun := fun v i ↦ v (rev i)
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        left_inv := fun v ↦ funext fun i ↦ by simp [rev]
        right_inv := fun v ↦ funext fun i ↦ by simp [rev] }
    refine ⟨er, fun v ↦ ?_⟩
    funext i
    change ((jordanInvMat K m).mulVec v) (rev i) =
      ((jordanInvMat K m)ᵀ.mulVec (fun k ↦ v (rev k))) i
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    rw [← Equiv.sum_comp rev]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    congr 1
    simp only [jordanInvMat, Matrix.of_apply, rev, Fin.revPerm_apply, Fin.val_rev]
    have hiff : m - (i.1 + 1) ≤ m - (j.1 + 1) ↔ j.1 ≤ i.1 := by omega
    by_cases hj : j.1 ≤ i.1
    · simp only [hj, hiff.mpr hj, ↓reduceIte]
      congr 1; omega
    · have hj' : ¬ m - (i.1 + 1) ≤ m - (j.1 + 1) := fun h ↦ hj (hiff.mp h)
      simp only [hj, hj', ↓reduceIte]
  have hcomm : jordanInvMat K m * (jordanMat K m - 1) = (jordanMat K m - 1) * jordanInvMat K m := by
    rw [mul_sub, sub_mul, mul_one, one_mul, jordanInvMat_mul_jordanMat, jordanMat_mul_jordanInvMat]
  have hrel : jordanInvMat K m - 1 = (-jordanInvMat K m) * (jordanMat K m - 1) := by
    rw [neg_mul, mul_sub, jordanInvMat_mul_jordanMat, mul_one, neg_sub]
  have hpow_rel : ∀ k : ℕ,
      (jordanInvMat K m - 1) ^ k = (-jordanInvMat K m) ^ k * (jordanMat K m - 1) ^ k := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      have hcomm_neg : (-jordanInvMat K m) * (jordanMat K m - 1) =
          (jordanMat K m - 1) * (-jordanInvMat K m) := by
        rw [neg_mul, mul_neg, hcomm]
      have hcomm_pow : (jordanMat K m - 1) * (-jordanInvMat K m) ^ k =
          (-jordanInvMat K m) ^ k * (jordanMat K m - 1) :=
        Commute.pow_right hcomm_neg.symm k
      calc (jordanInvMat K m - 1) ^ (k + 1)
          = (jordanInvMat K m - 1) * (jordanInvMat K m - 1) ^ k := pow_succ' _ _
        _ = (-jordanInvMat K m) * (jordanMat K m - 1) *
            ((-jordanInvMat K m) ^ k * (jordanMat K m - 1) ^ k) := by rw [ih, hrel]
        _ = (-jordanInvMat K m) * ((jordanMat K m - 1) * (-jordanInvMat K m) ^ k) *
            (jordanMat K m - 1) ^ k := by simp only [mul_assoc]
        _ = (-jordanInvMat K m) * ((-jordanInvMat K m) ^ k * (jordanMat K m - 1)) *
            (jordanMat K m - 1) ^ k := by rw [hcomm_pow]
        _ = ((-jordanInvMat K m) * (-jordanInvMat K m) ^ k) *
            ((jordanMat K m - 1) * (jordanMat K m - 1) ^ k) := by simp only [mul_assoc]
        _ = (-jordanInvMat K m) ^ (k + 1) * (jordanMat K m - 1) ^ (k + 1) := by
            rw [← pow_succ' (-jordanInvMat K m) k, ← pow_succ' (jordanMat K m - 1) k]
  have hJB_mat : Matrix.toLin' (jordanMat K m) = jordanBlock K m :=
    LinearMap.ext (jordanMat_mulVec m)
  have htoLin_pow : ∀ (A : Matrix (Fin m) (Fin m) K) (k : ℕ),
      Matrix.toLin' (A ^ k) = (Matrix.toLin' A) ^ k := fun A k ↦ by
    induction k with
    | zero => simp [Matrix.toLin'_one]; rfl
    | succ k ih => rw [pow_succ', pow_succ', Matrix.toLin'_mul, ih]; rfl
  have hlin_pow : ∀ k : ℕ, (fInv - 1) ^ k =
      Matrix.toLin' ((-jordanInvMat K m) ^ k) * (jordanBlock K m - 1) ^ k := fun k ↦ by
    have h1 : fInv - 1 = Matrix.toLin' (jordanInvMat K m - 1) := by
      dsimp only [fInv]; rw [map_sub, Matrix.toLin'_one]; rfl
    have h2 : jordanBlock K m - 1 = Matrix.toLin' (jordanMat K m - 1) := by
      rw [← hJB_mat, map_sub, Matrix.toLin'_one]; rfl
    rw [h1, h2, ← htoLin_pow, ← htoLin_pow, hpow_rel k, Matrix.toLin'_mul]; rfl
  have hrank : ∀ k : ℕ, rankSeq fInv k = rankSeq (jordanBlock K m) k := fun k ↦ by
    simp only [rankSeq]
    rw [hlin_pow k]
    have hcomm_inv : Commute (-jordanInvMat K m) (-jordanMat K m) := by
      change (-jordanInvMat K m) * (-jordanMat K m) = (-jordanMat K m) * (-jordanInvMat K m)
      rw [neg_mul_neg, neg_mul_neg, jordanInvMat_mul_jordanMat, jordanMat_mul_jordanInvMat]
    let eUnit : (Fin m → K) ≃ₗ[K] (Fin m → K) :=
      LinearEquiv.ofLinearMap
        (Matrix.toLin' ((-jordanInvMat K m) ^ k))
        (Matrix.toLin' ((-jordanMat K m) ^ k))
        (by
          rw [← Matrix.toLin'_mul, ← hcomm_inv.mul_pow]
          have : (-jordanInvMat K m) * (-jordanMat K m) = 1 := by
            rw [neg_mul_neg, jordanInvMat_mul_jordanMat]
          rw [this, one_pow, Matrix.toLin'_one])
        (by
          rw [← Matrix.toLin'_mul, ← hcomm_inv.symm.mul_pow]
          have : (-jordanMat K m) * (-jordanInvMat K m) = 1 := by
            rw [neg_mul_neg, jordanMat_mul_jordanInvMat]
          rw [this, one_pow, Matrix.toLin'_one])
    change finrank K (LinearMap.range (eUnit.toLinearMap.comp ((jordanBlock K m - 1) ^ k))) = _
    rw [LinearMap.range_comp, LinearEquiv.finrank_map_eq]
  have hbc : ∀ c, blockCount (jordanBlock K m) c = blockCount fInv c := fun c ↦ by
    cases c with
    | zero => simp [blockCount]
    | succ c => simp only [blockCount, hrank]
  have hfInv_unip : IsUnipotent fInv := by
    refine ⟨m, ?_⟩
    rw [hlin_pow m, jordanBlock_sub_one, shift_pow_ge_zero m m le_rfl, mul_zero]
  obtain ⟨e1, he1⟩ :=
    exists_linearEquiv_of_blockCount_eq (isUnipotent_jordanBlock K m) hfInv_unip hbc
  obtain ⟨er, her⟩ := hrev_conj
  exact ⟨e1.trans er, fun v ↦ by simp only [LinearEquiv.trans_apply, he1, her]; rfl⟩

/-- Conjugation operator `A ↦ J_n * A * J_m⁻¹` on `Matrix (Fin n) (Fin m) K`. -/
private def conjMatOp (K : Type*) [Field K] (m n : ℕ) :
    Module.End K (Matrix (Fin n) (Fin m) K) where
  toFun A := jordanMat K n * A * jordanInvMat K m
  map_add' A B := by rw [Matrix.mul_add, Matrix.add_mul]
  map_smul' r A := by simp [Matrix.mul_smul, Matrix.smul_mul]

/-- Adjoint conjugation operator `B ↦ J_m⁻¹ * B * J_n` on `Matrix (Fin m) (Fin n) K`. -/
private def conjMatOpAdj (K : Type*) [Field K] (m n : ℕ) :
    Module.End K (Matrix (Fin m) (Fin n) K) where
  toFun B := jordanInvMat K m * B * jordanMat K n
  map_add' A B := by rw [Matrix.mul_add, Matrix.add_mul]
  map_smul' r A := by simp [Matrix.mul_smul, Matrix.smul_mul]

/-- `TensorProduct.map (jordanBlock K m) (jordanBlock K n)` has the exact same `blockCount` as
`conjMatOp K m n`. -/
private lemma blockCount_tensor_jordanBlock_eq_conjMatOp (m n c : ℕ) :
    blockCount (TensorProduct.map (jordanBlock K m) (jordanBlock K n)) c =
      blockCount (conjMatOp K m n) c := by
  obtain ⟨eM, heM⟩ := exists_equiv_jordanInvMat_transpose (K := K) m
  rw [blockCount_tensor_conj (g := jordanBlock K n) (g' := jordanBlock K n)
    eM (LinearEquiv.refl K _) heM (fun _ ↦ rfl) c]
  let toMat : ((Fin m → K) ⊗[K] (Fin n → K)) →ₗ[K] Matrix (Fin n) (Fin m) K :=
    TensorProduct.lift
      { toFun := fun u ↦
          { toFun := fun v ↦ Matrix.of fun i j ↦ v i * u j
            map_add' := fun v₁ v₂ ↦ by ext i j; simp [add_mul]
            map_smul' := fun r v ↦ by ext i j; simp [mul_assoc] }
        map_add' := fun u₁ u₂ ↦ LinearMap.ext fun v ↦ by ext i j; simp [mul_add]
        map_smul' := fun r u ↦ LinearMap.ext fun v ↦ by ext i j; simp; ring }
  let fromMat : Matrix (Fin n) (Fin m) K →ₗ[K] ((Fin m → K) ⊗[K] (Fin n → K)) :=
    { toFun := fun A ↦ ∑ i : Fin n, ∑ j : Fin m, A i j •
        (Pi.single (M := fun _ : Fin m ↦ K) j (1 : K) ⊗ₜ[K]
          Pi.single (M := fun _ : Fin n ↦ K) i (1 : K))
      map_add' := fun A B ↦ by
        simp only [Matrix.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun r A ↦ by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp [smul_smul] }
  let e : ((Fin m → K) ⊗[K] (Fin n → K)) ≃ₗ[K] Matrix (Fin n) (Fin m) K :=
    LinearEquiv.ofLinearMap toMat fromMat
      (LinearMap.ext fun A ↦ by
        change toMat (fromMat A) = A
        ext i j
        simp only [fromMat, LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_smul, toMat,
          TensorProduct.lift.tmul, Matrix.sum_apply, Matrix.smul_apply, Matrix.of_apply,
          smul_eq_mul]
        rw [Finset.sum_eq_single i]
        · rw [Finset.sum_eq_single j]
          · simp
          · intro j' _ hj'; simp [Pi.single_eq_of_ne hj'.symm]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        · intro i' _ hi'
          refine Finset.sum_eq_zero fun j' _ ↦ ?_
          simp [Pi.single_eq_of_ne hi'.symm]
        · intro hm; exact absurd (Finset.mem_univ _) hm)
      (TensorProduct.ext' fun u v ↦ by
        change fromMat (toMat (u ⊗ₜ[K] v)) = u ⊗ₜ[K] v
        have hu : u = ∑ j : Fin m, u j • Pi.single (M := fun _ : Fin m ↦ K) j (1 : K) := by
          funext j; rw [Finset.sum_apply, Finset.sum_eq_single j]
          · simp
          · intro j' _ hj'; simp [Pi.single_eq_of_ne hj'.symm]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        have hv : v = ∑ i : Fin n, v i • Pi.single (M := fun _ : Fin n ↦ K) i (1 : K) := by
          funext i; rw [Finset.sum_apply, Finset.sum_eq_single i]
          · simp
          · intro i' _ hi'; simp [Pi.single_eq_of_ne hi'.symm]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        change ∑ i : Fin n, ∑ j : Fin m, (v i * u j) •
            (Pi.single (M := fun _ : Fin m ↦ K) j (1 : K) ⊗ₜ[K]
              Pi.single (M := fun _ : Fin n ↦ K) i (1 : K)) = u ⊗ₜ[K] v
        conv_rhs => rw [hu, hv, TensorProduct.sum_tmul]
        simp_rw [TensorProduct.tmul_sum, TensorProduct.smul_tmul, TensorProduct.tmul_smul,
          smul_smul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
        rw [mul_comm])
  have he_tmul : ∀ (u : Fin m → K) (v : Fin n → K),
      e (u ⊗ₜ[K] v) = Matrix.of fun i j ↦ v i * u j := fun _ _ ↦ rfl
  refine blockCount_conj' _ _ e (fun t ↦ ?_) c
  induction t using TensorProduct.inductionOn with
  | tmul u v =>
    rw [TensorProduct.map_tmul, he_tmul, he_tmul]
    ext i j
    change (jordanBlock K n v i) * (Matrix.toLin' (jordanInvMat K m)ᵀ u j) =
      (jordanMat K n * (Matrix.of fun i j ↦ v i * u j) * jordanInvMat K m) i j
    rw [← jordanMat_mulVec n v]
    simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
      Matrix.transpose_apply]
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
  | add x y hx hy => simp [map_add, hx, hy]

/-- Upper-right Toeplitz map `(Fin (min m n) → K) → Matrix (Fin n) (Fin m) K` parameterizing
`Hom_G(J_m, J_n) = ker (conjMatOp K m n - 1)`. -/
private def toepMat (K : Type*) [Field K] (m n : ℕ) :
    (Fin (min m n) → K) →ₗ[K] Matrix (Fin n) (Fin m) K where
  toFun a := Matrix.of fun i j ↦
    if h : i.1 ≤ j.1 ∧ m - n ≤ j.1 - i.1 then a ⟨m - 1 - (j.1 - i.1), by omega⟩ else 0
  map_add' a b := by ext i j; simp only [Matrix.of_apply, Matrix.add_apply]; split_ifs <;> simp
  map_smul' r a := by ext i j; simp only [Matrix.of_apply, Matrix.smul_apply]; split_ifs <;> simp

private lemma mem_ker_conjMatOp_iff (m n : ℕ) (A : Matrix (Fin n) (Fin m) K) :
    A ∈ LinearMap.ker (conjMatOp K m n - 1) ↔
      (jordanMat K n - 1) * A = A * (jordanMat K m - 1) := by
  rw [LinearMap.mem_ker, LinearMap.sub_apply, Module.End.one_apply, sub_eq_zero]
  change jordanMat K n * A * jordanInvMat K m = A ↔ _
  constructor
  · intro h
    have hmul : jordanMat K n * A = A * jordanMat K m := by
      have h1 := congrArg (· * jordanMat K m) h
      simpa [Matrix.mul_assoc, jordanInvMat_mul_jordanMat] using h1
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hmul]
  · intro h
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one] at h
    have hmul : jordanMat K n * A = A * jordanMat K m := by
      have := congrArg (· + A) h; simpa using this
    rw [hmul, Matrix.mul_assoc, jordanMat_mul_jordanInvMat, Matrix.mul_one]

private lemma ker_conjMatOp_eq_range_toepMat (m n : ℕ) :
    LinearMap.ker (conjMatOp K m n - 1) = LinearMap.range (toepMat K m n) := by
  have hshift_left : ∀ (A : Matrix (Fin n) (Fin m) K) (i : Fin n) (j : Fin m),
      (((jordanMat K n - 1 : Matrix (Fin n) (Fin n) K) * A) : Matrix (Fin n) (Fin m) K) i j =
        if h : i.1 + 1 < n then A ⟨i.1 + 1, h⟩ j else 0 := by
    intro A i j
    rw [Matrix.mul_apply]
    have hent : ∀ k : Fin n, (jordanMat K n - 1) i k = if k.1 = i.1 + 1 then 1 else 0 := fun k ↦ by
      simp only [Matrix.sub_apply, jordanMat, Matrix.of_apply, Matrix.one_apply]
      ring
    simp_rw [hent]
    by_cases h : i.1 + 1 < n
    · simp only [h, ↓reduceDIte]
      rw [Finset.sum_eq_single (⟨i.1 + 1, h⟩ : Fin n)]
      · simp
      · intro k _ hk; have : k.1 ≠ i.1 + 1 := fun hEq ↦ hk (Fin.ext hEq); simp [this]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · simp only [h, ↓reduceDIte]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      have : k.1 ≠ i.1 + 1 := fun hEq ↦ h (hEq ▸ k.2); simp [this]
  have hshift_right : ∀ (A : Matrix (Fin n) (Fin m) K) (i : Fin n) (j : Fin m),
      ((A * (jordanMat K m - 1 : Matrix (Fin m) (Fin m) K)) : Matrix (Fin n) (Fin m) K) i j =
        if h : 0 < j.1 then A i ⟨j.1 - 1, by omega⟩ else 0 := by
    intro A i j
    rw [Matrix.mul_apply]
    have hent : ∀ k : Fin m, (jordanMat K m - 1) k j = if j.1 = k.1 + 1 then 1 else 0 := fun k ↦ by
      simp only [Matrix.sub_apply, jordanMat, Matrix.of_apply, Matrix.one_apply]
      ring
    simp_rw [hent]
    by_cases h : 0 < j.1
    · simp only [h, ↓reduceDIte]
      rw [Finset.sum_eq_single (⟨j.1 - 1, by omega⟩ : Fin m)]
      · have hEq : j.1 = j.1 - 1 + 1 := by omega
        simp only [← hEq, ↓reduceIte, mul_one]
      · intro k _ hk; have : j.1 ≠ k.1 + 1 := fun hEq ↦ hk (Fin.ext (by dsimp; omega))
        simp [this]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · simp only [h, ↓reduceDIte]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      have : j.1 ≠ k.1 + 1 := by omega
      simp [this]
  ext A
  rw [mem_ker_conjMatOp_iff, LinearMap.mem_range]
  constructor
  · intro hcomm
    have hent : ∀ (i : Fin n) (j : Fin m),
        (if h : i.1 + 1 < n then A ⟨i.1 + 1, h⟩ j else 0) =
        (if h : 0 < j.1 then A i ⟨j.1 - 1, by omega⟩ else 0) := fun i j ↦ by
      have := congrFun (congrFun hcomm i) j
      rwa [hshift_left, hshift_right] at this
    -- Induction along diagonals: `A (i + t) (j + t) = A i j`.
    have hdiag : ∀ (t : ℕ) (i : Fin n) (j : Fin m) (hi : i.1 + t < n) (hj : j.1 + t < m),
        A ⟨i.1 + t, hi⟩ ⟨j.1 + t, hj⟩ = A i j := fun t ↦ by
      induction t with
      | zero => intro i j _ _; rfl
      | succ t ih =>
        intro i j hi hj
        have hstep := hent ⟨i.1 + t, by omega⟩ ⟨j.1 + t + 1, hj⟩
        have h1 : (⟨i.1 + t, by omega⟩ : Fin n).1 + 1 < n := by dsimp; omega
        have h2 : 0 < (⟨j.1 + t + 1, hj⟩ : Fin m).1 := by dsimp; omega
        simp only [h1, h2, ↓reduceDIte] at hstep
        have hstep' : A ⟨i.1 + (t + 1), hi⟩ ⟨j.1 + (t + 1), hj⟩ =
            A ⟨i.1 + t, by omega⟩ ⟨j.1 + t, by omega⟩ := by
          convert hstep using 2; ext; rfl
        rw [hstep', ih i j (by omega) (by omega)]
    -- Below diagonal (`j < i`): vanish by walking up-left to column `0`.
    have hlow : ∀ (i : Fin n) (j : Fin m), j.1 < i.1 → A i j = 0 := fun i j hji ↦ by
      have h1 := hdiag j.1 ⟨i.1 - j.1, by omega⟩ ⟨0, by omega⟩ (by dsimp; omega) (by dsimp; omega)
      have h2 : A ⟨i.1 - j.1, by omega⟩ ⟨0, by omega⟩ = A i j := by
        convert h1.symm using 2 <;> ext <;> dsimp <;> omega
      rw [← h2]
      have h0 := hent ⟨i.1 - j.1 - 1, by omega⟩ ⟨0, by omega⟩
      have hpos : (⟨i.1 - j.1 - 1, by omega⟩ : Fin n).1 + 1 < n := by dsimp; omega
      have hnot0 : ¬ (0 : ℕ) < (⟨0, by omega⟩ : Fin m).1 := by dsimp; omega
      simp only [hpos, hnot0, ↓reduceDIte] at h0
      convert h0 using 2; ext; dsimp; omega
    -- Too close to diagonal (`j - i < m - n`): vanish by walking down-right to last row `n - 1`.
    have hclose : ∀ (i : Fin n) (j : Fin m), i.1 ≤ j.1 → j.1 - i.1 < m - n → A i j = 0 := by
      intro i j hij hlt
      let t := n - 1 - i.1
      have h1 := hdiag t i j (by dsimp [t]; omega) (by dsimp [t]; omega)
      rw [← h1]
      have h0 := hent ⟨i.1 + t, by dsimp [t]; omega⟩ ⟨j.1 + t + 1, by dsimp [t]; omega⟩
      have hnot : ¬ (⟨i.1 + t, by dsimp [t]; omega⟩ : Fin n).1 + 1 < n := by dsimp [t]; omega
      have hpos : 0 < (⟨j.1 + t + 1, by dsimp [t]; omega⟩ : Fin m).1 := by dsimp [t]; omega
      simp only [hnot, hpos, ↓reduceDIte] at h0
      convert h0.symm using 2; ext; rfl
    refine ⟨fun d ↦ A ⟨0, by have := d.2; omega⟩ ⟨m - 1 - d.1, by have := d.2; omega⟩, ?_⟩
    ext i j
    simp only [toepMat, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply]
    split_ifs with h
    · have h1 := hdiag i.1 ⟨0, by omega⟩ ⟨j.1 - i.1, by omega⟩ (by dsimp; omega) (by dsimp; omega)
      have hEq : A i j = A ⟨0, by omega⟩ ⟨j.1 - i.1, by omega⟩ := by
        convert h1 using 2 <;> ext <;> dsimp <;> omega
      rw [hEq]; congr 1; ext; dsimp; omega
    · by_cases hij : i.1 ≤ j.1
      · exact (hclose i j hij (by omega)).symm
      · exact (hlow i j (by omega)).symm
  · rintro ⟨a, rfl⟩
    ext i j
    rw [hshift_left, hshift_right]
    simp only [toepMat, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply]
    by_cases h1 : i.1 + 1 < n
    · by_cases h2 : 0 < j.1
      · simp only [h1, h2, ↓reduceDIte]
        split_ifs <;> first | (congr 1; ext; dsimp; omega) | rfl | omega
      · simp only [h1, h2, ↓reduceDIte]
        split_ifs <;> first | rfl | omega
    · simp only [h1, ↓reduceDIte]
      by_cases h2 : 0 < j.1
      · simp only [h2, ↓reduceDIte]
        split_ifs <;> first | rfl | omega
      · simp only [h2, ↓reduceDIte]

private lemma toepMat_injective (m n : ℕ) : Function.Injective (toepMat K m n) := by
  rw [injective_iff_map_eq_zero]
  intro a ha
  funext d
  have h0 := congrFun (congrFun ha ⟨0, by have := d.2; omega⟩) ⟨m - 1 - d.1, by have := d.2; omega⟩
  simp only [toepMat, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply] at h0
  have hcond : (⟨0, by have := d.2; omega⟩ : Fin n).1 ≤
      (⟨m - 1 - d.1, by have := d.2; omega⟩ : Fin m).1 ∧
      m - n ≤ (⟨m - 1 - d.1, by have := d.2; omega⟩ : Fin m).1 -
        (⟨0, by have := d.2; omega⟩ : Fin n).1 := by
    dsimp; have := d.2; omega
  rw [dite_eq_left hcond] at h0
  have h0' : a ⟨m - 1 - (m - 1 - d.1 - 0), by have := d.2; omega⟩ = 0 := h0
  convert h0' using 1
  congr 1; ext; dsimp; have := d.2; omega

private lemma finrank_ker_conjMatOp (m n : ℕ) :
    finrank K (LinearMap.ker (conjMatOp K m n - 1)) = min m n := by
  rw [ker_conjMatOp_eq_range_toepMat, LinearMap.finrank_range_of_inj (toepMat_injective m n),
    finrank_fin_fun]

private lemma ker_conjMatOpAdj_eq_range_toepMat (m n : ℕ) :
    LinearMap.ker (conjMatOpAdj K m n - 1) = LinearMap.range (toepMat K n m) := by
  have hEq : LinearMap.ker (conjMatOpAdj K m n - 1) = LinearMap.ker (conjMatOp K n m - 1) := by
    ext B
    rw [mem_ker_conjMatOp_iff, LinearMap.mem_ker, LinearMap.sub_apply, Module.End.one_apply,
      sub_eq_zero]
    change jordanInvMat K m * B * jordanMat K n = B ↔ _
    constructor
    · intro h
      have hmul : jordanMat K m * B = B * jordanMat K n := by
        have h1 := congrArg (jordanMat K m * ·) h
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, jordanMat_mul_jordanInvMat,
          Matrix.one_mul] at h1
        exact h1.symm
      rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hmul]
    · intro h
      rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one] at h
      have hmul : jordanMat K m * B = B * jordanMat K n := by
        have := congrArg (· + B) h; simpa using this
      rw [Matrix.mul_assoc, ← hmul, ← Matrix.mul_assoc, jordanInvMat_mul_jordanMat, Matrix.one_mul]
  rw [hEq, ker_conjMatOp_eq_range_toepMat]

/-- Helper: trace evaluation against `toepMat K n m` is surjective onto `Fin (min n m) → K`. -/
private lemma evalKer_surjective (m n : ℕ) :
    Function.Surjective
      ({ toFun := fun A d ↦ (toepMat K n m (Pi.single d 1) * A).trace
         map_add' := fun A₁ A₂ ↦ funext fun d ↦ by rw [Matrix.mul_add, Matrix.trace_add]; rfl
         map_smul' := fun r A ↦ funext fun d ↦ by
           rw [Matrix.mul_smul, Matrix.trace_smul]; rfl } :
        Matrix (Fin n) (Fin m) K →ₗ[K] (Fin (min n m) → K)) := by
  let evalKer : Matrix (Fin n) (Fin m) K →ₗ[K] (Fin (min n m) → K) :=
    { toFun := fun A d ↦ (toepMat K n m (Pi.single d 1) * A).trace
      map_add' := fun A₁ A₂ ↦ funext fun d ↦ by rw [Matrix.mul_add, Matrix.trace_add]; rfl
      map_smul' := fun r A ↦ funext fun d ↦ by
        rw [Matrix.mul_smul, Matrix.trace_smul]; rfl }
  change Function.Surjective evalKer
  rw [← LinearMap.range_eq_top]
  by_contra hne
  have hlt : finrank K (LinearMap.range evalKer) < finrank K (Fin (min n m) → K) :=
    Submodule.finrank_lt hne
  let W := LinearMap.range evalKer
  obtain ⟨U, hU⟩ := Submodule.exists_isCompl W
  have hU_pos : 0 < finrank K U := by
    have hadd := Submodule.finrank_add_eq_of_isCompl hU
    change finrank K W < finrank K (Fin (min n m) → K) at hlt
    omega
  have hU_ne_bot : U ≠ ⊥ := fun h0 ↦ by
    rw [h0, finrank_bot] at hU_pos; exact Nat.lt_irrefl 0 hU_pos
  obtain ⟨u, hu_mem, hu_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hU_ne_bot
  let pU : (Fin (min n m) → K) →ₗ[K] U :=
    (LinearMap.snd K W U).comp (Submodule.prodEquivOfIsCompl W U hU).symm.toLinearMap
  have hne_u : ∃ d₀ : Fin (min n m), u d₀ ≠ 0 := by
    by_contra hall; push Not at hall; exact hu_ne (funext hall)
  obtain ⟨d₀, hd₀⟩ := hne_u
  let φ : (Fin (min n m) → K) →ₗ[K] K := (LinearMap.proj d₀).comp (U.subtype.comp pU)
  let b : Fin (min n m) → K := fun d ↦ φ (Pi.single d 1)
  have hexpand : ∀ v : Fin (min n m) → K,
      v = ∑ d : Fin (min n m), v d • Pi.single (M := fun _ : Fin (min n m) ↦ K) d (1 : K) := by
    intro v; funext d
    rw [Finset.sum_apply, Finset.sum_eq_single d]
    · simp
    · intro d' _ hd'; simp [Pi.single_eq_of_ne hd'.symm]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  have hb_ne : b ≠ 0 := by
    intro h0
    have hpU : (Submodule.prodEquivOfIsCompl W U hU).symm u = (0, ⟨u, hu_mem⟩) :=
      (Submodule.prodEquivOfIsCompl W U hU).symm_apply_eq.mpr (by simp)
    have hφu : φ u = u d₀ := by
      change (pU u).1 d₀ = u d₀
      simp only [pU, LinearMap.comp_apply, LinearEquiv.coe_coe, hpU, LinearMap.snd_apply]
    have hφ0 : φ u = 0 := by
      conv_lhs => rw [hexpand u, map_sum]
      refine Finset.sum_eq_zero fun d _ ↦ ?_
      rw [map_smul, show φ (Pi.single d 1) = 0 from congrFun h0 d, smul_zero]
    exact hd₀ (hφu.symm.trans hφ0)
  have hb_ann : ∀ A : Matrix (Fin n) (Fin m) K,
      ∑ d : Fin (min n m), b d * evalKer A d = 0 := fun A ↦ by
    have hW : evalKer A ∈ W := ⟨A, rfl⟩
    have hpW : (Submodule.prodEquivOfIsCompl W U hU).symm (evalKer A) = (⟨evalKer A, hW⟩, 0) :=
      (Submodule.prodEquivOfIsCompl W U hU).symm_apply_eq.mpr (by simp)
    have hφW : φ (evalKer A) = 0 := by
      change (pU (evalKer A)).1 d₀ = 0
      simp only [pU, LinearMap.comp_apply, LinearEquiv.coe_coe, hpW, LinearMap.snd_apply]
      rfl
    rw [hexpand (evalKer A), map_sum] at hφW
    simp only [map_smul, smul_eq_mul] at hφW
    calc ∑ d : Fin (min n m), b d * evalKer A d
        = ∑ d : Fin (min n m), evalKer A d * b d := Finset.sum_congr rfl fun d _ ↦ mul_comm _ _
      _ = 0 := hφW
  have hB_ne : toepMat K n m b ≠ 0 := fun h0 ↦ hb_ne (toepMat_injective n m (by simpa using h0))
  have hex_ij : ∃ (i : Fin m) (j : Fin n), toepMat K n m b i j ≠ 0 := by
    by_contra hall; push Not at hall; exact hB_ne (by ext i j; exact hall i j)
  obtain ⟨i, j, hij⟩ := hex_ij
  have h0 := hb_ann (Matrix.single j i (1 : K))
  have hsum_eq : ∑ d : Fin (min n m), b d * evalKer (Matrix.single j i (1 : K)) d =
      (toepMat K n m b * Matrix.single j i (1 : K)).trace := by
    conv_rhs => rw [hexpand b, map_sum, Matrix.sum_mul, Matrix.trace_sum]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [map_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]; rfl
  rw [hsum_eq] at h0
  have htr : (toepMat K n m b * Matrix.single j i (1 : K)).trace = toepMat K n m b i j := by
    rw [Matrix.trace]
    simp_rw [Matrix.diag_apply]
    rw [Finset.sum_eq_single i]
    · rw [Matrix.mul_apply, Finset.sum_eq_single j]
      · simp
      · intro k _ hk; simp [hk.symm]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · intro k _ hk
      rw [Matrix.mul_apply]
      refine Finset.sum_eq_zero fun l _ ↦ ?_
      simp [hk.symm]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  rw [htr] at h0
  exact hij h0

/-- **Benson–Carlson `n_1(J_m ⊗ J_n)` formula** (`results/half-spin-oddp-solve.md` Lemma 6.1(c),
`f21407e`): over any field `K` of prime characteristic `p`,
`blockCount (TensorProduct.map (jordanBlock K m) (jordanBlock K n)) 1 =`
`if m = n ∧ ¬ p ∣ m then 1 else 0`. -/
theorem n1_tensor_jordanBlock_iff (p : ℕ) [Fact p.Prime] [CharP K p] (m n : ℕ) :
    blockCount (TensorProduct.map (jordanBlock K m) (jordanBlock K n)) 1 =
      if m = n ∧ ¬ p ∣ m then 1 else 0 := by
  rw [blockCount_tensor_jordanBlock_eq_conjMatOp]
  -- Use `n1 (conjMatOp K m n) = finrank (j1Quot) = finrank (ker) - finrank (ker ⊓ range)`.
  have hn1 : blockCount (conjMatOp K m n) 1 = finrank K (J1Quot (conjMatOp K m n)) :=
    (finrank_j1Quot_eq_n1 (conjMatOp K m n)).symm
  rw [hn1]
  have hadj : ∀ (B : Matrix (Fin m) (Fin n) K) (A : Matrix (Fin n) (Fin m) K),
      (B * ((conjMatOp K m n - 1) A)).trace = (((conjMatOpAdj K m n - 1) B) * A).trace := by
    intro B A
    change (B * (jordanMat K n * A * jordanInvMat K m - A)).trace =
      ((jordanInvMat K m * B * jordanMat K n - B) * A).trace
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.trace_sub, Matrix.trace_sub]
    congr 1
    calc (B * (jordanMat K n * A * jordanInvMat K m)).trace
        = ((B * jordanMat K n) * A * jordanInvMat K m).trace := by simp only [Matrix.mul_assoc]
      _ = (jordanInvMat K m * (B * jordanMat K n) * A).trace := by
          rw [Matrix.trace_mul_cycle]
      _ = (jordanInvMat K m * B * jordanMat K n * A).trace := by simp only [Matrix.mul_assoc]
  let evalKer : Matrix (Fin n) (Fin m) K →ₗ[K] (Fin (min n m) → K) :=
    { toFun := fun A d ↦ (toepMat K n m (Pi.single d 1) * A).trace
      map_add' := fun A₁ A₂ ↦ funext fun d ↦ by rw [Matrix.mul_add, Matrix.trace_add]; rfl
      map_smul' := fun r A ↦ funext fun d ↦ by
        rw [Matrix.mul_smul, Matrix.trace_smul]; rfl }
  have hrange_le : LinearMap.range (conjMatOp K m n - 1) ≤ LinearMap.ker evalKer := by
    rintro _ ⟨A, rfl⟩
    rw [LinearMap.mem_ker]
    funext d
    change (toepMat K n m (Pi.single d 1) * ((conjMatOp K m n - 1) A)).trace = 0
    rw [hadj]
    have hmem : toepMat K n m (Pi.single d 1) ∈ LinearMap.ker (conjMatOpAdj K m n - 1) := by
      rw [ker_conjMatOpAdj_eq_range_toepMat]; exact ⟨Pi.single d 1, rfl⟩
    rw [LinearMap.mem_ker.mp hmem, Matrix.zero_mul, Matrix.trace_zero]
  have heval_surj : Function.Surjective evalKer := evalKer_surjective m n
  have hrange_eq : LinearMap.range (conjMatOp K m n - 1) = LinearMap.ker evalKer := by
    refine Submodule.eq_of_le_of_finrank_eq hrange_le ?_
    have hr1 := LinearMap.finrank_range_add_finrank_ker (conjMatOp K m n - 1)
    have hr2 := LinearMap.finrank_range_add_finrank_ker evalKer
    rw [finrank_ker_conjMatOp] at hr1
    rw [LinearMap.range_eq_top.mpr heval_surj, finrank_top, finrank_fin_fun] at hr2
    have hmin : min n m = min m n := Nat.min_comm n m
    omega
  -- Pull back `evalKer` along the isomorphism `toepMat m n : (Fin (min m n) → K) ≃ ker`.
  let ψ : (Fin (min m n) → K) →ₗ[K] (Fin (min n m) → K) := evalKer.comp (toepMat K m n)
  have hj1_eq : finrank K (J1Quot (conjMatOp K m n)) = finrank K (LinearMap.range ψ) := by
    have hq := Submodule.finrank_quotient_add_finrank (radInv (conjMatOp K m n))
    have hinv_dim : finrank K (invSub (conjMatOp K m n)) = min m n := finrank_ker_conjMatOp m n
    have hψ_dim := LinearMap.finrank_range_add_finrank_ker ψ
    rw [finrank_fin_fun] at hψ_dim
    have hker_eq : finrank K (radInv (conjMatOp K m n)) = finrank K (LinearMap.ker ψ) := by
      have hmem_range : ∀ x : radInv (conjMatOp K m n), x.1.1 ∈ LinearMap.range (toepMat K m n) :=
        fun x ↦ by rw [← ker_conjMatOp_eq_range_toepMat]; exact x.1.2
      have hmem_inv : ∀ a : LinearMap.ker ψ, toepMat K m n a.1 ∈ invSub (conjMatOp K m n) :=
        fun a ↦ by
          change toepMat K m n a.1 ∈ LinearMap.ker (conjMatOp K m n - 1)
          rw [ker_conjMatOp_eq_range_toepMat]; exact ⟨a.1, rfl⟩
      have hmem_rad : ∀ a : LinearMap.ker ψ,
          (⟨toepMat K m n a.1, hmem_inv a⟩ : invSub (conjMatOp K m n)) ∈
            radInv (conjMatOp K m n) := fun a ↦ by
        refine ⟨hmem_inv a, ?_⟩
        rw [hrange_eq]; exact a.2
      let eK : LinearMap.ker ψ ≃ₗ[K] radInv (conjMatOp K m n) :=
        { toFun := fun a ↦ ⟨⟨toepMat K m n a.1, hmem_inv a⟩, hmem_rad a⟩
          invFun := fun x ↦
            ⟨Classical.choose (hmem_range x), by
              have ha := Classical.choose_spec (hmem_range x)
              rw [LinearMap.mem_ker]; change evalKer (toepMat K m n _) = 0
              rw [ha]; exact LinearMap.mem_ker.mp (hrange_eq ▸ x.2.2)⟩
          map_add' := fun _ _ ↦ Subtype.ext (Subtype.ext (map_add _ _ _))
          map_smul' := fun _ _ ↦ Subtype.ext (Subtype.ext (map_smul _ _ _))
          left_inv := fun a ↦ Subtype.ext (toepMat_injective m n
            (Classical.choose_spec (hmem_range ⟨⟨toepMat K m n a.1, hmem_inv a⟩, hmem_rad a⟩)))
          right_inv := fun x ↦ Subtype.ext (Subtype.ext (Classical.choose_spec (hmem_range x))) }
      exact eK.finrank_eq.symm
    change finrank K (invSub (conjMatOp K m n) ⧸ radInv (conjMatOp K m n)) = _
    omega
  rw [hj1_eq]
  -- Evaluate `ψ a d = tr(toepMat n m (single d 1) * toepMat m n a)`.
  by_cases hcond : m = n ∧ ¬ p ∣ m
  · obtain ⟨rfl, hndvd⟩ := hcond
    rw [ite_eq_left ⟨rfl, hndvd⟩]
    have hm_pos : 0 < m := Nat.pos_of_ne_zero fun h0 ↦ hndvd (h0 ▸ dvd_zero p)
    have hm_ne : (m : K) ≠ 0 := fun h0 ↦ hndvd ((CharP.cast_eq_zero_iff K p m).mp h0)
    have hψ_eval : ∀ (a : Fin (min m m) → K) (d : Fin (min m m)),
        ψ a d = if d.1 = m - 1 then (m : K) * a ⟨m - 1, by simp; omega⟩ else 0 := fun a d ↦ by
      change (toepMat K m m (Pi.single d 1) * toepMat K m m a).trace = _
      rw [Matrix.trace]
      have hdiag : ∀ i : Fin m, (toepMat K m m (Pi.single d 1) * toepMat K m m a) i i =
          if d.1 = m - 1 then a ⟨m - 1, by simp; omega⟩ else 0 := fun i ↦ by
        rw [Matrix.mul_apply]
        rw [Finset.sum_eq_single i]
        · simp only [toepMat, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply, Nat.sub_self,
            le_refl, and_self, ↓reduceDIte, Nat.sub_zero]
          by_cases hd : d.1 = m - 1
          · simp only [hd, ↓reduceIte]
            have hEq : (⟨m - 1, by simp; omega⟩ : Fin (min m m)) = d := Fin.ext hd.symm
            rw [hEq, Pi.single_eq_same, one_mul]
          · simp only [hd, ↓reduceIte]
            have hne : (⟨m - 1, by simp; omega⟩ : Fin (min m m)) ≠ d :=
              fun hEq ↦ hd (congrArg Fin.val hEq).symm
            rw [Pi.single_eq_of_ne hne, zero_mul]
        · intro j _ hji
          simp only [toepMat, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply]
          by_cases hle : i.1 ≤ j.1
          · have hnot : ¬ j.1 ≤ i.1 := by
              have : j.1 ≠ i.1 := fun hEq ↦ hji (Fin.ext hEq)
              omega
            simp [hnot]
          · simp [hle]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      simp_rw [Matrix.diag_apply, hdiag, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      split_ifs <;> simp [nsmul_eq_mul]
    let dLast : Fin (min m m) := ⟨m - 1, by simp; omega⟩
    have hrange_span : LinearMap.range ψ = Submodule.span K {Pi.single dLast (1 : K)} := by
      ext v
      rw [LinearMap.mem_range, Submodule.mem_span_singleton]
      constructor
      · rintro ⟨a, rfl⟩
        refine ⟨(m : K) * a dLast, ?_⟩
        funext d
        rw [hψ_eval a d, Pi.smul_apply, smul_eq_mul]
        by_cases hd : d = dLast
        · subst hd; simp [dLast]
        · have hne : d.1 ≠ m - 1 := fun hEq ↦ hd (Fin.ext hEq)
          simp only [hne, ↓reduceIte, Pi.single_eq_of_ne hd, mul_zero]
      · rintro ⟨r, rfl⟩
        refine ⟨Pi.single dLast ((m : K)⁻¹ * r), ?_⟩
        funext d
        rw [hψ_eval, Pi.smul_apply, smul_eq_mul]
        by_cases hd : d = dLast
        · subst hd; simp [dLast, ← mul_assoc, mul_inv_cancel₀ hm_ne]
        · have hne : d.1 ≠ m - 1 := fun hEq ↦ hd (Fin.ext hEq)
          simp only [hne, ↓reduceIte, Pi.single_eq_of_ne hd, mul_zero]
    rw [hrange_span]
    exact finrank_span_singleton (by
      intro h0; have := congrFun h0 dLast; simp at this)
  · simp only [hcond, ↓reduceIte]
    have hψ_zero : ψ = 0 := by
      apply LinearMap.ext; intro a; funext d
      change (toepMat K n m (Pi.single d 1) * toepMat K m n a).trace = 0
      rw [Matrix.trace]
      by_cases hmn : m = n
      · subst hmn
        by_cases hm0 : m = 0
        · subst hm0; simp
        · have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
          have hdvd : p ∣ m := by by_contra hnd; exact hcond ⟨rfl, hnd⟩
          have hm0K : (m : K) = 0 := (CharP.cast_eq_zero_iff K p m).mpr hdvd
          have hdiag : ∀ i : Fin m, (toepMat K m m (Pi.single d 1) * toepMat K m m a) i i =
              if d.1 = m - 1 then a ⟨m - 1, by simp; omega⟩ else 0 := fun i ↦ by
            rw [Matrix.mul_apply, Finset.sum_eq_single i]
            · simp only [toepMat, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply, Nat.sub_self,
                le_refl, and_self, ↓reduceDIte, Nat.sub_zero]
              by_cases hd : d.1 = m - 1
              · simp only [hd, ↓reduceIte]
                have hEq : (⟨m - 1, by simp; omega⟩ : Fin (min m m)) = d := Fin.ext hd.symm
                rw [hEq, Pi.single_eq_same, one_mul]
              · simp only [hd, ↓reduceIte]
                have hne : (⟨m - 1, by simp; omega⟩ : Fin (min m m)) ≠ d :=
                  fun hEq ↦ hd (congrArg Fin.val hEq).symm
                rw [Pi.single_eq_of_ne hne, zero_mul]
            · intro j _ hji
              simp only [toepMat, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply]
              by_cases hle : i.1 ≤ j.1
              · have hnot : ¬ j.1 ≤ i.1 := by
                  have : j.1 ≠ i.1 := fun hEq ↦ hji (Fin.ext hEq); omega
                simp [hnot]
              · simp [hle]
            · intro hm; exact absurd (Finset.mem_univ _) hm
          simp only [Matrix.diag_apply, hdiag, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            ← Nat.cast_smul_eq_nsmul K, hm0K, zero_smul]
      · refine Finset.sum_eq_zero fun i _ ↦ ?_
        rw [Matrix.diag_apply, Matrix.mul_apply]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        simp only [toepMat, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply]
        split_ifs <;> first | exact mul_zero _ | exact zero_mul _ | omega
    rw [hψ_zero, LinearMap.range_zero, finrank_bot]

end BensonCarlsonN1

/-! ### 2. Fusion Ring `Gr(𝒞̄)` (`n1-contra.md` §6.2 Prop. 6.2) & Q12 (`§6.3` Cor. 6.3) -/

section GreenRingAndQ12

/-- Index type for non-`p`-divisible Jordan blocks of size `≤ p^N`:
`{m : Fin (p^N + 1) // 1 ≤ m.1 ∧ ¬ p ∣ m.1}`. -/
abbrev GrIdx (p N : ℕ) := {m : Fin (p ^ N + 1) // 1 ≤ m.1 ∧ ¬ p ∣ m.1}

/-- The trivial block index `m = 1` in `GrIdx p N`. -/
def grOne (p N : ℕ) [Fact p.Prime] : GrIdx p N :=
  ⟨⟨1, Nat.lt_succ_of_le (Nat.one_le_pow N p (Fact.out : p.Prime).pos)⟩, le_rfl,
    (Fact.out : p.Prime).not_dvd_one⟩

/-- Cardinality of `GrIdx p N` for `1 ≤ N`: `p ^ (N - 1) * (p - 1)`. -/
theorem card_grIdx (p N : ℕ) [Fact p.Prime] (hN : 1 ≤ N) :
    Fintype.card (GrIdx p N) = p ^ (N - 1) * (p - 1) := by
  have hp : p.Prime := Fact.out
  let q := p ^ (N - 1)
  have hpq : q * p = p ^ N := by dsimp [q]; rw [← pow_succ, Nat.sub_add_cancel hN]
  let e : (Fin q × Fin (p - 1)) ≃ GrIdx p N :=
    { toFun := fun x ↦ ⟨⟨x.1.1 * p + (x.2.1 + 1), by
        have h1 : x.1.1 + 1 ≤ q := x.1.2
        have h2 : (x.1.1 + 1) * p ≤ q * p := Nat.mul_le_mul_right p h1
        have h3 : x.2.1 + 1 < p := by have := x.2.2; have := hp.two_le; omega
        nlinarith⟩, by dsimp; omega, fun hdvd ↦ by
        have hdiv : p ∣ x.2.1 + 1 := (Nat.dvd_add_right (dvd_mul_left p x.1.1)).mp hdvd
        have hle := Nat.le_of_dvd (Nat.succ_pos _) hdiv
        have := x.2.2; have := hp.two_le; omega⟩
      invFun := fun m ↦
        (⟨m.1.1 / p, by
          have hm_ne : m.1.1 ≠ p ^ N := fun hEq ↦
            m.2.2 (by rw [hEq]; exact dvd_pow_self p (by omega))
          have hm_lt : m.1.1 < q * p := by have := m.1.2; omega
          exact (Nat.div_lt_iff_lt_mul hp.pos).mpr hm_lt⟩,
         ⟨m.1.1 % p - 1, by
          have hmod_ne : m.1.1 % p ≠ 0 := fun h0 ↦ m.2.2 (Nat.dvd_of_mod_eq_zero h0)
          have hmod_lt : m.1.1 % p < p := Nat.mod_lt m.1.1 hp.pos
          omega⟩)
      left_inv := fun ⟨a, b⟩ ↦ by
        have hb : b.1 + 1 < p := by have := b.2; have := hp.two_le; omega
        refine Prod.ext (Fin.ext ?_) (Fin.ext ?_)
        · dsimp only
          rw [mul_comm a.1 p, Nat.mul_add_div hp.pos, Nat.div_eq_of_lt hb, add_zero]
        · dsimp only
          rw [mul_comm a.1 p, Nat.mul_add_mod, Nat.mod_eq_of_lt hb, Nat.add_sub_cancel]
      right_inv := fun m ↦ Subtype.ext (Fin.ext (by
        have hmod_ne : m.1.1 % p ≠ 0 := fun h0 ↦ m.2.2 (Nat.dvd_of_mod_eq_zero h0)
        dsimp only
        rw [Nat.sub_add_cancel (by omega : 1 ≤ m.1.1 % p), mul_comm, Nat.div_add_mod])) }
  rw [← Fintype.card_congr e, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]

/-- Structure constants of the semisimplified Green ring `Gr(𝒞̄)` at level `N`. -/
noncomputable def grStructConst (K : Type*) [Field K] (p N : ℕ) (m n k : GrIdx p N) : ℝ :=
  (blockCount (TensorProduct.map (jordanBlock K m.1.1) (jordanBlock K n.1.1)) k.1.1 : ℝ)

/-- Real semisimplified Green ring `Gr(𝒞̄) ⊗ ℝ` at level `N` (basis `u_m`, `m ∈ GrIdx p N`). -/
@[ext]
structure GrAlg (K : Type*) [Field K] (p N : ℕ) where
  toFun : GrIdx p N → ℝ

namespace GrAlg

variable {K : Type*} [Field K] {p N : ℕ}

instance : Zero (GrAlg K p N) := ⟨⟨0⟩⟩
instance : Add (GrAlg K p N) := ⟨fun x y ↦ ⟨fun k ↦ x.toFun k + y.toFun k⟩⟩
instance : Neg (GrAlg K p N) := ⟨fun x ↦ ⟨fun k ↦ -x.toFun k⟩⟩
instance : Sub (GrAlg K p N) := ⟨fun x y ↦ ⟨fun k ↦ x.toFun k - y.toFun k⟩⟩
instance : SMul ℝ (GrAlg K p N) := ⟨fun r x ↦ ⟨fun k ↦ r * x.toFun k⟩⟩

instance : AddCommGroup (GrAlg K p N) where
  add_assoc a b c := by ext k; exact add_assoc _ _ _
  zero_add a := by ext k; exact zero_add _
  add_zero a := by ext k; exact add_zero _
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := by ext k; exact neg_add_cancel _
  add_comm a b := by ext k; exact add_comm _ _
  sub_eq_add_neg a b := by ext k; exact sub_eq_add_neg _ _

instance : Module ℝ (GrAlg K p N) where
  one_smul a := by ext k; exact one_mul _
  mul_smul r s a := by ext k; exact mul_assoc _ _ _
  smul_zero r := by ext k; exact mul_zero _
  smul_add r a b := by ext k; exact mul_add _ _ _
  add_smul r s a := by ext k; exact add_mul _ _ _
  zero_smul a := by ext k; exact zero_mul _

lemma toFun_sum {ι : Type*} (s : Finset ι) (f : ι → GrAlg K p N) (m : GrIdx p N) :
    (∑ i ∈ s, f i).toFun m = ∑ i ∈ s, (f i).toFun m := by
  classical
  induction s using Finset.induction with
  | empty => rfl
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact congrArg (_ + ·) ih

/-- Basis element `u_m` of `GrAlg K p N`. -/
noncomputable def basisVec (m : GrIdx p N) : GrAlg K p N :=
  ⟨Pi.single m 1⟩

/-- Helper: any unipotent `f` with `(f - 1)^(p^N) = 0` has all blocks of size `≤ p^N`, so
`blockCount (f ⊗ g) k` expands over `r ∈ GrIdx p N` when `p ∤ k`. -/
private lemma blockCount_tensor_expand_grIdx [Fact p.Prime] [CharP K p]
    {M₁ M₂ : Type*} [AddCommGroup M₁] [Module K M₁] [FiniteDimensional K M₁]
    [AddCommGroup M₂] [Module K M₂] [FiniteDimensional K M₂]
    {f : Module.End K M₁} {g : Module.End K M₂}
    (hf : (f - 1) ^ (p ^ N) = 0) (hg : IsUnipotent g)
    (k : GrIdx p N) :
    blockCount (TensorProduct.map f g) k.1.1 =
      ∑ r : GrIdx p N, blockCount f r.1.1 *
        blockCount (TensorProduct.map (jordanBlock K r.1.1) g) k.1.1 := by
  classical
  have hf_unip : IsUnipotent f := ⟨p ^ N, hf⟩
  obtain ⟨t, a, e, ha_pos, he, hcard⟩ := exists_piMap_jordanBlock hf_unip
  rw [blockCount_tensor_conj (g := g) (g' := g) e (LinearEquiv.refl K M₂) he (fun _ ↦ rfl) k.1.1,
    blockCount_tensor_comm, blockCount_tensor_piMap_right]
  have hcomm_sum : ∑ j : Fin t, blockCount (TensorProduct.map g (jordanBlock K (a j))) k.1.1 =
      ∑ j : Fin t, blockCount (TensorProduct.map (jordanBlock K (a j)) g) k.1.1 :=
    Finset.sum_congr rfl fun j _ ↦ blockCount_tensor_comm g (jordanBlock K (a j)) k.1.1
  rw [hcomm_sum]
  -- Drop `p`-divisible summands using `inIp_tensor_left`.
  have hle : ∀ j : Fin t, a j ≤ p ^ N := fun j ↦ by
    by_contra hgt
    have h0 := blockCount_eq_zero_of_sub_one_pow_eq_zero hf (by omega : p ^ N < a j)
    rw [hcard (a j) (ha_pos j)] at h0
    have hpos : 0 < (Finset.univ.filter fun i : Fin t ↦ a i = a j).card :=
      Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
    omega
  have hdrop : ∑ j : Fin t, blockCount (TensorProduct.map (jordanBlock K (a j)) g) k.1.1 =
      ∑ j ∈ Finset.univ.filter (fun j : Fin t ↦ ¬ p ∣ a j),
        blockCount (TensorProduct.map (jordanBlock K (a j)) g) k.1.1 := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hndvd : ¬ p ∣ a j
    · simp [hndvd]
    · simp only [hndvd, ↓reduceIte]
      have hdvd : p ∣ a j := by by_contra h; exact hndvd h
      refine inIp_tensor_left p (isUnipotent_jordanBlock K (a j)) hg ?_ k.1.1 k.2.2
      intro c hc; rw [blockCount_jordanBlock K (ha_pos j) c]
      have hne : c ≠ a j := fun hEq ↦ hc (hEq ▸ hdvd)
      simp [hne]
  rw [hdrop]
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun j ↦
    if h : ¬ p ∣ a j then (⟨⟨a j, Nat.lt_succ_of_le (hle j)⟩, ha_pos j, h⟩ : GrIdx p N)
    else grOne p N) (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hfib : (Finset.univ.filter (fun j : Fin t ↦ ¬ p ∣ a j)).filter (fun j ↦
      (if h : ¬ p ∣ a j then (⟨⟨a j, Nat.lt_succ_of_le (hle j)⟩, ha_pos j, h⟩ : GrIdx p N)
      else grOne p N) = r) = Finset.univ.filter (fun j : Fin t ↦ a j = r.1.1) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hnd, hEq⟩
      rw [dite_eq_left hnd] at hEq
      exact congrArg (fun x : GrIdx p N ↦ x.1.1) hEq
    · intro hEq
      have hnd : ¬ p ∣ a j := hEq ▸ r.2.2
      exact ⟨hnd, by rw [dite_eq_left hnd]; exact Subtype.ext (Fin.ext hEq)⟩
  rw [hfib]
  have hconst : ∑ j ∈ Finset.univ.filter (fun j : Fin t ↦ a j = r.1.1),
      blockCount (TensorProduct.map (jordanBlock K (a j)) g) k.1.1 =
      ∑ _j ∈ Finset.univ.filter (fun j : Fin t ↦ a j = r.1.1),
        blockCount (TensorProduct.map (jordanBlock K r.1.1) g) k.1.1 :=
    Finset.sum_congr rfl fun j hj ↦ by rw [(Finset.mem_filter.mp hj).2]
  rw [hconst, Finset.sum_const, smul_eq_mul, ← hcard r.1.1 r.2.1]

/-- Multiplication in `GrAlg K p N` from the `Gr(𝒞̄)` structure constants. -/
noncomputable instance [Fact p.Prime] : One (GrAlg K p N) := ⟨basisVec (grOne p N)⟩

noncomputable instance : Mul (GrAlg K p N) :=
  ⟨fun x y ↦ ⟨fun k ↦ ∑ m : GrIdx p N, ∑ n : GrIdx p N,
    x.toFun m * y.toFun n * grStructConst K p N m n k⟩⟩

private lemma grStructConst_comm (m n k : GrIdx p N) :
    grStructConst K p N m n k = grStructConst K p N n m k := by
  rw [grStructConst, grStructConst, blockCount_tensor_comm]

private lemma grStructConst_one_left [Fact p.Prime] (n k : GrIdx p N) :
    grStructConst K p N (grOne p N) n k = if n = k then 1 else 0 := by
  rw [grStructConst, grOne]
  dsimp only
  rw [blockCount_tensor_comm (jordanBlock K 1) (jordanBlock K n.1.1)]
  have hjb1 : jordanBlock K 1 = 1 := by
    apply LinearMap.ext; intro w; funext i; fin_cases i
    change w 0 + (if h : (0 : ℕ) + 1 < 1 then w ⟨1, h⟩ else 0) = w 0; simp
  let e1 : (Fin 1 → K) ≃ₗ[K] K :=
    { toFun := fun w ↦ w 0, invFun := fun r _ ↦ r,
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
      left_inv := fun w ↦ funext fun i ↦ by fin_cases i; rfl, right_inv := fun _ ↦ rfl }
  let e : ((Fin n.1.1 → K) ⊗[K] (Fin 1 → K)) ≃ₗ[K] (Fin n.1.1 → K) :=
    (TensorProduct.congr (LinearEquiv.refl K _) e1).trans (TensorProduct.rid K _)
  have h1 : blockCount (TensorProduct.map (jordanBlock K n.1.1) (jordanBlock K 1)) k.1.1 =
      blockCount (jordanBlock K n.1.1) k.1.1 := by
    refine blockCount_conj' _ _ e (fun t ↦ ?_) k.1.1
    induction t using TensorProduct.inductionOn with
    | tmul u v => rw [hjb1]; simp [e, e1]
    | add x y hx hy => simp [map_add, hx, hy]
  rw [h1, blockCount_jordanBlock K n.2.1 k.1.1]
  by_cases h : n = k
  · subst h; simp
  · have hne : k.1.1 ≠ n.1.1 := fun hEq ↦ h (Subtype.ext (Fin.ext hEq.symm))
    simp [h, hne]

private lemma grStructConst_assoc [Fact p.Prime] [CharP K p] (m n l k : GrIdx p N) :
    ∑ r : GrIdx p N, grStructConst K p N m n r * grStructConst K p N r l k =
    ∑ r : GrIdx p N, grStructConst K p N m r k * grStructConst K p N n l r := by
  have hm_pow : (jordanBlock K m.1.1 - 1) ^ (p ^ N) = 0 := by
    rw [jordanBlock_sub_one]; exact shift_pow_ge_zero m.1.1 (p ^ N) (Nat.lt_succ_iff.mp m.1.2)
  have hn_pow : (jordanBlock K n.1.1 - 1) ^ (p ^ N) = 0 := by
    rw [jordanBlock_sub_one]; exact shift_pow_ge_zero n.1.1 (p ^ N) (Nat.lt_succ_iff.mp n.1.2)
  have hl_pow : (jordanBlock K l.1.1 - 1) ^ (p ^ N) = 0 := by
    rw [jordanBlock_sub_one]; exact shift_pow_ge_zero l.1.1 (p ^ N) (Nat.lt_succ_iff.mp l.1.2)
  have hmn_pow :
      (TensorProduct.map (jordanBlock K m.1.1) (jordanBlock K n.1.1) - 1) ^ (p ^ N) = 0 := by
    rw [sub_one_pow_prime_pow p _ N, TensorProduct.map_pow]
    have hmp : jordanBlock K m.1.1 ^ (p ^ N) = 1 := by
      have := sub_one_pow_prime_pow p (jordanBlock K m.1.1) N
      rw [hm_pow] at this; exact sub_eq_zero.mp this.symm
    have hnp : jordanBlock K n.1.1 ^ (p ^ N) = 1 := by
      have := sub_one_pow_prime_pow p (jordanBlock K n.1.1) N
      rw [hn_pow] at this; exact sub_eq_zero.mp this.symm
    rw [hmp, hnp]; change TensorProduct.map LinearMap.id LinearMap.id - 1 = 0
    rw [TensorProduct.map_id, Module.End.one_eq_id, sub_self]
  have hnl_pow :
      (TensorProduct.map (jordanBlock K n.1.1) (jordanBlock K l.1.1) - 1) ^ (p ^ N) = 0 := by
    rw [sub_one_pow_prime_pow p _ N, TensorProduct.map_pow]
    have hnp : jordanBlock K n.1.1 ^ (p ^ N) = 1 := by
      have := sub_one_pow_prime_pow p (jordanBlock K n.1.1) N
      rw [hn_pow] at this; exact sub_eq_zero.mp this.symm
    have hlp : jordanBlock K l.1.1 ^ (p ^ N) = 1 := by
      have := sub_one_pow_prime_pow p (jordanBlock K l.1.1) N
      rw [hl_pow] at this; exact sub_eq_zero.mp this.symm
    rw [hnp, hlp]; change TensorProduct.map LinearMap.id LinearMap.id - 1 = 0
    rw [TensorProduct.map_id, Module.End.one_eq_id, sub_self]
  have hlhs := blockCount_tensor_expand_grIdx (K := K) (p := p) (N := N) hmn_pow
    (isUnipotent_jordanBlock K l.1.1) k
  have hrhs := blockCount_tensor_expand_grIdx (K := K) (p := p) (N := N) hnl_pow
    (isUnipotent_jordanBlock K m.1.1) k
  have hassoc :
      blockCount (TensorProduct.map (TensorProduct.map (jordanBlock K m.1.1) (jordanBlock K n.1.1))
        (jordanBlock K l.1.1)) k.1.1 =
      blockCount (TensorProduct.map (TensorProduct.map (jordanBlock K n.1.1) (jordanBlock K l.1.1))
        (jordanBlock K m.1.1)) k.1.1 := by
    rw [blockCount_tensor_comm (TensorProduct.map (jordanBlock K n.1.1) (jordanBlock K l.1.1))]
    refine blockCount_conj' _ _ (TensorProduct.assoc K _ _ _) (fun t ↦ ?_) k.1.1
    induction t using TensorProduct.inductionOn with
    | tmul ab c =>
      induction ab using TensorProduct.inductionOn with
      | tmul a b => simp
      | add x y hx hy => rw [TensorProduct.add_tmul, map_add, map_add, map_add, map_add, hx, hy]
    | add x y hx hy => simp [map_add, hx, hy]
  have hnat : ∑ r : GrIdx p N,
      blockCount (TensorProduct.map (jordanBlock K m.1.1) (jordanBlock K n.1.1)) r.1.1 *
        blockCount (TensorProduct.map (jordanBlock K r.1.1) (jordanBlock K l.1.1)) k.1.1 =
      ∑ r : GrIdx p N,
      blockCount (TensorProduct.map (jordanBlock K m.1.1) (jordanBlock K r.1.1)) k.1.1 *
        blockCount (TensorProduct.map (jordanBlock K n.1.1) (jordanBlock K l.1.1)) r.1.1 := by
    rw [← hlhs, hassoc, hrhs]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [blockCount_tensor_comm (jordanBlock K r.1.1) (jordanBlock K m.1.1), mul_comm]
  have hreal := congrArg (fun z : ℕ ↦ (z : ℝ)) hnat
  simpa [grStructConst, Nat.cast_sum, Nat.cast_mul] using hreal

noncomputable instance [Fact p.Prime] [CharP K p] : CommRing (GrAlg K p N) where
  mul_assoc a b c := by
    ext k
    have hlhs : ((a * b) * c).toFun k =
        ∑ m : GrIdx p N, ∑ n : GrIdx p N, ∑ l : GrIdx p N,
          a.toFun m * b.toFun n * c.toFun l *
            ∑ r : GrIdx p N, grStructConst K p N m n r * grStructConst K p N r l k := by
      change ∑ r, ∑ l, (∑ m, ∑ n, a.toFun m * b.toFun n * grStructConst K p N m n r) *
        c.toFun l * grStructConst K p N r l k = _
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      calc ∑ r : GrIdx p N, ∑ l : GrIdx p N, ∑ m : GrIdx p N, ∑ n : GrIdx p N,
              a.toFun m * b.toFun n * grStructConst K p N m n r * c.toFun l *
                grStructConst K p N r l k
          = ∑ r : GrIdx p N, ∑ m : GrIdx p N, ∑ l : GrIdx p N, ∑ n : GrIdx p N,
              a.toFun m * b.toFun n * grStructConst K p N m n r * c.toFun l *
                grStructConst K p N r l k :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = ∑ m : GrIdx p N, ∑ r : GrIdx p N, ∑ l : GrIdx p N, ∑ n : GrIdx p N,
              a.toFun m * b.toFun n * grStructConst K p N m n r * c.toFun l *
                grStructConst K p N r l k := Finset.sum_comm
        _ = ∑ m : GrIdx p N, ∑ r : GrIdx p N, ∑ n : GrIdx p N, ∑ l : GrIdx p N,
              a.toFun m * b.toFun n * grStructConst K p N m n r * c.toFun l *
                grStructConst K p N r l k :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = ∑ m : GrIdx p N, ∑ n : GrIdx p N, ∑ r : GrIdx p N, ∑ l : GrIdx p N,
              a.toFun m * b.toFun n * grStructConst K p N m n r * c.toFun l *
                grStructConst K p N r l k :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = ∑ m : GrIdx p N, ∑ n : GrIdx p N, ∑ l : GrIdx p N, ∑ r : GrIdx p N,
              a.toFun m * b.toFun n * grStructConst K p N m n r * c.toFun l *
                grStructConst K p N r l k :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = _ := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    have hrhs : (a * (b * c)).toFun k =
        ∑ m : GrIdx p N, ∑ n : GrIdx p N, ∑ l : GrIdx p N,
          a.toFun m * b.toFun n * c.toFun l *
            ∑ r : GrIdx p N, grStructConst K p N m r k * grStructConst K p N n l r := by
      change ∑ m, ∑ r, a.toFun m *
        (∑ n, ∑ l, b.toFun n * c.toFun l * grStructConst K p N n l r) *
          grStructConst K p N m r k = _
      simp_rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      refine Finset.sum_congr rfl fun r _ ↦ by ring
    rw [hlhs, hrhs]
    refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦
      Finset.sum_congr rfl fun l _ ↦ by rw [grStructConst_assoc]
  one_mul a := by
    ext k
    change ∑ m : GrIdx p N, ∑ n : GrIdx p N,
      (Pi.single (M := fun _ : GrIdx p N ↦ ℝ) (grOne p N) (1 : ℝ) m) *
        a.toFun n * grStructConst K p N m n k = a.toFun k
    rw [Finset.sum_eq_single (grOne p N)]
    · rw [Finset.sum_eq_single k]
      · simp [grStructConst_one_left]
      · intro n _ hnk
        simp [grStructConst_one_left, hnk]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · intro m _ hm
      refine Finset.sum_eq_zero fun n _ ↦ by rw [Pi.single_eq_of_ne hm, zero_mul, zero_mul]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  mul_one a := by
    ext k
    change ∑ m : GrIdx p N, ∑ n : GrIdx p N,
      a.toFun m * (Pi.single (M := fun _ : GrIdx p N ↦ ℝ) (grOne p N) (1 : ℝ) n) *
        grStructConst K p N m n k = a.toFun k
    rw [Finset.sum_comm, Finset.sum_eq_single (grOne p N)]
    · rw [Finset.sum_eq_single k]
      · rw [Pi.single_eq_same, mul_one, grStructConst_comm, grStructConst_one_left]; simp
      · intro m _ hmk
        rw [Pi.single_eq_same, mul_one, grStructConst_comm, grStructConst_one_left]; simp [hmk]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · intro n _ hn
      refine Finset.sum_eq_zero fun m _ ↦ by rw [Pi.single_eq_of_ne hn, mul_zero, zero_mul]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  left_distrib a b c := by
    ext k
    change ∑ m, ∑ n, a.toFun m * (b.toFun n + c.toFun n) * grStructConst K p N m n k =
      (∑ m, ∑ n, a.toFun m * b.toFun n * grStructConst K p N m n k) +
      (∑ m, ∑ n, a.toFun m * c.toFun n * grStructConst K p N m n k)
    simp_rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ by ring
  right_distrib a b c := by
    ext k
    change ∑ m, ∑ n, (a.toFun m + b.toFun m) * c.toFun n * grStructConst K p N m n k =
      (∑ m, ∑ n, a.toFun m * c.toFun n * grStructConst K p N m n k) +
      (∑ m, ∑ n, b.toFun m * c.toFun n * grStructConst K p N m n k)
    simp_rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ by ring
  zero_mul a := by
    ext k
    change ∑ m : GrIdx p N, ∑ n : GrIdx p N,
      (0 : ℝ) * a.toFun n * grStructConst K p N m n k = 0
    simp
  mul_zero a := by
    ext k
    change ∑ m : GrIdx p N, ∑ n : GrIdx p N,
      a.toFun m * (0 : ℝ) * grStructConst K p N m n k = 0
    simp
  mul_comm a b := by
    ext k
    change ∑ m, ∑ n, a.toFun m * b.toFun n * grStructConst K p N m n k =
      ∑ n, ∑ m, b.toFun n * a.toFun m * grStructConst K p N n m k
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun m _ ↦ by
      rw [grStructConst_comm]; ring

noncomputable instance [Fact p.Prime] [CharP K p] : Algebra ℝ (GrAlg K p N) :=
  Algebra.ofModule
    (fun r x y ↦ by
      ext k
      change ∑ m, ∑ n, (r * x.toFun m) * y.toFun n * grStructConst K p N m n k =
        r * ∑ m, ∑ n, x.toFun m * y.toFun n * grStructConst K p N m n k
      simp_rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ ↦
        Finset.sum_congr rfl fun n _ ↦ by ring)
    (fun r x y ↦ by
      ext k
      change ∑ m, ∑ n, x.toFun m * (r * y.toFun n) * grStructConst K p N m n k =
        r * ∑ m, ∑ n, x.toFun m * y.toFun n * grStructConst K p N m n k
      simp_rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ ↦
        Finset.sum_congr rfl fun n _ ↦ by ring)

/-- The canonical trace `τ(x) = x(u_1)` on `Gr(𝒞̄) ⊗ ℝ` (`n1-contra.md` §6.2). -/
def grTrace [Fact p.Prime] (x : GrAlg K p N) : ℝ :=
  x.toFun (grOne p N)

lemma grTrace_basisVec_mul [Fact p.Prime] [CharP K p] (m n : GrIdx p N) :
    grTrace (basisVec (K := K) m * basisVec n) = if m = n then 1 else 0 := by
  change ∑ a : GrIdx p N, ∑ b : GrIdx p N,
    Pi.single (M := fun _ : GrIdx p N ↦ ℝ) m (1 : ℝ) a *
      Pi.single (M := fun _ : GrIdx p N ↦ ℝ) n (1 : ℝ) b * grStructConst K p N a b (grOne p N) = _
  rw [Finset.sum_eq_single m]
  · rw [Finset.sum_eq_single n]
    · simp only [Pi.single_eq_same, one_mul, grStructConst, grOne]
      rw [n1_tensor_jordanBlock_iff p m.1.1 n.1.1]
      by_cases h : m = n
      · subst h; simp [m.2.2]
      · have hne : m.1.1 ≠ n.1.1 := fun hEq ↦ h (Subtype.ext (Fin.ext hEq))
        simp [h, hne]
    · intro b _ hb; simp [Pi.single_eq_of_ne hb]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  · intro a _ ha; refine Finset.sum_eq_zero fun b _ ↦ by simp [Pi.single_eq_of_ne ha]
  · intro hm; exact absurd (Finset.mem_univ _) hm

lemma grTrace_mul_eq_dot [Fact p.Prime] [CharP K p] (x y : GrAlg K p N) :
    grTrace (x * y) = ∑ m : GrIdx p N, x.toFun m * y.toFun m := by
  change ∑ m : GrIdx p N, ∑ n : GrIdx p N,
    x.toFun m * y.toFun n * grStructConst K p N m n (grOne p N) = _
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Finset.sum_eq_single m]
  · rw [grStructConst, grOne]
    dsimp only
    rw [n1_tensor_jordanBlock_iff p m.1.1 m.1.1]
    simp [m.2.2]
  · intro n _ hnm
    have hne : m.1.1 ≠ n.1.1 := fun hEq ↦ hnm (Subtype.ext (Fin.ext hEq.symm))
    rw [grStructConst, grOne]
    dsimp only
    rw [n1_tensor_jordanBlock_iff p m.1.1 n.1.1]
    simp [hne]
  · intro hm; exact absurd (Finset.mem_univ _) hm

lemma grTrace_mul_assoc_symm [Fact p.Prime] [CharP K p] (x y z : GrAlg K p N) :
    grTrace ((x * y) * z) = grTrace (y * (x * z)) := by
  rw [mul_assoc, mul_comm x (y * z), mul_assoc, mul_comm z x, mul_comm y (x * z)]

end GrAlg

/-- Simultaneous orthogonal diagonalization of a commuting family of real symmetric operators on
a finite-dimensional real inner product space `E`. -/
private theorem simultaneous_orth_diag {ι : Type*} :
    ∀ (n : ℕ) (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E],
      finrank ℝ E = n →
      ∀ (T : ι → E →ₗ[ℝ] E),
      (∀ i, (T i).IsSymmetric) →
      (∀ i j, T i ∘ₗ T j = T j ∘ₗ T i) →
      ∃ (b : OrthonormalBasis (Fin n) ℝ E) (lam : Fin n → ι → ℝ),
        ∀ (k : Fin n) (i : ι), T i (b k) = lam k i • b k := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro E _ _ _ hfin T hsym hcomm
    by_cases hall : ∀ i, ∃ c : ℝ, T i = c • LinearMap.id
    · choose c hc using hall
      refine ⟨stdOrthonormalBasis ℝ E |>.reindex (Fintype.equivFinOfCardEq (by
        rw [Fintype.card_fin]; exact hfin)), fun _ i ↦ c i, fun k i ↦ ?_⟩
      rw [hc i]; simp
    · push Not at hall
      obtain ⟨i₀, hi₀⟩ := hall
      have hn_pos : 0 < n := by
        by_contra h0
        have hn0 : n = 0 := by omega
        have _ : Subsingleton E := Module.finrank_zero_iff.mp (hfin.trans hn0)
        exact hi₀ 0 (LinearMap.ext fun x ↦ Subsingleton.elim _ _)
      let b0 := (hsym i₀).eigenvectorBasis hfin
      let μ : ℝ := (hsym i₀).eigenvalues hfin ⟨0, hn_pos⟩
      have hμ_eig : Module.End.HasEigenvalue (T i₀) μ :=
        (hsym i₀).hasEigenvalue_eigenvalues hfin ⟨0, hn_pos⟩
      let W : Submodule ℝ E := Module.End.eigenspace (T i₀) μ
      have hW_pos : 0 < finrank ℝ W := by
        rw [Module.End.hasEigenvalue_iff] at hμ_eig
        obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hμ_eig
        exact Module.finrank_pos_iff_exists_ne_zero.mpr
          ⟨⟨v, hv⟩, fun h ↦ hv0 (congrArg Subtype.val h)⟩
      have hW_lt : finrank ℝ W < n := by
        by_contra hge
        have hW_top : W = ⊤ := Submodule.eq_top_of_finrank_eq (by
          have hle := Submodule.finrank_le W; omega)
        apply hi₀ μ
        apply LinearMap.ext; intro x
        have hx : x ∈ W := by rw [hW_top]; trivial
        exact Module.End.mem_eigenspace_iff.mp hx
      have hW_inv : ∀ i, ∀ x ∈ W, T i x ∈ W := fun i x hx ↦ by
        rw [Module.End.mem_eigenspace_iff] at hx ⊢
        have h := LinearMap.congr_fun (hcomm i₀ i) x
        simp only [LinearMap.comp_apply] at h
        rw [h, hx, map_smul]
      have hWperp_inv : ∀ i, ∀ x ∈ Wᗮ, T i x ∈ Wᗮ := fun i x hx ↦ by
        rw [Submodule.mem_orthogonal] at hx ⊢
        intro u hu
        rw [← (hsym i) u x]
        exact hx (T i u) (hW_inv i u hu)
      have hsum_dim : finrank ℝ W + finrank ℝ Wᗮ = n := by
        rw [← hfin]; exact Submodule.finrank_add_finrank_orthogonal W
      have hWperp_lt : finrank ℝ Wᗮ < n := by omega
      let TW : ι → W →ₗ[ℝ] W := fun i ↦ (T i).restrict (hW_inv i)
      let TWp : ι → Wᗮ →ₗ[ℝ] Wᗮ := fun i ↦ (T i).restrict (hWperp_inv i)
      have hTW_sym : ∀ i, (TW i).IsSymmetric := fun i x y ↦ hsym i x.1 y.1
      have hTWp_sym : ∀ i, (TWp i).IsSymmetric := fun i x y ↦ hsym i x.1 y.1
      have hTW_comm : ∀ i j, TW i ∘ₗ TW j = TW j ∘ₗ TW i := fun i j ↦
        LinearMap.ext fun x ↦ Subtype.ext (LinearMap.congr_fun (hcomm i j) x.1)
      have hTWp_comm : ∀ i j, TWp i ∘ₗ TWp j = TWp j ∘ₗ TWp i := fun i j ↦
        LinearMap.ext fun x ↦ Subtype.ext (LinearMap.congr_fun (hcomm i j) x.1)
      obtain ⟨bW, lamW, hbW⟩ := ih (finrank ℝ W) hW_lt W rfl TW hTW_sym hTW_comm
      obtain ⟨bWp, lamWp, hbWp⟩ := ih (finrank ℝ Wᗮ) hWperp_lt Wᗮ rfl TWp hTWp_sym hTWp_comm
      let eIdx : Fin (finrank ℝ W) ⊕ Fin (finrank ℝ Wᗮ) ≃ Fin n :=
        finSumFinEquiv.trans (finCongr hsum_dim)
      let vecs : Fin n → E := fun k ↦
        Sum.elim (fun j ↦ (bW j).1) (fun j ↦ (bWp j).1) (eIdx.symm k)
      have horth : Orthonormal ℝ vecs := by
        rw [orthonormal_iff_ite]
        intro a b
        cases ha : eIdx.symm a with
        | inl ja =>
          cases hb : eIdx.symm b with
          | inl jb =>
            simp only [vecs, ha, hb, Sum.elim_inl]
            have hEq : a = b ↔ ja = jb := by
              constructor
              · intro h; subst h; rw [ha] at hb; exact Sum.inl.inj hb
              · intro h; subst h; exact eIdx.symm.injective (ha.trans hb.symm)
            simpa [hEq] using (orthonormal_iff_ite.mp bW.orthonormal ja jb)
          | inr jb =>
            simp only [vecs, ha, hb, Sum.elim_inl, Sum.elim_inr]
            have hne : a ≠ b := fun h ↦ by subst h; rw [ha] at hb; cases hb
            simp only [hne, ↓reduceIte]
            exact Submodule.inner_right_of_mem_orthogonal (bW ja).2 (bWp jb).2
        | inr ja =>
          cases hb : eIdx.symm b with
          | inl jb =>
            simp only [vecs, ha, hb, Sum.elim_inl, Sum.elim_inr]
            have hne : a ≠ b := fun h ↦ by subst h; rw [ha] at hb; cases hb
            simp only [hne, ↓reduceIte]
            exact Submodule.inner_left_of_mem_orthogonal (bW jb).2 (bWp ja).2
          | inr jb =>
            simp only [vecs, ha, hb, Sum.elim_inr]
            have hEq : a = b ↔ ja = jb := by
              constructor
              · intro h; subst h; rw [ha] at hb; exact Sum.inr.inj hb
              · intro h; subst h; exact eIdx.symm.injective (ha.trans hb.symm)
            simpa [hEq] using (orthonormal_iff_ite.mp bWp.orthonormal ja jb)
      let bAll : OrthonormalBasis (Fin n) ℝ E :=
        OrthonormalBasis.mkOfOrthogonalEqBot horth (by
          rw [eq_bot_iff]
          intro x hx
          have hxW : x ∈ Wᗮ := by
            rw [Submodule.mem_orthogonal]
            intro w hw
            have hrep : (⟨w, hw⟩ : W) = ∑ j, bW.repr ⟨w, hw⟩ j • bW j := (bW.sum_repr _).symm
            have hw_eq : w = ∑ j, bW.repr ⟨w, hw⟩ j • (bW j).1 := by
              simpa [Submodule.coe_sum, SetLike.val_smul] using congrArg Subtype.val hrep
            rw [hw_eq, sum_inner]
            refine Finset.sum_eq_zero fun j _ ↦ ?_
            rw [real_inner_smul_left]
            have hmem : (bW j).1 ∈ Submodule.span ℝ (Set.range vecs) :=
              Submodule.subset_span ⟨eIdx (Sum.inl j), by simp [vecs]⟩
            rw [Submodule.inner_right_of_mem_orthogonal hmem hx, mul_zero]
          have hrep : (⟨x, hxW⟩ : Wᗮ) = ∑ j, bWp.repr ⟨x, hxW⟩ j • bWp j := (bWp.sum_repr _).symm
          have hx_eq : x = ∑ j, bWp.repr ⟨x, hxW⟩ j • (bWp j).1 := by
            simpa [Submodule.coe_sum, SetLike.val_smul] using congrArg Subtype.val hrep
          have hzero : ∀ j, bWp.repr ⟨x, hxW⟩ j = 0 := fun j ↦ by
            rw [bWp.repr_apply_apply]
            have hmem : (bWp j).1 ∈ Submodule.span ℝ (Set.range vecs) :=
              Submodule.subset_span ⟨eIdx (Sum.inr j), by simp [vecs]⟩
            change @inner ℝ E _ (bWp j).1 x = 0
            exact Submodule.inner_right_of_mem_orthogonal hmem hx
          rw [Submodule.mem_bot, hx_eq]
          exact Finset.sum_eq_zero fun j _ ↦ by rw [hzero j, zero_smul])
      refine ⟨bAll, fun k i ↦ Sum.elim (fun j ↦ lamW j i) (fun j ↦ lamWp j i) (eIdx.symm k),
        fun k i ↦ ?_⟩
      have hbAll : bAll k = vecs k := by simp [bAll]
      rw [hbAll]
      cases hk : eIdx.symm k with
      | inl j =>
        simp only [vecs, hk, Sum.elim_inl]
        exact congrArg Subtype.val (hbW j i)
      | inr j =>
        simp only [vecs, hk, Sum.elim_inr]
        exact congrArg Subtype.val (hbWp j i)

/-- **Proposition 6.2 (Real fusion-ring spectral decomposition of `Gr(𝒞̄) ⊗ ℝ`)**
(`results/half-spin-oddp-n1-contra.md` §6.2, `632c10a`):
for any field `K` of prime characteristic `p` and level `N`, letting `D = Fintype.card (GrIdx p N)`
(which equals `p ^ (N - 1) * (p - 1)` for `1 ≤ N`):
1. `GrAlg K p N ≃ₐ[ℝ] (Fin D → ℝ)` via real characters `χ : Fin D → (GrAlg K p N →ₐ[ℝ] ℝ)`;
2. `x = 0 ↔ ∀ i, χ i x = 0`;
3. `grTrace x = ∑ i, w i * χ i x` with strictly positive weights `w i > 0`;
4. every `ℂ`-algebra homomorphism `φ : GrAlg K p N →+* ℂ` is real-valued on the basis `u_m`
   (specifically `∃ i, ∀ m, φ (basisVec m) = ((χ i (basisVec m) : ℝ) : ℂ)`). -/
theorem n1_contra_prop62 {K : Type*} [Field K] (p N : ℕ) [Fact p.Prime] [CharP K p] :
    let D := Fintype.card (GrIdx p N)
    ∃ (e : GrAlg K p N ≃ₐ[ℝ] (Fin D → ℝ))
      (w : Fin D → ℝ),
      (∀ i, 0 < w i) ∧
      (∀ x, GrAlg.grTrace x = ∑ i, w i * e x i) ∧
      (∀ x, x = 0 ↔ ∀ i, e x i = 0) ∧
      (∀ (φ : GrAlg K p N →ₐ[ℝ] ℂ), ∃ i, ∀ x, φ x = ((e x i : ℝ) : ℂ)) ∧
      (∀ (χ : GrIdx p N → ℂ), χ (grOne p N) = 1 →
        (∀ m n, χ m * χ n = ∑ k : GrIdx p N, ((grStructConst K p N m n k : ℝ) : ℂ) * χ k) →
        ∃ i, ∀ m : GrIdx p N, χ m = ((e (GrAlg.basisVec m) i : ℝ) : ℂ)) := by
  intro D
  let E := EuclideanSpace ℝ (GrIdx p N)
  let toE : GrAlg K p N ≃ₗ[ℝ] E :=
    { toFun := fun x ↦ WithLp.toLp 2 x.toFun
      invFun := fun v ↦ ⟨v.ofLp⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hinner : ∀ x y : GrAlg K p N,
      @inner ℝ E _ (toE x) (toE y) = GrAlg.grTrace (x * y) := fun x y ↦ by
    rw [GrAlg.grTrace_mul_eq_dot, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [dotProduct, star_trivial, toE, LinearEquiv.coe_mk]
    refine Finset.sum_congr rfl fun m _ ↦ mul_comm _ _
  let mulOp : GrAlg K p N → E →ₗ[ℝ] E := fun x ↦
    { toFun := fun v ↦ toE (x * toE.symm v)
      map_add' := fun u v ↦ by simp [mul_add]
      map_smul' := fun r v ↦ by simp [Algebra.mul_smul_comm] }
  have hmulOp_sym : ∀ x, (mulOp x).IsSymmetric := fun x u v ↦ by
    have h1 := hinner (x * toE.symm u) (toE.symm v)
    have h2 := hinner (toE.symm u) (x * toE.symm v)
    simp only [toE.apply_symm_apply] at h1 h2
    change @inner ℝ E _ (toE (x * toE.symm u)) v = @inner ℝ E _ u (toE (x * toE.symm v))
    rw [h1, h2, GrAlg.grTrace_mul_assoc_symm]
  have hmulOp_comm : ∀ x y, mulOp x ∘ₗ mulOp y = mulOp y ∘ₗ mulOp x := fun x y ↦
    LinearMap.ext fun v ↦ by
      simp only [LinearMap.comp_apply, mulOp, LinearMap.coe_mk, AddHom.coe_mk,
        LinearEquiv.symm_apply_apply]
      congr 1; rw [← mul_assoc, mul_comm x y, mul_assoc]
  have hfinE : finrank ℝ E = D := by
    simp [E, D]
  obtain ⟨b, lam, hb⟩ := simultaneous_orth_diag D E hfinE
    (fun m : GrIdx p N ↦ mulOp (GrAlg.basisVec m))
    (fun m ↦ hmulOp_sym _)
    (fun m n ↦ hmulOp_comm _ _)
  -- Extend eigenvalues linearly to all `x ∈ GrAlg K p N`.
  let χ : Fin D → GrAlg K p N → ℝ := fun k x ↦ ∑ m : GrIdx p N, x.toFun m * lam k m
  have hx_exp : ∀ x : GrAlg K p N, x = ∑ m : GrIdx p N, x.toFun m • GrAlg.basisVec m := fun x ↦ by
    ext m
    rw [GrAlg.toFun_sum, Finset.sum_eq_single m]
    · change x.toFun m = x.toFun m * Pi.single (M := fun _ : GrIdx p N ↦ ℝ) m (1 : ℝ) m; simp
    · intro n _ hnm
      change x.toFun n * Pi.single (M := fun _ : GrIdx p N ↦ ℝ) n (1 : ℝ) m = 0
      simp [Pi.single_eq_of_ne hnm.symm]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  have hmul_eig : ∀ (k : Fin D) (x : GrAlg K p N),
      x * toE.symm (b k) = χ k x • toE.symm (b k) := fun k x ↦ by
    conv_lhs => rw [hx_exp x, Finset.sum_mul]
    simp_rw [smul_mul_assoc]
    have hterm : ∀ m : GrIdx p N,
        GrAlg.basisVec m * toE.symm (b k) = lam k m • toE.symm (b k) := fun m ↦ by
      apply toE.injective
      simpa [mulOp, map_smul] using hb k m
    simp_rw [hterm, smul_smul, ← Finset.sum_smul]
    rfl
  have hb_ne : ∀ k : Fin D, toE.symm (b k) ≠ 0 := fun k h0 ↦ by
    have hnorm : ‖b k‖ = 1 := b.orthonormal.1 k
    have hb0 : b k = 0 := by rw [← toE.apply_symm_apply (b k), h0, map_zero]
    rw [hb0, norm_zero] at hnorm; norm_num at hnorm
  have hχ_one : ∀ k : Fin D, χ k 1 = 1 := fun k ↦ by
    have h1 := hmul_eig k 1
    rw [one_mul] at h1
    have hsub : (χ k 1 - 1) • toE.symm (b k) = 0 := by rw [sub_smul, one_smul, ← h1, sub_self]
    rcases smul_eq_zero.mp hsub with h0 | h0
    · linarith
    · exact absurd h0 (hb_ne k)
  have hχ_mul : ∀ (k : Fin D) (x y : GrAlg K p N), χ k (x * y) = χ k x * χ k y := fun k x y ↦ by
    have h1 := hmul_eig k (x * y)
    have h2 : (x * y) * toE.symm (b k) = (χ k x * χ k y) • toE.symm (b k) := by
      rw [mul_assoc, hmul_eig k y, Algebra.mul_smul_comm, hmul_eig k x, smul_smul, mul_comm]
    have hsub : (χ k (x * y) - χ k x * χ k y) • toE.symm (b k) = 0 := by
      rw [sub_smul, ← h1, ← h2, sub_self]
    rcases smul_eq_zero.mp hsub with h0 | h0
    · linarith
    · exact absurd h0 (hb_ne k)
  have hχ_add : ∀ (k : Fin D) (x y : GrAlg K p N), χ k (x + y) = χ k x + χ k y := fun k x y ↦ by
    simp only [χ, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ by change (x.toFun m + y.toFun m) * _ = _; ring
  have hχ_smul : ∀ (k : Fin D) (r : ℝ) (x : GrAlg K p N), χ k (r • x) = r * χ k x := fun k r x ↦ by
    simp only [χ, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ by change (r * x.toFun m) * _ = _; ring
  -- Weights `w k = ⟨toE 1, b k⟩^2`.
  let c : Fin D → ℝ := fun k ↦ @inner ℝ E _ (toE 1) (b k)
  have hone_exp : (1 : GrAlg K p N) = ∑ k : Fin D, c k • toE.symm (b k) := by
    apply toE.injective
    have hrep := (b.sum_repr' (toE 1)).symm
    rw [map_sum]
    simp_rw [map_smul, toE.apply_symm_apply]
    simpa [c, real_inner_comm] using hrep
  have hc_ne : ∀ k : Fin D, c k ≠ 0 := fun k hc0 ↦ by
    have h1 := hχ_one k
    rw [hone_exp] at h1
    have hsum : ∀ s : Finset (Fin D),
        χ k (∑ j ∈ s, c j • toE.symm (b j)) = ∑ j ∈ s, c j * χ k (toE.symm (b j)) := fun s ↦ by
      induction s using Finset.induction with
      | empty =>
        rw [Finset.sum_empty, Finset.sum_empty]
        change ∑ m : GrIdx p N, (0 : ℝ) * lam k m = 0; simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, hχ_add, hχ_smul, ih]
    rw [hsum Finset.univ] at h1
    have horth_χ : ∀ j : Fin D, j ≠ k → χ k (toE.symm (b j)) = 0 := fun j hjk ↦ by
      have hprod := hmul_eig k (toE.symm (b j))
      have hcomm_j : toE.symm (b j) * toE.symm (b k) = toE.symm (b k) * toE.symm (b j) :=
        mul_comm _ _
      have hinner_eq := congrArg (fun z ↦ @inner ℝ E _ (toE z) (b k)) hprod
      rw [map_smul, real_inner_smul_left, toE.apply_symm_apply,
        orthonormal_iff_ite.mp b.orthonormal k k] at hinner_eq
      simp only [↓reduceIte, mul_one] at hinner_eq
      have hinner0 : @inner ℝ E _ (toE (toE.symm (b j) * toE.symm (b k))) (b k) = 0 := by
        rw [hcomm_j, hmul_eig j (toE.symm (b k)), map_smul, real_inner_smul_left,
          toE.apply_symm_apply, orthonormal_iff_ite.mp b.orthonormal j k]
        simp [hjk]
      exact hinner_eq.symm.trans hinner0
    rw [Finset.sum_eq_single k] at h1
    · rw [hc0, zero_mul] at h1; norm_num at h1
    · intro j _ hjk; rw [horth_χ j hjk, mul_zero]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  have htrace : ∀ x : GrAlg K p N, GrAlg.grTrace x = ∑ k : Fin D, (c k ^ 2) * χ k x := fun x ↦ by
    have h1 : GrAlg.grTrace x = @inner ℝ E _ (toE 1) (toE x) := by
      rw [hinner, one_mul]
    rw [h1]
    have hx_one : toE x = ∑ k : Fin D, (c k * χ k x) • b k := by
      calc toE x = toE (x * 1) := by rw [mul_one]
        _ = toE (x * ∑ k : Fin D, c k • toE.symm (b k)) := by rw [← hone_exp]
        _ = ∑ k : Fin D, toE (c k • (x * toE.symm (b k))) := by
            rw [Finset.mul_sum, map_sum]
            refine Finset.sum_congr rfl fun k _ ↦ by rw [Algebra.mul_smul_comm]
        _ = ∑ k : Fin D, (c k * χ k x) • b k := by
            refine Finset.sum_congr rfl fun k _ ↦ by
              rw [hmul_eig k x, smul_smul, map_smul, toE.apply_symm_apply]
    rw [hx_one, inner_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [real_inner_smul_right]
    change c k * χ k x * c k = c k ^ 2 * χ k x
    ring
  -- Build the `ℝ`-algebra isomorphism `e : GrAlg K p N ≃ₐ[ℝ] (Fin D → ℝ)`.
  let toAlg : GrAlg K p N →ₐ[ℝ] (Fin D → ℝ) :=
    { toFun := fun x k ↦ χ k x
      map_one' := funext hχ_one
      map_mul' := fun x y ↦ funext fun k ↦ hχ_mul k x y
      map_zero' := funext fun k ↦ by change ∑ m : GrIdx p N, (0 : ℝ) * lam k m = 0; simp
      map_add' := fun x y ↦ funext fun k ↦ hχ_add k x y
      commutes' := fun r ↦ funext fun k ↦ by
        rw [Algebra.algebraMap_eq_smul_one, hχ_smul, hχ_one, mul_one]; rfl }
  have htoAlg_inj : Function.Injective toAlg := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    have hsq : GrAlg.grTrace (x * x) = 0 := by
      rw [htrace (x * x)]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      have hxk : χ k x = 0 := congrFun hx k
      rw [hχ_mul, hxk, zero_mul, mul_zero]
    rw [GrAlg.grTrace_mul_eq_dot] at hsq
    ext m
    have hle : ∀ n ∈ (Finset.univ : Finset (GrIdx p N)), 0 ≤ x.toFun n * x.toFun n :=
      fun n _ ↦ mul_self_nonneg _
    have hm0 := (Finset.sum_eq_zero_iff_of_nonneg hle).mp hsq m (Finset.mem_univ m)
    exact mul_self_eq_zero.mp hm0
  have _ : FiniteDimensional ℝ (GrAlg K p N) := toE.symm.finiteDimensional
  have hfin_gr : finrank ℝ (GrAlg K p N) = finrank ℝ (Fin D → ℝ) := by
    rw [toE.finrank_eq, hfinE, finrank_fin_fun]
  have htoAlg_bij : Function.Bijective toAlg :=
    ⟨htoAlg_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := toAlg.toLinearMap) hfin_gr).mp htoAlg_inj⟩
  let e : GrAlg K p N ≃ₐ[ℝ] (Fin D → ℝ) := AlgEquiv.ofBijective toAlg htoAlg_bij
  have hAlgHom : ∀ (φ : GrAlg K p N →ₐ[ℝ] ℂ), ∃ i, ∀ x, φ x = ((e x i : ℝ) : ℂ) := by
    intro φ
    let idem : Fin D → GrAlg K p N := fun k ↦ e.symm (Pi.single k 1)
    have hidem_sq : ∀ k, idem k * idem k = idem k := fun k ↦ by
      apply e.injective; rw [map_mul, e.apply_symm_apply]; ext j
      by_cases h : j = k <;> simp [h]
    have hidem_orth : ∀ k j, k ≠ j → idem k * idem j = 0 := fun k j hkj ↦ by
      apply e.injective; rw [map_mul, map_zero, e.apply_symm_apply, e.apply_symm_apply]; ext l
      by_cases h : l = k
      · subst h; simp [hkj]
      · simp [h]
    have hidem_sum : ∑ k : Fin D, idem k = 1 := by
      apply e.injective; rw [map_sum, map_one]; ext j
      simp only [idem, e.apply_symm_apply, Finset.sum_apply, Pi.one_apply]
      rw [Finset.sum_eq_single j]
      · simp
      · intro k _ hkj; simp [Pi.single_eq_of_ne hkj.symm]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    have hφ_idem01 : ∀ k, φ (idem k) = 0 ∨ φ (idem k) = 1 := fun k ↦ by
      have hsq : φ (idem k) * φ (idem k) = φ (idem k) := by rw [← map_mul, hidem_sq]
      have hfac : φ (idem k) * (φ (idem k) - 1) = 0 := by linear_combination hsq
      rcases mul_eq_zero.mp hfac with h0 | h1
      · exact Or.inl h0
      · exact Or.inr (sub_eq_zero.mp h1)
    have hex_k : ∃ i : Fin D, φ (idem i) = 1 := by
      by_contra hno
      push Not at hno
      have h0 : φ (∑ k : Fin D, idem k) = 0 := by
        rw [map_sum]
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        rcases hφ_idem01 k with h | h
        · exact h
        · exact absurd h (hno k)
      rw [hidem_sum, map_one] at h0
      exact one_ne_zero h0
    obtain ⟨i, hi⟩ := hex_k
    refine ⟨i, fun x ↦ ?_⟩
    have hx_idem : x * idem i = (e x i) • idem i := by
      apply e.injective
      rw [map_mul, map_smul, e.apply_symm_apply]
      ext j
      by_cases h : j = i
      · subst h; simp
      · simp [h]
    have h1 := congrArg φ hx_idem
    rw [map_mul, map_smul, hi, mul_one, Algebra.smul_def, mul_one] at h1
    exact h1
  refine ⟨e, fun k ↦ c k ^ 2, fun k ↦ sq_pos_of_ne_zero (hc_ne k), htrace,
    fun x ↦ ⟨fun hx ↦ by rw [hx, map_zero]; intro _; rfl,
      fun h ↦ e.injective (by rw [map_zero]; exact funext h)⟩,
    hAlgHom, ?_⟩
  intro χ hχ1 hχmul
  let φ : GrAlg K p N →ₐ[ℝ] ℂ :=
    { toFun := fun x ↦ ∑ m : GrIdx p N, ((x.toFun m : ℝ) : ℂ) * χ m
      map_one' := by
        change ∑ m : GrIdx p N,
          ((Pi.single (M := fun _ : GrIdx p N ↦ ℝ) (grOne p N) (1 : ℝ) m : ℝ) : ℂ) * χ m = 1
        rw [Finset.sum_eq_single (grOne p N)]
        · simp [hχ1]
        · intro m _ hm; simp [Pi.single_eq_of_ne hm]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      map_mul' := fun x y ↦ by
        change ∑ k : GrIdx p N,
            ((∑ m, ∑ n, x.toFun m * y.toFun n * grStructConst K p N m n k : ℝ) : ℂ) * χ k =
          (∑ m, ((x.toFun m : ℝ) : ℂ) * χ m) * (∑ n, ((y.toFun n : ℝ) : ℂ) * χ n)
        simp_rw [Complex.ofReal_sum, Complex.ofReal_mul, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        conv_lhs => arg 2; ext m; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
        have hmul := hχmul m n
        calc ∑ k : GrIdx p N, (x.toFun m : ℂ) * (y.toFun n : ℂ) *
              (grStructConst K p N m n k : ℂ) * χ k
            = (x.toFun m : ℂ) * (y.toFun n : ℂ) *
                ∑ k : GrIdx p N, (grStructConst K p N m n k : ℂ) * χ k := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun k _ ↦ by ring
          _ = (x.toFun m : ℂ) * (y.toFun n : ℂ) * (χ m * χ n) := by rw [hmul]
          _ = (x.toFun m : ℂ) * χ m * ((y.toFun n : ℂ) * χ n) := by ring
      map_zero' := by
        change ∑ m : GrIdx p N, (((0 : ℝ) : ℂ) * χ m) = 0
        simp
      map_add' := fun x y ↦ by
        change ∑ m, (((x.toFun m + y.toFun m : ℝ) : ℂ) * χ m) = _
        simp_rw [Complex.ofReal_add, add_mul, Finset.sum_add_distrib]
      commutes' := fun r ↦ by
        change ∑ m,
          ((r * Pi.single (M := fun _ : GrIdx p N ↦ ℝ) (grOne p N) (1 : ℝ) m : ℝ) : ℂ) *
            χ m = (r : ℂ)
        rw [Finset.sum_eq_single (grOne p N)]
        · simp [hχ1]
        · intro m _ hm; simp [Pi.single_eq_of_ne hm]
        · intro hm; exact absurd (Finset.mem_univ _) hm }
  obtain ⟨i, hi⟩ := hAlgHom φ
  refine ⟨i, fun m ↦ ?_⟩
  have hm := hi (GrAlg.basisVec m)
  have hφm : φ (GrAlg.basisVec m) = χ m := by
    change ∑ n : GrIdx p N,
      ((Pi.single (M := fun _ : GrIdx p N ↦ ℝ) m (1 : ℝ) n : ℝ) : ℂ) * χ n = χ m
    rw [Finset.sum_eq_single m]
    · simp
    · intro n _ hn; simp [Pi.single_eq_of_ne hn]
    · intro hm'; exact absurd (Finset.mem_univ _) hm'
  exact hφm.symm.trans hm

/-- Image of a finite-dimensional endomorphism in `GrAlg K p N` via its non-`p`-divisible
Jordan block multiplicities. -/
noncomputable def grClass {K M : Type*} [Field K] [AddCommGroup M] [Module K M]
    [FiniteDimensional K M] (p N : ℕ) (u : Module.End K M) : GrAlg K p N :=
  ⟨fun m ↦ (blockCount u m.1.1 : ℝ)⟩

/-- Half-spin difference `δ(d) = [Λ^ev(J_d)] - [Λ^odd(J_d)]` in `GrAlg K p N`. -/
noncomputable def grDelta (K : Type*) [Field K] (p N d : ℕ) : GrAlg K p N :=
  grClass p N (extEven (jordanBlock K d)) - grClass p N (extOdd (jordanBlock K d))

private lemma grClass_conj {K M₁ M₂ : Type*} [Field K]
    [AddCommGroup M₁] [Module K M₁] [FiniteDimensional K M₁]
    [AddCommGroup M₂] [Module K M₂] [FiniteDimensional K M₂]
    (p N : ℕ) {f : Module.End K M₁} {g : Module.End K M₂}
    (e : M₁ ≃ₗ[K] M₂) (he : ∀ x, e (f x) = g (e x)) :
    grClass p N f = grClass p N g := by
  ext m; change (blockCount f m.1.1 : ℝ) = (blockCount g m.1.1 : ℝ)
  rw [blockCount_conj' f g e he m.1.1]

private lemma grClass_piMap {K : Type*} [Field K] {ι : Type*} [Fintype ι]
    {P : ι → Type*} [∀ i, AddCommGroup (P i)] [∀ i, Module K (P i)]
    [∀ i, FiniteDimensional K (P i)] (p N : ℕ) (f : ∀ i, Module.End K (P i)) :
    grClass p N (LinearMap.piMap f) = ∑ i : ι, grClass p N (f i) := by
  classical
  ext m
  rw [GrAlg.toFun_sum]
  change (blockCount (LinearMap.piMap f) m.1.1 : ℝ) = ∑ i : ι, (blockCount (f i) m.1.1 : ℝ)
  rw [blockCount_piMap, Nat.cast_sum]

private lemma grClass_tensorMap {K M₁ M₂ : Type*} [Field K]
    [AddCommGroup M₁] [Module K M₁] [FiniteDimensional K M₁]
    [AddCommGroup M₂] [Module K M₂] [FiniteDimensional K M₂]
    (p N : ℕ) [Fact p.Prime] [CharP K p]
    {f : Module.End K M₁} {g : Module.End K M₂}
    (hf : (f - 1) ^ (p ^ N) = 0) (hg : (g - 1) ^ (p ^ N) = 0) :
    grClass p N (TensorProduct.map f g) = grClass p N f * grClass p N g := by
  ext k
  have hf_unip : IsUnipotent f := ⟨p ^ N, hf⟩
  have hg_unip : IsUnipotent g := ⟨p ^ N, hg⟩
  have h1 := GrAlg.blockCount_tensor_expand_grIdx (K := K) (p := p) (N := N) hf hg_unip k
  have h2 : ∀ r : GrIdx p N,
      blockCount (TensorProduct.map (jordanBlock K r.1.1) g) k.1.1 =
      ∑ s : GrIdx p N, blockCount g s.1.1 *
        blockCount (TensorProduct.map (jordanBlock K r.1.1) (jordanBlock K s.1.1)) k.1.1 :=
    fun r ↦ by
    rw [blockCount_tensor_comm,
      GrAlg.blockCount_tensor_expand_grIdx (K := K) (p := p) (N := N) hg
        (isUnipotent_jordanBlock K r.1.1) k]
    refine Finset.sum_congr rfl fun s _ ↦ by rw [blockCount_tensor_comm]
  change (blockCount (TensorProduct.map f g) k.1.1 : ℝ) =
    ∑ m : GrIdx p N, ∑ n : GrIdx p N,
      (blockCount f m.1.1 : ℝ) * (blockCount g n.1.1 : ℝ) * grStructConst K p N m n k
  rw [h1]
  simp_rw [h2, Finset.mul_sum, Nat.cast_sum, Nat.cast_mul, grStructConst]
  refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ by ring

private lemma sub_one_pow_prime_pow_extMap {K M : Type*} [Field K]
    [AddCommGroup M] [Module K M] (p N : ℕ) [Fact p.Prime] [CharP K p]
    {f : Module.End K M} (hf : (f - 1) ^ (p ^ N) = 0) (r : ℕ) :
    (extMap r f - 1) ^ (p ^ N) = 0 := by
  rw [sub_one_pow_prime_pow p _ N, extMap_pow]
  have hfp : f ^ (p ^ N) = 1 := by
    have := sub_one_pow_prime_pow p f N; rw [hf] at this; exact sub_eq_zero.mp this.symm
  rw [hfp, extMap_one, sub_self]

private lemma sub_one_pow_prime_pow_piMap {K : Type*} [Field K] {ι : Type*}
    {P : ι → Type*} [∀ i, AddCommGroup (P i)] [∀ i, Module K (P i)]
    (p N : ℕ) [Fact p.Prime] [CharP K p] {f : ∀ i, Module.End K (P i)}
    (hf : ∀ i, (f i - 1) ^ (p ^ N) = 0) :
    (LinearMap.piMap f - 1) ^ (p ^ N) = 0 := by
  have hpow : ∀ t (v : ∀ i, P i) (i : ι),
      (((LinearMap.piMap f - 1 : Module.End K (∀ j, P j)) ^ t) v) i =
        (((f i - 1 : Module.End K (P i)) ^ t) (v i)) := fun t ↦ by
    induction t with
    | zero => intro v i; rfl
    | succ t ih =>
      intro v i; rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply]
      change f i ((((LinearMap.piMap f - 1 : Module.End K (∀ j, P j)) ^ t) v) i) -
          (((LinearMap.piMap f - 1 : Module.End K (∀ j, P j)) ^ t) v) i = _
      rw [ih]; rfl
  apply LinearMap.ext; intro v; funext i; rw [hpow, hf i]; rfl

private lemma grClass_extEven_sub_extOdd_eq_altSum {K M : Type*} [Field K]
    [AddCommGroup M] [Module K M] [FiniteDimensional K M]
    (p N : ℕ) [Fact p.Prime] [CharP K p] (f : Module.End K M) :
    grClass p N (extEven f) - grClass p N (extOdd f) =
      ∑ r ∈ Finset.range (finrank K M + 1), ((-1 : ℝ) ^ r) • grClass p N (extMap r f) := by
  classical
  rw [extEven, extOdd, grClass_piMap, grClass_piMap]
  have hsum_ev :
      (∑ r : {r : Fin (finrank K M + 1) // Even r.1}, grClass p N (extMap r.1.1 f)) =
      ∑ r ∈ (Finset.range (finrank K M + 1)).filter Even, grClass p N (extMap r f) :=
    Finset.sum_bij (fun r _ ↦ r.1.1)
      (fun r _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_range.mpr r.1.2, r.2⟩)
      (fun r₁ _ r₂ _ h ↦ Subtype.ext (Fin.ext h))
      (fun k hk ↦ ⟨⟨⟨k, Finset.mem_range.mp (Finset.mem_filter.mp hk).1⟩,
        (Finset.mem_filter.mp hk).2⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ ↦ rfl)
  have hsum_odd :
      (∑ r : {r : Fin (finrank K M + 1) // Odd r.1}, grClass p N (extMap r.1.1 f)) =
      ∑ r ∈ (Finset.range (finrank K M + 1)).filter (fun k ↦ ¬ Even k), grClass p N (extMap r f) :=
    Finset.sum_bij (fun r _ ↦ r.1.1)
      (fun r _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_range.mpr r.1.2,
        Nat.not_even_iff_odd.mpr r.2⟩)
      (fun r₁ _ r₂ _ h ↦ Subtype.ext (Fin.ext h))
      (fun k hk ↦ ⟨⟨⟨k, Finset.mem_range.mp (Finset.mem_filter.mp hk).1⟩,
        Nat.not_even_iff_odd.mp (Finset.mem_filter.mp hk).2⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ ↦ rfl)
  rw [hsum_ev, hsum_odd, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  by_cases hev : Even r
  · simp [hev, hev.neg_one_pow]
  · have hodd : Odd r := Nat.not_even_iff_odd.mp hev
    simp [hev, hodd.neg_one_pow]

private lemma grClass_extEven_sub_extOdd_prodMap {K M₁ M₂ : Type*} [Field K]
    [AddCommGroup M₁] [Module K M₁] [FiniteDimensional K M₁]
    [AddCommGroup M₂] [Module K M₂] [FiniteDimensional K M₂]
    (p N : ℕ) [Fact p.Prime] [CharP K p]
    {f : Module.End K M₁} {g : Module.End K M₂}
    (hf : (f - 1) ^ (p ^ N) = 0) (hg : (g - 1) ^ (p ^ N) = 0) :
    grClass p N (extEven (LinearMap.prodMap f g)) - grClass p N (extOdd (LinearMap.prodMap f g)) =
      (grClass p N (extEven f) - grClass p N (extOdd f)) *
        (grClass p N (extEven g) - grClass p N (extOdd g)) := by
  rw [grClass_extEven_sub_extOdd_eq_altSum p N (LinearMap.prodMap f g),
    grClass_extEven_sub_extOdd_eq_altSum p N f,
    grClass_extEven_sub_extOdd_eq_altSum p N g]
  have hprod_dim : finrank K (M₁ × M₂) = finrank K M₁ + finrank K M₂ := Module.finrank_prod
  rw [hprod_dim, Finset.sum_mul]
  simp_rw [Finset.mul_sum, smul_mul_assoc, mul_smul_comm, smul_smul]
  -- Group `(a, b)` by `r = a + b`.
  have hgr_r : ∀ r : ℕ, grClass p N (extMap r (LinearMap.prodMap f g)) =
      ∑ i : Fin (r + 1), grClass p N (extMap i.1 f) * grClass p N (extMap (r - i.1) g) := fun r ↦ by
    ext m
    rw [GrAlg.toFun_sum]
    have hbc : blockCount (extMap r (LinearMap.prodMap f g)) m.1.1 =
        ∑ i : Fin (r + 1),
          blockCount (TensorProduct.map (extMap i.1 f) (extMap (r - i.1) g)) m.1.1 :=
      blockCount_extMap_prodMap f g r m.1.1
    change (blockCount (extMap r (LinearMap.prodMap f g)) m.1.1 : ℝ) = _
    rw [hbc, Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← grClass_tensorMap p N (sub_one_pow_prime_pow_extMap p N hf i.1)
      (sub_one_pow_prime_pow_extMap p N hg (r - i.1))]
    rfl
  simp_rw [hgr_r, Finset.smul_sum]
  -- Reindex double sum over `range (d₁ + 1) × range (d₂ + 1)` vs `(r, i)` with `r ≤ d₁ + d₂`.
  have hvan1 : ∀ a, finrank K M₁ < a → grClass p N (extMap a f) = 0 := fun a ha ↦ by
    ext m; exact Nat.cast_eq_zero.mpr (blockCount_extMap_of_finrank_lt f ha m.1.1)
  have hvan2 : ∀ b, finrank K M₂ < b → grClass p N (extMap b g) = 0 := fun b hb ↦ by
    ext m; exact Nat.cast_eq_zero.mpr (blockCount_extMap_of_finrank_lt g hb m.1.1)
  rw [← Finset.sum_product']
  let S₁ := Finset.sigma (Finset.range (finrank K M₁ + finrank K M₂ + 1))
    (fun r ↦ (Finset.univ : Finset (Fin (r + 1))))
  let S₁' := S₁.filter (fun y ↦ y.2.1 ≤ finrank K M₁ ∧ y.1 - y.2.1 ≤ finrank K M₂)
  let S₂ := Finset.range (finrank K M₁ + 1) ×ˢ Finset.range (finrank K M₂ + 1)
  have hsig : ∑ r ∈ Finset.range (finrank K M₁ + finrank K M₂ + 1),
        ∑ i : Fin (r + 1), ((-1 : ℝ) ^ r) •
          (grClass p N (extMap i.1 f) * grClass p N (extMap (r - i.1) g)) =
      ∑ y ∈ S₁, ((-1 : ℝ) ^ y.1) •
        (grClass p N (extMap y.2.1 f) * grClass p N (extMap (y.1 - y.2.1) g)) :=
    (Finset.sum_sigma (Finset.range (finrank K M₁ + finrank K M₂ + 1))
      (fun r ↦ (Finset.univ : Finset (Fin (r + 1))))
      (fun y : Σ r : ℕ, Fin (r + 1) ↦
        ((-1 : ℝ) ^ y.1) •
          (grClass p N (extMap y.2.1 f) * grClass p N (extMap (y.1 - y.2.1) g)))).symm
  rw [hsig]
  have hfilt : ∑ y ∈ S₁, ((-1 : ℝ) ^ y.1) •
        (grClass p N (extMap y.2.1 f) * grClass p N (extMap (y.1 - y.2.1) g)) =
      ∑ y ∈ S₁', ((-1 : ℝ) ^ y.1) •
        (grClass p N (extMap y.2.1 f) * grClass p N (extMap (y.1 - y.2.1) g)) := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun y hy hnot ↦ ?_
    rw [Finset.mem_filter] at hnot
    push Not at hnot
    have hnot' := hnot hy
    by_cases h1 : y.2.1 ≤ finrank K M₁
    · have h2 : finrank K M₂ < y.1 - y.2.1 := by have := hnot' h1; omega
      rw [hvan2 _ h2, mul_zero, smul_zero]
    · rw [hvan1 _ (by omega), zero_mul, smul_zero]
  rw [hfilt]
  refine (Finset.sum_bij (s := S₂) (t := S₁')
    (fun x _ ↦ (⟨x.1 + x.2, ⟨x.1, by omega⟩⟩ : Σ r : ℕ, Fin (r + 1))) ?_ ?_ ?_ ?_).symm
  · intro x hx
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hx
    rw [Finset.mem_filter, Finset.mem_sigma, Finset.mem_range]
    dsimp only
    refine ⟨⟨by omega, Finset.mem_univ _⟩, by omega, by omega⟩
  · intro x₁ _ x₂ _ hEq
    have hsum : x₁.1 + x₁.2 = x₂.1 + x₂.2 := congrArg Sigma.fst hEq
    have hfst : x₁.1 = x₂.1 := by
      have hheq := congrArg (fun z : Σ r : ℕ, Fin (r + 1) ↦ z.2.1) hEq
      exact hheq
    exact Prod.ext hfst (by omega)
  · intro y hy
    rw [Finset.mem_filter, Finset.mem_sigma, Finset.mem_range] at hy
    refine ⟨(y.2.1, y.1 - y.2.1),
      Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩, ?_⟩
    have hle : y.2.1 ≤ y.1 := Nat.lt_succ_iff.mp y.2.2
    exact Sigma.ext (Nat.add_sub_of_le hle) ((Fin.heq_ext_iff (by dsimp only; omega)).mpr rfl)
  · intro x _
    dsimp only
    rw [Nat.add_sub_cancel_left, pow_add]

private lemma grClass_extEven_sub_extOdd_piMap {K : Type*} [Field K]
    (p N : ℕ) [Fact p.Prime] [CharP K p] {k : ℕ} (d : Fin k → ℕ)
    (hd : ∀ i, d i ≤ p ^ N) :
    grClass p N (extEven (LinearMap.piMap fun i : Fin k ↦ jordanBlock K (d i))) -
      grClass p N (extOdd (LinearMap.piMap fun i : Fin k ↦ jordanBlock K (d i))) =
    ∏ i : Fin k, grDelta K p N (d i) := by
  induction k with
  | zero =>
    rw [Finset.univ_eq_empty, Finset.prod_empty]
    have hfin : finrank K (∀ i : Fin 0, Fin (d i) → K) = 0 := by
      rw [Module.finrank_pi_fintype]; simp
    rw [grClass_extEven_sub_extOdd_eq_altSum, hfin, Finset.sum_range_one]
    ext m
    change ((1 : ℝ) * (blockCount (extMap 0 (LinearMap.piMap fun i : Fin 0 ↦ jordanBlock K (d i)))
      m.1.1 : ℝ)) = Pi.single (M := fun _ : GrIdx p N ↦ ℝ) (grOne p N) (1 : ℝ) m
    rw [one_mul, blockCount_extMap_zero]
    by_cases hm : m = grOne p N
    · subst hm; simp [grOne]
    · have hne : m.1.1 ≠ 1 := fun hEq ↦ hm (Subtype.ext (Fin.ext hEq))
      simp [hm, hne]
  | succ k ih =>
    let u0 := jordanBlock K (d 0)
    let uRest := LinearMap.piMap fun i : Fin k ↦ jordanBlock K (d i.succ)
    let e : (∀ i : Fin (k + 1), Fin (d i) → K) ≃ₗ[K]
        ((Fin (d 0) → K) × (∀ i : Fin k, Fin (d i.succ) → K)) :=
      { toFun := fun v ↦ (v 0, fun i ↦ v i.succ)
        invFun := fun p' i ↦ Fin.cases p'.1 p'.2 i
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        left_inv := fun v ↦ funext fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i
        right_inv := fun _ ↦ rfl }
    have he : ∀ v, e (LinearMap.piMap (fun i : Fin (k + 1) ↦ jordanBlock K (d i)) v) =
        LinearMap.prodMap u0 uRest (e v) := fun _ ↦ rfl
    have hev : grClass p N (extEven (LinearMap.piMap fun i : Fin (k + 1) ↦ jordanBlock K (d i))) =
        grClass p N (extEven (LinearMap.prodMap u0 uRest)) := by
      ext m; change (blockCount _ m.1.1 : ℝ) = (blockCount _ m.1.1 : ℝ)
      rw [blockCount_extEven_conj e he m.1.1]
    have hodd : grClass p N (extOdd (LinearMap.piMap fun i : Fin (k + 1) ↦ jordanBlock K (d i))) =
        grClass p N (extOdd (LinearMap.prodMap u0 uRest)) := by
      ext m; change (blockCount _ m.1.1 : ℝ) = (blockCount _ m.1.1 : ℝ)
      rw [blockCount_extOdd_conj e he m.1.1]
    have hu0 : (u0 - 1) ^ (p ^ N) = 0 := by
      rw [jordanBlock_sub_one]; exact shift_pow_ge_zero (d 0) (p ^ N) (hd 0)
    have huRest : (uRest - 1) ^ (p ^ N) = 0 :=
      sub_one_pow_prime_pow_piMap p N fun i ↦ by
        rw [jordanBlock_sub_one]; exact shift_pow_ge_zero (d i.succ) (p ^ N) (hd i.succ)
    rw [hev, hodd, grClass_extEven_sub_extOdd_prodMap p N hu0 huRest,
      Fin.prod_univ_succ, ← ih (fun i ↦ d i.succ) (fun i ↦ hd i.succ)]
    rfl

/-- **Corollary 6.3 (Q12 level-`N` equivalence)** (`results/half-spin-oddp-n1-contra.md` §6.3,
`632c10a`): for every odd prime `p`, field `K` of characteristic `p`, and level `1 ≤ N`,
`∏_{d even, 1 ≤ d ≤ p^N} δ(d) ≠ 0` in `Gr(𝒞̄)` at level `N` holds if and only if
`Λ^ev(L) ≇ Λ^odd(L)` for every all-even Lagrangian `L = ⨁ J_{d_i}` at level `N`
(`1 ≤ d_i ≤ p^N`, `Even (d_i)`, `2 ≤ ∑ d_i`). -/
theorem n1_contra_cor63 {K : Type*} [Field K] (p N : ℕ) [Fact p.Prime] [CharP K p]
    (hp_odd : Odd p) (hN : 1 ≤ N) :
    (∏ d ∈ (Finset.Icc 1 (p ^ N)).filter Even, grDelta K p N d) ≠ 0 ↔
      ∀ (k : ℕ) (d : Fin k → ℕ),
        (∀ i, 1 ≤ d i) → (∀ i, d i ≤ p ^ N) → (∀ i, Even (d i)) →
        2 ≤ ∑ i : Fin k, d i →
        let u : Module.End K (∀ i : Fin k, Fin (d i) → K) :=
          LinearMap.piMap fun i ↦ jordanBlock K (d i)
        ¬ ∃ e : ExtEven K (∀ i : Fin k, Fin (d i) → K) ≃ₗ[K]
            ExtOdd K (∀ i : Fin k, Fin (d i) → K),
          ∀ x, e (extEven u x) = extOdd u (e x) := by
  classical
  have hp : p.Prime := Fact.out
  have hp3 : 3 ≤ p := by obtain ⟨t, ht⟩ := hp_odd; have := hp.two_le; omega
  have hpN3 : 3 ≤ p ^ N := le_trans hp3 (Nat.le_self_pow (by omega) p)
  have hndvd2 : ¬ p ∣ 2 := fun h ↦ by have := Nat.le_of_dvd (by decide) h; omega
  obtain ⟨e, _, _, _, he_zero, _, _⟩ := n1_contra_prop62 (K := K) p N
  constructor
  · intro hprod k d hd1 hdle hdeven _ u
    -- Find a real character `χ_i` nonvanishing on the full product, hence on every `δ(d_j)`.
    have hex_i : ∃ i, e (∏ m ∈ (Finset.Icc 1 (p ^ N)).filter Even, grDelta K p N m) i ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hprod ((he_zero _).mpr hall)
    obtain ⟨i, hi⟩ := hex_i
    rw [map_prod, Finset.prod_apply] at hi
    have hχ_all : ∀ m, 1 ≤ m → m ≤ p ^ N → Even m → e (grDelta K p N m) i ≠ 0 :=
      fun m hm1 hmle hmev h0 ↦
        hi (Finset.prod_eq_zero (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hm1, hmle⟩, hmev⟩) h0)
    rintro ⟨eqv, heqv⟩
    have hgr_eq : grClass p N (extEven u) = grClass p N (extOdd u) := grClass_conj p N eqv heqv
    have hdiff0 : grClass p N (extEven u) - grClass p N (extOdd u) = 0 := sub_eq_zero.mpr hgr_eq
    rw [grClass_extEven_sub_extOdd_piMap p N d hdle] at hdiff0
    have hval0 : e (∏ j : Fin k, grDelta K p N (d j)) i = 0 := by rw [hdiff0, map_zero]; rfl
    rw [map_prod, Finset.prod_apply] at hval0
    obtain ⟨j, _, hj0⟩ := Finset.prod_eq_zero_iff.mp hval0
    exact hχ_all (d j) (hd1 j) (hdle j) (hdeven j) hj0
  · intro hsep hprod0
    let S : Finset ℕ := (Finset.Icc 1 (p ^ N)).filter Even
    let eqS : Fin S.card ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
    let d : Fin S.card → ℕ := fun i ↦ (eqS i).1
    have hd1 : ∀ i, 1 ≤ d i := fun i ↦ (Finset.mem_Icc.mp (Finset.mem_filter.mp (eqS i).2).1).1
    have hdle : ∀ i, d i ≤ p ^ N := fun i ↦ (Finset.mem_Icc.mp (Finset.mem_filter.mp (eqS i).2).1).2
    have hdeven : ∀ i, Even (d i) := fun i ↦ (Finset.mem_filter.mp (eqS i).2).2
    have h2mem : (2 : ℕ) ∈ S :=
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ⟨1, rfl⟩⟩
    let i2 : Fin S.card := eqS.symm ⟨2, h2mem⟩
    have hd_i2 : d i2 = 2 := by simp [d, i2]
    have hsum2 : 2 ≤ ∑ i : Fin S.card, d i :=
      calc 2 = d i2 := hd_i2.symm
        _ ≤ ∑ i : Fin S.card, d i :=
          Finset.single_le_sum (f := d) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i2)
    let u : Module.End K (∀ i : Fin S.card, Fin (d i) → K) :=
      LinearMap.piMap fun i ↦ jordanBlock K (d i)
    have hu_pow : (u - 1) ^ (p ^ N) = 0 :=
      sub_one_pow_prime_pow_piMap p N fun i ↦ by
        rw [jordanBlock_sub_one]; exact shift_pow_ge_zero (d i) (p ^ N) (hdle i)
    have hu_unip : IsUnipotent u := ⟨p ^ N, hu_pow⟩
    have hnot_Ip : ¬ InIp p u := by
      intro hin
      have h0 := hin 2 hndvd2
      rw [blockCount_piMap] at h0
      have hle : blockCount (jordanBlock K (d i2)) 2 ≤
          ∑ i : Fin S.card, blockCount (jordanBlock K (d i)) 2 :=
        Finset.single_le_sum (f := fun i : Fin S.card ↦ blockCount (jordanBlock K (d i)) 2)
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i2)
      rw [hd_i2, blockCount_jordanBlock K (by omega : 1 ≤ 2) 2] at hle
      simp at hle
      omega
    have hprod_d : ∏ i : Fin S.card, grDelta K p N (d i) = 0 := by
      have hbij : ∏ i : Fin S.card, grDelta K p N (d i) = ∏ m ∈ S, grDelta K p N m := by
        rw [← Finset.prod_coe_sort S]
        exact Equiv.prod_comp eqS (fun x : S ↦ grDelta K p N x.1)
      rw [hbij]; exact hprod0
    have hgr_eq : grClass p N (extEven u) = grClass p N (extOdd u) := by
      have hsub := grClass_extEven_sub_extOdd_piMap (K := K) p N d hdle
      rw [hprod_d] at hsub
      exact sub_eq_zero.mp hsub
    have hsame : SameModIp p (extEven u) (extOdd u) := by
      intro c hc
      by_cases hc0 : c = 0
      · subst hc0; exact absurd (dvd_zero p) hc
      · by_cases hcle : c ≤ p ^ N
        · let m : GrIdx p N := ⟨⟨c, Nat.lt_succ_of_le hcle⟩, Nat.pos_of_ne_zero hc0, hc⟩
          have hreal := congrArg (fun x : GrAlg K p N ↦ x.toFun m) hgr_eq
          exact Nat.cast_injective hreal
        · have hgt : p ^ N < c := Nat.lt_of_not_ge hcle
          have hev_pow : (extEven u - 1) ^ (p ^ N) = 0 :=
            sub_one_pow_prime_pow_piMap p N fun r ↦ sub_one_pow_prime_pow_extMap p N hu_pow r.1.1
          have hodd_pow : (extOdd u - 1) ^ (p ^ N) = 0 :=
            sub_one_pow_prime_pow_piMap p N fun r ↦ sub_one_pow_prime_pow_extMap p N hu_pow r.1.1
          rw [blockCount_eq_zero_of_sub_one_pow_eq_zero hev_pow hgt,
            blockCount_eq_zero_of_sub_one_pow_eq_zero hodd_pow hgt]
    have hall_bc : ∀ c, blockCount (extEven u) c = blockCount (extOdd u) c :=
      (prop61_halfSpin_iff_sameModIp p hu_unip hnot_Ip).mpr hsame
    exact hsep S.card d hd1 hdle hdeven hsum2
      (exists_linearEquiv_of_blockCount_eq (isUnipotent_extEven (K := K) p hu_unip)
        (isUnipotent_extOdd (K := K) p hu_unip) hall_bc)

end GreenRingAndQ12

/-! ### 3. `J_1`-Algebra Corollaries (`n1-contra.md` §7.2) -/

section J1AlgebraCorollaries

variable {K : Type*} [Field K]

private lemma n1_extOdd_left_zero_of_prodMap {A B : Type*}
    [AddCommGroup A] [Module K A] [FiniteDimensional K A]
    [AddCommGroup B] [Module K B] [FiniteDimensional K B]
    {f : Module.End K A} {g : Module.End K B}
    (hf : IsUnipotent f) (hg : IsUnipotent g)
    (hfg0 : n1 (extOdd (LinearMap.prodMap f g)) = 0) :
    n1 (extOdd f) = 0 := by
  rw [n1, extOdd, blockCount_piMap]
  refine Finset.sum_eq_zero fun r _ ↦ ?_
  have hr_le : r.1.1 ≤ finrank K (A × B) := by
    rw [Module.finrank_prod]; have := r.1.2; omega
  have hprod_r0 : n1 (extMap r.1.1 (LinearMap.prodMap f g)) = 0 := by
    rw [n1, extOdd, blockCount_piMap] at hfg0
    let r' : {k : Fin (finrank K (A × B) + 1) // Odd k.1} :=
      ⟨⟨r.1.1, Nat.lt_succ_of_le hr_le⟩, r.2⟩
    have hle : blockCount (extMap r'.1.1 (LinearMap.prodMap f g)) 1 ≤
        ∑ k : {k : Fin (finrank K (A × B) + 1) // Odd k.1},
          blockCount (extMap k.1.1 (LinearMap.prodMap f g)) 1 :=
      Finset.single_le_sum
        (f := fun k : {k : Fin (finrank K (A × B) + 1) // Odd k.1} ↦
          blockCount (extMap k.1.1 (LinearMap.prodMap f g)) 1)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ r')
    exact Nat.eq_zero_of_le_zero (hfg0 ▸ hle)
  have hinj := j1ExtProdMap_injective hf hg r.1.1
  have hle_tot := LinearMap.finrank_le_finrank_of_injective hinj
  rw [Module.finrank_pi_fintype, finrank_j1Quot_eq_n1, hprod_r0] at hle_tot
  let iLast : Fin (r.1.1 + 1) := ⟨r.1.1, Nat.lt_succ_self r.1.1⟩
  have hterm_le : finrank K (j1ExtQuot f r.1.1 ⊗[K] j1ExtQuot g 0) ≤
      ∑ i : Fin (r.1.1 + 1), finrank K (j1ExtQuot f i.1 ⊗[K] j1ExtQuot g (r.1.1 - i.1)) := by
    have h1 := Finset.single_le_sum
      (f := fun i : Fin (r.1.1 + 1) ↦ finrank K (j1ExtQuot f i.1 ⊗[K] j1ExtQuot g (r.1.1 - i.1)))
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ iLast)
    have hsub : r.1.1 - r.1.1 = 0 := Nat.sub_self _
    have hcast : ∀ n, n = r.1.1 - r.1.1 →
        finrank K (j1ExtQuot f r.1.1 ⊗[K] j1ExtQuot g n) ≤
        ∑ i : Fin (r.1.1 + 1),
          finrank K (j1ExtQuot f i.1 ⊗[K] j1ExtQuot g (r.1.1 - i.1)) := by
      rintro _ rfl; exact h1
    exact hcast 0 hsub.symm
  rw [Module.finrank_tensorProduct, finrank_j1Quot_eq_n1,
    (j1ExtQuot_poincare_duality hg).2.1, mul_one] at hterm_le
  exact Nat.eq_zero_of_le_zero (le_trans hterm_le hle_tot)

/-- **Corollary 1 of §7.2 (`(S)` is hereditary)** (`results/half-spin-oddp-n1-contra.md` §7.2,
`632c10a`): if `n_1(Λ^odd(L₁ ⊕ L₂)) = 0`, then `n_1(Λ^odd L₁) = 0` and `n_1(Λ^odd L₂) = 0`. -/
theorem n1_contra_sec72_hereditary {M₁ M₂ : Type*}
    [AddCommGroup M₁] [Module K M₁] [FiniteDimensional K M₁]
    [AddCommGroup M₂] [Module K M₂] [FiniteDimensional K M₂]
    {u₁ : Module.End K M₁} {u₂ : Module.End K M₂}
    (hu₁ : IsUnipotent u₁) (hu₂ : IsUnipotent u₂)
    (h0 : n1 (extOdd (LinearMap.prodMap u₁ u₂)) = 0) :
    n1 (extOdd u₁) = 0 ∧ n1 (extOdd u₂) = 0 := by
  refine ⟨n1_extOdd_left_zero_of_prodMap hu₁ hu₂ h0, ?_⟩
  have hswap : n1 (extOdd (LinearMap.prodMap u₂ u₁)) = 0 := by
    rw [n1, blockCount_extOdd_conj (f := LinearMap.prodMap u₂ u₁) (g := LinearMap.prodMap u₁ u₂)
      (LinearEquiv.prodComm K M₂ M₁) (fun _ ↦ rfl) 1]
    exact h0
  exact n1_extOdd_left_zero_of_prodMap hu₂ hu₁ hswap

/-- Helper: any finite-dimensional vector space over a field carrying a nondegenerate alternating
bilinear form has even dimension. -/
private theorem finrank_even_of_isPerfPair_alt :
    ∀ (n : ℕ) (V : Type*) [AddCommGroup V] [Module K V] [FiniteDimensional K V],
      finrank K V = n →
      ∀ (B : V →ₗ[K] V →ₗ[K] K), B.IsPerfPair → (∀ v, B v v = 0) → Even n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro V _ _ _ hfin B hperf halt
    have hskew : ∀ x y, B x y = -B y x := fun x y ↦ by
      have h0 := halt (x + y)
      rw [map_add (B (x + y)) x y, map_add B x y, LinearMap.add_apply, LinearMap.add_apply,
        halt x, halt y, zero_add, add_zero] at h0
      exact eq_neg_of_add_eq_zero_right h0
    by_cases hn0 : n = 0
    · subst hn0; exact ⟨0, rfl⟩
    · have hpos : 0 < finrank K V := by omega
      obtain ⟨e, he_ne⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hpos
      have hex_f : ∃ f : V, B e f ≠ 0 := by
        by_contra hall
        push Not at hall
        have hBe0 : B e = 0 := LinearMap.ext hall
        have := hperf.bijective_left.1 (hBe0.trans (map_zero B).symm)
        exact he_ne this
      obtain ⟨f', hf'⟩ := hex_f
      set f : V := (B e f')⁻¹ • f'
      have hBef : B e f = 1 := by simp [f, inv_mul_cancel₀ hf']
      have hBfe : B f e = -1 := by rw [hskew f e, hBef]
      clear_value f
      let W : Submodule K V := LinearMap.ker (B e) ⊓ LinearMap.ker (B f)
      have hdim_decomp : ∀ v : V,
          v - (B v f) • e + (B v e) • f ∈ W := fun v ↦ by
        refine ⟨?_, ?_⟩
        · change (B e) (v - (B v f) • e + (B v e) • f) = 0
          rw [map_add, map_sub, map_smul, map_smul, halt e, hBef,
            smul_zero, sub_zero, smul_eq_mul, mul_one, hskew e v, neg_add_cancel]
        · change (B f) (v - (B v f) • e + (B v e) • f) = 0
          rw [map_add, map_sub, map_smul, map_smul, halt f, hBfe,
            smul_zero, add_zero, smul_eq_mul, mul_neg, mul_one, hskew f v, sub_neg_eq_add,
            neg_add_cancel]
      let eSplit : V ≃ₗ[K] (K × K) × W :=
        { toFun := fun v ↦ ((B v f, -(B v e)), ⟨v - (B v f) • e + (B v e) • f, hdim_decomp v⟩)
          invFun := fun p ↦ p.1.1 • e + p.1.2 • f + p.2.1
          map_add' := fun u v ↦ Prod.ext
            (Prod.ext (by simp) (by simp; ring))
            (Subtype.ext (by simp [add_smul]; abel))
          map_smul' := fun r v ↦ Prod.ext
            (Prod.ext (by simp) (by simp))
            (Subtype.ext (by simp [smul_add, smul_sub, smul_smul]))
          left_inv := fun v ↦ by dsimp only; rw [neg_smul]; abel
          right_inv := fun ⟨⟨a, b⟩, ⟨w, hw⟩⟩ ↦ by
            have hBew : B e w = 0 := LinearMap.mem_ker.mp hw.1
            have hBfw : B f w = 0 := LinearMap.mem_ker.mp hw.2
            have hBwe : B w e = 0 := by rw [hskew w e, hBew, neg_zero]
            have hBwf : B w f = 0 := by rw [hskew w f, hBfw, neg_zero]
            have h1 : B (a • e + b • f + w) f = a := by
              simp [halt f, hBef, hBwf]
            have h2 : -(B (a • e + b • f + w) e) = b := by
              simp [halt e, hBfe, hBwe]
            refine Prod.ext (Prod.ext h1 h2) (Subtype.ext ?_)
            dsimp only
            rw [h1, show B (a • e + b • f + w) e = -b by linear_combination -h2, neg_smul]
            abel }
      have hfinW : finrank K W + 2 = n := by
        have h1 := eSplit.finrank_eq
        rw [hfin, Module.finrank_prod, Module.finrank_prod, Module.finrank_self] at h1
        omega
      let BW : W →ₗ[K] W →ₗ[K] K :=
        { toFun := fun x ↦ (B x.1).comp W.subtype
          map_add' := fun x y ↦ LinearMap.ext fun z ↦ by simp
          map_smul' := fun r x ↦ LinearMap.ext fun z ↦ by simp }
      have hBW_inj : Function.Injective BW := by
        rw [injective_iff_map_eq_zero]
        intro ⟨w, hw⟩ h0
        apply Subtype.ext
        have hBw_all : ∀ v : V, B w v = 0 := fun v ↦ by
          have hv : v = (B v f) • e - (B v e) • f + (v - (B v f) • e + (B v e) • f) := by abel
          have h1 : B w e = 0 := by rw [hskew w e, LinearMap.mem_ker.mp hw.1, neg_zero]
          have h2 : B w f = 0 := by rw [hskew w f, LinearMap.mem_ker.mp hw.2, neg_zero]
          have h3 : B w (v - (B v f) • e + (B v e) • f) = 0 :=
            LinearMap.congr_fun h0 ⟨_, hdim_decomp v⟩
          conv_lhs => rw [hv]
          simp only [map_add, map_sub, map_smul, h1, h2, h3, smul_zero, sub_zero, add_zero]
        exact hperf.bijective_left.1 (by
          change B w = B 0; rw [map_zero]; exact LinearMap.ext hBw_all)
      have hBW_bij : Function.Bijective BW :=
        ⟨hBW_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
          (Subspace.dual_finrank_eq.symm)).mp hBW_inj⟩
      have hBW_flip_inj : Function.Injective BW.flip := by
        rw [injective_iff_map_eq_zero]
        intro x hx
        refine hBW_inj (LinearMap.ext fun y ↦ ?_)
        have hy := LinearMap.congr_fun hx y
        change B y.1 x.1 = 0 at hy
        change B x.1 y.1 = B (0 : W).1 y.1
        rw [ZeroMemClass.coe_zero, map_zero, LinearMap.zero_apply, hskew x.1 y.1, hy, neg_zero]
      have hBW_perf : BW.IsPerfPair :=
        ⟨hBW_bij, ⟨hBW_flip_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
          (Subspace.dual_finrank_eq.symm)).mp hBW_flip_inj⟩⟩
      obtain ⟨k, hk⟩ := ih (finrank K W) (by omega) W rfl BW hBW_perf (fun w ↦ halt w.1)
      exact ⟨k + 1, by omega⟩

/-- **Corollary 2 of §7.2 (Middle-degree `n_1` parity for `dim L ≡ 2 mod 4`)**
(`results/half-spin-oddp-n1-contra.md` §7.2, `632c10a`):
for any odd prime `p`, field `K` of characteristic `p`, and unipotent `u : End K M` with
`finrank K M = 2 * m` and `Odd m` (`dim M ≡ 2 mod 4`), `n_1(Λ^m(u))` is EVEN. -/
theorem n1_contra_sec72_mid_even {M : Type*} [AddCommGroup M] [Module K M] [FiniteDimensional K M]
    (p : ℕ) [Fact p.Prime] [CharP K p] (hp_odd : Odd p)
    {u : Module.End K M} (hu : IsUnipotent u) {m : ℕ} (hdim : finrank K M = 2 * m) (hm : Odd m) :
    Even (n1 (extMap m u)) := by
  have hp : p.Prime := Fact.out
  have h2ne : (2 : K) ≠ 0 := by
    intro h0
    have hdvd : p ∣ 2 := (CharP.cast_eq_zero_iff K p 2).mp (by simpa using h0)
    have hle := Nat.le_of_dvd (by decide) hdvd
    obtain ⟨t, ht⟩ := hp_odd; have := hp.two_le; omega
  have hsum : m + m = finrank K M := by omega
  obtain ⟨hfin_j1, _, _, hpair⟩ := j1ExtQuot_poincare_duality hu
  obtain ⟨B, hB_perf, hB_eq⟩ := hpair hsum
  have halt : ∀ v : j1ExtQuot u m, B v v = 0 := fun v ↦ by
    refine Submodule.Quotient.induction_on _ v fun x ↦ ?_
    rw [hB_eq x x]
    have hq_comm := j1ExtMul_comm u m m (Submodule.Quotient.mk x) (Submodule.Quotient.mk x)
    have hodd_sq : Odd (m * m) := hm.mul hm
    rw [hodd_sq.neg_one_pow] at hq_comm
    have hcast_id : j1ExtQuotCast u (add_comm m m)
        (j1ExtMul u m m (Submodule.Quotient.mk x) (Submodule.Quotient.mk x)) =
        j1ExtMul u m m (Submodule.Quotient.mk x) (Submodule.Quotient.mk x) := rfl
    rw [hcast_id] at hq_comm
    have h2q : (2 : K) •
        j1ExtMul u m m (Submodule.Quotient.mk x) (Submodule.Quotient.mk x) = 0 := by
      have : ((1 : K) + 1) • j1ExtMul u m m (Submodule.Quotient.mk x) (Submodule.Quotient.mk x) =
          0 := by
        rw [add_smul, one_smul]
        conv_rhs =>
          rw [← add_neg_cancel (j1ExtMul u m m (Submodule.Quotient.mk x) (Submodule.Quotient.mk x))]
        conv_lhs => arg 2; rw [hq_comm, neg_one_smul]
      simpa [show (1 : K) + 1 = 2 by ring] using this
    have hq0 : j1ExtMul u m m (Submodule.Quotient.mk x) (Submodule.Quotient.mk x) = 0 :=
      (smul_eq_zero.mp h2q).resolve_left h2ne
    rw [j1ExtMul_mk, Submodule.Quotient.mk_eq_zero] at hq0
    have htop1 : extMap (m + m) u = 1 := by
      have h1 := extMap_finrank_eq_one hu
      have hcast : ∀ d, d = finrank K M → extMap d u = 1 := by rintro _ rfl; exact h1
      exact hcast (m + m) hsum
    have hw_mem : exteriorPower.wedge K M m m x.1 x.1 ∈ LinearMap.range (extMap (m + m) u - 1) :=
      hq0.2
    rw [htop1, sub_self, LinearMap.range_zero, Submodule.mem_bot] at hw_mem
    change (hsum ▸ ((Module.finBasis K M).exteriorPowerTopEquiv : (⋀[K]^(finrank K M) M) →ₗ[K] K))
      (exteriorPower.wedge K M m m x.1 x.1) = 0
    rw [hw_mem, map_zero]
  exact finrank_even_of_isPerfPair_alt (n1 (extMap m u)) (j1ExtQuot u m) (hfin_j1 m) B hB_perf halt

end J1AlgebraCorollaries

end OddPJordan


