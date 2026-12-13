/-
Copyright (c) 2026 Spin-Jordan Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ForMathlib.LinearAlgebra.End.JordanBlockLieTensor
import ForMathlib.RingTheory.GradedAlgebra.Bialgebra

/-!
# Range-Rank Infrastructure for `J_{q + 1} ⊗ J_{m * q + 1}` Under Vanishing Middle Binomials

Over an arbitrary `[Field K]` and any `q ≥ 2` with vanishing middle binomials
`∀ j, 0 < j → j < q → (q.choose j : K) = 0` and `(m : K) ≠ 0` (zero `[CharP]` or `[Fact p.Prime]`
assumptions), this file computes the range ranks of `D ^ (m * q + j)` (`0 ≤ j ≤ q`), nilpotency
`D ^ ((m + 1) * q + 1) = 0`, and the lower bound `3 * q ≤ finrank (range (D ^ (m * q - 1)))` on
`J_{q + 1} ⊗ J_{m * q + 1}`.
-/

open LinearMap Module.End
open scoped TensorProduct

namespace Module.End

/-- Coordinate conjugation of `(lieTensor (shift K (q + 1)) (shift K (m * q + 1))) ^ n` onto
`Fin (q + 1) × Fin (m * q + 1) → K`. -/
noncomputable def shiftAddOneConj (K : Type*) [Field K] (q m n : ℕ) :
    Module.End K (Fin (q + 1) × Fin (m * q + 1) → K) :=
  (JordanBlock.funTensorEquiv K (Fin (q + 1)) (Fin (m * q + 1))).conj
    (lieTensor (JordanBlock.shift K (q + 1)) (JordanBlock.shift K (m * q + 1)) ^ n)

theorem finrank_range_shiftAddOneConj {K : Type*} [Field K] (q m n : ℕ) :
    Module.finrank K ↥(LinearMap.range
        (lieTensor (JordanBlock.shift K (q + 1)) (JordanBlock.shift K (m * q + 1)) ^ n)) =
      Module.finrank K ↥(LinearMap.range (shiftAddOneConj K q m n)) :=
  (rangeEquiv (JordanBlock.funTensorEquiv K (Fin (q + 1)) (Fin (m * q + 1)))
    (intertwine_of_conj_eq (e := JordanBlock.funTensorEquiv K _ _) rfl)).finrank_eq

section ShiftAddOne

variable {K : Type*} [Field K] {q m : ℕ} (hq : 2 ≤ q)
  (hchoose : ∀ j, 0 < j → j < q → (q.choose j : K) = 0)

include hq hchoose

theorem lieTensor_shift_add_one_pow_mul (r : ℕ) :
    lieTensor (JordanBlock.shift K (q + 1)) (JordanBlock.shift K (m * q + 1)) ^ (r * q) =
      (JordanBlock.shift K (m * q + 1) ^ (r * q)).lTensor (Fin (q + 1) → K) +
        (r : K) • TensorProduct.map (JordanBlock.shift K (q + 1) ^ q)
          (JordanBlock.shift K (m * q + 1) ^ ((r - 1) * q)) := by
  have hDq := lieTensor_pow_of_choose_eq_zero (by omega : 1 ≤ q) hchoose
    (JordanBlock.shift K (q + 1)) (JordanBlock.shift K (m * q + 1))
  have hx2q : JordanBlock.shift K (q + 1) ^ q * JordanBlock.shift K (q + 1) ^ q = 0 := by
    rw [← pow_add, JordanBlock.shift_pow_eq_zero_of_le K (by omega)]
  induction r with
  | zero => simp [LinearMap.lTensor, Module.End.one_eq_id]
  | succ r ih =>
    rw [Nat.succ_mul, pow_add, ih, hDq]
    refine TensorProduct.ext' fun v w => ?_
    rw [Module.End.mul_apply]
    simp only [lieTensor, LinearMap.add_apply, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul,
      LinearMap.smul_apply, TensorProduct.map_tmul, map_add, TensorProduct.smul_tmul',
      ← Module.End.mul_apply, hx2q, LinearMap.zero_apply, TensorProduct.zero_tmul, smul_zero,
      ← pow_add, Nat.add_sub_cancel]
    rcases Nat.eq_zero_or_pos r with rfl | hr
    · simp [add_comm]
    · rw [show (r - 1) * q + q = r * q by rw [← Nat.add_one_mul, Nat.sub_add_cancel hr],
        Nat.cast_add, Nat.cast_one, add_smul, one_smul, TensorProduct.add_tmul]
      abel

theorem lieTensor_shift_add_one_pow_add (j : ℕ) :
    lieTensor (JordanBlock.shift K (q + 1)) (JordanBlock.shift K (m * q + 1)) ^ (m * q + j) =
      TensorProduct.map (JordanBlock.shift K (q + 1) ^ j)
          (JordanBlock.shift K (m * q + 1) ^ (m * q)) +
        (m : K) • TensorProduct.map (JordanBlock.shift K (q + 1) ^ q)
          (JordanBlock.shift K (m * q + 1) ^ ((m - 1) * q + j)) := by
  induction j with
  | zero =>
    simpa [LinearMap.lTensor, add_zero, Module.End.one_eq_id] using
      lieTensor_shift_add_one_pow_mul hq hchoose m
  | succ j ih =>
    rw [← add_assoc, pow_succ, ih]
    refine TensorProduct.ext' fun v w => ?_
    rw [Module.End.mul_apply]
    simp only [lieTensor, LinearMap.add_apply, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul,
      LinearMap.smul_apply, TensorProduct.map_tmul, map_add, ← Module.End.mul_apply, ← pow_succ,
      JordanBlock.shift_pow_self, LinearMap.zero_apply, TensorProduct.zero_tmul,
      TensorProduct.tmul_zero, smul_zero, add_zero, zero_add]
    rw [add_assoc]

theorem finrank_range_shift_add_one_pow_add_lt (hm : (m : K) ≠ 0) {j : ℕ} (hj : j < q) :
    Module.finrank K ↥(LinearMap.range
        (lieTensor (JordanBlock.shift K (q + 1)) (JordanBlock.shift K (m * q + 1)) ^ (m * q + j))) =
      2 * (q - j) := by
  have hsub_mq : (m - 1) * q + q = m * q := by
    cases m with
    | zero => exact absurd Nat.cast_zero hm
    | succ k => simp [Nat.add_one_mul]
  have hT : ∀ f p, shiftAddOneConj K q m (m * q + j) f p =
      (if h : j ≤ p.1.1 ∧ m * q ≤ p.2.1 then
          f (⟨p.1.1 - j, by omega⟩, ⟨p.2.1 - m * q, by omega⟩) else 0) +
      (if h : q ≤ p.1.1 ∧ (m - 1) * q + j ≤ p.2.1 then
          (m : K) * f (⟨p.1.1 - q, by omega⟩, ⟨p.2.1 - ((m - 1) * q + j), by omega⟩) else 0) :=
    fun f p => by
      simp only [shiftAddOneConj, LinearEquiv.conj_apply, LinearMap.comp_apply,
        LinearEquiv.coe_toLinearMap]
      rw [lieTensor_shift_add_one_pow_add hq hchoose j, LinearMap.add_apply, LinearMap.smul_apply,
        map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        funTensorEquiv_tensorMap_shift_pow, funTensorEquiv_tensorMap_shift_pow]
      split_ifs <;> simp
  let L : ↥(LinearMap.range (shiftAddOneConj K q m (m * q + j))) →ₗ[K]
      (Fin (q - j + 1) → K) × (Fin (q - j - 1) → K) :=
    LinearMap.prod
      (LinearMap.pi fun s =>
        LinearMap.proj (⟨s.1 + j, by omega⟩, ⟨m * q, by omega⟩) ∘ₗ Submodule.subtype _)
      (LinearMap.pi fun t =>
        LinearMap.proj (⟨q, by omega⟩, ⟨(m - 1) * q + j + 1 + t.1, by omega⟩) ∘ₗ
          Submodule.subtype _)
  let eqR := LinearEquiv.ofBijective L
      ⟨fun ⟨_, f₁, rfl⟩ ⟨_, f₂, rfl⟩ h => Subtype.ext <| funext fun ⟨a, b⟩ => by
         dsimp only
         have h1 : ∀ s : Fin (q - j + 1),
             shiftAddOneConj K q m (m * q + j) f₁ (⟨s.1 + j, by omega⟩, ⟨m * q, by omega⟩) =
             shiftAddOneConj K q m (m * q + j) f₂ (⟨s.1 + j, by omega⟩, ⟨m * q, by omega⟩) :=
           congrFun (congrArg Prod.fst h)
         have h2 : ∀ t : Fin (q - j - 1),
             shiftAddOneConj K q m (m * q + j) f₁
               (⟨q, by omega⟩, ⟨(m - 1) * q + j + 1 + t.1, by omega⟩) =
             shiftAddOneConj K q m (m * q + j) f₂
               (⟨q, by omega⟩, ⟨(m - 1) * q + j + 1 + t.1, by omega⟩) :=
           congrFun (congrArg Prod.snd h)
         by_cases h1c : b.1 = m * q ∧ j ≤ a.1
         · have ha : (⟨a.1 - j + j, by omega⟩ : Fin (q + 1)) = a :=
             Fin.ext (Nat.sub_add_cancel h1c.2)
           have hb : (⟨m * q, by omega⟩ : Fin (m * q + 1)) = b := Fin.ext h1c.1.symm
           simpa [ha, hb] using h1 ⟨a.1 - j, by omega⟩
         · by_cases h2c : a.1 = q ∧ (m - 1) * q + j = b.1
           · have h0 := h1 ⟨0, by omega⟩
             simp only [hT, zero_add, le_refl, show ¬(q ≤ j) by omega, false_and, ↓reduceDIte,
               add_zero, Nat.sub_self, and_self] at h0
             rw [hT, hT]
             dsimp only
             simp only [h2c.1, ← h2c.2, show ¬(m * q ≤ (m - 1) * q + j) by omega, and_false,
               ↓reduceDIte, zero_add, le_refl, and_self, Nat.sub_self, h0]
           · by_cases h3c : a.1 = q ∧ (m - 1) * q + j + 1 ≤ b.1
             · have ha : (⟨q, by omega⟩ : Fin (q + 1)) = a := Fin.ext h3c.1.symm
               have hb : (⟨(m - 1) * q + j + 1 + (b.1 - ((m - 1) * q + j + 1)), by omega⟩ :
                   Fin (m * q + 1)) = b := Fin.ext (Nat.add_sub_cancel' h3c.2)
               simpa [ha, hb] using h2 ⟨b.1 - ((m - 1) * q + j + 1), by omega⟩
             · rw [hT, hT]
               dsimp only
               rw [dite_eq_right (by omega), dite_eq_right (by omega),
                 dite_eq_right (by omega), dite_eq_right (by omega)],
       fun ⟨u, v⟩ => by
         let f : Fin (q + 1) × Fin (m * q + 1) → K := fun p =>
           if h1 : p.2.1 = 0 ∧ p.1.1 ≤ q - j then u ⟨p.1.1, by omega⟩
           else if h2 : p.1.1 = 0 ∧ 1 ≤ p.2.1 ∧ p.2.1 < q - j then
             (m : K)⁻¹ * v ⟨p.2.1 - 1, by omega⟩
           else 0
         refine ⟨⟨shiftAddOneConj K q m (m * q + j) f, ⟨f, rfl⟩⟩,
           Prod.ext (funext fun s => ?_) (funext fun t => ?_)⟩
         · change shiftAddOneConj K q m (m * q + j) f (⟨s.1 + j, by omega⟩, ⟨m * q, by omega⟩) = u s
           simp only [hT, show j ≤ s.1 + j by omega, le_refl, and_self, ↓reduceDIte,
             Nat.add_sub_cancel, Nat.sub_self]
           split_ifs with hq'
           · simp only [f, show s.1 = q - j by omega,
               show m * q - ((m - 1) * q + j) = q - j by omega,
               show ¬(q - j = 0) by omega, true_and, le_refl, ↓reduceDIte, false_and,
               lt_self_iff_false, and_false, mul_zero, add_zero]
             exact congrArg u (Fin.ext (show q - j = s.1 by omega))
           · simp [f, show s.1 ≤ q - j by omega]
         · change shiftAddOneConj K q m (m * q + j) f
             (⟨q, by omega⟩, ⟨(m - 1) * q + j + 1 + t.1, by omega⟩) = v t
           simp only [hT, show ¬(m * q ≤ (m - 1) * q + j + 1 + t.1) by omega, and_false,
             ↓reduceDIte, zero_add, le_refl,
             show (m - 1) * q + j ≤ (m - 1) * q + j + 1 + t.1 by omega, and_self, Nat.sub_self,
             show (m - 1) * q + j + 1 + t.1 - ((m - 1) * q + j) = t.1 + 1 by omega]
           simp [f, show t.1 + 1 < q - j by omega, mul_inv_cancel_left₀ hm]⟩
  rw [finrank_range_shiftAddOneConj, eqR.finrank_eq, Module.finrank_prod, Module.finrank_fin_fun,
    Module.finrank_fin_fun]
  omega

open Classical in
theorem finrank_range_shift_add_one_pow_succ_mul (hm1 : 1 ≤ m) :
    Module.finrank K ↥(LinearMap.range
        (lieTensor (JordanBlock.shift K (q + 1)) (JordanBlock.shift K (m * q + 1)) ^
          ((m + 1) * q))) =
      if ((m + 1 : ℕ) : K) ≠ 0 then 1 else 0 := by
  have hD : lieTensor (JordanBlock.shift K (q + 1)) (JordanBlock.shift K (m * q + 1)) ^
      ((m + 1) * q) = ((m + 1 : ℕ) : K) • TensorProduct.map (JordanBlock.shift K (q + 1) ^ q)
        (JordanBlock.shift K (m * q + 1) ^ (m * q)) := by
    rw [Nat.add_one_mul, lieTensor_shift_add_one_pow_add hq hchoose q,
      show (m - 1) * q + q = m * q by rw [← Nat.add_one_mul, Nat.sub_add_cancel hm1],
      Nat.cast_add, Nat.cast_one, add_smul, one_smul]
    exact add_comm _ _
  have hT : ∀ f p, shiftAddOneConj K q m ((m + 1) * q) f p =
      if p = (⟨q, by omega⟩, ⟨m * q, by omega⟩) then ((m + 1 : ℕ) : K) * f (0, 0) else 0 :=
    fun f ⟨a, b⟩ => by
      simp only [shiftAddOneConj, LinearEquiv.conj_apply, LinearMap.comp_apply,
        LinearEquiv.coe_toLinearMap]
      rw [hD, LinearMap.smul_apply, map_smul, Pi.smul_apply, smul_eq_mul,
        funTensorEquiv_tensorMap_shift_pow]
      by_cases hp : (a, b) = (⟨q, by omega⟩, ⟨m * q, by omega⟩)
      · rcases Prod.mk.inj hp with ⟨rfl, rfl⟩
        simp only [le_refl, and_self, ↓reduceDIte, Nat.sub_self, ↓reduceIte]
        rfl
      · have hne : ¬(q ≤ a.1 ∧ m * q ≤ b.1) := fun ⟨ha, hb⟩ => hp <| Prod.ext
          (Fin.ext (show a.1 = q by omega)) (Fin.ext (show b.1 = m * q by omega))
        rw [dite_eq_right hne, mul_zero, ite_eq_right hp]
  rw [finrank_range_shiftAddOneConj]
  split_ifs with hm1_ne
  · have hspan : LinearMap.range (shiftAddOneConj K q m ((m + 1) * q)) =
        Submodule.span K {Pi.single (⟨q, by omega⟩, ⟨m * q, by omega⟩) (1 : K)} := by
      refine le_antisymm ?_ ((Submodule.span_singleton_le_iff_mem _ _).mpr
        ⟨fun _ => ((m + 1 : ℕ) : K)⁻¹, funext fun p => by
          rw [hT, Pi.single_apply]
          split_ifs <;> first | exact mul_inv_cancel₀ hm1_ne | rfl⟩)
      rintro _ ⟨f, rfl⟩
      exact Submodule.mem_span_singleton.mpr ⟨((m + 1 : ℕ) : K) * f (0, 0), funext fun p => by
        rw [hT, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
        split_ifs <;> simp⟩
    rw [hspan, finrank_span_singleton (by simp)]
  · have hzero : shiftAddOneConj K q m ((m + 1) * q) = 0 :=
      LinearMap.ext fun f => funext fun p => by
        rw [hT, not_not.mp hm1_ne, zero_mul, ite_self]
        rfl
    rw [hzero, LinearMap.range_zero, finrank_bot]

theorem shiftAddOneConj_pred_apply (hm1 : 1 ≤ m) (f : Fin (q + 1) × Fin (m * q + 1) → K)
    (p : Fin (q + 1) × Fin (m * q + 1)) :
    shiftAddOneConj K q m (m * q - 1) f p =
      (∑ t ∈ Finset.range q, (-1 : K) ^ t *
        if h : t ≤ p.1.1 ∧ m * q - 1 - t ≤ p.2.1 then
          f (⟨p.1.1 - t, by omega⟩, ⟨p.2.1 - (m * q - 1 - t), by omega⟩) else 0) +
      ((m - 1 : ℕ) : K) * if h : q ≤ p.1.1 ∧ (m - 1) * q - 1 ≤ p.2.1 then
        f (⟨p.1.1 - q, by omega⟩, ⟨p.2.1 - ((m - 1) * q - 1), by omega⟩) else 0 := by
  let x := JordanBlock.shift K (q + 1)
  let y := JordanBlock.shift K (m * q + 1)
  have hsub_mq : (m - 1) * q + q = m * q := by rw [← Nat.add_one_mul, Nat.sub_add_cancel hm1]
  have hDpred : lieTensor x y ^ (m * q - 1) =
      (∑ t ∈ Finset.range q, (-1 : K) ^ t • TensorProduct.map (x ^ t) (y ^ (m * q - 1 - t))) +
        ((m - 1 : ℕ) : K) • TensorProduct.map (x ^ q) (y ^ ((m - 1) * q - 1)) := by
    conv_lhs => rw [show m * q - 1 = (m - 1) * q + (q - 1) by omega]
    rw [pow_add, lieTensor_shift_add_one_pow_mul hq hchoose (m - 1), lieTensor_pow,
      show q - 1 + 1 = q by omega]
    refine TensorProduct.ext' fun v w => ?_
    rw [Module.End.mul_apply]
    simp only [LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply,
      LinearMap.lTensor_tmul, TensorProduct.map_tmul, map_sum, map_smul]
    have hsum1 : ∑ t ∈ Finset.range q, ((q - 1).choose t : K) •
        (x ^ t) v ⊗ₜ[K] (y ^ ((m - 1) * q)) ((y ^ (q - 1 - t)) w) =
        ∑ t ∈ Finset.range q, (-1 : K) ^ t • (x ^ t) v ⊗ₜ[K] (y ^ (m * q - 1 - t)) w :=
      Finset.sum_congr rfl fun t ht => by
        have htlt := Finset.mem_range.mp ht
        rw [natCast_choose_sub_one_eq_neg_one_pow (by omega) hchoose htlt,
          ← Module.End.mul_apply, ← pow_add, show (m - 1) * q + (q - 1 - t) = m * q - 1 - t by
            omega]
    have hsum2 : ∑ t ∈ Finset.range q, ((q - 1).choose t : K) • ((m - 1 : ℕ) : K) •
        (x ^ q) ((x ^ t) v) ⊗ₜ[K] (y ^ ((m - 1 - 1) * q)) ((y ^ (q - 1 - t)) w) =
        ((m - 1 : ℕ) : K) • (x ^ q) v ⊗ₜ[K] (y ^ ((m - 1) * q - 1)) w := by
      rw [Finset.sum_eq_single 0 (fun t _ ht0 => by
          rw [← Module.End.mul_apply, ← pow_add, JordanBlock.shift_pow_eq_zero_of_le K (by omega),
            LinearMap.zero_apply, TensorProduct.zero_tmul, smul_zero, smul_zero])
        (fun h => absurd (Finset.mem_range.mpr (by omega)) h)]
      simp only [Nat.choose_zero_right, Nat.cast_one, one_smul, pow_zero, Module.End.one_eq_id,
        LinearMap.id_apply, Nat.sub_zero, ← Module.End.mul_apply, ← pow_add]
      rcases Nat.eq_or_lt_of_le hm1 with rfl | hm2
      · simp
      · have hsub2 : (m - 1 - 1) * q + q = (m - 1) * q := by
          rw [← Nat.add_one_mul, Nat.sub_add_cancel (by omega)]
        rw [show (m - 1 - 1) * q + (q - 1) = (m - 1) * q - 1 by omega]
    rw [← hsum1, ← hsum2, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by simp [smul_add, x, y]
  simp only [shiftAddOneConj, LinearEquiv.conj_apply, LinearMap.comp_apply,
    LinearEquiv.coe_toLinearMap]
  rw [hDpred, LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply, map_add, map_sum,
    map_smul, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    funTensorEquiv_tensorMap_shift_pow]
  congr 1
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [LinearMap.smul_apply, map_smul, Pi.smul_apply, smul_eq_mul,
    funTensorEquiv_tensorMap_shift_pow]

theorem shiftAddOneConj_pred_single (hm1 : 1 ≤ m) (i a : Fin (q + 1)) (j b : Fin (m * q + 1)) :
    shiftAddOneConj K q m (m * q - 1) (Pi.single (M := fun _ => K) (i, j) 1) (a, b) =
      if a.1 + b.1 = i.1 + j.1 + (m * q - 1) then
        (if i.1 ≤ a.1 ∧ a.1 - i.1 < q then (-1 : K) ^ (a.1 - i.1) else 0) +
        (if i.1 = 0 ∧ a.1 = q then ((m - 1 : ℕ) : K) else 0)
      else 0 := by
  have hmq_ge : q ≤ m * q := by nlinarith
  rw [shiftAddOneConj_pred_apply hq hchoose hm1]
  have hterm : ∀ t ∈ Finset.range q, ((-1 : K) ^ t *
        if h : t ≤ a.1 ∧ m * q - 1 - t ≤ b.1 then
          Pi.single (M := fun _ => K) (i, j) 1
            (⟨a.1 - t, by omega⟩, ⟨b.1 - (m * q - 1 - t), by omega⟩)
        else 0) =
      if t = a.1 - i.1 then
        if a.1 + b.1 = i.1 + j.1 + (m * q - 1) ∧ i.1 ≤ a.1 then (-1 : K) ^ (a.1 - i.1) else 0
      else 0 := fun t ht => by
    have htlt := Finset.mem_range.mp ht
    simp only [Pi.single_apply, Prod.mk.injEq, Fin.ext_iff]
    split_ifs <;> first | omega | simp_all
  have h2 : (((m - 1 : ℕ) : K) * if h : q ≤ a.1 ∧ (m - 1) * q - 1 ≤ b.1 then
        Pi.single (M := fun _ => K) (i, j) 1
          (⟨a.1 - q, by omega⟩, ⟨b.1 - ((m - 1) * q - 1), by omega⟩)
      else 0) =
      if a.1 + b.1 = i.1 + j.1 + (m * q - 1) ∧ i.1 = 0 ∧ a.1 = q then
        ((m - 1 : ℕ) : K) else 0 := by
    rcases Nat.eq_or_lt_of_le hm1 with rfl | hm2
    · simp [ite_self]
    · have hsub_mq : (m - 1) * q + q = m * q := by rw [← Nat.add_one_mul, Nat.sub_add_cancel hm1]
      have hsub : (m - 1) * q - 1 + q = m * q - 1 := by
        have : 1 ≤ (m - 1) * q := by nlinarith
        omega
      simp only [Pi.single_apply, Prod.mk.injEq, Fin.ext_iff]
      split_ifs <;> first | omega | simp_all
  simp only [Finset.sum_congr rfl hterm, Finset.sum_ite_eq', Finset.mem_range]
  rw [h2]
  split_ifs <;> first | omega | ring

/-- Antidiagonal-selection collapse for linear combinations of basis vectors along a ray with
strictly increasing antidiagonal weights under `D ^ (m * q - 1)`. -/
theorem sum_mul_shiftAddOneConj_pred_single (hm1 : 1 ≤ m) {n : ℕ} (v : Fin n → K)
    (pt : Fin n → Fin (q + 1) × Fin (m * q + 1)) (a : Fin (q + 1)) (b : Fin (m * q + 1))
    (w s : ℕ) (hs : a.1 + b.1 = w + (m * q - 1))
    (hpt : ∀ y : Fin n, (pt y).1.1 + (pt y).2.1 = y.1 + s) :
    ∑ y : Fin n, v y * shiftAddOneConj K q m (m * q - 1) (Pi.single (pt y) 1) (a, b) =
      if h : s ≤ w ∧ w - s < n then
        v ⟨w - s, h.2⟩ * shiftAddOneConj K q m (m * q - 1) (Pi.single (pt ⟨w - s, h.2⟩) 1) (a, b)
      else 0 := by
  split_ifs with h
  · exact Finset.sum_eq_single (⟨w - s, h.2⟩ : Fin n) (fun y _ hy => by
      have hy' : y.1 ≠ w - s := fun heq => hy (Fin.ext heq)
      rw [shiftAddOneConj_pred_single hq hchoose hm1,
        ite_eq_right (by have := hpt y; omega), mul_zero])
      (fun h' => absurd (Finset.mem_univ _) h')
  · exact Finset.sum_eq_zero fun y _ => by
      rw [shiftAddOneConj_pred_single hq hchoose hm1,
        ite_eq_right (by have := hpt y; omega), mul_zero]

/-- Linear independence of the three antidiagonal generators `(0, w)`, `(1, w - 1)`, `(w, 0)` on
each middle antidiagonal `2 ≤ w < q` under `D ^ (m * q - 1)`. -/
theorem shiftAddOne_pred_mid_eq_zero (hm : (m : K) ≠ 0) {w : ℕ} (hw2 : 2 ≤ w) (hwq : w < q)
    {x y z : K} (hw_lt : w < m * q + 1)
    (hE : ∀ (a : Fin (q + 1)) (b : Fin (m * q + 1)), a.1 + b.1 = w + (m * q - 1) →
      x * shiftAddOneConj K q m (m * q - 1) (Pi.single (⟨0, by omega⟩, ⟨w, hw_lt⟩) 1) (a, b) +
      y * shiftAddOneConj K q m (m * q - 1)
        (Pi.single (⟨1, by omega⟩, ⟨w - 1, by omega⟩) 1) (a, b) +
      z * shiftAddOneConj K q m (m * q - 1)
        (Pi.single (⟨w, by omega⟩, ⟨0, by omega⟩) 1) (a, b) = 0) :
    x = 0 ∧ y = 0 ∧ z = 0 := by
  have hm1 : 1 ≤ m := Nat.pos_of_ne_zero fun h => hm (by simp [h])
  have hmq_ge : q ≤ m * q := by nlinarith
  have hsub_mq : (m - 1) * q + q = m * q := by rw [← Nat.add_one_mul, Nat.sub_add_cancel hm1]
  have hEm : ∀ a : ℕ, w - 1 ≤ a → a ≤ q →
      x * ((if a < q then (-1 : K) ^ a else 0) + (if a = q then ((m - 1 : ℕ) : K) else 0)) +
      y * (if 1 ≤ a ∧ a - 1 < q then (-1 : K) ^ (a - 1) else 0) +
      z * (if w ≤ a ∧ a - w < q then (-1 : K) ^ (a - w) else 0) = 0 := fun a ha1 ha2 => by
    have h0 := hE ⟨a, by omega⟩ ⟨w + (m * q - 1) - a, by omega⟩
      (show a + (w + (m * q - 1) - a) = w + (m * q - 1) by omega)
    simp only [shiftAddOneConj_pred_single hq hchoose hm1] at h0
    simpa [show a + (w + (m * q - 1) - a) = w + (m * q - 1) by omega,
      show 1 + (w - 1) = w by omega, show (1 : ℕ) ≠ 0 by omega, show w ≠ 0 by omega] using h0
  have hA := hEm (w - 1) le_rfl (by omega)
  split_ifs at hA <;> try omega
  have hxy : x = y := by
    simp only [add_zero, mul_zero] at hA
    rw [show w - 1 = (w - 1 - 1) + 1 by omega, Nat.add_sub_cancel, pow_succ, mul_neg_one, mul_neg,
      ← sub_eq_neg_add, ← sub_mul] at hA
    exact (sub_eq_zero.mp ((mul_eq_zero.mp hA).resolve_right
      (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)))).symm
  have hB := hEm w (by omega) (by omega)
  split_ifs at hB <;> try omega
  have hz : z = 0 := by
    simp only [Nat.sub_self, pow_zero, add_zero, mul_one, ← hxy] at hB
    rw [show w = (w - 1) + 1 by omega, Nat.add_sub_cancel, pow_succ, mul_neg_one] at hB
    linear_combination hB
  have hC := hEm q (by omega) le_rfl
  split_ifs at hC <;> try omega
  simp only [zero_add, neg_one_pow_sub_one_eq_one (by omega) hchoose, mul_one, hz, zero_mul,
    add_zero, ← hxy] at hC
  have hm' : ((m - 1 : ℕ) : K) + 1 = (m : K) := by
    rw [← Nat.cast_one (R := K), ← Nat.cast_add, Nat.sub_add_cancel hm1]
  have hx : x = 0 := (mul_eq_zero.mp (by rw [← hm']; linear_combination hC)).resolve_right hm
  exact ⟨hx, hxy ▸ hx, hz⟩

theorem le_finrank_range_shift_add_one_pow_pred (hm : (m : K) ≠ 0) :
    3 * q ≤ Module.finrank K ↥(LinearMap.range
        (lieTensor (JordanBlock.shift K (q + 1))
          (JordanBlock.shift K (m * q + 1)) ^ (m * q - 1))) := by
  have hm1 : 1 ≤ m := Nat.pos_of_ne_zero fun h => hm (by simp [h])
  have hmq_ge : q ≤ m * q := by nlinarith
  let F := shiftAddOneConj K q m (m * q - 1)
  let W := (Fin q → K) × (Fin q → K) × (Fin (q - 1) → K) × K
  let ept (a : Fin (q + 1)) (b : Fin (m * q + 1)) : Fin (q + 1) × Fin (m * q + 1) → K :=
    Pi.single (a, b) 1
  let Φ : W →ₗ[K] (Fin (q + 1) × Fin (m * q + 1) → K) :=
    { toFun := fun x =>
        (∑ j : Fin q, x.1 j • ept ⟨0, by omega⟩ ⟨j.1, by omega⟩) +
        (∑ j : Fin q, x.2.1 j • ept ⟨1, by omega⟩ ⟨j.1, by omega⟩) +
        (∑ i : Fin (q - 1), x.2.2.1 i • ept ⟨i.1 + 2, by omega⟩ ⟨0, by omega⟩) +
        x.2.2.2 • ept ⟨q, by omega⟩ ⟨1, by omega⟩
      map_add' := fun _ _ => by
        simp only [W, Prod.fst_add, Prod.snd_add, Pi.add_apply, add_smul, Finset.sum_add_distrib]
        abel
      map_smul' := fun _ _ => by
        simp only [W, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
          mul_smul, Finset.smul_sum, smul_add] }
  have hinj : Function.Injective (F ∘ₗ Φ).rangeRestrict := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨α, β, γ, δ⟩ hu
    have hE : ∀ (a : Fin (q + 1)) (b : Fin (m * q + 1)) (w : ℕ), a.1 + b.1 = w + (m * q - 1) →
        (if h : w < q then
          α ⟨w, h⟩ * F (Pi.single (⟨0, by omega⟩, ⟨w, by omega⟩) 1) (a, b) else 0) +
        (if h : 1 ≤ w ∧ w - 1 < q then
          β ⟨w - 1, h.2⟩ * F (Pi.single (⟨1, by omega⟩, ⟨w - 1, by omega⟩) 1) (a, b) else 0) +
        (if h : 2 ≤ w ∧ w - 2 < q - 1 then
          γ ⟨w - 2, h.2⟩ * F (Pi.single (⟨w - 2 + 2, by omega⟩, ⟨0, by omega⟩) 1) (a, b) else 0) +
        δ * F (Pi.single (⟨q, by omega⟩, ⟨1, by omega⟩) 1) (a, b) = 0 := fun a b w hw => by
      have h0 : F (Φ (α, β, γ, δ)) (a, b) = 0 := congrFun (Subtype.ext_iff.mp hu) (a, b)
      simp only [Φ, ept, LinearMap.coe_mk, AddHom.coe_mk, map_add, map_sum, map_smul, Pi.add_apply,
        Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h0
      rw [sum_mul_shiftAddOneConj_pred_single hq hchoose hm1 _ _ a b w 0 hw
          (fun y => show 0 + y.1 = y.1 + 0 by omega),
        sum_mul_shiftAddOneConj_pred_single hq hchoose hm1 _ _ a b w 1 hw
          (fun y => show 1 + y.1 = y.1 + 1 by omega),
        sum_mul_shiftAddOneConj_pred_single hq hchoose hm1 _ _ a b w 2 hw
          (fun y => show y.1 + 2 + 0 = y.1 + 2 by omega)] at h0
      simpa [F, Nat.zero_le, Nat.sub_zero] using h0
    have hδ : δ = 0 := by
      have h0 := hE ⟨q, by omega⟩ ⟨m * q, by omega⟩ (q + 1)
        (show q + m * q = q + 1 + (m * q - 1) by omega)
      simpa [F, shiftAddOneConj_pred_single hq hchoose hm1, show 0 < q by omega,
        show q + m * q = q + 1 + (m * q - 1) by omega, show q ≠ 0 by omega] using h0
    have hα0 : α ⟨0, by omega⟩ = 0 := by
      have h0 := hE ⟨0, by omega⟩ ⟨m * q - 1, by omega⟩ 0
        (show 0 + (m * q - 1) = 0 + (m * q - 1) by rfl)
      simpa [F, hδ, shiftAddOneConj_pred_single hq hchoose hm1, show 0 < q by omega,
        show (0 : ℕ) ≠ q by omega] using h0
    have hα1 : α ⟨1, by omega⟩ = 0 := by
      have h0 := hE ⟨0, by omega⟩ ⟨m * q, by omega⟩ 1
        (show 0 + m * q = 1 + (m * q - 1) by omega)
      simpa [F, hδ, shiftAddOneConj_pred_single hq hchoose hm1, show 0 < q by omega,
        show 1 < q by omega, show 1 + (m * q - 1) = m * q by omega,
        show (0 : ℕ) ≠ q by omega] using h0
    have hβ0 : β ⟨0, by omega⟩ = 0 := by
      have h0 := hE ⟨1, by omega⟩ ⟨m * q - 1, by omega⟩ 1
        (show 1 + (m * q - 1) = 1 + (m * q - 1) by rfl)
      simpa [F, hδ, hα1, shiftAddOneConj_pred_single hq hchoose hm1, show 0 < q by omega,
        show 1 < q by omega] using h0
    have hmid : ∀ (w : ℕ) (_ : 2 ≤ w) (hwq : w < q),
        α ⟨w, hwq⟩ = 0 ∧ β ⟨w - 1, by omega⟩ = 0 ∧ γ ⟨w - 2, by omega⟩ = 0 :=
      fun w hw2 hwq => shiftAddOne_pred_mid_eq_zero hq hchoose hm hw2 hwq (by omega)
        fun a b hab => by
        have h0 := hE a b w hab
        simp only [F, hδ, zero_mul, add_zero, hwq, show 1 ≤ w ∧ w - 1 < q by omega,
          show 2 ≤ w ∧ w - 2 < q - 1 by omega, ↓reduceDIte] at h0
        simpa [show (⟨w - 2 + 2, by omega⟩ : Fin (q + 1)) = ⟨w, by omega⟩ from
          Fin.ext (Nat.sub_add_cancel hw2)] using h0
    have hβq : β ⟨q - 1, by omega⟩ = 0 := by
      have h0 := hE ⟨q - 1, by omega⟩ ⟨m * q, by omega⟩ q
        (show q - 1 + m * q = q + (m * q - 1) by omega)
      simp only [F, hδ, add_zero, lt_self_iff_false, show 1 ≤ q ∧ q - 1 < q by omega,
        show 2 ≤ q ∧ q - 2 < q - 1 by omega, ↓reduceDIte, zero_add,
        shiftAddOneConj_pred_single hq hchoose hm1, Nat.sub_add_cancel hq,
        show q - 1 + m * q = 1 + (q - 1) + (m * q - 1) by omega, ↓reduceIte,
        show 1 ≤ q - 1 by omega, show q - 1 - 1 < q by omega, show ¬(q ≤ q - 1) by omega,
        and_self, show (1 : ℕ) ≠ 0 by omega, show q ≠ 0 by omega, false_and, mul_zero,
        ite_self] at h0
      exact (mul_eq_zero.mp h0).resolve_right (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
    have hγq : γ ⟨q - 2, by omega⟩ = 0 := by
      have h0 := hE ⟨q, by omega⟩ ⟨m * q - 1, by omega⟩ q
        (show q + (m * q - 1) = q + (m * q - 1) by rfl)
      simpa [F, hδ, hβq, shiftAddOneConj_pred_single hq hchoose hm1, hq, Nat.sub_add_cancel hq,
        show 1 ≤ q by omega, show q - 1 < q by omega, show q - 2 < q - 1 by omega,
        show 0 < q by omega, show q ≠ 0 by omega] using h0
    refine Prod.ext (funext fun i => ?_) (Prod.ext (funext fun i => ?_)
      (Prod.ext (funext fun i => ?_) hδ))
    · by_cases h0 : i.1 = 0
      · exact (Fin.ext h0 : i = ⟨0, by omega⟩) ▸ hα0
      · by_cases h1 : i.1 = 1
        · exact (Fin.ext h1 : i = ⟨1, by omega⟩) ▸ hα1
        · exact (hmid i.1 (by omega) i.isLt).1
    · by_cases h0 : i.1 = 0
      · exact (Fin.ext h0 : i = ⟨0, by omega⟩) ▸ hβ0
      · by_cases hq1 : i.1 = q - 1
        · exact (Fin.ext hq1 : i = ⟨q - 1, by omega⟩) ▸ hβq
        · exact (Fin.ext (show i.1 = i.1 + 1 - 1 by omega) : i = ⟨(i.1 + 1) - 1, by omega⟩) ▸
            (hmid (i.1 + 1) (by omega) (by omega)).2.1
    · by_cases hq2 : i.1 = q - 2
      · exact (Fin.ext hq2 : i = ⟨q - 2, by omega⟩) ▸ hγq
      · exact (Fin.ext (show i.1 = i.1 + 2 - 2 by omega) : i = ⟨(i.1 + 2) - 2, by omega⟩) ▸
          (hmid (i.1 + 2) (by omega) (by omega)).2.2
  have hle := finrank_le_finrank_range_of_conj_comp_injective
    (JordanBlock.funTensorEquiv K (Fin (q + 1)) (Fin (m * q + 1)))
    (intertwine_of_conj_eq (e := JordanBlock.funTensorEquiv K _ _) rfl) Φ hinj
  simp only [W, Module.finrank_prod, Module.finrank_fin_fun, Module.finrank_self] at hle
  omega

end ShiftAddOne

end Module.End
