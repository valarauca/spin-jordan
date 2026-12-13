/-
Copyright (c) 2026 Spin-Jordan Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ForMathlib.LinearAlgebra.End.JordanBlockShiftAddOne

/-!
# Middle-Binomial-Vanishing Jordan-Block Tensor Product Decompositions

Over an arbitrary `[Field K]` and any `q : ℕ` with vanishing middle binomials
`∀ j, 0 < j → j < q → (q.choose j : K) = 0` (zero `[CharP]` or `[Fact p.Prime]` assumptions),
this file completes the trio of prime-power building-block decompositions (together with
`JordanBlockShiftAddOne.lean` for `J_{q + 1} ⊗ J_{m * q + 1}` and `JordanBlockLieTensor.lean` for
`kerLieTensorShiftEquiv` / `tensorPiLeftEquiv` / `exists_equiv_groupTensor_lieTensor`):
1. CEO Eq. (5.4): `finrank_bottomLayer_lieTensor_shift_mul_add_one`
   (`J_{m*q + 1} ⊗ J_r ≃ J_{m*q + r} ⊕ J_{m*q}^{r - 1}`, uniform at `m = 0`, `1 ≤ r < q`).
2. Generalized `J_{q - 1} ⊗ J_c`: `finrank_bottomLayer_lieTensor_shift_sub_one`
   (`J_{q - 1} ⊗ J_c ≃ J_{q - c} ⊕ J_q^{c - 1}` for `2 ≤ q`, `1 ≤ c < q`).
3. Exact `J_{q + 1} ⊗ J_{m * q + 1}`: `finrank_bottomLayer_lieTensor_shift_add_one`
   (for `2 ≤ q`, `(m : K) ≠ 0`, handling both `((m + 1 : ℕ) : K) ≠ 0` and `= 0`).
-/

open LinearMap Module.End
open scoped TensorProduct

namespace Module.End

variable {K : Type*} [Field K]

section ShiftMulAddOne

variable {q m r : ℕ} (hchoose : ∀ j, 0 < j → j < q → (q.choose j : K) = 0)
  (hr1 : 1 ≤ r) (hrq : r < q)

include hchoose hr1 hrq

/-- Range rank of `(lieTensor (shift K (m * q + 1)) (shift K r)) ^ (m * q + j)` equals `r - j`
under vanishing middle binomials (`1 ≤ r < q`). -/
theorem finrank_range_lieTensor_shift_mul_add_one_pow (j : ℕ) :
    Module.finrank K ↥(LinearMap.range
        (lieTensor (JordanBlock.shift K (m * q + 1)) (JordanBlock.shift K r) ^ (m * q + j))) =
      r - j := by
  let D := lieTensor (JordanBlock.shift K (m * q + 1)) (JordanBlock.shift K r)
  have hDpow : D ^ (m * q + j) = TensorProduct.map (JordanBlock.shift K (m * q + 1) ^ (m * q))
      (JordanBlock.shift K r ^ j) := by
    induction j with
    | zero =>
      have hDq : D ^ q = (JordanBlock.shift K (m * q + 1) ^ q).rTensor (Fin r → K) := by
        rw [lieTensor_pow_of_choose_eq_zero (by omega) hchoose,
          JordanBlock.shift_pow_eq_zero_of_le K (Nat.le_of_lt hrq)]
        simp [lieTensor]
      rw [add_zero, pow_mul', hDq,
        show (JordanBlock.shift K (m * q + 1) ^ q).rTensor (Fin r → K) ^ m =
          ((JordanBlock.shift K (m * q + 1) ^ q) ^ m).rTensor _ by simp [LinearMap.rTensor],
        ← pow_mul']
      rfl
    | succ j ih =>
      rw [← add_assoc, pow_succ, ih]
      refine TensorProduct.ext' fun v w => ?_
      rw [Module.End.mul_apply]
      simp only [D, lieTensor, LinearMap.add_apply, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul,
        map_add, TensorProduct.map_tmul, ← Module.End.mul_apply, ← pow_succ,
        JordanBlock.shift_pow_self, LinearMap.zero_apply, TensorProduct.zero_tmul, zero_add]
  let e := JordanBlock.funTensorEquiv K (Fin (m * q + 1)) (Fin r)
  have hT : ∀ f p, e.conj (D ^ (m * q + j)) f p = if h : m * q ≤ p.1.1 ∧ j ≤ p.2.1 then
      f (⟨p.1.1 - m * q, by omega⟩, ⟨p.2.1 - j, by omega⟩) else 0 := fun f p => by
    simp only [e, LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, hDpow]
    exact funTensorEquiv_tensorMap_shift_pow K (m * q + 1) r (m * q) j f p
  let L : ↥(LinearMap.range (e.conj (D ^ (m * q + j)))) →ₗ[K] (Fin (r - j) → K) :=
    { toFun := fun g s => g.1 (⟨m * q, by omega⟩, ⟨s.1 + j, by omega⟩)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let eqR : ↥(LinearMap.range (e.conj (D ^ (m * q + j)))) ≃ₗ[K] (Fin (r - j) → K) :=
    LinearEquiv.ofBijective L
      ⟨fun ⟨_, f₁, rfl⟩ ⟨_, f₂, rfl⟩ h => Subtype.ext <| funext fun ⟨a, b⟩ => by
         dsimp only
         rw [hT, hT]
         split_ifs with hab
         · dsimp only at hab
           have h0 : e.conj (D ^ (m * q + j)) f₁ (⟨m * q, by omega⟩, ⟨b.1 - j + j, by omega⟩) =
               e.conj (D ^ (m * q + j)) f₂ (⟨m * q, by omega⟩, ⟨b.1 - j + j, by omega⟩) :=
             congrFun h ⟨b.1 - j, by omega⟩
           rw [hT, hT] at h0
           have ha0 : (⟨a.1 - m * q, by omega⟩ : Fin (m * q + 1)) = 0 :=
             Fin.ext (show a.1 - m * q = 0 by omega)
           simpa [hab.2, ha0, Nat.sub_add_cancel hab.2] using h0
         · rfl,
       fun c => ⟨⟨e.conj (D ^ (m * q + j)) fun p =>
           if h : p.2.1 < r - j then c ⟨p.2.1, h⟩ else 0, ⟨_, rfl⟩⟩,
         funext fun s => by
           change e.conj (D ^ (m * q + j)) _ (⟨m * q, by omega⟩, ⟨s.1 + j, by omega⟩) = c s
           simp [hT, s.isLt]⟩⟩
  rw [(rangeEquiv e (intertwine_of_conj_eq (e := e) rfl)).finrank_eq, eqR.finrank_eq,
    Module.finrank_fin_fun]

/-- Exact CEO Eq. (5.4): `J_{m*q + 1} ⊗ J_r ≃ J_{m*q + r} ⊕ J_{m*q}^{r - 1}` for any `q` with
vanishing middle binomials, `1 ≤ r < q`, and all `m : ℕ` (uniform at `m = 0`). -/
theorem finrank_bottomLayer_lieTensor_shift_mul_add_one (k : ℕ) :
    Module.finrank K
        (BottomLayer (lieTensor (JordanBlock.shift K (m * q + 1)) (JordanBlock.shift K r)) k) =
      (if k + 1 = m * q + r then 1 else 0) + (if m ≠ 0 ∧ k + 1 = m * q then r - 1 else 0) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp only [zero_mul, zero_add, ne_eq, not_true_eq_false, false_and, ↓reduceIte, add_zero]
    generalize hn : 0 * q + 1 = n
    obtain rfl : n = 1 := by omega
    let e1 := (TensorProduct.congr (LinearEquiv.funUnique (Fin 1) K K)
      (LinearEquiv.refl K (Fin r → K))).trans (TensorProduct.lid K (Fin r → K))
    have he1 : e1.toLinearMap ∘ₗ lieTensor (JordanBlock.shift K 1) (JordanBlock.shift K r) =
        JordanBlock.shift K r ∘ₗ e1.toLinearMap :=
      TensorProduct.ext' fun _ _ => by simp [e1, lieTensor]
    rw [(BottomLayer.equiv e1 he1 k).finrank_eq]
    split_ifs with hk
    · rw [show k = r - 1 by omega, (JordanBlock.bottomLayerEquiv K hr1).finrank_eq,
        Module.finrank_self]
    · have := JordanBlock.subsingleton_bottomLayer K (d := r) (k := k) (by omega)
      exact Module.finrank_zero_of_subsingleton
  · let D := lieTensor (JordanBlock.shift K (m * q + 1)) (JordanBlock.shift K r)
    have hran := finrank_range_lieTensor_shift_mul_add_one_pow (K := K) (m := m) hchoose hr1 hrq
    have hfin := Module.rank_lt_aleph0 K ((Fin (m * q + 1) → K) ⊗[K] (Fin r → K))
    have hker : Module.finrank K ↥(LinearMap.ker D) = r := by
      simpa [min_eq_right (by nlinarith : r ≤ m * q + 1)] using
        finrank_ker_lieTensor_shift (K := K) (m * q + 1) r
    have hV : Module.finrank K ((Fin (m * q + 1) → K) ⊗[K] (Fin r → K)) = (m * q + 1) * r := by
      rw [Module.finrank_tensorProduct, Module.finrank_fin_fun, Module.finrank_fin_fun]
    have hhi : ∀ j, Module.finrank K (BottomLayer D (m * q + j)) = if j + 1 = r then 1 else 0 :=
      fun j => by
        have h2 := finrank_bottomLayer_add_two_mul_range_pow D (m * q + j)
        have hr0 : Module.finrank K ↥(LinearMap.range (D ^ (m * q + j))) = r - j := hran j
        have hr1' : Module.finrank K ↥(LinearMap.range (D ^ (m * q + j + 1))) = r - (j + 1) := by
          rw [Nat.add_assoc]
          exact hran (j + 1)
        have hr2 : Module.finrank K ↥(LinearMap.range (D ^ (m * q + j + 2))) = r - (j + 2) := by
          rw [Nat.add_assoc]
          exact hran (j + 2)
        rw [hr0, hr1', hr2] at h2
        split_ifs <;> omega
    have hlow : ∀ s < m * q - 1, Module.finrank K (BottomLayer D s) = 0 := fun s hs => by
      have htel := (Module.AdditiveInvariant.rank K).sum_sub_mul_bottomLayer_add D (m * q)
      have hr0 : Module.finrank K ↥(LinearMap.range (D ^ (m * q))) = r := by simpa using hran 0
      simp only [Module.AdditiveInvariant.rank_eval, ← Module.finrank_eq_rank, hV, hker, hr0,
        nsmul_eq_mul] at htel
      norm_cast at htel
      have hsum0 : ∑ i ∈ Finset.range (m * q),
          (m * q - (i + 1)) * Module.finrank K (BottomLayer D i) = 0 := by nlinarith only [htel]
      exact (Nat.mul_eq_zero.mp (Finset.sum_eq_zero_iff.mp hsum0 s
        (Finset.mem_range.mpr (by omega)))).resolve_left (by omega)
    have hmq_pos : 1 ≤ m * q := by nlinarith
    change Module.finrank K (BottomLayer D k) = _
    rcases lt_trichotomy k (m * q - 1) with hk1 | rfl | hk2
    · rw [hlow k hk1]
      split_ifs <;> omega
    · have hDnil : D ^ (m * q + r) = 0 :=
        LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp (by simpa using hran r))
      have htot := sum_finrank_bottomLayer_eq D hDnil hfin
      rw [hker, ← Finset.sum_range_add_sum_Ico _ (show m * q ≤ m * q + r by omega),
        show Finset.range (m * q) = Finset.range ((m * q - 1) + 1) from
          congrArg Finset.range (by omega),
        Finset.sum_range_succ, Finset.sum_eq_zero fun i hi => hlow i (Finset.mem_range.mp hi),
        zero_add,
        Finset.sum_eq_single (m * q + (r - 1))
          (fun s hs hne => by
            have := Finset.mem_Ico.mp hs
            rw [show s = m * q + (s - m * q) by omega, hhi, ite_eq_right (by omega)])
          (fun h => absurd (Finset.mem_Ico.mpr ⟨by omega, by omega⟩) h),
        hhi, ite_eq_left (by omega)] at htot
      rw [ite_eq_right (by omega), ite_eq_left ⟨hm.ne', by omega⟩, zero_add]
      omega
    · obtain ⟨j, rfl⟩ : ∃ j, k = m * q + j := ⟨k - m * q, by omega⟩
      rw [hhi j]
      split_ifs <;> omega

end ShiftMulAddOne

section ShiftSubOne

variable {q c : ℕ} (hq : 2 ≤ q) (hchoose : ∀ j, 0 < j → j < q → (q.choose j : K) = 0)
  (hc1 : 1 ≤ c) (hcq : c < q)

include hq hchoose hc1 hcq

/-- Lower bound `c - 1 ≤ finrank (range (D ^ (q - 1)))` on `J_{q - 1} ⊗ J_c` (`2 ≤ q`, `1 ≤ c < q`)
under vanishing middle binomials. -/
theorem le_finrank_range_lieTensor_shift_sub_one_pow :
    c - 1 ≤ Module.finrank K ↥(LinearMap.range
        (lieTensor (JordanBlock.shift K (q - 1)) (JordanBlock.shift K c) ^ (q - 1))) := by
  let D := lieTensor (JordanBlock.shift K (q - 1)) (JordanBlock.shift K c)
  let e := JordanBlock.funTensorEquiv K (Fin (q - 1)) (Fin c)
  let Φ : (Fin (c - 1) → K) →ₗ[K] (Fin (q - 1) × Fin c → K) :=
    { toFun := fun u p => if h : p.1.1 = 0 ∧ p.2.1 < c - 1 then u ⟨p.2.1, h.2⟩ else 0
      map_add' := fun _ _ => funext fun p => by
        by_cases h : p.1.1 = 0 ∧ p.2.1 < c - 1 <;> simp [h]
      map_smul' := fun _ _ => funext fun p => by
        by_cases h : p.1.1 = 0 ∧ p.2.1 < c - 1 <;> simp [h] }
  have hT : ∀ f p, e.conj (D ^ (q - 1)) f p = ∑ t ∈ Finset.range q,
      if h : t ≤ p.1.1 ∧ q - 1 - t ≤ p.2.1 then
        (-1 : K) ^ t * f (⟨p.1.1 - t, by omega⟩, ⟨p.2.1 - (q - 1 - t), by omega⟩) else 0 :=
    fun f p => by
      simp only [e, LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
      rw [lieTensor_pow, show q - 1 + 1 = q by omega, LinearMap.sum_apply, map_sum,
        Finset.sum_apply]
      refine Finset.sum_congr rfl fun t ht => ?_
      rw [LinearMap.smul_apply, map_smul, Pi.smul_apply, smul_eq_mul,
        natCast_choose_sub_one_eq_neg_one_pow (by omega) hchoose (Finset.mem_range.mp ht),
        funTensorEquiv_tensorMap_shift_pow]
      split_ifs <;> simp
  have hinj : Function.Injective (e.conj (D ^ (q - 1)) ∘ₗ Φ).rangeRestrict := by
    rw [injective_iff_map_eq_zero]
    intro u hu
    refine funext fun w => ?_
    have hw : e.conj (D ^ (q - 1)) (Φ u) (⟨w.1 + q - c, by omega⟩, ⟨c - 1, by omega⟩) = 0 :=
      congrFun (Subtype.ext_iff.mp hu) _
    rw [hT] at hw
    dsimp only at hw
    rw [Finset.sum_eq_single (w.1 + q - c) (fun t _ ht => by
        split_ifs with h
        · simp [Φ, show w.1 + q - c - t ≠ 0 by omega]
        · rfl) (fun h => absurd (Finset.mem_range.mpr (by omega)) h),
      dite_eq_left (by omega)] at hw
    simp only [Φ, LinearMap.coe_mk, AddHom.coe_mk, Nat.sub_self,
      show c - 1 - (q - 1 - (w.1 + q - c)) = w.1 by omega, w.isLt, and_self, ↓reduceDIte] at hw
    exact (mul_eq_zero.mp hw).resolve_left (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
  simpa [Module.finrank_fin_fun] using finrank_le_finrank_range_of_conj_comp_injective e
    (intertwine_of_conj_eq (e := e) rfl) Φ hinj

/-- Exact generalized `J_{q - 1} ⊗ J_c ≃ J_{q - c} ⊕ J_q^{c - 1}` for `1 ≤ c < q` and any `q ≥ 2`
with vanishing middle binomials (strictly subsuming `J_{q - 1} ⊗ J_{q - 1} ≃ J_1 ⊕ J_q^{q - 2}`). -/
theorem finrank_bottomLayer_lieTensor_shift_sub_one (k : ℕ) :
    Module.finrank K
        (BottomLayer (lieTensor (JordanBlock.shift K (q - 1)) (JordanBlock.shift K c)) k) =
      (if k + 1 = q - c then 1 else 0) + (if k + 1 = q then c - 1 else 0) := by
  let D := lieTensor (JordanBlock.shift K (q - 1)) (JordanBlock.shift K c)
  have hDq : D ^ q = 0 := by
    rw [lieTensor_pow_of_choose_eq_zero (by omega) hchoose,
      JordanBlock.shift_pow_eq_zero_of_le K (by omega),
      JordanBlock.shift_pow_eq_zero_of_le K (Nat.le_of_lt hcq)]
    simp [lieTensor]
  have hle_ran : c - 1 ≤ Module.finrank K ↥(LinearMap.range (D ^ (q - 1))) :=
    le_finrank_range_lieTensor_shift_sub_one_pow hq hchoose hc1 hcq
  have hker : Module.finrank K ↥(LinearMap.ker D) = c := by
    simpa [min_eq_right (by omega : c ≤ q - 1)] using finrank_ker_lieTensor_shift (K := K) (q - 1) c
  have hnf_add := nonFreeCount_add_finrank_range_pow_sub_one D hDq (Module.rank_lt_aleph0 K _)
  have hmod : Module.finrank K ((Fin (q - 1) → K) ⊗[K] (Fin c → K)) % q = q - c := by
    rw [Module.finrank_tensorProduct, Module.finrank_fin_fun, Module.finrank_fin_fun,
      show (q - 1) * c = (c - 1) * q + (q - c) by
        zify [show 1 ≤ q by omega, hc1, Nat.le_of_lt hcq]
        ring,
      Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  obtain ⟨huniq, hother⟩ := finrank_bottomLayer_of_nonFreeCount_le_one D hDq (by omega)
    (by omega) hmod
  have hnf1 : nonFreeCount K D q = 1 := by
    rw [nonFreeCount, Finset.sum_eq_single (q - c - 1)
      (fun j hj hne => by
        have := hother j (Finset.mem_range.mp hj) hne
        exact Module.finrank_zero_of_subsingleton)
      (fun h => absurd (Finset.mem_range.mpr (by omega)) h), huniq]
  rcases lt_trichotomy k (q - 1) with hklt | rfl | hkgt
  · by_cases hkc : k = q - c - 1
    · subst hkc
      rw [huniq]
      split_ifs <;> omega
    · have := hother k hklt hkc
      rw [Module.finrank_zero_of_subsingleton]
      split_ifs <;> omega
  · rw [(BottomLayer.equivRangeOfPowEqZero D (by rwa [Nat.sub_add_cancel (by omega)])).finrank_eq]
    split_ifs <;> omega
  · have : Subsingleton (BottomLayer D k) := by
      simpa using (Layer.subsingleton_iff_bottomLayer D 0 k).mp
        (Layer.subsingleton_of_pow_eq_zero_of_le D hDq (by omega))
    rw [Module.finrank_zero_of_subsingleton]
    split_ifs <;> omega

end ShiftSubOne

section ShiftAddOne

variable {q m : ℕ} (hq : 2 ≤ q) (hchoose : ∀ j, 0 < j → j < q → (q.choose j : K) = 0)
  (hm : (m : K) ≠ 0)

include hq hchoose hm

theorem lieTensor_shift_add_one_pow_succ_mul_add_one :
    lieTensor (JordanBlock.shift K (q + 1)) (JordanBlock.shift K (m * q + 1)) ^
      ((m + 1) * q + 1) = 0 := by
  have hm1 : 1 ≤ m := Nat.pos_of_ne_zero fun h => hm (by simp [h])
  have hsub : (m - 1) * q + (q + 1) = m * q + 1 := by
    rw [← add_assoc, ← Nat.add_one_mul, Nat.sub_add_cancel hm1]
  rw [show (m + 1) * q + 1 = m * q + (q + 1) by nlinarith,
    lieTensor_shift_add_one_pow_add hq hchoose (q + 1), hsub, JordanBlock.shift_pow_self,
    JordanBlock.shift_pow_self]
  simp

open Classical in
/-- High bottom layers `m * q + j` of `J_{q + 1} ⊗ J_{m * q + 1}`. -/
theorem finrank_bottomLayer_shift_add_one_high (j : ℕ) :
    Module.finrank K (BottomLayer (lieTensor (JordanBlock.shift K (q + 1))
        (JordanBlock.shift K (m * q + 1))) (m * q + j)) =
      if ((m + 1 : ℕ) : K) ≠ 0 then
        (if j = q - 2 then 1 else 0) + (if j = q then 1 else 0)
      else if j = q - 1 then 2 else 0 := by
  have hm1 : 1 ≤ m := Nat.pos_of_ne_zero fun h => hm (by simp [h])
  let D := lieTensor (JordanBlock.shift K (q + 1)) (JordanBlock.shift K (m * q + 1))
  have hnil := lieTensor_shift_add_one_pow_succ_mul_add_one (K := K) hq hchoose hm
  have hran : ∀ t, Module.finrank K ↥(LinearMap.range (D ^ (m * q + t))) =
      if t < q then 2 * (q - t)
      else if t = q ∧ ((m + 1 : ℕ) : K) ≠ 0 then 1 else 0 := fun t => by
    rcases lt_trichotomy t q with ht | rfl | ht
    · simp only [ht, ↓reduceIte]
      exact finrank_range_shift_add_one_pow_add_lt hq hchoose hm ht
    · simp only [lt_self_iff_false, true_and, ↓reduceIte]
      rw [show m * t + t = (m + 1) * t by rw [Nat.add_one_mul]]
      exact finrank_range_shift_add_one_pow_succ_mul hq hchoose hm1
    · simp only [show ¬(t < q) by omega, show t ≠ q by omega, false_and, ↓reduceIte]
      have h0 : D ^ (m * q + t) = 0 := by
        rw [← Nat.add_sub_cancel' (show (m + 1) * q + 1 ≤ m * q + t by nlinarith), pow_add, hnil,
          zero_mul]
      rw [h0, LinearMap.range_zero, finrank_bot]
  have h2 := finrank_bottomLayer_add_two_mul_range_pow D (m * q + j)
  have hr0 := hran j
  have hr1 := hran (j + 1)
  have hr2 := hran (j + 2)
  rw [← Nat.add_assoc] at hr1 hr2
  rw [hr0, hr1, hr2] at h2
  change Module.finrank K (BottomLayer D (m * q + j)) = _
  by_cases hm1_ne : ((m + 1 : ℕ) : K) ≠ 0
  · simp only [ne_eq, hm1_ne, not_false_eq_true, and_true, ↓reduceIte] at h2 ⊢
    split_ifs at h2 ⊢ <;> omega
  · simp only [hm1_ne, and_false, ↓reduceIte] at h2 ⊢
    split_ifs at h2 ⊢ <;> omega

open Classical in
/-- Weighted sum over the high bottom layers `m * q ≤ s ≤ (m + 1) * q` of
`J_{q + 1} ⊗ J_{m * q + 1}`. -/
theorem sum_finrank_bottomLayer_shift_add_one_high (w : ℕ → ℕ) :
    ∑ s ∈ Finset.Ico (m * q) ((m + 1) * q + 1),
        w s * Module.finrank K (BottomLayer (lieTensor (JordanBlock.shift K (q + 1))
          (JordanBlock.shift K (m * q + 1))) s) =
      if ((m + 1 : ℕ) : K) ≠ 0 then w (m * q + (q - 2)) + w (m * q + q)
      else w (m * q + (q - 1)) * 2 := by
  have hsucc_mul : (m + 1) * q = m * q + q := Nat.add_one_mul m q
  let b : ℕ → ℕ := fun s =>
    Module.finrank K (BottomLayer (lieTensor (JordanBlock.shift K (q + 1))
      (JordanBlock.shift K (m * q + 1))) s)
  have hhi : ∀ j, b (m * q + j) = _ := finrank_bottomLayer_shift_add_one_high hq hchoose hm
  change ∑ s ∈ Finset.Ico (m * q) ((m + 1) * q + 1), w s * b s = _
  have hbij : ∑ s ∈ Finset.Ico (m * q) ((m + 1) * q + 1), w s * b s =
      ∑ j ∈ Finset.range (q + 1), w (m * q + j) * b (m * q + j) :=
    Finset.sum_bij (fun s _ => s - m * q)
      (fun s hs => Finset.mem_range.mpr (by
        have := Finset.mem_Ico.mp hs
        omega))
      (fun s₁ hs₁ s₂ hs₂ h => by
        have := Finset.mem_Ico.mp hs₁
        have := Finset.mem_Ico.mp hs₂
        omega)
      (fun j hj => ⟨m * q + j, Finset.mem_Ico.mpr ⟨by omega, by
        have := Finset.mem_range.mp hj
        omega⟩, by omega⟩)
      (fun s hs => by
        have := Finset.mem_Ico.mp hs
        rw [Nat.add_sub_cancel' this.1])
  rw [hbij, ← Finset.add_sum_erase _ _ (Finset.mem_range.mpr (show q - 2 < q + 1 by omega)),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr
      ⟨by omega, Finset.mem_range.mpr (show q - 1 < q + 1 by omega)⟩),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr
      ⟨by omega, Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr (show q < q + 1 by omega)⟩⟩),
    Finset.sum_eq_zero fun j hj => by
      have h1 := Finset.mem_erase.mp hj
      have h2 := Finset.mem_erase.mp h1.2
      have h3 := Finset.mem_erase.mp h2.2
      rw [hhi j]
      split_ifs <;> simp_all]
  simp only [hhi (q - 2), hhi (q - 1), hhi q, show q - 1 ≠ q - 2 by omega,
    show q ≠ q - 2 by omega, show q ≠ q - 1 by omega, show q - 2 ≠ q by omega,
    show q - 1 ≠ q by omega, show q - 2 ≠ q - 1 by omega, ↓reduceIte, add_zero]
  split_ifs <;> ring

open Classical in
/-- Exact `J_{q + 1} ⊗ J_{m * q + 1}` for `2 ≤ q` with vanishing middle binomials and `(m : K) ≠ 0`
(handling both `((m + 1 : ℕ) : K) ≠ 0` and `= 0`). -/
theorem finrank_bottomLayer_lieTensor_shift_add_one (k : ℕ) :
    Module.finrank K
        (BottomLayer (lieTensor (JordanBlock.shift K (q + 1))
          (JordanBlock.shift K (m * q + 1))) k) =
      (if k + 1 = (m - 1) * q + 1 then 1 else 0) + (if k + 1 = m * q then q - 2 else 0) +
        if ((m + 1 : ℕ) : K) ≠ 0 then
          (if k + 1 = (m + 1) * q - 1 then 1 else 0) + (if k + 1 = (m + 1) * q + 1 then 1 else 0)
        else if k + 1 = (m + 1) * q then 2 else 0 := by
  have hm1 : 1 ≤ m := Nat.pos_of_ne_zero fun h => hm (by simp [h])
  have hsub_mq : (m - 1) * q + q = m * q := by rw [← Nat.add_one_mul, Nat.sub_add_cancel hm1]
  have hsucc_mul : (m + 1) * q = m * q + q := Nat.add_one_mul m q
  have hmq_pos : 1 ≤ m * q := by nlinarith
  let D := lieTensor (JordanBlock.shift K (q + 1)) (JordanBlock.shift K (m * q + 1))
  have hfin := Module.rank_lt_aleph0 K ((Fin (q + 1) → K) ⊗[K] (Fin (m * q + 1) → K))
  have hDnil := lieTensor_shift_add_one_pow_succ_mul_add_one (K := K) hq hchoose hm
  have hhi := finrank_bottomLayer_shift_add_one_high hq hchoose hm
  have hker : Module.finrank K ↥(LinearMap.ker D) = q + 1 := by
    simpa [min_eq_left (by nlinarith : q + 1 ≤ m * q + 1)] using
      finrank_ker_lieTensor_shift (K := K) (q + 1) (m * q + 1)
  have hV : Module.finrank K ((Fin (q + 1) → K) ⊗[K] (Fin (m * q + 1) → K)) =
      (q + 1) * (m * q + 1) := by
    rw [Module.finrank_tensorProduct, Module.finrank_fin_fun, Module.finrank_fin_fun]
  have hbmq_ge : q - 2 ≤ Module.finrank K (BottomLayer D (m * q - 1)) := by
    have h2 := finrank_bottomLayer_add_two_mul_range_pow D (m * q - 1)
    have hr_pred : 3 * q ≤ Module.finrank K ↥(LinearMap.range (D ^ (m * q - 1))) :=
      le_finrank_range_shift_add_one_pow_pred hq hchoose hm
    have hr0 : Module.finrank K ↥(LinearMap.range (D ^ (m * q - 1 + 1))) = 2 * q := by
      rw [Nat.sub_add_cancel hmq_pos]
      simpa [D] using finrank_range_shift_add_one_pow_add_lt hq hchoose hm (by omega : 0 < q)
    have hr1 : Module.finrank K ↥(LinearMap.range (D ^ (m * q - 1 + 2))) = 2 * (q - 1) := by
      rw [show m * q - 1 + 2 = m * q + 1 by omega]
      exact finrank_range_shift_add_one_pow_add_lt hq hchoose hm (by omega : 1 < q)
    rw [hr0, hr1] at h2
    omega
  have hcnt := sum_finrank_bottomLayer_eq D hDnil hfin
  have htot := sum_mul_finrank_bottomLayer_eq D hDnil hfin
  have hhi_cnt : ∑ s ∈ Finset.Ico (m * q) ((m + 1) * q + 1),
      Module.finrank K (BottomLayer D s) = 2 := by
    have := sum_finrank_bottomLayer_shift_add_one_high hq hchoose hm fun _ => 1
    simp only [one_mul] at this
    rw [this]
    split_ifs <;> omega
  have hhi_dim : ∑ s ∈ Finset.Ico (m * q) ((m + 1) * q + 1),
      (s + 1) * Module.finrank K (BottomLayer D s) = 2 * (m + 1) * q := by
    rw [sum_finrank_bottomLayer_shift_add_one_high hq hchoose hm (· + 1), mul_assoc, hsucc_mul]
    split_ifs <;> omega
  have hrange : Finset.range (m * q) = Finset.range ((m * q - 1) + 1) :=
    congrArg Finset.range (by omega)
  rw [hker, ← Finset.sum_range_add_sum_Ico _ (show m * q ≤ (m + 1) * q + 1 by omega),
    hhi_cnt, hrange, Finset.sum_range_succ] at hcnt
  rw [hV, ← Finset.sum_range_add_sum_Ico _ (show m * q ≤ (m + 1) * q + 1 by omega),
    hhi_dim, hrange, Finset.sum_range_succ] at htot
  have hmq_sub : m * q - 1 + 1 = m * q := Nat.sub_add_cancel hmq_pos
  have hlow1 : ∑ s ∈ Finset.range (m * q - 1), Module.finrank K (BottomLayer D s) = 1 := by
    by_contra hne1
    have hlow0 : ∑ s ∈ Finset.range (m * q - 1), Module.finrank K (BottomLayer D s) = 0 := by omega
    rw [Finset.sum_eq_zero fun i hi => by
      rw [Finset.sum_eq_zero_iff.mp hlow0 i hi, mul_zero], zero_add,
      show Module.finrank K (BottomLayer D (m * q - 1)) = q - 1 by omega, hmq_sub] at htot
    have : m * q * (q - 1) + m * q = m * q * q := by
      rw [← mul_add_one, Nat.sub_add_cancel (by omega)]
    nlinarith only [htot, hsucc_mul, hq, hm1, this]
  have hbmq_val : Module.finrank K (BottomLayer D (m * q - 1)) = q - 2 := by omega
  obtain ⟨k₀, hk₀_mem, hk₀_ne⟩ : ∃ k₀ ∈ Finset.range (m * q - 1),
      Module.finrank K (BottomLayer D k₀) ≠ 0 := by
    by_contra hall
    push Not at hall
    have := Finset.sum_eq_zero hall
    omega
  have hk₀_1 : Module.finrank K (BottomLayer D k₀) = 1 :=
    le_antisymm ((Finset.single_le_sum (fun _ _ => Nat.zero_le _) hk₀_mem).trans hlow1.le)
      (Nat.pos_of_ne_zero hk₀_ne)
  have hother : ∀ s ∈ Finset.range (m * q - 1), s ≠ k₀ →
      Module.finrank K (BottomLayer D s) = 0 := fun s hs hne => by
    have her := Finset.add_sum_erase (Finset.range (m * q - 1))
      (fun i => Module.finrank K (BottomLayer D i)) hk₀_mem
    have her0 : ∑ i ∈ (Finset.range (m * q - 1)).erase k₀,
        Module.finrank K (BottomLayer D i) = 0 := by omega
    exact Finset.sum_eq_zero_iff.mp her0 s (Finset.mem_erase.mpr ⟨hne, hs⟩)
  rw [Finset.sum_eq_single k₀ (fun s hs hne => by rw [hother s hs hne, mul_zero])
    (fun h => absurd hk₀_mem h), hk₀_1, mul_one, hbmq_val, hmq_sub] at htot
  have hk₀_eq : k₀ + 1 = (m - 1) * q + 1 := by
    have : m * q * (q - 2) + 2 * (m * q) = m * q * q := by
      rw [mul_comm 2, ← mul_add, Nat.sub_add_cancel hq]
    nlinarith only [htot, hsub_mq, hsucc_mul, hq, hm1, this]
  change Module.finrank K (BottomLayer D k) = _
  by_cases hk_hi : m * q ≤ k
  · rcases Nat.exists_eq_add_of_le hk_hi with ⟨j, rfl⟩
    rw [hhi j]
    simp only [show m * q + j + 1 ≠ (m - 1) * q + 1 by omega, show m * q + j + 1 ≠ m * q by omega,
      show m * q + j + 1 = (m + 1) * q - 1 ↔ j = q - 2 by omega,
      show m * q + j + 1 = (m + 1) * q + 1 ↔ j = q by omega,
      show m * q + j + 1 = (m + 1) * q ↔ j = q - 1 by omega, ↓reduceIte, zero_add]
  · simp only [show k + 1 ≠ (m + 1) * q - 1 by omega, show k + 1 ≠ (m + 1) * q + 1 by omega,
      show k + 1 ≠ (m + 1) * q by omega, ↓reduceIte, add_zero, ite_self]
    by_cases hk_eq : k = m * q - 1
    · rw [hk_eq, hbmq_val, ite_eq_right (by omega), ite_eq_left (by omega), zero_add]
    · by_cases hkk₀ : k = k₀
      · rw [hkk₀, hk₀_1, hk₀_eq, ite_eq_left rfl, ite_eq_right (by omega), add_zero]
      · rw [hother k (Finset.mem_range.mpr (by omega)) hkk₀,
          ite_eq_right (by omega), ite_eq_right (by omega)]

end ShiftAddOne

end Module.End
