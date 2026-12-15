/-
Copyright (c) 2026 Spin-Jordan Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Core.ExteriorPrimeLayer
import Core.ParityClosure
import Core.TruncSymJordanLayers
import Theory.CharThree.Ver3TensorLayers
import Main.ParityFamilies
import Theory.TruncatedSymmetricPower.SingleBlockSplitting

/-!
# Unconditional Characteristic-`3` Exterior and Truncated-Symmetric Parity

Proves unconditional characteristic-`3` Jordan-block parity in all dimensions and all degrees:
* `Main.exteriorParity_char3` and `Main.truncSymParity_char3` (single Jordan blocks `J_d`),
* `Main.exteriorPower_parity_char3` and `Main.truncSym_parity_char3` (arbitrary finite-dimensional
  unipotent `1 + D` with uniform Jordan-block parity `∀ c, blockCount D c ≠ 0 → c % 2 = δ % 2`).
-/

open LinearMap Module Module.End TruncatedSymmetricAlgebra
open scoped TensorProduct

namespace Main

universe u

variable {K : Type u} [Field K] [CharP K 3]

private local instance : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

private theorem truncSymParity_char3_base {d : ℕ} (hd : d ≤ 3) (m : ℕ) :
    HasParity 3 (mapDeg K 3 (JordanBlock.unip K d) m - 1) (m * (d - 1) + 1) := by
  have hp0 : (3 : K) = 0 := CharP.cast_eq_zero K 3
  have hpow : (mapDeg K 3 (JordanBlock.unip K d) m - 1) ^ 3 = 0 :=
    (Core.truncSymExpAlg K 3 (by decide)
      (fun _ => choose_prime_eq_zero_of_natCast_eq_zero Nat.prime_three
        hp0)).map_one_add_sub_one_pow_p_eq_zero (JordanBlock.shift_pow_eq_zero_of_le K hd) m
  have hunip1 (h : d ≤ 1) : JordanBlock.unip K d = 1 := by
    rw [JordanBlock.unip, show JordanBlock.shift K d = 0 from
      LinearMap.ext fun _ => funext fun i => by simp [JordanBlock.shift]; omega, add_zero]
  by_cases h1 : d ≤ 1
  · rw [hunip1 h1, Module.End.one_eq_id, mapDeg_id, ← Module.End.one_eq_id, sub_self,
      show d - 1 = 0 by omega, mul_zero, zero_add]
    exact HasParity.zero
  · intro c hc0 hndvd hbc
    have hlt : c < 3 := by
      by_contra hge
      exact hbc (blockCount_eq_zero_of_pow_eq_zero hpow (by omega))
    simp only [blockCount, Nat.ne_of_gt hc0, ↓reduceIte] at hbc
    have hif {P : Prop} [Decidable P] (h : (if P then 1 else 0) ≠ 0) : P :=
      if hP : P then hP else absurd (ite_eq_right hP) h
    rcases show d = 2 ∨ d = 3 ^ 1 by omega with rfl | rfl
    · rw [Core.finrank_bottomLayer_truncSym_jordanTwo (K := K) (p := 3)
        Nat.prime_three hp0 (by omega)] at hbc
      have := hif hbc
      omega
    · rw [Core.finrank_bottomLayer_truncSym_jordanPrime (K := K) (p := 3) (q := 3) (r := 1)
        Nat.prime_three hp0 (by decide)
        (fun _ => choose_prime_eq_zero_of_natCast_eq_zero Nat.prime_three hp0) (by omega)] at hbc
      have := hif hbc
      omega

private theorem char3_block_layer_parity {d u c a : ℕ}
    (hc1 : 1 ≤ c) (hc3 : c ≤ 3) (ha : 3 ≤ a) (hpar : (u + c) % 2 = (d - 1) % 2)
    (ihE : ExteriorParity K 3 u)
    (ihT : ∀ m, HasParity 3 (mapDeg K 3 (JordanBlock.unip K u) m - 1) (m * (u - 1) + 1)) :
    (Core.exteriorExpAlg K).HasPSplitBlockLayerParity 3 a d u c ∧
      (Core.truncSymExpAlg K 3 (by decide) (fun _ =>
        choose_prime_eq_zero_of_natCast_eq_zero Nat.prime_three
          (CharP.cast_eq_zero K 3))).HasPSplitBlockLayerParity 3 a d u c := by
  have hp0 : (3 : K) = 0 := CharP.cast_eq_zero K 3
  let hchoose : ∀ k, 0 < k → k < 3 → ((3 : ℕ).choose k : K) = 0 :=
    fun _ => choose_prime_eq_zero_of_natCast_eq_zero Nat.prime_three hp0
  rcases Nat.eq_zero_or_pos u with rfl | hu1
  · exact ⟨(Core.exteriorExpAlg K).hasPSplitBlockLayerParity_zero (by omega),
      (Core.truncSymExpAlg K 3 (by decide) hchoose).hasPSplitBlockLayerParity_zero (by omega)⟩
  · have hnil : IsNilpotent (JordanBlock.unip K u - 1) :=
      ⟨u, by simpa [JordanBlock.unip] using JordanBlock.shift_pow_self K u⟩
    have hmul_mod {x y n : ℕ} (hxy : x % 2 = y % 2) : (n * x + 1) % 2 = (n * y + 1) % 2 := by
      rw [Nat.add_mod (n * x), Nat.add_mod (n * y), Nat.mul_mod n x, Nat.mul_mod n y, hxy]
    interval_cases c
    · have hmod := hmul_mod (n := a) (show (u - 1) % 2 = (d - 1) % 2 by omega)
      refine ⟨(Core.exteriorExpAlg K).hasLayerParity_tensor_one (JordanBlock.unip K u)
          (by rw [Core.exteriorExpAlg_map]; exact (ihE a).congr_mod hmod),
        (Core.truncSymExpAlg K 3 (by decide) hchoose).hasLayerParity_tensor_one
          (JordanBlock.unip K u) ((ihT a).congr_mod hmod)⟩
    · refine ⟨?_, (Theory.CharThree.hasLayerParity_truncSym_tensor_two_char3 hnil (δ := u - 1)
          fun m _ => ihE m).congr_mod (hmul_mod (n := a) (by omega))⟩
      unfold Core.GradedExpAlg.HasPSplitBlockLayerParity
      rw [Core.exteriorExpAlg_map, Core.exteriorExpAlg_map,
        Theory.CharThree.hasLayerParity_exterior_tensor_two_char3_iff]
      refine (ihT a).congr_mod ?_
      have h1 := hmul_mod (n := a) (show (u - 1) % 2 = (d - 1 + 1) % 2 by omega)
      rw [mul_add, mul_one] at h1
      omega
    · have hdiv_mod {b : ℕ} (hab : a = 3 * b) : (b * (u - 1) + 1) % 2 = (a * (d - 1) + 1) % 2 := by
        rw [hab, mul_assoc, Nat.add_mod (b * _), Nat.add_mod (3 * _),
          Nat.mul_mod 3, show 3 % 2 = 1 by decide, one_mul, Nat.mod_mod,
          Nat.mul_mod b (u - 1), Nat.mul_mod b (d - 1), show (u - 1) % 2 = (d - 1) % 2 by omega]
      refine ⟨?_, ((Core.truncSymPrimePowCyclicAlg K 3 (by decide)
            hchoose).hasLayerParity_tensor_primePow_iff (p := 3) (r := 1) Nat.prime_three hp0
            hnil).mpr fun hdvd =>
          (ihT (a / 3)).congr_mod (hdiv_mod (Nat.mul_div_cancel' hdvd).symm)⟩
      unfold Core.GradedExpAlg.HasPSplitBlockLayerParity
      rw [Core.exteriorExpAlg_map, Core.exteriorExpAlg_map]
      exact ((Core.exteriorPrimePowCyclicAlg K).hasLayerParity_tensor_primePow_iff (p := 3) (r := 1)
        Nat.prime_three hp0 hnil).mpr fun hdvd =>
          (ihE (a / 3)).congr_mod (hdiv_mod (Nat.mul_div_cancel' hdvd).symm)

private theorem char3_mutual_parity (d : ℕ) :
    ExteriorParity K 3 d ∧
    ∀ m : ℕ, HasParity 3 (mapDeg K 3 (JordanBlock.unip K d) m - 1) (m * (d - 1) + 1) := by
  refine Nat.strongRecOn d fun d ih => ?_
  by_cases hd3 : d ≤ 3
  · exact ⟨exteriorParity_of_lt_two_mul (by decide) (by omega), truncSymParity_char3_base hd3⟩
  · let i := Nat.log 3 (d - 1) - 1
    let q := 3 ^ (i + 1)
    have hq_eq : q = 3 ^ Nat.log 3 (d - 1) :=
      congrArg (3 ^ ·) (Nat.sub_add_cancel (Nat.le_log_of_pow_le (by decide) (by omega)))
    have hq_le : q ≤ d - 1 := hq_eq ▸ Nat.pow_log_le_self 3 (by omega)
    have hq_lt : d - 1 < 3 * q := by
      simpa [hq_eq, pow_succ, mul_comm] using Nat.lt_pow_succ_log_self (by decide : 1 < 3) (d - 1)
    let k := (d - 1) / q
    have hk1 : 1 ≤ k := Nat.div_pos hq_le (by positivity)
    have hk2 : k ≤ 2 := Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul (by omega))
    let r := d - k * q
    have hkq_le : k * q ≤ d - 1 := Nat.div_mul_le_self (d - 1) q
    have hkq_lt : d - 1 < k * q + q := Nat.lt_div_mul_add (a := d - 1) (b := q) (by positivity)
    have hkq_pos : 1 ≤ k * q := Nat.mul_pos hk1 (by positivity)
    have hd_eq : k * q + r = d := by omega
    have hq_odd : q % 2 = 1 := by simp [q, Nat.pow_mod]
    have hmod_kq : (k * q) % 2 = k % 2 := by rw [Nat.mul_mod, hq_odd, mul_one, Nat.mod_mod]
    have hblk1 (a : ℕ) (ha : 3 ≤ a) := char3_block_layer_parity (K := K) (d := d) (c := k)
      hk1 (by omega) ha (by omega) (ih (q - r) (by omega)).1 (ih (q - r) (by omega)).2
    have hblk2 (a : ℕ) (ha : 3 ≤ a) := char3_block_layer_parity (K := K) (d := d) (c := k + 1)
      (by omega) (by omega) ha (by omega) (ih r (by omega)).1 (ih r (by omega)).2
    dsimp only [q] at hd_eq
    refine ⟨fun m => ?_, fun m => ?_⟩
    · have hres := (Core.exteriorExpAlg K).hasParity_pSplit
        (Core.hasSingleBlockSplitting_exteriorExpAlg 3 m) (i := i) (k := k) (r := r)
        ⟨by omega, Or.inl (by omega), fun a ha _ => hd_eq.symm ▸ (hblk1 a ha).1,
          fun b hb _ => hd_eq.symm ▸ (hblk2 b hb).1⟩
      rwa [Core.exteriorExpAlg_map, hd_eq] at hres
    · have hres := Theory.TruncatedSymmetricPower.hasParity_truncSym_pSplit (K := K) (p := 3)
        (i := i) (k := k) (r := r) (n := m) ⟨by omega, Or.inl (by omega),
          fun a ha _ => hd_eq.symm ▸ (hblk1 a ha).2, fun b hb _ => hd_eq.symm ▸ (hblk2 b hb).2⟩
      rwa [hd_eq] at hres

/-- Unconditional characteristic-`3` single-Jordan-block exterior parity `⋀^m(J_d)` for all `d`. -/
theorem exteriorParity_char3 (d : ℕ) : ExteriorParity K 3 d :=
  (char3_mutual_parity (K := K) d).1

/-- Unconditional characteristic-`3` single-Jordan-block truncated-symmetric parity `S̄₃^m(J_d)`. -/
theorem truncSymParity_char3 (d m : ℕ) :
    HasParity 3 (mapDeg K 3 (JordanBlock.unip K d) m - 1) (m * (d - 1) + 1) :=
  (char3_mutual_parity (K := K) d).2 m

section MultiBlock

variable {V : Type*} [AddCommGroup V] [Module K V] [Module.Finite K V]
  {D : Module.End K V} {δ : ℕ} (hD : IsNilpotent D)
  (hpar : ∀ c, blockCount D c ≠ 0 → c % 2 = δ % 2)
include hD hpar

/-- Unconditional characteristic-`3` exterior-power parity for any finite-dimensional unipotent
`1 + D` with uniform Jordan-block parity `∀ c, blockCount D c ≠ 0 → c % 2 = δ % 2`. -/
theorem exteriorPower_parity_char3 (m : ℕ) :
    HasParity 3 (exteriorPower.map m (1 + D) - 1) (m * (δ + 1) + 1) :=
  exteriorPower_hasParity_of_exteriorParity hD hpar (fun d _ => exteriorParity_char3 d) m

/-- Unconditional characteristic-`3` truncated-symmetric-power parity for any finite-dimensional
unipotent `1 + D` with uniform Jordan-block parity `∀ c, blockCount D c ≠ 0 → c % 2 = δ % 2`. -/
theorem truncSym_parity_char3 (m : ℕ) :
    HasParity 3 (mapDeg K 3 (1 + D) m - 1) (m * (δ + 1) + 1) :=
  let e : V ≃ₗ[K] (Fin (Module.finrank K V) → K) := (Module.finBasis K V).equivFun
  let F := Core.truncSymExpAlg K 3 (by decide)
    (fun _ => choose_prime_eq_zero_of_natCast_eq_zero Nat.prime_three (CharP.cast_eq_zero K 3))
  F.hasParity_of_jordanBlock_of_equiv e (mapDegEquiv 3 e m)
    (mapDegEquiv_intertwine_one_add 3 m e (intertwine_of_conj_eq rfl))
    hD hpar (fun d _ k => truncSymParity_char3 (K := K) d k)

end MultiBlock

end Main
