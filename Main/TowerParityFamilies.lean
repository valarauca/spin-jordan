/-
Copyright (c) 2026 Spin-Jordan Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Core.ExteriorLayerClosure
import Core.ExteriorPrimeLayer
import Main.CharThreeParity
import Main.ParityFamilies

/-!
# Additive Prime-Power Tower Lifts, `Main.TowerSettled`, and Level-3 Landmarks

1. **Subtraction tower lift** (`Main.exteriorParity_tower_sub_step`,
   `Main.exteriorParity_prime_pow_sub_of_truncSym`, `Main.exteriorParity_prime_pow_sub`): lifts
   `ExteriorParity K p (p ^ N - w)` across all levels `N ≥ 2` for every odd prime `p ≠ 2` up to
   the exact integer sharpness ceiling `w ≤ 2 * p + 2` (so `p ^ N - w ≥ 1` everywhere without `ℕ`
   truncated subtraction).
2. **Addition tower lift** (`Main.exteriorParity_tower_add_step`,
   `Main.exteriorParity_prime_pow_add`): lifts `ExteriorParity K p (p ^ N + w)` for `1 ≤ N`,
   `w ≤ p ^ N`, and `w ≤ 2 * p + 2 ∧ (w ≤ 2 * p ∨ 3 * (w - 2 * p) < p - 1)` (closing the
   `w = 2 * p` hole via `p ^ N + 2 * p = p ^ 1 * (p ^ (N - 1) + 2)`).
3. **Level-2 split** (`Main.exteriorParity_of_level2Split`) and **unified inductive closure**
   `Main.TowerSettled` (`Main.exteriorParity_of_towerSettled`), strictly subsuming Corollary 9,
   level-2 splits, `p ^ N ± w` additive towers, multiplicative `p ^ k`-towers, and char `3`.
4. **Non-vacuous Level-3 landmarks** in char `5` (`118, 122, 128`) and char `7` (`334, 338, 346`).
-/

open LinearMap Module Module.End
open TruncatedSymmetricAlgebra (mapDeg)
open scoped TensorProduct

namespace Main

universe u

section TowerFamilies

variable {K : Type u} [Field K] {p : ℕ} [Fact p.Prime] [CharP K p]

private theorem exteriorBlockLayerParity_of_lt_two_sq {w u c a : ℕ}
    (hw1 : 1 ≤ w) (hcp : c < p) (hfin : u * c < 2 * p ^ 2)
    (hpar : u % 2 = (w + c - 1) % 2)
    (hdegP : 2 * p ≤ u * c →
      (Core.exteriorExpAlg K).HasPSplitBlockLayerParity p p w u c) :
    (Core.exteriorExpAlg K).HasPSplitBlockLayerParity p a w u c := by
  have hp : p.Prime := Fact.out
  have hDp : ((JordanBlock.shift K c).lTensor (Fin u → K)) ^ p = 0 := by
    rw [Core.lTensor_pow, JordanBlock.shift_pow_eq_zero_of_le K hcp.le, LinearMap.lTensor_zero]
  have hx : IsNilpotent ((JordanBlock.unip K u).rTensor (Fin c → K) - 1) :=
    ⟨u, by simpa [JordanBlock.rTensor_unip_eq_one_add] using
      JordanBlock.rTensor_shift_pow_eq_zero K (le_refl u)⟩
  have hfin' : Module.finrank K ((Fin u → K) ⊗[K] (Fin c → K)) = u * c := by
    rw [Module.finrank_tensorProduct, Module.finrank_fin_fun, Module.finrank_fin_fun]
  have heven : Even (Module.finrank K ((Fin u → K) ⊗[K] (Fin c → K)) * (w + 1)) := by
    rw [hfin']
    by_cases hc2 : c % 2 = 0
    · obtain ⟨t, ht⟩ := Nat.dvd_of_mod_eq_zero hc2
      exact ⟨u * t * (w + 1), by rw [ht]; ring⟩
    · by_cases hw2 : w % 2 = 0
      · have hu2 : u % 2 = 0 := by omega
        obtain ⟨t, ht⟩ := Nat.dvd_of_mod_eq_zero hu2
        exact ⟨t * c * (w + 1), by rw [ht]; ring⟩
      · have hw1_2 : (w + 1) % 2 = 0 := by omega
        obtain ⟨t, ht⟩ := Nat.dvd_of_mod_eq_zero hw1_2
        exact ⟨u * c * t, by rw [ht]; ring⟩
  have h1 : HasLayerParity p ((JordanBlock.shift K c).lTensor (Fin u → K))
      ((JordanBlock.unip K u).rTensor (Fin c → K)) w :=
    hasLayerParity_lTensor_shift fun _ _ => by
      simpa [JordanBlock.unip] using HasParity.shift fun _ => hpar
  have hmod : ∀ m, (m * (w + 1) + 1) % 2 = (m * (w - 1) + 1) % 2 := fun m => by
    have : m * (w + 1) = m * (w - 1) + 2 * m := by
      rw [show w + 1 = (w - 1) + 2 by omega, mul_add, mul_comm m 2]
    omega
  have hall := Core.hasLayerParity_exteriorPower_of_finrank_lt_two_sq (δ := w) hDp hx heven
    (hfin' ▸ hfin) h1 (fun hle => by
      have hd := hdegP (hfin' ▸ hle)
      unfold Core.GradedExpAlg.HasPSplitBlockLayerParity at hd
      rw [Core.exteriorExpAlg_map, Core.exteriorExpAlg_map] at hd
      exact hd.congr_mod (hmod p).symm) a
  unfold Core.GradedExpAlg.HasPSplitBlockLayerParity
  rw [Core.exteriorExpAlg_map, Core.exteriorExpAlg_map]
  exact hall.congr_mod (hmod a)

private theorem exteriorBlockLayerParity_prime {w u a : ℕ} (hp2 : p ≠ 2)
    (hw1 : 1 ≤ w) (hu_pos : 0 < u) (hw_odd : w % 2 = u % 2) (hprev : ExteriorParity K p u) :
    (Core.exteriorExpAlg K).HasPSplitBlockLayerParity p a w u p := by
  have hp : p.Prime := Fact.out
  have hodd : p % 2 = 1 := (DistSl2.odd_prime_bounds hp2).2
  have hx : IsNilpotent (JordanBlock.unip K u - 1) :=
    ⟨u, by simpa [JordanBlock.unip] using JordanBlock.shift_pow_self K u⟩
  have hiff := (Core.exteriorPrimePowCyclicAlg K).hasLayerParity_tensor_primePow_iff
    (V := Fin u → K) (p := p) (r := 1) (a := a) (ε := a * (w - 1) + 1)
    hp (CharP.cast_eq_zero K p) hx
  rw [pow_one] at hiff
  unfold Core.GradedExpAlg.HasPSplitBlockLayerParity
  rw [Core.exteriorExpAlg_map, Core.exteriorExpAlg_map]
  refine hiff.mpr fun hdiv => ?_
  obtain ⟨b, rfl⟩ := hdiv
  rw [Nat.mul_div_cancel_left b hp.pos]
  refine (hprev b).congr_mod ?_
  have hpb : (p * b) % 2 = b % 2 := by rw [Nat.mul_mod, hodd]; omega
  have hwm : (w - 1) % 2 = (u - 1) % 2 := by omega
  rw [Nat.add_mod (b * _), Nat.add_mod (p * b * _), Nat.mul_mod b, Nat.mul_mod (p * b), hpb, hwm]

/-- **Additive Subtraction Tower Step:** lifts `ExteriorParity K p (p ^ (N - 1) - w)` to
`ExteriorParity K p (p ^ N - w)` for `2 ≤ N`, `w ≤ p ^ (N - 1)`, `w * (p - 1) < 2 * p ^ 2`, and
degree-`p` truncated symmetric parity at width `w`. -/
theorem exteriorParity_tower_sub_step {N w : ℕ} (hp2 : p ≠ 2)
    (hN : 2 ≤ N) (hws : w ≤ p ^ (N - 1)) (hmul : w * (p - 1) < 2 * p ^ 2)
    (htrunc : HasParity p (mapDeg K p (JordanBlock.unip K w) p - 1) w)
    (hprev : ExteriorParity K p (p ^ (N - 1) - w)) :
    ExteriorParity K p (p ^ N - w) := by
  have hp : p.Prime := Fact.out
  obtain ⟨hp3, hodd⟩ := DistSl2.odd_prime_bounds hp2
  let q := p ^ (N - 1)
  have hq_eq : p ^ (N - 2 + 1) = q := congrArg (p ^ ·) (by omega)
  have hq_pos : 0 < q := pow_pos hp.pos _
  have hpN_eq : p ^ N = p * q := by
    rw [show N = (N - 1) + 1 by omega, pow_succ, mul_comm]
  have hd_eq : (p - 1) * p ^ (N - 2 + 1) + (q - w) = p ^ N - w := by
    rw [hq_eq, hpN_eq, Nat.sub_mul, one_mul]
    have : q ≤ p * q := Nat.le_mul_of_pos_left q hp.pos
    omega
  have hd_q : (p - 1) * q + (q - w) = p ^ N - w := hq_eq ▸ hd_eq
  have hq_odd : q % 2 = 1 := by rw [Nat.pow_mod, hodd, one_pow, Nat.one_mod]
  have hpN_odd : p ^ N % 2 = 1 := by rw [Nat.pow_mod, hodd, one_pow, Nat.one_mod]
  have hw_lt_pN : w < p ^ N := by
    have : q < p * q := lt_mul_of_one_lt_left hq_pos hp.one_lt
    omega
  intro m
  rw [← hd_eq, ← Core.exteriorExpAlg_map]
  refine (Core.exteriorExpAlg K).hasParity_pSplit
    (Core.hasSingleBlockSplitting_exteriorExpAlg p m) (i := N - 2) (k := p - 1)
    (r := q - w) (n := m) ⟨hq_eq ▸ Nat.sub_le q w, Or.inl (by omega), fun a _ _ => ?_,
      fun b _ _ => ?_⟩
  · rw [hq_eq, hd_q, show q - (q - w) = w by omega]
    refine exteriorBlockLayerParity_of_lt_two_sq (by omega) (by omega) hmul
      (by omega) fun _ => ?_
    unfold Core.GradedExpAlg.HasPSplitBlockLayerParity
    rw [Core.exteriorExpAlg_map, Core.exteriorExpAlg_map]
    refine (Core.hasLayerParity_exteriorDegP_tensor_sub_one_iff hp (CharP.cast_eq_zero K p)).mpr
      (htrunc.congr_mod ?_)
    have hpm : (p * (p ^ N - w - 1)) % 2 = (p ^ N - w - 1) % 2 := by
      rw [Nat.mul_mod, hodd]; omega
    omega
  · rw [hq_eq, hd_q, show p - 1 + 1 = p by omega]
    rcases Nat.eq_zero_or_pos (q - w) with h0 | hpos
    · rw [h0]; exact (Core.exteriorExpAlg K).hasPSplitBlockLayerParity_zero (by omega)
    · exact exteriorBlockLayerParity_prime hp2 (by omega) hpos (by omega) hprev

/-- Prime-power subtraction tower `ExteriorParity K p (p ^ N - w)` for all `N ≥ 2` from degree-`p`
truncated symmetric parity at width `w` with `w ≤ p ^ 2` and `w * (p - 1) < 2 * p ^ 2`. -/
theorem exteriorParity_prime_pow_sub_of_truncSym {N w : ℕ} (hp2 : p ≠ 2)
    (hN : 2 ≤ N) (hw_sq : w ≤ p ^ 2) (hmul : w * (p - 1) < 2 * p ^ 2)
    (htrunc : HasParity p (mapDeg K p (JordanBlock.unip K w) p - 1) w) :
    ExteriorParity K p (p ^ N - w) := by
  have hp : p.Prime := Fact.out
  obtain ⟨hp3, hodd⟩ := DistSl2.odd_prime_bounds hp2
  induction N, hN using Nat.le_induction with
  | base =>
    have hp2_pos : 0 < p ^ 2 := pow_pos hp.pos 2
    refine exteriorParity_of_degP_of_lt_two_sq hp2 (by omega) ?_
    have hext := (Core.hasParity_truncSymDegP_sq_iff hp (CharP.cast_eq_zero K p) hw_sq).mp htrunc
    rcases Nat.eq_zero_or_pos (p ^ 2 - w) with h0 | hpos
    · rw [h0]; exact exteriorParity_of_lt_two_mul hp2 (by omega) p
    · exact hext.congr_mod (by rw [Nat.add_mod (p * _), Nat.mul_mod, hodd]; omega)
  | succ k hk ih =>
    have hw_k : w ≤ p ^ k := hw_sq.trans (Nat.pow_le_pow_right hp.pos hk)
    exact exteriorParity_tower_sub_step hp2 (by omega) hw_k hmul htrunc ih

/-- **Unconditional Odd-Prime Subtraction Tower:** `ExteriorParity K p (p ^ N - w)` for every odd
prime `p ≠ 2`, every level `N ≥ 2`, and every width `w ≤ 2 * p + 2` (exact integer ceiling since
`(2 * p + 2) * (p - 1) = 2 * p ^ 2 - 2 < 2 * p ^ 2`; `N ≥ 2` guarantees `p ^ N - w ≥ 1` with no
`ℕ` truncated subtraction). -/
theorem exteriorParity_prime_pow_sub {N w : ℕ} (hp2 : p ≠ 2) (hN : 2 ≤ N) (hw : w ≤ 2 * p + 2) :
    ExteriorParity K p (p ^ N - w) := by
  have hp3 : 3 ≤ p := (DistSl2.odd_prime_bounds hp2).1
  have hsq : w ≤ p ^ 2 := by
    have : 2 * p + 2 < p ^ 2 := by nlinarith
    omega
  have hmul : w * (p - 1) < 2 * p ^ 2 := by
    have h1 : w * (p - 1) ≤ (2 * p + 2) * (p - 1) := Nat.mul_le_mul_right _ hw
    have h2 : (2 * p + 2) * (p - 1) + 2 = 2 * p ^ 2 := by zify [show 1 ≤ p by omega]; ring
    omega
  exact exteriorParity_prime_pow_sub_of_truncSym hp2 hN hsq hmul
    (hasParity_truncSymDegP_of_weightGap hp2 (by omega) (WeightGapBound.of_le hp3 hw))

/-- **Additive Addition Tower Step:** lifts `ExteriorParity K p (p ^ N - w)` and `c = 2` degree-`p`
layer parity at width `w < p ^ 2` (`w ≤ p ^ N`, `1 ≤ N`) to `ExteriorParity K p (p ^ N + w)`. -/
theorem exteriorParity_tower_add_step {N w : ℕ} (hp2 : p ≠ 2)
    (hN : 1 ≤ N) (hws : w ≤ p ^ N) (hw_sq : w < p ^ 2)
    (hsub : ExteriorParity K p (p ^ N - w))
    (hc2 : (Core.exteriorExpAlg K).HasPSplitBlockLayerParity p p (p ^ N + w) w 2) :
    ExteriorParity K p (p ^ N + w) := by
  have hp : p.Prime := Fact.out
  obtain ⟨hp3, hodd⟩ := DistSl2.odd_prime_bounds hp2
  have hq_eq : p ^ (N - 1 + 1) = p ^ N := congrArg (p ^ ·) (by omega)
  have hpN_odd : p ^ N % 2 = 1 := by rw [Nat.pow_mod, hodd, one_pow, Nat.one_mod]
  have hpN_pos : 0 < p ^ N := pow_pos hp.pos N
  intro m
  rw [show p ^ N + w = 1 * p ^ (N - 1 + 1) + w by rw [hq_eq, one_mul], ← Core.exteriorExpAlg_map]
  refine (Core.exteriorExpAlg K).hasParity_pSplit
    (Core.hasSingleBlockSplitting_exteriorExpAlg p m) (i := N - 1) (k := 1) (r := w)
    (n := m) ⟨hq_eq ▸ hws, Or.inl (by omega), fun a _ _ => ?_, fun b _ _ => ?_⟩
  · rw [hq_eq]
    rcases Nat.eq_zero_or_pos (p ^ N - w) with h0 | hpos
    · rw [h0]; exact (Core.exteriorExpAlg K).hasPSplitBlockLayerParity_zero (by omega)
    · have hsuba := hsub a
      rw [← Core.exteriorExpAlg_map] at hsuba
      refine ((Core.exteriorExpAlg K).hasLayerParity_tensor_one (JordanBlock.unip K (p ^ N - w))
        hsuba).congr_mod ?_
      have : (p ^ N - w - 1) % 2 = (1 * p ^ N + w - 1) % 2 := by omega
      rw [Nat.add_mod (a * _), Nat.add_mod (a * _), Nat.mul_mod a, Nat.mul_mod a, this]
  · refine exteriorBlockLayerParity_of_lt_two_sq (by rw [hq_eq]; omega) (by omega)
      (by omega) (by rw [hq_eq]; omega) fun _ => by
      simpa only [hq_eq, one_mul] using hc2

/-- **Unconditional Odd-Prime Addition Tower (Full Theorem 8 Range + `w = 2 * p`):**
`ExteriorParity K p (p ^ N + w)` for every odd prime `p ≠ 2`, `1 ≤ N`, `w ≤ p ^ N`, and
`w ≤ 2 * p + 2 ∧ (w ≤ 2 * p ∨ 3 * (w - 2 * p) < p - 1)`. Closes the `w = 2 * p` hole across all
levels `N ≥ 2` via `p ^ N + 2 * p = p ^ 1 * (p ^ (N - 1) + 2)`. -/
theorem exteriorParity_prime_pow_add {N w : ℕ} (hp2 : p ≠ 2) (hN : 1 ≤ N) (hws : w ≤ p ^ N)
    (hw : w ≤ 2 * p + 2 ∧ (w ≤ 2 * p ∨ 3 * (w - 2 * p) < p - 1)) :
    ExteriorParity K p (p ^ N + w) := by
  have hp : p.Prime := Fact.out
  obtain ⟨hp3, hodd⟩ := DistSl2.odd_prime_bounds hp2
  have hc2_lift : ∀ {M u : ℕ}, 1 ≤ M →
      (u ≤ 2 * p - 1 ∨ (2 * p + 1 ≤ u ∧ 3 * (u - 2 * p) < p - 1)) →
      (Core.exteriorExpAlg K).HasPSplitBlockLayerParity p p (p ^ M + u) u 2 := fun {M u} _ hu => by
    have hpM_odd : p ^ M % 2 = 1 := by rw [Nat.pow_mod, hodd, one_pow, Nat.one_mod]
    have hpM_pos : 0 < p ^ M := pow_pos hp.pos M
    unfold Core.GradedExpAlg.HasPSplitBlockLayerParity
    rw [Core.exteriorExpAlg_map, Core.exteriorExpAlg_map]
    exact (Theory.ExteriorPower.hasLayerParity_exteriorDegP_c2 hp2 hu).congr_mod <| by
      rw [Nat.add_mod (p * (u + 2)), Nat.add_mod (p * (p ^ M + u - 1)), Nat.mul_mod p,
        Nat.mul_mod p, hodd]
      omega
  by_cases hw2p : w = 2 * p
  · subst hw2p
    have hN2 : 2 ≤ N := by
      by_contra hlt
      have h1 : N = 1 := by omega
      rw [h1, pow_one] at hws
      omega
    have hfac : p ^ N + 2 * p = p ^ 1 * (p ^ (N - 1) + 2) := by
      rw [pow_one, mul_add, ← pow_succ', show N - 1 + 1 = N by omega, mul_comm p 2]
    rw [hfac]
    have hsub2 : ExteriorParity K p (p ^ (N - 1) - 2) := by
      rcases eq_or_lt_of_le hN2 with rfl | hN3
      · exact exteriorParity_of_lt_two_mul hp2 (by rw [show 2 - 1 = 1 by omega, pow_one]; omega)
      · exact exteriorParity_prime_pow_sub hp2 (by omega) (by omega)
    have h2_le : 2 ≤ p ^ (N - 1) := by
      have : p ≤ p ^ (N - 1) := le_self_pow₀ hp.one_le (by omega)
      omega
    exact exteriorParity_mul_prime_pow hp2
      (exteriorParity_tower_add_step hp2 (by omega) h2_le (by nlinarith) hsub2
        (hc2_lift (by omega) (Or.inl (by omega)))) 1
  · have hsub : ExteriorParity K p (p ^ N - w) := by
      rcases eq_or_lt_of_le hN with rfl | hN2
      · exact exteriorParity_of_lt_two_mul hp2 (by rw [pow_one]; omega)
      · exact exteriorParity_prime_pow_sub hp2 hN2 hw.1
    exact exteriorParity_tower_add_step hp2 hN hws (by nlinarith) hsub
      (hc2_lift hN (by
        by_cases hle : w ≤ 2 * p - 1
        · exact Or.inl hle
        · exact Or.inr ⟨by omega, hw.2.resolve_left (by omega)⟩))

/-- **Level-2 Split Exterior Parity:** establishes `ExteriorParity K p (k * p + r)` for `1 ≤ k`,
`k + 1 ≤ p`, `r ≤ p` whenever both `pSplit` summands `(p - r, k)` and `(r, k + 1)` lie in the
small-product (`< 2 * p`), `c = 2`, `c = p - 1`, or `c = p` regimes (e.g. `d = 24 = 3 * 7 + 3`
at `p = 7`). -/
theorem exteriorParity_of_level2Split {k r : ℕ} (hp2 : p ≠ 2)
    (hk1 : 1 ≤ k) (hkp : k + 1 ≤ p) (hrp : r ≤ p)
    (hL : (p - r) * k < 2 * p ∨ k = 2 ∨ k = p - 1)
    (hR : r * (k + 1) < 2 * p ∨ k + 1 = 2 ∨ k + 1 = p - 1 ∨ k + 1 = p) :
    ExteriorParity K p (k * p + r) := by
  have hp : p.Prime := Fact.out
  obtain ⟨hp3, hodd⟩ := DistSl2.odd_prime_bounds hp2
  have hw_lt : k * p + r < 2 * p ^ 2 := by nlinarith
  have hw1 : 1 ≤ k * p + r := by nlinarith
  have hblk : ∀ {u c : ℕ}, u ≤ p → 1 ≤ c → c ≤ p →
      (c < p → u % 2 = (k * p + r + c - 1) % 2) →
      (c = p → (k * p + r) % 2 = u % 2) →
      (u * c < 2 * p ∨ c = 2 ∨ c = p - 1 ∨ c = p) →
      (Core.exteriorExpAlg K).HasPSplitBlockLayerParity p p (k * p + r) u c := by
    intro u c hup hc1 hcp' hpar hpar_p hcond
    by_cases hcp : c = p
    · subst hcp
      rcases Nat.eq_zero_or_pos u with rfl | hu_pos
      · exact (Core.exteriorExpAlg K).hasPSplitBlockLayerParity_zero hp.one_le
      · exact exteriorBlockLayerParity_prime hp2 hw1 hu_pos (hpar_p rfl)
          (exteriorParity_of_lt_two_mul hp2 (by omega))
    · have hclt : c < p := lt_of_le_of_ne hcp' hcp
      rcases hcond with hlt | rfl | rfl | hbad
      · have hsq : p ≤ p ^ 2 := by nlinarith
        exact exteriorBlockLayerParity_of_lt_two_sq hw1 hclt
          (by omega) (hpar hclt) fun hge => by omega
      · unfold Core.GradedExpAlg.HasPSplitBlockLayerParity
        rw [Core.exteriorExpAlg_map, Core.exteriorExpAlg_map]
        refine (Theory.ExteriorPower.hasLayerParity_exteriorDegP_c2 hp2
          (Or.inl (by omega : u ≤ 2 * p - 1))).congr_mod ?_
        have := hpar hclt
        rw [Nat.add_mod (p * (u + 2)), Nat.add_mod (p * (k * p + r - 1)), Nat.mul_mod p,
          Nat.mul_mod p, hodd]
        omega
      · unfold Core.GradedExpAlg.HasPSplitBlockLayerParity
        rw [Core.exteriorExpAlg_map, Core.exteriorExpAlg_map]
        refine (Core.hasLayerParity_exteriorDegP_tensor_sub_one_iff hp
          (CharP.cast_eq_zero K p)).mpr ?_
        have htr := hasParity_truncSymDegP_of_weightGap (K := K) hp2 (w := u) (by omega)
          (WeightGapBound.of_le hp3 (by omega))
        refine htr.congr_mod ?_
        have := hpar hclt
        have hpm : (p * (k * p + r - 1)) % 2 = (k * p + r - 1) % 2 := by
          rw [Nat.mul_mod, hodd]; omega
        omega
      · exact absurd hbad hcp
  refine exteriorParity_of_degP_of_lt_two_sq hp2 hw_lt ?_
  rw [show k * p + r = k * p ^ (0 + 1) + r by rw [pow_one], ← Core.exteriorExpAlg_map]
  exact (Core.exteriorExpAlg K).hasParity_pSplit
    (Core.hasSingleBlockSplitting_exteriorExpAlg p p) (i := 0) (k := k) (r := r) (n := p)
    ⟨by simpa [pow_one] using hrp, Or.inl hkp,
      fun a hap ha => by
        rw [show a = p from le_antisymm ha hap, pow_one]
        exact hblk (by omega) hk1 (by omega) (fun _ => by
          have : (k * p) % 2 = k % 2 := by rw [Nat.mul_mod, hodd]; omega
          omega) (fun h => by omega) (hL.imp id fun h => h.imp id Or.inl),
      fun b hbp hb => by
        rw [show b = p from le_antisymm hb hbp, pow_one]
        exact hblk hrp (by omega) hkp (fun _ => by
          have : (k * p) % 2 = k % 2 := by rw [Nat.mul_mod, hodd]; omega
          omega) (fun hk1p => by
          have hk_even : k % 2 = 0 := by omega
          have : (k * p) % 2 = 0 := by rw [Nat.mul_mod, hk_even]; omega
          omega) hR⟩

/-- Unified inductive closure of settled odd-prime Jordan block sizes for `Main.ExteriorParity`:
strictly subsumes Corollary 9, level-2 splits (`exteriorParity_of_level2Split`), additive
`p ^ N - w` (`N ≥ 2`, `w ≤ 2 * p + 2`) and `p ^ N + w` (`1 ≤ N`, `w ≤ p ^ N`, full Theorem 8
range plus `w = 2 * p`) towers, multiplicative `p ^ k`-towers, and unconditional char `3`. -/
inductive TowerSettled (p : ℕ) : ℕ → Prop
  | corollary9 {d : ℕ} :
      Corollary9EvenBand p d ∨ (8 ≤ p ∧ d = p ^ 2 + 2 * p + 2) → TowerSettled p d
  | level2Split {k r : ℕ} :
      1 ≤ k → k + 1 ≤ p → r ≤ p →
      ((p - r) * k < 2 * p ∨ k = 2 ∨ k = p - 1) →
      (r * (k + 1) < 2 * p ∨ k + 1 = 2 ∨ k + 1 = p - 1 ∨ k + 1 = p) →
      TowerSettled p (k * p + r)
  | primePowSub (N w : ℕ) :
      2 ≤ N → w ≤ 2 * p + 2 → TowerSettled p (p ^ N - w)
  | primePowAdd (N w : ℕ) :
      1 ≤ N → w ≤ p ^ N →
      w ≤ 2 * p + 2 ∧ (w ≤ 2 * p ∨ 3 * (w - 2 * p) < p - 1) →
      TowerSettled p (p ^ N + w)
  | mulPrimePow (k : ℕ) {d : ℕ} :
      TowerSettled p d → TowerSettled p (p ^ k * d)
  | charThree (d : ℕ) :
      p = 3 → TowerSettled p d

/-- Master inductive theorem: every `Main.TowerSettled p d` satisfies `Main.ExteriorParity K p d`
for every odd prime `p ≠ 2`. -/
theorem exteriorParity_of_towerSettled {d : ℕ} (hp2 : p ≠ 2) (hd : TowerSettled p d) :
    ExteriorParity K p d := by
  induction hd with
  | corollary9 h => exact exteriorParity_corollary9 hp2 h
  | level2Split hk1 hkp hrp hL hR => exact exteriorParity_of_level2Split hp2 hk1 hkp hrp hL hR
  | primePowSub N w hN hw => exact exteriorParity_prime_pow_sub hp2 hN hw
  | primePowAdd N w hN hws hw => exact exteriorParity_prime_pow_add hp2 hN hws hw
  | mulPrimePow k _ ih => exact exteriorParity_mul_prime_pow hp2 ih k
  | charThree d h3 => subst h3; exact exteriorParity_char3 d

/-- All-odd-primes Level-3 landmarks (`p ^ 3 - (p + 2)`, `p ^ 3 - (p - 2)`, `p ^ 3 + 3`). -/
theorem exteriorParity_level3_landmarks {d : ℕ} (hp2 : p ≠ 2)
    (hd : d = p ^ 3 - (p + 2) ∨ d = p ^ 3 - (p - 2) ∨ d = p ^ 3 + 3) :
    ExteriorParity K p d := by
  have hp3 : 3 ≤ p := (DistSl2.odd_prime_bounds hp2).1
  have h3_le : 3 ≤ p ^ 3 := hp3.trans (le_self_pow₀ (by omega) (by decide))
  refine exteriorParity_of_towerSettled hp2 ?_
  rcases hd with rfl | rfl | rfl
  · exact .primePowSub 3 (p + 2) (by omega) (by omega)
  · exact .primePowSub 3 (p - 2) (by omega) (by omega)
  · exact .primePowAdd 3 3 (by omega) h3_le ⟨by omega, Or.inl (by omega)⟩

/-- Non-vacuous Level-3 characteristic-`5` landmarks (`5^3 - 7 = 118`, `5^3 - 3 = 122`,
`5^3 + 3 = 128`, all strictly above `2 * 5^2 = 50` and not multiples of `5`). -/
theorem exteriorParity_char5_level3_landmarks {K : Type u} [Field K] [CharP K 5]
    {d : ℕ} (hd : d = 118 ∨ d = 122 ∨ d = 128) : ExteriorParity K 5 d :=
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  exteriorParity_level3_landmarks (by decide) hd

/-- Non-vacuous Level-3 characteristic-`7` landmarks (`7^3 - 9 = 334`, `7^3 - 5 = 338`,
`7^3 + 3 = 346`, all strictly above `2 * 7^2 = 98` and not multiples of `7`). -/
theorem exteriorParity_char7_level3_landmarks {K : Type u} [Field K] [CharP K 7]
    {d : ℕ} (hd : d = 334 ∨ d = 338 ∨ d = 346) : ExteriorParity K 7 d :=
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  exteriorParity_level3_landmarks (by decide) hd

end TowerFamilies

end Main
