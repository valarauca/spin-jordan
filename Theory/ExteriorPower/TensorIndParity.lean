/-
Copyright (c) 2026 Spin-Jordan Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Core.GreenRingCongr
import Core.TensorIndBridge
import Theory.ExteriorPower.HigherWidthLayerParity

/-!
# Unconditional Odd-Prime `tenOp (p ^ r)` Parity and Cyclic-Induction Exterior-Power Lift

Over an arbitrary field `K` of odd prime characteristic `p ≠ 2` and any finite-dimensional
unipotent `(V, g)` (`K : Type u`, `V : Type v` independent universes):
* `Theory.ExteriorPower.hasParity_tenOp`: for every `r : ℕ`, `HasParity p (g - 1) ε` lifts to
  `HasParity p (tenOp (p ^ r) g - 1) ε`.
* `Theory.ExteriorPower.hasParity_exteriorPower_cyclicInd`: for arbitrary `k m ε : ℕ`,
  `p ^ k ∣ m → HasParity p (exteriorPower.map (m / p ^ k) g - 1) ε` lifts to
  `HasParity p (exteriorPower.map m (cyclicInd (p ^ k) g) - 1) ε`.
-/

open LinearMap Module Module.End
open scoped TensorProduct

namespace Theory.ExteriorPower

universe u v
variable {K : Type u} [Field K] {p : ℕ} [Fact p.Prime] [CharP K p]

/-- Green-ring monotonicity for `tenOp p`: if `J_e` occurs in `J_a ⊗ J_b`, then `tenOp p` parity
on `J_a` and `J_b` transfers to `J_e`. -/
private theorem hasParity_tenOp_unip_of_lieTensor_ne_zero {a b e ε₁ ε₂ : ℕ}
    (ha : HasParity p (tenOp p (JordanBlock.unip K a) - 1) ε₁)
    (hb : HasParity p (tenOp p (JordanBlock.unip K b) - 1) ε₂)
    (hbc : blockCount (lieTensor (JordanBlock.shift K a) (JordanBlock.shift K b)) e ≠ 0) :
    HasParity p (tenOp p (JordanBlock.unip K e) - 1) (ε₁ + ε₂ + 1) := by
  have hp : p.Prime := Fact.out
  have hp0 : (p : K) = 0 := CharP.cast_eq_zero K p
  have hch : ∀ k, 0 < k → k < p → (p.choose k : K) = 0 :=
    fun _ => choose_prime_eq_zero_of_natCast_eq_zero hp hp0
  let g := TensorProduct.map (JordanBlock.unip K a) (JordanBlock.unip K b)
  have hg_sub : g - 1 = groupTensor (JordanBlock.shift K a) (JordanBlock.shift K b) := by
    simp [g, tensorMap_sub_one, JordanBlock.unip]
  have hnil_a : IsNilpotent (JordanBlock.shift K a) := ⟨a, JordanBlock.shift_pow_self K a⟩
  have hnil_b : IsNilpotent (JordanBlock.shift K b) := ⟨b, JordanBlock.shift_pow_self K b⟩
  have hg_nil : IsNilpotent (g - 1) := hg_sub ▸ hnil_a.groupTensor hnil_b
  have hbc_g : blockCount (g - 1) e ≠ 0 := by
    rwa [hg_sub, ← blockCount_lieTensor_eq_groupTensor hnil_a hnil_b.isUnit_one_add e]
  have hten_par : HasParity p (tenOp p g - 1) (ε₁ + ε₂ + 1) := by
    refine (hasParity_iff_of_equiv
      (PiTensorProduct.tensorDistrib K (fun _ : Fin p => Fin a → K)
        (fun _ : Fin p => Fin b → K))
      (intertwine_sub_one_iff.mpr (tensorDistrib_comp_tenOp p _ _))).mpr ?_
    rw [tensorMap_sub_one]
    exact hasParity_groupTensor
      (IsNilpotent.tenOp_sub_one hp.one_le hch (by simpa [JordanBlock.unip] using hnil_a))
      (IsNilpotent.tenOp_sub_one hp.one_le hch (by simpa [JordanBlock.unip] using hnil_b))
      ha hb
  intro c hc hpc hne
  have hle := mul_blockCount_tenOp_unip_le (r := 1) hp hp0 hg_nil hpc (e := e)
  rw [pow_one] at hle
  exact hten_par c hc hpc
    (Nat.ne_of_gt (lt_of_lt_of_le (Nat.pos_of_ne_zero (mul_ne_zero hbc_g hne)) hle))

/-- Base level `1 ≤ e < p` of `tenOp p` parity on Jordan blocks. -/
private theorem hasParity_tenOp_unip_lt_prime (hp2 : p ≠ 2) :
    ∀ {e : ℕ}, 1 ≤ e → e < p → HasParity p (tenOp p (JordanBlock.unip K e) - 1) e := by
  intro e
  induction e using Nat.strong_induction_on with
  | h e ih =>
    intro he1 heltp
    rcases show e = 1 ∨ e = 2 ∨ 3 ≤ e by omega with rfl | rfl | he3
    · have hunip1 : JordanBlock.unip K 1 = 1 := by
        ext v i
        simp [JordanBlock.unip, JordanBlock.shift, Fin.eq_zero i]
      rw [hunip1, tenOp_one_of_cyclic (fun _ : Fin 1 => (1 : K))
        (fun x => ⟨x 0, funext fun i => by simp [Fin.eq_zero i]⟩), sub_self]
      exact HasParity.zero
    · have hsame := SameModIp.exteriorPower_primePow_unip (R := K) (r := 1) (e := 2)
        Fact.out (CharP.cast_eq_zero K p)
      rw [pow_one] at hsame
      refine ((hasParity_exteriorDegP_of_le_two_mul (K := K) (p := p) hp2
        (w := p * 2) (by omega)).of_sameModIp hsame).congr_mod ?_
      have hodd : p % 2 = 1 := (DistSl2.odd_prime_bounds hp2).2
      rw [Nat.add_mod (p * _), Nat.mul_mod p, hodd]
      have : (p * 2 - 1) % 2 = 1 := by omega
      omega
    · have hbc : blockCount (lieTensor (JordanBlock.shift K 2)
          (JordanBlock.shift K (e - 1))) e ≠ 0 := by
        rw [blockCount_lieTensor_shift_two (by omega)
            (Ring.isUnit_natCast_of_not_dvd (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))),
          show e - 1 + 1 = e by omega, blockCount_shift]
        simp [show e ≠ 0 by omega]
      exact (hasParity_tenOp_unip_of_lieTensor_ne_zero (ih 2 (by omega) (by omega) (by omega))
        (ih (e - 1) (by omega) (by omega) (by omega)) hbc).congr_mod (by omega)

/-- Inductive scale step `p ^ N → p ^ (N + 1)` for `tenOp p` parity on non-`p`-divisible blocks. -/
private theorem hasParity_tenOp_unip_step (hp2 : p ≠ 2) {N : ℕ} (hN : 1 ≤ N)
    (ih : ∀ {e : ℕ}, e < p ^ N → ¬ p ∣ e → HasParity p (tenOp p (JordanBlock.unip K e) - 1) e) :
    ∀ {e : ℕ}, e < p ^ (N + 1) → ¬ p ∣ e → HasParity p (tenOp p (JordanBlock.unip K e) - 1) e := by
  have hp : p.Prime := Fact.out
  have hp0 : (p : K) = 0 := CharP.cast_eq_zero K p
  obtain ⟨hp3, hodd⟩ := DistSl2.odd_prime_bounds hp2
  let q := p ^ N
  have hpq : p ∣ q := dvd_pow_self p (by omega)
  have hq2 : 2 ≤ q := le_trans hp.two_le (Nat.le_self_pow (by omega) p)
  have hq_odd : q % 2 = 1 := by simp [q, Nat.pow_mod, hodd]
  have hpN1 : p ^ (N + 1) = p * q := pow_succ' p N
  have hU1 : HasParity p (tenOp p (JordanBlock.unip K (q + 1)) - 1) (q + 1) := by
    have hsub_same := SameModIp.exteriorPower_primePow_unip (R := K) (r := 1) (e := q - 1) hp hp0
    rw [pow_one, Nat.mul_sub_left_distrib, mul_one, ← hpN1] at hsub_same
    have hndvd_sub : ¬ p ∣ q - 1 := fun hd =>
      hp.not_dvd_one ((Nat.dvd_sub_iff_right (by omega) hpq).mp hd)
    have hsub_ext : HasParity p (exteriorPower.map p (JordanBlock.unip K (p ^ (N + 1) - p)) - 1)
        (p * (p ^ (N + 1) - p - 1) + 1) := by
      refine ((ih (by omega) hndvd_sub).of_sameModIp hsub_same.symm).congr_mod ?_
      have hpN1_odd : (p ^ (N + 1)) % 2 = 1 := by rw [hpN1, Nat.mul_mod, hodd, hq_odd]
      have hp_le : p ≤ p ^ (N + 1) := by rw [hpN1]; exact Nat.le_mul_of_pos_right p (by omega)
      have hne0 : p ^ (N + 1) - p ≠ 0 := by
        rw [hpN1]
        exact Nat.sub_ne_zero_of_lt (lt_mul_of_one_lt_right hp.pos (by omega))
      rw [Nat.add_mod (p * _), Nat.mul_mod p, hodd]
      omega
    have hadd_ext := hasParity_exteriorDegP_add_of_sub (K := K) (i := N) (r := p) hp2
      (by rw [hpN1]; exact Nat.le_mul_of_pos_right p (by omega)) (Or.inl (by omega)) hsub_ext
    have hadd_same := SameModIp.exteriorPower_primePow_unip (R := K) (r := 1) (e := q + 1) hp hp0
    rw [pow_one, mul_add, mul_one, ← hpN1] at hadd_same
    refine (hadd_ext.of_sameModIp hadd_same).congr_mod ?_
    have hpN1_odd : (p ^ (N + 1)) % 2 = 1 := by rw [hpN1, Nat.mul_mod, hodd, hq_odd]
    rw [Nat.add_mod (p * _), Nat.mul_mod p, hodd]
    omega
  have hUm : ∀ m < p, HasParity p (tenOp p (JordanBlock.unip K (m * q + 1)) - 1) (m * q + 1) := by
    intro m
    induction m with
    | zero =>
      intro _
      rw [zero_mul, zero_add]
      exact ih (by omega) hp.not_dvd_one
    | succ m ihm =>
      intro hm1
      rcases Nat.eq_zero_or_pos m with rfl | hmpos
      · rw [zero_add, one_mul]
        exact hU1
      · have hndvd : ¬ p ∣ (m + 1) * q + 1 := fun hd =>
          hp.not_dvd_one ((Nat.dvd_add_right (dvd_mul_of_dvd_right hpq (m + 1))).mp hd)
        have hbc : blockCount (lieTensor (JordanBlock.shift K (q + 1))
            (JordanBlock.shift K (m * q + 1))) ((m + 1) * q + 1) ≠ 0 := by
          rw [blockCount_lieTensor_shift_add_one_mod hN (by omega) hndvd, ite_eq_left hm1]
          simp [blockCount_shift, q]
        exact (hasParity_tenOp_unip_of_lieTensor_ne_zero hU1 (ihm (by omega)) hbc).congr_mod
          (by rw [Nat.add_one_mul]; omega)
  intro e he hpe
  have hlt : e < p * q := hpN1 ▸ he
  have hm : e / q < p := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by rwa [mul_comm])
  have hr1 : 1 ≤ e % q := Nat.pos_of_ne_zero fun h0 =>
    hpe (dvd_trans hpq (Nat.dvd_of_mod_eq_zero h0))
  have hrq : e % q < q := Nat.mod_lt e (by omega)
  have he_eq : (e / q) * q + e % q = e := by
    rw [mul_comm]
    exact Nat.div_add_mod e q
  have hpr : ¬ p ∣ e % q := fun hd =>
    hpe (he_eq ▸ dvd_add (dvd_mul_of_dvd_right hpq _) hd)
  have hbc : blockCount (lieTensor (JordanBlock.shift K ((e / q) * q + 1))
      (JordanBlock.shift K (e % q))) e ≠ 0 := by
    rw [sameModIp_lieTensor_shift_mul_add_one hN hr1 hrq e hpe, he_eq, blockCount_shift]
    simp [show e ≠ 0 by omega]
  exact (hasParity_tenOp_unip_of_lieTensor_ne_zero (hUm (e / q) hm) (ih hrq hpr) hbc).congr_mod
    (by omega)

private theorem hasParity_tenOp_jordanBlock (hp2 : p ≠ 2) (e : ℕ) :
    HasParity p (tenOp p (JordanBlock.unip K e) - 1) e := by
  by_cases hpe : p ∣ e
  · intro c _ hpc hne
    have h0 := blockCount_tenOp_unip_eq_zero_of_dvd (R := K) (r := 1)
      Fact.out (CharP.cast_eq_zero K p) hpe hpc
    rw [pow_one] at h0
    exact absurd h0 hne
  · have hall : ∀ N {e : ℕ}, e < p ^ N → ¬ p ∣ e →
        HasParity p (tenOp p (JordanBlock.unip K e) - 1) e := by
      intro N
      induction N with
      | zero =>
        intro e he hne
        rw [pow_zero] at he
        exact absurd (show e = 0 by omega) fun h0 => hne (h0 ▸ dvd_zero p)
      | succ N ih =>
        rcases Nat.eq_zero_or_pos N with rfl | hN
        · intro e he hne
          rw [zero_add, pow_one] at he
          exact hasParity_tenOp_unip_lt_prime hp2
            (Nat.pos_of_ne_zero fun h0 => hne (h0 ▸ dvd_zero p)) he
        · exact hasParity_tenOp_unip_step hp2 hN ih
    exact hall e (Nat.lt_pow_self (Fact.out : p.Prime).one_lt) hpe

private theorem hasParity_tenOp_prime {W : Type*} [AddCommGroup W] [Module K W]
    [Module.Finite K W] {h : Module.End K W} {ε : ℕ} (hp2 : p ≠ 2)
    (hh : IsNilpotent (h - 1)) (hparW : HasParity p (h - 1) ε) :
    HasParity p (tenOp p h - 1) ε := by
  have hp : p.Prime := Fact.out
  have hp0 : (p : K) = 0 := CharP.cast_eq_zero K p
  intro c hc hpc hne
  obtain ⟨n, hn⟩ := hh
  have hsum := blockCount_tenOp_eq_sum (r := 1) hp hp0 hn hpc
  rw [pow_one] at hsum
  rw [hsum] at hne
  obtain ⟨s, hs, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  obtain ⟨hs_ne, ht_ne⟩ := mul_ne_zero_iff.mp hterm
  have hps : ¬ p ∣ s := fun hd => ht_ne (by
    have h0 := blockCount_tenOp_unip_eq_zero_of_dvd (r := 1) hp hp0 hd hpc
    rwa [pow_one] at h0)
  exact (hasParity_tenOp_jordanBlock hp2 s c hc hpc ht_ne).trans
    (hparW s (Finset.mem_Icc.mp hs).1 hps hs_ne)

/-- **Unconditional Odd-Prime `tenOp (p ^ r)` Parity Preservation (All Finite-Dimensional
Unipotents):** for every odd prime `p ≠ 2`, every `r : ℕ`, arbitrary `[Module.Finite K V]`
(`K : Type u`, `V : Type v`), and nilpotent `g - 1`, `HasParity p (g - 1) ε` lifts to
`HasParity p (tenOp (p ^ r) g - 1) ε`. -/
theorem hasParity_tenOp {V : Type v} [AddCommGroup V] [Module K V] [Module.Finite K V]
    {g : Module.End K V} {ε : ℕ} (hp2 : p ≠ 2) (r : ℕ)
    (hg : IsNilpotent (g - 1)) (hpar : HasParity p (g - 1) ε) :
    HasParity p (tenOp (p ^ r) g - 1) ε := by
  have hp : p.Prime := Fact.out
  have hp0 : (p : K) = 0 := CharP.cast_eq_zero K p
  induction r with
  | zero =>
    rw [pow_zero]
    exact (hasParity_iff_of_equiv
      (PiTensorProduct.subsingletonEquiv (R := K) (s := fun _ : Fin 1 => V) 0)
      (intertwine_sub_one_iff.mpr (subsingletonEquiv_comp_tenOp g))).mpr hpar
  | succ r ih =>
    rw [pow_succ']
    refine (hasParity_iff_of_equiv (tenOpMulEquiv K V p (p ^ r))
      (intertwine_sub_one_iff.mpr (tenOpMulEquiv_intertwine p (p ^ r) g))).mpr ?_
    exact hasParity_tenOp_prime hp2
      (IsNilpotent.tenOp_sub_one (Nat.one_le_pow r p hp.pos)
        (choose_prime_pow_eq_zero_of_natCast_eq_zero hp hp0 r) hg) ih

/-- **General Cyclic-Induction Exterior-Power Parity Lift (All Finite-Dimensional Unipotents):**
for every odd prime `p ≠ 2`, arbitrary `[Module.Finite K V]` (`K : Type u`, `V : Type v`),
nilpotent `g - 1`, and any `k m ε : ℕ`, exterior parity `ε` at degree `m / p ^ k` (when `p ^ k ∣ m`)
lifts to degree `m` on `cyclicInd (p ^ k) g`. -/
theorem hasParity_exteriorPower_cyclicInd {V : Type v} [AddCommGroup V] [Module K V]
    [Module.Finite K V] {g : Module.End K V} {k m ε : ℕ} (hp2 : p ≠ 2)
    (hg : IsNilpotent (g - 1))
    (hpar : p ^ k ∣ m → HasParity p (exteriorPower.map (m / p ^ k) g - 1) ε) :
    HasParity p (exteriorPower.map m (cyclicInd (p ^ k) g) - 1) ε := by
  have hp : p.Prime := Fact.out
  have hp0 : (p : K) = 0 := CharP.cast_eq_zero K p
  have hunit : IsUnit g := by simpa [add_sub_cancel] using hg.isUnit_one_add
  by_cases hdiv : p ^ k ∣ m
  · obtain ⟨a, rfl⟩ := hdiv
    have hdiv_eq : p ^ k * a / p ^ k = a := Nat.mul_div_cancel_left a (Nat.pow_pos hp.pos)
    have ha := hpar ⟨a, rfl⟩
    rw [hdiv_eq] at ha
    exact (hasParity_tenOp hp2 k (hg.exteriorPower_map_sub_one a) ha).of_sameModIp
      (SameModIp.exteriorPower_cyclicInd_mul hp hp0 hunit).symm
  · intro c _ hpc hne
    exact absurd (blockCount_exteriorPower_cyclicInd_eq_zero hp hp0 hunit hdiv hpc) hne

end Theory.ExteriorPower
