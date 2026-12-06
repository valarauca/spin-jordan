module

public import JordanCore.Defs
public import JordanCore.Exterior
import JordanCore.Basic
import JordanCore.KrullSchmidt
import JordanCore.TensorJordan
import Mathlib.LinearAlgebra.Dimension.Constructions

set_option linter.style.header false

/-!
# Barrier B-O1 / Q2: Wrong-Parity Block Equivalence

Formalizes **Barrier B-O1 / Q2** (`results/half-spin-oddp-n1-contra.md` §2):
for any odd prime `p`, if `Λ^a(J_d)` (`a ≤ d`) contains a wrong-parity Jordan block `J_k`
(`¬ p ∣ k`, `k % 2 ≠ (a + 1) % 2`), then an explicit all-even direct sum `L` (`J_d ⊕ J_k` if
`Even a`, or `J_d ⊕ J_2 ⊕ J_m` if `Odd a`) has `1 ≤ n1 (extOdd L)`.
Reuses `JordanCore.TensorJordan.{blockCount_tensor_jordanBlock_two, n1_tensor_self_pos}`.
-/

namespace OddPBarriers

open Module JordanCore

private lemma le_sum_univ_nat {ι : Type*} [Fintype ι] (g : ι → ℕ) (i : ι) :
    g i ≤ ∑ j : ι, g j :=
  Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)

private lemma blockCount_extMap_le_extOdd {K M : Type*} [Field K] [AddCommGroup M] [Module K M]
    [FiniteDimensional K M] (f : Module.End K M) {r : ℕ} (hr : Odd r) (hrd : r ≤ finrank K M)
    (c : ℕ) :
    blockCount (extMap r f) c ≤ blockCount (extOdd f) c := by
  rw [extOdd, blockCount_piMap]
  exact le_sum_univ_nat
    (fun i : {i : Fin (finrank K M + 1) // Odd i.1} ↦ blockCount (extMap i.1.1 f) c)
    ⟨⟨r, by omega⟩, hr⟩

private lemma blockCount_tensor_extMap_le_prodMap {K M N : Type*} [Field K]
    [AddCommGroup M] [Module K M] [FiniteDimensional K M]
    [AddCommGroup N] [Module K N] [FiniteDimensional K N]
    (f : Module.End K M) (g : Module.End K N) (a b c : ℕ) :
    blockCount (TensorProduct.map (extMap a f) (extMap b g)) c ≤
      blockCount (extMap (a + b) (LinearMap.prodMap f g)) c := by
  rw [blockCount_extMap_prodMap]
  have hcongr : ∀ {x y : ℕ}, x = y →
      blockCount (TensorProduct.map (extMap a f) (extMap x g)) c =
        blockCount (TensorProduct.map (extMap a f) (extMap y g)) c := by
    rintro x y rfl; rfl
  rw [← hcongr (Nat.add_sub_cancel_left a b)]
  exact le_sum_univ_nat
    (fun i : Fin (a + b + 1) ↦
      blockCount (TensorProduct.map (extMap i.1 f) (extMap (a + b - i.1) g)) c)
    ⟨a, by omega⟩

public section

variable {K : Type*} [Field K]

/-- **Barrier B-O1 / Q2** (`results/half-spin-oddp-n1-contra.md` §2):
for an odd prime `p`, if `Λ^a(J_d)` (`a ≤ d`) contains a non-`p`-divisible wrong-parity block
`J_k` (`k % 2 ≠ (a + 1) % 2`), then:
* if `Even a`, then `Even k` and `L = J_d ⊕ J_k` satisfies `1 ≤ n1 (extOdd L)`;
* if `Odd a`, then `Odd k` and there exists even `m ≥ 2` with `¬ p ∣ m` such that
  `L = J_d ⊕ (J_2 ⊕ J_m)` satisfies `1 ≤ n1 (extOdd L)`. -/
theorem barrier_BO1_wrong_parity_gives_trivial_odd (p : ℕ) [Fact p.Prime] [CharP K p]
    (hp_odd : p ≠ 2) {d a k : ℕ} (ha : a ≤ d) (hndvd : ¬ p ∣ k)
    (hpos : 0 < blockCount (extMap a (jordanBlock K d)) k)
    (hwrong : k % 2 ≠ (a + 1) % 2) :
    (Even a → Even k ∧
      1 ≤ n1 (extOdd (LinearMap.prodMap (jordanBlock K d) (jordanBlock K k)))) ∧
    (Odd a → Odd k ∧ ∃ m : ℕ, Even m ∧ 2 ≤ m ∧ ¬ p ∣ m ∧
      1 ≤ n1 (extOdd (LinearMap.prodMap (jordanBlock K d)
        (LinearMap.prodMap (jordanBlock K 2) (jordanBlock K m))))) := by
  have hp : p.Prime := Fact.out
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hext_unip : IsUnipotent (extMap a (jordanBlock K d)) :=
    isUnipotent_extMap (isUnipotent_jordanBlock K d) a
  obtain ⟨R, _, _, _, g, eExt, hg_unip, heExt⟩ :=
    exists_prodMap_jordanBlock_of_blockCount_pos hext_unip hpos
  have htriv : 1 ≤ blockCount (TensorProduct.map (jordanBlock K k) (jordanBlock K k)) 1 :=
    n1_tensor_self_pos p hndvd
  constructor
  · intro ha_even
    have hk_even : Even k := by rcases ha_even with ⟨t, rfl⟩; rw [Nat.even_iff]; omega
    refine ⟨hk_even, ?_⟩
    have hk_pos : 1 ≤ k := Nat.pos_of_ne_zero fun h0 ↦ hndvd (h0 ▸ dvd_zero p)
    have ha1_le : a + 1 ≤ finrank K ((Fin d → K) × (Fin k → K)) := by
      rw [Module.finrank_prod, finrank_fin_fun, finrank_fin_fun]; omega
    dsimp [n1]
    have hle1 := blockCount_extMap_le_extOdd (LinearMap.prodMap (jordanBlock K d) (jordanBlock K k))
      ha_even.add_one ha1_le 1
    have hle2 := blockCount_tensor_extMap_le_prodMap (jordanBlock K d) (jordanBlock K k) a 1 1
    have hle3 : blockCount (TensorProduct.map (jordanBlock K k) (jordanBlock K k)) 1 ≤
        blockCount (TensorProduct.map (extMap a (jordanBlock K d))
          (extMap 1 (jordanBlock K k))) 1 := by
      rw [blockCount_tensor_congr hext_unip
        (isUnipotent_prodMap (isUnipotent_jordanBlock K k) hg_unip)
        (isUnipotent_extMap (isUnipotent_jordanBlock K k) 1) (isUnipotent_jordanBlock K k)
        (fun c ↦ blockCount_conj _ _ eExt heExt c)
        (fun c ↦ blockCount_extMap_one (jordanBlock K k) c) 1,
        blockCount_tensor_prodMap_left]
      exact Nat.le_add_right _ _
    omega
  · intro ha_odd
    have hk_odd : Odd k := by rcases ha_odd with ⟨t, rfl⟩; rw [Nat.odd_iff]; omega
    have hex_m : ∃ m : ℕ, Even m ∧ 2 ≤ m ∧ ¬ p ∣ m ∧ (k = m + 1 ∨ k = m - 1) := by
      by_cases hk1 : k = 1
      · refine ⟨2, even_two, le_rfl, fun hdvd ↦ ?_, Or.inr (by omega)⟩
        have := Nat.le_of_dvd (by decide) hdvd; omega
      · have hk3 : 3 ≤ k := by rcases hk_odd with ⟨t, rfl⟩; omega
        by_cases hdvd1 : p ∣ k - 1
        · refine ⟨k + 1, hk_odd.add_one, by omega, fun hdvd2 ↦ ?_, Or.inr (by omega)⟩
          have h2 : p ∣ (k + 1) - (k - 1) := Nat.dvd_sub hdvd2 hdvd1
          rw [show (k + 1) - (k - 1) = 2 by omega] at h2
          have := Nat.le_of_dvd (by decide) h2; omega
        · exact ⟨k - 1, by rcases hk_odd with ⟨t, rfl⟩; exact ⟨t, by omega⟩,
            by omega, hdvd1, Or.inl (by omega)⟩
    obtain ⟨m, hm_even, hm2, hm_ndvd, hkm⟩ := hex_m
    refine ⟨hk_odd, m, hm_even, hm2, hm_ndvd, ?_⟩
    have ha2_odd : Odd (a + 2) := by rcases ha_odd with ⟨t, rfl⟩; exact ⟨t + 1, by omega⟩
    let L2 := LinearMap.prodMap (jordanBlock K 2) (jordanBlock K m)
    have hL2_unip : IsUnipotent L2 :=
      isUnipotent_prodMap (isUnipotent_jordanBlock K 2) (isUnipotent_jordanBlock K m)
    have ha2_le : a + 2 ≤ finrank K ((Fin d → K) × ((Fin 2 → K) × (Fin m → K))) := by
      rw [Module.finrank_prod, Module.finrank_prod, finrank_fin_fun, finrank_fin_fun,
        finrank_fin_fun]; omega
    dsimp [n1]
    have hle1 := blockCount_extMap_le_extOdd (LinearMap.prodMap (jordanBlock K d) L2)
      ha2_odd ha2_le 1
    have hle2 := blockCount_tensor_extMap_le_prodMap (jordanBlock K d) L2 a 2 1
    have hpos_L2 : 0 < blockCount (extMap 2 L2) k := by
      have hle_mid := blockCount_tensor_extMap_le_prodMap (jordanBlock K 2) (jordanBlock K m) 1 1 k
      rw [blockCount_tensor_congr
        (isUnipotent_extMap (isUnipotent_jordanBlock K 2) 1) (isUnipotent_jordanBlock K 2)
        (isUnipotent_extMap (isUnipotent_jordanBlock K m) 1) (isUnipotent_jordanBlock K m)
        (fun c ↦ blockCount_extMap_one (jordanBlock K 2) c)
        (fun c ↦ blockCount_extMap_one (jordanBlock K m) c) k,
        blockCount_tensor_jordanBlock_two p (by omega : 1 ≤ m) k, if_neg hm_ndvd] at hle_mid
      have hmid_val : 1 ≤ (if k = m + 1 then 1 else 0) + (if 2 ≤ m ∧ k = m - 1 then 1 else 0) := by
        rcases hkm with rfl | rfl <;> simp [hm2]
      exact lt_of_lt_of_le (by omega) hle_mid
    obtain ⟨R₂, _, _, _, g₂, eL2, hg2_unip, heL2⟩ :=
      exists_prodMap_jordanBlock_of_blockCount_pos (isUnipotent_extMap hL2_unip 2) hpos_L2
    have hle3 : blockCount (TensorProduct.map (jordanBlock K k) (jordanBlock K k)) 1 ≤
        blockCount (TensorProduct.map (extMap a (jordanBlock K d)) (extMap 2 L2)) 1 := by
      rw [blockCount_tensor_congr hext_unip
        (isUnipotent_prodMap (isUnipotent_jordanBlock K k) hg_unip)
        (isUnipotent_extMap hL2_unip 2)
        (isUnipotent_prodMap (isUnipotent_jordanBlock K k) hg2_unip)
        (fun c ↦ blockCount_conj _ _ eExt heExt c)
        (fun c ↦ blockCount_conj _ _ eL2 heL2 c) 1,
        blockCount_tensor_prodMap_left, blockCount_tensor_prodMap_right]
      omega
    change 1 ≤ blockCount (extOdd (LinearMap.prodMap (jordanBlock K d) L2)) 1
    omega

end

end OddPBarriers
