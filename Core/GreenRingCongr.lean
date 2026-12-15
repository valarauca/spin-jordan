/-
Copyright (c) 2026 Spin-Jordan Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Core.Negligible
import ForMathlib.LinearAlgebra.End.BottomLayerPow
import ForMathlib.LinearAlgebra.End.DualLayer
import ForMathlib.LinearAlgebra.End.JordanBlockTensorDecomp
import ForMathlib.RingTheory.BinomialLucas

/-!
# Green-Ring `blockCount` Formulas and `SameModIp` Tensor Congruence

1. Over an arbitrary `[Field K]` (zero `[CharP]` or `[Fact p.Prime]` assumptions):
   `Module.End.blockCount_lieTensor_eq_groupTensor`, `blockCount_lieTensor_comm`,
   `blockCount_lieTensor_assoc`, `blockCount_lieTensor_shift_zero`,
   `blockCount_lieTensor_shift_one`, `blockCount_lieTensor_shift_two`, and
   `blockCount_lieTensor_eq_sum`.
2. Over `[Field K] [Fact p.Prime] [CharP K p]`:
   `blockCount_lieTensor_eq_zero_of_sameModIp_zero`, `blockCount_lieTensor_shift_eq_zero_of_dvd`,
   `blockCount_lieTensor_eq_sum_of_sameModIp`, `SameModIp.lieTensor_congr`,
   `SameModIp.groupTensor_congr`, and `sum_range_blockCount_lieTensor_of_pow`,
   all derived from `Core.Negligible.hasParity_groupTensor`.
3. Over `[Ring R]`: `SameModIp.symm_sub_one`, `prodMap_pow`,
   `blockCount_eq_zero_of_isFreeNilpotent`, `mul_blockCount_eq_finrank_of_isFreeNilpotent`,
   and `blockCount_pow`.
-/

open LinearMap Module.End
open scoped TensorProduct

namespace Module.End

section ArbitraryField

variable {K V₁ V₂ V₃ : Type*} [Field K]
  [AddCommGroup V₁] [Module K V₁] [AddCommGroup V₂] [Module K V₂]
  [AddCommGroup V₃] [Module K V₃]

theorem blockCount_lieTensor_eq_groupTensor [Module.Finite K V₁]
    {A : Module.End K V₁} {B : Module.End K V₂}
    (hA : IsNilpotent A) (hB : IsUnit (1 + B)) (c : ℕ) :
    blockCount (lieTensor A B) c = blockCount (groupTensor A B) c := by
  obtain ⟨e, he⟩ := exists_equiv_groupTensor_lieTensor hA hB
  exact (blockCount_eq_of_equiv e he c).symm

theorem blockCount_lieTensor_comm (A : Module.End K V₁) (B : Module.End K V₂) (c : ℕ) :
    blockCount (lieTensor A B) c = blockCount (lieTensor B A) c :=
  blockCount_eq_of_equiv (TensorProduct.comm K V₁ V₂) (comm_comp_lieTensor A B) c

theorem blockCount_lieTensor_assoc (A : Module.End K V₁) (B : Module.End K V₂)
    (C : Module.End K V₃) (c : ℕ) :
    blockCount (lieTensor (lieTensor A B) C) c = blockCount (lieTensor A (lieTensor B C)) c :=
  blockCount_eq_of_equiv (TensorProduct.assoc K V₁ V₂ V₃) (assoc_comp_lieTensor A B C) c

theorem blockCount_lieTensor_shift_zero (B : Module.End K V₂) (c : ℕ) :
    blockCount (lieTensor (JordanBlock.shift K 0) B) c = 0 := by
  have : Subsingleton ((Fin 0 → K) ⊗[K] V₂) :=
    subsingleton_of_forall_eq 0 fun z => TensorProduct.inductionOn z
      (fun x _ => by rw [Subsingleton.elim x 0, TensorProduct.zero_tmul])
      fun _ _ h₁ h₂ => by rw [h₁, h₂, add_zero]
  rcases Nat.eq_zero_or_pos c with rfl | hc
  · simp [blockCount]
  · exact blockCount_eq_zero_of_pow_eq_zero (n := 0) (Subsingleton.elim _ _) hc

theorem blockCount_lieTensor_shift_one (B : Module.End K V₂) (c : ℕ) :
    blockCount (lieTensor (JordanBlock.shift K 1) B) c = blockCount B c := by
  let e1 := (TensorProduct.congr (LinearEquiv.funUnique (Fin 1) K K)
    (LinearEquiv.refl K V₂)).trans (TensorProduct.lid K V₂)
  have he1 : e1.toLinearMap ∘ₗ lieTensor (JordanBlock.shift K 1) B = B ∘ₗ e1.toLinearMap :=
    TensorProduct.ext' fun _ _ => by simp [e1, lieTensor]
  exact blockCount_eq_of_equiv e1 he1 c

theorem blockCount_lieTensor_shift_two {b : ℕ} (hb1 : 1 ≤ b) (hu : IsUnit (b : K)) (k : ℕ) :
    blockCount (lieTensor (JordanBlock.shift K 2) (JordanBlock.shift K b)) k =
      blockCount (JordanBlock.shift K (b + 1)) k + blockCount (JordanBlock.shift K (b - 1)) k := by
  rw [blockCount_eq_of_equiv (lieTensorShiftTwoEquiv hb1 hu)
    (lieTensorShiftTwoEquiv_intertwine hb1 hu) k]
  exact blockCount_prodMap _ _ k

theorem blockCount_lieTensor_eq_sum [Module.Finite K V₁] [Module.Finite K V₂]
    {A : Module.End K V₁} {n : ℕ} (hA : A ^ n = 0) (B : Module.End K V₂) (c : ℕ) :
    blockCount (lieTensor A B) c =
      ∑ s ∈ Finset.Icc 1 n,
        blockCount A s * blockCount (lieTensor (JordanBlock.shift K s) B) c := by
  obtain ⟨m, d, hd, eA, heA⟩ := JordanBlock.exists_jordanDecomposition hA
  let e := (TensorProduct.congr eA (LinearEquiv.refl K V₂)).trans tensorPiLeftEquiv
  have he : e.toLinearMap ∘ₗ lieTensor A B =
      LinearMap.piMap (fun i => lieTensor (JordanBlock.shift K (d i)) B) ∘ₗ e.toLinearMap :=
    trans_intertwine (tensorMap_comp_lieTensor heA rfl) (tensorPiLeftEquiv_comp_lieTensor _ _)
  rw [blockCount_eq_of_equiv e he c, blockCount_piMap,
    ← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.Icc 1 n) (g := d)
      (fun i _ => Finset.mem_Icc.mpr (hd i))]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hbc : blockCount A s = (Finset.univ.filter fun i : Fin m => d i = s).card := by
    rw [blockCount_eq_of_equiv eA heA s, blockCount_piMap, Finset.card_filter]
    have hs0 : s ≠ 0 := Nat.ne_of_gt (Finset.mem_Icc.mp hs).1
    exact Finset.sum_congr rfl fun i _ => by
      rw [blockCount_shift]
      split_ifs <;> omega
  rw [hbc, Finset.sum_congr rfl fun i hi => by
    rw [(Finset.mem_filter.mp hi).2], Finset.sum_const, smul_eq_mul]

theorem sameModIp_shift_of_finrank_bottomLayer {p : ℕ} {D : Module.End K V₁} {target : ℕ}
    {P : ℕ → Prop} [DecidablePred P] {mult : ℕ} (hP : ∀ k, P k → p ∣ k)
    (h : ∀ k, k ≠ 0 → Module.finrank K (BottomLayer D (k - 1)) =
      (if k = target then 1 else 0) + (if P k then mult else 0)) :
    SameModIp p D (JordanBlock.shift K target) := fun k hk => by
  have hk0 : k ≠ 0 := fun h0 => hk (h0 ▸ dvd_zero p)
  have hPk : ¬ P k := fun hpk => hk (hP k hpk)
  rw [blockCount_shift]
  simp only [blockCount, hk0, ↓reduceIte, h k hk0, hPk, add_zero]
  split_ifs <;> omega

end ArbitraryField

section CharPCongr

variable {K V₁ V₂ W₁ W₂ : Type*} [Field K] {p : ℕ} [Fact p.Prime] [CharP K p]
  [AddCommGroup V₁] [Module K V₁] [Module.Finite K V₁]
  [AddCommGroup V₂] [Module K V₂] [Module.Finite K V₂]
  [AddCommGroup W₁] [Module K W₁] [Module.Finite K W₁]
  [AddCommGroup W₂] [Module K W₂] [Module.Finite K W₂]

theorem blockCount_lieTensor_eq_zero_of_sameModIp_zero {A : Module.End K V₁} {B : Module.End K V₂}
    (hA : IsNilpotent A) (hB : IsNilpotent B)
    (hA0 : ∀ c, ¬ p ∣ c → blockCount A c = 0) {k : ℕ} (hk : ¬ p ∣ k) :
    blockCount (lieTensor A B) k = 0 := by
  have hparA : ∀ δ, HasParity p A δ := fun δ c _ hpc hne => absurd (hA0 c hpc) hne
  obtain ⟨n, hn⟩ := hB
  rw [blockCount_lieTensor_comm, blockCount_lieTensor_eq_sum hn A k]
  refine Finset.sum_eq_zero fun s _ => ?_
  rw [blockCount_lieTensor_comm, blockCount_lieTensor_eq_groupTensor hA
    (IsNilpotent.isUnit_one_add ⟨s, JordanBlock.shift_pow_self K s⟩) k]
  by_contra hne
  have hbc : blockCount (groupTensor A (JordanBlock.shift K s)) k ≠ 0 :=
    (mul_ne_zero_iff.mp hne).2
  have hkpos : 0 < k := Nat.pos_of_ne_zero fun h0 => hk (h0 ▸ dvd_zero p)
  have h0 := hasParity_groupTensor hA ⟨s, JordanBlock.shift_pow_self K s⟩ (hparA 0)
    (HasParity.shift fun _ => rfl) k hkpos hk hbc
  have h1 := hasParity_groupTensor hA ⟨s, JordanBlock.shift_pow_self K s⟩ (hparA 1)
    (HasParity.shift fun _ => rfl) k hkpos hk hbc
  omega

theorem blockCount_lieTensor_shift_left_eq_zero_of_dvd {a k : ℕ} {B : Module.End K V₂}
    (hB : IsNilpotent B) (ha : p ∣ a) (hk : ¬ p ∣ k) :
    blockCount (lieTensor (JordanBlock.shift K a) B) k = 0 :=
  blockCount_lieTensor_eq_zero_of_sameModIp_zero ⟨a, JordanBlock.shift_pow_self K a⟩ hB
    (fun c hpc => by
      rw [blockCount_shift]
      exact ite_eq_right fun h : a ≠ 0 ∧ c = a => hpc (h.2 ▸ ha)) hk

theorem blockCount_lieTensor_shift_eq_zero_of_dvd {a b k : ℕ} (hdvd : p ∣ a ∨ p ∣ b)
    (hk : ¬ p ∣ k) :
    blockCount (lieTensor (JordanBlock.shift K a) (JordanBlock.shift K b)) k = 0 := by
  rcases hdvd with ha | hb
  · exact blockCount_lieTensor_shift_left_eq_zero_of_dvd
      ⟨b, JordanBlock.shift_pow_self K b⟩ ha hk
  · rw [blockCount_lieTensor_comm]
    exact blockCount_lieTensor_shift_left_eq_zero_of_dvd
      ⟨a, JordanBlock.shift_pow_self K a⟩ hb hk

theorem blockCount_lieTensor_eq_sum_of_sameModIp {A : Module.End K V₁} {B : Module.End K V₂}
    (hA : IsNilpotent A) (hB : IsNilpotent B) {ι : Type*} (S : Finset ι) (w d : ι → ℕ)
    (hS : ∀ s, ¬ p ∣ s → blockCount A s = ∑ i ∈ S, w i * blockCount (JordanBlock.shift K (d i)) s)
    {k : ℕ} (hk : ¬ p ∣ k) :
    blockCount (lieTensor A B) k =
      ∑ i ∈ S, w i * blockCount (lieTensor (JordanBlock.shift K (d i)) B) k := by
  obtain ⟨n₀, hn₀⟩ := hA
  let n := max n₀ (S.sup d)
  have hn : A ^ n = 0 := pow_eq_zero_of_le (le_max_left n₀ (S.sup d)) hn₀
  rw [blockCount_lieTensor_eq_sum hn B k]
  have hterm : ∀ s ∈ Finset.Icc 1 n,
      blockCount A s * blockCount (lieTensor (JordanBlock.shift K s) B) k =
        (∑ i ∈ S, w i * blockCount (JordanBlock.shift K (d i)) s) *
          blockCount (lieTensor (JordanBlock.shift K s) B) k := fun s _ => by
    by_cases hps : p ∣ s
    · rw [blockCount_lieTensor_shift_left_eq_zero_of_dvd hB hps hk, mul_zero, mul_zero]
    · rw [hS s hps]
  rw [Finset.sum_congr rfl hterm]
  simp_rw [Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [← Finset.mul_sum]
  congr 1
  rcases Nat.eq_zero_or_pos (d i) with hd0 | hdpos
  · rw [hd0, blockCount_lieTensor_shift_zero]
    exact Finset.sum_eq_zero fun s _ => by simp [blockCount_shift]
  · rw [Finset.sum_eq_single (d i) (fun s _ hne => by simp [blockCount_shift, hne])
      (fun hnot => absurd (Finset.mem_Icc.mpr ⟨hdpos,
        le_trans (Finset.le_sup hi) (le_max_right _ _)⟩) hnot)]
    simp [blockCount_shift, Nat.ne_of_gt hdpos]

theorem blockCount_lieTensor_eq_sum_add_sum_of_sameModIp {A : Module.End K V₁}
    {B : Module.End K V₂} (hA : IsNilpotent A) (hB : IsNilpotent B)
    {ι : Type*} (S : Finset ι) (w₁ d₁ w₂ d₂ : ι → ℕ)
    (hS : ∀ s, ¬ p ∣ s → blockCount A s =
      (∑ i ∈ S, w₁ i * blockCount (JordanBlock.shift K (d₁ i)) s) +
      (∑ i ∈ S, w₂ i * blockCount (JordanBlock.shift K (d₂ i)) s))
    {k : ℕ} (hk : ¬ p ∣ k) :
    blockCount (lieTensor A B) k =
      (∑ i ∈ S, w₁ i * blockCount (lieTensor (JordanBlock.shift K (d₁ i)) B) k) +
      (∑ i ∈ S, w₂ i * blockCount (lieTensor (JordanBlock.shift K (d₂ i)) B) k) := by
  have h := blockCount_lieTensor_eq_sum_of_sameModIp (p := p) hA hB
    ((Finset.univ : Finset Bool) ×ˢ S)
    (fun x => cond x.1 (w₂ x.2) (w₁ x.2)) (fun x => cond x.1 (d₂ x.2) (d₁ x.2))
    (fun s hs => by
      rw [Finset.sum_product, Fintype.sum_bool, add_comm]
      exact hS s hs) hk
  rw [h, Finset.sum_product, Fintype.sum_bool, add_comm]
  rfl

theorem SameModIp.lieTensor_congr_left {A₁ : Module.End K V₁} {A₂ : Module.End K V₂}
    {B : Module.End K W₁} (hA₁ : IsNilpotent A₁) (hA₂ : IsNilpotent A₂) (hB : IsNilpotent B)
    (hA : SameModIp p A₁ A₂) :
    SameModIp p (lieTensor A₁ B) (lieTensor A₂ B) :=
  SameModIp.of_blockCount_eq_sum hA₁ hA₂ hA
    (fun _ c hn _ => blockCount_lieTensor_eq_sum hn B c)
    (fun _ c hn _ => blockCount_lieTensor_eq_sum hn B c)
    (fun _ _ hs hc => blockCount_lieTensor_shift_left_eq_zero_of_dvd hB hs hc)

section Congr

variable {A₁ : Module.End K V₁} {A₂ : Module.End K V₂}
  {B₁ : Module.End K W₁} {B₂ : Module.End K W₂}
  (hA₁ : IsNilpotent A₁) (hA₂ : IsNilpotent A₂) (hB₁ : IsNilpotent B₁) (hB₂ : IsNilpotent B₂)
  (hA : SameModIp p A₁ A₂) (hB : SameModIp p B₁ B₂)

include hA₁ hA₂ hB₁ hB₂ hA hB

theorem SameModIp.lieTensor_congr :
    SameModIp p (lieTensor A₁ B₁) (lieTensor A₂ B₂) :=
  (SameModIp.lieTensor_congr_left hA₁ hA₂ hB₁ hA).trans fun c hc => by
    rw [blockCount_lieTensor_comm A₂ B₁, blockCount_lieTensor_comm A₂ B₂]
    exact SameModIp.lieTensor_congr_left hB₁ hB₂ hA₂ hB c hc

theorem SameModIp.groupTensor_congr :
    SameModIp p (groupTensor A₁ B₁) (groupTensor A₂ B₂) := fun c hc => by
  rw [← blockCount_lieTensor_eq_groupTensor hA₁ hB₁.isUnit_one_add c,
    ← blockCount_lieTensor_eq_groupTensor hA₂ hB₂.isUnit_one_add c]
  exact SameModIp.lieTensor_congr hA₁ hA₂ hB₁ hB₂ hA hB c hc

end Congr

theorem sum_range_blockCount_lieTensor_of_pow {R : Module.End K V₁} {q t target k : ℕ}
    (hq : p ∣ q) (hR : R ^ q = 0) (hk : ¬ p ∣ k) (ht1 : 1 ≤ target) (htq : target < q)
    (w d : ℕ → ℕ) (hw0 : p ≤ t → w t = 0)
    (hmatch : ∀ m c, m < p → 1 ≤ c → c < q →
      blockCount (lieTensor (JordanBlock.shift K (d m)) (JordanBlock.shift K c)) k =
        if m = t ∧ c = target then 1 else 0) :
    ∑ m ∈ Finset.range p, w m * blockCount (lieTensor (JordanBlock.shift K (d m)) R) k =
      w t * blockCount R target := by
  have hterm : ∀ m ∈ Finset.range p,
      blockCount (lieTensor (JordanBlock.shift K (d m)) R) k =
        if m = t then blockCount R target else 0 := fun m hm => by
    rw [blockCount_lieTensor_comm, blockCount_lieTensor_eq_sum hR _ k]
    have hmp := Finset.mem_range.mp hm
    have hinner : ∀ c ∈ Finset.Icc 1 q,
        blockCount R c *
            blockCount (lieTensor (JordanBlock.shift K c) (JordanBlock.shift K (d m))) k =
          if m = t ∧ c = target then blockCount R target else 0 := fun c hc => by
      have hcc := Finset.mem_Icc.mp hc
      by_cases hcq : c < q
      · rw [blockCount_lieTensor_comm, hmatch m c hmp hcc.1 hcq]
        split_ifs with h
        · rw [h.2, mul_one]
        · exact mul_zero _
      · rw [show c = q by omega, blockCount_lieTensor_shift_left_eq_zero_of_dvd
          ⟨_, JordanBlock.shift_pow_self K _⟩ hq hk, mul_zero]
        exact (ite_eq_right fun h => by omega).symm
    rw [Finset.sum_congr rfl hinner]
    by_cases hmt : m = t
    · rw [ite_eq_left hmt, Finset.sum_eq_single target
        (fun c _ hne => ite_eq_right fun h => hne h.2)
        (fun h => absurd (Finset.mem_Icc.mpr ⟨ht1, htq.le⟩) h), ite_eq_left ⟨hmt, rfl⟩]
    · rw [ite_eq_right hmt]
      exact Finset.sum_eq_zero fun _ _ => ite_eq_right fun h => hmt h.1
  rw [Finset.sum_congr rfl fun m hm => by rw [hterm m hm]]
  by_cases htp : t < p
  · rw [Finset.sum_eq_single t (fun m _ hne => by simp [hne])
      (fun h => absurd (Finset.mem_range.mpr htp) h), ite_eq_left rfl]
  · rw [Finset.sum_eq_zero fun m hm => by
      rw [ite_eq_right (show m ≠ t by have := Finset.mem_range.mp hm; omega), mul_zero],
      hw0 (not_lt.mp htp), zero_mul]

section PrimePowerMod

variable {N : ℕ} (hN : 1 ≤ N)

include hN

theorem sameModIp_lieTensor_shift_mul_add_one {m r : ℕ} (hr1 : 1 ≤ r) (hrq : r < p ^ N) :
    SameModIp p (lieTensor (JordanBlock.shift K (m * p ^ N + 1)) (JordanBlock.shift K r))
      (JordanBlock.shift K (m * p ^ N + r)) :=
  sameModIp_shift_of_finrank_bottomLayer (P := fun k => m ≠ 0 ∧ k = m * p ^ N)
    (fun _ hk => hk.2 ▸ dvd_mul_of_dvd_right (dvd_pow_self p (by omega)) m) fun k hk0 => by
      simpa [Nat.sub_add_cancel (Nat.pos_of_ne_zero hk0)] using
        finrank_bottomLayer_lieTensor_shift_mul_add_one
          (choose_prime_pow_eq_zero_of_natCast_eq_zero (Fact.out : p.Prime)
            (CharP.cast_eq_zero K p) N) hr1 hrq (k - 1)

theorem sameModIp_lieTensor_shift_sub_one {c : ℕ} (hc1 : 1 ≤ c) (hcq : c < p ^ N) :
    SameModIp p (lieTensor (JordanBlock.shift K (p ^ N - 1)) (JordanBlock.shift K c))
      (JordanBlock.shift K (p ^ N - c)) :=
  sameModIp_shift_of_finrank_bottomLayer (P := (· = p ^ N))
    (fun _ hk => hk ▸ dvd_pow_self p (by omega)) fun k hk0 => by
      have hp : p.Prime := Fact.out
      simpa [Nat.sub_add_cancel (Nat.pos_of_ne_zero hk0)] using
        finrank_bottomLayer_lieTensor_shift_sub_one
          (le_trans hp.two_le (Nat.le_self_pow (by omega) p))
          (choose_prime_pow_eq_zero_of_natCast_eq_zero hp (CharP.cast_eq_zero K p) N)
          hc1 hcq (k - 1)

theorem sameModIp_lieTensor_U_V0 (m : ℕ) :
    SameModIp p (lieTensor (JordanBlock.shift K (m * p ^ N + 1))
        (JordanBlock.shift K (p ^ N - 1)))
      (JordanBlock.shift K ((m + 1) * p ^ N - 1)) := fun k hk => by
  have hq2 : 2 ≤ p ^ N := le_trans (Fact.out : p.Prime).two_le (Nat.le_self_pow (by omega) p)
  rw [sameModIp_lieTensor_shift_mul_add_one hN (show 1 ≤ p ^ N - 1 by omega) (by omega) k hk,
    show m * p ^ N + (p ^ N - 1) = (m + 1) * p ^ N - 1 by rw [Nat.add_one_mul]; omega]

theorem sameModIp_lieTensor_V_V0 (m : ℕ) :
    SameModIp p (lieTensor (JordanBlock.shift K ((m + 1) * p ^ N - 1))
        (JordanBlock.shift K (p ^ N - 1)))
      (JordanBlock.shift K (m * p ^ N + 1)) := by
  have hq2 : 2 ≤ p ^ N := le_trans (Fact.out : p.Prime).two_le (Nat.le_self_pow (by omega) p)
  have h1 := (SameModIp.lieTensor_congr_left (IsNilpotent.lieTensor
    ⟨_, JordanBlock.shift_pow_self K (m * p ^ N + 1)⟩
    ⟨_, JordanBlock.shift_pow_self K (p ^ N - 1)⟩)
    ⟨_, JordanBlock.shift_pow_self K ((m + 1) * p ^ N - 1)⟩
    ⟨_, JordanBlock.shift_pow_self K (p ^ N - 1)⟩
    (sameModIp_lieTensor_U_V0 hN m)).symm
  refine h1.trans fun c hc => ?_
  rw [blockCount_lieTensor_assoc]
  have hss : SameModIp p (lieTensor (JordanBlock.shift K (p ^ N - 1))
      (JordanBlock.shift K (p ^ N - 1))) (JordanBlock.shift K 1) := fun k hk => by
    rw [sameModIp_lieTensor_shift_sub_one hN (show 1 ≤ p ^ N - 1 by omega) (by omega) k hk,
      show p ^ N - (p ^ N - 1) = 1 by omega]
  rw [SameModIp.lieTensor_congr ⟨_, JordanBlock.shift_pow_self K _⟩
    ⟨_, JordanBlock.shift_pow_self K _⟩ (IsNilpotent.lieTensor
      ⟨_, JordanBlock.shift_pow_self K (p ^ N - 1)⟩
      ⟨_, JordanBlock.shift_pow_self K (p ^ N - 1)⟩)
    ⟨_, JordanBlock.shift_pow_self K 1⟩ (.refl p _) hss c hc,
    blockCount_lieTensor_comm, blockCount_lieTensor_shift_one]

theorem blockCount_lieTensor_shift_add_one_mod {m k : ℕ} (hm : m < p) (hk : ¬ p ∣ k) :
    blockCount (lieTensor (JordanBlock.shift K (p ^ N + 1))
        (JordanBlock.shift K (m * p ^ N + 1))) k =
      (if 0 < m then blockCount (JordanBlock.shift K ((m - 1) * p ^ N + 1)) k else 0) +
      (if m + 1 < p then blockCount (JordanBlock.shift K ((m + 1) * p ^ N + 1)) k else 0) +
      (if 0 < m ∧ m + 1 < p then
        blockCount (JordanBlock.shift K ((m + 1) * p ^ N - 1)) k else 0) := by
  have hp : p.Prime := Fact.out
  have hq2 : 2 ≤ p ^ N := le_trans hp.two_le (Nat.le_self_pow (by omega) p)
  have hpq : p ∣ p ^ N := dvd_pow_self p (by omega)
  rcases Nat.eq_zero_or_pos m with rfl | hm1
  · rw [zero_mul, zero_add, blockCount_lieTensor_comm, blockCount_lieTensor_shift_one]
    simp [hp.one_lt, blockCount_shift]
  · have hmK : (m : K) ≠ 0 := fun h0 =>
      Nat.not_dvd_of_pos_of_lt hm1 hm ((CharP.cast_eq_zero_iff K p _).mp h0)
    have hchoose := choose_prime_pow_eq_zero_of_natCast_eq_zero hp (CharP.cast_eq_zero K p) N
    have hk0 : k ≠ 0 := fun h0 => hk (h0 ▸ dvd_zero p)
    have hkmq : k ≠ m * p ^ N := fun h => hk (h ▸ dvd_mul_of_dvd_right hpq m)
    have hkm1q : k ≠ (m + 1) * p ^ N := fun h => hk (h ▸ dvd_mul_of_dvd_right hpq (m + 1))
    have hm1q_ge : 2 ≤ (m + 1) * p ^ N := le_trans hq2 (Nat.le_mul_of_pos_left _ (by omega))
    have hm1K : ((m + 1 : ℕ) : K) ≠ 0 ↔ m + 1 < p := by
      rw [ne_eq, CharP.cast_eq_zero_iff K p]
      exact ⟨fun h => lt_of_le_of_ne (by omega) fun heq => h (heq ▸ dvd_refl p),
        fun h => Nat.not_dvd_of_pos_of_lt (Nat.succ_pos m) h⟩
    rw [blockCount_shift, blockCount_shift, blockCount_shift]
    simp only [blockCount, hk0, ↓reduceIte,
      finrank_bottomLayer_lieTensor_shift_add_one hq2 hchoose hmK (k - 1),
      Nat.sub_add_cancel (Nat.pos_of_ne_zero hk0), hkmq, hkm1q, add_zero, hm1, true_and, hm1K]
    split_ifs <;> omega

theorem blockCount_lieTensor_shift_add_one_sub_mod {m k : ℕ}
    (hm1 : 1 ≤ m) (hmp : m + 1 < p) (hk : ¬ p ∣ k) :
    blockCount (lieTensor (JordanBlock.shift K (p ^ N + 1))
        (JordanBlock.shift K ((m + 1) * p ^ N - 1))) k =
      blockCount (JordanBlock.shift K (m * p ^ N - 1)) k +
      blockCount (JordanBlock.shift K ((m + 2) * p ^ N - 1)) k +
      blockCount (JordanBlock.shift K (m * p ^ N + 1)) k := by
  let q := p ^ N
  have h1 := (SameModIp.lieTensor_congr ⟨_, JordanBlock.shift_pow_self K (q + 1)⟩
    ⟨_, JordanBlock.shift_pow_self K (q + 1)⟩
    (IsNilpotent.lieTensor ⟨_, JordanBlock.shift_pow_self K (m * q + 1)⟩
      ⟨_, JordanBlock.shift_pow_self K (q - 1)⟩)
    ⟨_, JordanBlock.shift_pow_self K ((m + 1) * q - 1)⟩
    (.refl p _) (sameModIp_lieTensor_U_V0 hN m) k hk).symm
  let d : Fin 3 → ℕ := fun i => match i with
    | 0 => (m - 1) * q + 1
    | 1 => (m + 1) * q + 1
    | 2 => (m + 1) * q - 1
  rw [h1, ← blockCount_lieTensor_assoc,
    blockCount_lieTensor_eq_sum_of_sameModIp (p := p)
      (IsNilpotent.lieTensor ⟨_, JordanBlock.shift_pow_self K (q + 1)⟩
        ⟨_, JordanBlock.shift_pow_self K (m * q + 1)⟩)
      ⟨_, JordanBlock.shift_pow_self K (q - 1)⟩ (Finset.univ : Finset (Fin 3))
      (fun _ => 1) d
      (fun s hs => by
        rw [blockCount_lieTensor_shift_add_one_mod hN (by omega) hs]
        simp [Fin.sum_univ_three, d, q, show 0 < m by omega, hmp]) hk,
    Fin.sum_univ_three]
  dsimp only [d]
  simp only [one_mul]
  rw [sameModIp_lieTensor_U_V0 hN (m - 1) k hk, sameModIp_lieTensor_U_V0 hN (m + 1) k hk,
    sameModIp_lieTensor_V_V0 hN m k hk, show m - 1 + 1 = m by omega]

end PrimePowerMod

end CharPCongr

section SymmSubOne

universe u v
variable {R : Type u} [Ring R] {M : Type v} [AddCommGroup M] [Module R M]

/-- For any automorphism `g : M ≃ₗ[R] M` over `[Ring R]`, `g.symm - 1` and `g - 1` have identical
Jordan block counts (via `BottomLayer.symmSubOneEquiv`). -/
theorem SameModIp.symm_sub_one (p : ℕ) (g : M ≃ₗ[R] M) :
    SameModIp p (g.symm.toLinearMap - 1) (g.toLinearMap - 1) := fun c _ => by
  rcases c with _ | k
  · simp [blockCount]
  · simp only [blockCount, Nat.succ_ne_zero, ↓reduceIte]
    exact (BottomLayer.symmSubOneEquiv g k).finrank_eq

/-- Powers of a product endomorphism `f.prodMap h` distribute coordinatewise over `[Semiring R]`. -/
theorem prodMap_pow {R' A B : Type*} [Semiring R'] [AddCommMonoid A] [Module R' A]
    [AddCommMonoid B] [Module R' B] (f : Module.End R' A) (h : Module.End R' B) :
    ∀ n : ℕ, (f.prodMap h) ^ n = (f ^ n).prodMap (h ^ n)
  | 0 => LinearMap.ext fun ⟨_, _⟩ => rfl
  | n + 1 => by
    rw [pow_succ, prodMap_pow f h n, pow_succ, pow_succ]
    exact LinearMap.ext fun ⟨_, _⟩ => rfl

/-- Any `p`-free nilpotent endomorphism has `blockCount N c = 0` for all `¬ p ∣ c`. -/
theorem blockCount_eq_zero_of_isFreeNilpotent [Nontrivial R] {N : Module.End R M} {p c : ℕ}
    (hfree : IsFreeNilpotent N p) (hc : ¬ p ∣ c) : blockCount N c = 0 := by
  rcases lt_or_ge c p with hlt | hge
  · rcases Nat.eq_zero_or_pos c with rfl | hpos
    · simp [blockCount]
    · simp only [blockCount, Nat.ne_of_gt hpos, ↓reduceIte]
      have := ((isFreeNilpotent_iff_subsingleton_bottomLayer N p).mp hfree).2 (c - 1) (by omega)
      exact Module.finrank_zero_of_subsingleton
  · rcases eq_or_lt_of_le hge with rfl | hgt
    · exact absurd dvd_rfl hc
    · exact blockCount_eq_zero_of_pow_eq_zero hfree.pow_eq_zero hgt

/-- Converse to `blockCount_eq_zero_of_isFreeNilpotent` over a field: a finite-dimensional
endomorphism with `N ^ p = 0` and `blockCount N (k + 1) = 0` for all `k < p - 1` is `p`-free. -/
theorem isFreeNilpotent_of_blockCount_eq_zero {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] [Module.Finite K V] {N : Module.End K V} {p : ℕ}
    (hpow : N ^ p = 0) (hbc : ∀ k < p - 1, blockCount N (k + 1) = 0) :
    IsFreeNilpotent N p :=
  (isFreeNilpotent_iff_subsingleton_bottomLayer N p).mpr ⟨hpow, fun k hk =>
    Module.finrank_zero_iff.mp (by simpa [blockCount] using hbc k hk)⟩

/-- For any `q`-free nilpotent endomorphism (`1 ≤ q`) over `[Ring R] [HasRankNullity R]`,
`q * blockCount N q = Module.finrank R M` (no `[Nontrivial R]`, no finiteness hypothesis). -/
theorem mul_blockCount_eq_finrank_of_isFreeNilpotent [HasRankNullity.{v, u} R]
    {N : Module.End R M} {q : ℕ} (hq : 1 ≤ q) (hfree : IsFreeNilpotent N q) :
    q * blockCount N q = Module.finrank R M := by
  have h := congrArg Cardinal.toNat
    ((Module.AdditiveInvariant.rank R).mul_bottomLayer_eq_of_isFreeNilpotent hq hfree)
  simpa [Module.finrank, Module.AdditiveInvariant.rank_eval, Cardinal.toNat_nsmul, blockCount,
    show q ≠ 0 by omega] using h

/-- Exact `blockCount (N ^ m) s` formula for any `1 ≤ m`, `1 ≤ s`, and any endomorphism `N`
(no nilpotency hypothesis) over `[Ring R] [HasRankNullity R]` with `Module.rank R M < ℵ₀`. -/
theorem blockCount_pow [HasRankNullity.{v, u} R] (N : Module.End R M) {m s : ℕ} (hm : 1 ≤ m)
    (hs : 1 ≤ s) (hfin : Module.rank R M < Cardinal.aleph0) :
    blockCount (N ^ m) s =
      m * blockCount N (m * s) +
      (∑ r ∈ Finset.Ico 1 m, r * blockCount N (m * (s - 1) + r)) +
      (∑ r ∈ Finset.Ico 1 m, (m - r) * blockCount N (m * s + r)) := by
  rw [blockCount, ite_eq_right (show s ≠ 0 by omega), blockCount,
    ite_eq_right (Nat.mul_ne_zero (by omega) (by omega)),
    finrank_bottomLayer_pow N hm (s - 1) hfin,
    show (s - 1 + 1) * m - 1 = m * s - 1 by rw [Nat.sub_add_cancel hs, mul_comm], add_assoc]
  congr 1
  simp_rw [mul_add, Finset.sum_add_distrib, Finset.sum_Ico_eq_sum_range]
  rw [add_comm, ← Finset.sum_range_reflect (fun j => (m - (1 + j)) * blockCount N (m * s + (1 + j)))
    (m - 1)]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun j _ => by
      rw [blockCount, ite_eq_right (show m * (s - 1) + (1 + j) ≠ 0 by omega), add_comm 1 j,
        show m * (s - 1) + (j + 1) - 1 = (s - 1) * m + j by rw [mul_comm]; omega])
    (Finset.sum_congr rfl fun j hj => by
      have := Finset.mem_range.mp hj
      simp only [blockCount, show m * s + (1 + (m - 1 - 1 - j)) ≠ 0 by omega, ↓reduceIte,
        show m - (1 + (m - 1 - 1 - j)) = j + 1 by omega]
      rw [show m * s + (1 + (m - 1 - 1 - j)) - 1 = (s - 1 + 2) * m - j - 2 by
        rw [show s - 1 + 2 = s + 1 by omega, Nat.succ_mul, mul_comm]; omega])

end SymmSubOne

end Module.End
