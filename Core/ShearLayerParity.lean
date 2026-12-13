/-
Copyright (c) 2026 Spin-Jordan Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Core.ExpAlgParity
import Core.ShearLayer

/-!
# Characteristic-`p` Shear-Layer Radical Splitting and `pSplit` Engine for `GradedExpAlg`

Universal `[Field K]` engine on `F.shearLayer M p k` for an arbitrary `GradedExpAlg K`,
arbitrary cutoff `m ≤ p`, arbitrary shear layer `k_layer`, and all primes `p` (including `p = 2`):

* `GradedExpAlg.isNegligible_shearLayer_crossTerm` and `isNegligible_shearLayerMap_prodMap`.
* `GradedExpAlg.isNegligible_shearLayerMap_of_singleBlock` (via `Core.of_singleBlock_jordan`) and
  `GradedExpAlg.isNegligible_shearLayerMap_add_sub` (distinct `(M, D_M), (N, D_N)`).
* `GradedExpAlg.hasParity_shearLayer_pSplit` (via `Core.hasParity_pSplit_transfer`).
-/

open LinearMap Module.End
open scoped DirectSum TensorProduct

namespace Core

universe u

section BottomLayerHelpers

/-- `BottomLayer.map` commutes with finite sums of intertwining linear maps. -/
theorem bottomLayer_map_finset_sum {R ι M N : Type*} [Ring R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    {D_M : Module.End R M} {D_N : Module.End R N} (s : Finset ι)
    {f : ι → M →ₗ[R] N} (hf : ∀ i ∈ s, f i ∘ₗ D_M = D_N ∘ₗ f i) (k : ℕ) :
    BottomLayer.map (LinearMap.ext fun v => by
        simp only [comp_apply, LinearMap.sum_apply, map_sum]
        exact Finset.sum_congr rfl fun i hi => LinearMap.congr_fun (hf i hi) v :
        (∑ i ∈ s, f i) ∘ₗ D_M = D_N ∘ₗ ∑ i ∈ s, f i) k =
      ∑ i ∈ s.attach, BottomLayer.map (hf i.1 i.2) k := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.attach_empty, Finset.sum_empty]
    exact BottomLayer.map_zero D_M D_N k
  | @insert a s ha ih =>
    have ha_int : f a ∘ₗ D_M = D_N ∘ₗ f a := hf a (Finset.mem_insert_self a s)
    have hsum : (∑ i ∈ s, f i) ∘ₗ D_M = D_N ∘ₗ ∑ i ∈ s, f i := LinearMap.ext fun v => by
      simp only [comp_apply, LinearMap.sum_apply, map_sum]
      exact Finset.sum_congr rfl fun i hi =>
        LinearMap.congr_fun (hf i (Finset.mem_insert_of_mem hi)) v
    rw [BottomLayer.map_congr (Finset.sum_insert ha) _ (by rw [add_comp, comp_add, ha_int, hsum]) k,
      BottomLayer.map_add ha_int hsum _ k, ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      Finset.attach_insert, Finset.sum_insert (by simp [ha]),
      Finset.sum_image fun _ _ _ _ h => Subtype.ext (Subtype.mk.inj h)]

/-- Tensoring on the right with a finite-dimensional space preserves `HasLayerParity`. -/
theorem hasLayerParity_rTensor {K V₁ V₂ : Type*} [Field K]
    [AddCommGroup V₁] [Module K V₁] [Module.Finite K V₁]
    [AddCommGroup V₂] [Module K V₂] [Module.Finite K V₂]
    {p ε : ℕ} {D x : Module.End K V₁} (h : HasLayerParity p D x ε) :
    HasLayerParity p (D.rTensor V₂) (x.rTensor V₂) ε := by
  have hcomm : x.rTensor V₂ ∘ₗ D.rTensor V₂ = D.rTensor V₂ ∘ₗ x.rTensor V₂ :=
    TensorProduct.ext' fun v w => by simpa using congrArg (· ⊗ₜ[K] w) (LinearMap.congr_fun h.comm v)
  have hcommL : x.lTensor V₂ ∘ₗ D.lTensor V₂ = D.lTensor V₂ ∘ₗ x.lTensor V₂ :=
    TensorProduct.ext' fun w v => by simpa using congrArg (w ⊗ₜ[K] ·) (LinearMap.congr_fun h.comm v)
  refine ⟨hcomm, fun c hc1 hcp => ?_⟩
  let e₁ := BottomLayer.equiv (TensorProduct.comm K V₁ V₂)
    (TensorProduct.ext' fun _ _ => rfl :
      (TensorProduct.comm K V₁ V₂).toLinearMap ∘ₗ D.rTensor V₂ =
        D.lTensor V₂ ∘ₗ (TensorProduct.comm K V₁ V₂).toLinearMap) (c - 1)
  have hsq1 : e₁.toLinearMap ∘ₗ BottomLayer.map (intertwine_sub_one hcomm) (c - 1) =
      BottomLayer.map (intertwine_sub_one hcommL) (c - 1) ∘ₗ e₁.toLinearMap :=
    bottomLayer_equiv_natural _ _ _ _ _ _ (TensorProduct.ext' fun _ _ => by simp) (c - 1)
  have hnat := BottomLayer.lTensorEquiv_natural (R := K) (LinearMap.id : V₂ →ₗ[K] V₂)
    (intertwine_sub_one h.comm) (c - 1)
  rw [BottomLayer.map_congr (TensorProduct.ext' fun _ _ => by simp [TensorProduct.tmul_sub] :
      TensorProduct.map (LinearMap.id : V₂ →ₗ[K] V₂) (x - 1) = x.lTensor V₂ - 1) _
    (intertwine_sub_one hcommL) (c - 1)] at hnat
  exact (hasParity_iff_of_equiv ((e₁.trans (BottomLayer.lTensorEquiv V₂ D (c - 1)).symm).trans
    (TensorProduct.comm K V₂ _))
    (comp_square (comp_square hsq1 (symm_comp_eq_comp_symm hnat.symm))
      (TensorProduct.ext' fun _ _ => rfl))).mpr (hasParity_rTensor (h.layer_parity c hc1 hcp))

/-- Splits a property `P j (n - j)` on `Fin (n + 1)` into endpoints `(0, n)`, `(n, 0)` and
interior pairs `0 < a, b < n` with `a + b = n`, avoiding dependent `n - n` rewrites. -/
theorem fin_add_sub_cases {n : ℕ} {P : ℕ → ℕ → Prop} (h0 : P 0 n) (hn : P n 0)
    (hmid : ∀ a b, 0 < a → a < n → 0 < b → b < n → a + b = n → P a b) (j : Fin (n + 1)) :
    P j.1 (n - j.1) := by
  suffices h : ∀ a b, a + b = n → P a b from
    h j.1 (n - j.1) (Nat.add_sub_of_le (Nat.lt_succ_iff.mp j.2))
  intro a b hab
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · exact (show n = b by omega) ▸ h0
  · rcases Nat.eq_zero_or_pos b with rfl | hb
    · exact (show n = a by omega) ▸ hn
    · exact hmid a b ha (by omega) hb (by omega) hab

/-- Ring-level naturality of shear comultiplication and multiplication on `BottomLayer`. -/
theorem GradedExpAlg.shearLayer_comul_mul_intertwine {R M N : Type u} [CommRing R]
    (F : GradedExpAlg R) [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (f : Module.End R M) (g : Module.End R N) {n : ℕ} (j : Fin (n + 1)) (k : ℕ)
    (hc : F.comulComponent (V := M × M) n j ∘ₗ F.shearEnd M n =
      groupTensor (F.shearEnd M j.1) (F.shearEnd M (n - j.1)) ∘ₗ F.comulComponent n j)
    (hm : F.mulComponent (V := N × N) n j ∘ₗ
        groupTensor (F.shearEnd N j.1) (F.shearEnd N (n - j.1)) =
      F.shearEnd N n ∘ₗ F.mulComponent (V := N × N) n j) :
    BottomLayer.map hc k ∘ₗ F.shearLayerMap f n k =
        F.shearProdSummandMap f f j.1 (n - j.1) k ∘ₗ BottomLayer.map hc k ∧
      BottomLayer.map hm k ∘ₗ F.shearProdSummandMap g g j.1 (n - j.1) k =
        F.shearLayerMap g n k ∘ₗ BottomLayer.map hm k := by
  have htM := tensorMap_comp_groupTensor (F.shearEnd_natural f j.1) (F.shearEnd_natural f (n - j.1))
  have htN := tensorMap_comp_groupTensor (F.shearEnd_natural g j.1) (F.shearEnd_natural g (n - j.1))
  have hf := F.shearEnd_natural f n
  have hg := F.shearEnd_natural g n
  exact ⟨(BottomLayer.map_comp hf hc (comp_square hf hc) k).symm.trans <|
      (BottomLayer.map_congr (F.comulComponent_natural (f.prodMap f) n j).symm
        (comp_square hf hc) (comp_square hc htM) k).trans
        (BottomLayer.map_comp hc htM (comp_square hc htM) k),
    (BottomLayer.map_comp htN hm (comp_square htN hm) k).symm.trans <|
      (BottomLayer.map_congr (F.mulComponent_natural (g.prodMap g) n j).symm
        (comp_square htN hm) (comp_square hm hg) k).trans
        (BottomLayer.map_comp hm hg (comp_square hm hg) k)⟩

end BottomLayerHelpers

section FieldEngine

variable {K : Type u} [Field K] {p : ℕ} [Fact p.Prime] [CharP K p] (F : GradedExpAlg K)

section NegClosure

variable {M N : Type u} [AddCommGroup M] [Module K M] [Module.Finite K M]
  [AddCommGroup N] [Module K N]
  {D_M : Module.End K M} {D_N : Module.End K N} {T : M →ₗ[K] N}
  (hDM : D_M ^ p = 0) (hT : IsNegligible p D_M D_N T)
include hDM hT

/-- Right-tensoring with a finite-dimensional space preserves `IsNegligible p`. -/
theorem IsNegligible.rTensor {W : Type u} [AddCommGroup W] [Module K W] [Module.Finite K W] :
    IsNegligible p (D_M.rTensor W) (D_N.rTensor W) (T.rTensor W) := by
  have hgt (A : Type u) [AddCommGroup A] [Module K A] (D : Module.End K A) :
      groupTensor D (0 : Module.End K W) = D.rTensor W :=
    TensorProduct.ext' fun _ _ => by simp [groupTensor, lieTensor]
  simpa only [hgt, LinearMap.rTensor] using
    hT.tensorMap_left hDM (zero_pow (Fact.out : p.Prime).ne_zero)
      (by simp : (LinearMap.id : Module.End K W) ∘ₗ 0 = 0 ∘ₗ LinearMap.id)

/-- Positive-degree iterated tensor power preserves `IsNegligible p`. -/
theorem IsNegligible.iterTensorMap {a : ℕ} (ha : 1 ≤ a) :
    IsNegligible p (iterGroupTensor D_M a) (iterGroupTensor D_N a) (iterTensorMap T a) := by
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le' ha
  exact hT.tensorMap_left hDM
    (iterGroupTensor_pow_eq_zero (Fact.out : p.Prime).one_le choose_prime_cast_eq_zero hDM b)
    (iterTensorMap_comp_iterGroupTensor hT.intertwine b)

end NegClosure

section ProdMaps

variable {M₁ N₁ M₂ N₂ : Type u}
  [AddCommGroup M₁] [Module K M₁] [Module.Finite K M₁]
  [AddCommGroup N₁] [Module K N₁]
  [AddCommGroup M₂] [Module K M₂] [Module.Finite K M₂]
  [AddCommGroup N₂] [Module K N₂]
  {D₁ : Module.End K M₁} {D₁' : Module.End K N₁}
  {D₂ : Module.End K M₂} {D₂' : Module.End K N₂}
  {T₁ : M₁ →ₗ[K] N₁} {T₂ : M₂ →ₗ[K] N₂}
  (hD₁ : D₁ ^ p = 0) (hD₂ : D₂ ^ p = 0)
include hD₁ hD₂

/-- Cross-term negligibility on `F.shearProdSummandMap` for `a, b < p` when either factor has
positive degree and a negligible map. -/
theorem GradedExpAlg.isNegligible_shearLayer_crossTerm
    (hT₁ : T₁ ∘ₗ D₁ = D₁' ∘ₗ T₁) (hT₂ : T₂ ∘ₗ D₂ = D₂' ∘ₗ T₂) {a b : ℕ}
    (ha : a < p) (hb : b < p) (k : ℕ)
    (hside : (1 ≤ a ∧ IsNegligible p D₁ D₁' T₁) ∨ (1 ≤ b ∧ IsNegligible p D₂ D₂' T₂)) :
    IsNegligible p
      (F.shearProdSummandMap (1 + D₁) (1 + D₂) a b k - 1)
      (F.shearProdSummandMap (1 + D₁') (1 + D₂') a b k - 1)
      (F.shearProdSummandMap T₁ T₂ a b k) := by
  have hp : p.Prime := Fact.out
  have hDa : iterGroupTensor D₁ a ^ p = 0 :=
    iterGroupTensor_pow_eq_zero hp.one_le choose_prime_cast_eq_zero hD₁ a
  have hDb : iterGroupTensor D₂ b ^ p = 0 :=
    iterGroupTensor_pow_eq_zero hp.one_le choose_prime_cast_eq_zero hD₂ b
  have hgt : groupTensor (iterGroupTensor D₁ a) (iterGroupTensor D₂ b) ^ p = 0 := by
    rw [groupTensor_pow_of_choose_eq_zero hp.one_le choose_prime_cast_eq_zero, hDa, hDb,
      groupTensor_zero_zero]
  have htm : IsNegligible p
      (groupTensor (iterGroupTensor D₁ a) (iterGroupTensor D₂ b))
      (groupTensor (iterGroupTensor D₁' a) (iterGroupTensor D₂' b))
      (TensorProduct.map (iterTensorMap T₁ a) (iterTensorMap T₂ b)) :=
    hside.elim
      (fun ⟨ha1, h₁⟩ => (IsNegligible.iterTensorMap hD₁ h₁ ha1).tensorMap_left hDa hDb
        (iterTensorMap_comp_iterGroupTensor hT₂ b))
      (fun ⟨hb1, h₂⟩ => (IsNegligible.iterTensorMap hD₂ h₂ hb1).tensorMap_right hDa hDb
        (iterTensorMap_comp_iterGroupTensor hT₁ a))
  have ha' := Ring.isUnit_factorial_of_lt (R := K) ha
  have hb' := Ring.isUnit_factorial_of_lt (R := K) hb
  exact (IsNegligible.rTensor hgt htm).of_retract
    (F.shearLayer_crossTerm_retract (M₁ := M₁) (M₂ := M₂) (D₁ := D₁) (D₂ := D₂) ha' hb' k)
    (F.shearLayer_crossTerm_retract (M₁ := N₁) (M₂ := N₂) (D₁ := D₁') (D₂ := D₂') ha' hb' k)
    (by
      change F.shearCrossTermRetr (M₁ := N₁) (M₂ := N₂) ha' hb' k ∘ₗ _ ∘ₗ
        F.shearCrossTermIncl (M₁ := M₁) (M₂ := M₂) a b k = _
      rw [← comp_assoc, F.shearCrossTermRetr_natural T₁ T₂ ha' hb' k, comp_assoc,
        F.shearCrossTermRetr_comp_incl ha' hb' k, comp_id])

/-- Binary product-map closure for shear-layer negligibility at degree `p`. -/
theorem GradedExpAlg.isNegligible_shearLayerMap_prodMap
    (hT₁ : IsNegligible p D₁ D₁' T₁) (hT₂ : IsNegligible p D₂ D₂' T₂) (k : ℕ)
    (h₁ : IsNegligible p (F.shearLayerMap (1 + D₁) p k - 1) (F.shearLayerMap (1 + D₁') p k - 1)
      (F.shearLayerMap T₁ p k))
    (h₂ : IsNegligible p (F.shearLayerMap (1 + D₂) p k - 1) (F.shearLayerMap (1 + D₂') p k - 1)
      (F.shearLayerMap T₂ p k)) :
    IsNegligible p (F.shearLayerMap (1 + D₁.prodMap D₂) p k - 1)
      (F.shearLayerMap (1 + D₁'.prodMap D₂') p k - 1)
      (F.shearLayerMap (T₁.prodMap T₂) p k) := by
  have hconj {A B A' B' : Type u} [AddCommGroup A] [Module K A] [AddCommGroup B] [Module K B]
      [AddCommGroup A'] [Module K A'] [AddCommGroup B'] [Module K B']
      {EA : Module.End K A} {EB : Module.End K B} {EA' : Module.End K A'} {EB' : Module.End K B'}
      {TA : A →ₗ[K] A'} {TB : B →ₗ[K] B'} (e : A ≃ₗ[K] B) (e' : A' ≃ₗ[K] B')
      (hE : e.toLinearMap ∘ₗ EA = EB ∘ₗ e.toLinearMap)
      (hE' : e'.toLinearMap ∘ₗ EA' = EB' ∘ₗ e'.toLinearMap)
      (hT : e'.toLinearMap ∘ₗ TA = TB ∘ₗ e.toLinearMap) (hB : IsNegligible p EB EB' TB) :
      IsNegligible p EA EA' TA :=
    (by rw [← hT, ← comp_assoc, e'.symm_comp, id_comp] :
        e'.symm.toLinearMap ∘ₗ TB ∘ₗ e.toLinearMap = TA) ▸
      (hB.comp_right hE).comp_left (symm_comp_eq_comp_symm hE')
  have h0 := hconj (F.shearLayerZeroLeftEquiv (M₁ := M₁) (M₂ := M₂) p k)
    (F.shearLayerZeroLeftEquiv (M₁ := N₁) (M₂ := N₂) p k)
    (intertwine_sub_one_iff.mpr (F.shearLayerZeroLeftEquiv_natural (1 + D₁) (1 + D₂) p k))
    (intertwine_sub_one_iff.mpr (F.shearLayerZeroLeftEquiv_natural (1 + D₁') (1 + D₂') p k))
    (F.shearLayerZeroLeftEquiv_natural T₁ T₂ p k) h₂
  have hp := hconj (F.shearLayerZeroRightEquiv (M₁ := M₁) (M₂ := M₂) p k)
    (F.shearLayerZeroRightEquiv (M₁ := N₁) (M₂ := N₂) p k)
    (intertwine_sub_one_iff.mpr (F.shearLayerZeroRightEquiv_natural (1 + D₁) (1 + D₂) p k))
    (intertwine_sub_one_iff.mpr (F.shearLayerZeroRightEquiv_natural (1 + D₁') (1 + D₂') p k))
    (F.shearLayerZeroRightEquiv_natural T₁ T₂ p k) h₁
  have hg := (vanishesBelow_directSum_iff (n := p - 1)
      (D₁ := fun j : Fin (p + 1) => F.shearProdSummandMap (1 + D₁) (1 + D₂) j.1 (p - j.1) k - 1)
      (D₂ := fun j : Fin (p + 1) =>
        F.shearProdSummandMap (1 + D₁') (1 + D₂') j.1 (p - j.1) k - 1)
      (fun j : Fin (p + 1) => F.shearProdSummandMap T₁ T₂ j.1 (p - j.1) k)).mpr <|
    fin_add_sub_cases h0 hp fun _ _ ha0 hap _ hbp _ =>
      F.isNegligible_shearLayer_crossTerm hD₁ hD₂ hT₁.intertwine hT₂.intertwine
        hap hbp k (Or.inl ⟨ha0, hT₁⟩)
  exact hconj (F.shearLayerProdEquiv (M₁ := M₁) (M₂ := M₂) p k)
    (F.shearLayerProdEquiv (M₁ := N₁) (M₂ := N₂) p k)
    (F.shearLayerProdEquiv_intertwine_sub_one D₁ D₂ p k)
    (F.shearLayerProdEquiv_intertwine_sub_one D₁' D₂' p k)
    (F.shearLayerProdEquiv_natural T₁ T₂ p k) hg

end ProdMaps

section Step1

variable {M N : Type u} [AddCommGroup M] [Module K M] [Module.Finite K M]
  [AddCommGroup N] [Module K N] [Module.Finite K N]
  {m k : ℕ} (hmp : m ≤ p)
  (hsingle : SingleBlockJordan K m (p - 1) fun D₁ D₂ T =>
    IsNegligible p (F.shearLayerMap (1 + D₁) p k - 1)
      (F.shearLayerMap (1 + D₂) p k - 1) (F.shearLayerMap T p k))
  {D_M : Module.End K M} {D_N : Module.End K N} (hDM : D_M ^ m = 0) (hDN : D_N ^ m = 0)
include hmp hsingle hDM hDN

/-- Step 1a (Universal Shear-Layer Multi-Block Negligibility): transfers single-block shear-layer
negligibility at cutoff `m ≤ p` to all finite-dimensional `(M, D_M), (N, D_N)` with `D ^ m = 0`. -/
theorem GradedExpAlg.isNegligible_shearLayerMap_of_singleBlock {T : M →ₗ[K] N}
    (hT : IsNegligible p D_M D_N T) :
    IsNegligible p (F.shearLayerMap (1 + D_M) p k - 1) (F.shearLayerMap (1 + D_N) p k - 1)
      (F.shearLayerMap T p k) := by
  let P : EndMapPred K := fun D₁ D₂ f =>
    IsNegligible p (F.shearLayerMap (1 + D₁) p k - 1)
      (F.shearLayerMap (1 + D₂) p k - 1) (F.shearLayerMap f p k)
  have hC : JordanBlockClosed K m (p - 1) P :=
    { sub := fun hsub => VanishesBelow.of_subsingleton
        (hsub.elim
          (fun h => by
            have := h
            exact Or.inl (F.subsingleton_shearLayer_of_subsingleton (Fact.out : p.Prime).one_le k))
          (fun h => by
            have := h
            exact Or.inr (F.subsingleton_shearLayer_of_subsingleton (Fact.out : p.Prime).one_le k)))
        _
      comp := fun hSN hSM h => by
        dsimp only [P] at h ⊢
        rw [F.shearLayerMap_comp, F.shearLayerMap_comp]
        exact (h.comp_right (F.shearLayerMap_intertwine_sub_one hSM p k)).comp_left
          (F.shearLayerMap_intertwine_sub_one hSN p k)
      prodMap := fun hD₁ hD₂ _ _ hT₁ hT₂ h₁ h₂ =>
        F.isNegligible_shearLayerMap_prodMap (pow_eq_zero_of_le hmp hD₁)
          (pow_eq_zero_of_le hmp hD₂) hT₁ hT₂ k h₁ h₂
      single := hsingle }
  exact of_singleBlock_jordan hC hDM hDN hT

/-- Step 1b (Universal Shear-Layer Additive Perturbation Negligibility for distinct `M, N`). -/
theorem GradedExpAlg.isNegligible_shearLayerMap_add_sub {f ρ : M →ₗ[K] N}
    (hf : f ∘ₗ D_M = D_N ∘ₗ f) (hρ : IsNegligible p D_M D_N ρ) :
    IsNegligible p (F.shearLayerMap (1 + D_M) p k - 1) (F.shearLayerMap (1 + D_N) p k - 1)
      (F.shearLayerMap (f + ρ) p k - F.shearLayerMap f p k) := by
  have hcomul_sh (j : Fin p) :
      F.comulComponent (V := M × M) p j.castSucc ∘ₗ F.shearEnd M p =
        groupTensor (F.shearEnd M j.1) (F.shearEnd M (p - j.1)) ∘ₗ
          F.comulComponent (V := M × M) p j.castSucc :=
    tensorMap_sub_one (F.map j.1 (LinearMap.prodShear K M))
      (F.map (p - j.1) (LinearMap.prodShear K M)) ▸
      intertwine_sub_one_iff.mpr
        (F.comulComponent_natural (LinearMap.prodShear K M) p j.castSucc).symm
  have hmul_sh (j : Fin p) :
      F.mulComponent (V := N × N) p j.castSucc ∘ₗ
          groupTensor (F.shearEnd N j.1) (F.shearEnd N (p - j.1)) =
        F.shearEnd N p ∘ₗ F.mulComponent (V := N × N) p j.castSucc :=
    tensorMap_sub_one (F.map j.1 (LinearMap.prodShear K N))
      (F.map (p - j.1) (LinearMap.prodShear K N)) ▸
      intertwine_sub_one_iff.mpr
        (F.mulComponent_natural (LinearMap.prodShear K N) p j.castSucc).symm
  let term (j : Fin p) : F.obj (M × M) p →ₗ[K] F.obj (N × N) p :=
    F.mulComponent (V := N × N) p j.castSucc ∘ₗ
      TensorProduct.map (F.map j.1 (f.prodMap f)) (F.map (p - j.1) (ρ.prodMap ρ)) ∘ₗ
      F.comulComponent (V := M × M) p j.castSucc
  have hterm_sh (j : Fin p) : term j ∘ₗ F.shearEnd M p = F.shearEnd N p ∘ₗ term j :=
    comp_square (comp_square (hcomul_sh j)
      (tensorMap_comp_groupTensor (F.shearEnd_natural f j.1)
        (F.shearEnd_natural ρ (p - j.1)))) (hmul_sh j)
  have hdiff : F.map p ((f + ρ).prodMap (f + ρ)) - F.map p (f.prodMap f) = ∑ j : Fin p, term j := by
    rw [show (f + ρ).prodMap (f + ρ) = f.prodMap f + ρ.prodMap ρ from
      LinearMap.ext fun ⟨_, _⟩ => rfl]
    exact F.map_add_sub (f.prodMap f) (ρ.prodMap ρ) p
  have hdiff_sh :
      (F.map p ((f + ρ).prodMap (f + ρ)) - F.map p (f.prodMap f)) ∘ₗ F.shearEnd M p =
        F.shearEnd N p ∘ₗ (F.map p ((f + ρ).prodMap (f + ρ)) - F.map p (f.prodMap f)) := by
    rw [sub_comp, comp_sub, F.shearEnd_natural (f + ρ) p, F.shearEnd_natural f p]
  have hsub_eq : F.shearLayerMap (f + ρ) p k - F.shearLayerMap f p k =
      ∑ j ∈ (Finset.univ : Finset (Fin p)).attach, BottomLayer.map (hterm_sh j.1) k := by
    rw [shearLayerMap, shearLayerMap,
      ← BottomLayer.map_sub (F.shearEnd_natural (f + ρ) p) (F.shearEnd_natural f p) hdiff_sh k,
      BottomLayer.map_congr hdiff hdiff_sh _ k]
    exact bottomLayer_map_finset_sum Finset.univ (fun j _ => hterm_sh j) k
  rw [hsub_eq]
  refine VanishesBelow.sum fun j _ => ?_
  by_cases hj0 : j.1.1 = 0
  · have hzero : term j.1 = F.map p (ρ.prodMap ρ) := by
      dsimp only [term]
      rw [show F.map j.1.1 (f.prodMap f) = F.map j.1.1 (ρ.prodMap ρ) from by
        rw [hj0]
        exact F.map_zero_eq _ _]
      simpa [hj0] using (F.choose_smul_map (ρ.prodMap ρ) p j.1.castSucc).symm
    rw [BottomLayer.map_congr hzero (hterm_sh j.1) (F.shearEnd_natural ρ p) k]
    exact F.isNegligible_shearLayerMap_of_singleBlock hmp hsingle hDM hDN hρ
  · have hfac : BottomLayer.map (hterm_sh j.1) k =
        BottomLayer.map (hmul_sh j.1) k ∘ₗ F.shearProdSummandMap f ρ j.1.1 (p - j.1.1) k ∘ₗ
          BottomLayer.map (hcomul_sh j.1) k :=
      LinearMap.ext fun z => Submodule.Quotient.induction_on _ z fun ⟨_, _⟩ => rfl
    rw [hfac]
    obtain ⟨hc, hm⟩ := F.shearLayer_comul_mul_intertwine (1 + D_M) (1 + D_N) j.1.castSucc k
      (hcomul_sh j.1) (hmul_sh j.1)
    exact ((F.isNegligible_shearLayer_crossTerm (pow_eq_zero_of_le hmp hDM)
        (pow_eq_zero_of_le hmp hDM) hf hρ.intertwine j.1.2
        (Nat.sub_lt (Fact.out : p.Prime).pos (Nat.pos_of_ne_zero hj0)) k
        (Or.inr ⟨Nat.sub_pos_of_lt j.1.2, hρ⟩)).comp_right
        (intertwine_sub_one_iff.mpr hc)).comp_left (intertwine_sub_one_iff.mpr hm)

end Step1

/-- Unified cross-term layer parity for `hasParity_shearLayer_pSplit` across all primes `p`
(including `p = 2`), all `0 < a < p` with `a + b = p`, and all `i, k, r`. -/
theorem GradedExpAlg.hasLayerParity_pSplit_crossTerm {i k r a b k_layer : ℕ}
    (ha0 : 0 < a) (hap : a < p) (hb0 : 0 < b) (hbp : b < p) (hab : a + b = p)
    (hr : r ≤ p ^ (i + 1)) (hkp : k + 1 ≤ p ∨ (r = 0 ∧ k ≤ p)) :
    HasLayerParity p
      (F.shearProdSummandMap
        (1 + (JordanBlock.shift K k).lTensor (Fin (p ^ (i + 1) - r) → K))
        (1 + (JordanBlock.shift K (k + 1)).lTensor (Fin r → K)) a b k_layer - 1)
      (F.shearProdSummandMap
        ((JordanBlock.unip K (p ^ (i + 1) - r)).rTensor (Fin k → K))
        ((JordanBlock.unip K r).rTensor (Fin (k + 1) → K)) a b k_layer)
      (k * p ^ (i + 1) + r) := by
  have hp : p.Prime := Fact.out
  let q := p ^ (i + 1)
  let w := k * q + r
  let D₁ := (JordanBlock.shift K k).lTensor (Fin (q - r) → K)
  let D₂ := (JordanBlock.shift K (k + 1)).lTensor (Fin r → K)
  let U₁ := (JordanBlock.unip K (q - r)).rTensor (Fin k → K)
  let U₂ := (JordanBlock.unip K r).rTensor (Fin (k + 1) → K)
  have ha' := Ring.isUnit_factorial_of_lt (R := K) hap
  have hb' := Ring.isUnit_factorial_of_lt (R := K) hbp
  refine HasLayerParity.of_retract
    (F.shearLayer_crossTerm_retract (D₁ := D₁) (D₂ := D₂) ha' hb' k_layer)
    (F.shearCrossTermIncl_natural U₁ U₂ a b k_layer)
    (F.shearCrossTermRetr_natural U₁ U₂ ha' hb' k_layer) ?_
  refine hasLayerParity_rTensor ?_
  rcases Nat.eq_zero_or_pos k with rfl | hk1
  · obtain ⟨a', rfl⟩ := Nat.exists_eq_add_of_le' ha0
    exact ⟨Subsingleton.elim _ _, fun _ _ _ => HasParity.of_subsingleton _⟩
  rcases Nat.eq_zero_or_pos r with rfl | hr1
  · obtain ⟨b', rfl⟩ := Nat.exists_eq_add_of_le' hb0
    exact ⟨Subsingleton.elim _ _, fun _ _ _ => HasParity.of_subsingleton _⟩
  have hodd : Odd q ∨ p = 2 := hp.eq_two_or_odd'.elim Or.inr fun ho => Or.inl ho.pow
  obtain ⟨hpar1, hpar2⟩ := pSplit_parity (dvd_pow_self p (Nat.succ_ne_zero i)) hodd hr
  obtain ⟨hD₁p, hD₂p, _⟩ := JordanBlock.pSplitD_pow_eq_zero K (q := q) hkp
  have hlp1 : HasLayerParity p D₁ U₁ w :=
    hasLayerParity_lTensor_shift fun h1 hlt => by
      simpa [JordanBlock.unip] using HasParity.shift fun _ => hpar1 h1 hlt
  let ε₂ := if p = 2 then 1 else w
  have hlp2 : HasLayerParity p D₂ U₂ ε₂ :=
    hasLayerParity_lTensor_shift fun _ hlt => by
      have hp2 : p ≠ 2 := by omega
      simpa [ε₂, hp2, JordanBlock.unip] using HasParity.shift fun _ => hpar2 hlt
  have hnil {n₁ n₂ : ℕ} (hn : n₁ ≤ q) {D : Module.End K _}
      (hc : (JordanBlock.unip K n₁).rTensor (Fin n₂ → K) ∘ₗ D =
        D ∘ₗ (JordanBlock.unip K n₁).rTensor (Fin n₂ → K)) :
      ∀ c, 1 ≤ c → c < p → IsNilpotent (BottomLayer.map (intertwine_sub_one hc) (c - 1)) :=
    fun _ _ _ => ⟨q, BottomLayer.map_pow_eq_zero _ (by
      simpa [JordanBlock.rTensor_unip_eq_one_add] using
        JordanBlock.rTensor_shift_pow_eq_zero K hn) _⟩
  have h1 := hasLayerParity_iterTensor hD₁p hlp1 (hnil (Nat.sub_le q r) hlp1.comm) a
  have h2 := hasLayerParity_iterTensor hD₂p hlp2 (hnil hr hlp2.comm) b
  refine (hasLayerParity_tensor
    (iterGroupTensor_pow_eq_zero hp.one_le choose_prime_cast_eq_zero hD₁p a)
    (iterGroupTensor_pow_eq_zero hp.one_le choose_prime_cast_eq_zero hD₂p b)
    h1.1 h2.1 h1.2 h2.2).1.congr_mod ?_
  change (a * (w + 1) + 1 + (b * (ε₂ + 1) + 1) + 1) % 2 = w % 2
  rcases hp.eq_two_or_odd' with rfl | ⟨t, ht⟩
  · simp only [ε₂, ↓reduceIte, show a = 1 by omega, show b = 1 by omega]
    omega
  · have hp2 : p ≠ 2 := by omega
    simp only [ε₂, hp2, ↓reduceIte]
    have h2t : a * (w + 1) + 1 + (b * (w + 1) + 1) + 1 = 2 * (t * (w + 1) + 2) + w := by nlinarith
    rw [h2t]
    omega

omit [Fact p.Prime] [CharP K p] in
/-- Product-map layer-parity assembly on `F.shearLayer (M₁ × M₂) n k`. -/
theorem GradedExpAlg.hasLayerParity_shearLayer_prodMap {M₁ M₂ : Type u}
    [AddCommGroup M₁] [Module K M₁] [Module.Finite K M₁]
    [AddCommGroup M₂] [Module K M₂] [Module.Finite K M₂]
    {D₁ U₁ : Module.End K M₁} {D₂ U₂ : Module.End K M₂} {n k ε : ℕ}
    (h1 : HasLayerParity p (F.shearLayerMap (1 + D₁) n k - 1) (F.shearLayerMap U₁ n k) ε)
    (h2 : HasLayerParity p (F.shearLayerMap (1 + D₂) n k - 1) (F.shearLayerMap U₂ n k) ε)
    (hmid : ∀ a b, 0 < a → a < n → 0 < b → b < n → a + b = n →
      HasLayerParity p (F.shearProdSummandMap (1 + D₁) (1 + D₂) a b k - 1)
        (F.shearProdSummandMap U₁ U₂ a b k) ε) :
    HasLayerParity p (F.shearLayerMap (1 + D₁.prodMap D₂) n k - 1)
      (F.shearLayerMap (U₁.prodMap U₂) n k) ε := by
  have h0 : HasLayerParity p (F.shearProdSummandMap (1 + D₁) (1 + D₂) 0 n k - 1)
      (F.shearProdSummandMap U₁ U₂ 0 n k) ε :=
    (hasLayerParity_iff_of_equiv (F.shearLayerZeroLeftEquiv (M₁ := M₁) (M₂ := M₂) n k)
      (intertwine_sub_one_iff.mpr (F.shearLayerZeroLeftEquiv_natural (1 + D₁) (1 + D₂) n k))
      (F.shearLayerZeroLeftEquiv_natural U₁ U₂ n k)).mpr h2
  have hn : HasLayerParity p (F.shearProdSummandMap (1 + D₁) (1 + D₂) n 0 k - 1)
      (F.shearProdSummandMap U₁ U₂ n 0 k) ε :=
    (hasLayerParity_iff_of_equiv (F.shearLayerZeroRightEquiv (M₁ := M₁) (M₂ := M₂) n k)
      (intertwine_sub_one_iff.mpr (F.shearLayerZeroRightEquiv_natural (1 + D₁) (1 + D₂) n k))
      (F.shearLayerZeroRightEquiv_natural U₁ U₂ n k)).mpr h1
  exact (hasLayerParity_iff_of_equiv (F.shearLayerProdEquiv (M₁ := M₁) (M₂ := M₂) n k)
      (F.shearLayerProdEquiv_intertwine_sub_one D₁ D₂ n k)
      (F.shearLayerProdEquiv_natural U₁ U₂ n k)).mpr
    ((hasLayerParity_directSum_iff _ _).mpr (fin_add_sub_cases h0 hn hmid))

/-- Step 2 (Universal `pSplit` Shear-Layer Engine): holds for arbitrary `F : GradedExpAlg K`,
arbitrary cutoff `m ≤ p`, `k + 1 ≤ m ∨ (r = 0 ∧ k ≤ m)`, arbitrary shear layer `k_layer`,
arbitrary prime-power scale `q = p ^ (i + 1)`, and all primes `p` (including `p = 2`). -/
theorem GradedExpAlg.hasParity_shearLayer_pSplit {i k r m k_layer : ℕ} (hmp : m ≤ p)
    (hsingle : SingleBlockJordan K m (p - 1) fun D₁ D₂ T =>
      IsNegligible p (F.shearLayerMap (1 + D₁) p k_layer - 1)
        (F.shearLayerMap (1 + D₂) p k_layer - 1) (F.shearLayerMap T p k_layer))
    (hkm : k + 1 ≤ m ∨ (r = 0 ∧ k ≤ m)) (hr : r ≤ p ^ (i + 1))
    (h1 : HasLayerParity p
      (F.shearLayerMap (1 + (JordanBlock.shift K k).lTensor (Fin (p ^ (i + 1) - r) → K))
        p k_layer - 1)
      (F.shearLayerMap ((JordanBlock.unip K (p ^ (i + 1) - r)).rTensor (Fin k → K)) p k_layer)
      (k * p ^ (i + 1) + r))
    (h2 : HasLayerParity p
      (F.shearLayerMap (1 + (JordanBlock.shift K (k + 1)).lTensor (Fin r → K)) p k_layer - 1)
      (F.shearLayerMap ((JordanBlock.unip K r).rTensor (Fin (k + 1) → K)) p k_layer)
      (k * p ^ (i + 1) + r)) :
    HasParity p (F.shearLayerMap (JordanBlock.unip K (k * p ^ (i + 1) + r)) p k_layer - 1)
      (k * p ^ (i + 1) + r) := by
  have hkp : k + 1 ≤ p ∨ (r = 0 ∧ k ≤ p) :=
    hkm.imp (fun h => le_trans h hmp) (fun ⟨hr0, hk⟩ => ⟨hr0, le_trans hk hmp⟩)
  obtain ⟨_, _, hDm⟩ := JordanBlock.pSplitD_pow_eq_zero K (p := m) (q := p ^ (i + 1)) hkm
  let pe := JordanBlock.pSplitEquiv K (k := k) (pow_pos (Fact.out : p.Prime).pos (i + 1)) hr
  refine hasParity_pSplit_transfer
    (mapW := fun g => F.shearLayerMap g p k_layer) (mapS := fun g => F.shearLayerMap g p k_layer)
    hr hkp (by simpa [one_eq_id] using F.shearLayerMap_id p k_layer)
    (F.shearLayerEquiv pe p k_layer) (fun g₁ g₂ => F.shearLayerMap_comp g₁ g₂ p k_layer)
    (fun hq' hch' D => F.shearLayerMap_one_add_sub_one_pow hq' hch' D p k_layer)
    (fun g => (F.shearLayerMap_comp _ g p k_layer).symm.trans <|
      (congrArg (F.shearLayerMap · p k_layer) (intertwine_of_conj_eq rfl)).trans
        (F.shearLayerMap_comp _ _ p k_layer))
    (by
      simpa [one_eq_id, F.shearLayerMap_id] using
        F.isNegligible_shearLayerMap_add_sub hmp hsingle hDm hDm (f := 1) (by simp [one_eq_id])
          (JordanBlock.pSplitRho_vanishesBelow K _ hr (p - 1))) ?_
  exact F.hasLayerParity_shearLayer_prodMap h1 h2 fun _ _ ha0 hap hb0 hbp hab =>
    F.hasLayerParity_pSplit_crossTerm ha0 hap hb0 hbp hab hr hkp

end FieldEngine

end Core
