/-
Copyright (c) 2026 Spin-Jordan Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ForMathlib.LinearAlgebra.CyclicModule.RegularNorm
import ForMathlib.LinearAlgebra.End.GradedJordanNormalForm
import ForMathlib.LinearAlgebra.End.JordanBlockSplit
import ForMathlib.LinearAlgebra.End.JordanBlockTensor
import ForMathlib.LinearAlgebra.End.JordanNormalForm
import ForMathlib.LinearAlgebra.End.NonFreeCount

/-!
# Lie-Tensor Powers, Finite-Product Tensor Equivalences, and Grid-Shift Kernels

General infrastructure for `Module.End.lieTensor` over `[CommSemiring R]`, `[CommRing R]`, and
arbitrary `[Field K]` (zero `[CharP]` or `[Fact p.Prime]` assumptions):
1. `assoc_comp_lieTensor`, `lieTensor_pow`, and `lieTensor_pow_of_choose_eq_zero` over
   `[CommSemiring R]`.
2. `tensorPiLeftEquiv` with `lieTensor`, `groupTensor`, and `TensorProduct.sumGrade` intertwining
   (together with `tensorPiRightEquiv_comp_lieTensor` and `tensorPiRightEquiv_map_sumGrade`),
   plus `exists_equiv_groupTensor_lieTensor` over arbitrary `[Field K]`.
3. Coordinate grid shift `gridShift`, `funTensorEquiv_comp_lieTensor`,
   `funTensorEquiv_tensorMap_shift_pow`, ring-level `kerLieTensorShiftEquiv`,
   `finrank_ker_lieTensor_shift`, `finrank_bottomLayer_add_two_mul_range_pow`, and
   `finrank_le_finrank_range_of_conj_comp_injective`.
-/

open LinearMap Module.End
open scoped TensorProduct

namespace Module.End

section SemiringTensor

variable {R M₁ M₂ M₃ : Type*} [CommSemiring R]
  [AddCommMonoid M₁] [Module R M₁] [AddCommMonoid M₂] [Module R M₂]
  [AddCommMonoid M₃] [Module R M₃]

theorem assoc_comp_lieTensor (D₁ : Module.End R M₁) (D₂ : Module.End R M₂)
    (D₃ : Module.End R M₃) :
    (TensorProduct.assoc R M₁ M₂ M₃).toLinearMap ∘ₗ lieTensor (lieTensor D₁ D₂) D₃ =
      lieTensor D₁ (lieTensor D₂ D₃) ∘ₗ (TensorProduct.assoc R M₁ M₂ M₃).toLinearMap :=
  TensorProduct.ext' fun x y => by
    refine TensorProduct.inductionOn x (fun m₁ m₂ => by simp [lieTensor, add_assoc])
      fun u v hu hv => ?_
    simp only [LinearMap.comp_apply, TensorProduct.add_tmul, map_add] at hu hv ⊢
    rw [hu, hv]

theorem tensorTensorTensorComm_comp_lieTensor {M₄ : Type*} [AddCommMonoid M₄] [Module R M₄]
    (D₁ : Module.End R M₁) (D₂ : Module.End R M₂)
    (D₃ : Module.End R M₃) (D₄ : Module.End R M₄) :
    (TensorProduct.tensorTensorTensorComm R M₁ M₂ M₃ M₄).toLinearMap ∘ₗ
        lieTensor (lieTensor D₁ D₂) (lieTensor D₃ D₄) =
      lieTensor (lieTensor D₁ D₃) (lieTensor D₂ D₄) ∘ₗ
        (TensorProduct.tensorTensorTensorComm R M₁ M₂ M₃ M₄).toLinearMap :=
  TensorProduct.ext' fun x y => by
    refine TensorProduct.inductionOn x (fun m₁ m₂ => TensorProduct.inductionOn y
      (fun m₃ m₄ => by
        simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, lieTensor,
          LinearMap.add_apply, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, map_add,
          TensorProduct.tensorTensorTensorComm_tmul, TensorProduct.add_tmul, TensorProduct.tmul_add]
        ac_rfl)
      fun u v hu hv => by
        simp only [LinearMap.comp_apply, TensorProduct.tmul_add, map_add] at hu hv ⊢
        rw [hu, hv]) fun u v hu hv => by
      simp only [LinearMap.comp_apply, TensorProduct.add_tmul, map_add] at hu hv ⊢
      rw [hu, hv]

theorem lieTensor_pow (D₁ : Module.End R M₁) (D₂ : Module.End R M₂) (n : ℕ) :
    lieTensor D₁ D₂ ^ n = ∑ t ∈ Finset.range (n + 1),
      (n.choose t : R) • TensorProduct.map (D₁ ^ t) (D₂ ^ (n - t)) := by
  have hcomm : Commute (D₁.rTensor M₂) (D₂.lTensor M₁) := TensorProduct.ext' fun _ _ => rfl
  rw [lieTensor, hcomm.add_pow]
  refine Finset.sum_congr rfl fun t _ => TensorProduct.ext' fun x y => ?_
  have hr : (D₁.rTensor M₂) ^ t = (D₁ ^ t).rTensor M₂ := by
    simp [LinearMap.rTensor]
  have hl : (D₂.lTensor M₁) ^ (n - t) = (D₂ ^ (n - t)).lTensor M₁ := by
    simp [LinearMap.lTensor]
  rw [Module.End.mul_apply, Module.End.mul_apply, hr, hl,
    show ((n.choose t : ℕ) : Module.End R _) (x ⊗ₜ[R] y) = (n.choose t : R) • (x ⊗ₜ[R] y) from
      (Nat.cast_smul_eq_nsmul R (n.choose t) (x ⊗ₜ[R] y)).symm]
  simp

theorem lieTensor_pow_of_choose_eq_zero {q : ℕ} (hq : 1 ≤ q)
    (hchoose : ∀ k, 0 < k → k < q → (q.choose k : R) = 0)
    (D₁ : Module.End R M₁) (D₂ : Module.End R M₂) :
    lieTensor D₁ D₂ ^ q = lieTensor (D₁ ^ q) (D₂ ^ q) := by
  have hcomm : Commute (D₁.rTensor M₂) (D₂.lTensor M₁) := TensorProduct.ext' fun _ _ => rfl
  rw [lieTensor, hcomm.add_pow_eq_add_pow_of_choose_eq_zero (by omega)
    fun k h1 h2 => natCast_end_eq_zero_of_natCast_eq_zero (hchoose k h1 h2)]
  simp [lieTensor, LinearMap.rTensor, LinearMap.lTensor]

theorem lieTensor_shift_pow_eq_zero_of_choose {q a b : ℕ} (hq : 1 ≤ q)
    (hchoose : ∀ k, 0 < k → k < q → (q.choose k : R) = 0) (ha : a ≤ q) (hb : b ≤ q) :
    lieTensor (JordanBlock.shift R a) (JordanBlock.shift R b) ^ q = 0 := by
  rw [lieTensor_pow_of_choose_eq_zero hq hchoose,
    JordanBlock.shift_pow_eq_zero_of_le R ha, JordanBlock.shift_pow_eq_zero_of_le R hb]
  simp [lieTensor]

theorem _root_.TensorProduct.comm_map_sumGrade {κ : Type*} [AddCommMonoid κ]
    (G₁ : κ → Submodule R M₁) (G₂ : κ → Submodule R M₂) (d : κ) :
    (TensorProduct.sumGrade G₁ G₂ d).map (TensorProduct.comm R M₁ M₂).toLinearMap =
      TensorProduct.sumGrade G₂ G₁ d := by
  refine le_antisymm ((TensorProduct.map_sumGrade_le_iff G₁ G₂ d _ _).mpr
    fun a b hab x hx y hy => by
      simpa [add_comm] using hab ▸ add_comm a b ▸ TensorProduct.tmul_mem_sumGrade G₂ G₁ hy hx) ?_
  rintro z hz
  refine ⟨(TensorProduct.comm R M₁ M₂).symm z, ?_, (TensorProduct.comm R M₁ M₂).apply_symm_apply z⟩
  exact ((TensorProduct.map_sumGrade_le_iff G₂ G₁ d
      (TensorProduct.comm R M₁ M₂).symm.toLinearMap _).mpr fun a b hab x hx y hy => by
    simpa [add_comm] using hab ▸ add_comm a b ▸ TensorProduct.tmul_mem_sumGrade G₁ G₂ hy hx)
    ⟨z, hz, rfl⟩

theorem _root_.TensorProduct.congr_map_sumGrade {M₁' M₂' κ : Type*}
    [AddCommMonoid M₁'] [Module R M₁'] [AddCommMonoid M₂'] [Module R M₂'] [AddCommMonoid κ]
    {G₁ : κ → Submodule R M₁} {G₂ : κ → Submodule R M₂}
    {G₁' : κ → Submodule R M₁'} {G₂' : κ → Submodule R M₂'}
    (e₁ : M₁ ≃ₗ[R] M₁') (e₂ : M₂ ≃ₗ[R] M₂')
    (h₁ : ∀ μ, (G₁ μ).map e₁.toLinearMap = G₁' μ)
    (h₂ : ∀ μ, (G₂ μ).map e₂.toLinearMap = G₂' μ) (d : κ) :
    (TensorProduct.sumGrade G₁ G₂ d).map (TensorProduct.congr e₁ e₂).toLinearMap =
      TensorProduct.sumGrade G₁' G₂' d :=
  le_antisymm ((TensorProduct.map_sumGrade_le_iff G₁ G₂ d _ _).mpr fun a b hab x hx y hy => by
      simpa [TensorProduct.congr_tmul] using hab ▸ TensorProduct.tmul_mem_sumGrade G₁' G₂'
        (h₁ a ▸ ⟨x, hx, rfl⟩) (h₂ b ▸ ⟨y, hy, rfl⟩))
    fun z hz => ⟨(TensorProduct.congr e₁ e₂).symm z,
      ((TensorProduct.map_sumGrade_le_iff G₁' G₂' d
          (TensorProduct.congr e₁ e₂).symm.toLinearMap _).mpr fun a b hab x hx y hy => by
        obtain ⟨u, hu, rfl⟩ := h₁ a ▸ hx
        obtain ⟨v, hv, rfl⟩ := h₂ b ▸ hy
        simpa [TensorProduct.congr_symm, TensorProduct.congr_tmul] using
          hab ▸ TensorProduct.tmul_mem_sumGrade G₁ G₂ hu hv) ⟨z, hz, rfl⟩,
      (TensorProduct.congr e₁ e₂).apply_symm_apply z⟩

end SemiringTensor

section PiTensorDistrib

variable {R W ι : Type*} [CommRing R] [AddCommGroup W] [Module R W]
  [Fintype ι] {F : ι → Type*} [∀ i, AddCommGroup (F i)] [∀ i, Module R (F i)]

/-- Canonical isomorphism `(∀ i, F i) ⊗[R] W ≃ₗ[R] ∀ i, F i ⊗[R] W` for finite index sets. -/
noncomputable def tensorPiLeftEquiv : (∀ i, F i) ⊗[R] W ≃ₗ[R] ∀ i, F i ⊗[R] W :=
  ((TensorProduct.comm R (∀ i, F i) W).trans (tensorPiRightEquiv (R := R))).trans
    (LinearEquiv.piCongrRight fun i => TensorProduct.comm R W (F i))

theorem tensorPiLeftEquiv_comp_tensorMap (A : ∀ i, Module.End R (F i)) (B : Module.End R W) :
    tensorPiLeftEquiv.toLinearMap ∘ₗ TensorProduct.map (LinearMap.piMap A) B =
      LinearMap.piMap (fun i => TensorProduct.map (A i) B) ∘ₗ tensorPiLeftEquiv.toLinearMap :=
  TensorProduct.ext' fun _ _ => funext fun _ => by simp [tensorPiLeftEquiv, tensorPiRightEquiv]

theorem tensorPiLeftEquiv_comp_lieTensor (A : ∀ i, Module.End R (F i)) (B : Module.End R W) :
    tensorPiLeftEquiv.toLinearMap ∘ₗ lieTensor (LinearMap.piMap A) B =
      LinearMap.piMap (fun i => lieTensor (A i) B) ∘ₗ tensorPiLeftEquiv.toLinearMap :=
  TensorProduct.ext' fun _ _ => funext fun _ => by
    simp [tensorPiLeftEquiv, tensorPiRightEquiv, lieTensor]

theorem tensorPiLeftEquiv_comp_groupTensor (A : ∀ i, Module.End R (F i)) (B : Module.End R W) :
    tensorPiLeftEquiv.toLinearMap ∘ₗ groupTensor (LinearMap.piMap A) B =
      LinearMap.piMap (fun i => groupTensor (A i) B) ∘ₗ tensorPiLeftEquiv.toLinearMap := by
  rw [groupTensor, LinearMap.comp_add, tensorPiLeftEquiv_comp_lieTensor,
    tensorPiLeftEquiv_comp_tensorMap, ← LinearMap.add_comp]
  rfl

theorem tensorPiRightEquiv_comp_lieTensor (A : Module.End R W) (B : ∀ i, Module.End R (F i)) :
    tensorPiRightEquiv.toLinearMap ∘ₗ lieTensor A (LinearMap.piMap B) =
      LinearMap.piMap (fun i => lieTensor A (B i)) ∘ₗ tensorPiRightEquiv.toLinearMap :=
  TensorProduct.ext' fun _ _ => funext fun _ => by simp [tensorPiRightEquiv, lieTensor]

theorem tensorPiRightEquiv_map_sumGrade {κ : Type*} [AddCommMonoid κ]
    (G₁ : κ → Submodule R W) (G₂ : ∀ i, κ → Submodule R (F i)) (d : κ) :
    (TensorProduct.sumGrade G₁ (fun μ => Submodule.pi Set.univ fun i => G₂ i μ) d).map
        (tensorPiRightEquiv (R := R) (W := W) (F := F)).toLinearMap =
      Submodule.pi Set.univ fun i => TensorProduct.sumGrade G₁ (G₂ i) d := by
  classical
  refine le_antisymm ((TensorProduct.map_sumGrade_le_iff _ _ d _ _).mpr
    fun a b hab w hw f hf i _ => by
      simpa [tensorPiRightEquiv] using
        hab ▸ TensorProduct.tmul_mem_sumGrade G₁ (G₂ i) hw (hf i trivial))
    fun h hh => ⟨tensorPiRightEquiv.symm h, ?_, tensorPiRightEquiv.apply_symm_apply h⟩
  rw [show tensorPiRightEquiv.symm h = ∑ i : ι, (LinearMap.single R F i).lTensor W (h i) by
    simp [tensorPiRightEquiv]]
  refine Submodule.sum_mem _ fun i _ => ?_
  exact ((TensorProduct.map_sumGrade_le_iff G₁ (G₂ i) d ((LinearMap.single R F i).lTensor W) _).mpr
    fun a b hab w hw x hx => by
      have hsingle : Pi.single i x ∈ Submodule.pi Set.univ fun j => G₂ j b := fun j _ => by
        by_cases hj : j = i
        · subst hj
          simpa using hx
        · simp [Pi.single_eq_of_ne hj]
      simpa using hab ▸ TensorProduct.tmul_mem_sumGrade G₁
        (fun μ => Submodule.pi Set.univ fun j => G₂ j μ) hw hsingle) ⟨h i, hh i trivial, rfl⟩

theorem tensorPiLeftEquiv_map_sumGrade {κ : Type*} [AddCommMonoid κ]
    (G₁ : ∀ i, κ → Submodule R (F i)) (G₂ : κ → Submodule R W) (d : κ) :
    (TensorProduct.sumGrade (fun μ => Submodule.pi Set.univ fun i => G₁ i μ) G₂ d).map
        (tensorPiLeftEquiv (R := R) (F := F) (W := W)).toLinearMap =
      Submodule.pi Set.univ fun i => TensorProduct.sumGrade (G₁ i) G₂ d := by
  rw [show (tensorPiLeftEquiv (R := R) (F := F) (W := W)).toLinearMap =
      (LinearEquiv.piCongrRight fun i => TensorProduct.comm R W (F i)).toLinearMap ∘ₗ
        ((tensorPiRightEquiv (R := R) (W := W) (F := F)).toLinearMap ∘ₗ
          (TensorProduct.comm R (∀ i, F i) W).toLinearMap) from rfl,
    Submodule.map_comp, Submodule.map_comp, TensorProduct.comm_map_sumGrade,
    tensorPiRightEquiv_map_sumGrade]
  refine le_antisymm (by
    rintro _ ⟨h, hh, rfl⟩ i _
    change (TensorProduct.comm R W (F i)) (h i) ∈ TensorProduct.sumGrade (G₁ i) G₂ d
    rw [← TensorProduct.comm_map_sumGrade]
    exact ⟨h i, hh i trivial, rfl⟩) fun g hg => ?_
  refine ⟨fun i => (TensorProduct.comm R W (F i)).symm (g i), fun i _ => ?_, funext fun i => by
    simp⟩
  have hgi : g i ∈ TensorProduct.sumGrade (G₁ i) G₂ d := hg i trivial
  rw [← TensorProduct.comm_map_sumGrade] at hgi
  rcases hgi with ⟨x, hx, hxe⟩
  simpa [← hxe] using hx

end PiTensorDistrib

/-- Over any `[Field K]`, `groupTensor A B` and `lieTensor A B` are conjugate whenever `A` is
nilpotent (on finite-dimensional `V₁`) and `IsUnit (1 + B)`. -/
theorem exists_equiv_groupTensor_lieTensor {K V₁ V₂ : Type*} [Field K]
    [AddCommGroup V₁] [Module K V₁] [Module.Finite K V₁]
    [AddCommGroup V₂] [Module K V₂]
    {A : Module.End K V₁} {B : Module.End K V₂} (hA : IsNilpotent A) (hB : IsUnit (1 + B)) :
    ∃ e : (V₁ ⊗[K] V₂) ≃ₗ[K] (V₁ ⊗[K] V₂),
      e.toLinearMap ∘ₗ groupTensor A B = lieTensor A B ∘ₗ e.toLinearMap := by
  obtain ⟨n, hn⟩ := hA
  obtain ⟨m, d, _, eA, heA⟩ := JordanBlock.exists_jordanDecomposition hn
  let e₁ : (V₁ ⊗[K] V₂) ≃ₗ[K] ∀ i : Fin m, (Fin (d i) → K) ⊗[K] V₂ :=
    (TensorProduct.congr eA (LinearEquiv.refl K V₂)).trans tensorPiLeftEquiv
  let e₂ : (∀ i : Fin m, (Fin (d i) → K) ⊗[K] V₂) ≃ₗ[K]
      ∀ i : Fin m, (Fin (d i) → K) ⊗[K] V₂ :=
    LinearEquiv.piCongrRight fun i => groupTensorShiftEquivLie (d i) hB
  have hgrp : e₁.toLinearMap ∘ₗ groupTensor A B =
      LinearMap.piMap (fun i => groupTensor (JordanBlock.shift K (d i)) B) ∘ₗ e₁.toLinearMap :=
    trans_intertwine (tensorMap_comp_groupTensor heA rfl) (tensorPiLeftEquiv_comp_groupTensor _ _)
  have hlie : e₁.toLinearMap ∘ₗ lieTensor A B =
      LinearMap.piMap (fun i => lieTensor (JordanBlock.shift K (d i)) B) ∘ₗ e₁.toLinearMap :=
    trans_intertwine (tensorMap_comp_lieTensor heA rfl) (tensorPiLeftEquiv_comp_lieTensor _ _)
  have hmid : e₂.toLinearMap ∘ₗ
      LinearMap.piMap (fun i => groupTensor (JordanBlock.shift K (d i)) B) =
      LinearMap.piMap (fun i => lieTensor (JordanBlock.shift K (d i)) B) ∘ₗ e₂.toLinearMap :=
    LinearMap.ext fun f => funext fun i =>
      LinearMap.congr_fun (groupTensorShiftEquivLie_intertwine (d i) hB) (f i)
  exact ⟨(e₁.trans e₂).trans e₁.symm,
    trans_intertwine (trans_intertwine hgrp hmid) (symm_comp_eq_comp_symm hlie)⟩

section GridShiftAndKernel

variable (R : Type*) [CommRing R]

/-- Coordinate model of `lieTensor (shift R a) (shift R b)` on `Fin a × Fin b → R`. -/
def gridShift (a b : ℕ) : Module.End R (Fin a × Fin b → R) where
  toFun f p :=
    (if h : 0 < p.1.1 then f (⟨p.1.1 - 1, by omega⟩, p.2) else 0) +
    (if h : 0 < p.2.1 then f (p.1, ⟨p.2.1 - 1, by omega⟩) else 0)
  map_add' u v := funext fun p => by
    dsimp only [Pi.add_apply]
    split_ifs <;> ring
  map_smul' r v := funext fun p => by
    dsimp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> ring

theorem funTensorEquiv_comp_lieTensor (a b : ℕ) :
    (JordanBlock.funTensorEquiv R (Fin a) (Fin b)).toLinearMap ∘ₗ
        lieTensor (JordanBlock.shift R a) (JordanBlock.shift R b) =
      gridShift R a b ∘ₗ (JordanBlock.funTensorEquiv R (Fin a) (Fin b)).toLinearMap :=
  TensorProduct.ext' fun v w => funext fun ⟨i, j⟩ => by
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, lieTensor, LinearMap.add_apply,
      LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, map_add, JordanBlock.funTensorEquiv,
      LinearEquiv.trans_apply, TensorProduct.comm_tmul, LinearEquiv.coe_mk, LinearMap.coe_mk,
      AddHom.coe_mk, gridShift]
    simp [JordanBlock.shift_apply]

theorem funTensorEquiv_tensorMap_shift_pow (a b s t : ℕ) (f : Fin a × Fin b → R)
    (p : Fin a × Fin b) :
    JordanBlock.funTensorEquiv R (Fin a) (Fin b)
        (TensorProduct.map (JordanBlock.shift R a ^ s) (JordanBlock.shift R b ^ t)
          ((JordanBlock.funTensorEquiv R (Fin a) (Fin b)).symm f)) p =
      if h : s ≤ p.1.1 ∧ t ≤ p.2.1 then
        f (⟨p.1.1 - s, by omega⟩, ⟨p.2.1 - t, by omega⟩) else 0 := by
  obtain ⟨z, rfl⟩ := (JordanBlock.funTensorEquiv R (Fin a) (Fin b)).surjective f
  rw [(JordanBlock.funTensorEquiv R (Fin a) (Fin b)).symm_apply_apply]
  refine TensorProduct.inductionOn z (fun v w => ?_) fun u v hu hv => by
    simp only [map_add, Pi.add_apply] at hu hv ⊢
    rw [hu, hv]
    split_ifs <;> ring
  by_cases hs : s ≤ p.1.1 <;> by_cases ht : t ≤ p.2.1 <;>
    simp [JordanBlock.funTensorEquiv, JordanBlock.shift_pow_apply, hs, ht]

/-- Kernel identification `ker (gridShift R a b) ≃ₗ[R] (Fin a → R)` when `a ≤ b`. -/
def kerGridShiftEquiv {a b : ℕ} (hab : a ≤ b) :
    ↥(LinearMap.ker (gridShift R a b)) ≃ₗ[R] (Fin a → R) where
  toFun f t := f.1 (t, ⟨b - 1, by have := t.isLt; omega⟩)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun c :=
    ⟨fun p => if h : b - 1 ≤ p.1.1 + p.2.1 then
        (-1 : R) ^ (b - 1 - p.2.1) * c ⟨p.1.1 + p.2.1 - (b - 1), by omega⟩ else 0,
     LinearMap.mem_ker.mpr <| funext fun ⟨i, j⟩ => by
       dsimp only [gridShift, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply]
       by_cases hsum : b ≤ i.1 + j.1
       · simp only [show 0 < i.1 by omega, show 0 < j.1 by omega, ↓reduceDIte,
           show b - 1 ≤ i.1 - 1 + j.1 by omega, show b - 1 ≤ i.1 + (j.1 - 1) by omega,
           show (⟨i.1 - 1 + j.1 - (b - 1), by omega⟩ : Fin a) =
             ⟨i.1 + (j.1 - 1) - (b - 1), by omega⟩ from
               Fin.ext (show i.1 - 1 + j.1 - (b - 1) = i.1 + (j.1 - 1) - (b - 1) by omega),
           show b - 1 - (j.1 - 1) = (b - 1 - j.1) + 1 by omega, pow_succ]
         ring
       · split_ifs <;> first | omega | simp⟩
  right_inv c := funext fun t => by
    have := t.isLt
    simp only [show b - 1 ≤ t.1 + (b - 1) by omega, ↓reduceDIte, Nat.sub_self, pow_zero, one_mul]
    exact congrArg c (Fin.ext (show t.1 + (b - 1) - (b - 1) = t.1 by omega))
  left_inv := fun ⟨f, hf⟩ => Subtype.ext <| funext fun ⟨i, j⟩ => by
    have hb0 : 0 < b := Nat.zero_lt_of_lt j.isLt
    suffices ∀ d, ∀ (i' : Fin a) (j' : Fin b), b - 1 - j'.1 = d →
        (if h : b - 1 ≤ i'.1 + j'.1 then
          (-1 : R) ^ (b - 1 - j'.1) * f (⟨i'.1 + j'.1 - (b - 1), by omega⟩, ⟨b - 1, by omega⟩)
        else 0) = f (i', j') from this (b - 1 - j.1) i j rfl
    intro d
    induction d with
    | zero =>
      intro i' j' hd
      have hj' : j' = ⟨b - 1, by omega⟩ := Fin.ext (show j'.1 = b - 1 by omega)
      rw [hj']
      simp only [show b - 1 ≤ i'.1 + (b - 1) by omega, ↓reduceDIte, Nat.sub_self, pow_zero, one_mul]
      exact congrArg (fun x => f (x, ⟨b - 1, by omega⟩))
        (Fin.ext (show i'.1 + (b - 1) - (b - 1) = i'.1 by omega))
    | succ d ih =>
      intro i' j' hd
      let j1 : Fin b := ⟨j'.1 + 1, by omega⟩
      have hj1 : j1.1 = j'.1 + 1 := rfl
      have h0 := congrFun (LinearMap.mem_ker.mp hf) (i', j1)
      simp only [gridShift, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply,
        show 0 < j1.1 by omega, ↓reduceDIte,
        show (⟨j1.1 - 1, by omega⟩ : Fin b) = j' from Fin.ext rfl] at h0
      by_cases hi' : 0 < i'.1
      · simp only [hi', ↓reduceDIte] at h0
        rw [eq_neg_of_add_eq_zero_right h0, ← ih ⟨i'.1 - 1, by omega⟩ j1 (by omega)]
        have hiff : b - 1 ≤ i'.1 + j'.1 ↔ b - 1 ≤ i'.1 - 1 + j1.1 := by omega
        by_cases hs : b - 1 ≤ i'.1 + j'.1
        · rw [dite_eq_left hs, dite_eq_left (hiff.mp hs),
            show (⟨i'.1 + j'.1 - (b - 1), by omega⟩ : Fin a) =
              ⟨i'.1 - 1 + j1.1 - (b - 1), by omega⟩ from
                Fin.ext (show i'.1 + j'.1 - (b - 1) = i'.1 - 1 + j1.1 - (b - 1) by omega),
            show b - 1 - j'.1 = (b - 1 - j1.1) + 1 by omega, pow_succ]
          ring
        · rw [dite_eq_right hs, dite_eq_right (mt hiff.mpr hs), neg_zero]
      · simp only [hi', ↓reduceDIte, zero_add] at h0
        rw [h0, dite_eq_right (by omega)]

/-- Canonical kernel identification
`ker (lieTensor (shift R a) (shift R b)) ≃ₗ[R] (Fin (min a b) → R)`
over an arbitrary `[CommRing R]` for all `a, b : ℕ`. -/
noncomputable def kerLieTensorShiftEquiv (a b : ℕ) :
    ↥(LinearMap.ker (lieTensor (JordanBlock.shift R a) (JordanBlock.shift R b))) ≃ₗ[R]
      (Fin (min a b) → R) := by
  by_cases hab : a ≤ b
  · exact ((kerEquiv (JordanBlock.funTensorEquiv R (Fin a) (Fin b))
      (funTensorEquiv_comp_lieTensor R a b)).trans (kerGridShiftEquiv R hab)).trans
      (LinearEquiv.funCongrLeft R R (finCongr (min_eq_left hab)))
  · have hba : b ≤ a := by omega
    let e := (TensorProduct.comm R (Fin a → R) (Fin b → R)).trans
      (JordanBlock.funTensorEquiv R (Fin b) (Fin a))
    exact ((kerEquiv e
      (trans_intertwine (comm_comp_lieTensor (JordanBlock.shift R a) (JordanBlock.shift R b))
        (funTensorEquiv_comp_lieTensor R b a))).trans (kerGridShiftEquiv R hba)).trans
      (LinearEquiv.funCongrLeft R R (finCongr (min_eq_right hba)))

end GridShiftAndKernel

section FinrankHelpers

theorem finrank_ker_lieTensor_shift {K : Type*} [Field K] (a b : ℕ) :
    Module.finrank K
        ↥(LinearMap.ker (lieTensor (JordanBlock.shift K a) (JordanBlock.shift K b))) = min a b := by
  rw [(kerLieTensorShiftEquiv K a b).finrank_eq, Module.finrank_fin_fun]

theorem finrank_bottomLayer_add_two_mul_range_pow {K V : Type*} [DivisionRing K]
    [AddCommGroup V] [Module K V] [Module.Finite K V] (N : Module.End K V) (s : ℕ) :
    Module.finrank K (BottomLayer N s) + 2 * Module.finrank K ↥(LinearMap.range (N ^ (s + 1))) =
      Module.finrank K ↥(LinearMap.range (N ^ s)) +
        Module.finrank K ↥(LinearMap.range (N ^ (s + 2))) := by
  have hr := (Module.AdditiveInvariant.rank K).bottomLayer_add_two_nsmul_range_pow N s
  have hfin := Module.rank_lt_aleph0 K V
  have hltR : Module.rank K ↥(LinearMap.range (N ^ s)) +
      Module.rank K ↥(LinearMap.range (N ^ (s + 2))) < Cardinal.aleph0 :=
    Cardinal.add_lt_aleph0 (lt_of_le_of_lt (Submodule.rank_le _) hfin)
      (lt_of_le_of_lt (Submodule.rank_le _) hfin)
  have hltL : Module.rank K (BottomLayer N s) +
      2 • Module.rank K ↥(LinearMap.range (N ^ (s + 1))) < Cardinal.aleph0 := hr.symm ▸ hltR
  have hnat := congrArg Cardinal.toNat hr
  simp only [Module.AdditiveInvariant.rank_eval] at hnat
  rw [Cardinal.toNat_add (lt_of_le_of_lt le_self_add hltL) (lt_of_le_of_lt le_add_self hltL),
    Cardinal.toNat_nsmul,
    Cardinal.toNat_add (lt_of_le_of_lt le_self_add hltR) (lt_of_le_of_lt le_add_self hltR)] at hnat
  exact hnat

theorem finrank_le_finrank_range_of_conj_comp_injective {K V V' W : Type*} [DivisionRing K]
    [AddCommGroup V] [Module K V] [AddCommGroup V'] [Module K V'] [Module.Finite K V']
    [AddCommGroup W] [Module K W]
    {A : Module.End K V} {B : Module.End K V'} (e : V ≃ₗ[K] V')
    (he : e.toLinearMap ∘ₗ A = B ∘ₗ e.toLinearMap) (Φ : W →ₗ[K] V')
    (hinj : Function.Injective (B ∘ₗ Φ).rangeRestrict) :
    Module.finrank K W ≤ Module.finrank K ↥(LinearMap.range A) := by
  rw [(rangeEquiv e he).finrank_eq]
  exact (LinearMap.finrank_le_finrank_of_injective hinj).trans
    (Submodule.finrank_mono (LinearMap.range_comp_le_range Φ B))

end FinrankHelpers

section FreeTensor

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {D : Module.End R M}
  {n : ℕ} (hD : D ^ n = 0) (hn : 1 ≤ n) (hchoose : ∀ k, 0 < k → k < n → (n.choose k : R) = 0)
include hD hn hchoose

/-- Ring-level `IsFreeNilpotent` closure of `lieTensor (shift R n) D` for any `1 ≤ n` with
vanishing middle binomials and `D ^ n = 0` on an arbitrary `R`-module `M`. -/
theorem isFreeNilpotent_lieTensor_shift_left :
    IsFreeNilpotent (lieTensor (JordanBlock.shift R n) D) n := by
  let e := (TensorProduct.comm R (Fin n → R) M).trans (TensorProduct.piScalarRight R R M (Fin n))
  have he_lie : ∀ u (i : Fin n), e (lieTensor (JordanBlock.shift R n) D u) i =
      (if h : 0 < i.1 then e u ⟨i.1 - 1, by omega⟩ else 0) + D (e u i) := fun u i =>
    TensorProduct.inductionOn u (fun f m => by
      simp [e, lieTensor, JordanBlock.shift_apply]) fun _ _ h₁ h₂ => by
        simp only [map_add, Pi.add_apply, h₁, h₂]
        split_ifs <;> abel
  refine (isFreeNilpotent_iff_pow_and_ker_le_range _ n).mpr
    ⟨by rw [lieTensor_pow_of_choose_eq_zero hn hchoose, JordanBlock.shift_pow_self, hD]
        simp [lieTensor], fun u hu => ?_⟩
  have hback : ∀ (d : ℕ) (i : Fin n), n - 1 - i.1 = d →
      e u i = (-1 : R) ^ d • (D ^ d) (e u ⟨n - 1, by omega⟩) := fun d => by
    induction d with
    | zero =>
      exact fun i hi => by simp [show i = ⟨n - 1, by omega⟩ from Fin.ext (by dsimp; omega)]
    | succ d ih =>
      intro i hi
      have hstep := he_lie u ⟨i.1 + 1, by omega⟩
      rw [LinearMap.mem_ker.mp hu, map_zero, Pi.zero_apply] at hstep
      simp only [Nat.succ_pos, ↓reduceDIte, Nat.add_sub_cancel] at hstep
      rw [eq_neg_of_add_eq_zero_left hstep.symm, ih ⟨i.1 + 1, by omega⟩ (by dsimp; omega),
        map_smul, ← Module.End.mul_apply, ← pow_succ', ← neg_smul, ← neg_one_mul, ← pow_succ']
  refine ⟨Pi.single ⟨0, hn⟩ (1 : R) ⊗ₜ[R] e u ⟨n - 1, by omega⟩, e.injective <| funext fun i => ?_⟩
  rw [lieTensor_pow, LinearMap.sum_apply, map_sum, Finset.sum_apply, Nat.sub_add_cancel hn,
    Finset.sum_eq_single i.1]
  · simp only [LinearMap.smul_apply, TensorProduct.map_tmul, map_smul, Pi.smul_apply, e,
      LinearEquiv.trans_apply, TensorProduct.comm_tmul, TensorProduct.piScalarRight_apply,
      TensorProduct.piScalarRightHom_tmul, JordanBlock.shift_pow_single, zero_add, i.2,
      ↓reduceDIte, Fin.eta, Pi.single_eq_same, one_smul,
      ← Nat.choose_symm (Nat.le_sub_one_of_lt i.2),
      natCast_choose_sub_one_eq_neg_one_pow hn hchoose (j := n - 1 - i.1) (by omega),
      hback (n - 1 - i.1) i rfl]
  · exact fun k hk hne => by
      simp [e, JordanBlock.shift_pow_single, Finset.mem_range.mp hk, Pi.single_apply, Fin.ext_iff,
        show i.1 ≠ k by omega]
  · exact fun hnot => absurd (Finset.mem_range.mpr i.2) hnot

/-- Ring-level `IsFreeNilpotent` closure of `groupTensor (shift R n) D`. -/
theorem isFreeNilpotent_groupTensor_shift_left :
    IsFreeNilpotent (groupTensor (JordanBlock.shift R n) D) n :=
  (isFreeNilpotent_iff_of_equiv (groupTensorShiftEquivLie n (IsNilpotent.isUnit_one_add ⟨n, hD⟩))
    (groupTensorShiftEquivLie_intertwine n _)).mpr
    (isFreeNilpotent_lieTensor_shift_left hD hn hchoose)

end FreeTensor

section FieldFreeTensor

variable {K V₁ V₂ : Type*} [Field K] [AddCommGroup V₁] [Module K V₁]
  [AddCommGroup V₂] [Module K V₂] {D₁ : Module.End K V₁} {D₂ : Module.End K V₂}
  {n : ℕ} (hn : 1 ≤ n) (hchoose : ∀ k, 0 < k → k < n → (n.choose k : K) = 0)
include hn hchoose

theorem IsFreeNilpotent.groupTensor_left [Module.Finite K V₁]
    (h₁ : IsFreeNilpotent D₁ n) (h₂ : D₂ ^ n = 0) : IsFreeNilpotent (groupTensor D₁ D₂) n := by
  obtain ⟨m, d, hd, e, he⟩ := JordanBlock.exists_jordanDecomposition h₁.pow_eq_zero
  have hfree_pi := (isFreeNilpotent_piMap_iff _ n).mp ((isFreeNilpotent_iff_of_equiv e he).mp h₁)
  have hdn : ∀ i, d i = n := fun i => le_antisymm (hd i).2 <| not_lt.mp fun hlt =>
    zero_ne_one <| (JordanBlock.bottomLayerEquiv K (hd i).1).symm.injective <|
      @Subsingleton.elim _ (((isFreeNilpotent_iff_subsingleton_bottomLayer _ n).mp
        (hfree_pi i)).2 (d i - 1) (by have := (hd i).1; omega)) _ _
  let eq := (TensorProduct.congr e (LinearEquiv.refl K V₂)).trans tensorPiLeftEquiv
  exact (isFreeNilpotent_iff_of_equiv eq
      (trans_intertwine (tensorMap_comp_groupTensor he (by simp : _ ∘ₗ D₂ = D₂ ∘ₗ _))
        (tensorPiLeftEquiv_comp_groupTensor _ _))).mpr
    ((isFreeNilpotent_piMap_iff _ n).mpr fun i => by
      rw [hdn i]
      exact isFreeNilpotent_groupTensor_shift_left h₂ hn hchoose)

theorem IsFreeNilpotent.groupTensor_right [Module.Finite K V₂]
    (h₁ : D₁ ^ n = 0) (h₂ : IsFreeNilpotent D₂ n) : IsFreeNilpotent (groupTensor D₁ D₂) n :=
  (isFreeNilpotent_iff_of_equiv (TensorProduct.comm K V₁ V₂) (comm_comp_groupTensor D₁ D₂)).mpr
    (h₂.groupTensor_left hn hchoose h₁)

end FieldFreeTensor

end Module.End
