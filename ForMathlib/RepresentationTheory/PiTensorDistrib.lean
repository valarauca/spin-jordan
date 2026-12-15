/-
Copyright (c) 2026 Spin-Jordan Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ForMathlib.LinearAlgebra.End.GradedJordanNormalForm
import ForMathlib.LinearAlgebra.End.JordanBlockLieTensor
import ForMathlib.LinearAlgebra.ExteriorAlgebra.DerivPower
import ForMathlib.RepresentationTheory.CoinvariantRetract

/-!
# Heterogeneous `PiTensorProduct` Peel and Tensor Distributivity

Over an arbitrary `[CommSemiring R]`:
* `PiTensorProduct.optionEquiv`: peels one factor off `⨂ i : Option ι, M i`.
* `PiTensorProduct.sigmaEquiv`: dependent `Sigma`-indexed associativity
  `(⨂ p : Σ i : ι₁, ι₂ i, M p) ≃ₗ[R] ⨂ i : ι₁, ⨂ j : ι₂ i, M ⟨i, j⟩`.
* `PiTensorProduct.tensorDistrib`: finite tensor-product distributivity
  `⨂ i : ι, (M₁ i ⊗ M₂ i) ≃ₗ[R] (⨂ i : ι, M₁ i) ⊗ (⨂ i : ι, M₂ i)` proved via `optionEquiv`.
* `PiTensorProduct.reindexRepresentationTensorDistrib`: permutation-representation equivalence
  `(V ⊗ W)^{⊗ ι} ≃ V^{⊗ ι} ⊗ W^{⊗ ι}`.
-/

open scoped TensorProduct

namespace PiTensorProduct

section OptionPeel

variable (R : Type*) [CommSemiring R] {ι : Type*} (M : Option ι → Type*)
  [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)]

private abbrev optionEquivSumUnit (ι : Type*) : Option ι ≃ ι ⊕ Unit :=
  ⟨Option.rec (Sum.inr ()) Sum.inl, Sum.elim some fun _ => none,
    fun o => by cases o <;> rfl, fun s => by cases s <;> rfl⟩

/-- Heterogeneous peel equivalence `(⨂ i : Option ι, M i) ≃ₗ[R] (⨂ i : ι, M (some i)) ⊗ M none`. -/
noncomputable def optionEquiv :
    (⨂[R] i : Option ι, M i) ≃ₗ[R] (⨂[R] i : ι, M (some i)) ⊗[R] M none :=
  let e := optionEquivSumUnit ι
  (PiTensorProduct.reindex R M e).trans
    ((PiTensorProduct.tmulEquivDep R (fun s => M (e.symm s))).symm.trans
      (TensorProduct.congr (LinearEquiv.refl R _) (PiTensorProduct.subsingletonEquiv ())))

@[simp]
theorem tmulEquivDep_symm_tprod {ι₁ ι₂ : Type*} (R : Type*) [CommSemiring R]
    {N : ι₁ ⊕ ι₂ → Type*} [∀ i, AddCommMonoid (N i)] [∀ i, Module R (N i)]
    (x : ∀ i : ι₁ ⊕ ι₂, N i) :
    (PiTensorProduct.tmulEquivDep R N).symm (PiTensorProduct.tprod R x) =
      PiTensorProduct.tprod R (fun i₁ => x (Sum.inl i₁)) ⊗ₜ[R]
        PiTensorProduct.tprod R (fun i₂ => x (Sum.inr i₂)) :=
  (PiTensorProduct.tmulEquivDep R N).injective <| by
    rw [LinearEquiv.apply_symm_apply, PiTensorProduct.tmulEquivDep_apply]
    exact congrArg (PiTensorProduct.tprod R) (funext fun s => by cases s <;> rfl)

@[simp]
theorem optionEquiv_tprod (x : ∀ i : Option ι, M i) :
    optionEquiv R M (PiTensorProduct.tprod R x) =
      PiTensorProduct.tprod R (fun i : ι => x (some i)) ⊗ₜ[R] x none := by
  simp only [optionEquiv, LinearEquiv.trans_apply, PiTensorProduct.reindex_tprod,
    tmulEquivDep_symm_tprod]
  exact (TensorProduct.congr_tmul _ _ _ _).trans <|
    congrArg₂ (· ⊗ₜ[R] ·) rfl
      (PiTensorProduct.subsingletonEquiv_apply_tprod () (fun _ : Unit => x none))

@[simp]
theorem optionEquiv_symm_tmul_tprod (x : ∀ i : ι, M (some i)) (y : M none) :
    (optionEquiv R M).symm (PiTensorProduct.tprod R x ⊗ₜ[R] y) =
      PiTensorProduct.tprod R (Option.rec y x) :=
  (optionEquiv R M).injective <| by simp

theorem optionEquiv_map {N : Option ι → Type*} [∀ i, AddCommMonoid (N i)] [∀ i, Module R (N i)]
    (f : ∀ i : Option ι, M i →ₗ[R] N i) :
    (optionEquiv R N).toLinearMap ∘ₗ PiTensorProduct.map f =
      TensorProduct.map (PiTensorProduct.map fun i : ι => f (some i)) (f none) ∘ₗ
        (optionEquiv R M).toLinearMap :=
  PiTensorProduct.ext <| MultilinearMap.ext fun x => by simp

theorem optionEquiv_comp_deriv [Fintype ι] [DecidableEq ι]
    (N : ∀ i : Option ι, Module.End R (M i)) :
    (optionEquiv R M).toLinearMap ∘ₗ PiTensorProduct.deriv N =
      Module.End.lieTensor (PiTensorProduct.deriv fun i => N (some i)) (N none) ∘ₗ
        (optionEquiv R M).toLinearMap :=
  PiTensorProduct.ext <| MultilinearMap.ext fun x => by
    simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
      PiTensorProduct.deriv_tprod, Fintype.sum_option, map_add, map_sum, optionEquiv_tprod,
      Module.End.lieTensor, LinearMap.add_apply, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul,
      TensorProduct.sum_tmul, Function.update_self, add_comm]
    refine congrArg₂ (· + ·)
      (congrArg (· ⊗ₜ[R] N none (x none)) (congrArg (PiTensorProduct.tprod R) (funext fun i => by
        simp)))
      (Finset.sum_congr rfl fun i _ => congrArg₂ (· ⊗ₜ[R] ·)
        (congrArg (PiTensorProduct.tprod R) (funext fun j => by
          rcases eq_or_ne j i with rfl | hj <;> simp [*])) (by simp))

theorem optionEquiv_map_sumGrade {κ : Type*} [Fintype ι] [AddCommMonoid κ]
    (G : ∀ i : Option ι, κ → Submodule R (M i)) (d : κ) :
    (PiTensorProduct.sumGrade G d).map (optionEquiv R M).toLinearMap =
      TensorProduct.sumGrade (PiTensorProduct.sumGrade fun i => G (some i)) (G none) d := by
  refine le_antisymm ?_ fun w hw => ?_
  · refine (PiTensorProduct.map_sumGrade_le_iff G d _ _).mpr fun p hp x hx => ?_
    rw [LinearEquiv.coe_coe, optionEquiv_tprod]
    rw [Fintype.sum_option, add_comm] at hp
    exact hp ▸ TensorProduct.tmul_mem_sumGrade _ _
      (PiTensorProduct.tprod_mem_sumGrade _ (fun i => p (some i)) _ fun i => hx (some i)) (hx none)
  · refine ⟨(optionEquiv R M).symm w, ?_, (optionEquiv R M).apply_symm_apply w⟩
    refine ((TensorProduct.map_sumGrade_le_iff _ _ d
      (optionEquiv R M).symm.toLinearMap (PiTensorProduct.sumGrade G d)).mpr
      fun d₁ d₂ hd z hz y hy => ?_) ⟨w, hw, rfl⟩
    let f : (⨂[R] i : ι, M (some i)) →ₗ[R] (⨂[R] i : Option ι, M i) :=
      (optionEquiv R M).symm.toLinearMap ∘ₗ
        (TensorProduct.mk R (⨂[R] i : ι, M (some i)) (M none)).flip y
    refine ((PiTensorProduct.map_sumGrade_le_iff (fun i => G (some i)) d₁ f _).mpr
      fun p hp x hx => ?_) ⟨z, hz, rfl⟩
    simp only [f, LinearMap.comp_apply, LinearMap.flip_apply, TensorProduct.mk_apply,
      LinearEquiv.coe_coe, optionEquiv_symm_tmul_tprod]
    let q : Option ι → κ := Option.elim' d₂ p
    have hp' : ∑ o : Option ι, q o = d := by
      rw [Fintype.sum_option]
      simpa [q, add_comm, hd] using congrArg (· + d₂) hp
    rw [← hp']
    exact PiTensorProduct.tprod_mem_sumGrade G q (Option.rec y x) fun o => by
      cases o with
      | none => exact hy
      | some i => exact hx i

theorem _root_.IsNilpotent.piTensorProduct_deriv {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : ι → Type*} [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)]
    {N : ∀ i, Module.End R (M i)} (hN : ∀ i, IsNilpotent (N i)) :
    IsNilpotent (PiTensorProduct.deriv N) := by
  have hnil : ∀ i, IsNilpotent (PiTensorProduct.singleMap N i) := fun i => by
    obtain ⟨m, hm⟩ := hN i
    refine ⟨m, ?_⟩
    rw [PiTensorProduct.singleMap_pow]
    refine PiTensorProduct.ext <| MultilinearMap.ext fun x => ?_
    simp only [LinearMap.compMultilinearMap_apply, LinearMap.zero_apply,
      PiTensorProduct.singleMap, PiTensorProduct.map_tprod]
    exact MultilinearMap.map_coord_zero _ i (by simp [hm])
  rw [PiTensorProduct.deriv_eq_sum_singleMap]
  exact Finset.induction_on (Finset.univ : Finset ι) IsNilpotent.zero fun a s ha ih => by
    rw [Finset.sum_insert ha]
    exact (Commute.sum_right s _ _ fun j _ =>
      PiTensorProduct.singleMap_commute N a j).isNilpotent_add (hnil a) ih

end OptionPeel

section TensorDistrib

variable (R : Type*) [CommSemiring R] {ι : Type*} (M₁ M₂ : ι → Type*)
  [∀ i, AddCommMonoid (M₁ i)] [∀ i, Module R (M₁ i)]
  [∀ i, AddCommMonoid (M₂ i)] [∀ i, Module R (M₂ i)]

/-- Canonical map `(⨂_i M₁ i) ⊗ (⨂_i M₂ i) →ₗ[R] ⨂_i (M₁ i ⊗ M₂ i)`. -/
noncomputable def tensorDistribSymm :
    (⨂[R] i : ι, M₁ i) ⊗[R] (⨂[R] i : ι, M₂ i) →ₗ[R] (⨂[R] i : ι, M₁ i ⊗[R] M₂ i) := by
  have hR [DecidableEq ι] (x : ∀ i, M₁ i) (y : ∀ i, M₂ i) (i : ι) (z : M₂ i) :
      (fun j => x j ⊗ₜ[R] Function.update y i z j) =
        Function.update (fun j => x j ⊗ₜ[R] y j) i (x i ⊗ₜ[R] z) :=
    funext fun j => by rcases eq_or_ne j i with rfl | hj <;> simp [*]
  have hL [DecidableEq ι] (x : ∀ i, M₁ i) (y : ∀ i, M₂ i) (i : ι) (z : M₁ i) :
      (fun j => Function.update x i z j ⊗ₜ[R] y j) =
        Function.update (fun j => x j ⊗ₜ[R] y j) i (z ⊗ₜ[R] y i) :=
    funext fun j => by rcases eq_or_ne j i with rfl | hj <;> simp [*]
  exact TensorProduct.lift <| PiTensorProduct.lift
    { toFun := fun x => PiTensorProduct.lift
        { toFun := fun y => PiTensorProduct.tprod R fun i => x i ⊗ₜ[R] y i
          map_update_add' := fun y i a b => by
            simp only [hR, TensorProduct.tmul_add, MultilinearMap.map_update_add]
          map_update_smul' := fun y i r a => by
            simp only [hR, TensorProduct.tmul_smul, MultilinearMap.map_update_smul] }
      map_update_add' := fun x i a b => PiTensorProduct.ext <| MultilinearMap.ext fun y => by
        simp only [LinearMap.compMultilinearMap_apply, LinearMap.add_apply,
          PiTensorProduct.lift.tprod, MultilinearMap.coe_mk, hL, TensorProduct.add_tmul,
          MultilinearMap.map_update_add]
      map_update_smul' := fun x i r a => PiTensorProduct.ext <| MultilinearMap.ext fun y => by
        simp only [LinearMap.compMultilinearMap_apply, LinearMap.smul_apply,
          PiTensorProduct.lift.tprod, MultilinearMap.coe_mk, hL, ← TensorProduct.smul_tmul',
          MultilinearMap.map_update_smul] }

@[simp]
theorem tensorDistribSymm_tmul_tprod (x : ∀ i, M₁ i) (y : ∀ i, M₂ i) :
    tensorDistribSymm R M₁ M₂ (PiTensorProduct.tprod R x ⊗ₜ[R] PiTensorProduct.tprod R y) =
      PiTensorProduct.tprod R fun i => x i ⊗ₜ[R] y i := by
  simp [tensorDistribSymm]

theorem tensorDistribSymm_bijective [Finite ι] :
    Function.Bijective (tensorDistribSymm R M₁ M₂) := by
  have : Fintype ι := Fintype.ofFinite ι
  revert M₁ M₂
  refine Fintype.induction_empty_option ?_ ?_ ?_ ι
  · intro α β _ e ih M₁ M₂ _ _ _ _
    have hcomp : tensorDistribSymm R M₁ M₂ =
        (PiTensorProduct.reindex R (fun i => M₁ i ⊗[R] M₂ i) e.symm).symm.toLinearMap ∘ₗ
          tensorDistribSymm R (fun a => M₁ (e a)) (fun a => M₂ (e a)) ∘ₗ
          (TensorProduct.congr (PiTensorProduct.reindex R M₁ e.symm)
            (PiTensorProduct.reindex R M₂ e.symm)).toLinearMap :=
      TensorProduct.ext <| PiTensorProduct.ext <| MultilinearMap.ext fun x =>
        PiTensorProduct.ext <| MultilinearMap.ext fun y => by
          change tensorDistribSymm R M₁ M₂
              (PiTensorProduct.tprod R x ⊗ₜ[R] PiTensorProduct.tprod R y) =
            (PiTensorProduct.reindex R (fun i => M₁ i ⊗[R] M₂ i) e.symm).symm
              (tensorDistribSymm R (fun a => M₁ (e a)) (fun a => M₂ (e a))
                (PiTensorProduct.reindex R M₁ e.symm (PiTensorProduct.tprod R x) ⊗ₜ[R]
                  PiTensorProduct.reindex R M₂ e.symm (PiTensorProduct.tprod R y)))
          apply (PiTensorProduct.reindex R (fun i => M₁ i ⊗[R] M₂ i) e.symm).injective
          simp
    rw [hcomp]
    exact (PiTensorProduct.reindex R (fun i => M₁ i ⊗[R] M₂ i) e.symm).symm.bijective.comp
      ((ih _ _).comp (TensorProduct.congr (PiTensorProduct.reindex R M₁ e.symm)
        (PiTensorProduct.reindex R M₂ e.symm)).bijective)
  · intro M₁ M₂ _ _ _ _
    have heq : tensorDistribSymm R M₁ M₂ =
        (PiTensorProduct.isEmptyEquiv PEmpty).symm.toLinearMap ∘ₗ
          (TensorProduct.lid R R).toLinearMap ∘ₗ
          (TensorProduct.congr (PiTensorProduct.isEmptyEquiv PEmpty)
            (PiTensorProduct.isEmptyEquiv PEmpty)).toLinearMap :=
      TensorProduct.ext <| PiTensorProduct.ext <| MultilinearMap.ext fun x =>
        PiTensorProduct.ext <| MultilinearMap.ext fun y => by
          change tensorDistribSymm R M₁ M₂
              (PiTensorProduct.tprod R x ⊗ₜ[R] PiTensorProduct.tprod R y) = _
          apply (PiTensorProduct.isEmptyEquiv PEmpty).injective
          simp
    rw [heq]
    exact (PiTensorProduct.isEmptyEquiv PEmpty).symm.bijective.comp
      ((TensorProduct.lid R R).bijective.comp (TensorProduct.congr _ _).bijective)
  · intro α _ ih M₁ M₂ _ _ _ _
    let e₁₂ := optionEquiv R (fun i : Option α => M₁ i ⊗[R] M₂ i)
    let e₁ := optionEquiv R M₁
    let e₂ := optionEquiv R M₂
    have heq : tensorDistribSymm R M₁ M₂ =
        e₁₂.symm.toLinearMap ∘ₗ
          TensorProduct.map (tensorDistribSymm R (fun i => M₁ (some i)) (fun i => M₂ (some i)))
            LinearMap.id ∘ₗ
          (TensorProduct.tensorTensorTensorComm R _ _ _ _).toLinearMap ∘ₗ
          (TensorProduct.congr e₁ e₂).toLinearMap :=
      TensorProduct.ext <| PiTensorProduct.ext <| MultilinearMap.ext fun x =>
        PiTensorProduct.ext <| MultilinearMap.ext fun y => by
          change tensorDistribSymm R M₁ M₂
              (PiTensorProduct.tprod R x ⊗ₜ[R] PiTensorProduct.tprod R y) = _
          apply e₁₂.injective
          simp [e₁, e₂, e₁₂]
    rw [heq]
    have hmap := (TensorProduct.congr (LinearEquiv.ofBijective _
      (ih (fun i => M₁ (some i)) (fun i => M₂ (some i))))
      (LinearEquiv.refl R (M₁ none ⊗[R] M₂ none))).bijective
    exact e₁₂.symm.bijective.comp (hmap.comp
      ((TensorProduct.tensorTensorTensorComm R _ _ _ _).bijective.comp
        (TensorProduct.congr e₁ e₂).bijective))

/-- Finite tensor-product distributivity `⨂_i (M₁ i ⊗ M₂ i) ≃ₗ[R] (⨂_i M₁ i) ⊗ (⨂_i M₂ i)`. -/
noncomputable def tensorDistrib [Finite ι] :
    (⨂[R] i : ι, M₁ i ⊗[R] M₂ i) ≃ₗ[R] (⨂[R] i : ι, M₁ i) ⊗[R] (⨂[R] i : ι, M₂ i) :=
  (LinearEquiv.ofBijective (tensorDistribSymm R M₁ M₂) (tensorDistribSymm_bijective R M₁ M₂)).symm

variable {M₁ M₂}

@[simp]
theorem tensorDistrib_symm_tmul_tprod [Finite ι] (x : ∀ i, M₁ i) (y : ∀ i, M₂ i) :
    (tensorDistrib R M₁ M₂).symm (PiTensorProduct.tprod R x ⊗ₜ[R] PiTensorProduct.tprod R y) =
      PiTensorProduct.tprod R fun i => x i ⊗ₜ[R] y i :=
  tensorDistribSymm_tmul_tprod R M₁ M₂ x y

@[simp]
theorem tensorDistrib_tprod [Finite ι] (x : ∀ i, M₁ i) (y : ∀ i, M₂ i) :
    tensorDistrib R M₁ M₂ (PiTensorProduct.tprod R fun i => x i ⊗ₜ[R] y i) =
      PiTensorProduct.tprod R x ⊗ₜ[R] PiTensorProduct.tprod R y := by
  rw [← tensorDistrib_symm_tmul_tprod R x y, LinearEquiv.apply_symm_apply]

theorem tensorDistrib_ext [Finite ι] {P : Type*} [AddCommMonoid P] [Module R P]
    {f g : (⨂[R] i : ι, M₁ i ⊗[R] M₂ i) →ₗ[R] P}
    (h : ∀ (x : ∀ i, M₁ i) (y : ∀ i, M₂ i),
      f (PiTensorProduct.tprod R fun i => x i ⊗ₜ[R] y i) =
        g (PiTensorProduct.tprod R fun i => x i ⊗ₜ[R] y i)) : f = g := by
  suffices f ∘ₗ (tensorDistrib R M₁ M₂).symm.toLinearMap =
      g ∘ₗ (tensorDistrib R M₁ M₂).symm.toLinearMap by
    refine LinearMap.ext fun z => ?_
    simpa using LinearMap.congr_fun this (tensorDistrib R M₁ M₂ z)
  refine TensorProduct.ext <| PiTensorProduct.ext <| MultilinearMap.ext fun x =>
    PiTensorProduct.ext <| MultilinearMap.ext fun y => ?_
  change f ((tensorDistrib R M₁ M₂).symm
      (PiTensorProduct.tprod R x ⊗ₜ[R] PiTensorProduct.tprod R y)) =
    g ((tensorDistrib R M₁ M₂).symm
      (PiTensorProduct.tprod R x ⊗ₜ[R] PiTensorProduct.tprod R y))
  simpa using h x y

theorem tensorDistrib_map [Finite ι] {N₁ N₂ : ι → Type*}
    [∀ i, AddCommMonoid (N₁ i)] [∀ i, Module R (N₁ i)]
    [∀ i, AddCommMonoid (N₂ i)] [∀ i, Module R (N₂ i)]
    (f : ∀ i, M₁ i →ₗ[R] N₁ i) (g : ∀ i, M₂ i →ₗ[R] N₂ i) :
    (tensorDistrib R N₁ N₂).toLinearMap ∘ₗ
        PiTensorProduct.map (fun i => TensorProduct.map (f i) (g i)) =
      TensorProduct.map (PiTensorProduct.map f) (PiTensorProduct.map g) ∘ₗ
        (tensorDistrib R M₁ M₂).toLinearMap :=
  tensorDistrib_ext R fun x y => by simp

/-- Permutation-representation isomorphism `(V ⊗ W)^{⊗ ι} ≃ V^{⊗ ι} ⊗ W^{⊗ ι}`. -/
noncomputable def reindexRepresentationTensorDistrib [Finite ι] (V W : Type*)
    [AddCommMonoid V] [Module R V] [AddCommMonoid W] [Module R W] :
    (PiTensorProduct.reindexRepresentation R (V ⊗[R] W) ι).Equiv
      ((PiTensorProduct.reindexRepresentation R V ι).tprod
        (PiTensorProduct.reindexRepresentation R W ι)) :=
  { toLinearEquiv := tensorDistrib R (fun _ : ι => V) (fun _ : ι => W)
    isIntertwining' := fun σ => tensorDistrib_ext R fun x y => by
      simp [PiTensorProduct.reindexRepresentation_apply, Representation.tprod_apply] }

end TensorDistrib

section MapHelpers

variable {R ι : Type*} [CommSemiring R] {M N : ι → Type*}
  [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)]

/-- `PiTensorProduct.map` of factorwise bijective linear maps is bijective. -/
theorem map_bijective [∀ i, AddCommMonoid (N i)] [∀ i, Module R (N i)]
    {f : ∀ i, M i →ₗ[R] N i} (hf : ∀ i, Function.Bijective (f i)) :
    Function.Bijective (PiTensorProduct.map f) := by
  have heq : PiTensorProduct.map f =
      (PiTensorProduct.congr fun i => LinearEquiv.ofBijective (f i) (hf i)).toLinearMap :=
    PiTensorProduct.ext <| MultilinearMap.ext fun _ => rfl
  rw [heq]
  exact (PiTensorProduct.congr fun i => LinearEquiv.ofBijective (f i) (hf i)).bijective

end MapHelpers

/-- Heterogeneous peel equivalence along an arbitrary equivalence `e : Option α ≃ ι`:
`(⨂[R] i : ι, M i) ≃ₗ[R] (⨂[R] a : α, M (e (some a))) ⊗[R] M (e none)`. -/
noncomputable def peelEquiv (R : Type*) [CommSemiring R] {α ι : Type*} (M : ι → Type*)
    [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)] (e : Option α ≃ ι) :
    (⨂[R] i : ι, M i) ≃ₗ[R] (⨂[R] a : α, M (e (some a))) ⊗[R] M (e none) :=
  (PiTensorProduct.reindex R M e.symm).trans (optionEquiv R fun o => M (e o))

/-- Intertwining of `PiTensorProduct.map (fun i => 1 + D i) - 1` with `groupTensor` along
`peelEquiv R M e` for any `[CommRing R]` and arbitrary `e : Option α ≃ ι`. -/
theorem peelEquiv_intertwine_one_add_sub_one {R α ι : Type*} [CommRing R] {M : ι → Type*}
    [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)] (e : Option α ≃ ι)
    (D : ∀ i, Module.End R (M i)) :
    (peelEquiv R M e).toLinearMap ∘ₗ (PiTensorProduct.map (fun i => 1 + D i) - 1) =
      Module.End.groupTensor (PiTensorProduct.map (fun a : α => 1 + D (e (some a))) - 1)
        (D (e none)) ∘ₗ (peelEquiv R M e).toLinearMap := by
  let A := PiTensorProduct.map (fun a : α => 1 + D (e (some a))) - 1
  rw [LinearMap.comp_sub,
    show Module.End.groupTensor A (D (e none)) =
        TensorProduct.map (1 + A) (1 + D (e none)) - 1 from
      eq_sub_of_add_eq' (Module.End.one_add_groupTensor A _),
    show 1 + A = PiTensorProduct.map (fun a : α => 1 + D (e (some a))) from add_sub_cancel 1 _,
    LinearMap.sub_comp]
  refine congrArg₂ (· - ·) (PiTensorProduct.ext <| MultilinearMap.ext fun x => ?_) rfl
  simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    peelEquiv, LinearEquiv.trans_apply, PiTensorProduct.map_tprod, PiTensorProduct.reindex_tprod,
    optionEquiv_tprod, TensorProduct.map_tmul]
  rfl

/-- Equivalence `Option { i : ι // i ≠ i₀ } ≃ ι` peeling a single index `i₀` off `ι`. -/
def optionSubtypeEquiv {ι : Type*} [DecidableEq ι] (i₀ : ι) : Option { i : ι // i ≠ i₀ } ≃ ι where
  toFun := Option.elim' i₀ Subtype.val
  invFun i := if h : i = i₀ then none else some ⟨i, h⟩
  left_inv o := by
    cases o with
    | none => simp
    | some j => simp [j.2]
  right_inv i := by by_cases h : i = i₀ <;> simp [h]

/-- Finite-product tensor closure of `IsFreeNilpotent _ n` for arbitrary `1 ≤ n` with vanishing
middle binomials over `[Field K]`, requiring `[Module.Finite K]` only on the free factor `i₀`. -/
theorem _root_.Module.End.IsFreeNilpotent.piTensorProduct_one_add_sub_one
    {K ι : Type*} [Field K] {n : ℕ} (hn : 1 ≤ n)
    (hchoose : ∀ k, 0 < k → k < n → (n.choose k : K) = 0)
    {V : ι → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)]
    {D : ∀ i, Module.End K (V i)} (hD : ∀ i, D i ^ n = 0)
    (i₀ : ι) [Module.Finite K (V i₀)] (hfree : Module.End.IsFreeNilpotent (D i₀) n) :
    Module.End.IsFreeNilpotent (PiTensorProduct.map (fun i => 1 + D i) - 1) n := by
  classical
  let eOpt := optionSubtypeEquiv i₀
  have hAn : (PiTensorProduct.map (fun j : { i : ι // i ≠ i₀ } => 1 + D (eOpt (some j))) - 1) ^ n =
      0 := by
    rw [sub_one_pow_eq_pow_sub_one_of_choose_eq_zero _ hn
        (fun k h1 h2 => by
          rw [← map_natCast (algebraMap K (Module.End K _)), hchoose k h1 h2, map_zero]),
      ← PiTensorProduct.map_pow]
    refine sub_eq_zero.mpr (PiTensorProduct.ext <| MultilinearMap.ext fun x => ?_)
    simp only [LinearMap.compMultilinearMap_apply, PiTensorProduct.map_tprod, Module.End.one_apply]
    refine congrArg (PiTensorProduct.tprod K) (funext fun j => ?_)
    have h1 : (1 + D (eOpt (some j))) ^ n = 1 := sub_eq_zero.mp <| by
      rw [Module.End.one_add_pow_sub_one_of_choose_eq_zero hn hchoose _, hD (eOpt (some j))]
    simp [h1]
  have : Module.Finite K (V (eOpt none)) := ‹Module.Finite K (V i₀)›
  exact (Module.End.isFreeNilpotent_iff_of_equiv (peelEquiv K V eOpt)
    (peelEquiv_intertwine_one_add_sub_one eOpt D)).mpr (hfree.groupTensor_right hn hchoose hAn)

section SigmaAssoc

variable {ι₁ : Type*} {ι₂ : ι₁ → Type*} (R : Type*) [CommSemiring R]
  (M : (Σ i : ι₁, ι₂ i) → Type*) [∀ p, AddCommMonoid (M p)] [∀ p, Module R (M p)]

private noncomputable def sigmaCurry :
    (⨂[R] p : Σ i : ι₁, ι₂ i, M p) →ₗ[R] ⨂[R] i : ι₁, ⨂[R] j : ι₂ i, M ⟨i, j⟩ := by
  classical
  have hupd [DecidableEq (Σ i, ι₂ i)] (x : ∀ p : Σ i, ι₂ i, M p) (i : ι₁) (j : ι₂ i)
      (a : M ⟨i, j⟩) :
      (fun i' => PiTensorProduct.tprod R fun j' : ι₂ i' => Function.update x ⟨i, j⟩ a ⟨i', j'⟩) =
        Function.update (fun i' => PiTensorProduct.tprod R fun j' => x ⟨i', j'⟩) i
          (PiTensorProduct.tprod R (Function.update (fun j' => x ⟨i, j'⟩) j a)) := by
    refine funext fun i' => ?_
    rcases eq_or_ne i' i with rfl | hi
    · rw [Function.update_self]
      exact congrArg (PiTensorProduct.tprod R) (funext fun j' => by
        rcases eq_or_ne j' j with rfl | hj
        · simp
        · simp [hj])
    · rw [Function.update_of_ne hi]
      exact congrArg (PiTensorProduct.tprod R) (funext fun j' =>
        Function.update_of_ne (fun h => hi (congrArg Sigma.fst h)) _ _)
  exact PiTensorProduct.lift
    { toFun := fun x => PiTensorProduct.tprod R fun i => PiTensorProduct.tprod R fun j => x ⟨i, j⟩
      map_update_add' := fun x ⟨i, j⟩ a b => by
        rw [hupd, MultilinearMap.map_update_add, MultilinearMap.map_update_add, ← hupd, ← hupd]
      map_update_smul' := fun x ⟨i, j⟩ r a => by
        rw [hupd, MultilinearMap.map_update_smul, MultilinearMap.map_update_smul, ← hupd] }

private theorem sigmaCurry_tprod (x : ∀ p : Σ i : ι₁, ι₂ i, M p) :
    sigmaCurry R M (PiTensorProduct.tprod R x) =
      PiTensorProduct.tprod R fun i => PiTensorProduct.tprod R fun j => x ⟨i, j⟩ :=
  PiTensorProduct.lift.tprod _

private theorem sigmaCurry_bijective [Finite ι₁] : Function.Bijective (sigmaCurry R M) := by
  have : Fintype ι₁ := Fintype.ofFinite ι₁
  refine Fintype.induction_empty_option
    (P := fun α _ =>
      ∀ (ι₂ : α → Type _) (M : (Σ i : α, ι₂ i) → Type _)
        [∀ p, AddCommMonoid (M p)] [∀ p, Module R (M p)],
        Function.Bijective (sigmaCurry R M)) ?_ ?_ ?_ ι₁ ι₂ M
  · intro α β _ e ih ι₂ M _ _
    let eS : (Σ a : α, ι₂ (e a)) ≃ (Σ b : β, ι₂ b) := Equiv.sigmaCongrLeft e
    let eOut := PiTensorProduct.reindex R (fun b => ⨂[R] j : ι₂ b, M ⟨b, j⟩) e.symm
    rw [show sigmaCurry R M =
        eOut.symm.toLinearMap ∘ₗ sigmaCurry R (fun p => M (eS p)) ∘ₗ
          (PiTensorProduct.reindex R M eS.symm).toLinearMap from
      PiTensorProduct.ext <| MultilinearMap.ext fun x => eOut.injective <| by
        rw [LinearMap.compMultilinearMap_apply, LinearMap.compMultilinearMap_apply,
          LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, eOut.apply_symm_apply]
        change _ = sigmaCurry R (fun p => M (eS p))
          (PiTensorProduct.reindex R M eS.symm (PiTensorProduct.tprod R x))
        simp [eOut, eS, sigmaCurry_tprod]
        rfl]
    exact eOut.symm.bijective.comp ((ih _ _).comp (PiTensorProduct.reindex R M eS.symm).bijective)
  · intro ι₂ M _ _
    rw [show sigmaCurry R M =
        (PiTensorProduct.isEmptyEquiv PEmpty).symm.toLinearMap ∘ₗ
          (PiTensorProduct.isEmptyEquiv (Σ i : PEmpty, ι₂ i)).toLinearMap from
      PiTensorProduct.ext <| MultilinearMap.ext fun x =>
        (PiTensorProduct.isEmptyEquiv PEmpty).injective <| by
          simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply,
            LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply, sigmaCurry_tprod,
            PiTensorProduct.isEmptyEquiv_apply_tprod]]
    exact (PiTensorProduct.isEmptyEquiv PEmpty).symm.bijective.comp
      (PiTensorProduct.isEmptyEquiv _).bijective
  · intro α _ ih ι₂ M _ _
    let eOpt : (Σ o : Option α, ι₂ o) ≃ (Σ a : α, ι₂ (some a)) ⊕ ι₂ none :=
      ⟨fun | ⟨some a, j⟩ => Sum.inl ⟨a, j⟩ | ⟨none, j⟩ => Sum.inr j,
        Sum.elim (fun p => ⟨some p.1, p.2⟩) (fun j => ⟨none, j⟩),
        fun ⟨o, _⟩ => by cases o <;> rfl, fun s => by cases s <;> rfl⟩
    let eOut := optionEquiv R fun o => ⨂[R] j : ι₂ o, M ⟨o, j⟩
    let fSome := sigmaCurry R fun p : Σ a : α, ι₂ (some a) => M (eOpt.symm (Sum.inl p))
    rw [show sigmaCurry R M =
        eOut.symm.toLinearMap ∘ₗ TensorProduct.map fSome LinearMap.id ∘ₗ
          (PiTensorProduct.tmulEquivDep R fun s => M (eOpt.symm s)).symm.toLinearMap ∘ₗ
          (PiTensorProduct.reindex R M eOpt).toLinearMap from
      PiTensorProduct.ext <| MultilinearMap.ext fun x => eOut.injective <| by
        rw [LinearMap.compMultilinearMap_apply, LinearMap.compMultilinearMap_apply,
          LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, eOut.apply_symm_apply]
        change _ = TensorProduct.map fSome LinearMap.id
          ((PiTensorProduct.tmulEquivDep R fun s => M (eOpt.symm s)).symm
            (PiTensorProduct.reindex R M eOpt (PiTensorProduct.tprod R x)))
        simp [eOut, fSome, sigmaCurry_tprod]
        rfl]
    have hmap := (TensorProduct.congr (LinearEquiv.ofBijective fSome (ih _ _))
      (LinearEquiv.refl R (⨂[R] j : ι₂ none, M (eOpt.symm (Sum.inr j))))).bijective
    exact eOut.symm.bijective.comp
      (hmap.comp ((PiTensorProduct.tmulEquivDep R fun s => M (eOpt.symm s)).symm.bijective.comp
        (PiTensorProduct.reindex R M eOpt).bijective))

/-- Dependent `Sigma`-indexed associativity
`(⨂[R] p : Σ i : ι₁, ι₂ i, M p) ≃ₗ[R] ⨂[R] i : ι₁, ⨂[R] j : ι₂ i, M ⟨i, j⟩`
over an arbitrary `[CommSemiring R]` for `[Finite ι₁]` and arbitrary `ι₂ : ι₁ → Type*`. -/
noncomputable def sigmaEquiv [Finite ι₁] :
    (⨂[R] p : Σ i : ι₁, ι₂ i, M p) ≃ₗ[R] ⨂[R] i : ι₁, ⨂[R] j : ι₂ i, M ⟨i, j⟩ :=
  LinearEquiv.ofBijective (sigmaCurry R M) (sigmaCurry_bijective R M)

@[simp]
theorem sigmaEquiv_tprod [Finite ι₁] {M : (Σ i : ι₁, ι₂ i) → Type*}
    [∀ p, AddCommMonoid (M p)] [∀ p, Module R (M p)] (x : ∀ p : Σ i : ι₁, ι₂ i, M p) :
    sigmaEquiv R M (PiTensorProduct.tprod R x) =
      PiTensorProduct.tprod R fun i => PiTensorProduct.tprod R fun j => x ⟨i, j⟩ :=
  sigmaCurry_tprod R M x

end SigmaAssoc

end PiTensorProduct
