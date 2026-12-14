/-
Copyright (c) 2026 Spin-Jordan Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Algebra.DirectSum.Decomposition
import Mathlib.Algebra.DirectSum.Module

/-!
# Grading Coarsening

General `[Semiring R]` constructions for coarsening graded-module decompositions:
* `GradedAlgebra.coarsePieceEquiv`: for any two decompositions `ℳ : ι → Submodule R M` and
  `𝒩 : κ → Submodule R M` linked by a coarsening map `π : ι → κ` (`∀ i, ℳ i ≤ 𝒩 (π i)`),
  identifies each coarse piece `𝒩 k` linearly with `⨁ i : { i : ι // π i = k }, ℳ i.1`.
* `GradedAlgebra.map_mem_coarse_of_map_mem` and `GradedAlgebra.coarsePieceEquiv_naturality`:
  every fine-grading-preserving linear map preserves the coarse grading and intertwines
  `coarsePieceEquiv` with `DirectSum.lmap`.
-/

open scoped DirectSum

namespace GradedAlgebra

section Coarsening

variable {ι κ R M N : Type*} [DecidableEq ι] [DecidableEq κ] [Semiring R]
  [AddCommMonoid M] [Module R M]
  {ℳ : ι → Submodule R M} {𝒩 : κ → Submodule R M}
  [DirectSum.Decomposition ℳ] [DirectSum.Decomposition 𝒩]
  {π : ι → κ} (hπ : ∀ i, ℳ i ≤ 𝒩 (π i))

/-- Linear equivalence identifying each coarse graded piece `𝒩 k` with the direct sum of the fine
graded pieces `ℳ i` lying in the fiber `π i = k`. -/
noncomputable def coarsePieceEquiv (k : κ) :
    ↥(𝒩 k) ≃ₗ[R] ⨁ i : { i : ι // π i = k }, ↥(ℳ i.1) :=
  let incl : ∀ i : { i : ι // π i = k }, ↥(ℳ i.1) →ₗ[R] ↥(𝒩 k) := fun i =>
    Submodule.inclusion (le_trans (hπ i.1) (le_of_eq (congrArg 𝒩 i.2)))
  LinearEquiv.ofLinearMap
    { toFun := fun x =>
        DFinsupp.comapDomain Subtype.val Subtype.val_injective (DirectSum.decompose ℳ x.1)
      map_add' := fun x y => by
        refine DFinsupp.ext fun ⟨i, hi⟩ => ?_
        change (DirectSum.decompose ℳ (x.1 + y.1)) i =
          (DirectSum.decompose ℳ x.1) i + (DirectSum.decompose ℳ y.1) i
        rw [DirectSum.decompose_add]
        rfl
      map_smul' := fun r x => by
        refine DFinsupp.ext fun ⟨i, hi⟩ => ?_
        change (DirectSum.decompose ℳ (r • x.1)) i = r • (DirectSum.decompose ℳ x.1) i
        rw [show DirectSum.decompose ℳ (r • x.1) = r • DirectSum.decompose ℳ x.1 from
          map_smul (DirectSum.decomposeLinearEquiv ℳ) r x.1]
        rfl }
    (DirectSum.toModule R { i : ι // π i = k } ↥(𝒩 k) incl)
    (DirectSum.linearMap_ext R fun a => LinearMap.ext fun v => by
      simp only [LinearMap.comp_apply, LinearMap.id_apply]
      rw [DirectSum.toModule_lof]
      refine DFinsupp.ext fun ⟨b, hb⟩ => ?_
      change (DirectSum.decompose ℳ v.1) b =
        (DirectSum.lof R { i : ι // π i = k } (fun i => ↥(ℳ i.1)) a v) ⟨b, hb⟩
      rw [DirectSum.decompose_coe, DirectSum.lof_eq_of]
      by_cases hba : a.1 = b
      · have hsub : a = ⟨b, hb⟩ := Subtype.ext hba
        subst hsub
        simp
      · have hsub : a ≠ ⟨b, hb⟩ := fun h => hba (congrArg Subtype.val h)
        rw [DirectSum.of_eq_of_ne _ _ _ (Ne.symm hba), DirectSum.of_eq_of_ne _ _ _ (Ne.symm hsub)])
    (LinearMap.ext fun x => by
      classical
      let d := DirectSum.decompose ℳ x.1
      let c : ⨁ i : { i : ι // π i = k }, ↥(ℳ i.1) :=
        DFinsupp.comapDomain Subtype.val Subtype.val_injective d
      have hdecomp : x = DirectSum.decompose 𝒩 x.1 k :=
        Subtype.ext (DirectSum.decompose_of_mem_same 𝒩 x.2).symm
      have hsum : DirectSum.decompose 𝒩 x.1 k =
          ∑ i ∈ d.support, DirectSum.decompose 𝒩 (d i : M) k := by
        conv_lhs => rw [← DirectSum.sum_support_decompose ℳ x.1]
        change (DirectSum.decomposeLinearEquiv 𝒩 (∑ i ∈ d.support, (d i : M))) k = _
        rw [map_sum, DFinsupp.finsetSum_apply]
        rfl
      have hfilt : ∑ i ∈ d.support, DirectSum.decompose 𝒩 (d i : M) k =
          ∑ i ∈ d.support.filter (fun i => π i = k), DirectSum.decompose 𝒩 (d i : M) k := by
        rw [← Finset.sum_filter_add_sum_filter_not d.support (fun i => π i = k)]
        have hzero : ∑ i ∈ d.support.filter (fun i => ¬ π i = k),
            DirectSum.decompose 𝒩 (d i : M) k = 0 :=
          Finset.sum_eq_zero fun i hi => Subtype.ext <|
            DirectSum.decompose_of_mem_ne 𝒩 (hπ i (d i).2) (Finset.mem_filter.mp hi).2
        rw [hzero, add_zero]
      have hto : DirectSum.toModule R { i : ι // π i = k } ↥(𝒩 k) incl c =
          ∑ a ∈ c.support, incl a (c a) := by
        conv_lhs => rw [← DFinsupp.sum_single (f := c)]
        rw [DFinsupp.sum, map_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        change DirectSum.toModule R { i : ι // π i = k } ↥(𝒩 k) incl
          (DirectSum.lof R { i : ι // π i = k } (fun i => ↥(ℳ i.1)) a (c a)) = incl a (c a)
        exact DirectSum.toModule_lof R (M := fun i : { i : ι // π i = k } => ↥(ℳ i.1)) a (c a)
      change DirectSum.toModule R { i : ι // π i = k } ↥(𝒩 k) incl c = x
      rw [hdecomp, hsum, hfilt, hto]
      refine Finset.sum_bij (fun a _ => a.1)
        (fun a ha => Finset.mem_filter.mpr
          ⟨DFinsupp.mem_support_iff.mpr (by simpa [c] using DFinsupp.mem_support_iff.mp ha), a.2⟩)
        (fun _ _ _ _ h => Subtype.ext h)
        (fun i hi =>
          let hi' := Finset.mem_filter.mp hi
          ⟨⟨i, hi'.2⟩, DFinsupp.mem_support_iff.mpr (by
            simpa [c] using DFinsupp.mem_support_iff.mp hi'.1), rfl⟩)
        fun a _ => Subtype.ext <| by
          have hmem : (d a.1 : M) ∈ 𝒩 k := le_trans (hπ a.1) (le_of_eq (congrArg 𝒩 a.2)) (d a.1).2
          exact (DirectSum.decompose_of_mem_same 𝒩 hmem).symm)

include hπ

@[simp]
theorem coarsePieceEquiv_symm_of (k : κ) (a : { i : ι // π i = k }) (v : ↥(ℳ a.1)) :
    ((coarsePieceEquiv hπ k).symm
      (DirectSum.of (fun i : { i : ι // π i = k } => ↥(ℳ i.1)) a v) : M) = v.1 := by
  simp [coarsePieceEquiv, ← DirectSum.lof_eq_of R]

/-- Any linear map preserving a fine grading automatically preserves any coarsening of it. -/
theorem map_mem_coarse_of_map_mem [AddCommMonoid N] [Module R N]
    {ℳ' : ι → Submodule R N} {𝒩' : κ → Submodule R N} (hπ' : ∀ i, ℳ' i ≤ 𝒩' (π i))
    (F : M →ₗ[R] N) (hF : ∀ i, ∀ x ∈ ℳ i, F x ∈ ℳ' i)
    {k : κ} {x : M} (hx : x ∈ 𝒩 k) : F x ∈ 𝒩' k := by
  let y := coarsePieceEquiv hπ k ⟨x, hx⟩
  have hx_eq : x = ((coarsePieceEquiv hπ k).symm y : M) :=
    congrArg Subtype.val ((coarsePieceEquiv hπ k).symm_apply_apply ⟨x, hx⟩).symm
  rw [hx_eq]
  refine DirectSum.induction_on y (by simp) (fun a v => ?_) (fun u v hu hv => by
    simp only [map_add, Submodule.coe_add]
    exact Submodule.add_mem _ hu hv)
  rw [coarsePieceEquiv_symm_of]
  exact le_trans (hπ' a.1) (le_of_eq (congrArg 𝒩' a.2)) (hF a.1 v.1 v.2)

/-- Naturality of `coarsePieceEquiv` with respect to any fine-grading-preserving linear map. -/
theorem coarsePieceEquiv_naturality [AddCommMonoid N] [Module R N]
    {ℳ' : ι → Submodule R N} {𝒩' : κ → Submodule R N}
    [DirectSum.Decomposition ℳ'] [DirectSum.Decomposition 𝒩']
    (hπ' : ∀ i, ℳ' i ≤ 𝒩' (π i))
    (F : M →ₗ[R] N) (f : ∀ i : ι, ↥(ℳ i) →ₗ[R] ↥(ℳ' i))
    (hf : ∀ i (v : ↥(ℳ i)), (f i v : N) = F v.1) (k : κ) :
    (coarsePieceEquiv hπ' k).toLinearMap ∘ₗ
        F.restrict (p := 𝒩 k) (q := 𝒩' k) (fun _ hx =>
          map_mem_coarse_of_map_mem hπ hπ' F
            (fun i v hv => hf i ⟨v, hv⟩ ▸ (f i ⟨v, hv⟩).2) hx) =
      DirectSum.lmap (fun a : { i : ι // π i = k } => f a.1) ∘ₗ
        (coarsePieceEquiv hπ k).toLinearMap := by
  have hinj : Function.Injective
      (fun φ : ↥(𝒩 k) →ₗ[R] ⨁ a : { i : ι // π i = k }, ↥(ℳ' a.1) =>
        φ ∘ₗ (coarsePieceEquiv hπ k).symm.toLinearMap) := fun φ₁ φ₂ h =>
    LinearMap.ext fun x => by
      simpa using LinearMap.congr_fun h (coarsePieceEquiv hπ k x)
  apply hinj
  refine DirectSum.linearMap_ext R fun a => LinearMap.ext fun v => ?_
  apply (coarsePieceEquiv hπ' k).symm.injective
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply,
    LinearEquiv.apply_symm_apply, DirectSum.lof_eq_of, DirectSum.lmap_of]
  apply Subtype.ext
  change F ((coarsePieceEquiv hπ k).symm (DirectSum.of _ a v) : M) =
    ((coarsePieceEquiv hπ' k).symm (DirectSum.of _ a (f a.1 v)) : N)
  rw [coarsePieceEquiv_symm_of, coarsePieceEquiv_symm_of, hf]

end Coarsening

end GradedAlgebra
