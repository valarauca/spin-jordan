/-
Copyright (c) 2026 Spin-Jordan Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ForMathlib.LinearAlgebra.End.Iterate
import ForMathlib.LinearAlgebra.Subquotient
import Mathlib.LinearAlgebra.Contraction
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.LinearAlgebra.Trace

/-!
# Basis-Free Linear Algebra of `End_R(V) ⊗ V`

Over an arbitrary `[CommRing R]`:
* Evaluation `Module.End.endTensorEv`, trace contraction `Module.End.endTensorTrId`, and
  conjugation action `Module.End.endTensorConj` (requiring no freeness or finiteness).
* For finite free `V`: `Module.End.endTensorEquivHom : End_R(V) ⊗[R] V ≃ₗ[R] (V →ₗ[R] V ⊗[R] V)`,
  swap involution `Module.End.endTensorSwap`, swapped identity `Module.End.endTensorSwapId`,
  and symmetric identity `Module.End.endTensorSymId` with `endTensorEquivHom` intertwiners.
* Injectivity of `endTensorSymId` and surjectivity of `endTensorEv` on `ker endTensorTrId`
  under only `2 ≤ Module.finrank R V` (no `IsUnit 2` or field hypothesis).
* Canonical isomorphism `Module.End.slTensorEquivKerTrId : ker(trace) ⊗ V ≃ₗ[R] ker(trId)`.
-/

open LinearMap Module
open scoped TensorProduct

namespace Module.End

section Basic

variable (R V : Type*) [CommRing R] [AddCommGroup V] [Module R V]

/-- Evaluation `ev : End_R(V) ⊗[R] V →ₗ[R] V`, `A ⊗ₜ v ↦ A v`. -/
noncomputable def endTensorEv : Module.End R V ⊗[R] V →ₗ[R] V :=
  TensorProduct.lift (LinearMap.id : Module.End R V →ₗ[R] V →ₗ[R] V)

@[simp] theorem endTensorEv_tmul (A : Module.End R V) (v : V) :
    endTensorEv R V (A ⊗ₜ[R] v) = A v := rfl

/-- Trace contraction `tr ⊗ id : End_R(V) ⊗[R] V →ₗ[R] V`, `A ⊗ₜ v ↦ trace(A) • v`. -/
noncomputable def endTensorTrId : Module.End R V ⊗[R] V →ₗ[R] V :=
  (TensorProduct.lid R V).toLinearMap ∘ₗ LinearMap.rTensor V (LinearMap.trace R V)

@[simp] theorem endTensorTrId_tmul (A : Module.End R V) (v : V) :
    endTensorTrId R V (A ⊗ₜ[R] v) = LinearMap.trace R V A • v := rfl

/-- Conjugation action `A ⊗ₜ v ↦ g.conj A ⊗ₜ g v` on `End_R(V) ⊗[R] V`. -/
noncomputable def endTensorConj {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    (g : V ≃ₗ[R] V) : Module.End R V ⊗[R] V →ₗ[R] Module.End R V ⊗[R] V :=
  TensorProduct.map g.conj.toLinearMap g.toLinearMap

theorem endTensorTrId_comp_conj (g : V ≃ₗ[R] V) :
    endTensorTrId R V ∘ₗ endTensorConj g = g.toLinearMap ∘ₗ endTensorTrId R V :=
  TensorProduct.ext' fun A v => by simp [endTensorConj, LinearMap.trace_conj']

theorem endTensorEv_comp_conj (g : V ≃ₗ[R] V) :
    endTensorEv R V ∘ₗ endTensorConj g = g.toLinearMap ∘ₗ endTensorEv R V :=
  TensorProduct.ext' fun A v => by simp [endTensorConj, LinearEquiv.conj_apply]

/-- Restriction of `endTensorConj g` to `ker (endTensorTrId R V)`. -/
noncomputable def endTensorConjKerTrId (g : V ≃ₗ[R] V) :
    Module.End R ↥(LinearMap.ker (endTensorTrId R V)) :=
  (endTensorConj g).restrict fun z hz => LinearMap.mem_ker.mpr <| by
    rw [← LinearMap.comp_apply, endTensorTrId_comp_conj, LinearMap.comp_apply,
      LinearMap.mem_ker.mp hz, map_zero]

@[simp] theorem endTensorConjKerTrId_coe (g : V ≃ₗ[R] V)
    (z : ↥(LinearMap.ker (endTensorTrId R V))) :
    (endTensorConjKerTrId R V g z : Module.End R V ⊗[R] V) = endTensorConj g z.1 := rfl

end Basic

section FiniteFree

variable (R V : Type*) [CommRing R] [AddCommGroup V] [Module R V]
  [Module.Free R V] [Module.Finite R V]

/-- Extensionality on `End_R(V) ⊗[R] V` on rank-one tensors `α.smulRight w ⊗ₜ v`. -/
theorem endTensor_ext_smulRight {N : Type*} [AddCommGroup N] [Module R N]
    {f g : Module.End R V ⊗[R] V →ₗ[R] N}
    (h : ∀ (α : Module.Dual R V) (w v : V),
      f (α.smulRight w ⊗ₜ[R] v) = g (α.smulRight w ⊗ₜ[R] v)) : f = g := by
  refine TensorProduct.ext' fun A v => ?_
  obtain ⟨t, rfl⟩ := (dualTensorHomEquiv R V V).surjective A
  refine TensorProduct.inductionOn t (fun α w => ?_)
    (fun _ _ h₁ h₂ => by simp only [map_add, TensorProduct.add_tmul, h₁, h₂])
  have hα : dualTensorHomEquiv R V V (α ⊗ₜ[R] w) = α.smulRight w :=
    LinearMap.ext fun _ => rfl
  rw [hα]
  exact h α w v

/-- Canonical identification `End_R(V) ⊗[R] V ≃ₗ[R] Hom_R(V, V ⊗[R] V)`,
`A ⊗ₜ v ↦ (u ↦ A u ⊗ₜ v)`. -/
noncomputable def endTensorEquivHom : Module.End R V ⊗[R] V ≃ₗ[R] (V →ₗ[R] V ⊗[R] V) :=
  (TensorProduct.congr (dualTensorHomEquiv R V V).symm (.refl R V)).trans
    ((TensorProduct.assoc R (Module.Dual R V) V V).trans (dualTensorHomEquiv R V (V ⊗[R] V)))

@[simp] theorem endTensorEquivHom_tmul_apply (A : Module.End R V) (v u : V) :
    endTensorEquivHom R V (A ⊗ₜ[R] v) u = A u ⊗ₜ[R] v := by
  let rhs : Module.End R V ⊗[R] V →ₗ[R] V ⊗[R] V :=
    TensorProduct.lift (LinearMap.mk₂ R (fun (B : Module.End R V) (w : V) => B u ⊗ₜ[R] w)
      (fun _ _ _ => TensorProduct.add_tmul _ _ _) (fun _ _ _ => TensorProduct.smul_tmul' _ _ _)
      (fun _ _ _ => TensorProduct.tmul_add _ _ _) (fun _ _ _ => TensorProduct.tmul_smul _ _ _))
  have h : (LinearMap.applyₗ u).comp (endTensorEquivHom R V).toLinearMap = rhs :=
    endTensor_ext_smulRight R V fun α w v => by
      have hα : α.smulRight w = dualTensorHomEquiv R V V (α ⊗ₜ[R] w) :=
        LinearMap.ext fun _ => rfl
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearMap.applyₗ_apply_apply,
        endTensorEquivHom, LinearEquiv.trans_apply, hα, TensorProduct.congr_tmul,
        LinearEquiv.symm_apply_apply, LinearEquiv.refl_apply, TensorProduct.assoc_tmul,
        rhs, TensorProduct.lift.tmul]
      change α u • (w ⊗ₜ[R] v) = (α u • w) ⊗ₜ[R] v
      exact (TensorProduct.smul_tmul' (α u) w v).symm
  exact LinearMap.congr_fun h (A ⊗ₜ[R] v)

/-- Swap involution `τ` on `End_R(V) ⊗[R] V` exchanging the two `V`-factors. -/
noncomputable def endTensorSwap : Module.End R V ⊗[R] V ≃ₗ[R] Module.End R V ⊗[R] V :=
  (endTensorEquivHom R V).trans
    ((LinearEquiv.arrowCongr (.refl R V) (TensorProduct.comm R V V)).trans
      (endTensorEquivHom R V).symm)

theorem endTensorEquivHom_swap (z : Module.End R V ⊗[R] V) :
    endTensorEquivHom R V (endTensorSwap R V z) =
      (TensorProduct.comm R V V).toLinearMap ∘ₗ endTensorEquivHom R V z :=
  LinearMap.ext fun _ => by simp [endTensorSwap]

theorem endTensorSwap_smulRight (α : Module.Dual R V) (w v : V) :
    endTensorSwap R V (α.smulRight w ⊗ₜ[R] v) = α.smulRight v ⊗ₜ[R] w :=
  (endTensorEquivHom R V).injective <| LinearMap.ext fun u => by
    simp [endTensorEquivHom_swap, TensorProduct.smul_tmul']

@[simp] theorem endTensorSwap_swap (z : Module.End R V ⊗[R] V) :
    endTensorSwap R V (endTensorSwap R V z) = z :=
  (endTensorEquivHom R V).injective <| LinearMap.ext fun u => by
    simp [endTensorEquivHom_swap]

theorem endTensorTrId_comp_swap :
    endTensorTrId R V ∘ₗ (endTensorSwap R V).toLinearMap = endTensorEv R V :=
  endTensor_ext_smulRight R V fun α w v => by
    simp [endTensorSwap_smulRight, LinearMap.trace_smulRight]

theorem endTensorEv_comp_swap :
    endTensorEv R V ∘ₗ (endTensorSwap R V).toLinearMap = endTensorTrId R V := by
  refine LinearMap.ext fun z => ?_
  have h := LinearMap.congr_fun (endTensorTrId_comp_swap R V) (endTensorSwap R V z)
  simpa only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, endTensorSwap_swap] using h.symm

/-- Swapped identity embedding `v ↦ τ(id_V ⊗ₜ v)` (canonical right inverse of `endTensorTrId`). -/
noncomputable def endTensorSwapId : V →ₗ[R] Module.End R V ⊗[R] V :=
  (endTensorSwap R V).toLinearMap ∘ₗ TensorProduct.mk R (Module.End R V) V LinearMap.id

/-- Symmetric identity embedding `f : v ↦ id_V ⊗ₜ v + τ(id_V ⊗ₜ v)`. -/
noncomputable def endTensorSymId : V →ₗ[R] Module.End R V ⊗[R] V :=
  TensorProduct.mk R (Module.End R V) V LinearMap.id + endTensorSwapId R V

@[simp] theorem endTensorEquivHom_swapId (v u : V) :
    endTensorEquivHom R V (endTensorSwapId R V v) u = v ⊗ₜ[R] u := by
  simp [endTensorSwapId, endTensorEquivHom_swap]

@[simp] theorem endTensorEquivHom_symId (v u : V) :
    endTensorEquivHom R V (endTensorSymId R V v) u = u ⊗ₜ[R] v + v ⊗ₜ[R] u := by
  simp [endTensorSymId]

@[simp] theorem endTensorTrId_swapId (v : V) :
    endTensorTrId R V (endTensorSwapId R V v) = v := by
  have h := LinearMap.congr_fun (endTensorTrId_comp_swap R V) (LinearMap.id ⊗ₜ[R] v)
  simpa [endTensorSwapId] using h

@[simp] theorem endTensorEv_swapId (v : V) :
    endTensorEv R V (endTensorSwapId R V v) = LinearMap.trace R V LinearMap.id • v := by
  have h := LinearMap.congr_fun (endTensorEv_comp_swap R V) (LinearMap.id ⊗ₜ[R] v)
  simpa [endTensorSwapId] using h

/-- `endTensorSymId` is injective whenever `2 ≤ finrank R V` (no `IsUnit 2` required). -/
theorem endTensorSymId_injective (hdim : 2 ≤ Module.finrank R V) :
    Function.Injective (endTensorSymId R V) := by
  rcases subsingleton_or_nontrivial R with _ | _
  · have := Module.subsingleton R V
    exact fun _ _ _ => Subsingleton.elim _ _
  · have : StrongRankCondition R := commRing_strongRankCondition R
    let b := Module.finBasis R V
    refine (injective_iff_map_eq_zero _).mpr fun v hv => b.ext_elem fun i => ?_
    let j : Fin (Module.finrank R V) := if i.1 = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
    have hji : j ≠ i := fun h => by
      dsimp only [j] at h; split_ifs at h with h0 <;> simp [Fin.ext_iff] at h <;> omega
    have h0 := congrArg (fun w => LinearMap.mul' R R (TensorProduct.map (b.coord j) (b.coord i)
      (endTensorEquivHom R V w (b j)))) hv
    simp only [map_zero, LinearMap.zero_apply, endTensorEquivHom_symId, map_add,
      TensorProduct.map_tmul, LinearMap.mul'_apply, Module.Basis.coord_apply,
      Module.Basis.repr_self, Finsupp.single_eq_same, Finsupp.single_eq_of_ne hji.symm,
      one_mul, mul_zero, add_zero] at h0
    simpa using h0

/-- `endTensorEv` is surjective on `ker (endTensorTrId R V)` whenever `2 ≤ finrank R V`. -/
theorem endTensorEv_kerTrId_surjective (hdim : 2 ≤ Module.finrank R V) :
    Function.Surjective ((endTensorEv R V).comp (LinearMap.ker (endTensorTrId R V)).subtype) := by
  rcases subsingleton_or_nontrivial R with _ | _
  · have := Module.subsingleton R V
    exact fun _ => ⟨0, Subsingleton.elim _ _⟩
  · have : StrongRankCondition R := commRing_strongRankCondition R
    let b := Module.finBasis R V
    let other : Fin (Module.finrank R V) → Fin (Module.finrank R V) := fun i =>
      if i.1 = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
    have hne : ∀ i, other i ≠ i := fun i h => by
      dsimp only [other] at h; split_ifs at h with h0 <;> simp [Fin.ext_iff] at h <;> omega
    intro v
    let z : Module.End R V ⊗[R] V :=
      ∑ i, b.coord i v • ((b.coord (other i)).smulRight (b i) ⊗ₜ[R] b (other i))
    have hz : z ∈ LinearMap.ker (endTensorTrId R V) := LinearMap.mem_ker.mpr <| by
      simp only [z, map_sum, map_smul, endTensorTrId_tmul, LinearMap.trace_smulRight,
        Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_of_ne (hne _),
        zero_smul, smul_zero, Finset.sum_const_zero]
    refine ⟨⟨z, hz⟩, ?_⟩
    simp only [LinearMap.comp_apply, Submodule.coe_subtype, z, map_sum, map_smul, endTensorEv_tmul,
      smulRight_apply, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_same,
      one_smul, Module.Basis.sum_repr]

/-- Canonical identification `sl(V) ⊗[R] V ≃ₗ[R] ker (endTensorTrId R V)` over `[CommRing R]`. -/
noncomputable def slTensorEquivKerTrId :
    ↥(LinearMap.ker (LinearMap.trace R V)) ⊗[R] V ≃ₗ[R] ↥(LinearMap.ker (endTensorTrId R V)) := by
  classical
  let b := Module.Free.chooseBasis R V
  let fwd : ↥(LinearMap.ker (LinearMap.trace R V)) ⊗[R] V →ₗ[R]
      ↥(LinearMap.ker (endTensorTrId R V)) :=
    (LinearMap.rTensor V (LinearMap.ker (LinearMap.trace R V)).subtype).codRestrict _ fun z =>
      TensorProduct.inductionOn z
        (fun A v => LinearMap.mem_ker.mpr <| by simp [LinearMap.mem_ker.mp A.2])
        (fun _ _ h₁ h₂ => by rw [map_add]; exact add_mem h₁ h₂)
  let coordEnd (i : Module.Free.ChooseBasisIndex R V) :
      Module.End R V ⊗[R] V →ₗ[R] Module.End R V :=
    (TensorProduct.rid R (Module.End R V)).toLinearMap ∘ₗ TensorProduct.map LinearMap.id (b.coord i)
  have htr : ∀ i (z : ↥(LinearMap.ker (endTensorTrId R V))),
      LinearMap.trace R V (coordEnd i z.1) = 0 := fun i z => by
    have hcomp : LinearMap.trace R V ∘ₗ coordEnd i = b.coord i ∘ₗ endTensorTrId R V :=
      TensorProduct.ext' fun A v => by simp [coordEnd, mul_comm]
    have hz := LinearMap.congr_fun hcomp z.1
    simpa [LinearMap.mem_ker.mp z.2] using hz
  let inv : ↥(LinearMap.ker (endTensorTrId R V)) →ₗ[R]
      ↥(LinearMap.ker (LinearMap.trace R V)) ⊗[R] V :=
    ∑ i, (TensorProduct.mk R _ V).flip (b i) ∘ₗ
      ((coordEnd i ∘ₗ (LinearMap.ker (endTensorTrId R V)).subtype).codRestrict _
        fun z => LinearMap.mem_ker.mpr (htr i z))
  refine LinearEquiv.ofLinearMap fwd inv (LinearMap.ext fun z => Subtype.ext ?_)
    (TensorProduct.ext' fun A v => ?_)
  · have hsum : (∑ i, (TensorProduct.mk R (Module.End R V) V).flip (b i) ∘ₗ coordEnd i) =
        LinearMap.id :=
      TensorProduct.ext' fun A v => by
        simp only [LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.flip_apply,
          TensorProduct.mk_apply, coordEnd, TensorProduct.map_tmul, LinearMap.id_apply,
          LinearEquiv.coe_toLinearMap, TensorProduct.rid_tmul, TensorProduct.smul_tmul,
          ← TensorProduct.tmul_sum, Module.Basis.coord_apply, Module.Basis.sum_repr]
    simpa [fwd, inv, LinearMap.sum_apply] using LinearMap.congr_fun hsum z.1
  · simp only [LinearMap.comp_apply, LinearMap.id_apply, inv, LinearMap.sum_apply,
      LinearMap.flip_apply, TensorProduct.mk_apply]
    have hsm : ∀ c, ((coordEnd c ∘ₗ (LinearMap.ker (endTensorTrId R V)).subtype).codRestrict _
        (fun z => LinearMap.mem_ker.mpr (htr c z))) (fwd (A ⊗ₜ[R] v)) = (b.repr v) c • A :=
      fun c => Subtype.ext <| by simp [fwd, coordEnd]
    simp_rw [hsm, TensorProduct.smul_tmul]
    rw [← TensorProduct.tmul_sum, Module.Basis.sum_repr]

theorem endTensorEquivHom_conj (g : V ≃ₗ[R] V) (z : Module.End R V ⊗[R] V) :
    endTensorEquivHom R V (endTensorConj g z) =
      TensorProduct.map g.toLinearMap g.toLinearMap ∘ₗ
        endTensorEquivHom R V z ∘ₗ g.symm.toLinearMap :=
  TensorProduct.inductionOn z
    (fun A v => LinearMap.ext fun u => by simp [endTensorConj, LinearEquiv.conj_apply])
    (fun _ _ h₁ h₂ => by simp only [map_add, LinearMap.add_comp, LinearMap.comp_add, h₁, h₂])

theorem endTensorConj_swap (g : V ≃ₗ[R] V) (z : Module.End R V ⊗[R] V) :
    endTensorConj g (endTensorSwap R V z) = endTensorSwap R V (endTensorConj g z) :=
  (endTensorEquivHom R V).injective <| LinearMap.ext fun u => by
    simp only [endTensorEquivHom_conj, endTensorEquivHom_swap, LinearMap.comp_apply,
      LinearEquiv.coe_toLinearMap]
    exact TensorProduct.inductionOn (endTensorEquivHom R V z (g.symm u))
      (fun _ _ => rfl) (fun _ _ h₁ h₂ => by simp only [map_add, h₁, h₂])

theorem endTensorConj_comp_symId (g : V ≃ₗ[R] V) :
    endTensorConj g ∘ₗ endTensorSymId R V = endTensorSymId R V ∘ₗ g.toLinearMap :=
  LinearMap.ext fun v => (endTensorEquivHom R V).injective <| LinearMap.ext fun u => by
    simp [endTensorEquivHom_conj]

/-- Canonical identification of the homology
`ker ((z, u) ↦ u - ev z) ⧸ range (v ↦ (-swapId v, v))` inside `(End_R(V) ⊗ V) × V` with
`ker (endTensorTrId R V)` whenever `trace_R(id_V) = -1`. -/
noncomputable def endTensorProdHomologyEquivKerTrId
    (htr : LinearMap.trace R V LinearMap.id = -1) :
    (↥(LinearMap.ker (LinearMap.snd R (Module.End R V ⊗[R] V) V -
        endTensorEv R V ∘ₗ LinearMap.fst R (Module.End R V ⊗[R] V) V)) ⧸
      (LinearMap.range
        ((-endTensorSwapId R V).prod (LinearMap.id (R := R) (M := V)))).submoduleOf
        (LinearMap.ker (LinearMap.snd R (Module.End R V ⊗[R] V) V -
          endTensorEv R V ∘ₗ LinearMap.fst R (Module.End R V ⊗[R] V) V))) ≃ₗ[R]
      ↥(LinearMap.ker (endTensorTrId R V)) := by
  let μ := LinearMap.snd R (Module.End R V ⊗[R] V) V -
    endTensorEv R V ∘ₗ LinearMap.fst R (Module.End R V ⊗[R] V) V
  let δ := (-endTensorSwapId R V).prod (LinearMap.id (R := R) (M := V))
  let proj : ↥(LinearMap.ker μ) →ₗ[R] ↥(LinearMap.ker (endTensorTrId R V)) :=
    { toFun := fun b =>
        ⟨b.1.1 - endTensorSwapId R V (endTensorTrId R V b.1.1), LinearMap.mem_ker.mpr <| by simp⟩
      map_add' := fun _ _ => Subtype.ext <| by simp [sub_add_sub_comm]
      map_smul' := fun _ _ => Subtype.ext <| by simp [smul_sub] }
  let fwd := Submodule.liftQ ((LinearMap.range δ).submoduleOf (LinearMap.ker μ)) proj
    fun b ⟨v, hv⟩ =>
      LinearMap.mem_ker.mpr <| Subtype.ext <| by
        have hb : b.1.1 = -endTensorSwapId R V v := (congrArg Prod.fst hv).symm
        simp [proj, hb]
  let inv : ↥(LinearMap.ker (endTensorTrId R V)) →ₗ[R]
      (↥(LinearMap.ker μ) ⧸ (LinearMap.range δ).submoduleOf (LinearMap.ker μ)) :=
    Submodule.mkQ _ ∘ₗ
      { toFun := fun z => ⟨(z.1, endTensorEv R V z.1), LinearMap.mem_ker.mpr <| by simp [μ]⟩
        map_add' := fun _ _ => Subtype.ext <| Prod.ext rfl (map_add _ _ _)
        map_smul' := fun _ _ => Subtype.ext <| Prod.ext rfl (map_smul _ _ _) }
  refine LinearEquiv.ofLinearMap fwd inv (LinearMap.ext fun z => Subtype.ext <| by
    simp [fwd, inv, proj, LinearMap.mem_ker.mp z.2])
    (LinearMap.ext fun q => Submodule.Quotient.induction_on _ q fun b => ?_)
  refine (Submodule.Quotient.eq _).mpr ⟨endTensorTrId R V b.1.1, ?_⟩
  have hbu : b.1.2 = endTensorEv R V b.1.1 := sub_eq_zero.mp (LinearMap.mem_ker.mp b.2)
  exact Prod.ext (by simp [δ, fwd, proj, sub_eq_add_neg])
    (by simp [δ, fwd, proj, htr, hbu, sub_eq_add_neg])

@[simp] theorem endTensorProdHomologyEquivKerTrId_mk
    (htr : LinearMap.trace R V LinearMap.id = -1)
    (b : ↥(LinearMap.ker (LinearMap.snd R (Module.End R V ⊗[R] V) V -
      endTensorEv R V ∘ₗ LinearMap.fst R (Module.End R V ⊗[R] V) V))) :
    (endTensorProdHomologyEquivKerTrId R V htr (Submodule.Quotient.mk b) :
        Module.End R V ⊗[R] V) = b.1.1 - endTensorSwapId R V (endTensorTrId R V b.1.1) := by
  simp [endTensorProdHomologyEquivKerTrId]

@[simp] theorem endTensorProdHomologyEquivKerTrId_symm
    (htr : LinearMap.trace R V LinearMap.id = -1)
    (z : ↥(LinearMap.ker (endTensorTrId R V))) :
    (endTensorProdHomologyEquivKerTrId R V htr).symm z =
      Submodule.Quotient.mk ⟨(z.1, endTensorEv R V z.1), LinearMap.mem_ker.mpr (by simp)⟩ := by
  simp [endTensorProdHomologyEquivKerTrId]

/-- `ε`-eigenspace `ker (endTensorSwap - ε • 1)` in `End_R(V) ⊗[R] V` (unifying `+1` and `-1`). -/
noncomputable def endTensorSwapKer (ε : R) : Submodule R (Module.End R V ⊗[R] V) :=
  LinearMap.ker ((endTensorSwap R V).toLinearMap - ε • 1)

/-- Evaluation `endTensorEv` restricted to `endTensorSwapKer R V ε`. -/
noncomputable def endTensorEvSwapKer (ε : R) : ↥(endTensorSwapKer R V ε) →ₗ[R] V :=
  (endTensorEv R V).comp (endTensorSwapKer R V ε).subtype

/-- Alternating identity embedding `v ↦ id_V ⊗ₜ v - τ(id_V ⊗ₜ v)`. -/
noncomputable def endTensorAltId : V →ₗ[R] Module.End R V ⊗[R] V :=
  TensorProduct.mk R (Module.End R V) V LinearMap.id - endTensorSwapId R V

/-- Conjugation action `endTensorConj g` restricted to `endTensorSwapKer R V ε`. -/
noncomputable def endTensorConjSwapKer (ε : R) (g : V ≃ₗ[R] V) :
    Module.End R ↥(endTensorSwapKer R V ε) :=
  (endTensorConj g).restrict fun z hz => LinearMap.mem_ker.mpr <| by
    change endTensorSwap R V (endTensorConj g z) - ε • endTensorConj g z = 0
    rw [← endTensorConj_swap, ← map_smul, ← map_sub,
      show endTensorSwap R V z - ε • z = 0 from LinearMap.mem_ker.mp hz, map_zero]

/-- Conjugation action `endTensorConj g` restricted to `ker (endTensorEvSwapKer R V ε)`. -/
noncomputable def endTensorConjKerEvSwapKer (ε : R) (g : V ≃ₗ[R] V) :
    Module.End R ↥(LinearMap.ker (endTensorEvSwapKer R V ε)) :=
  (endTensorConjSwapKer R V ε g).restrict fun z hz => LinearMap.mem_ker.mpr <| by
    change endTensorEv R V (endTensorConj g z.1) = 0
    rw [← LinearMap.comp_apply, endTensorEv_comp_conj, LinearMap.comp_apply,
      show endTensorEv R V z.1 = 0 from LinearMap.mem_ker.mp hz, map_zero]

/-- Trace-contraction formula in terms of `endTensorEquivHom` for any finite basis `b`. -/
theorem endTensorTrId_eq_sum_coord {ι : Type*} [Fintype ι] (b : Module.Basis ι R V)
    (z : Module.End R V ⊗[R] V) :
    endTensorTrId R V z =
      ∑ i, (TensorProduct.lid R V) (((b.coord i).rTensor V) (endTensorEquivHom R V z (b i))) := by
  have h : endTensorTrId R V =
      ∑ i, (TensorProduct.lid R V).toLinearMap ∘ₗ (b.coord i).rTensor V ∘ₗ
        LinearMap.applyₗ (b i) ∘ₗ (endTensorEquivHom R V).toLinearMap :=
    endTensor_ext_smulRight R V fun α w v => by
      simp only [endTensorTrId_tmul, LinearMap.trace_smulRight, LinearMap.sum_apply,
        LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearMap.applyₗ_apply_apply,
        endTensorEquivHom_tmul_apply, smulRight_apply, LinearMap.rTensor_tmul,
        map_smul, smul_eq_mul, TensorProduct.lid_tmul, ← Finset.sum_smul]
      congr 1
      calc α w = α (∑ i, b.repr w i • b i) := congrArg α (b.sum_repr w).symm
        _ = ∑ i, b.repr w i * α (b i) := by rw [map_sum]; simp [map_smul, smul_eq_mul]
        _ = ∑ i, α (b i) * b.coord i w := Finset.sum_congr rfl fun _ _ => mul_comm _ _
  simpa [LinearMap.sum_apply] using LinearMap.congr_fun h z

/-- Surjectivity of `endTensorEv` on the symmetric part `endTensorSwapKer R V 1` over any
`[CommRing R]` and finite free `V` (zero dimension hypothesis required). -/
theorem endTensorEvSym_surjective : Function.Surjective (endTensorEvSwapKer R V 1) := by
  classical
  let b := Module.Free.chooseBasis R V
  intro v
  let z : Module.End R V ⊗[R] V :=
    ∑ i, b.coord i v • ((b.coord i).smulRight (b i) ⊗ₜ[R] b i)
  have hz : z ∈ endTensorSwapKer R V 1 := LinearMap.mem_ker.mpr <| by
    change endTensorSwap R V z - (1 : R) • z = 0
    simp [z, map_sum, map_smul, endTensorSwap_smulRight]
  refine ⟨⟨z, hz⟩, ?_⟩
  simp [endTensorEvSwapKer, z, map_sum, map_smul, b.sum_repr]

/-- Equivariant splitting `endTensorSwapKer R V (-1) ≃ₗ[R] ker (endTensorEvSwapKer R V (-1)) × V`
under only `IsUnit (1 - LinearMap.trace R V LinearMap.id)` (no `IsUnit 2` required). -/
noncomputable def endTensorAltSplitEquiv (hu : IsUnit (1 - LinearMap.trace R V LinearMap.id)) :
    ↥(endTensorSwapKer R V (-1)) ≃ₗ[R] ↥(LinearMap.ker (endTensorEvSwapKer R V (-1))) × V :=
  let s : V →ₗ[R] ↥(endTensorSwapKer R V (-1)) :=
    (↑hu.unit⁻¹ : R) • (endTensorAltId R V).codRestrict (endTensorSwapKer R V (-1)) fun v =>
      LinearMap.mem_ker.mpr <| by
        change endTensorSwap R V (LinearMap.id ⊗ₜ[R] v - endTensorSwapId R V v) -
          (-1 : R) • (LinearMap.id ⊗ₜ[R] v - endTensorSwapId R V v) = 0
        rw [map_sub, show endTensorSwap R V (LinearMap.id ⊗ₜ[R] v) = endTensorSwapId R V v from rfl,
          show endTensorSwap R V (endTensorSwapId R V v) = LinearMap.id ⊗ₜ[R] v from
            endTensorSwap_swap R V (LinearMap.id ⊗ₜ[R] v), neg_one_smul, sub_neg_eq_add]
        abel
  LinearEquiv.ofSplitExact (LinearMap.ker (endTensorEvSwapKer R V (-1))).subtype
    (endTensorEvSwapKer R V (-1)) s Subtype.val_injective (Submodule.range_subtype _)
    (LinearMap.ext fun v => by
      simp only [LinearMap.comp_apply, LinearMap.id_apply, s, LinearMap.smul_apply,
        LinearMap.codRestrict_apply, endTensorEvSwapKer, Submodule.coe_subtype, endTensorAltId,
        LinearMap.sub_apply, TensorProduct.mk_apply, map_smul, map_sub, endTensorEv_tmul,
        endTensorEv_swapId]
      rw [show v - LinearMap.trace R V LinearMap.id • v =
          (1 - LinearMap.trace R V LinearMap.id) • v by rw [sub_smul, one_smul], smul_smul,
        (congrArg ((↑hu.unit⁻¹ : R) * ·) hu.unit_spec).symm.trans hu.unit.inv_mul, one_smul])

theorem endTensorAltSplitEquiv_intertwine (hu : IsUnit (1 - LinearMap.trace R V LinearMap.id))
    (g : V ≃ₗ[R] V) :
    (endTensorAltSplitEquiv R V hu).toLinearMap ∘ₗ endTensorConjSwapKer R V (-1) g =
      ((endTensorConjKerEvSwapKer R V (-1) g).prodMap g.toLinearMap) ∘ₗ
        (endTensorAltSplitEquiv R V hu).toLinearMap := by
  have halt : endTensorConj g ∘ₗ endTensorAltId R V = endTensorAltId R V ∘ₗ g.toLinearMap :=
    LinearMap.ext fun v => (endTensorEquivHom R V).injective <| LinearMap.ext fun u => by
      simp [endTensorAltId, endTensorEquivHom_conj, TensorProduct.map_tmul]
  refine LinearMap.ext fun z => (endTensorAltSplitEquiv R V hu).symm.injective <| Subtype.ext ?_
  have hz : (endTensorAltSplitEquiv R V hu z).1.1.1 +
      (↑hu.unit⁻¹ : R) • endTensorAltId R V (endTensorAltSplitEquiv R V hu z).2 = z.1 :=
    congrArg Subtype.val ((endTensorAltSplitEquiv R V hu).symm_apply_apply z)
  rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply]
  change endTensorConj g z.1 =
    endTensorConj g (endTensorAltSplitEquiv R V hu z).1.1.1 +
      (↑hu.unit⁻¹ : R) • endTensorAltId R V (g (endTensorAltSplitEquiv R V hu z).2)
  rw [← hz, map_add, map_smul, ← LinearMap.comp_apply, halt]
  rfl

/-- Canonical identification of the `ε`-eigenspace of `endTensorSwap` with
`Dual R V ⊗[R] ker (comm - ε • 1)` for arbitrary `ε : R` (unifying `E_+` and `E_-`). -/
noncomputable def endTensorSwapKerEquivDualTensor (ε : R) :
    ↥(endTensorSwapKer R V ε) ≃ₗ[R]
      Module.Dual R V ⊗[R] ↥(LinearMap.ker ((TensorProduct.comm R V V).toLinearMap - ε • 1)) :=
  let S := LinearMap.ker ((TensorProduct.comm R V V).toLinearMap - ε • 1)
  let eHom : ↥(endTensorSwapKer R V ε) ≃ₗ[R] (V →ₗ[R] ↥S) :=
    LinearEquiv.ofLinearMap
      { toFun := fun z => (endTensorEquivHom R V z.1).codRestrict S fun u =>
          LinearMap.mem_ker.mpr <| by
            have hz : endTensorSwap R V z.1 = ε • z.1 := sub_eq_zero.mp (LinearMap.mem_ker.mp z.2)
            have h := LinearMap.congr_fun (endTensorEquivHom_swap R V z.1) u
            simp only [hz, map_smul, LinearMap.smul_apply, LinearMap.comp_apply,
              LinearEquiv.coe_toLinearMap] at h
            exact sub_eq_zero.mpr h.symm
        map_add' := fun _ _ => LinearMap.ext fun _ => Subtype.ext (by simp)
        map_smul' := fun _ _ => LinearMap.ext fun _ => Subtype.ext (by simp) }
      { toFun := fun f => ⟨(endTensorEquivHom R V).symm (S.subtype ∘ₗ f),
          LinearMap.mem_ker.mpr <| (endTensorEquivHom R V).injective <| LinearMap.ext fun u => by
            have hfu : TensorProduct.comm R V V (f u).1 - ε • (f u).1 = 0 :=
              LinearMap.mem_ker.mp (f u).2
            simpa [endTensorEquivHom_swap, Module.End.one_apply] using hfu⟩
        map_add' := fun _ _ => Subtype.ext (by simp [LinearMap.comp_add])
        map_smul' := fun _ _ => Subtype.ext (by simp [LinearMap.comp_smul]) }
      (LinearMap.ext fun _ => LinearMap.ext fun _ => Subtype.ext (by simp))
      (LinearMap.ext fun _ => Subtype.ext <| (endTensorEquivHom R V).injective <|
        LinearMap.ext fun _ => by simp)
  eHom.trans (dualTensorHomEquiv R V ↥S).symm

theorem endTensorSwapKerEquivDualTensor_intertwine (ε : R) (g : V ≃ₗ[R] V) :
    (endTensorSwapKerEquivDualTensor R V ε).toLinearMap ∘ₗ endTensorConjSwapKer R V ε g =
      TensorProduct.map g.symm.toLinearMap.dualMap
        ((TensorProduct.map g.toLinearMap g.toLinearMap).restrict fun t ht =>
          LinearMap.mem_ker.mpr <| by
            change TensorProduct.comm R V V (TensorProduct.map g.toLinearMap g.toLinearMap t) -
              ε • TensorProduct.map g.toLinearMap g.toLinearMap t = 0
            rw [← TensorProduct.map_comm, ← map_smul, ← map_sub,
              show TensorProduct.comm R V V t - ε • t = 0 from LinearMap.mem_ker.mp ht,
              map_zero]) ∘ₗ
        (endTensorSwapKerEquivDualTensor R V ε).toLinearMap := by
  let S := LinearMap.ker ((TensorProduct.comm R V V).toLinearMap - ε • 1)
  have hdual : ∀ (h : Module.End R ↥S) (t : Module.Dual R V ⊗[R] ↥S) (u : V),
      dualTensorHomEquiv R V ↥S (TensorProduct.map g.symm.toLinearMap.dualMap h t) u =
        h (dualTensorHomEquiv R V ↥S t (g.symm u)) := fun h t u =>
    TensorProduct.inductionOn t (fun α w => by simp [dualTensorHomEquiv])
      (fun _ _ h₁ h₂ => by simp only [map_add, LinearMap.add_apply, h₁, h₂])
  refine LinearMap.ext fun z => (dualTensorHomEquiv R V ↥S).injective <|
    LinearMap.ext fun u => Subtype.ext ?_
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, hdual,
    endTensorSwapKerEquivDualTensor, LinearEquiv.trans_apply]
  dsimp only [S]
  rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
  exact LinearMap.congr_fun (endTensorEquivHom_conj R V g z.1) u

end FiniteFree

end Module.End
