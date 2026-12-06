module

public import SpinJordan.Defs
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import JordanCore.Basic
import SpinJordan.Bridge.SpinAction
import SpinJordan.Proof.Clifford
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option linter.style.header false

/-!
# SpinJordan.Proof.SpinAction

Proofs of `exists_isSpinAction` and `isSpinAction_unique` (extend Prop. 1.1 and 1.2): existence
and conjugacy-uniqueness of the unipotent spin action over an algebraically closed field of
characteristic 2.
-/

public section

namespace SpinJordan

open Module JordanCore

variable {K : Type*} [Field K] [CharP K 2]
variable {V S S' : Type*} [AddCommGroup V] [Module K V]
variable [AddCommGroup S] [Module K S] [AddCommGroup S'] [Module K S']

/-- **Statement 1, `exists_isSpinAction`** (extend Prop. 1.1, unipotent normalization). -/
theorem exists_isSpinAction_proof [IsAlgClosed K] [FiniteDimensional K V] (q : QuadraticForm K V)
    (hq : q.polarBilin.Nondegenerate) (u : V →ₗ[K] V) (hu : IsUnipotent u)
    (hsp : ∀ x y, q.polarBilin (u x) (u y) = q.polarBilin x y) :
    ∃ (Γ : V →ₗ[K] Module.End K (Fin (2 ^ (finrank K V / 2)) → K))
      (T : Module.End K (Fin (2 ^ (finrank K V / 2)) → K)),
      IsSpinModule q Γ ∧ IsSpinAction Γ u T ∧ IsUnipotent T := by
  obtain ⟨m, φ, hφ⟩ := exists_linearEquiv_polarBilin_dualProd q hq
  set Q₀ := (QuadraticForm.dualProd K (Fin m → K)).comp φ.toLinearMap with hQ₀
  have hpol : Q₀.polarBilin = q.polarBilin := by
    ext x y
    simpa [hQ₀, QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar] using hφ x y
  obtain ⟨ν, hν⟩ := exists_sq_eq_sub_of_polarBilin_eq hpol
  have hΓ₁ := (isSpinModule_extGamma (K := K) (M := Fin m → K)).comp_add φ hq ν fun x ↦ by
    have h := hν x
    simp only [hQ₀, QuadraticMap.comp_apply, LinearEquiv.coe_coe] at h
    rw [h]; ring
  have hsurj : Function.Surjective u :=
    ((Module.End.isUnit_iff u).mp (isUnit_of_isUnipotent hu)).surjective
  obtain ⟨T, hT⟩ := hΓ₁.exists_isSpinAction hsp hsurj
  obtain ⟨c, hc, hcT⟩ := hT.exists_smul_isUnipotent hΓ₁ hu
  have : FiniteDimensional K (ExteriorAlgebra K (Fin m → K)) := hΓ₁.finiteDimensional
  have hfin : finrank K (ExteriorAlgebra K (Fin m → K)) =
      finrank K (Fin (2 ^ (finrank K V / 2)) → K) := by
    rw [hΓ₁.finrank_eq, Module.finrank_fin_fun]
  let e := LinearEquiv.ofFinrankEq _ _ hfin
  exact ⟨_, _, hΓ₁.conj e, (hT.smul hc).conj e, isUnipotent_conjAlgEquiv hcT e⟩

/-- **Statement 2, `isSpinAction_unique`** (extend Prop. 1.1 and 1.2). -/
theorem isSpinAction_unique_proof [IsAlgClosed K] [FiniteDimensional K V]
    {q q' : QuadraticForm K V} (hqq' : q.polarBilin = q'.polarBilin)
    {Γ : V →ₗ[K] Module.End K S} {Γ' : V →ₗ[K] Module.End K S'} (hΓ : IsSpinModule q Γ)
    (hΓ' : IsSpinModule q' Γ') {u : V →ₗ[K] V} {T : Module.End K S} {T' : Module.End K S'}
    (hT : IsSpinAction Γ u T) (hTu : IsUnipotent T)
    (hT' : IsSpinAction Γ' u T') (hT'u : IsUnipotent T') :
    ∃ e : S ≃ₗ[K] S', ∀ s, e (T s) = T' (e s) := by
  have : FiniteDimensional K S := hΓ.finiteDimensional
  have : FiniteDimensional K S' := hΓ'.finiteDimensional
  have : Nontrivial S :=
    Module.nontrivial_of_finrank_pos (R := K) (by rw [hΓ.finrank_eq]; positivity)
  obtain ⟨ν, hν⟩ := exists_sq_eq_sub_of_polarBilin_eq hqq'
  have hΓ₁ := hΓ.comp_add (LinearEquiv.refl K V) hΓ'.nondegenerate ν fun x ↦ by
    rw [LinearEquiv.refl_apply, hν]; ring
  set Γ₁ := Γ ∘ₗ (LinearEquiv.refl K V).toLinearMap + Algebra.linearMap K (Module.End K S) ∘ₗ ν
  have hT₁ : IsSpinAction Γ₁ u T := hT.add_shift ν fun _ ↦ rfl
  obtain ⟨e, he⟩ := exists_linearEquiv_comp_eq Γ₁ Γ' hΓ₁.sq_eq hΓ'.sq_eq hΓ₁.adjoin_eq_top
    hΓ'.adjoin_eq_top hΓ₁.finrank_mul_self hΓ'.finrank_mul_self
  have h2 := hT₁.conj e
  rw [conjAlgEquiv_comp_eq e he] at h2
  obtain ⟨c, hc⟩ := IsSpinAction.exists_eq_smul hΓ' h2 hT'
  have : Nontrivial S' := e.injective.nontrivial
  have hc1 : c = 1 := eq_one_of_isUnipotent_smul (isUnipotent_conjAlgEquiv hTu e) (hc ▸ hT'u)
  refine ⟨e, fun s ↦ ?_⟩
  rw [hc, hc1, one_smul, LinearEquiv.conjAlgEquiv_apply]
  simp

end SpinJordan
