module

public import SpinJordan.Bridge.SpinAction

set_option linter.style.header false

/-!
# Existence and uniqueness of the unipotent spin action

Proofs of `exists_isSpinAction` and `isSpinAction_unique` (extend Prop. 1.1 and 1.2,
`results/sp-spin-unipotent-extend.md`, organize-archive c2ff495), stated here with the same
hypotheses and conclusions as in `SpinJordan/Statements.lean`.

* Existence. TauCeti's symplectic basis makes the polar form of `q` that of `dualProd K (K^m)`,
  TauCeti's Fock model is a spin module for `dualProd`, and a square root `ν` of the
  Frobenius-semilinear form `q - dualProd ∘ φ` shifts it to a spin module for `q`
  (`IsSpinModule.comp_add`). Skolem-Noether gives a spin action of `u`, and a scalar multiple of
  it is unipotent (`IsSpinAction.exists_smul_isUnipotent`).
* Uniqueness. `q' = q + ν²`, so `Γ + ν` is a spin module for `q'` on `S` and `T` is a spin action
  for it. Skolem-Noether gives `e : S ≅ S'` with `e (Γ + ν) e⁻¹ = Γ'`. Then `e T e⁻¹` and `T'` are
  unipotent spin actions of `u` on `Γ'`, so they differ by a scalar, which is `1`.
-/

@[expose] public section

namespace SpinJordan

open Module

variable {K : Type*} [Field K] [CharP K 2]
variable {V S S' : Type*} [AddCommGroup V] [Module K V]
variable [AddCommGroup S] [Module K S] [AddCommGroup S'] [Module K S']

omit [CharP K 2] in
/-- A unipotent endomorphism is surjective. -/
theorem IsUnipotent.surjective {u : Module.End K V} (hu : IsUnipotent u) :
    Function.Surjective u := by
  have h := hu.isUnit_one_add
  rw [add_sub_cancel] at h
  exact ((Module.End.isUnit_iff u).mp h).surjective

/-- **Statement 1, `exists_isSpinAction`** (extend Prop. 1.1, with the unipotent
normalization). -/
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
  have hΓ₁ := (isSpinModule_hyperbolic (K := K) (M := Fin m → K)).comp_add φ hq ν fun x ↦ by
    have h := hν x
    simp only [hQ₀, QuadraticMap.comp_apply, LinearEquiv.coe_coe] at h
    rw [h]
    ring
  obtain ⟨T, hT⟩ := hΓ₁.exists_isSpinAction hsp hu.surjective
  obtain ⟨c, hc, hcT⟩ := hT.exists_smul_isUnipotent hΓ₁ hu
  have : FiniteDimensional K (ExteriorAlgebra K (hypData K (Fin m → K)).W) :=
    hΓ₁.finiteDimensional
  have hfin : finrank K (ExteriorAlgebra K (hypData K (Fin m → K)).W) =
      finrank K (Fin (2 ^ (finrank K V / 2)) → K) := by
    rw [hΓ₁.finrank_eq, Module.finrank_fin_fun]
  let e := LinearEquiv.ofFinrankEq _ _ hfin
  exact ⟨_, _, hΓ₁.conj e, (hT.smul hc).conj e, hcT.conj e⟩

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
  have : Nontrivial S := by
    apply Module.nontrivial_of_finrank_pos (R := K)
    rw [hΓ.finrank_eq]
    positivity
  obtain ⟨ν, hν⟩ := exists_sq_eq_sub_of_polarBilin_eq hqq'
  have hΓ₁ := hΓ.comp_add (LinearEquiv.refl K V) hΓ'.nondegenerate ν fun x ↦ by
    rw [LinearEquiv.refl_apply, hν]
    ring
  set Γ₁ := Γ ∘ₗ (LinearEquiv.refl K V).toLinearMap + Algebra.linearMap K (Module.End K S) ∘ₗ ν
    with hΓ₁def
  have hΓ₁x : ∀ x, Γ₁ x = Γ x + algebraMap K _ (ν x) := fun x ↦ rfl
  have hT₁ : IsSpinAction Γ₁ u T := by
    obtain ⟨hTu', μ, hμ⟩ := hT
    refine ⟨hTu', μ + ν - ν ∘ₗ u, fun x ↦ ?_⟩
    rw [hΓ₁x, hΓ₁x, mul_add, hμ x, ← Algebra.commutes]
    simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.coe_comp, Function.comp_apply,
      map_sub, map_add, add_mul, sub_mul]
    abel
  obtain ⟨e, he⟩ := exists_linearEquiv_comp_eq Γ₁ Γ' hΓ₁.sq_eq hΓ'.sq_eq hΓ₁.adjoin_eq_top
    hΓ'.adjoin_eq_top hΓ₁.finrank_mul_self hΓ'.finrank_mul_self
  have hconj : (e.conjAlgEquiv K).toLinearMap ∘ₗ Γ₁ = Γ' := by
    refine LinearMap.ext fun x ↦ ?_
    rw [LinearMap.comp_apply, AlgEquiv.toLinearMap_apply, LinearEquiv.conjAlgEquiv_apply,
      ← LinearMap.comp_assoc, he x, LinearMap.comp_assoc]
    ext s
    simp
  have h2 := hT₁.conj e
  rw [hconj] at h2
  obtain ⟨c, hc⟩ := IsSpinAction.exists_eq_smul hΓ' h2 hT'
  have : Nontrivial S' := e.injective.nontrivial
  have hc1 : c = 1 := eq_one_of_isUnipotent_smul (hTu.conj e) (hc ▸ hT'u)
  refine ⟨e, fun s ↦ ?_⟩
  rw [hc, hc1, one_smul, LinearEquiv.conjAlgEquiv_apply]
  simp

end SpinJordan
