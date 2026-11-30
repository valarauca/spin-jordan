module

public import SpinJordan.Proof.Clifford
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.RingTheory.SimpleRing.Congr
public import Mathlib.RingTheory.SimpleRing.Matrix

set_option linter.style.header false

/-!
# The tensor lemma (R-Sp)

Proof of `isSpinAction_prod`, extend Prop. 2.2 (`results/sp-spin-unipotent-extend.md`,
organize-archive c2ff495). In characteristic 2,
`Γ(x₁, x₂) = Γ₁(x₁) ⊗ 1 + 1 ⊗ Γ₂(x₂)` is a Clifford map for `q₁ ⊥ q₂` on `S₁ ⊗ S₂`, since the two
summands commute and the cross term `2 Γ₁(x₁) ⊗ Γ₂(x₂)` vanishes. `T₁ ⊗ T₂` is a spin action of
`g₁ ⊕ g₂` for it, with shift `μ₁ ⊕ μ₂`. Skolem-Noether carries any other spin module for
`q₁ ⊥ q₂` onto this one, and two spin actions of one element differ by a scalar.

The source shows that `Γ` is the spin module by counting dimensions. Here generation of
`End(S₁ ⊗ S₂)` comes from simplicity: `Cl(V, q) ≅ End S` for any spin module `S`, so `Cl(V, q)` is
a simple ring, the lift of `Γ` to `Cl(V, q)` is injective, and it is onto by dimensions.

* `isSimpleRing_end` : `End S` is a simple ring.
* `IsSpinModule.of_sq` : a Clifford map of the right dimension, for a form that has a spin module,
  is a spin module.
* `tensorGamma`, `tensorGamma_mul_self` and `isSpinAction_tensorGamma` : the Clifford map on
  `S₁ ⊗ S₂` and the spin action `T₁ ⊗ T₂`.
* `isSpinAction_prod_proof` : the statement.
-/

@[expose] public section

namespace SpinJordan

open Module TensorProduct

section Simple

variable {K S : Type*} [Field K] [AddCommGroup S] [Module K S]

/-- `End S` is a simple ring for a nonzero finite-dimensional `S`, through the matrix algebra. -/
theorem isSimpleRing_end [FiniteDimensional K S] [Nontrivial S] :
    IsSimpleRing (Module.End K S) := by
  have hpos : 0 < finrank K S := Module.finrank_pos
  have : Nonempty (Fin (finrank K S)) := ⟨⟨0, hpos⟩⟩
  exact IsSimpleRing.of_ringEquiv
    (LinearMap.toMatrixAlgEquiv (Module.finBasis K S)).symm.toRingEquiv inferInstance

end Simple

section Generate

/-- If `a² = 2ⁿ` then `a = 2^(n / 2)`. -/
theorem eq_two_pow_div_two_of_mul_self_eq {a n : ℕ} (h : a * a = 2 ^ n) : a = 2 ^ (n / 2) := by
  obtain ⟨k, -, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (Dvd.intro a h)
  rw [← pow_add] at h
  have hk : k + k = n := Nat.pow_right_injective le_rfl h
  rw [← hk]
  congr 1
  omega

variable {K V S S' : Type*} [Field K] [CharP K 2] [AddCommGroup V] [Module K V]
  [AddCommGroup S] [Module K S] [AddCommGroup S'] [Module K S']

/-- **A Clifford map of the right dimension is a spin module.** If `q` has a spin module `Γ`, then
every Clifford map `Γ'` for `q` on a space `S'` with `(dim S')² = 2^(dim V)` is a spin module. The
lift of `Γ'` to `Cl(V, q) ≅ End S` is injective since `End S` is simple, and onto by dimensions. -/
theorem IsSpinModule.of_sq [FiniteDimensional K V] [FiniteDimensional K S']
    {q : QuadraticForm K V} {Γ : V →ₗ[K] Module.End K S} (hΓ : IsSpinModule q Γ)
    (Γ' : V →ₗ[K] Module.End K S') (hsq' : ∀ x, Γ' x * Γ' x = algebraMap K _ (q x))
    (hdim' : finrank K S' * finrank K S' = 2 ^ finrank K V) : IsSpinModule q Γ' where
  nondegenerate := hΓ.nondegenerate
  sq_eq := hsq'
  finrank_eq := eq_two_pow_div_two_of_mul_self_eq hdim'
  adjoin_eq_top := by
    have : FiniteDimensional K S := hΓ.finiteDimensional
    have : Nontrivial S := Module.nontrivial_of_finrank_pos (R := K) (by
      rw [hΓ.finrank_eq]
      positivity)
    have : Nontrivial S' := Module.nontrivial_of_finrank_pos (R := K) (by
      rw [eq_two_pow_div_two_of_mul_self_eq hdim']
      positivity)
    have : IsSimpleRing (Module.End K S) := isSimpleRing_end
    have : FiniteDimensional K (CliffordAlgebra q) := finiteDimensional_cliffordAlgebra q
    let L := AlgEquiv.ofBijective _
      (lift_bijective Γ hΓ.sq_eq hΓ.adjoin_eq_top hΓ.finrank_mul_self)
    let f := CliffordAlgebra.lift q ⟨Γ', hsq'⟩
    have hφ : Function.Injective ((f.comp (L.symm : Module.End K S →ₐ[K] CliffordAlgebra q) :
        Module.End K S →ₐ[K] Module.End K S') : Module.End K S →+* Module.End K S') :=
      RingHom.injective _
    have hinj : Function.Injective f := fun a b hab ↦ by
      apply L.injective
      apply hφ
      simpa using hab
    have hfin : finrank K (CliffordAlgebra q) = finrank K (Module.End K S') := by
      rw [finrank_cliffordAlgebra, Module.finrank_linearMap, hdim']
    have hsurj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := f.toLinearMap) hfin).mp hinj
    rw [← range_lift Γ' hsq', AlgHom.range_eq_top]
    exact hsurj

end Generate

section Conj

variable {K V S S' : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup S] [Module K S] [AddCommGroup S'] [Module K S']

/-- An intertwiner `e ∘ Γ(x) = Γ'(x) ∘ e` conjugates `Γ` to `Γ'`. -/
theorem conjAlgEquiv_comp_eq {Γ : V →ₗ[K] Module.End K S} {Γ' : V →ₗ[K] Module.End K S'}
    (e : S ≃ₗ[K] S') (he : ∀ x, e.toLinearMap ∘ₗ Γ x = Γ' x ∘ₗ e.toLinearMap) :
    (e.conjAlgEquiv K).toLinearMap ∘ₗ Γ = Γ' := by
  refine LinearMap.ext fun x ↦ ?_
  rw [LinearMap.comp_apply, AlgEquiv.toLinearMap_apply, LinearEquiv.conjAlgEquiv_apply,
    ← LinearMap.comp_assoc, he x, LinearMap.comp_assoc]
  ext s
  simp

end Conj

section Ring

/-- In a ring where `2 = 0`, `(a + b)² = a² + b²` for commuting `a` and `b`. -/
theorem add_mul_self_of_two_eq_zero {R : Type*} [Ring R] (h2 : (2 : R) = 0) {a b : R}
    (hab : Commute a b) : (a + b) * (a + b) = a * a + b * b := by
  rw [add_mul, mul_add, mul_add, hab.eq]
  have h0 : b * a + b * a = 0 := by rw [← two_mul, h2, zero_mul]
  calc a * a + b * a + (b * a + b * b) = a * a + (b * a + b * a) + b * b := by abel
    _ = a * a + b * b := by rw [h0, add_zero]

end Ring

section Tensor

variable {K V₁ V₂ S₁ S₂ : Type*} [Field K]
variable [AddCommGroup V₁] [Module K V₁] [AddCommGroup V₂] [Module K V₂]
variable [AddCommGroup S₁] [Module K S₁] [AddCommGroup S₂] [Module K S₂]

/-- `A ⊗ 1` for a scalar `A = c` is the scalar `c`. -/
theorem map_algebraMap_one (c : K) :
    map (algebraMap K (Module.End K S₁) c) (1 : Module.End K S₂) = algebraMap K _ c := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul_left, TensorProduct.map_one,
    Algebra.algebraMap_eq_smul_one]

/-- `1 ⊗ B` for a scalar `B = c` is the scalar `c`. -/
theorem map_one_algebraMap (c : K) :
    map (1 : Module.End K S₁) (algebraMap K (Module.End K S₂) c) = algebraMap K _ c := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul_right, TensorProduct.map_one,
    Algebra.algebraMap_eq_smul_one]

/-- The Clifford map `(x₁, x₂) ↦ Γ₁(x₁) ⊗ 1 + 1 ⊗ Γ₂(x₂)` on `S₁ ⊗ S₂`. -/
noncomputable def tensorGamma (Γ₁ : V₁ →ₗ[K] Module.End K S₁)
    (Γ₂ : V₂ →ₗ[K] Module.End K S₂) : V₁ × V₂ →ₗ[K] Module.End K (S₁ ⊗[K] S₂) :=
  (LinearMap.rTensorHom S₂ ∘ₗ Γ₁).coprod (LinearMap.lTensorHom S₁ ∘ₗ Γ₂)

/-- `tensorGamma Γ₁ Γ₂ (x₁, x₂) = Γ₁(x₁) ⊗ 1 + 1 ⊗ Γ₂(x₂)`. -/
theorem tensorGamma_apply (Γ₁ : V₁ →ₗ[K] Module.End K S₁) (Γ₂ : V₂ →ₗ[K] Module.End K S₂)
    (x : V₁ × V₂) : tensorGamma Γ₁ Γ₂ x = map (Γ₁ x.1) 1 + map 1 (Γ₂ x.2) :=
  rfl

variable [CharP K 2]

/-- **The cross terms vanish.** `tensorGamma Γ₁ Γ₂` is a Clifford map for `q₁ ⊥ q₂`. -/
theorem tensorGamma_mul_self {q₁ : QuadraticForm K V₁} {q₂ : QuadraticForm K V₂}
    {Γ₁ : V₁ →ₗ[K] Module.End K S₁} {Γ₂ : V₂ →ₗ[K] Module.End K S₂}
    (h₁ : ∀ x, Γ₁ x * Γ₁ x = algebraMap K _ (q₁ x))
    (h₂ : ∀ x, Γ₂ x * Γ₂ x = algebraMap K _ (q₂ x)) (x : V₁ × V₂) :
    tensorGamma Γ₁ Γ₂ x * tensorGamma Γ₁ Γ₂ x =
      algebraMap K _ (QuadraticMap.prod q₁ q₂ x) := by
  have h2 : (2 : Module.End K (S₁ ⊗[K] S₂)) = 0 := two_eq_zero_of_charP (K := K)
  have hc : Commute (map (Γ₁ x.1) (1 : Module.End K S₂)) (map (1 : Module.End K S₁) (Γ₂ x.2)) := by
    rw [Commute, SemiconjBy, ← TensorProduct.map_mul, ← TensorProduct.map_mul, mul_one, one_mul,
      mul_one, one_mul]
  rw [tensorGamma_apply, add_mul_self_of_two_eq_zero h2 hc, ← TensorProduct.map_mul,
    ← TensorProduct.map_mul, h₁, h₂, mul_one, one_mul, map_algebraMap_one, map_one_algebraMap,
    QuadraticMap.prod_apply, map_add]

omit [CharP K 2] in
/-- **`T₁ ⊗ T₂` is a spin action of `g₁ ⊕ g₂`** for `tensorGamma Γ₁ Γ₂`, with shift `μ₁ ⊕ μ₂`. -/
theorem isSpinAction_tensorGamma {Γ₁ : V₁ →ₗ[K] Module.End K S₁}
    {Γ₂ : V₂ →ₗ[K] Module.End K S₂} {g₁ : V₁ →ₗ[K] V₁} {g₂ : V₂ →ₗ[K] V₂}
    {T₁ : Module.End K S₁} {T₂ : Module.End K S₂} (hT₁ : IsSpinAction Γ₁ g₁ T₁)
    (hT₂ : IsSpinAction Γ₂ g₂ T₂) :
    IsSpinAction (tensorGamma Γ₁ Γ₂) (LinearMap.prodMap g₁ g₂) (map T₁ T₂) := by
  obtain ⟨⟨u₁, rfl⟩, μ₁, hμ₁⟩ := hT₁
  obtain ⟨⟨u₂, rfl⟩, μ₂, hμ₂⟩ := hT₂
  refine ⟨⟨⟨map u₁ u₂, map ↑u₁⁻¹ ↑u₂⁻¹, ?_, ?_⟩, rfl⟩, μ₁.coprod μ₂, fun x ↦ ?_⟩
  · rw [← TensorProduct.map_mul, Units.mul_inv, Units.mul_inv, TensorProduct.map_one]
  · rw [← TensorProduct.map_mul, Units.inv_mul, Units.inv_mul, TensorProduct.map_one]
  refine TensorProduct.ext' fun s₁ s₂ ↦ ?_
  have e₁ := LinearMap.congr_fun (hμ₁ x.1) s₁
  have e₂ := LinearMap.congr_fun (hμ₂ x.2) s₂
  simp only [Module.End.mul_apply, LinearMap.add_apply, Module.algebraMap_end_apply] at e₁ e₂
  simp only [Module.End.mul_apply, tensorGamma_apply, LinearMap.add_apply, map_tmul,
    Module.End.one_apply, LinearMap.prodMap_apply, LinearMap.coprod_apply,
    Module.algebraMap_end_apply, map_add, e₁, e₂, add_tmul, tmul_add, smul_tmul',
    tmul_smul]
  abel

end Tensor

section Prod

variable {K : Type*} [Field K] [CharP K 2]
variable {V₁ V₂ S S₁ S₂ : Type*}
variable [AddCommGroup V₁] [Module K V₁] [AddCommGroup V₂] [Module K V₂]
variable [AddCommGroup S] [Module K S] [AddCommGroup S₁] [Module K S₁]
variable [AddCommGroup S₂] [Module K S₂]

/-- `tensorGamma Γ₁ Γ₂` is a spin module for `q₁ ⊥ q₂` whenever `q₁ ⊥ q₂` has one. -/
theorem IsSpinModule.tensorGamma [FiniteDimensional K V₁] [FiniteDimensional K V₂]
    {q₁ : QuadraticForm K V₁} {q₂ : QuadraticForm K V₂} {Γ₁ : V₁ →ₗ[K] Module.End K S₁}
    {Γ₂ : V₂ →ₗ[K] Module.End K S₂} {Γ : V₁ × V₂ →ₗ[K] Module.End K S}
    (hΓ₁ : IsSpinModule q₁ Γ₁) (hΓ₂ : IsSpinModule q₂ Γ₂)
    (hΓ : IsSpinModule (QuadraticMap.prod q₁ q₂) Γ) :
    IsSpinModule (QuadraticMap.prod q₁ q₂) (tensorGamma Γ₁ Γ₂) := by
  have : FiniteDimensional K S₁ := hΓ₁.finiteDimensional
  have : FiniteDimensional K S₂ := hΓ₂.finiteDimensional
  refine hΓ.of_sq _ (tensorGamma_mul_self hΓ₁.sq_eq hΓ₂.sq_eq) ?_
  rw [Module.finrank_tensorProduct, Module.finrank_prod, pow_add, ← hΓ₁.finrank_mul_self,
    ← hΓ₂.finrank_mul_self]
  ring

/-- **Statement 3, `isSpinAction_prod`** (extend Prop. 2.2, the tensor lemma (R-Sp)). -/
theorem isSpinAction_prod_proof [FiniteDimensional K V₁] [FiniteDimensional K V₂]
    {q₁ : QuadraticForm K V₁} {q₂ : QuadraticForm K V₂} {Γ₁ : V₁ →ₗ[K] Module.End K S₁}
    {Γ₂ : V₂ →ₗ[K] Module.End K S₂} {Γ : V₁ × V₂ →ₗ[K] Module.End K S}
    (hΓ₁ : IsSpinModule q₁ Γ₁) (hΓ₂ : IsSpinModule q₂ Γ₂)
    (hΓ : IsSpinModule (QuadraticMap.prod q₁ q₂) Γ)
    {g₁ : V₁ →ₗ[K] V₁} {g₂ : V₂ →ₗ[K] V₂} {T₁ : Module.End K S₁} {T₂ : Module.End K S₂}
    {T : Module.End K S} (hT₁ : IsSpinAction Γ₁ g₁ T₁) (hT₂ : IsSpinAction Γ₂ g₂ T₂)
    (hT : IsSpinAction Γ (LinearMap.prodMap g₁ g₂) T) :
    ∃ (c : K) (e : S ≃ₗ[K] S₁ ⊗[K] S₂), c ≠ 0 ∧ ∀ s, e (T s) = c • map T₁ T₂ (e s) := by
  have : FiniteDimensional K S := hΓ.finiteDimensional
  have hΓ' := IsSpinModule.tensorGamma hΓ₁ hΓ₂ hΓ
  have : FiniteDimensional K (S₁ ⊗[K] S₂) := hΓ'.finiteDimensional
  have : Nontrivial (S₁ ⊗[K] S₂) := Module.nontrivial_of_finrank_pos (R := K) (by
    rw [hΓ'.finrank_eq]
    positivity)
  obtain ⟨e, he⟩ := exists_linearEquiv_comp_eq Γ (SpinJordan.tensorGamma Γ₁ Γ₂) hΓ.sq_eq
    hΓ'.sq_eq hΓ.adjoin_eq_top hΓ'.adjoin_eq_top hΓ.finrank_mul_self hΓ'.finrank_mul_self
  have h2 := hT.conj e
  rw [conjAlgEquiv_comp_eq e he] at h2
  have hT₁₂ := isSpinAction_tensorGamma hT₁ hT₂
  obtain ⟨c, hc⟩ := IsSpinAction.exists_eq_smul hΓ' h2 hT₁₂
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [zero_smul] at hc
    exact not_isUnit_zero (hc ▸ hT₁₂.1)
  refine ⟨c⁻¹, e, inv_ne_zero hc0, fun s ↦ ?_⟩
  rw [hc, LinearMap.smul_apply, smul_smul, inv_mul_cancel₀ hc0, one_smul,
    LinearEquiv.conjAlgEquiv_apply]
  simp

end Prod

end SpinJordan
