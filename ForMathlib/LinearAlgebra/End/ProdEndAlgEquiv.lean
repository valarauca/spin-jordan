/-
Copyright (c) 2026 Spin-Jordan Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Algebra.Central.End
import Mathlib.Algebra.Module.Projective
import Mathlib.LinearAlgebra.GeneralLinearGroup.AlgEquiv

/-!
# Classification of Algebra Isomorphisms Between Products of Endomorphism Algebras

Establishes factorwise splitting of `R`-algebra equivalences `(A₁ × B₁) ≃ₐ[R] A₂ × B₂` when
central idempotents are trivial (`0` or `1`), and specializes to products of endomorphism algebras
of arbitrary projective modules over a semifield `K` (without `[Field]`, `[FiniteDimensional]`, or
`[Nontrivial]`):

* `AlgEquiv.prodComm`: commutativity of products of `R`-algebras as an `AlgEquiv`.
* `Algebra.IsCentral.eq_zero_or_one_of_isIdempotentElem`: every central idempotent in a central
  algebra over a semifield is `0` or `1` (without `[Nontrivial]` or `[FaithfulSMul]`).
* `Algebra.IsCentral.end_of_projective`: `Module.End K M` is a central `K`-algebra for any
  projective module `M` over a semifield `K` (non-instance theorem to avoid diamonds with
  `Algebra.IsCentral.instEnd`).
* `AlgEquiv.prod_eq_prodCongr_or_swap`: over any `[CommSemiring R]`, any `R`-algebra equivalence
  `(A₁ × B₁) ≃ₐ[R] A₂ × B₂` between algebras whose central idempotents lie in `{0, 1}` is either
  `φ₁.prodCongr φ₂` or `(φ₁.prodCongr φ₂).trans (AlgEquiv.prodComm R B₂ A₂)`.
* `AlgEquiv.prodEnd_eq_conjAlgEquiv_or_swap`: every `K`-algebra equivalence
  `(Module.End K M₁ × Module.End K M₂) ≃ₐ[K] Module.End K N₁ × Module.End K N₂` for projective
  modules over a semifield `K` is either factorwise conjugation or its swap.
* `LinearMap.comp_smul_eq_smul_comp_iff`: unit-scaling cancellation for arbitrary linear commuting
  squares over `[Semiring R]` and `[Monoid S]`.
-/

/-- Commutativity of products of `R`-algebras as an `AlgEquiv`. -/
@[simps!]
def AlgEquiv.prodComm (R A B : Type*) [CommSemiring R]
    [Semiring A] [Algebra R A] [Semiring B] [Algebra R B] :
    (A × B) ≃ₐ[R] B × A where
  __ := Equiv.prodComm A B
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

/-- In a central algebra over a semifield, every central idempotent is `0` or `1`
(no `Nontrivial` or `FaithfulSMul` required). -/
theorem Algebra.IsCentral.eq_zero_or_one_of_isIdempotentElem
    {K A : Type*} [Semifield K] [Semiring A] [Algebra K A] [Algebra.IsCentral K A]
    {e : A} (he : e ∈ Subalgebra.center K A) (hid : IsIdempotentElem e) :
    e = 0 ∨ e = 1 := by
  rw [Algebra.IsCentral.center_eq_bot K A, Algebra.mem_bot] at he
  obtain ⟨c, rfl⟩ := he
  rcases eq_or_ne c 0 with rfl | hc
  · exact Or.inl (map_zero _)
  · refine Or.inr ?_
    obtain ⟨u, hu⟩ := (IsUnit.mk0 c hc).map (algebraMap K A)
    rw [← hu] at hid ⊢
    calc (u : A) = (↑u⁻¹ : A) * ((u : A) * (u : A)) := by
          rw [← mul_assoc, Units.inv_mul, one_mul]
      _ = (↑u⁻¹ : A) * (u : A) := by rw [hid.eq]
      _ = 1 := Units.inv_mul u

/-- `Module.End K M` is a central `K`-algebra for any projective module `M` over a semifield `K`
(matching the typeclass level of `AlgEquiv.eq_linearEquivConjAlgEquiv`; not an `instance` to avoid
typeclass diamonds with `Algebra.IsCentral.instEnd`). -/
theorem Algebra.IsCentral.end_of_projective
    {K M : Type*} [Semifield K] [AddCommMonoid M] [Module K M] [Module.Projective K M] :
    Algebra.IsCentral K (Module.End K M) := by
  refine ⟨fun T hT => ?_⟩
  rw [Algebra.mem_bot]
  rcases subsingleton_or_nontrivial M with _ | ⟨⟨v, w, hvw⟩⟩
  · exact ⟨0, Subsingleton.elim _ _⟩
  · have hx : ∃ x : M, x ≠ 0 := by
      by_contra h
      push Not at h
      exact hvw ((h v).trans (h w).symm)
    obtain ⟨x, hx⟩ := hx
    obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_eq_one K hx
    refine ⟨φ (T x), LinearMap.ext fun y => ?_⟩
    have hcomm := LinearMap.congr_fun (Subalgebra.mem_center_iff.mp hT (φ.smulRight y)) x
    simpa [Module.End.mul_apply, Algebra.algebraMap_eq_smul_one, hφ] using hcomm

section ProdAlgEquiv

variable {R A₁ B₁ A₂ B₂ : Type*} [CommSemiring R]
  [Semiring A₁] [Algebra R A₁] [Semiring B₁] [Algebra R B₁]
  [Semiring A₂] [Algebra R A₂] [Semiring B₂] [Algebra R B₂]

private theorem exists_prodEquivLeft (Φ : (A₁ × B₁) ≃ₐ[R] A₂ × B₂) (h10 : Φ (1, 0) = (1, 0)) :
    ∃ φ : A₁ ≃ₐ[R] A₂, ∀ a, Φ (a, 0) = (φ a, 0) := by
  have h10s : Φ.symm (1, 0) = (1, 0) := by
    rw [← h10, Φ.symm_apply_apply]
  have hfst : ∀ a : A₁, Φ (a, 0) = ((Φ (a, 0)).1, 0) := fun a => by
    have h := map_mul Φ (a, 0) (1, 0)
    rw [Prod.mk_mul_mk, mul_one, mul_zero, h10] at h
    exact h.trans (Prod.ext (mul_one _) (mul_zero _))
  have hfsts : ∀ a : A₂, Φ.symm (a, 0) = ((Φ.symm (a, 0)).1, 0) := fun a => by
    have h := map_mul Φ.symm (a, 0) (1, 0)
    rw [Prod.mk_mul_mk, mul_one, mul_zero, h10s] at h
    exact h.trans (Prod.ext (mul_one _) (mul_zero _))
  refine ⟨{
    toFun := fun a => (Φ (a, 0)).1
    invFun := fun a => (Φ.symm (a, 0)).1
    left_inv := fun a => by
      have h := congrArg (fun p : A₂ × B₂ => (Φ.symm p).1) (hfst a).symm
      simpa using h
    right_inv := fun a => by
      have h := congrArg (fun p : A₁ × B₁ => (Φ p).1) (hfsts a).symm
      simpa using h
    map_mul' := fun a a' => by
      have h := congrArg Prod.fst (map_mul Φ (a, 0) (a', 0))
      simpa using h
    map_add' := fun a a' => by
      have h := congrArg Prod.fst (map_add Φ (a, 0) (a', 0))
      simpa using h
    commutes' := fun r => by
      have h : Φ (algebraMap R A₁ r, 0) = algebraMap R (A₂ × B₂) r * (1, 0) := by
        rw [← h10, ← Φ.commutes r, ← map_mul]
        simp [Algebra.algebraMap_eq_smul_one]
      simpa [Algebra.algebraMap_eq_smul_one] using congrArg Prod.fst h }, hfst⟩

private theorem prod_eq_prodCongr_of_map_idempotents (Φ : (A₁ × B₁) ≃ₐ[R] A₂ × B₂)
    (h10 : Φ (1, 0) = (1, 0)) (h01 : Φ (0, 1) = (0, 1)) :
    ∃ (φ₁ : A₁ ≃ₐ[R] A₂) (φ₂ : B₁ ≃ₐ[R] B₂), Φ = φ₁.prodCongr φ₂ := by
  let Φ' : (B₁ × A₁) ≃ₐ[R] B₂ × A₂ :=
    (AlgEquiv.prodComm R B₁ A₁).trans (Φ.trans (AlgEquiv.prodComm R A₂ B₂))
  obtain ⟨φ₁, hφ₁⟩ := exists_prodEquivLeft Φ h10
  obtain ⟨φ₂, hφ₂⟩ := exists_prodEquivLeft Φ' (by simp [Φ', h01])
  refine ⟨φ₁, φ₂, AlgEquiv.ext fun ⟨a, b⟩ => ?_⟩
  have hb : Φ (0, b) = (0, φ₂ b) := by
    have h := congrArg (AlgEquiv.prodComm R B₂ A₂) (hφ₂ b)
    simpa [Φ'] using h
  have hsum : Φ (a, b) = Φ (a, 0) + Φ (0, b) := by
    rw [← map_add, Prod.mk_add_mk, add_zero, zero_add]
  rw [hsum, hφ₁ a, hb, Prod.mk_add_mk, add_zero, zero_add]
  rfl

private theorem fst_snd_center_idempotent
    (Ψ : (A₁ × B₁) ≃ₐ[R] A₂ × B₂) {p : A₁ × B₁}
    (hp : ∀ q, q * p = p * q) (hid : IsIdempotentElem p) :
    ((Ψ p).1 ∈ Subalgebra.center R A₂ ∧ IsIdempotentElem (Ψ p).1) ∧
    ((Ψ p).2 ∈ Subalgebra.center R B₂ ∧ IsIdempotentElem (Ψ p).2) := by
  have hΨp : ∀ y : A₂ × B₂, y * Ψ p = Ψ p * y := fun y => by
    obtain ⟨q, rfl⟩ := Ψ.surjective y
    rw [← map_mul, hp q, map_mul]
  have hΨid : Ψ p * Ψ p = Ψ p := by rw [← map_mul, hid.eq]
  exact ⟨⟨Subalgebra.mem_center_iff.mpr fun x => congrArg Prod.fst (hΨp (x, 0)),
      congrArg Prod.fst hΨid⟩,
    ⟨Subalgebra.mem_center_iff.mpr fun y => congrArg Prod.snd (hΨp (0, y)),
      congrArg Prod.snd hΨid⟩⟩

private theorem map_zero_one_of_map_one_zero
    (hB₂ : ∀ e ∈ Subalgebra.center R B₂, IsIdempotentElem e → e = 0 ∨ e = 1)
    (Φ : (A₁ × B₁) ≃ₐ[R] A₂ × B₂) (h10 : Φ (1, 0) = (1, 0)) :
    Φ (0, 1) = (0, 1) := by
  have ⟨_, ⟨g2c, g2id⟩⟩ := fst_snd_center_idempotent Φ (p := (0, 1))
    (fun _ => Prod.ext (by simp) (by simp)) (by simp [IsIdempotentElem])
  have horth : Φ (1, 0) * Φ (0, 1) = (0, 0) := by
    rw [← map_mul, Prod.mk_mul_mk, mul_zero, zero_mul]
    exact map_zero Φ
  have hg1 : (Φ (0, 1)).1 = 0 := by simpa [h10] using congrArg Prod.fst horth
  rcases hB₂ _ g2c g2id with hg2 | hg2
  · have hB1 : (1 : B₁) = 0 :=
      congrArg Prod.snd (Φ.injective ((Prod.ext hg1 hg2 : Φ (0, 1) = 0).trans (map_zero Φ).symm))
    have hB2 : (0 : B₂) = 1 := by
      have h11 : ((1 : A₁), (0 : B₁)) = 1 := Prod.ext rfl hB1.symm
      have := congrArg Prod.snd ((h11 ▸ h10 : Φ 1 = (1, 0)).symm.trans (map_one Φ))
      exact this
    exact Prod.ext hg1 (hg2.trans hB2)
  · exact Prod.ext hg1 hg2

/-- Any `R`-algebra equivalence between products of algebras whose central idempotents are trivial
(`0` or `1`) either preserves factors (`φ₁.prodCongr φ₂`) or swaps them
(`(φ₁.prodCongr φ₂).trans (AlgEquiv.prodComm R B₂ A₂)`). Holds over any `[CommSemiring R]` without
`[Nontrivial]`. -/
theorem AlgEquiv.prod_eq_prodCongr_or_swap
    (hA₁ : ∀ e ∈ Subalgebra.center R A₁, IsIdempotentElem e → e = 0 ∨ e = 1)
    (hB₁ : ∀ e ∈ Subalgebra.center R B₁, IsIdempotentElem e → e = 0 ∨ e = 1)
    (hA₂ : ∀ e ∈ Subalgebra.center R A₂, IsIdempotentElem e → e = 0 ∨ e = 1)
    (hB₂ : ∀ e ∈ Subalgebra.center R B₂, IsIdempotentElem e → e = 0 ∨ e = 1)
    (Φ : (A₁ × B₁) ≃ₐ[R] A₂ × B₂) :
    (∃ (φ₁ : A₁ ≃ₐ[R] A₂) (φ₂ : B₁ ≃ₐ[R] B₂), Φ = φ₁.prodCongr φ₂) ∨
    (∃ (φ₁ : A₁ ≃ₐ[R] B₂) (φ₂ : B₁ ≃ₐ[R] A₂),
      Φ = (φ₁.prodCongr φ₂).trans (AlgEquiv.prodComm R B₂ A₂)) := by
  have hsplit : (Φ (1, 0) = (1, 0) ∧ Φ (0, 1) = (0, 1)) ∨
      (Φ (1, 0) = (0, 1) ∧ Φ (0, 1) = (1, 0)) := by
    have ⟨⟨h1c, h1id⟩, ⟨h2c, h2id⟩⟩ := fst_snd_center_idempotent Φ (p := (1, 0))
      (fun _ => Prod.ext (by simp) (by simp)) (by simp [IsIdempotentElem])
    have ⟨⟨f1c, f1id⟩, ⟨f2c, f2id⟩⟩ := fst_snd_center_idempotent Φ.symm (p := (1, 0))
      (fun _ => Prod.ext (by simp) (by simp)) (by simp [IsIdempotentElem])
    rcases hA₂ _ h1c h1id with h1 | h1 <;> rcases hB₂ _ h2c h2id with h2 | h2
    · have hA1 : (1 : A₁) = 0 :=
        congrArg Prod.fst (Φ.injective ((Prod.ext h1 h2 : Φ (1, 0) = 0).trans (map_zero Φ).symm))
      have hzA : ∀ x : A₁, x = 0 := fun x => by rw [← mul_one x, hA1, mul_zero]
      have h01 : ((0 : A₁), (1 : B₁)) = 1 := Prod.ext hA1.symm rfl
      rcases hB₁ _ f2c f2id with hf | hf
      · have hA2 : (1 : A₂) = 0 := congrArg Prod.fst (Φ.symm.injective
          ((Prod.ext (hzA _) hf : Φ.symm (1, 0) = 0).trans (map_zero Φ.symm).symm))
        exact Or.inl ⟨Prod.ext (h1.trans hA2.symm) h2, by
          rw [h01, map_one]; exact Prod.ext hA2 rfl⟩
      · have hB2 : (0 : B₂) = 1 := congrArg Prod.snd (Φ.symm.injective
          ((Prod.ext ((hzA _).trans hA1.symm) hf : Φ.symm (1, 0) = 1).trans (map_one Φ.symm).symm))
        exact Or.inr ⟨Prod.ext h1 (h2.trans hB2), by
          rw [h01, map_one]; exact Prod.ext rfl hB2.symm⟩
    · have hswap := map_zero_one_of_map_one_zero hA₂ (Φ.trans (AlgEquiv.prodComm R A₂ B₂))
        (Prod.ext h2 h1)
      exact Or.inr ⟨Prod.ext h1 h2, by simpa using congrArg (AlgEquiv.prodComm R B₂ A₂) hswap⟩
    · exact Or.inl ⟨Prod.ext h1 h2, map_zero_one_of_map_one_zero hB₂ Φ (Prod.ext h1 h2)⟩
    · have hB1 : (0 : B₁) = 1 :=
        congrArg Prod.snd (Φ.injective ((Prod.ext h1 h2 : Φ (1, 0) = 1).trans (map_one Φ).symm))
      have hzB : ∀ y : B₁, y = 0 := fun y => by rw [← mul_one y, ← hB1, mul_zero]
      have h01 : ((0 : A₁), (1 : B₁)) = 0 := Prod.ext rfl hB1.symm
      rcases hA₁ _ f1c f1id with hf | hf
      · have hA2 : (1 : A₂) = 0 := congrArg Prod.fst (Φ.symm.injective
          ((Prod.ext hf (hzB _) : Φ.symm (1, 0) = 0).trans (map_zero Φ.symm).symm))
        exact Or.inr ⟨Prod.ext (h1.trans hA2) h2, by
          rw [h01, map_zero]; exact Prod.ext hA2.symm rfl⟩
      · have hB2 : (0 : B₂) = 1 := congrArg Prod.snd (Φ.symm.injective
          ((Prod.ext hf ((hzB _).trans hB1) : Φ.symm (1, 0) = 1).trans (map_one Φ.symm).symm))
        exact Or.inl ⟨Prod.ext h1 (h2.trans hB2.symm), by
          rw [h01, map_zero]; exact Prod.ext rfl hB2⟩
  rcases hsplit with ⟨h10, h01⟩ | ⟨h10, h01⟩
  · exact Or.inl (prod_eq_prodCongr_of_map_idempotents Φ h10 h01)
  · obtain ⟨φ₁, φ₂, hΦ⟩ := prod_eq_prodCongr_of_map_idempotents
      (Φ.trans (AlgEquiv.prodComm R A₂ B₂)) (by simp [h10]) (by simp [h01])
    refine Or.inr ⟨φ₁, φ₂, AlgEquiv.ext fun x => ?_⟩
    have hx := congrArg (AlgEquiv.prodComm R B₂ A₂) (AlgEquiv.congr_fun hΦ x)
    simpa using hx

end ProdAlgEquiv

/-- Classification of `K`-algebra isomorphisms
`Module.End K M₁ × Module.End K M₂ ≃ₐ[K] Module.End K N₁ × Module.End K N₂` for arbitrary
projective modules over a semifield `K` (no `FiniteDimensional`, `Field`, or `Nontrivial`):
every such isomorphism is either factorwise conjugation `(e₁.conjAlgEquiv K).prodCongr
(e₂.conjAlgEquiv K)` or its swap. -/
theorem AlgEquiv.prodEnd_eq_conjAlgEquiv_or_swap
    {K M₁ M₂ N₁ N₂ : Type*} [Semifield K]
    [AddCommMonoid M₁] [Module K M₁] [Module.Projective K M₁]
    [AddCommMonoid M₂] [Module K M₂] [Module.Projective K M₂]
    [AddCommMonoid N₁] [Module K N₁] [Module.Projective K N₁]
    [AddCommMonoid N₂] [Module K N₂] [Module.Projective K N₂]
    (Φ : (Module.End K M₁ × Module.End K M₂) ≃ₐ[K] Module.End K N₁ × Module.End K N₂) :
    (∃ (e₁ : M₁ ≃ₗ[K] N₁) (e₂ : M₂ ≃ₗ[K] N₂),
      Φ = (e₁.conjAlgEquiv K).prodCongr (e₂.conjAlgEquiv K)) ∨
    (∃ (e₁ : M₁ ≃ₗ[K] N₂) (e₂ : M₂ ≃ₗ[K] N₁),
      Φ = ((e₁.conjAlgEquiv K).prodCongr (e₂.conjAlgEquiv K)).trans
            (AlgEquiv.prodComm K (Module.End K N₂) (Module.End K N₁))) := by
  rcases AlgEquiv.prod_eq_prodCongr_or_swap
      (fun _ he hid => @Algebra.IsCentral.eq_zero_or_one_of_isIdempotentElem K _ _ _ _
        Algebra.IsCentral.end_of_projective _ he hid)
      (fun _ he hid => @Algebra.IsCentral.eq_zero_or_one_of_isIdempotentElem K _ _ _ _
        Algebra.IsCentral.end_of_projective _ he hid)
      (fun _ he hid => @Algebra.IsCentral.eq_zero_or_one_of_isIdempotentElem K _ _ _ _
        Algebra.IsCentral.end_of_projective _ he hid)
      (fun _ he hid => @Algebra.IsCentral.eq_zero_or_one_of_isIdempotentElem K _ _ _ _
        Algebra.IsCentral.end_of_projective _ he hid)
      Φ with
    ⟨φ₁, φ₂, hΦ⟩ | ⟨φ₁, φ₂, hΦ⟩
  · obtain ⟨e₁, rfl⟩ := φ₁.eq_linearEquivConjAlgEquiv
    obtain ⟨e₂, rfl⟩ := φ₂.eq_linearEquivConjAlgEquiv
    exact Or.inl ⟨e₁, e₂, hΦ⟩
  · obtain ⟨e₁, rfl⟩ := φ₁.eq_linearEquivConjAlgEquiv
    obtain ⟨e₂, rfl⟩ := φ₂.eq_linearEquivConjAlgEquiv
    exact Or.inr ⟨e₁, e₂, hΦ⟩

/-- Scaling both sides of a linear commuting square by a unit preserves commutativity over any
`[Semiring R]` and `[Monoid S]` with compatible scalar actions. -/
theorem LinearMap.comp_smul_eq_smul_comp_iff
    {R S M₁ M₂ N₁ N₂ : Type*} [Semiring R] [Monoid S]
    [AddCommMonoid M₁] [Module R M₁] [AddCommMonoid M₂] [Module R M₂]
    [AddCommMonoid N₁] [Module R N₁] [AddCommMonoid N₂] [Module R N₂]
    [DistribMulAction S M₂] [SMulCommClass R S M₂]
    [DistribMulAction S N₂] [SMulCommClass R S N₂]
    [LinearMap.CompatibleSMul M₂ N₂ S R]
    {c : S} (hc : IsUnit c) (e₁ : M₁ →ₗ[R] N₁) (e₂ : M₂ →ₗ[R] N₂)
    (f : M₁ →ₗ[R] M₂) (g : N₁ →ₗ[R] N₂) :
    e₂ ∘ₗ (c • f) = (c • g) ∘ₗ e₁ ↔ e₂ ∘ₗ f = g ∘ₗ e₁ := by
  rw [LinearMap.comp_smul, LinearMap.smul_comp, hc.smul_left_cancel]
