/-
Copyright (c) 2026 Spin-Jordan Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Quotient.Bilinear

/-!
# Sesquilinear Quotient Descent, Adjoint Pairs, and Rectangular Orthogonality

This file provides general Mathlib-level API for sesquilinear and bilinear maps:

* Restriction kernels (`LinearMap.domRestrict₁₂_flip`, `LinearMap.ker_domRestrict₁₂_eq`,
  `LinearMap.ker_flip_domRestrict₁₂_eq`) and quotient descent (`LinearMap.liftQ₂_flip`,
  `LinearMap.separatingLeft_liftQ₂_iff`, `LinearMap.separatingLeft_liftQ₂_domRestrict₁₂_iff`,
  `LinearMap.quotEquivQuotKerDomRestrict₁₂`, `LinearMap.IsAlt.liftQ₂`, `LinearMap.IsSymm.liftQ₂`).
* Equivalence transport of separation (`LinearMap.separatingLeft_comp_compl₂_iff`,
  `LinearMap.nondegenerate_comp_compl₂_iff`).
* Adjoint-pair functoriality, uniqueness (`LinearMap.IsAdjointPair.eq_right`,
  `LinearMap.IsAdjointPair.eq_left`, `LinearMap.IsAdjointPair.commute_right`), and orthogonality
  (`Submodule.orthogonalBilin_map_of_isAdjointPair`, `Submodule.orthogonalBilin_range_eq_ker`).
* Finite-dimensional rectangular perfect-pairing duality without reflexivity
  (`LinearMap.Nondegenerate.equivDual`, `Submodule.finrank_add_finrank_orthogonalBilin`,
  `Submodule.orthogonalBilin_flip_orthogonalBilin`, `Submodule.orthogonalBilin_ker_eq_range`).
-/

open LinearMap

/-! ### Restriction, Quotient Descent, and Precomposition -/

section DomRestrict

theorem LinearMap.domRestrict₁₂_flip {R R₂ S S₂ M N P : Type*} [Semiring R] [Semiring R₂]
    [Semiring S] [Semiring S₂] [AddCommMonoid M] [AddCommMonoid N] [AddCommMonoid P]
    [Module R M] [Module S N] [Module R₂ P] [Module S₂ P]
    [SMulCommClass S₂ R₂ P] [SMulCommClass R₂ S₂ P]
    {ρ₁₂ : R →+* R₂} {σ₁₂ : S →+* S₂} (f : M →ₛₗ[ρ₁₂] N →ₛₗ[σ₁₂] P)
    (W₁ : Submodule R M) (W₂ : Submodule S N) :
    (f.domRestrict₁₂ W₁ W₂).flip = f.flip.domRestrict₁₂ W₂ W₁ :=
  rfl

end DomRestrict

section SemiringBilin

variable {R R₁ R₂ M M₁ M₂ N₁ N₂ : Type*} [CommSemiring R] [CommSemiring R₁] [CommSemiring R₂]
  [AddCommMonoid M] [Module R M] [AddCommMonoid M₁] [Module R₁ M₁]
  [AddCommMonoid M₂] [Module R₂ M₂] [AddCommMonoid N₁] [Module R₁ N₁]
  [AddCommMonoid N₂] [Module R₂ N₂] {I₁ : R₁ →+* R} {I₂ : R₂ →+* R}

theorem LinearMap.ker_domRestrict₁₂_eq (f : M₁ →ₛₗ[I₁] M₂ →ₛₗ[I₂] M)
    (W₁ : Submodule R₁ M₁) (W₂ : Submodule R₂ M₂) :
    ker (f.domRestrict₁₂ W₁ W₂) = (W₂.orthogonalBilin f.flip).submoduleOf W₁ := by
  ext ⟨x, hx⟩
  simp [LinearMap.ext_iff, Subtype.forall, Submodule.submoduleOf, Submodule.mem_orthogonalBilin,
    domRestrict₁₂_apply]

theorem LinearMap.ker_flip_domRestrict₁₂_eq (f : M₁ →ₛₗ[I₁] M₂ →ₛₗ[I₂] M)
    (W₁ : Submodule R₁ M₁) (W₂ : Submodule R₂ M₂) :
    ker (f.domRestrict₁₂ W₁ W₂).flip = (W₁.orthogonalBilin f).submoduleOf W₂ := by
  rw [domRestrict₁₂_flip, ker_domRestrict₁₂_eq, flip_flip]

theorem Submodule.orthogonalBilin_flip_of_isRefl {I₁' I₂' : R₁ →+* R}
    {f : M₁ →ₛₗ[I₁'] M₁ →ₛₗ[I₂'] M} (hf : f.IsRefl) (W : Submodule R₁ M₁) :
    W.orthogonalBilin f.flip = W.orthogonalBilin f := by
  ext x
  simp [Submodule.mem_orthogonalBilin, hf.eq_iff]

section CompCompl2

variable {B : M₁ →ₛₗ[I₁] M₂ →ₛₗ[I₂] M} (e₁ : N₁ ≃ₗ[R₁] M₁) (e₂ : N₂ ≃ₗ[R₂] M₂)

theorem LinearMap.separatingLeft_comp_compl₂_iff :
    ((B.comp e₁.toLinearMap).compl₂ e₂.toLinearMap).SeparatingLeft ↔ B.SeparatingLeft := by
  constructor
  · intro h x hx
    have : e₁.symm x = 0 := h (e₁.symm x) fun y => by simpa using hx (e₂ y)
    simpa using congrArg e₁ this
  · intro h x hx
    exact e₁.map_eq_zero_iff.mp (h (e₁ x) fun y => by simpa using hx (e₂.symm y))

theorem LinearMap.separatingRight_comp_compl₂_iff :
    ((B.comp e₁.toLinearMap).compl₂ e₂.toLinearMap).SeparatingRight ↔ B.SeparatingRight := by
  rw [← flip_separatingLeft, ← flip_separatingLeft (B := B)]
  exact separatingLeft_comp_compl₂_iff (B := B.flip) e₂ e₁

theorem LinearMap.nondegenerate_comp_compl₂_iff :
    ((B.comp e₁.toLinearMap).compl₂ e₂.toLinearMap).Nondegenerate ↔ B.Nondegenerate :=
  and_congr (separatingLeft_comp_compl₂_iff e₁ e₂) (separatingRight_comp_compl₂_iff e₁ e₂)

end CompCompl2

end SemiringBilin

section LiftQ2Flip

theorem LinearMap.liftQ₂_flip {R R₂ S S₂ M N P : Type*} [Ring R] [Ring R₂] [Ring S] [Ring S₂]
    [AddCommGroup M] [AddCommGroup N] [AddCommGroup P]
    [Module R M] [Module S N] [Module R₂ P] [Module S₂ P]
    [SMulCommClass R₂ S₂ P] [SMulCommClass S₂ R₂ P] {ρ : R →+* R₂} {σ : S →+* S₂}
    {f : M →ₛₗ[ρ] N →ₛₗ[σ] P} {M' : Submodule R M} {N' : Submodule S N}
    (h₁ : M' ≤ f.ker) (h₂ : N' ≤ f.flip.ker) :
    (liftQ₂ M' N' f h₁ h₂).flip =
      liftQ₂ N' M' f.flip h₂ (by simpa only [flip_flip] using h₁) := by
  ext x y
  rfl

end LiftQ2Flip

section LiftQ2

variable {R R₁ R₂ M M₁ M₂ : Type*} [CommRing R] [CommRing R₁] [CommRing R₂]
  [AddCommGroup M] [Module R M] [AddCommGroup M₁] [Module R₁ M₁]
  [AddCommGroup M₂] [Module R₂ M₂] {I₁ : R₁ →+* R} {I₂ : R₂ →+* R}
  {f : M₁ →ₛₗ[I₁] M₂ →ₛₗ[I₂] M} {M₁' : Submodule R₁ M₁} {M₂' : Submodule R₂ M₂}

theorem LinearMap.separatingLeft_liftQ₂_iff (h₁ : M₁' ≤ f.ker) (h₂ : M₂' ≤ f.flip.ker) :
    (liftQ₂ M₁' M₂' f h₁ h₂).SeparatingLeft ↔ f.ker ≤ M₁' := by
  constructor
  · intro h x hx
    exact (Submodule.Quotient.mk_eq_zero M₁').mp (h (Submodule.Quotient.mk x) fun y =>
      Submodule.Quotient.induction_on _ y fun y => by
        rw [liftQ₂_mk, mem_ker.mp hx, zero_apply])
  · intro h x hx
    induction x using Submodule.Quotient.induction_on with | _ x =>
    exact (Submodule.Quotient.mk_eq_zero M₁').mpr
      (h (LinearMap.ext fun y => by simpa [liftQ₂_mk] using hx (Submodule.Quotient.mk y)))

theorem LinearMap.separatingRight_liftQ₂_iff (h₁ : M₁' ≤ f.ker) (h₂ : M₂' ≤ f.flip.ker) :
    (liftQ₂ M₁' M₂' f h₁ h₂).SeparatingRight ↔ f.flip.ker ≤ M₂' := by
  rw [← flip_separatingLeft, liftQ₂_flip, separatingLeft_liftQ₂_iff]

theorem LinearMap.nondegenerate_liftQ₂_iff (h₁ : M₁' ≤ f.ker) (h₂ : M₂' ≤ f.flip.ker) :
    (liftQ₂ M₁' M₂' f h₁ h₂).Nondegenerate ↔ f.ker ≤ M₁' ∧ f.flip.ker ≤ M₂' :=
  and_congr (separatingLeft_liftQ₂_iff h₁ h₂) (separatingRight_liftQ₂_iff h₁ h₂)

section LiftQ2DomRestrict

variable {p₁ q₁ : Submodule R₁ M₁} {p₂ q₂ : Submodule R₂ M₂}
  (h₁ : q₁.submoduleOf p₁ ≤ (f.domRestrict₁₂ p₁ p₂).ker)
  (h₂ : q₂.submoduleOf p₂ ≤ (f.domRestrict₁₂ p₁ p₂).flip.ker)

theorem LinearMap.separatingLeft_liftQ₂_domRestrict₁₂_iff :
    (liftQ₂ (q₁.submoduleOf p₁) (q₂.submoduleOf p₂) (f.domRestrict₁₂ p₁ p₂) h₁ h₂).SeparatingLeft ↔
      p₁ ⊓ p₂.orthogonalBilin f.flip ≤ q₁ := by
  rw [separatingLeft_liftQ₂_iff, ker_domRestrict₁₂_eq]
  exact ⟨fun h x hx => h (x := ⟨x, hx.1⟩) hx.2, fun h ⟨x, hx₁⟩ hx₂ => h ⟨hx₁, hx₂⟩⟩

theorem LinearMap.separatingRight_liftQ₂_domRestrict₁₂_iff :
    (liftQ₂ (q₁.submoduleOf p₁) (q₂.submoduleOf p₂) (f.domRestrict₁₂ p₁ p₂) h₁ h₂).SeparatingRight ↔
      p₂ ⊓ p₁.orthogonalBilin f ≤ q₂ := by
  rw [← flip_separatingLeft, liftQ₂_flip]
  simpa only [domRestrict₁₂_flip, flip_flip] using
    separatingLeft_liftQ₂_domRestrict₁₂_iff (f := f.flip)
      (by simpa only [domRestrict₁₂_flip] using h₂)
      (by simpa only [domRestrict₁₂_flip, flip_flip] using h₁)

/-- Computable identification of a subquotient `p₁ ⧸ q₁` with the radical quotient
`p₁ ⧸ ker (f.domRestrict₁₂ p₁ p₂)` whenever the descended pairing is left-separating. -/
def LinearMap.quotEquivQuotKerDomRestrict₁₂
    (hsep : (liftQ₂ (q₁.submoduleOf p₁) (q₂.submoduleOf p₂)
      (f.domRestrict₁₂ p₁ p₂) h₁ h₂).SeparatingLeft) :
    (↥p₁ ⧸ q₁.submoduleOf p₁) ≃ₗ[R₁] ↥p₁ ⧸ (f.domRestrict₁₂ p₁ p₂).ker :=
  Submodule.quotEquivOfEq _ _ (le_antisymm h₁ ((separatingLeft_liftQ₂_iff h₁ h₂).mp hsep))

end LiftQ2DomRestrict

theorem LinearMap.IsAlt.liftQ₂ {I₁' I₂' : R₁ →+* R} {g : M₁ →ₛₗ[I₁'] M₁ →ₛₗ[I₂'] M}
    {N : Submodule R₁ M₁} (hg : g.IsAlt) (h₁ : N ≤ g.ker) (h₂ : N ≤ g.flip.ker) :
    (liftQ₂ N N g h₁ h₂).IsAlt := fun x =>
  Submodule.Quotient.induction_on _ x fun a => hg a

theorem LinearMap.IsSymm.liftQ₂ {I : R₁ →+* R₁} {g : M₁ →ₛₗ[I] M₁ →ₗ[R₁] R₁}
    {N : Submodule R₁ M₁} (hg : g.IsSymm) (h₁ : N ≤ g.ker) (h₂ : N ≤ g.flip.ker) :
    (liftQ₂ N N g h₁ h₂).IsSymm :=
  ⟨fun x y => Submodule.Quotient.induction_on _ x fun a =>
    Submodule.Quotient.induction_on _ y fun b => hg.eq a b⟩

end LiftQ2

/-! ### Adjoint Pairs, Uniqueness, and Orthogonality -/

section AdjointGeneral

variable {R M M₁ P : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
  [AddCommMonoid M₁] [Module R M₁] [AddCommMonoid P] [Module R P] {I : R →+* R}

theorem LinearMap.IsAdjointPair.flip {B : M →ₗ[R] M →ₗ[R] P} {B' : M₁ →ₗ[R] M₁ →ₗ[R] P}
    {f : M → M₁} {g : M₁ → M} (h : IsAdjointPair B B' f g) :
    IsAdjointPair B'.flip B.flip g f :=
  fun x y => (h y x).symm

theorem LinearMap.IsAdjointPair.pow {B : M →ₗ[R] M →ₛₗ[I] P} {e e' : Module.End R M}
    (h : IsAdjointPair B B e e') (k : ℕ) :
    IsAdjointPair B B ⇑(e ^ k) ⇑(e' ^ k) := by
  induction k with
  | zero => simpa using isAdjointPair_one (B := B)
  | succ k ih =>
    rw [pow_succ, pow_succ']
    exact ih.mul h

theorem LinearMap.IsSelfAdjoint.pow {B : M →ₗ[R] M →ₛₗ[I] P} {e : Module.End R M}
    (h : B.IsSelfAdjoint e) (k : ℕ) : B.IsSelfAdjoint ⇑(e ^ k) :=
  IsAdjointPair.pow h k

section AdjointLinear

variable {B : M →ₗ[R] M →ₛₗ[I] P} {B' : M₁ →ₗ[R] M₁ →ₛₗ[I] P}
  {f : M →ₗ[R] M₁} {g : M₁ →ₗ[R] M}

theorem Submodule.orthogonalBilin_map_of_isAdjointPair
    (h : IsAdjointPair B B' f g) (S : Submodule R M) :
    (S.map f).orthogonalBilin B' = (S.orthogonalBilin B).comap g := by
  ext y
  simp only [Submodule.mem_orthogonalBilin, Submodule.mem_map, Submodule.mem_comap,
    forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  exact forall₂_congr fun x _ => by rw [h x y]

theorem Submodule.orthogonalBilin_range_of_isAdjointPair (h : IsAdjointPair B B' f g) :
    (range f).orthogonalBilin B' = (ker B.flip).comap g := by
  rw [← Submodule.map_top, orthogonalBilin_map_of_isAdjointPair h, orthogonalBilin_top_eq_ker]

theorem Submodule.orthogonalBilin_range_eq_ker (hB : B.SeparatingRight)
    (h : IsAdjointPair B B' f g) : (range f).orthogonalBilin B' = ker g := by
  rw [orthogonalBilin_range_of_isAdjointPair h,
    separatingRight_iff_flip_ker_eq_bot.mp hB, Submodule.comap_bot]

theorem Submodule.ker_le_orthogonalBilin_range (h : IsAdjointPair B B' f g) :
    ker g ≤ (range f).orthogonalBilin B' := by
  rw [orthogonalBilin_range_of_isAdjointPair h]
  exact Submodule.comap_mono bot_le

theorem Submodule.range_le_orthogonalBilin_ker (h : IsAdjointPair B B' f g) :
    range g ≤ (ker f).orthogonalBilin B :=
  fun _ ⟨v, hv⟩ => Submodule.mem_orthogonalBilin.mpr fun u hu => by
    rw [← hv, ← h u v, mem_ker.mp hu, map_zero, zero_apply]

theorem Submodule.ker_le_orthogonalBilin_flip_range (h : IsAdjointPair B B' f g) :
    ker f ≤ (range g).orthogonalBilin B.flip :=
  (Submodule.orthogonalBilin_gc B).le_iff_le.mp (range_le_orthogonalBilin_ker h)

theorem Submodule.range_le_orthogonalBilin_flip_ker (h : IsAdjointPair B B' f g) :
    range f ≤ (ker g).orthogonalBilin B'.flip :=
  (Submodule.orthogonalBilin_gc B').le_iff_le.mp (ker_le_orthogonalBilin_range h)

end AdjointLinear

section AdjointEnd

variable {B : M →ₗ[R] M →ₛₗ[I] P} {e e' : Module.End R M}

theorem Submodule.orthogonalBilin_range_pow_eq_ker_pow (hB : B.SeparatingRight)
    (h : IsAdjointPair B B e e') (k : ℕ) : (range (e ^ k)).orthogonalBilin B = ker (e' ^ k) :=
  orthogonalBilin_range_eq_ker hB (h.pow k)

theorem Submodule.ker_pow_sup_range_pow_le_orthogonalBilin_flip (he : IsAdjointPair B B e e')
    (a b : ℕ) :
    ker (e ^ a) ⊔ range (e ^ (b + 1)) ≤
      (ker (e' ^ (b + 1)) ⊓ range (e' ^ a)).orthogonalBilin B.flip :=
  sup_le
    ((ker_le_orthogonalBilin_flip_range (he.pow a)).trans (orthogonalBilin_anti inf_le_right))
    ((range_le_orthogonalBilin_flip_ker (he.pow (b + 1))).trans (orthogonalBilin_anti inf_le_left))

theorem Submodule.ker_pow_sup_range_pow_le_orthogonalBilin (he : IsAdjointPair B B e e')
    (a b : ℕ) :
    ker (e' ^ b) ⊔ range (e' ^ (a + 1)) ≤
      (ker (e ^ (a + 1)) ⊓ range (e ^ b)).orthogonalBilin B :=
  sup_le
    ((ker_le_orthogonalBilin_range (he.pow b)).trans (orthogonalBilin_anti inf_le_right))
    ((range_le_orthogonalBilin_ker (he.pow (a + 1))).trans (orthogonalBilin_anti inf_le_left))

end AdjointEnd

end AdjointGeneral

section AdjointUnique

variable {R M M₁ P : Type*} [CommSemiring R] [AddCommGroup M] [Module R M]
  [AddCommGroup M₁] [Module R M₁] [AddCommGroup P] [Module R P] {I : R →+* R}
  {B : M →ₗ[R] M →ₛₗ[I] P} {B' : M₁ →ₗ[R] M₁ →ₛₗ[I] P}

theorem LinearMap.IsAdjointPair.eq_right (hB : B.SeparatingRight) {f : M → M₁} {g₁ g₂ : M₁ → M}
    (h₁ : B.IsAdjointPair B' f g₁) (h₂ : B.IsAdjointPair B' f g₂) : g₁ = g₂ :=
  funext fun y => sub_eq_zero.mp (hB _ fun x => by
    rw [map_sub, ← h₁ x y, ← h₂ x y, sub_self])

theorem LinearMap.IsAdjointPair.eq_left (hB' : B'.SeparatingLeft) {f₁ f₂ : M → M₁} {g : M₁ → M}
    (h₁ : B.IsAdjointPair B' f₁ g) (h₂ : B.IsAdjointPair B' f₂ g) : f₁ = f₂ :=
  funext fun x => sub_eq_zero.mp (hB' _ fun y => by
    rw [map_sub, sub_apply, h₁ x y, h₂ x y, sub_self])

theorem LinearMap.IsAdjointPair.commute_right (hB : B.SeparatingRight)
    {e e' f f' : Module.End R M} (he : B.IsAdjointPair B e e') (hf : B.IsAdjointPair B f f')
    (hcomm : f ∘ₗ e = e ∘ₗ f) : f' ∘ₗ e' = e' ∘ₗ f' :=
  DFunLike.coe_injective <| (hf.comp he).eq_right hB <| by
    simpa [← coe_comp, hcomm] using he.comp hf

end AdjointUnique

/-! ### Finite-Dimensional Rectangular Perfect-Pairing Duality -/

section FiniteDimensionalOrthogonal

variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

section Rect

variable [Module.Finite K V] {B : V →ₗ[K] W →ₗ[K] K}

theorem LinearMap.SeparatingRight.finite_right (hB : B.SeparatingRight) : Module.Finite K W :=
  Module.Finite.of_injective B.flip (ker_eq_bot.mp (separatingRight_iff_flip_ker_eq_bot.mp hB))

theorem LinearMap.Nondegenerate.finrank_eq (hB : B.Nondegenerate) :
    Module.finrank K V = Module.finrank K W := by
  have : Module.Finite K W := hB.2.finite_right
  have hle₁ : Module.finrank K V ≤ Module.finrank K W := by
    simpa [Subspace.dual_finrank_eq] using finrank_le_finrank_of_injective
      (ker_eq_bot.mp (separatingLeft_iff_ker_eq_bot.mp hB.1))
  have hle₂ : Module.finrank K W ≤ Module.finrank K V := by
    simpa [Subspace.dual_finrank_eq] using finrank_le_finrank_of_injective
      (ker_eq_bot.mp (separatingRight_iff_flip_ker_eq_bot.mp hB.2))
  exact le_antisymm hle₁ hle₂

/-- Canonical linear equivalence `V ≃ₗ[K] Module.Dual K W` induced by a nondegenerate
rectangular bilinear pairing `B : V →ₗ[K] W →ₗ[K] K` over `[Field K] [Module.Finite K V]`. -/
noncomputable def LinearMap.Nondegenerate.equivDual (hB : B.Nondegenerate) :
    V ≃ₗ[K] Module.Dual K W :=
  have : Module.Finite K W := hB.2.finite_right
  have hinj : Function.Injective B := ker_eq_bot.mp (separatingLeft_iff_ker_eq_bot.mp hB.1)
  LinearEquiv.ofBijective B ⟨hinj,
    (injective_iff_surjective_of_finrank_eq_finrank
      (by rw [hB.finrank_eq, Subspace.dual_finrank_eq])).mp hinj⟩

theorem Submodule.finrank_add_finrank_orthogonalBilin (hB : B.Nondegenerate) (U : Submodule K V) :
    Module.finrank K U + Module.finrank K (U.orthogonalBilin B) = Module.finrank K V := by
  have : Module.Finite K W := hB.2.finite_right
  let e : W ≃ₗ[K] Module.Dual K V := (flip_nondegenerate.mpr hB).equivDual
  have hfin : Module.finrank K (U.orthogonalBilin B) = Module.finrank K U.dualAnnihilator := by
    rw [← comap_dualAnnihilator_eq_orthogonalBilin]
    change Module.finrank K (U.dualAnnihilator.comap e.toLinearMap) = _
    rw [Submodule.comap_equiv_eq_map_symm]
    exact (U.dualAnnihilator.equivMapOfInjective e.symm.toLinearMap
      e.symm.injective).symm.finrank_eq
  rw [hfin, Subspace.finrank_add_finrank_dualAnnihilator_eq]

theorem Submodule.orthogonalBilin_flip_orthogonalBilin (hB : B.Nondegenerate) (U : Submodule K V) :
    (U.orthogonalBilin B).orthogonalBilin B.flip = U := by
  have : Module.Finite K W := hB.2.finite_right
  have hle : U ≤ (U.orthogonalBilin B).orthogonalBilin B.flip := (orthogonalBilin_gc B).le_u_l U
  have h1 := finrank_add_finrank_orthogonalBilin hB U
  have h2 := finrank_add_finrank_orthogonalBilin (flip_nondegenerate.mpr hB) (U.orthogonalBilin B)
  exact (eq_of_le_of_finrank_le hle (by have := hB.finrank_eq; omega)).symm

theorem Submodule.orthogonalBilin_orthogonalBilin_flip (hB : B.Nondegenerate) (U : Submodule K W) :
    (U.orthogonalBilin B.flip).orthogonalBilin B = U := by
  have : Module.Finite K W := hB.2.finite_right
  simpa [flip_flip] using orthogonalBilin_flip_orthogonalBilin (flip_nondegenerate.mpr hB) U

end Rect

section FiniteAdjoint

variable {B : V →ₗ[K] V →ₗ[K] K} {B' : W →ₗ[K] W →ₗ[K] K} {f : V →ₗ[K] W} {g : W →ₗ[K] V}

theorem Submodule.orthogonalBilin_flip_ker_eq_range [Module.Finite K W]
    (hB : B.SeparatingRight) (hB' : B'.Nondegenerate) (h : IsAdjointPair B B' f g) :
    (ker g).orthogonalBilin B'.flip = range f := by
  rw [← orthogonalBilin_range_eq_ker hB h, orthogonalBilin_flip_orthogonalBilin hB']

theorem Submodule.orthogonalBilin_ker_eq_range [Module.Finite K V]
    (hB' : B'.SeparatingLeft) (hB : B.Nondegenerate) (h : IsAdjointPair B B' f g) :
    (ker f).orthogonalBilin B = range g := by
  simpa [flip_flip] using orthogonalBilin_flip_ker_eq_range
    (flip_separatingRight.mpr hB') (flip_nondegenerate.mpr hB) h.flip

theorem Submodule.orthogonalBilin_ker_eq_range_of_isRefl [Module.Finite K W]
    (hB : B.SeparatingRight) (hB' : B'.Nondegenerate) (hRefl : B'.IsRefl)
    (h : IsAdjointPair B B' f g) : (ker g).orthogonalBilin B' = range f := by
  rw [← orthogonalBilin_flip_of_isRefl hRefl, orthogonalBilin_flip_ker_eq_range hB hB' h]

end FiniteAdjoint

section FiniteAdjointEnd

variable [Module.Finite K V] {B : V →ₗ[K] V →ₗ[K] K} (hB : B.Nondegenerate)
  {e e' : Module.End K V} (h : IsAdjointPair B B e e') (k : ℕ)
include hB h

theorem Submodule.orthogonalBilin_ker_pow_eq_range_pow :
    (ker (e ^ k)).orthogonalBilin B = range (e' ^ k) :=
  orthogonalBilin_ker_eq_range hB.1 hB (h.pow k)

theorem Submodule.orthogonalBilin_flip_ker_pow_eq_range_pow :
    (ker (e' ^ k)).orthogonalBilin B.flip = range (e ^ k) :=
  orthogonalBilin_flip_ker_eq_range hB.2 hB (h.pow k)

theorem LinearMap.ker_domRestrict₁₂_ker_pow :
    ker (B.domRestrict₁₂ (ker (e ^ k)) (ker (e' ^ k))) =
      (range (e ^ k)).submoduleOf (ker (e ^ k)) := by
  rw [ker_domRestrict₁₂_eq, Submodule.orthogonalBilin_flip_ker_pow_eq_range_pow hB h]

end FiniteAdjointEnd

end FiniteDimensionalOrthogonal
