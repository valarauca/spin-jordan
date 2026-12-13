/-
Copyright (c) 2026 Spin-Jordan Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Algebra.Module.Projective
import Mathlib.RepresentationTheory.Coinvariants
import TauCeti.RepresentationTheory.OfModule
import TauCeti.RepresentationTheory.Regular
import TauCeti.RepresentationTheory.Symmetric.TensorAction.Basic

/-!
# Projective Retracts, Frobenius Reciprocity, and Natural Coinvariant Direct Summands

Universe-polymorphic, arbitrary-index representation retracts (`Representation.Retract`),
projectivity transfer (`Retract.projective_asModule`, `Representation.projective_asModule_tprod`),
Frobenius reciprocity (`Representation.leftRegularTensorEquivFree`), natural coinvariant
equivalences and retracts (`Representation.coinvariantsTprodFreeLEquiv`,
`Representation.coinvariantsTprodFreeFunLEquiv`, `Representation.coinvariantsTprodIdealEquivRange`),
and `PiTensorProduct.mapIntertwining`.
-/

open scoped MonoidAlgebra TensorProduct

namespace Representation

section RetractBasic

variable {R G P F E : Type*} [Semiring R] [Monoid G]
  [AddCommMonoid P] [Module R P] [AddCommMonoid F] [Module R F] [AddCommMonoid E] [Module R E]

/-- A split `G`-equivariant retraction exhibiting `ρP` as a direct summand of `ρF`. -/
structure Retract (ρP : Representation R G P) (ρF : Representation R G F) where
  /-- The `G`-equivariant section `ρP → ρF`. -/
  sectionMap : IntertwiningMap ρP ρF
  /-- The `G`-equivariant retraction `ρF → ρP`. -/
  retractMap : IntertwiningMap ρF ρP
  /-- The splitting identity `retractMap ∘ sectionMap = id`. -/
  retract_comp_section : retractMap.comp sectionMap = IntertwiningMap.id ρP

namespace Retract

variable {ρP : Representation R G P} {ρF : Representation R G F} {ρE : Representation R G E}

/-- Every representation is a retract of itself via the identity map. -/
def refl (ρ : Representation R G P) : Retract ρ ρ where
  sectionMap := IntertwiningMap.id ρ
  retractMap := IntertwiningMap.id ρ
  retract_comp_section := by ext; rfl

/-- An equivalence of representations yields a split retract. -/
def ofEquiv (e : ρP.Equiv ρF) : Retract ρP ρF where
  sectionMap := e.toIntertwiningMap
  retractMap := e.symm.toIntertwiningMap
  retract_comp_section := by ext x; simp

/-- Split retracts compose transitively. -/
def comp (h₁ : Retract ρP ρF) (h₂ : Retract ρF ρE) : Retract ρP ρE where
  sectionMap := h₂.sectionMap.comp h₁.sectionMap
  retractMap := h₁.retractMap.comp h₂.retractMap
  retract_comp_section := by
    ext x
    change h₁.retractMap ((h₂.retractMap.comp h₂.sectionMap) (h₁.sectionMap x)) = x
    rw [h₂.retract_comp_section, IntertwiningMap.id_apply, ← IntertwiningMap.comp_apply,
      h₁.retract_comp_section, IntertwiningMap.id_apply]

end Retract

end RetractBasic

section RetractCommSemiring

variable {R G : Type*} [CommSemiring R] [Monoid G]

/-- Left multiplication by `g` in `leftRegular R G` equals multiplication by `single g 1`. -/
theorem leftRegular_apply_eq_single_mul (g : G) (x : MonoidAlgebra R G) :
    leftRegular R G g x = MonoidAlgebra.single g (1 : R) * x := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp [mul_add, hx, hy]
  | single h r => simp [MonoidAlgebra.single_mul_single]

/-- Equivalence `leftRegular R G ≃ free R G Unit` for any monoid `G`. -/
noncomputable def leftRegularEquivFreeUnit (R G : Type*) [CommSemiring R] [Monoid G] :
    (leftRegular R G).Equiv (free R G Unit) :=
  Representation.Equiv.mk (Finsupp.uniqueLinearEquiv R (MonoidAlgebra R G) ()).symm fun g => by
    ext h r; simp [Finsupp.uniqueLinearEquiv_symm_apply]

/-- Pointwise `Finsupp`-power equivalence `((free R G β).finsupp α) ≃ free R G (α × β)`. -/
noncomputable def freeFinsuppEquiv (R G : Type*) [CommSemiring R] [Monoid G] (α β : Type*) :
    ((free R G β).finsupp α).Equiv (free R G (α × β)) :=
  Representation.Equiv.mk (Finsupp.curryLinearEquiv R).symm fun g => by
    ext i j h r; simp [Finsupp.curryLinearEquiv, Finsupp.uncurry_single]

namespace Retract

variable {P F P₂ F₂ : Type*} [AddCommMonoid P] [Module R P] [AddCommMonoid F] [Module R F]
  [AddCommMonoid P₂] [Module R P₂] [AddCommMonoid F₂] [Module R F₂]
  {ρP : Representation R G P} {ρF : Representation R G F}

/-- Tensor product of two `G`-equivariant retracts, subsuming both left and right tensoring. -/
noncomputable def tensor {ρP₂ : Representation R G P₂} {ρF₂ : Representation R G F₂}
    (h₁ : Retract ρP ρF) (h₂ : Retract ρP₂ ρF₂) :
    Retract (ρP.tprod ρP₂) (ρF.tprod ρF₂) where
  sectionMap := h₁.sectionMap.tensor h₂.sectionMap
  retractMap := h₁.retractMap.tensor h₂.retractMap
  retract_comp_section := by
    ext p₁ p₂
    simp [← IntertwiningMap.comp_apply, h₁.retract_comp_section, h₂.retract_comp_section]

/-- Pointwise `α`-indexed `Finsupp` power of a `G`-equivariant retract. -/
noncomputable def finsupp (h : Retract ρP ρF) (α : Type*) :
    Retract (ρP.finsupp α) (ρF.finsupp α) where
  sectionMap :=
    { toLinearMap := Finsupp.mapRange.linearMap h.sectionMap.toLinearMap
      isIntertwining' := fun g => by ext i p; simp [h.sectionMap.isIntertwining] }
  retractMap :=
    { toLinearMap := Finsupp.mapRange.linearMap h.retractMap.toLinearMap
      isIntertwining' := fun g => by ext i f; simp [h.retractMap.isIntertwining] }
  retract_comp_section := by
    ext i p
    simp [← IntertwiningMap.comp_apply, h.retract_comp_section]

/-- The left ideal `R[G] a` of a quasi-idempotent `a * a = κ • a` (`IsUnit κ`) is a
`G`-equivariant retract of `leftRegular R G`. -/
noncomputable def idealSpanOfQuasiIdempotent {a : MonoidAlgebra R G} {κ : R}
    (ha : a * a = κ • a) (hκ : IsUnit κ) :
    Retract (ofModule' (k := R) (G := G) (Ideal.span {a} : Ideal (MonoidAlgebra R G)))
      (leftRegular R G) where
  sectionMap :=
    { toLinearMap := (Ideal.span {a} : Ideal (MonoidAlgebra R G)).subtype.restrictScalars R
      isIntertwining' := fun g => LinearMap.ext fun x => by
        simp [TauCeti.Representation.ofModule'_apply, leftRegular_apply_eq_single_mul] }
  retractMap :=
    { toLinearMap := ((↑hκ.unit⁻¹ : R) • LinearMap.mulRight R a).codRestrict
        ((Ideal.span {a} : Ideal (MonoidAlgebra R G)).restrictScalars R) fun x =>
          Submodule.smul_mem _ _ (Ideal.mem_span_singleton'.mpr ⟨x, rfl⟩)
      isIntertwining' := fun g => LinearMap.ext fun x => Subtype.ext <| by
        change (↑hκ.unit⁻¹ : R) • (leftRegular R G g x * a) =
          MonoidAlgebra.single g (1 : R) * ((↑hκ.unit⁻¹ : R) • (x * a))
        rw [leftRegular_apply_eq_single_mul, mul_assoc, mul_smul_comm] }
  retract_comp_section := IntertwiningMap.ext <| LinearMap.ext fun ⟨x, hx⟩ => by
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hx
    apply Subtype.ext
    change (↑hκ.unit⁻¹ : R) • (r * a * a) = r * a
    rw [mul_assoc, ha, mul_smul_comm, smul_smul, hκ.val_inv_mul, one_smul]

/-- Specialization of `idealSpanOfQuasiIdempotent` to an idempotent `e : R[G]`. -/
noncomputable def idealSpan {e : MonoidAlgebra R G} (he : IsIdempotentElem e) :
    Retract (ofModule' (k := R) (G := G) (Ideal.span {e} : Ideal (MonoidAlgebra R G)))
      (leftRegular R G) :=
  idealSpanOfQuasiIdempotent (κ := 1) (by simpa using he.eq) isUnit_one

/-- Any retract of a representation with projective `asModule` has projective `asModule`. -/
theorem projective_asModule (h : Retract ρP ρF)
    [Module.Projective (MonoidAlgebra R G) ρF.asModule] :
    Module.Projective (MonoidAlgebra R G) ρP.asModule :=
  Module.Projective.of_split
    (IntertwiningMap.equivLinearMapAsModule ρP ρF h.sectionMap)
    (IntertwiningMap.equivLinearMapAsModule ρF ρP h.retractMap)
    (LinearMap.ext fun x => congrArg (fun f : IntertwiningMap ρP ρP => f x) h.retract_comp_section)

instance instProjectiveLeftRegularAsModule :
    Module.Projective (MonoidAlgebra R G) (leftRegular R G).asModule :=
  haveI : Module.Free (MonoidAlgebra R G) (free R G Unit).asModule :=
    free_asModule_free R G Unit
  (ofEquiv (leftRegularEquivFreeUnit R G)).projective_asModule

/-- Any `R[G]`-module whose `ofModule'` retracts into a projective representation is projective. -/
theorem projective_ofModule' [Module (MonoidAlgebra R G) P] [IsScalarTower R (MonoidAlgebra R G) P]
    (h : Retract (ofModule' (k := R) (G := G) P) ρF)
    [Module.Projective (MonoidAlgebra R G) ρF.asModule] :
    Module.Projective (MonoidAlgebra R G) P :=
  haveI := h.projective_asModule
  Module.Projective.of_equiv' (TauCeti.Representation.ofModule'AsModuleEquiv P)

/-- The left ideal `R[G] a` of a quasi-idempotent `a * a = κ • a` (`IsUnit κ`) is projective. -/
theorem projective_idealSpanOfQuasiIdempotent {a : MonoidAlgebra R G} {κ : R}
    (ha : a * a = κ • a) (hκ : IsUnit κ) :
    Module.Projective (MonoidAlgebra R G) (Ideal.span {a} : Ideal (MonoidAlgebra R G)) :=
  (idealSpanOfQuasiIdempotent ha hκ).projective_ofModule'

/-- The left ideal `R[G] e` of any idempotent `e : R[G]` is projective over `R[G]`. -/
theorem projective_idealSpan {e : MonoidAlgebra R G} (he : IsIdempotentElem e) :
    Module.Projective (MonoidAlgebra R G) (Ideal.span {e} : Ideal (MonoidAlgebra R G)) :=
  (idealSpan he).projective_ofModule'

end Retract

end RetractCommSemiring

section FrobeniusAndProjectivity

variable {R G P Q : Type*} [CommSemiring R] [Group G]
  [AddCommMonoid P] [Module R P] [AddCommMonoid Q] [Module R Q]

/-- Frobenius reciprocity for any `R`-module `Q` with basis `b : Module.Basis α R Q` (arbitrary
index type `α`): `(leftRegular R G) ⊗ Q ≃ free R G α`. -/
noncomputable def leftRegularTensorEquivFree {α : Type*}
    (ρQ : Representation R G Q) (b : Module.Basis α R Q) :
    ((leftRegular R G).tprod ρQ).Equiv (free R G α) :=
  (leftRegularTensorEquivTrivial ρQ).trans <|
    (Representation.Equiv.mk
      (TensorProduct.congr (LinearEquiv.refl R _)
        (b.repr.trans (MonoidAlgebra.coeffLinearEquiv R).symm))
      fun g => by ext x q; simp).trans (leftRegularTensorTrivialIsoFree α)

/-- Tensoring a retract `ρP → free R G α` with any `R`-linear retract `Q → R[β]` yields a
`G`-equivariant retract `ρP ⊗ ρQ → free R G (α × β)`. -/
noncomputable def Retract.tprod_free_of_retract {α β : Type*} {ρP : Representation R G P}
    (hP : Retract ρP (free R G α)) (ρQ : Representation R G Q)
    (hQ : Retract (trivial R G Q) (trivial R G R[β])) :
    Retract (ρP.tprod ρQ) (free R G (α × β)) := by
  classical
  let rStep : Retract ((leftRegular R G).tprod ρQ) (free R G β) :=
    ((Retract.ofEquiv (leftRegularTensorEquivTrivial ρQ)).comp
      ((Retract.refl (leftRegular R G)).tensor hQ)).comp
      (Retract.ofEquiv (leftRegularTensorTrivialIsoFree β))
  exact ((hP.tensor (Retract.refl ρQ)).comp
    (Retract.ofEquiv (finsuppTensorLeft (leftRegular R G) ρQ α))).comp
    ((rStep.finsupp α).comp (Retract.ofEquiv (freeFinsuppEquiv R G α β)))

/-- Tensoring a retract `ρP → free R G α` with a free `R`-module `Q` of basis `b : Basis β R Q`
yields a retract into `free R G (α × β)`. -/
noncomputable def Retract.tprod_free_of_basis {α β : Type*} {ρP : Representation R G P}
    (h : Retract ρP (free R G α)) (ρQ : Representation R G Q) (b : Module.Basis β R Q) :
    Retract (ρP.tprod ρQ) (free R G (α × β)) :=
  h.tprod_free_of_retract ρQ <| Retract.ofEquiv <|
    Representation.Equiv.mk (b.repr.trans (MonoidAlgebra.coeffLinearEquiv R).symm) fun _ => rfl

/-- Tensoring a quasi-idempotent left ideal `R[G] a` with a free `R`-module `Q` of basis
`b : Basis β R Q` yields a retract into `free R G β`. -/
noncomputable def Retract.idealSpanOfQuasiIdempotentTprodFree {β : Type*}
    {a : MonoidAlgebra R G} {κ : R} (ha : a * a = κ • a) (hκ : IsUnit κ)
    (ρQ : Representation R G Q) (b : Module.Basis β R Q) :
    Retract ((ofModule' (k := R) (G := G) (Ideal.span {a} : Ideal (MonoidAlgebra R G))).tprod ρQ)
      (free R G β) :=
  ((Retract.idealSpanOfQuasiIdempotent ha hκ).tensor (Retract.refl ρQ)).comp
    (Retract.ofEquiv (leftRegularTensorEquivFree ρQ b))

/-- Basis-free tensor-product projectivity: if `ρP.asModule` is projective over `R[G]` and `Q` is
projective over `R`, then `(ρP.tprod ρQ).asModule` is projective over `R[G]`. -/
theorem projective_asModule_tprod (ρP : Representation R G P) (ρQ : Representation R G Q)
    [hP : Module.Projective (MonoidAlgebra R G) ρP.asModule] [hQ : Module.Projective R Q] :
    Module.Projective (MonoidAlgebra R G) (ρP.tprod ρQ).asModule := by
  obtain ⟨sP, hsP⟩ := hP.out
  obtain ⟨sQ, hsQ⟩ := hQ.out
  let eF := finsuppLEquivFreeAsModule R G ρP.asModule
  let rP : Retract ρP (free R G ρP.asModule) :=
    { sectionMap := (IntertwiningMap.equivLinearMapAsModule ρP (free R G ρP.asModule)).symm
        (eF.toLinearMap.comp sP)
      retractMap := (IntertwiningMap.equivLinearMapAsModule (free R G ρP.asModule) ρP).symm
        ((Finsupp.linearCombination (MonoidAlgebra R G) id).comp eF.symm.toLinearMap)
      retract_comp_section := by
        ext x
        change Finsupp.linearCombination (MonoidAlgebra R G) id (eF.symm (eF (sP x))) = x
        rw [LinearEquiv.symm_apply_apply]; exact hsP x }
  let cQ : R[Q] ≃ₗ[R] (Q →₀ R) := MonoidAlgebra.coeffLinearEquiv R
  let rQ : Retract (trivial R G Q) (trivial R G R[Q]) :=
    { sectionMap := ⟨cQ.symm.toLinearMap.comp sQ, fun _ => rfl⟩
      retractMap := ⟨(Finsupp.linearCombination R id).comp cQ.toLinearMap, fun _ => rfl⟩
      retract_comp_section := by ext q; simpa [cQ] using hsQ q }
  have : Module.Free (MonoidAlgebra R G) (free R G (ρP.asModule × Q)).asModule :=
    free_asModule_free R G (ρP.asModule × Q)
  exact (rP.tprod_free_of_retract ρQ rQ).projective_asModule

end FrobeniusAndProjectivity

section Coinvariants

variable {R G M M' P F : Type*} [CommRing R] [Group G]
  [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R M']
  [AddCommGroup P] [Module R P] [AddCommGroup F] [Module R F]
  {ρP : Representation R G P} {ρF : Representation R G F}
  {ρ : Representation R G M} {ρ' : Representation R G M'}

/-- An equivalence of representations induces a linear equivalence on coinvariants. -/
noncomputable def Coinvariants.congr (e : ρP.Equiv ρF) :
    Coinvariants ρP ≃ₗ[R] Coinvariants ρF :=
  LinearEquiv.ofLinearMap
    (Coinvariants.map _ _ e.toIntertwiningMap) (Coinvariants.map _ _ e.symm.toIntertwiningMap)
    (Coinvariants.hom_ext <| LinearMap.ext fun x => by simp)
    (Coinvariants.hom_ext <| LinearMap.ext fun x => by simp)

/-- General natural section on coinvariants induced by a retract `h : Retract ρP ρF`. -/
noncomputable def Retract.coinvariantsSectionOf (h : Retract ρP ρF) (ρ : Representation R G M) :
    Coinvariants (ρ.tprod ρP) →ₗ[R] Coinvariants (ρ.tprod ρF) :=
  Coinvariants.map _ _ (h.sectionMap.lTensor ρ)

/-- General natural retraction on coinvariants induced by a retract `h : Retract ρP ρF`. -/
noncomputable def Retract.coinvariantsRetractionOf (h : Retract ρP ρF) (ρ : Representation R G M) :
    Coinvariants (ρ.tprod ρF) →ₗ[R] Coinvariants (ρ.tprod ρP) :=
  Coinvariants.map _ _ (h.retractMap.lTensor ρ)

theorem Retract.coinvariantsRetractionOf_comp_sectionOf (h : Retract ρP ρF)
    (ρ : Representation R G M) :
    h.coinvariantsRetractionOf ρ ∘ₗ h.coinvariantsSectionOf ρ = LinearMap.id :=
  Coinvariants.hom_ext <| TensorProduct.ext' fun m p => by
    simp [coinvariantsRetractionOf, coinvariantsSectionOf, ← IntertwiningMap.comp_apply,
      h.retract_comp_section]

theorem Retract.coinvariantsSectionOf_natural (h : Retract ρP ρF) (T : IntertwiningMap ρ ρ') :
    h.coinvariantsSectionOf ρ' ∘ₗ Coinvariants.map _ _ (T.rTensor ρP) =
      Coinvariants.map _ _ (T.rTensor ρF) ∘ₗ h.coinvariantsSectionOf ρ := by
  rw [coinvariantsSectionOf, coinvariantsSectionOf, Coinvariants.map_comp, Coinvariants.map_comp,
    IntertwiningMap.lTensor_comp_rTensor, IntertwiningMap.rTensor_comp_lTensor]

theorem Retract.coinvariantsRetractionOf_natural (h : Retract ρP ρF) (T : IntertwiningMap ρ ρ') :
    h.coinvariantsRetractionOf ρ' ∘ₗ Coinvariants.map _ _ (T.rTensor ρF) =
      Coinvariants.map _ _ (T.rTensor ρP) ∘ₗ h.coinvariantsRetractionOf ρ := by
  rw [coinvariantsRetractionOf, coinvariantsRetractionOf, Coinvariants.map_comp,
    Coinvariants.map_comp, IntertwiningMap.lTensor_comp_rTensor,
    IntertwiningMap.rTensor_comp_lTensor]

/-- Transporting a coinvariant retract along any linear equivalence preserves the splitting. -/
theorem Retract.coinvariantsRetraction_comp_of_equiv {N : Type*} [AddCommGroup N] [Module R N]
    (h : Retract ρP ρF) (ρ : Representation R G M) (e : Coinvariants (ρ.tprod ρF) ≃ₗ[R] N) :
    (h.coinvariantsRetractionOf ρ ∘ₗ e.symm.toLinearMap) ∘ₗ
      (e.toLinearMap ∘ₗ h.coinvariantsSectionOf ρ) = LinearMap.id :=
  LinearMap.ext fun x => by
    simpa [LinearMap.comp_apply] using
      LinearMap.congr_fun (h.coinvariantsRetractionOf_comp_sectionOf ρ) x

/-- Evaluating `coinvariantsTprodLeftRegularLEquiv` on `⟦m ⊗ₜ x⟧` applies `mapDomain Inv.inv x`
through `ρ.asAlgebraHom`. -/
theorem coinvariantsTprodLeftRegularLEquiv_mk_tmul (ρ : Representation R G M) (m : M)
    (x : MonoidAlgebra R G) :
    coinvariantsTprodLeftRegularLEquiv ρ (Coinvariants.mk _ (m ⊗ₜ[R] x)) =
      ρ.asAlgebraHom (MonoidAlgebra.mapDomain Inv.inv x) m := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x₁ x₂ h₁ h₂ =>
    rw [TensorProduct.tmul_add, map_add, map_add, h₁, h₂, MonoidAlgebra.mapDomain_add, map_add,
      LinearMap.add_apply]
  | single g r => simp [MonoidAlgebra.mapDomain_single, asAlgebraHom_single]

/-- Naturality of `coinvariantsTprodLeftRegularLEquiv` with respect to any intertwiner `T`. -/
theorem coinvariantsTprodLeftRegularLEquiv_natural (T : IntertwiningMap ρ ρ') :
    (coinvariantsTprodLeftRegularLEquiv ρ').toLinearMap ∘ₗ
        Coinvariants.map _ _ (T.rTensor (leftRegular R G)) =
      T.toLinearMap ∘ₗ (coinvariantsTprodLeftRegularLEquiv ρ).toLinearMap := by
  refine Coinvariants.hom_ext <| TensorProduct.ext' fun m x => ?_
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x₁ x₂ h₁ h₂ => simp only [TensorProduct.tmul_add, map_add, h₁, h₂]
  | single g r => simp [T.isIntertwining]

/-- Universe-polymorphic natural equivalence `(M ⊗ free R G α)_G ≃ₗ[R] (α →₀ M)` without
`[Fintype α]` or `[DecidableEq α]`. -/
noncomputable def coinvariantsTprodFreeLEquiv (ρ : Representation R G M) (α : Type*) :
    Coinvariants (ρ.tprod (free R G α)) ≃ₗ[R] (α →₀ M) := by
  classical
  exact (Coinvariants.congr (finsuppTensorRight ρ (leftRegular R G) α)).trans
    ((coinvariantsFinsuppLEquiv (ρ.tprod (leftRegular R G)) α).trans
      (Finsupp.mapRange.linearEquiv (coinvariantsTprodLeftRegularLEquiv ρ)))

@[simp]
theorem coinvariantsTprodFreeLEquiv_mk_tmul_single_single (ρ : Representation R G M) {α : Type*}
    (m : M) (a : α) (g : G) (r : R) :
    coinvariantsTprodFreeLEquiv ρ α
        (Coinvariants.mk _ (m ⊗ₜ[R] Finsupp.single a (MonoidAlgebra.single g r))) =
      Finsupp.single a (r • ρ g⁻¹ m) := by
  classical
  simp [coinvariantsTprodFreeLEquiv, Coinvariants.congr, finsuppTensorRight_apply_tmul]

theorem coinvariantsTprodFreeLEquiv_natural {α : Type*} (T : IntertwiningMap ρ ρ') :
    (coinvariantsTprodFreeLEquiv ρ' α).toLinearMap ∘ₗ
        Coinvariants.map _ _ (T.rTensor (free R G α)) =
      Finsupp.mapRange.linearMap T.toLinearMap ∘ₗ
        (coinvariantsTprodFreeLEquiv ρ α).toLinearMap := by
  refine Coinvariants.hom_ext <| TensorProduct.ext' fun m f => ?_
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add f₁ f₂ h₁ h₂ => simp only [TensorProduct.tmul_add, map_add, h₁, h₂]
  | single a x =>
    induction x using MonoidAlgebra.induction_linear with
    | zero => simp
    | add x₁ x₂ h₁ h₂ => simp only [Finsupp.single_add, TensorProduct.tmul_add, map_add, h₁, h₂]
    | single g r => simp [T.isIntertwining]

/-- Finite-index specialization `(M ⊗ free R G α)_G ≃ₗ[R] (α → M)` via
`Finsupp.linearEquivFunOnFinite`. -/
noncomputable def coinvariantsTprodFreeFunLEquiv (ρ : Representation R G M) (α : Type*)
    [Fintype α] : Coinvariants (ρ.tprod (free R G α)) ≃ₗ[R] (α → M) :=
  (coinvariantsTprodFreeLEquiv ρ α).trans (Finsupp.linearEquivFunOnFinite R M α)

theorem coinvariantsTprodFreeFunLEquiv_natural {α : Type*} [Fintype α] (T : IntertwiningMap ρ ρ') :
    (coinvariantsTprodFreeFunLEquiv ρ' α).toLinearMap ∘ₗ
        Coinvariants.map _ _ (T.rTensor (free R G α)) =
      LinearMap.piMap (fun _ : α => T.toLinearMap) ∘ₗ
        (coinvariantsTprodFreeFunLEquiv ρ α).toLinearMap :=
  LinearMap.ext fun x => funext fun i => DFunLike.congr_fun
    (LinearMap.congr_fun (coinvariantsTprodFreeLEquiv_natural (α := α) T) x) i

/-- Natural section exhibiting `(M ⊗ P)_G` as an `R`-linear direct summand of `α →₀ M`. -/
noncomputable def Retract.coinvariantsSection {α : Type*} (h : Retract ρP (free R G α))
    (ρ : Representation R G M) : Coinvariants (ρ.tprod ρP) →ₗ[R] (α →₀ M) :=
  (coinvariantsTprodFreeLEquiv ρ α).toLinearMap ∘ₗ h.coinvariantsSectionOf ρ

/-- Natural retraction exhibiting `(M ⊗ P)_G` as an `R`-linear direct summand of `α →₀ M`. -/
noncomputable def Retract.coinvariantsRetraction {α : Type*} (h : Retract ρP (free R G α))
    (ρ : Representation R G M) : (α →₀ M) →ₗ[R] Coinvariants (ρ.tprod ρP) :=
  h.coinvariantsRetractionOf ρ ∘ₗ (coinvariantsTprodFreeLEquiv ρ α).symm.toLinearMap

theorem Retract.coinvariantsRetraction_comp_section {α : Type*} (h : Retract ρP (free R G α))
    (ρ : Representation R G M) :
    h.coinvariantsRetraction ρ ∘ₗ h.coinvariantsSection ρ = LinearMap.id :=
  h.coinvariantsRetraction_comp_of_equiv ρ (coinvariantsTprodFreeLEquiv ρ α)

theorem Retract.coinvariantsSection_natural {α : Type*} (h : Retract ρP (free R G α))
    (T : IntertwiningMap ρ ρ') :
    h.coinvariantsSection ρ' ∘ₗ Coinvariants.map _ _ (T.rTensor ρP) =
      Finsupp.mapRange.linearMap T.toLinearMap ∘ₗ h.coinvariantsSection ρ := by
  rw [coinvariantsSection, coinvariantsSection, LinearMap.comp_assoc,
    h.coinvariantsSectionOf_natural T, ← LinearMap.comp_assoc,
    coinvariantsTprodFreeLEquiv_natural T, LinearMap.comp_assoc]

theorem Retract.coinvariantsRetraction_natural {α : Type*} (h : Retract ρP (free R G α))
    (T : IntertwiningMap ρ ρ') :
    h.coinvariantsRetraction ρ' ∘ₗ Finsupp.mapRange.linearMap T.toLinearMap =
      Coinvariants.map _ _ (T.rTensor ρP) ∘ₗ h.coinvariantsRetraction ρ := by
  have hsymm : (coinvariantsTprodFreeLEquiv ρ' α).symm.toLinearMap ∘ₗ
      Finsupp.mapRange.linearMap T.toLinearMap =
      Coinvariants.map _ _ (T.rTensor (free R G α)) ∘ₗ
        (coinvariantsTprodFreeLEquiv ρ α).symm.toLinearMap := by
    refine LinearMap.ext fun f => (coinvariantsTprodFreeLEquiv ρ' α).injective ?_
    have hnat := LinearMap.congr_fun (coinvariantsTprodFreeLEquiv_natural (α := α) T)
      ((coinvariantsTprodFreeLEquiv ρ α).symm f)
    simpa [LinearMap.comp_apply] using hnat.symm
  rw [coinvariantsRetraction, coinvariantsRetraction, LinearMap.comp_assoc, hsymm,
    ← LinearMap.comp_assoc, h.coinvariantsRetractionOf_natural T, LinearMap.comp_assoc]

/-- For any quasi-idempotent `a * a = κ • a` (`IsUnit κ`) in `R[G]`,
`(M ⊗_R R[G] a)_G ≃ₗ[R] range (ρ.asAlgebraHom (mapDomain Inv.inv a))`. -/
noncomputable def coinvariantsTprodIdealEquivRange (ρ : Representation R G M)
    {a : MonoidAlgebra R G} {κ : R} (ha : a * a = κ • a) (hκ : IsUnit κ) :
    Coinvariants (ρ.tprod (ofModule' (k := R) (G := G)
      (Ideal.span {a} : Ideal (MonoidAlgebra R G)))) ≃ₗ[R]
      LinearMap.range (ρ.asAlgebraHom (MonoidAlgebra.mapDomain Inv.inv a)) :=
  let h := Retract.idealSpanOfQuasiIdempotent ha hκ
  let φ := (coinvariantsTprodLeftRegularLEquiv ρ).toLinearMap ∘ₗ h.coinvariantsSectionOf ρ
  let ψ := h.coinvariantsRetractionOf ρ ∘ₗ (coinvariantsTprodLeftRegularLEquiv ρ).symm.toLinearMap
  have hψφ : ψ ∘ₗ φ = LinearMap.id :=
    h.coinvariantsRetraction_comp_of_equiv ρ (coinvariantsTprodLeftRegularLEquiv ρ)
  have hcomp : ∀ m : M, φ (ψ m) =
      (↑hκ.unit⁻¹ : R) • ρ.asAlgebraHom (MonoidAlgebra.mapDomain Inv.inv a) m := fun m => by
    have hsec : h.sectionMap (h.retractMap (MonoidAlgebra.single 1 (1 : R))) =
        (↑hκ.unit⁻¹ : R) • a := by
      change (↑hκ.unit⁻¹ : R) • (MonoidAlgebra.single 1 (1 : R) * a) = _
      rw [← MonoidAlgebra.one_def, one_mul]
    simp only [φ, ψ, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      coinvariantsTprodLeftRegularLEquiv_symm_apply, Retract.coinvariantsSectionOf,
      Retract.coinvariantsRetractionOf, Coinvariants.map_mk, IntertwiningMap.lTensor_apply, hsec]
    rw [TensorProduct.tmul_smul, map_smul, map_smul, coinvariantsTprodLeftRegularLEquiv_mk_tmul]
  have hrange : LinearMap.range φ =
      LinearMap.range (ρ.asAlgebraHom (MonoidAlgebra.mapDomain Inv.inv a)) := by
    refine le_antisymm ?_ ?_
    · rintro _ ⟨x, rfl⟩
      have hx : φ x = φ (ψ (φ x)) := congrArg φ (LinearMap.congr_fun hψφ x).symm
      rw [hx, hcomp]
      exact ⟨(↑hκ.unit⁻¹ : R) • φ x, map_smul _ _ _⟩
    · rintro _ ⟨m, rfl⟩
      exact ⟨ψ (κ • m), by rw [hcomp, map_smul, smul_smul, hκ.val_inv_mul, one_smul]⟩
  (LinearEquiv.ofInjective φ <| Function.LeftInverse.injective (g := ψ) fun x =>
    LinearMap.congr_fun hψφ x).trans (LinearEquiv.ofEq _ _ hrange)

/-- Naturality of `coinvariantsTprodIdealEquivRange` for every intertwiner `T`. -/
theorem coinvariantsTprodIdealEquivRange_natural (T : IntertwiningMap ρ ρ')
    {a : MonoidAlgebra R G} {κ : R} (ha : a * a = κ • a) (hκ : IsUnit κ)
    (x : Coinvariants (ρ.tprod (ofModule' (k := R) (G := G)
      (Ideal.span {a} : Ideal (MonoidAlgebra R G))))) :
    ((coinvariantsTprodIdealEquivRange ρ' ha hκ (Coinvariants.map _ _ (T.rTensor _) x) : M') =
      T (coinvariantsTprodIdealEquivRange ρ ha hκ x)) := by
  let h := Retract.idealSpanOfQuasiIdempotent ha hκ
  have h1 := LinearMap.congr_fun (h.coinvariantsSectionOf_natural T) x
  have h2 := LinearMap.congr_fun (coinvariantsTprodLeftRegularLEquiv_natural T)
    (h.coinvariantsSectionOf ρ x)
  simpa [coinvariantsTprodIdealEquivRange, h, LinearMap.comp_apply] using
    (congrArg (coinvariantsTprodLeftRegularLEquiv ρ') h1).trans h2

end Coinvariants

end Representation

namespace PiTensorProduct

variable {R V W κ : Type*} [CommSemiring R]
  [AddCommMonoid V] [Module R V] [AddCommMonoid W] [Module R W]

/-- `f^{⊗ κ}` as an intertwining map between permutation representations on tensor powers. -/
@[simps toLinearMap]
noncomputable def mapIntertwining (f : V →ₗ[R] W) :
    Representation.IntertwiningMap
      (reindexRepresentation R V κ) (reindexRepresentation R W κ) where
  toLinearMap := map fun _ : κ => f
  isIntertwining' σ := LinearMap.ext fun x => map_reindex (f := fun _ : κ => f) σ x

end PiTensorProduct
