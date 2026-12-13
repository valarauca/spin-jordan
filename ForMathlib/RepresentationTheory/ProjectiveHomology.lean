/-
Copyright (c) 2026 Spin-Jordan Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ForMathlib.LinearAlgebra.Subquotient
import ForMathlib.RepresentationTheory.CoinvariantRetract
import TauCeti.RepresentationTheory.CharacterTwist

/-!
# Projective Split-Exact Coinvariant Homology and Permutation Complex

General `[CommRing R] [Group G]` homological infrastructure for `Representation.Coinvariants`:

1. `Representation.SplitExact`, `tprod_splitExact_of_projective`, `IntertwiningMap.charTwist`,
   `kerSubrep`, `kerSubrepIncl`, `rangeToKer`, `subquotientRep`, `subquotientProj`, and the
   explicit canonical homology equivalence `Representation.coinvariantsTprodHomologyEquiv`
   (natural in arbitrary `T : IntertwiningMap ρV ρV'`).
2. Character-free augmentation–diagonal permutation complex `permRep`, `permEta`, `permEps`,
   `permHomology`, `permHomologyRep`, `permKer_projective`, `permHomologyRep_retract_trivial`, and
   `permHomology_projective` for arbitrary `[CommRing R]` and `[Fintype ι] [Nonempty ι]` with
   `(Fintype.card ι : R) = 0`.
-/

open scoped TensorProduct

namespace Representation

section SplitExactHomology

variable {R G : Type*} [CommRing R] [Group G]

/-- Left-tensoring an intertwining map distributes over composition. -/
theorem IntertwiningMap.lTensor_comp {P A B C : Type*} [AddCommGroup P] [Module R P]
    [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C]
    {ρP : Representation R G P} {ρA : Representation R G A} {ρB : Representation R G B}
    {ρC : Representation R G C} (g : IntertwiningMap ρB ρC) (f : IntertwiningMap ρA ρB) :
    (g.comp f).lTensor ρP = (g.lTensor ρP).comp (f.lTensor ρP) :=
  IntertwiningMap.ext <| TensorProduct.ext' fun _ _ => rfl

/-- Character-twist functor on intertwining maps. -/
def IntertwiningMap.charTwist {M N : Type*} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] {ρM : Representation R G M} {ρN : Representation R G N}
    (f : IntertwiningMap ρM ρN) (χ : G →* Rˣ) :
    IntertwiningMap (ρM.charTwist χ) (ρN.charTwist χ) where
  toLinearMap := f.toLinearMap
  isIntertwining' g := LinearMap.ext fun m => by
    simpa [map_smul] using congrArg ((χ g : R) • ·) (LinearMap.congr_fun (f.isIntertwining' g) m)

/-- Extensionality for linear maps out of `Coinvariants (reindexRepresentation R M ι ⊗ ρU)` on pure
tensors `tprod R x ⊗ₜ u`. -/
theorem Coinvariants.tprod_piTensor_hom_ext {ι M U X : Type*} [AddCommGroup M]
    [Module R M] [AddCommGroup U] [Module R U] [AddCommGroup X] [Module R X]
    {ρU : Representation R (Equiv.Perm ι) U}
    {f g : Coinvariants ((PiTensorProduct.reindexRepresentation R M ι).tprod ρU) →ₗ[R] X}
    (h : ∀ (x : ι → M) (u : U),
      f (Coinvariants.mk _ (PiTensorProduct.tprod R x ⊗ₜ[R] u)) =
        g (Coinvariants.mk _ (PiTensorProduct.tprod R x ⊗ₜ[R] u))) : f = g :=
  Coinvariants.hom_ext <| TensorProduct.ext' fun t u =>
    PiTensorProduct.induction_on t (fun r x => by
      simp only [LinearMap.comp_apply, ← TensorProduct.smul_tmul', map_smul, h x u])
      fun _ _ ha hb => by
        simp only [LinearMap.comp_apply, TensorProduct.add_tmul, map_add] at ha hb ⊢
        exact congrArg₂ (· + ·) ha hb

section ThreeTerm

variable {A B C : Type*} [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
  [AddCommGroup C] [Module R C] {ρA : Representation R G A} {ρB : Representation R G B}
  {ρC : Representation R G C}

/-- A `G`-equivariant split exact sequence `0 → A —i→ B —π→ C → 0` with fixed maps `(i, π)`. -/
structure SplitExact (i : IntertwiningMap ρA ρB) (π : IntertwiningMap ρB ρC) where
  r : IntertwiningMap ρB ρA
  s : IntertwiningMap ρC ρB
  r_comp_i : r.comp i = IntertwiningMap.id ρA
  π_comp_s : π.comp s = IntertwiningMap.id ρC
  π_comp_i : π.comp i = 0
  i_comp_r_add_s_comp_π : i.comp r + s.comp π = IntertwiningMap.id ρB

/-- Tensoring a short exact sequence `0 → A —i→ B —π→ C → 0` of `R[G]`-modules with an
`R[G]`-projective representation `ρP` splits equivariantly whenever `C` is `R`-projective. -/
theorem tprod_splitExact_of_projective {P : Type*} [AddCommGroup P] [Module R P]
    {ρP : Representation R G P} [Module.Projective (MonoidAlgebra R G) ρP.asModule]
    [Module.Projective R C] (i : IntertwiningMap ρA ρB) (π : IntertwiningMap ρB ρC)
    (hi : Function.Injective i) (hπ : Function.Surjective π)
    (hex : LinearMap.range i.toLinearMap = LinearMap.ker π.toLinearMap) :
    Nonempty (SplitExact (i.lTensor ρP) (π.lTensor ρP)) := by
  obtain ⟨s₀, hs₀⟩ := Module.projective_lifting_property π.toLinearMap LinearMap.id hπ
  have hmem : ∀ b : B, b - s₀ (π b) ∈ LinearMap.range i.toLinearMap := fun b => by
    rw [hex, LinearMap.mem_ker]
    change π (b - s₀ (π b)) = 0
    rw [map_sub, show π (s₀ (π b)) = (π.toLinearMap ∘ₗ s₀) (π b) from rfl, hs₀,
      LinearMap.id_apply, sub_self]
  let r₀ : B →ₗ[R] A := (LinearEquiv.ofInjective i.toLinearMap hi).symm.toLinearMap ∘ₗ
    (LinearMap.id - s₀ ∘ₗ π.toLinearMap).codRestrict (LinearMap.range i.toLinearMap) hmem
  have hir₀ : ∀ b, i (r₀ b) = b - s₀ (π b) := fun b => by
    have h := (LinearEquiv.ofInjective i.toLinearMap hi).apply_symm_apply
      ⟨b - s₀ (π b), hmem b⟩
    exact congrArg Subtype.val h
  have hr₀i : r₀.comp i.toLinearMap = LinearMap.id := LinearMap.ext fun a => hi <| by
    have hπi : π (i a) = 0 := LinearMap.mem_ker.mp (hex ▸ LinearMap.mem_range_self i.toLinearMap a)
    simp [hir₀, hπi]
  have hπi : π.comp i = 0 := IntertwiningMap.ext <| LinearMap.ext fun a => by
    change π.toLinearMap (i.toLinearMap a) = 0
    exact LinearMap.mem_ker.mp (hex ▸ LinearMap.mem_range_self i.toLinearMap a)
  have hr₀iP : r₀.lTensor P ∘ₗ (i.lTensor ρP).toLinearMap = LinearMap.id := by
    change r₀.lTensor P ∘ₗ i.toLinearMap.lTensor P = LinearMap.id
    rw [← LinearMap.lTensor_comp, hr₀i, LinearMap.lTensor_id]
  have hiP_inj : Function.Injective (i.lTensor ρP) :=
    Function.LeftInverse.injective (g := r₀.lTensor P) fun z => LinearMap.congr_fun hr₀iP z
  have hπP_surj : Function.Surjective (π.lTensor ρP) := fun z =>
    ⟨s₀.lTensor P z, by
      change (π.toLinearMap.lTensor P ∘ₗ s₀.lTensor P) z = z
      rw [← LinearMap.lTensor_comp, hs₀, LinearMap.lTensor_id, LinearMap.id_apply]⟩
  have hproj : Module.Projective (MonoidAlgebra R G) (ρP.tprod ρC).asModule :=
    projective_asModule_tprod ρP ρC
  let πMod := IntertwiningMap.equivLinearMapAsModule (ρP.tprod ρB) (ρP.tprod ρC) (π.lTensor ρP)
  obtain ⟨sMod, hsMod⟩ := Module.projective_lifting_property πMod LinearMap.id hπP_surj
  let s : IntertwiningMap (ρP.tprod ρC) (ρP.tprod ρB) :=
    (IntertwiningMap.equivLinearMapAsModule (ρP.tprod ρC) (ρP.tprod ρB)).symm sMod
  have hπs : (π.lTensor ρP).comp s = IntertwiningMap.id (ρP.tprod ρC) :=
    IntertwiningMap.ext <| LinearMap.ext fun c => LinearMap.congr_fun hsMod c
  have hidP : i.toLinearMap.lTensor P ∘ₗ r₀.lTensor P + s₀.lTensor P ∘ₗ π.toLinearMap.lTensor P =
      LinearMap.id := TensorProduct.ext' fun p b => by
    simp [hir₀, TensorProduct.tmul_sub]
  have hker_fix : ∀ z, (π.lTensor ρP) z = 0 → (i.lTensor ρP) (r₀.lTensor P z) = z := fun z hz => by
    have h := LinearMap.congr_fun hidP z
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply] at h
    change (i.lTensor ρP) (r₀.lTensor P z) + s₀.lTensor P ((π.lTensor ρP) z) = z at h
    simpa [hz] using h
  have hsub_ker : ∀ z, (π.lTensor ρP) (z - s ((π.lTensor ρP) z)) = 0 := fun z => by
    rw [map_sub, ← IntertwiningMap.comp_apply, hπs]
    exact sub_self _
  let rLin : (P ⊗[R] B) →ₗ[R] (P ⊗[R] A) :=
    r₀.lTensor P ∘ₗ (LinearMap.id - s.toLinearMap ∘ₗ (π.lTensor ρP).toLinearMap)
  have hir : ∀ z, (i.lTensor ρP) (rLin z) = z - s ((π.lTensor ρP) z) := fun z =>
    hker_fix _ (hsub_ker z)
  let r : IntertwiningMap (ρP.tprod ρB) (ρP.tprod ρA) :=
    { toLinearMap := rLin
      isIntertwining' := fun g => LinearMap.ext fun z => hiP_inj <| by
        change (i.lTensor ρP) (rLin ((ρP.tprod ρB) g z)) =
          (i.lTensor ρP) ((ρP.tprod ρA) g (rLin z))
        have hig := LinearMap.congr_fun ((i.lTensor ρP).isIntertwining' g) (rLin z)
        have hπg := LinearMap.congr_fun ((π.lTensor ρP).isIntertwining' g) z
        have hsg := LinearMap.congr_fun (s.isIntertwining' g) ((π.lTensor ρP) z)
        simp only [LinearMap.comp_apply] at hig hπg hsg
        change (i.lTensor ρP) ((ρP.tprod ρA) g (rLin z)) =
          (ρP.tprod ρB) g ((i.lTensor ρP) (rLin z)) at hig
        change (π.lTensor ρP) ((ρP.tprod ρB) g z) = (ρP.tprod ρC) g ((π.lTensor ρP) z) at hπg
        change s ((ρP.tprod ρC) g ((π.lTensor ρP) z)) =
          (ρP.tprod ρB) g (s ((π.lTensor ρP) z)) at hsg
        rw [hig, hir, hir, map_sub, hπg, ← hsg] }
  have hπiP : (π.lTensor ρP).comp (i.lTensor ρP) = 0 :=
    IntertwiningMap.ext <| TensorProduct.ext' fun p a => by
      simpa using congrArg (p ⊗ₜ[R] ·)
        (LinearMap.congr_fun (congrArg IntertwiningMap.toLinearMap hπi) a)
  refine ⟨⟨r, s, IntertwiningMap.ext <| LinearMap.ext fun a => hiP_inj ?_, hπs, hπiP,
    IntertwiningMap.ext <| LinearMap.ext fun z => ?_⟩⟩
  · change (i.lTensor ρP) (rLin ((i.lTensor ρP) a)) = (i.lTensor ρP) a
    have h0 : (π.lTensor ρP) ((i.lTensor ρP) a) = 0 :=
      LinearMap.congr_fun (congrArg IntertwiningMap.toLinearMap hπiP) a
    rw [hir, h0, map_zero, sub_zero]
  · change (i.lTensor ρP) (rLin z) + s ((π.lTensor ρP) z) = z
    rw [hir, sub_add_cancel]

/-- Subrepresentation on `LinearMap.ker μ.toLinearMap` for an intertwining map `μ`. -/
def kerSubrep (μ : IntertwiningMap ρB ρC) : Representation R G ↥(LinearMap.ker μ.toLinearMap) where
  toFun g := (ρB g).restrict fun b hb => by
    have h := LinearMap.congr_fun (μ.isIntertwining' g) b
    simp only [LinearMap.comp_apply] at h
    rw [LinearMap.mem_ker] at hb ⊢
    rw [h, hb, map_zero]
  map_one' := LinearMap.ext fun x => Subtype.ext <| by simp
  map_mul' g₁ g₂ := LinearMap.ext fun x => Subtype.ext <| by simp

/-- Canonical inclusion intertwining map `kerSubrep μ → ρB`. -/
def kerSubrepIncl (μ : IntertwiningMap ρB ρC) : IntertwiningMap (kerSubrep μ) ρB where
  toLinearMap := (LinearMap.ker μ.toLinearMap).subtype
  isIntertwining' _ := rfl

/-- Canonical lift `ρA → kerSubrep μ` of an intertwining map `δ` satisfying `μ.comp δ = 0`. -/
def rangeToKer (δ : IntertwiningMap ρA ρB) (μ : IntertwiningMap ρB ρC) (hcomp : μ.comp δ = 0) :
    IntertwiningMap ρA (kerSubrep μ) where
  toLinearMap := δ.toLinearMap.codRestrict (LinearMap.ker μ.toLinearMap) fun a =>
    LinearMap.mem_ker.mpr <| LinearMap.congr_fun (congrArg IntertwiningMap.toLinearMap hcomp) a
  isIntertwining' g := LinearMap.ext fun a => Subtype.ext <|
    LinearMap.congr_fun (δ.isIntertwining' g) a

/-- Canonical subquotient representation on `ker μ ⧸ (range δ).submoduleOf (ker μ)`. -/
def subquotientRep (δ : IntertwiningMap ρA ρB) (μ : IntertwiningMap ρB ρC) :
    Representation R G (↥(LinearMap.ker μ.toLinearMap) ⧸
      (LinearMap.range δ.toLinearMap).submoduleOf (LinearMap.ker μ.toLinearMap)) where
  toFun g := Submodule.mapQ _ _ (kerSubrep μ g) fun x hx => by
    rcases hx with ⟨a, ha⟩
    refine ⟨ρA g a, ?_⟩
    have h := LinearMap.congr_fun (δ.isIntertwining' g) a
    simp only [LinearMap.comp_apply] at h
    exact h.trans (congrArg (ρB g) ha)
  map_one' := LinearMap.ext fun z => Submodule.Quotient.induction_on _ z fun x =>
    congrArg Submodule.Quotient.mk (Subtype.ext <| by simp [kerSubrep])
  map_mul' g₁ g₂ := LinearMap.ext fun z => Submodule.Quotient.induction_on _ z fun x =>
    congrArg Submodule.Quotient.mk (Subtype.ext <| by simp [kerSubrep])

/-- Canonical quotient intertwining map `kerSubrep μ → subquotientRep δ μ`. -/
def subquotientProj (δ : IntertwiningMap ρA ρB) (μ : IntertwiningMap ρB ρC) :
    IntertwiningMap (kerSubrep μ) (subquotientRep δ μ) where
  toLinearMap := ((LinearMap.range δ.toLinearMap).submoduleOf (LinearMap.ker μ.toLinearMap)).mkQ
  isIntertwining' _ := rfl

/-- Subquotient representations commute strictly with `charTwist`. -/
theorem subquotientRep_charTwist (δ : IntertwiningMap ρA ρB) (μ : IntertwiningMap ρB ρC)
    (χ : G →* Rˣ) :
    subquotientRep (δ.charTwist χ) (μ.charTwist χ) = (subquotientRep δ μ).charTwist χ :=
  MonoidHom.ext fun _ => LinearMap.ext fun z =>
    Submodule.Quotient.induction_on _ z fun ⟨_, _⟩ => rfl

section CoinvariantsHomology

variable {P : Type*} [AddCommGroup P] [Module R P] {ρP : Representation R G P}
  {δ : IntertwiningMap ρA ρB} {μ : IntertwiningMap ρB ρC} (hcomp : μ.comp δ = 0)
  (h1 : SplitExact ((kerSubrepIncl μ).lTensor ρP) (μ.lTensor ρP))
  (h2 : SplitExact ((rangeToKer δ μ hcomp).lTensor ρP) ((subquotientProj δ μ).lTensor ρP))

private theorem coinvariants_δ_eq_comp_incl :
    δ.lTensor ρP = ((kerSubrepIncl μ).lTensor ρP).comp ((rangeToKer δ μ hcomp).lTensor ρP) :=
  IntertwiningMap.ext <| TensorProduct.ext' fun _ _ => rfl

/-- Explicit canonical homology isomorphism on `Coinvariants (ρV ⊗ (ρP ⊗ -))` induced by
`ρV`-independent equivariant splittings `(h1, h2)`. -/
noncomputable def coinvariantsTprodHomologyEquiv {V : Type*} [AddCommGroup V] [Module R V]
    (ρV : Representation R G V) :
    (↥(LinearMap.ker (Coinvariants.map _ _ ((μ.lTensor ρP).lTensor ρV))) ⧸
        (LinearMap.range (Coinvariants.map _ _ ((δ.lTensor ρP).lTensor ρV))).submoduleOf
          (LinearMap.ker (Coinvariants.map _ _ ((μ.lTensor ρP).lTensor ρV)))) ≃ₗ[R]
      Coinvariants (ρV.tprod (ρP.tprod (subquotientRep δ μ))) := by
  let i1 := (kerSubrepIncl μ).lTensor ρP
  let π2 := (subquotientProj δ μ).lTensor ρP
  let kerμ := LinearMap.ker (Coinvariants.map _ _ ((μ.lTensor ρP).lTensor ρV))
  let subQ := (LinearMap.range (Coinvariants.map _ _ ((δ.lTensor ρP).lTensor ρV))).submoduleOf kerμ
  let fwdMap := Coinvariants.map _ _ ((π2.comp h1.r).lTensor ρV)
  let invMap := Coinvariants.map _ _ ((i1.comp h2.s).lTensor ρV)
  have hcomp_δ : (π2.comp h1.r).comp (δ.lTensor ρP) = 0 := IntertwiningMap.ext <|
    LinearMap.ext fun pa => by
      change π2 (h1.r ((δ.lTensor ρP) pa)) = 0
      rw [coinvariants_δ_eq_comp_incl hcomp]
      change π2 ((h1.r.comp i1) (((rangeToKer δ μ hcomp).lTensor ρP) pa)) = 0
      rw [h1.r_comp_i, IntertwiningMap.id_apply]
      exact LinearMap.congr_fun (congrArg IntertwiningMap.toLinearMap h2.π_comp_i) pa
  let fwd : (↥kerμ ⧸ subQ) →ₗ[R] Coinvariants (ρV.tprod (ρP.tprod (subquotientRep δ μ))) :=
    Submodule.liftQ subQ (fwdMap.comp kerμ.subtype) fun ⟨z, _⟩ hz => by
      rcases hz with ⟨a, ha⟩
      simp only [Submodule.coe_subtype] at ha
      simp only [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.coe_subtype]
      rw [← ha, ← LinearMap.comp_apply, Coinvariants.map_comp, ← IntertwiningMap.lTensor_comp,
        hcomp_δ]
      exact LinearMap.congr_fun (show Coinvariants.map _ _ _ = 0 from
        Coinvariants.hom_ext (TensorProduct.ext' fun _ _ => by simp)) a
  let inv : Coinvariants (ρV.tprod (ρP.tprod (subquotientRep δ μ))) →ₗ[R] (↥kerμ ⧸ subQ) :=
    subQ.mkQ.comp <| invMap.codRestrict kerμ fun w => by
      rw [LinearMap.mem_ker, ← LinearMap.comp_apply, Coinvariants.map_comp,
        ← IntertwiningMap.lTensor_comp]
      have h0 : ((μ.lTensor ρP).comp (i1.comp h2.s)).lTensor ρV = 0 :=
        IntertwiningMap.ext <| TensorProduct.ext' fun v ph => by
          have h10 : (μ.lTensor ρP) (i1 (h2.s ph)) = 0 :=
            LinearMap.congr_fun (congrArg IntertwiningMap.toLinearMap h1.π_comp_i) (h2.s ph)
          change v ⊗ₜ[R] (μ.lTensor ρP) (i1 (h2.s ph)) = 0
          rw [h10, TensorProduct.tmul_zero]
      rw [h0]
      exact LinearMap.congr_fun (show Coinvariants.map _ _ _ = 0 from
        Coinvariants.hom_ext (TensorProduct.ext' fun _ _ => by simp)) w
  refine LinearEquiv.ofLinearMap fwd inv (LinearMap.ext fun w => ?_) (LinearMap.ext fun z => ?_)
  · change fwdMap (invMap w) = w
    rw [← LinearMap.comp_apply, Coinvariants.map_comp, ← IntertwiningMap.lTensor_comp]
    have hid : (π2.comp h1.r).comp (i1.comp h2.s) = IntertwiningMap.id _ :=
      IntertwiningMap.ext <| LinearMap.ext fun ph => by
        change π2 ((h1.r.comp i1) (h2.s ph)) = ph
        rw [h1.r_comp_i, IntertwiningMap.id_apply]
        exact LinearMap.congr_fun (congrArg IntertwiningMap.toLinearMap h2.π_comp_s) ph
    rw [hid, IntertwiningMap.lTensor_id, Coinvariants.map_id, LinearMap.id_apply]
  · refine Submodule.Quotient.induction_on _ z fun ⟨x, hx⟩ => ?_
    simp only [LinearMap.comp_apply, LinearMap.id_apply, fwd, inv, Submodule.liftQ_apply,
      Submodule.mkQ_apply, Submodule.coe_subtype]
    rw [Submodule.Quotient.eq]
    have hsplit : IntertwiningMap.id (ρP.tprod ρB) =
        (i1.comp h2.s).comp (π2.comp h1.r) +
          (δ.lTensor ρP).comp (h2.r.comp h1.r) + h1.s.comp (μ.lTensor ρP) := by
      refine IntertwiningMap.ext <| LinearMap.ext fun pb => ?_
      have h1pb := LinearMap.congr_fun
        (congrArg IntertwiningMap.toLinearMap h1.i_comp_r_add_s_comp_π) pb
      have h2pb := LinearMap.congr_fun
        (congrArg IntertwiningMap.toLinearMap h2.i_comp_r_add_s_comp_π) (h1.r pb)
      have hδpb : (δ.lTensor ρP) (h2.r (h1.r pb)) = i1 (((rangeToKer δ μ hcomp).lTensor ρP)
          (h2.r (h1.r pb))) := LinearMap.congr_fun
        (congrArg IntertwiningMap.toLinearMap (coinvariants_δ_eq_comp_incl hcomp)) _
      change i1 (h1.r pb) + h1.s ((μ.lTensor ρP) pb) = pb at h1pb
      change ((rangeToKer δ μ hcomp).lTensor ρP) (h2.r (h1.r pb)) + h2.s (π2 (h1.r pb)) =
        h1.r pb at h2pb
      change pb = (i1 (h2.s (π2 (h1.r pb))) + (δ.lTensor ρP) (h2.r (h1.r pb))) +
        h1.s ((μ.lTensor ρP) pb)
      calc pb = i1 (h1.r pb) + h1.s ((μ.lTensor ρP) pb) := h1pb.symm
        _ = i1 (((rangeToKer δ μ hcomp).lTensor ρP) (h2.r (h1.r pb)) + h2.s (π2 (h1.r pb))) +
            h1.s ((μ.lTensor ρP) pb) := by rw [h2pb]
        _ = (i1 (h2.s (π2 (h1.r pb))) + (δ.lTensor ρP) (h2.r (h1.r pb))) +
            h1.s ((μ.lTensor ρP) pb) := by rw [map_add, add_comm (i1 _), hδpb]
    have hμx : Coinvariants.map _ _ ((μ.lTensor ρP).lTensor ρV) x = 0 := LinearMap.mem_ker.mp hx
    have h0 : Coinvariants.map _ _ ((h1.s.comp (μ.lTensor ρP)).lTensor ρV) x = 0 := by
      rw [IntertwiningMap.lTensor_comp, ← Coinvariants.map_comp, LinearMap.comp_apply, hμx,
        map_zero]
    have hsum : x = invMap (fwdMap x) +
        Coinvariants.map _ _ ((δ.lTensor ρP).lTensor ρV)
          (Coinvariants.map _ _ ((h2.r.comp h1.r).lTensor ρV) x) := by
      have hid_x : Coinvariants.map _ _ ((IntertwiningMap.id (ρP.tprod ρB)).lTensor ρV) x = x := by
        rw [IntertwiningMap.lTensor_id, Coinvariants.map_id, LinearMap.id_apply]
      have hlinMap : Coinvariants.map _ _ ((IntertwiningMap.id (ρP.tprod ρB)).lTensor ρV) =
          invMap ∘ₗ fwdMap +
            Coinvariants.map _ _ ((δ.lTensor ρP).lTensor ρV) ∘ₗ
              Coinvariants.map _ _ ((h2.r.comp h1.r).lTensor ρV) +
            Coinvariants.map _ _ ((h1.s.comp (μ.lTensor ρP)).lTensor ρV) := by
        rw [hsplit]
        exact Coinvariants.hom_ext <| TensorProduct.ext' fun v pb => by
          simp [invMap, fwdMap]; rfl
      have hlin := LinearMap.congr_fun hlinMap x
      simp only [hid_x, LinearMap.add_apply, LinearMap.comp_apply, h0, add_zero] at hlin
      exact hlin
    refine ⟨-(Coinvariants.map _ _ ((h2.r.comp h1.r).lTensor ρV) x), ?_⟩
    change Coinvariants.map _ _ ((δ.lTensor ρP).lTensor ρV) _ = invMap (fwdMap x) - x
    rw [map_neg]
    generalize invMap (fwdMap x) = y at hsum ⊢
    generalize Coinvariants.map _ _ ((δ.lTensor ρP).lTensor ρV)
      (Coinvariants.map _ _ ((h2.r.comp h1.r).lTensor ρV) x) = w at hsum ⊢
    rw [hsum]
    abel

/-- Functoriality of `coinvariantsTprodHomologyEquiv` in an arbitrary intertwining map
`T : IntertwiningMap ρV ρV'`. -/
theorem coinvariantsTprodHomologyEquiv_natural {V V' : Type*} [AddCommGroup V] [Module R V]
    [AddCommGroup V'] [Module R V'] {ρV : Representation R G V} {ρV' : Representation R G V'}
    (T : IntertwiningMap ρV ρV') :
    (coinvariantsTprodHomologyEquiv hcomp h1 h2 ρV').toLinearMap ∘ₗ
        Submodule.subquotientMapOfKerRange
          (ψ := Coinvariants.map _ _ (T.rTensor (ρP.tprod ρC)))
          (φ := Coinvariants.map _ _ (T.rTensor (ρP.tprod ρA)))
          (Coinvariants.map _ _ (T.rTensor (ρP.tprod ρB)))
          (by
            rw [Coinvariants.map_comp, Coinvariants.map_comp]
            exact congrArg (Coinvariants.map _ _)
              (IntertwiningMap.ext <| TensorProduct.ext' fun _ _ => rfl))
          (by
            rw [Coinvariants.map_comp, Coinvariants.map_comp]
            exact congrArg (Coinvariants.map _ _)
              (IntertwiningMap.ext <| TensorProduct.ext' fun _ _ => rfl)) =
      Coinvariants.map _ _ (T.rTensor (ρP.tprod (subquotientRep δ μ))) ∘ₗ
        (coinvariantsTprodHomologyEquiv hcomp h1 h2 ρV).toLinearMap :=
  LinearMap.ext fun z => Submodule.Quotient.induction_on _ z fun ⟨x, _⟩ => by
    change Coinvariants.map _ _ (((subquotientProj δ μ).lTensor ρP |>.comp h1.r).lTensor ρV')
        (Coinvariants.map _ _ (T.rTensor (ρP.tprod ρB)) x) =
      Coinvariants.map _ _ (T.rTensor (ρP.tprod (subquotientRep δ μ)))
        (Coinvariants.map _ _ (((subquotientProj δ μ).lTensor ρP |>.comp h1.r).lTensor ρV) x)
    rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, Coinvariants.map_comp,
      Coinvariants.map_comp]
    exact congrArg (fun f => Coinvariants.map _ _ f x)
      (IntertwiningMap.ext <| TensorProduct.ext' fun _ _ => rfl)

end CoinvariantsHomology

end ThreeTerm

end SplitExactHomology

/-! ### Section 2: Character-Free Permutation Complex on Arbitrary `[Fintype ι] [Nonempty ι]` -/

section PermComplex

variable (R ι : Type*) [CommRing R]

/-- Permutation representation of `Equiv.Perm ι` on `ι → R` by `(σ • f) i = f (σ⁻¹ i)`. -/
def permRep : Representation R (Equiv.Perm ι) (ι → R) where
  toFun σ :=
    { toFun := fun f i => f (σ⁻¹ i)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  map_one' := LinearMap.ext fun _ => funext fun _ => rfl
  map_mul' _ _ := LinearMap.ext fun _ => funext fun _ => rfl

/-- Constant-function diagonal intertwiner `trivial R → permRep R ι`. -/
def permEta : IntertwiningMap (trivial R (Equiv.Perm ι) R) (permRep R ι) where
  toLinearMap :=
    { toFun := fun c _ => c
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  isIntertwining' _ := LinearMap.ext fun _ => funext fun _ => rfl

/-- Augmentation intertwiner `permRep R ι → trivial R` summing all coordinates. -/
def permEps [Fintype ι] : IntertwiningMap (permRep R ι) (trivial R (Equiv.Perm ι) R) where
  toLinearMap :=
    { toFun := fun f => ∑ i : ι, f i
      map_add' := fun _ _ => Finset.sum_add_distrib
      map_smul' := fun c f => by simp [Finset.mul_sum] }
  isIntertwining' σ := LinearMap.ext fun f => by
    simpa [permRep] using Equiv.sum_comp σ⁻¹ f

theorem permEta_injective [Nonempty ι] : Function.Injective (permEta R ι) :=
  fun _ _ h => congrFun h (Classical.arbitrary ι)

theorem permEps_surjective [Fintype ι] [Nonempty ι] : Function.Surjective (permEps R ι) := by
  classical
  intro c
  refine ⟨Pi.single (Classical.arbitrary ι) c, ?_⟩
  simp [permEps]

theorem permEps_comp_permEta [Fintype ι] (hcard : (Fintype.card ι : R) = 0) :
    (permEps R ι).comp (permEta R ι) = 0 :=
  IntertwiningMap.ext <| LinearMap.ext fun c => by simp [permEps, permEta, hcard]

/-- Underlying subquotient module `ker (permEps R ι) ⧸ range (permEta R ι)`. -/
abbrev permHomology [Fintype ι] : Type _ :=
  ↥(LinearMap.ker (permEps R ι).toLinearMap) ⧸
    (LinearMap.range (permEta R ι).toLinearMap).submoduleOf
      (LinearMap.ker (permEps R ι).toLinearMap)

/-- Untwisted homology representation `ker (permEps) ⧸ range (permEta)`. -/
def permHomologyRep [Fintype ι] :
    Representation R (Equiv.Perm ι) (permHomology R ι) :=
  subquotientRep (permEta R ι) (permEps R ι)

/-- Explicit `R`-linear projection `(ι → R) →ₗ[R] ker (permEps R ι)` at a basepoint `i₀ : ι`. -/
noncomputable def permKerRetract [Fintype ι] [DecidableEq ι] (i₀ : ι) :
    (ι → R) →ₗ[R] ↥(LinearMap.ker (permEps R ι).toLinearMap) :=
  (LinearMap.id - (LinearMap.single R (fun _ : ι => R) i₀).comp
    (permEps R ι).toLinearMap).codRestrict _ fun f => by simp [permEps]

/-- Explicit `R`-linear retraction of `ker (permEps R ι)` from `ι → R`, proving projectivity. -/
theorem permKer_projective [Fintype ι] [Nonempty ι] :
    Module.Projective R ↥(LinearMap.ker (permEps R ι).toLinearMap) := by
  classical
  exact Module.Projective.of_split (LinearMap.ker (permEps R ι).toLinearMap).subtype
    (permKerRetract R ι (Classical.arbitrary ι)) <|
    LinearMap.ext fun ⟨f, hf⟩ => Subtype.ext <| by
      change f - Pi.single (Classical.arbitrary ι) ((permEps R ι).toLinearMap f) = f
      simp [LinearMap.mem_ker.mp hf]

/-- Explicit `R`-linear retract of `permHomology R ι` into `R[ι]` (independent of any twist). -/
noncomputable def permHomologyRep_retract_trivial [Fintype ι] [Nonempty ι]
    (hcard : (Fintype.card ι : R) = 0) :
    Retract (trivial R (Equiv.Perm ι) (permHomology R ι))
      (trivial R (Equiv.Perm ι) (MonoidAlgebra R ι)) := by
  classical
  let i₀ := Classical.arbitrary ι
  let subQ := (LinearMap.range (permEta R ι).toLinearMap).submoduleOf
    (LinearMap.ker (permEps R ι).toLinearMap)
  let secFun : permHomology R ι →ₗ[R] (ι → R) :=
    Submodule.liftQ subQ
      ((LinearMap.id - (permEta R ι).toLinearMap.comp (LinearMap.proj i₀)).comp
        (LinearMap.ker (permEps R ι).toLinearMap).subtype)
      fun ⟨f, _⟩ hf => by
        rcases hf with ⟨c, hc⟩
        simp only [Submodule.coe_subtype] at hc
        rw [LinearMap.mem_ker]
        ext j
        have hfj := congrFun hc j
        have hfi₀ := congrFun hc i₀
        change c = f j at hfj
        change c = f i₀ at hfi₀
        change f j - f i₀ = 0
        rw [← hfj, ← hfi₀, sub_self]
  let retFun : (ι → R) →ₗ[R] permHomology R ι := subQ.mkQ.comp (permKerRetract R ι i₀)
  have hret : retFun.comp secFun = LinearMap.id :=
    LinearMap.ext fun z => Submodule.Quotient.induction_on _ z fun ⟨f, hf⟩ => by
      simp only [LinearMap.comp_apply, LinearMap.id_apply, secFun, retFun, Submodule.liftQ_apply,
        Submodule.mkQ_apply, Submodule.coe_subtype]
      rw [Submodule.Quotient.eq]
      have hsum : (permEps R ι).toLinearMap (f - permEta R ι (f i₀)) = 0 := by
        rw [map_sub, LinearMap.mem_ker.mp hf, zero_sub, neg_eq_zero]
        exact LinearMap.congr_fun (congrArg IntertwiningMap.toLinearMap
          (permEps_comp_permEta R ι hcard)) (f i₀)
      refine ⟨-(f i₀), ?_⟩
      ext j
      change -f i₀ = (f - permEta R ι (f i₀) -
        (Pi.single i₀ ((permEps R ι).toLinearMap (f - permEta R ι (f i₀))) : ι → R)) j - f j
      rw [hsum, Pi.single_zero, sub_zero]
      change -f i₀ = f j - f i₀ - f j
      abel
  let eFin : (ι → R) ≃ₗ[R] MonoidAlgebra R ι :=
    (Finsupp.linearEquivFunOnFinite R R ι).symm.trans (MonoidAlgebra.coeffLinearEquiv R).symm
  exact
    { sectionMap := ⟨eFin.toLinearMap.comp secFun, fun _ => rfl⟩
      retractMap := ⟨retFun.comp eFin.symm.toLinearMap, fun _ => rfl⟩
      retract_comp_section := IntertwiningMap.ext <| LinearMap.ext fun z => by
        change retFun (eFin.symm (eFin (secFun z))) = z
        rw [LinearEquiv.symm_apply_apply, ← LinearMap.comp_apply, hret, LinearMap.id_apply] }

theorem permHomology_projective [Fintype ι] [Nonempty ι] (hcard : (Fintype.card ι : R) = 0) :
    Module.Projective R (permHomology R ι) :=
  let h := permHomologyRep_retract_trivial R ι hcard
  Module.Projective.of_split h.sectionMap.toLinearMap h.retractMap.toLinearMap
    (congrArg IntertwiningMap.toLinearMap h.retract_comp_section)

end PermComplex

end Representation
