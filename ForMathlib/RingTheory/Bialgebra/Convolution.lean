/-
Copyright (c) 2026 Spin-Jordan Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.RingTheory.Bialgebra.Convolution
import Mathlib.RingTheory.Bialgebra.Quotient
import Mathlib.RingTheory.PiTensorProduct
import TauCeti.Algebra.Bialgebra.Quotient

/-!
# Bialgebra Coideal Criteria, Convolution Monoid, and Biproduct-to-Tensor Equivalences

Pure, grading-free bialgebra foundations:
* `Ideal.isCoideal_span_iff` and `Ideal.isCoideal_of_retract`: coideal criteria for spanned ideals
  and bialgebra retractions.
* `Bialgebra.Quotient.mapBialgHom` and `Bialgebra.Quotient.instIsCocomm`: quotient bialgebra
  functoriality (reusing `Bialgebra.Quotient.liftBialgHom`) and cocommutativity.
* `Bialgebra.counitTo`, `Bialgebra.convAlgHom`, and `Bialgebra.convProd`: convolution monoid of
  algebra homomorphisms built on Mathlib's `WithConv`.
* `Bialgebra.tensorEquiv` and `Bialgebra.piTensorEquiv`: universal biproduct-to-tensor algebra
  equivalences (with `piTensorEquiv` requiring no `[DecidableEq ι]`).
-/

open scoped TensorProduct

section CoidealCriteria

variable {R A B : Type*} [CommRing R] [Ring A] [Bialgebra R A]

/-- An ideal `I = Ideal.span S` in an `R`-bialgebra (with `I.IsTwoSided`) is a coideal iff
`counit` and `(mkₐ ⊗ mkₐ) ∘ comul` vanish on the generators `S`. -/
theorem Ideal.isCoideal_span_iff (S : Set A) [(Ideal.span S).IsTwoSided] :
    ((Ideal.span S).restrictScalars R).IsCoideal ↔
      (∀ s ∈ S, Coalgebra.counit (R := R) s = 0) ∧
        (∀ s ∈ S, Algebra.TensorProduct.map (Ideal.Quotient.mkₐ R (Ideal.span S))
          (Ideal.Quotient.mkₐ R (Ideal.span S)) (Coalgebra.comul (R := R) s) = 0) := by
  let I := Ideal.span S
  have hmk : ∀ z : A ⊗[R] A,
      TensorProduct.map (I.restrictScalars R).mkQ (I.restrictScalars R).mkQ z =
        Algebra.TensorProduct.map (Ideal.Quotient.mkₐ R I) (Ideal.Quotient.mkₐ R I) z :=
    fun z => TensorProduct.inductionOn z (fun _ _ => rfl) (fun _ _ h₁ h₂ => by
      rw [map_add, map_add, h₁, h₂]; rfl)
  constructor
  · intro h
    refine ⟨fun s hs => h.counit_eq_zero (Ideal.subset_span hs), fun s hs => ?_⟩
    rw [← hmk]
    exact h.map_mkQ_comul_eq_zero (Ideal.subset_span hs)
  · rintro ⟨hε, hΔ⟩
    rw [Submodule.isCoideal_iff]
    refine ⟨?_, ?_⟩
    · intro x hx
      have hle : I ≤ RingHom.ker (Bialgebra.counitAlgHom R A).toRingHom :=
        Ideal.span_le.mpr fun s hs => hε s hs
      exact hle hx
    · intro x hx
      let Φ : A →ₐ[R] (A ⧸ I) ⊗[R] (A ⧸ I) :=
        (Algebra.TensorProduct.map (Ideal.Quotient.mkₐ R I) (Ideal.Quotient.mkₐ R I)).comp
          (Bialgebra.comulAlgHom R A)
      have hle : I ≤ RingHom.ker Φ.toRingHom := Ideal.span_le.mpr fun s hs => hΔ s hs
      rw [hmk]
      exact hle hx

/-- If `(s, r)` is a bialgebra retraction (`r ∘ s = id`) sending `I` into a coideal `J` and `J`
into `I`, then `I` is a coideal. -/
theorem Ideal.isCoideal_of_retract [Ring B] [Bialgebra R B]
    (s : A →ₐc[R] B) (r : B →ₐc[R] A) (hrs : r.comp s = BialgHom.id R A)
    (I : Ideal A) (J : Ideal B) [(J.restrictScalars R).IsCoideal]
    (hs : I ≤ J.comap s.toAlgHom.toRingHom) (hr : J ≤ I.comap r.toAlgHom.toRingHom) :
    (I.restrictScalars R).IsCoideal := by
  rw [Submodule.isCoideal_iff]
  refine ⟨fun a ha => ?_, fun a ha => ?_⟩
  · rw [← CoalgHomClass.counit_comp_apply s a]
    exact Submodule.IsCoideal.counit_eq_zero (I := J.restrictScalars R) (hs ha)
  · let rbar : (B ⧸ J.restrictScalars R) →ₗ[R] (A ⧸ I.restrictScalars R) :=
      (J.restrictScalars R).liftQ ((I.restrictScalars R).mkQ ∘ₗ r.toAlgHom.toLinearMap)
        fun b hb => LinearMap.mem_ker.mpr ((Submodule.Quotient.mk_eq_zero _).mpr (hr hb))
    have hcomp : rbar ∘ₗ (J.restrictScalars R).mkQ ∘ₗ s.toAlgHom.toLinearMap =
        (I.restrictScalars R).mkQ := LinearMap.ext fun x => by
      have hrx : r (s x) = x := DFunLike.congr_fun hrs x
      change (I.restrictScalars R).mkQ (r (s x)) = (I.restrictScalars R).mkQ x
      rw [hrx]
    have hmap : TensorProduct.map (I.restrictScalars R).mkQ (I.restrictScalars R).mkQ =
        TensorProduct.map rbar rbar ∘ₗ
          TensorProduct.map (J.restrictScalars R).mkQ (J.restrictScalars R).mkQ ∘ₗ
          TensorProduct.map s.toAlgHom.toLinearMap s.toAlgHom.toLinearMap := by
      rw [← TensorProduct.map_comp, ← TensorProduct.map_comp, hcomp]
    rw [hmap, LinearMap.comp_apply, LinearMap.comp_apply]
    have hcomul : TensorProduct.map s.toAlgHom.toLinearMap s.toAlgHom.toLinearMap
        (Coalgebra.comul (R := R) a) = Coalgebra.comul (R := R) (s a) :=
      CoalgHomClass.map_comp_comul_apply s a
    have hsa : s a ∈ J.restrictScalars R := hs ha
    rw [hcomul, Submodule.IsCoideal.map_mkQ_comul_eq_zero hsa, map_zero]

end CoidealCriteria

namespace Bialgebra

section QuotientOps

variable {R A B : Type*} [CommRing R] [Ring A] [Bialgebra R A]

section MapBialgHom
variable [Ring B] [Bialgebra R B]
  (I : Ideal A) [I.IsTwoSided] [(I.restrictScalars R).IsCoideal]
  (J : Ideal B) [J.IsTwoSided] [(J.restrictScalars R).IsCoideal]
  (f : A →ₐc[R] B) (hIJ : I ≤ J.comap f.toAlgHom.toRingHom)

/-- Functoriality of quotient bialgebras, built via `Bialgebra.Quotient.liftBialgHom`. -/
noncomputable def Quotient.mapBialgHom : A ⧸ I →ₐc[R] B ⧸ J :=
  Bialgebra.Quotient.liftBialgHom I ((Bialgebra.Quotient.mkBialgHom J).comp f) fun _ ha =>
    Ideal.Quotient.eq_zero_iff_mem.mpr (hIJ ha)

@[simp]
theorem Quotient.mapBialgHom_mk (a : A) :
    Quotient.mapBialgHom I J f hIJ (Ideal.Quotient.mk I a) = Ideal.Quotient.mk J (f a) :=
  Bialgebra.Quotient.liftBialgHom_mk I _ _ a

end MapBialgHom

/-- Any bialgebra quotient of a cocommutative bialgebra is cocommutative. -/
instance Quotient.instIsCocomm [Coalgebra.IsCocomm R A] (I : Ideal A) [I.IsTwoSided]
    [(I.restrictScalars R).IsCoideal] : Coalgebra.IsCocomm R (A ⧸ I) where
  comm_comp_comul := LinearMap.ext fun x => Submodule.Quotient.induction_on _ x fun a => by
    change (_root_.TensorProduct.comm R (A ⧸ I) (A ⧸ I))
        (Coalgebra.comul (R := R) (Ideal.Quotient.mk I a)) =
      Coalgebra.comul (R := R) (Ideal.Quotient.mk I a)
    rw [Bialgebra.Quotient.comul_mk]
    have hcomm : (_root_.TensorProduct.comm R (A ⧸ I) (A ⧸ I)).toLinearMap ∘ₗ
        _root_.TensorProduct.map (Ideal.Quotient.mkₐ R I).toLinearMap
          (Ideal.Quotient.mkₐ R I).toLinearMap =
        _root_.TensorProduct.map (Ideal.Quotient.mkₐ R I).toLinearMap
          (Ideal.Quotient.mkₐ R I).toLinearMap ∘ₗ (_root_.TensorProduct.comm R A A).toLinearMap :=
      _root_.TensorProduct.ext' fun _ _ => rfl
    change ((_root_.TensorProduct.comm R (A ⧸ I) (A ⧸ I)).toLinearMap ∘ₗ
      _root_.TensorProduct.map (Ideal.Quotient.mkₐ R I).toLinearMap
        (Ideal.Quotient.mkₐ R I).toLinearMap) (Coalgebra.comul (R := R) a) = _
    rw [hcomm, LinearMap.comp_apply]
    exact congrArg _ (LinearMap.congr_fun (Coalgebra.IsCocomm.comm_comp_comul (R := R) (A := A)) a)

end QuotientOps

section Convolution

variable {R A A' B C : Type*} [CommSemiring R] [Semiring A] [Bialgebra R A]

/-- The convolution identity `A →ₐ[R] B`, factoring through the counit of `A`. -/
def counitTo (R A B : Type*) [CommSemiring R] [Semiring A] [Bialgebra R A]
    [Semiring B] [Algebra R B] : A →ₐ[R] B :=
  (Algebra.ofId R B).comp (Bialgebra.counitAlgHom R A)

@[simp]
theorem counitTo_apply [Semiring B] [Algebra R B] (a : A) :
    counitTo R A B a = algebraMap R B (Coalgebra.counit (R := R) a) := rfl

@[simp]
theorem comp_counitTo [Semiring B] [Algebra R B] [Semiring C] [Algebra R C] (g : B →ₐ[R] C) :
    g.comp (counitTo R A B) = counitTo R A C :=
  AlgHom.ext fun a => by simp

@[simp]
theorem counitTo_comp_bialgHom [Semiring A'] [Bialgebra R A'] [Semiring B] [Algebra R B]
    (f : A' →ₐc[R] A) : (counitTo R A B).comp f.toAlgHom = counitTo R A' B :=
  AlgHom.ext fun a => by simp [counitTo_apply]

@[simp]
theorem toConv_counitTo [CommSemiring B] [Algebra R B] :
    WithConv.toConv (counitTo R A B) = (1 : WithConv (A →ₐ[R] B)) :=
  (AlgHom.convOne_def (R := R) (A := B) (C := A)).symm

/-- Convolution product of two algebra homomorphisms `A →ₐ[R] B` into a commutative `R`-algebra. -/
noncomputable def convAlgHom [CommSemiring B] [Algebra R B] (F G : A →ₐ[R] B) : A →ₐ[R] B :=
  (WithConv.toConv F * WithConv.toConv G).ofConv

theorem convAlgHom_def [CommSemiring B] [Algebra R B] (F G : A →ₐ[R] B) :
    convAlgHom F G = (Algebra.TensorProduct.lmul' R).comp
      ((Algebra.TensorProduct.map F G).comp (Bialgebra.comulAlgHom R A)) := by
  simp [convAlgHom, AlgHom.convMul_def]

theorem convAlgHom_toLinearMap [CommSemiring B] [Algebra R B] (F G : A →ₐ[R] B) :
    (convAlgHom F G).toLinearMap =
      LinearMap.mul' R B ∘ₗ _root_.TensorProduct.map F.toLinearMap G.toLinearMap ∘ₗ
        Coalgebra.comul := by
  rw [convAlgHom_def]; rfl

theorem convAlgHom_of_isPrimitive [CommSemiring B] [Algebra R B] (F G : A →ₐ[R] B)
    {x : A} (hx : Coalgebra.comul (R := R) x = x ⊗ₜ[R] 1 + 1 ⊗ₜ[R] x) :
    convAlgHom F G x = F x + G x := by
  rw [convAlgHom_def]
  change (Algebra.TensorProduct.lmul' R) ((Algebra.TensorProduct.map F G)
    (Coalgebra.comul (R := R) x)) = F x + G x
  rw [hx, map_add, Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul,
    map_add, Algebra.TensorProduct.lmul'_apply_tmul, Algebra.TensorProduct.lmul'_apply_tmul,
    map_one, map_one, mul_one, one_mul]

@[simp]
theorem convAlgHom_counitTo_left [CommSemiring B] [Algebra R B] (F : A →ₐ[R] B) :
    convAlgHom (counitTo R A B) F = F := by
  simp [convAlgHom]

@[simp]
theorem convAlgHom_counitTo_right [CommSemiring B] [Algebra R B] (F : A →ₐ[R] B) :
    convAlgHom F (counitTo R A B) = F := by
  simp [convAlgHom]

theorem convAlgHom_assoc [CommSemiring B] [Algebra R B] (F G H : A →ₐ[R] B) :
    convAlgHom (convAlgHom F G) H = convAlgHom F (convAlgHom G H) := by
  simp [convAlgHom, mul_assoc]

theorem convAlgHom_comm [Coalgebra.IsCocomm R A] [CommSemiring B] [Algebra R B]
    (F G : A →ₐ[R] B) : convAlgHom F G = convAlgHom G F := by
  simp [convAlgHom, mul_comm]

theorem comp_convAlgHom [CommSemiring B] [Algebra R B] [CommSemiring C] [Algebra R C]
    (h : B →ₐ[R] C) (F G : A →ₐ[R] B) :
    h.comp (convAlgHom F G) = convAlgHom (h.comp F) (h.comp G) :=
  AlgHom.comp_convMul_distrib h (WithConv.toConv F) (WithConv.toConv G)

/-- Pre-composition of convolution with any bialgebra homomorphism (general `[Semiring A']`). -/
theorem convAlgHom_comp_bialgHom [Semiring A'] [Bialgebra R A'] [CommSemiring B] [Algebra R B]
    (F G : A →ₐ[R] B) (h : A' →ₐc[R] A) :
    (convAlgHom F G).comp h.toAlgHom = convAlgHom (F.comp h.toAlgHom) (G.comp h.toAlgHom) := by
  refine AlgHom.ext fun x => ?_
  change (LinearMap.mul' R B ∘ₗ _root_.TensorProduct.map F.toLinearMap G.toLinearMap)
    (Coalgebra.comul (R := R) (h x)) =
    (LinearMap.mul' R B ∘ₗ _root_.TensorProduct.map (F.comp h.toAlgHom).toLinearMap
      (G.comp h.toAlgHom).toLinearMap) (Coalgebra.comul (R := R) x)
  have hcomul : Coalgebra.comul (R := R) (h x) =
      _root_.TensorProduct.map h.toAlgHom.toLinearMap h.toAlgHom.toLinearMap
        (Coalgebra.comul (R := R) x) := (CoalgHomClass.map_comp_comul_apply h x).symm
  rw [hcomul, LinearMap.comp_apply, LinearMap.comp_apply,
    ← LinearMap.comp_apply (f := _root_.TensorProduct.map F.toLinearMap G.toLinearMap),
    ← _root_.TensorProduct.map_comp]
  rfl

section ConvProd

variable [Coalgebra.IsCocomm R A] [CommSemiring B] [Algebra R B]

/-- Iterated finite convolution product over a `Finset ι` (requiring no `[DecidableEq ι]`). -/
noncomputable def convProd {ι : Type*} (s : Finset ι) (F : ι → A →ₐ[R] B) : A →ₐ[R] B :=
  (∏ i ∈ s, WithConv.toConv (F i)).ofConv

@[simp]
theorem convProd_empty {ι : Type*} (F : ι → A →ₐ[R] B) :
    convProd (∅ : Finset ι) F = counitTo R A B := by
  simp [convProd, ← toConv_counitTo]

@[simp]
theorem convProd_singleton {ι : Type*} (i : ι) (F : ι → A →ₐ[R] B) :
    convProd ({i} : Finset ι) F = F i := by
  simp [convProd]

theorem convProd_insert {ι : Type*} [DecidableEq ι] {i : ι} {s : Finset ι} (hi : i ∉ s)
    (F : ι → A →ₐ[R] B) : convProd (insert i s) F = convAlgHom (F i) (convProd s F) := by
  simp [convProd, convAlgHom, Finset.prod_insert hi]

theorem convProd_of_isPrimitive {ι : Type*} (s : Finset ι) (F : ι → A →ₐ[R] B)
    {x : A} (hx : Coalgebra.comul (R := R) x = x ⊗ₜ[R] 1 + 1 ⊗ₜ[R] x)
    (hε : Coalgebra.counit (R := R) x = 0) :
    convProd s F x = ∑ i ∈ s, F i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hε]
  | insert i s hi ih =>
    rw [convProd_insert hi, convAlgHom_of_isPrimitive _ _ hx, Finset.sum_insert hi, ih]

theorem comp_convProd {ι : Type*} [CommSemiring C] [Algebra R C]
    (h : B →ₐ[R] C) (s : Finset ι) (F : ι → A →ₐ[R] B) :
    h.comp (convProd s F) = convProd s (fun i => h.comp (F i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [convProd_insert hi, convProd_insert hi, comp_convAlgHom, ih]

theorem convProd_comp_bialgHom {ι : Type*} [Semiring A'] [Bialgebra R A']
    [Coalgebra.IsCocomm R A'] (s : Finset ι) (F : ι → A →ₐ[R] B) (h : A' →ₐc[R] A) :
    (convProd s F).comp h.toAlgHom = convProd s (fun i => (F i).comp h.toAlgHom) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [convProd_insert hi, convProd_insert hi, convAlgHom_comp_bialgHom, ih]

theorem convProd_eq_single {ι : Type*} (s : Finset ι) (F : ι → A →ₐ[R] B) (k : ι) (hk : k ∈ s)
    (h : ∀ i ∈ s, i ≠ k → F i = counitTo R A B) : convProd s F = F k := by
  unfold convProd
  rw [Finset.prod_eq_single k (fun i hi hik => by rw [h i hi hik, toConv_counitTo])
    (fun hk' => absurd hk hk')]

end ConvProd

section PrimitiveGenerators

variable {M : Type*} [AddCommMonoid M] [Module R M] (ι : M →ₗ[R] A)

theorem eq_counitTo_of_apply_eq_zero [Semiring B] [Algebra R B]
    (hext : ∀ {F G : A →ₐ[R] B}, F.toLinearMap.comp ι = G.toLinearMap.comp ι → F = G)
    (hε : ∀ v, Coalgebra.counit (R := R) (ι v) = 0) {F : A →ₐ[R] B}
    (hF : ∀ v, F (ι v) = 0) : F = counitTo R A B :=
  hext (LinearMap.ext fun v => by simp [hF v, hε v])

section CommTarget

variable [CommSemiring B] [Algebra R B]
  (hext : ∀ {F G : A →ₐ[R] B}, F.toLinearMap.comp ι = G.toLinearMap.comp ι → F = G)
  (hΔ : ∀ v, Coalgebra.comul (R := R) (ι v) = ι v ⊗ₜ[R] 1 + 1 ⊗ₜ[R] ι v)

include hext hΔ in
theorem eq_convAlgHom_of_apply_eq_add {F G H : A →ₐ[R] B}
    (hH : ∀ v, H (ι v) = F (ι v) + G (ι v)) : H = convAlgHom F G :=
  hext (LinearMap.ext fun v => by simp [convAlgHom_of_isPrimitive F G (hΔ v), hH v])

include hext hΔ in
theorem eq_convProd_of_apply_eq_sum [Coalgebra.IsCocomm R A] {κ : Type*}
    (hε : ∀ v, Coalgebra.counit (R := R) (ι v) = 0)
    (s : Finset κ) (F : κ → A →ₐ[R] B) {H : A →ₐ[R] B}
    (hH : ∀ v, H (ι v) = ∑ i ∈ s, F i (ι v)) : H = convProd s F :=
  hext (LinearMap.ext fun v => by simp [convProd_of_isPrimitive s F (hΔ v) (hε v), hH v])

end CommTarget

end PrimitiveGenerators

end Convolution

section UniversalSplittings

section TensorEquiv

variable {R A B C : Type*} [CommSemiring R]
  [CommSemiring A] [Bialgebra R A] [CommSemiring B] [Bialgebra R B]
  [CommSemiring C] [Bialgebra R C]
  (p₁ : C →ₐ[R] A) (p₂ : C →ₐ[R] B) (i₁ : A →ₐc[R] C) (i₂ : B →ₐc[R] C)
  (hp₁i₁ : p₁.comp i₁.toAlgHom = AlgHom.id R A)
  (hp₂i₂ : p₂.comp i₂.toAlgHom = AlgHom.id R B)
  (hp₂i₁ : p₂.comp i₁.toAlgHom = counitTo R A B)
  (hp₁i₂ : p₁.comp i₂.toAlgHom = counitTo R B A)
  (hconv : convAlgHom (i₁.toAlgHom.comp p₁) (i₂.toAlgHom.comp p₂) = AlgHom.id R C)

/-- Universal biproduct-to-tensor equivalence `C ≃ₐ[R] A ⊗[R] B` for commutative bialgebras
(requiring no cocommutativity). -/
noncomputable def tensorEquiv : C ≃ₐ[R] A ⊗[R] B :=
  let fwd : C →ₐ[R] A ⊗[R] B :=
    convAlgHom (Algebra.TensorProduct.includeLeft.comp p₁)
      ((Algebra.TensorProduct.includeRight (R := R) (A := A) (B := B)).comp p₂)
  let bwd : A ⊗[R] B →ₐ[R] C :=
    Algebra.TensorProduct.lift i₁.toAlgHom i₂.toAlgHom fun _ _ => Commute.all _ _
  have hleft : bwd.comp Algebra.TensorProduct.includeLeft = i₁.toAlgHom :=
    AlgHom.ext fun a => by simp [bwd]
  have hright : bwd.comp Algebra.TensorProduct.includeRight = i₂.toAlgHom :=
    AlgHom.ext fun b => by simp [bwd]
  AlgEquiv.ofAlgHom fwd bwd
    (Algebra.TensorProduct.ext
      (by
        rw [AlgHom.comp_assoc, hleft, AlgHom.id_comp, convAlgHom_comp_bialgHom,
          AlgHom.comp_assoc, hp₁i₁, AlgHom.comp_id, AlgHom.comp_assoc, hp₂i₁,
          comp_counitTo, convAlgHom_counitTo_right])
      (by
        have hcomp : fwd.comp i₂.toAlgHom = Algebra.TensorProduct.includeRight := by
          rw [convAlgHom_comp_bialgHom, AlgHom.comp_assoc, hp₁i₂, comp_counitTo,
            AlgHom.comp_assoc, hp₂i₂, AlgHom.comp_id, convAlgHom_counitTo_left]
        refine AlgHom.ext fun b => ?_
        simpa [bwd] using AlgHom.congr_fun hcomp b))
    (by
      rw [comp_convAlgHom, ← AlgHom.comp_assoc, hleft, ← AlgHom.comp_assoc, hright, hconv])

@[simp]
theorem tensorEquiv_symm_tmul (a : A) (b : B) :
    (tensorEquiv p₁ p₂ i₁ i₂ hp₁i₁ hp₂i₂ hp₂i₁ hp₁i₂ hconv).symm (a ⊗ₜ[R] b) = i₁ a * i₂ b := by
  simp [tensorEquiv]

@[simp]
theorem tensorEquiv_apply_i₁ (a : A) :
    tensorEquiv p₁ p₂ i₁ i₂ hp₁i₁ hp₂i₂ hp₂i₁ hp₁i₂ hconv (i₁ a) = a ⊗ₜ[R] 1 :=
  (tensorEquiv p₁ p₂ i₁ i₂ hp₁i₁ hp₂i₂ hp₂i₁ hp₁i₂ hconv).symm.injective (by simp)

@[simp]
theorem tensorEquiv_apply_i₂ (b : B) :
    tensorEquiv p₁ p₂ i₁ i₂ hp₁i₁ hp₂i₂ hp₂i₁ hp₁i₂ hconv (i₂ b) = 1 ⊗ₜ[R] b :=
  (tensorEquiv p₁ p₂ i₁ i₂ hp₁i₁ hp₂i₂ hp₂i₁ hp₁i₂ hconv).symm.injective (by simp)

end TensorEquiv

/-- `LinearMap.single` is independent of the choice of `DecidableEq` instance. -/
theorem single_eq_classical {R ι : Type*} [Semiring R] [DecidableEq ι] (M : ι → Type*)
    [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)] (i : ι) :
    (letI := Classical.decEq ι; LinearMap.single R M i) = LinearMap.single R M i := by
  ext v j; by_cases h : j = i
  · subst h; simp
  · simp [LinearMap.single_apply, h]

/-- Biproduct decomposition of the identity on a finite product of modules. -/
theorem sum_single_comp_proj {R ι : Type*} [Semiring R] [Fintype ι] [DecidableEq ι]
    (M : ι → Type*) [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)] :
    (∑ i : ι, (LinearMap.single R M i).comp (LinearMap.proj (R := R) (φ := M) i)) =
      LinearMap.id := by
  ext x k; simp [LinearMap.single_apply]

section PiTensorEquiv

variable {ι R C : Type*} [Fintype ι] [CommSemiring R]
  {A : ι → Type*} [∀ i, CommSemiring (A i)] [∀ i, Bialgebra R (A i)]
  [∀ i, Coalgebra.IsCocomm R (A i)]
  [CommSemiring C] [Bialgebra R C] [Coalgebra.IsCocomm R C]
  (p : ∀ i, C →ₐ[R] A i) (j : ∀ i, A i →ₐc[R] C)
  (hpj_same : ∀ i, (p i).comp (j i).toAlgHom = AlgHom.id R (A i))
  (hpj_ne : ∀ i k, i ≠ k → (p i).comp (j k).toAlgHom = counitTo R (A k) (A i))
  (hconv : convProd Finset.univ (fun i => (j i).toAlgHom.comp (p i)) = AlgHom.id R C)

/-- Universal finite biproduct-to-tensor equivalence `C ≃ₐ[R] ⨂[R] i, A i` for cocommutative
commutative bialgebras (requiring no `[DecidableEq ι]`). -/
noncomputable def piTensorEquiv : C ≃ₐ[R] ⨂[R] i, A i := by
  classical
  let fwd : C →ₐ[R] ⨂[R] i, A i :=
    convProd Finset.univ fun i => (PiTensorProduct.singleAlgHom i).comp (p i)
  let bwd : (⨂[R] i, A i) →ₐ[R] C :=
    PiTensorProduct.liftAlgHom
      ((MultilinearMap.mkPiAlgebra R ι C).compLinearMap fun i => (j i).toAlgHom.toLinearMap)
      (by simp) (fun x y => by simp [Finset.prod_mul_distrib])
  have hbwd_single : ∀ k, bwd.comp (PiTensorProduct.singleAlgHom k) = (j k).toAlgHom := fun k =>
    AlgHom.ext fun a => by
      simp only [AlgHom.comp_apply, PiTensorProduct.singleAlgHom_apply, bwd]
      change PiTensorProduct.lift _ (PiTensorProduct.tprod R (MonoidHom.mulSingle A k a)) = j k a
      rw [PiTensorProduct.lift.tprod]
      change (∏ i : ι, (j i).toAlgHom (MonoidHom.mulSingle A k a i)) = j k a
      rw [Finset.prod_eq_single k (fun i _ hik => by simp [MonoidHom.mulSingle_apply, hik])
        (by simp)]
      simp [MonoidHom.mulSingle_apply]
  refine AlgEquiv.ofAlgHom fwd bwd ?_ ?_
  · refine PiTensorProduct.algHom_ext fun k => ?_
    rw [AlgHom.comp_assoc, hbwd_single k, AlgHom.id_comp]
    change fwd.comp (j k).toAlgHom = PiTensorProduct.singleAlgHom k
    rw [convProd_comp_bialgHom]
    have hsingle := convProd_eq_single Finset.univ
      (fun i => ((PiTensorProduct.singleAlgHom i).comp (p i)).comp (j k).toAlgHom) k
      (Finset.mem_univ k) fun i _ hik => by
        rw [AlgHom.comp_assoc, hpj_ne i k hik, comp_counitTo]
    rw [hsingle, AlgHom.comp_assoc, hpj_same k, AlgHom.comp_id]
  · rw [comp_convProd]
    have heq : (fun i => bwd.comp ((PiTensorProduct.singleAlgHom i).comp (p i))) =
        fun i => (j i).toAlgHom.comp (p i) := funext fun i => by
      rw [← AlgHom.comp_assoc, hbwd_single i]
    rw [heq, hconv]

@[simp]
theorem piTensorEquiv_symm_tprod (x : ∀ i, A i) :
    (piTensorEquiv p j hpj_same hpj_ne hconv).symm (PiTensorProduct.tprod R x) =
      ∏ i : ι, j i (x i) := by
  classical
  change PiTensorProduct.lift _ (PiTensorProduct.tprod R x) = _
  rw [PiTensorProduct.lift.tprod]
  rfl

theorem piTensorEquiv_symm_tprod_congr {g : ∀ i, A i →ₐ[R] C}
    (hg : ∀ i a, j i a = g i a) (x : ∀ i, A i) :
    (piTensorEquiv p j hpj_same hpj_ne hconv).symm (PiTensorProduct.tprod R x) =
      ∏ i : ι, g i (x i) := by
  rw [piTensorEquiv_symm_tprod]
  exact Finset.prod_congr rfl fun i _ => hg i (x i)

end PiTensorEquiv

end UniversalSplittings

end Bialgebra
