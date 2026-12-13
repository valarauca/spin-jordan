/-
Copyright (c) 2026 Spin-Jordan Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ForMathlib.LinearAlgebra.ExteriorAlgebra.Comul
import ForMathlib.RingTheory.GradedAlgebra.ShearLayer

/-!
# Top-Two-Layer Analysis of the Exterior-Algebra Shear Operator

Thin instantiation of `ForMathlib.RingTheory.GradedAlgebra.ShearLayer` for `ExteriorAlgebra R M`
over any `[CommRing R]` with `GradedAlgebra.IsShearExponent R n` and `[Module.Projective R M]`.
-/

open scoped DirectSum TensorProduct
open Module Module.End GradedAlgebra

namespace ExteriorAlgebra

universe u v v' w

variable (R : Type u) [CommRing R]

section Core
variable (M : Type v) [AddCommGroup M] [Module R M]

/-- The degree-`n` exterior shear endomorphism `⋀^n(prodShear) - 1` on `⋀^n(M × M)`. -/
noncomputable def shearEnd (n : ℕ) : End R (⋀[R]^n (M × M)) :=
  exteriorPower.map n (LinearMap.prodShear R M) - 1

/-- Right exterior multiplication `(⋀^{n-1} M) ⊗ M →ₗ[R] ⋀^n M`. -/
noncomputable def wedgeRight (n : ℕ) : (⋀[R]^(n - 1) M) ⊗[R] M →ₗ[R] ⋀[R]^n M :=
  mulProj (fun i => ⋀[R]^i M) (n - 1) 1 n ∘ₗ
    TensorProduct.map LinearMap.id (exteriorPower.oneEquiv R M).symm.toLinearMap

@[simp] theorem coe_wedgeRight_tmul {n : ℕ} (hn : 1 ≤ n) (x : ⋀[R]^(n - 1) M) (v : M) :
    ((wedgeRight R M n (x ⊗ₜ[R] v) : ⋀[R]^n M) : ExteriorAlgebra R M) = x.1 * ι R v := by
  simp only [wedgeRight, LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.id_apply,
    LinearEquiv.coe_toLinearMap, coe_mulProj_of_add _ (Nat.sub_add_cancel hn), coe_oneEquiv_symm]

/-- Exterior codifferential `⋀^n M →ₗ[R] (⋀^{n-1} M) ⊗ M`. -/
noncomputable def codiff (n : ℕ) : ⋀[R]^n M →ₗ[R] (⋀[R]^(n - 1) M) ⊗[R] M :=
  TensorProduct.map LinearMap.id (exteriorPower.oneEquiv R M).toLinearMap ∘ₗ
    comulProjOf (fun i => ⋀[R]^i M) (comul R M) n (n - 1) 1

/-- Exterior-algebra layer subquotient `ker (wedgeRight) ⧸ range (codiff)`. -/
abbrev exteriorF (n : ℕ) : Type _ :=
  ↥(LinearMap.ker (wedgeRight R M n)) ⧸
    (LinearMap.range (codiff R M n)).submoduleOf (LinearMap.ker (wedgeRight R M n))

/-- Bundled `(n - 1, 1)` presentation `⋀^n M —codiff→ (⋀^{n-1} M) ⊗ M —wedgeRight→ ⋀^n M`. -/
noncomputable def subOnePresentation (n : ℕ) :
    SubOnePresentation (fun i => ⋀[R]^i M) (comul R M) n ((⋀[R]^(n - 1) M) ⊗[R] M) where
  equiv := TensorProduct.congr (.refl R _) (exteriorPower.oneEquiv R M)
  mul := wedgeRight R M n
  comul := codiff R M n
  mul_comp_equiv := TensorProduct.ext' fun _ _ => by simp [wedgeRight]
  comul_eq := rfl

/-- `shearEnd R M n` is a comultiplication-shear operator for `ExteriorAlgebra.comul`. -/
theorem isComulShear (n : ℕ) :
    IsComulShear (fun i => ⋀[R]^i M) (comul R M)
      (prodHomogeneousEquiv R M M n) (shearEnd R M n) := by
  rw [shearEnd, ← mapDeg_eq_exteriorPower_map]
  exact (isSignedPrimitivelyGenerated R M).toIsSignedComulRec.isComulShear_of_prodSplitting
    (prodSplitting R M M) (map (LinearMap.prodShear R M))
    (fun _ _ hx => map_mem_exteriorPower R _ _ hx) (prodShear_tmul R M) n

/-- Regularity of `shearEnd R M n` for every `[Module.Projective R M]` and `IsShearExponent R n`. -/
theorem isRegularComulShear [Projective R M] {n : ℕ} (h : IsShearExponent R n) :
    IsRegularComulShear (fun i => ⋀[R]^i M) (comul R M)
      (prodHomogeneousEquiv R M M n) (shearEnd R M n) (-1 : R) :=
  ⟨isComulShear R M n, isSignedPrimitivelyGenerated R M, h,
    comulProj_sub_one_one_injective R M (by have := h.two_le; omega)⟩

/-- Characteristic-`p` prime specialization of `isRegularComulShear`. -/
theorem isRegularComulShear_prime [Projective R M] (p : ℕ) [Fact p.Prime] [CharP R p] :
    IsRegularComulShear (fun i => ⋀[R]^i M) (comul R M)
      (prodHomogeneousEquiv R M M p) (shearEnd R M p) (-1 : R) :=
  isRegularComulShear R M (.of_prime R p)

theorem wedgeRight_surjective {n : ℕ} (hn : 1 ≤ n) : Function.Surjective (wedgeRight R M n) :=
  (subOnePresentation R M n).mul_surjective (exteriorPower_eq_pow_one R M) hn

theorem codiff_injective [Projective R M] {n : ℕ} (hn : 1 ≤ n) :
    Function.Injective (codiff R M n) :=
  (subOnePresentation R M n).comul_injective (comulProj_sub_one_one_injective R M hn)

section Projective
variable [Projective R M] {n : ℕ} (h : IsShearExponent R n)
include h

theorem shearEnd_pow_eq_zero : shearEnd R M n ^ n = 0 :=
  (isRegularComulShear R M h).pow_n_eq_zero

noncomputable def bottomLayerSubOneEquiv :
    BottomLayer (shearEnd R M n) (n - 1) ≃ₗ[R] (⋀[R]^n M) × (⋀[R]^n M) :=
  (isRegularComulShear R M h).bottomLayerSubOneEquiv

noncomputable def bottomLayerSubTwoEquiv :
    BottomLayer (shearEnd R M n) (n - 2) ≃ₗ[R] exteriorF R M n :=
  (isRegularComulShear R M h).bottomLayerSubTwoEquiv (subOnePresentation R M n)

theorem additiveInvariant_bottomLayer_sub_one {α : Type w} [AddCommMonoid α]
    (μ : AdditiveInvariant.{u, max u v, w} R α) :
    μ.eval (BottomLayer (shearEnd R M n) (n - 1)) = μ.eval (⋀[R]^n M) + μ.eval (⋀[R]^n M) :=
  (isRegularComulShear R M h).additiveInvariant_bottomLayer_sub_one μ

theorem length_bottomLayer_sub_one :
    length R (BottomLayer (shearEnd R M n) (n - 1)) = length R (⋀[R]^n M) + length R (⋀[R]^n M) :=
  (isRegularComulShear R M h).length_bottomLayer_sub_one

theorem additiveInvariant_bottomLayer_sub_two_add {α : Type w} [AddCommMonoid α]
    (μ : AdditiveInvariant.{u, max u v, w} R α) :
    μ.eval (BottomLayer (shearEnd R M n) (n - 2)) + μ.eval (⋀[R]^n M) + μ.eval (⋀[R]^n M) =
      μ.eval ((⋀[R]^(n - 1) M) ⊗[R] M) :=
  (isRegularComulShear R M h).additiveInvariant_bottomLayer_sub_two_add
    (subOnePresentation R M n) μ

theorem length_bottomLayer_sub_two_add :
    length R (BottomLayer (shearEnd R M n) (n - 2)) + length R (⋀[R]^n M) + length R (⋀[R]^n M) =
      length R ((⋀[R]^(n - 1) M) ⊗[R] M) :=
  (isRegularComulShear R M h).length_bottomLayer_sub_two_add (subOnePresentation R M n)

section RankNullity
variable [HasRankNullity.{max u v, u} R]

theorem rank_bottomLayer_sub_one :
    Module.rank R (BottomLayer (shearEnd R M n) (n - 1)) =
      Module.rank R (⋀[R]^n M) + Module.rank R (⋀[R]^n M) :=
  (isRegularComulShear R M h).rank_bottomLayer_sub_one

theorem finrank_bottomLayer_sub_one (hfin : Module.rank R (⋀[R]^n M) < Cardinal.aleph0) :
    finrank R (BottomLayer (shearEnd R M n) (n - 1)) =
      finrank R (⋀[R]^n M) + finrank R (⋀[R]^n M) :=
  (isRegularComulShear R M h).finrank_bottomLayer_sub_one hfin

theorem rank_bottomLayer_sub_two_add :
    Module.rank R (BottomLayer (shearEnd R M n) (n - 2)) + Module.rank R (⋀[R]^n M) +
        Module.rank R (⋀[R]^n M) = Module.rank R ((⋀[R]^(n - 1) M) ⊗[R] M) :=
  (isRegularComulShear R M h).rank_bottomLayer_sub_two_add (subOnePresentation R M n)

theorem finrank_bottomLayer_sub_two_add
    (hfin : Module.rank R ((⋀[R]^(n - 1) M) ⊗[R] M) < Cardinal.aleph0) :
    finrank R (BottomLayer (shearEnd R M n) (n - 2)) + finrank R (⋀[R]^n M) +
        finrank R (⋀[R]^n M) = finrank R ((⋀[R]^(n - 1) M) ⊗[R] M) :=
  (isRegularComulShear R M h).finrank_bottomLayer_sub_two_add (subOnePresentation R M n) hfin

theorem finrank_bottomLayer_sub_two_add_mul [StrongRankCondition R]
    [Module.Free R M] [Module.Finite R M] :
    finrank R (BottomLayer (shearEnd R M n) (n - 2)) + 2 * finrank R (⋀[R]^n M) =
      finrank R (⋀[R]^(n - 1) M) * finrank R M := by
  rw [two_mul, ← add_assoc]
  exact (isRegularComulShear R M h).finrank_bottomLayer_sub_two_add_mul (subOnePresentation R M n)

end RankNullity
end Projective
end Core

section Naturality
variable {M : Type v} {N : Type v'} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

theorem shearEnd_naturality (f : M →ₗ[R] N) (n : ℕ) :
    exteriorPower.map n (f.prodMap f) ∘ₗ shearEnd R M n =
      shearEnd R N n ∘ₗ exteriorPower.map n (f.prodMap f) :=
  LinearMap.ext fun x => Subtype.ext <| by
    simp [shearEnd, exteriorPower.coe_map, ← AlgHom.comp_apply, map_comp_map,
      LinearMap.prodMap_comp_prodShear]

theorem wedgeRight_naturality (f : M →ₗ[R] N) (n : ℕ) :
    exteriorPower.map n f ∘ₗ wedgeRight R M n =
      wedgeRight R N n ∘ₗ TensorProduct.map (exteriorPower.map (n - 1) f) f := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine TensorProduct.ext' fun x v => ?_
    simp only [LinearMap.comp_apply, TensorProduct.map_tmul]
    rw [show wedgeRight R M 0 (x ⊗ₜ[R] v) = 0 from projSub_of_mem_ne (fun i => ⋀[R]^i M)
          (SetLike.mul_mem_graded x.2 ((exteriorPower.oneEquiv R M).symm v).2) one_ne_zero,
      show wedgeRight R N 0 (exteriorPower.map 0 f x ⊗ₜ[R] f v) = 0 from
        projSub_of_mem_ne (fun i => ⋀[R]^i N)
          (SetLike.mul_mem_graded (exteriorPower.map 0 f x).2
            ((exteriorPower.oneEquiv R N).symm (f v)).2) one_ne_zero,
      map_zero]
  · exact TensorProduct.ext' fun x v => Subtype.ext <| by
      simp [exteriorPower.coe_map, coe_wedgeRight_tmul R _ hn]

theorem codiff_naturality (f : M →ₗ[R] N) (n : ℕ) :
    TensorProduct.map (exteriorPower.map (n - 1) f) f ∘ₗ codiff R M n =
      codiff R N n ∘ₗ exteriorPower.map n f := by
  have hnat := comulProjOf_naturality (fun i => ⋀[R]^i M) (fun i => ⋀[R]^i N) (comul R M)
    (comul R N) (map f).toLinearMap (isGradedComulHom_map R M f).preserves
    (isGradedComulHom_map R M f).map_comul n (n - 1) 1
  simp only [mapDeg_eq_exteriorPower_map] at hnat
  rw [codiff, codiff, ← LinearMap.comp_assoc, ← TensorProduct.map_comp, LinearMap.comp_id,
    ← exteriorPower.oneEquiv_naturality f, ← LinearMap.id_comp (exteriorPower.map (n - 1) f),
    TensorProduct.map_comp, LinearMap.comp_assoc, hnat, ← LinearMap.comp_assoc]

/-- Functorial induced linear map on `exteriorF` for every `n : ℕ`. -/
noncomputable def exteriorFMap (f : M →ₗ[R] N) (n : ℕ) :
    exteriorF R M n →ₗ[R] exteriorF R N n :=
  Submodule.subquotientMapOfKerRange (TensorProduct.map (exteriorPower.map (n - 1) f) f)
    (wedgeRight_naturality R f n).symm (codiff_naturality R f n)

@[simp] theorem exteriorFMap_id (n : ℕ) :
    exteriorFMap R (LinearMap.id : M →ₗ[R] M) n = LinearMap.id :=
  LinearMap.ext fun z => Submodule.Quotient.induction_on _ z fun ⟨_, _⟩ =>
    congrArg Submodule.Quotient.mk <| Subtype.ext <| by simp [exteriorPower.map_id]

theorem exteriorFMap_comp {P : Type*} [AddCommGroup P] [Module R P]
    (g : N →ₗ[R] P) (f : M →ₗ[R] N) (n : ℕ) :
    exteriorFMap R (g.comp f) n = (exteriorFMap R g n).comp (exteriorFMap R f n) :=
  LinearMap.ext fun z => Submodule.Quotient.induction_on _ z fun ⟨x, _⟩ =>
    congrArg Submodule.Quotient.mk <| Subtype.ext <| by
      change TensorProduct.map (exteriorPower.map (n - 1) (g.comp f)) (g.comp f) x =
        TensorProduct.map (exteriorPower.map (n - 1) g) g
          (TensorProduct.map (exteriorPower.map (n - 1) f) f x)
      rw [← LinearMap.comp_apply, ← TensorProduct.map_comp, ← exteriorPower.map_comp]

/-- Functorial monoid homomorphism `Module.End R M →* Module.End R (exteriorF R M n)`. -/
noncomputable def exteriorFMapHom (M : Type v) [AddCommGroup M] [Module R M] (n : ℕ) :
    Module.End R M →* Module.End R (exteriorF R M n) where
  toFun f := exteriorFMap R f n
  map_one' := exteriorFMap_id R n
  map_mul' g f := exteriorFMap_comp R g f n

/-- Functorial linear equivalence on `exteriorF` induced by `e : M ≃ₗ[R] N`. -/
noncomputable def exteriorFEquiv (e : M ≃ₗ[R] N) (n : ℕ) :
    exteriorF R M n ≃ₗ[R] exteriorF R N n :=
  LinearEquiv.ofLinearMap (exteriorFMap R e.toLinearMap n) (exteriorFMap R e.symm.toLinearMap n)
    (by rw [← exteriorFMap_comp, e.comp_symm, exteriorFMap_id])
    (by rw [← exteriorFMap_comp, e.symm_comp, exteriorFMap_id])

@[simp] theorem exteriorFEquiv_toLinearMap (e : M ≃ₗ[R] N) (n : ℕ) :
    (exteriorFEquiv R e n).toLinearMap = exteriorFMap R e.toLinearMap n := rfl

theorem exteriorFEquiv_intertwine (e : M ≃ₗ[R] N) (n : ℕ)
    {f : Module.End R M} {g : Module.End R N} (hfg : e.toLinearMap ∘ₗ f = g ∘ₗ e.toLinearMap) :
    (exteriorFEquiv R e n).toLinearMap ∘ₗ (exteriorFMap R f n - 1) =
      (exteriorFMap R g n - 1) ∘ₗ (exteriorFEquiv R e n).toLinearMap :=
  Module.End.intertwine_sub_one_iff.mpr <| by
    rw [exteriorFEquiv_toLinearMap, ← exteriorFMap_comp, ← exteriorFMap_comp, hfg]

theorem isComulShearHom (f : M →ₗ[R] N) (n : ℕ) :
    IsComulShearHom (comul R M) (comul R N) (prodHomogeneousEquiv R M M n)
      (prodHomogeneousEquiv R N N n) (shearEnd R M n) (shearEnd R N n)
      (map f) (exteriorPower.map n (f.prodMap f)) := by
  rw [← mapDeg_eq_exteriorPower_map]
  exact (prodSplitting R M M).isComulShearHom (prodSplitting R N N) (H := map (f.prodMap f))
    (isGradedComulHom_map R M f) (fun _ _ hx => map_mem_exteriorPower R _ _ hx)
    (by simp [prodSplitting, map_comp_map]) (by simp [prodSplitting, map_comp_map])
    (by simpa only [mapDeg_eq_exteriorPower_map] using shearEnd_naturality R f n)

section ProjectiveNaturality
variable [Projective R M] [Projective R N] {n : ℕ} (h : IsShearExponent R n) (f : M →ₗ[R] N)
include h

theorem bottomLayerSubOneEquiv_natural (x : BottomLayer (shearEnd R M n) (n - 1)) :
    bottomLayerSubOneEquiv R N h (BottomLayer.map (shearEnd_naturality R f n) (n - 1) x) =
      Prod.map (exteriorPower.map n f) (exteriorPower.map n f)
        (bottomLayerSubOneEquiv R M h x) := by
  simpa only [bottomLayerSubOneEquiv, mapDeg_eq_exteriorPower_map] using
    (isRegularComulShear R M h).bottomLayerSubOneEquiv_natural (isRegularComulShear R N h)
      (isComulShearHom R f n) x

theorem bottomLayerSubTwoEquiv_natural (x : BottomLayer (shearEnd R M n) (n - 2)) :
    bottomLayerSubTwoEquiv R N h (BottomLayer.map (shearEnd_naturality R f n) (n - 2) x) =
      exteriorFMap R f n (bottomLayerSubTwoEquiv R M h x) := by
  unfold exteriorFMap Submodule.subquotientMapOfKerRange
  exact (isRegularComulShear R M h).bottomLayerSubTwoEquiv_natural (isRegularComulShear R N h)
    (isComulShearHom R f n) (subOnePresentation R M n) (subOnePresentation R N n) _
    (TensorProduct.ext' fun _ _ => by
      simp [subOnePresentation, mapDeg_eq_exteriorPower_map, ← LinearMap.comp_apply,
        exteriorPower.oneEquiv_naturality f]) x

end ProjectiveNaturality

end Naturality

end ExteriorAlgebra

section ExteriorPowerMapEquiv
variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

/-- Functorial linear equivalence on `⋀[R]^n` induced by `e : M ≃ₗ[R] N`. -/
noncomputable def exteriorPower.mapEquiv (n : ℕ) (e : M ≃ₗ[R] N) :
    ↥(⋀[R]^n M) ≃ₗ[R] ↥(⋀[R]^n N) :=
  GradedAlgebra.mapDegEquiv (fun i => ⋀[R]^i M) (fun i => ⋀[R]^i N)
    (AlgEquiv.ofAlgHom (ExteriorAlgebra.map e.toLinearMap) (ExteriorAlgebra.map e.symm.toLinearMap)
      (by rw [ExteriorAlgebra.map_comp_map]; simp) (by rw [ExteriorAlgebra.map_comp_map]; simp))
    (fun _ _ hx => ExteriorAlgebra.map_mem_exteriorPower R _ _ hx)
    (fun _ _ hy => ExteriorAlgebra.map_mem_exteriorPower R _ _ hy) n

@[simp] theorem exteriorPower.mapEquiv_toLinearMap (n : ℕ) (e : M ≃ₗ[R] N) :
    (exteriorPower.mapEquiv n e).toLinearMap = exteriorPower.map n e.toLinearMap :=
  LinearMap.ext fun _ => Subtype.ext (exteriorPower.coe_map _ _).symm

end ExteriorPowerMapEquiv
