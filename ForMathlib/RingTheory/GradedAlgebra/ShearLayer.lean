/-
Copyright (c) 2026 Spin-Jordan Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ForMathlib.LinearAlgebra.End.GradedNilpotentLayer
import ForMathlib.LinearAlgebra.Subquotient
import ForMathlib.RingTheory.GradedAlgebra.Bialgebra
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Unified Top-Two-Layer Analysis for Signed Comultiplication-Shear Operators

Connects `comulMulEnd` to `GradedLowering` over `[CommRing R]` with `IsShearExponent R n`.
-/

open scoped DirectSum TensorProduct

namespace GradedAlgebra

section AntidiagEquivs
variable {R A B : Type*} [CommSemiring R] [Semiring A] [Algebra R A] (𝒜 : ℕ → Submodule R A)

noncomputable def antidiagSubOneEquiv {n : ℕ} (hn : 2 ≤ n) :
    antidiagPiece 𝒜 n ⟨n - 1, by omega⟩ ≃ₗ[R] 𝒜 (n - 1) ⊗[R] 𝒜 1 :=
  TensorProduct.congr (.refl R _) (LinearEquiv.ofEq _ _ (congrArg 𝒜 (Nat.sub_sub_self (by omega))))

theorem antidiagSubOneEquiv_natural [Semiring B] [Algebra R B] (ℬ : ℕ → Submodule R B)
    {F : A →ₐ[R] B} (hF : PreservesGrading 𝒜 ℬ F) {n : ℕ} (hn : 2 ≤ n) :
    (antidiagSubOneEquiv ℬ hn).toLinearMap ∘ₗ TensorProduct.map
        (mapDeg 𝒜 ℬ F.toLinearMap hF (n - 1)) (mapDeg 𝒜 ℬ F.toLinearMap hF (n - (n - 1))) =
      TensorProduct.map (mapDeg 𝒜 ℬ F.toLinearMap hF (n - 1)) (mapDeg 𝒜 ℬ F.toLinearMap hF 1) ∘ₗ
        (antidiagSubOneEquiv 𝒜 hn).toLinearMap :=
  TensorProduct.ext' fun _ _ => rfl

variable [GradedAlgebra 𝒜]

noncomputable abbrev antidiagZeroEquiv (h0 : 𝒜 0 = 1) (n : ℕ) : antidiagPiece 𝒜 n 0 ≃ₗ[R] 𝒜 n :=
  tensorZeroLeftEquiv 𝒜 h0 n

noncomputable def antidiagLastEquiv (h0 : 𝒜 0 = 1) (n : ℕ) :
    antidiagPiece 𝒜 n (Fin.last n) ≃ₗ[R] 𝒜 n :=
  (TensorProduct.congr (.refl R _) (LinearEquiv.ofEq _ _ (congrArg 𝒜 (Nat.sub_self n)))).trans
    (tensorZeroRightEquiv 𝒜 h0 n)

theorem antidiagLastEquiv_natural [Semiring B] [Algebra R B] (ℬ : ℕ → Submodule R B)
    [GradedAlgebra ℬ] {F : A →ₐ[R] B} (hF : PreservesGrading 𝒜 ℬ F)
    (h0A : 𝒜 0 = 1) (h0B : ℬ 0 = 1) (n : ℕ) :
    (antidiagLastEquiv ℬ h0B n).toLinearMap ∘ₗ TensorProduct.map
        (mapDeg 𝒜 ℬ F.toLinearMap hF n) (mapDeg 𝒜 ℬ F.toLinearMap hF (n - n)) =
      mapDeg 𝒜 ℬ F.toLinearMap hF n ∘ₗ (antidiagLastEquiv 𝒜 h0A n).toLinearMap :=
  TensorProduct.ext' fun x y => by
    simpa [antidiagLastEquiv, show LinearEquiv.ofEq _ _ (congrArg ℬ (Nat.sub_self n))
        (mapDeg 𝒜 ℬ F.toLinearMap hF (n - n) y) =
      mapDeg 𝒜 ℬ F.toLinearMap hF 0 (LinearEquiv.ofEq _ _ (congrArg 𝒜 (Nat.sub_self n)) y) from
        Subtype.ext rfl] using LinearMap.congr_fun (tensorZeroRightEquiv_natural 𝒜 ℬ hF h0A h0B n)
      (x ⊗ₜ[R] LinearEquiv.ofEq _ _ (congrArg 𝒜 (Nat.sub_self n)) y)

end AntidiagEquivs

section SubOnePresentation
variable {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
  (𝒜 : ℕ → Submodule R A) [GradedAlgebra 𝒜] (Δ : A →ₗ[R] A ⊗[R] A) (n : ℕ)

/-- Bundled presentation `𝒜 n —comul→ X —mul→ 𝒜 n` via `equiv : 𝒜 (n - 1) ⊗ 𝒜 1 ≃ₗ[R] X`. -/
structure SubOnePresentation (X : Type*) [AddCommMonoid X] [Module R X] where
  equiv : 𝒜 (n - 1) ⊗[R] 𝒜 1 ≃ₗ[R] X
  mul : X →ₗ[R] 𝒜 n
  comul : 𝒜 n →ₗ[R] X
  mul_comp_equiv : mul ∘ₗ equiv.toLinearMap = mulProj 𝒜 (n - 1) 1 n
  comul_eq : comul = equiv.toLinearMap ∘ₗ comulProjOf 𝒜 Δ n (n - 1) 1

noncomputable def SubOnePresentation.self : SubOnePresentation 𝒜 Δ n (𝒜 (n - 1) ⊗[R] 𝒜 1) :=
  ⟨.refl R _, mulProj 𝒜 (n - 1) 1 n, comulProjOf 𝒜 Δ n (n - 1) 1, rfl, rfl⟩

variable {𝒜 Δ n} {X : Type*} [AddCommMonoid X] [Module R X]

theorem SubOnePresentation.mul_surjective (P : SubOnePresentation 𝒜 Δ n X)
    (hgen : ∀ k, 𝒜 k = 𝒜 1 ^ k) (hn : 1 ≤ n) : Function.Surjective P.mul :=
  Function.Surjective.of_comp (g := P.equiv.toLinearMap) <| by
    rw [← LinearMap.coe_comp, P.mul_comp_equiv, mulProj_eq_ofEq_comp_mulDeg 𝒜 (by omega)]
    exact (LinearEquiv.ofEq _ _ (congrArg 𝒜 (by omega))).surjective.comp
      (mulDeg_surjective_of_eq_pow_one 𝒜 hgen _ _)

theorem SubOnePresentation.comul_injective (P : SubOnePresentation 𝒜 Δ n X)
    (hinj : Function.Injective (comulProjOf 𝒜 Δ n (n - 1) 1)) : Function.Injective P.comul :=
  P.comul_eq ▸ P.equiv.injective.comp hinj

end SubOnePresentation

section ComulShearCore
open Module Module.End Module.End.GradedLowering LinearMap
universe u v v' w
variable {R : Type u} [CommRing R] {A : Type v} [Ring A] [Algebra R A]

section ShearStructures
variable (𝒜 : ℕ → Submodule R A) [GradedAlgebra 𝒜] (Δ : A →ₗ[R] A ⊗[R] A)
  {W : Type*} [AddCommGroup W] [Module R W] {n : ℕ}
  (e : W ≃ₗ[R] ⨁ k : Fin (n + 1), antidiagPiece 𝒜 n k) (N : Module.End R W)

/-- Witness that `N` strictly lowers grading and agrees on degree-`(-1)` with `comulMulEnd 1`. -/
structure IsComulShear : Prop where
  strictlyLowers : StrictlyLowersGrade e N
  agreesOnStepOne :
    AgreesOnStepOne e N (e.symm.toLinearMap ∘ₗ comulMulEnd 𝒜 Δ n 1 ∘ₗ e.toLinearMap)

/-- Bundled regularity witness for a signed comultiplication-shear endomorphism `N`. -/
structure IsRegularComulShear (ε : R) : Prop extends IsComulShear 𝒜 Δ e N where
  primGen : IsSignedPrimitivelyGenerated 𝒜 Δ ε
  shearExp : IsShearExponent R n
  injective_comul : Function.Injective (comulProjOf 𝒜 Δ n (n - 1) 1)

end ShearStructures

theorem strictlyLowersGrade_comulMulEnd (𝒜 : ℕ → Submodule R A) [GradedAlgebra 𝒜]
    (Δ : A →ₗ[R] A ⊗[R] A) (n : ℕ) :
    StrictlyLowersGrade (.refl R (⨁ k : Fin (n + 1), antidiagPiece 𝒜 n k))
      (comulMulEnd 𝒜 Δ n 1) := fun k j hkj => by
  change DirectSum.component R _ _ j ∘ₗ comulMulEnd 𝒜 Δ n 1 ∘ₗ DirectSum.lof R _ _ k = 0
  rw [component_comulMulEnd_lof, ite_eq_right_iff.mpr fun h => by have : k.1 ≤ j.1 := hkj; omega]

/-- Construct `IsComulShear` from a `GradedProdSplitting` and shear-comultiplication identity. -/
theorem IsSignedComulRec.isComulShear_of_prodSplitting
    {B : Type*} [Ring B] [Algebra R B] {𝒜 : ℕ → Submodule R A} [GradedAlgebra 𝒜]
    {ℬ : ℕ → Submodule R B} [GradedAlgebra ℬ] {Δ : A →ₗ[R] A ⊗[R] A} {ε : R}
    (h : IsSignedComulRec 𝒜 Δ ε) (S : GradedProdSplitting 𝒜 𝒜 ℬ) (U : B →ₐ[R] B)
    (hU : PreservesGrading ℬ ℬ U)
    (hprod : ∀ x y : A, S.equiv (U (S.equiv.symm (x ⊗ₜ[R] y))) =
      lTensor A (mulRight R y) (Δ x)) (n : ℕ) :
    IsComulShear 𝒜 Δ (S.homogeneousEquiv n) (mapDeg ℬ ℬ U.toLinearMap hU n - 1) := by
  let e := S.homogeneousEquiv n
  have hEntry (k j : Fin (n + 1)) (x : 𝒜 k.1) (y : 𝒜 (n - k.1)) :
      GradedLowering.proj e j ((mapDeg ℬ ℬ U.toLinearMap hU n - 1)
          (GradedLowering.incl e k (x ⊗ₜ[R] y))) =
        (if j.1 ≤ k.1 then comulMulStep 𝒜 Δ k.1 (n - k.1) j.1 (n - j.1) (k.1 - j.1) (x ⊗ₜ[R] y)
          else 0) - GradedLowering.proj e j (GradedLowering.incl e k (x ⊗ₜ[R] y)) := by
    rw [LinearMap.sub_apply, Module.End.one_apply, map_sub]
    refine congrArg (· - _) <| (show GradedLowering.proj e j
        (mapDeg ℬ ℬ U.toLinearMap hU n (GradedLowering.incl e k (x ⊗ₜ[R] y))) =
        projTensor 𝒜 𝒜 j.1 (n - j.1) (lTensor A (mulRight R y.1) (Δ x.1)) by
      simp [GradedLowering.proj, GradedLowering.incl, ← DirectSum.apply_eq_component, e,
        GradedProdSplitting.homogeneousEquiv, show ((mapDeg ℬ ℬ U.toLinearMap hU n _) : B) = U _
          from rfl, hprod]).trans ?_
    split_ifs with hjk
    · simp only [comulMulStep, comp_apply, TensorProduct.map_tmul, id_apply, comulProjOf_apply]
      refine TensorProduct.inductionOn (Δ x.1) (fun a b => ?_)
        (fun _ _ ha hb => by simp only [map_add, TensorProduct.add_tmul, ha, hb])
      have hd : k.1 - j.1 + (n - k.1) = n - j.1 := by omega
      simpa only [lTensor_tmul, mulRight_apply, projTensor_tmul, LinearEquiv.coe_coe,
        TensorProduct.assoc_tmul, TensorProduct.map_tmul, id_apply] using
        congrArg (projSub 𝒜 j.1 a ⊗ₜ[R] ·) (Subtype.ext <| ((congrArg (fun d =>
          (projSub 𝒜 d (b * y.1) : A)) hd.symm).trans (coe_projSub_mul_add_right 𝒜 y.2 b)).trans
            (coe_mulProj_of_add 𝒜 hd _ _).symm)
    · exact TensorProduct.inductionOn (Δ x.1) (fun _ b => by
        simp [projSub_mul_eq_zero_of_lt_right 𝒜 y.2 (by omega : n - j.1 < n - k.1) b])
        (fun _ _ ha hb => by rw [map_add, map_add, ha, hb, add_zero])
  refine ⟨fun k j hkj => TensorProduct.ext' fun x y => (hEntry k j x y).trans ?_,
    fun k j hstep => TensorProduct.ext' fun x y => (hEntry k j x y).trans ?_⟩
  · rcases eq_or_ne j k with rfl | hjk
    · simp [h.comulMulStep_zero, proj_incl_same]
    · simp [Nat.not_le.mpr (lt_of_le_of_ne hkj fun h0 => hjk (Fin.ext h0.symm)), proj_incl_ne _ hjk]
  · rw [proj_incl_ne e (Fin.ne_of_val_ne (by omega : j.1 ≠ k.1)), sub_zero]
    simpa [show j.1 ≤ k.1 by omega, show k.1 - j.1 = 1 by omega, GradedLowering.proj,
      GradedLowering.incl, hstep] using
      (LinearMap.congr_fun (component_comulMulEnd_lof 𝒜 Δ n 1 (k := k) (i := j)) (x ⊗ₜ y)).symm

section TopLayerRegular
variable {𝒜 : ℕ → Submodule R A} [GradedAlgebra 𝒜] {Δ : A →ₗ[R] A ⊗[R] A} {ε : R} {n : ℕ}

theorem IsSignedPrimitivelyGenerated.proj_comulMulEnd_one_pow_incl
    (h : IsSignedPrimitivelyGenerated 𝒜 Δ ε) {r : ℕ} {k j : Fin (n + 1)} (hjk : j.1 + r = k.1) :
    GradedLowering.proj (.refl R _) j ∘ₗ (comulMulEnd 𝒜 Δ n 1 ^ r) ∘ₗ
        GradedLowering.incl (.refl R _) k =
      (r.factorial : R) • comulMulStep 𝒜 Δ k.1 (n - k.1) j.1 (n - j.1) r := by
  rw [h.comulMulEnd_one_pow, ← Nat.cast_smul_eq_nsmul R, smul_comp, comp_smul]
  exact congrArg ((r.factorial : R) • ·) (by
    simpa [GradedLowering.proj, GradedLowering.incl, hjk] using
      component_comulMulEnd_lof 𝒜 Δ n r (k := k) (i := j))

theorem comulMulStep_ofEq (𝒜 : ℕ → Submodule R A) [GradedAlgebra 𝒜] (Δ : A →ₗ[R] A ⊗[R] A)
    {k l l' k' m m' j : ℕ} (hl : l = l') (hm : m = m') :
    (TensorProduct.congr (.refl R _) (LinearEquiv.ofEq _ _ (congrArg 𝒜 hm))).toLinearMap ∘ₗ
        comulMulStep 𝒜 Δ k l k' m j =
      comulMulStep 𝒜 Δ k l' k' m' j ∘ₗ
        (TensorProduct.congr (.refl R _) (LinearEquiv.ofEq _ _ (congrArg 𝒜 hl))).toLinearMap :=
  hl ▸ hm ▸ TensorProduct.ext' fun _ _ => by simp

theorem IsSignedPrimitivelyGenerated.topMulMap_comulMulEnd
    (h : IsSignedPrimitivelyGenerated 𝒜 Δ ε) (hn : 2 ≤ n) :
    (antidiagZeroEquiv 𝒜 h.zero_eq_one n).toLinearMap ∘ₗ
        topMulMap (.refl R _) (comulMulEnd 𝒜 Δ n 1) hn = ((n - 1).factorial : R) •
        (mulProj 𝒜 (n - 1) 1 n ∘ₗ (antidiagSubOneEquiv 𝒜 hn).toLinearMap) := by
  rw [topMulMap, h.proj_comulMulEnd_one_pow_incl (by dsimp; omega), comp_smul]
  exact congrArg (((n - 1).factorial : R) • ·) <| TensorProduct.ext' fun x y => Subtype.ext <| by
    change (tensorZeroLeftEquiv 𝒜 h.zero_eq_one n (comulMulStep 𝒜 Δ (n - 1) (n - (n - 1)) 0 n
      (n - 1) (x ⊗ₜ[R] y)) : A) = _
    simp [comulMulStep, h.comulProjOf_zero_self, antidiagSubOneEquiv]

theorem IsSignedPrimitivelyGenerated.topStepMap_comulMulEnd
    (h : IsSignedPrimitivelyGenerated 𝒜 Δ ε) (hn : 2 ≤ n) :
    (antidiagSubOneEquiv 𝒜 hn).toLinearMap ∘ₗ
        topStepMap (.refl R _) (comulMulEnd 𝒜 Δ n 1) hn =
      comulProjOf 𝒜 Δ n (n - 1) 1 ∘ₗ (antidiagLastEquiv 𝒜 h.zero_eq_one n).toLinearMap := by
  rw [topStepMap, ← pow_one (comulMulEnd 𝒜 Δ n 1),
    h.proj_comulMulEnd_one_pow_incl (by dsimp; omega), Nat.factorial_one, Nat.cast_one, one_smul]
  refine ext fun t => ?_
  obtain ⟨x, rfl⟩ := (antidiagLastEquiv 𝒜 h.zero_eq_one n).symm.surjective t
  simpa [Fin.val_last, antidiagSubOneEquiv, antidiagLastEquiv] using
    (LinearMap.congr_fun (comulMulStep_ofEq 𝒜 Δ (k := n) (k' := n - 1) (j := 1)
      (Nat.sub_self n) (Nat.sub_sub_self (by omega : 1 ≤ n))) _).trans
      (LinearMap.congr_fun (comulMulStep_from_zero 𝒜 Δ n (n - 1) 1) x)

theorem IsSignedPrimitivelyGenerated.isTopLayerRegular_comulMulEnd
    (h : IsSignedPrimitivelyGenerated 𝒜 Δ ε) (hexp : IsShearExponent R n)
    (hinj : Function.Injective (comulProjOf 𝒜 Δ n (n - 1) 1)) :
    IsTopLayerRegular (.refl R _) (comulMulEnd 𝒜 Δ n 1) hexp.two_le := by
  have hn := hexp.two_le
  refine ⟨strictlyLowersGrade_comulMulEnd 𝒜 Δ n, ?_, ?_, ?_, ?_⟩
  · rw [h.comulMulEnd_one_pow, ← Nat.cast_smul_eq_nsmul R, hexp.natCast_factorial_eq_zero,
      zero_smul]
  · obtain ⟨u, hu⟩ := hexp.isUnit_factorial
    intro z
    obtain ⟨v, hv⟩ := (SubOnePresentation.self 𝒜 Δ n).mul_surjective h.gen (by omega)
      (u⁻¹ • antidiagZeroEquiv 𝒜 h.zero_eq_one n z)
    refine ⟨(antidiagSubOneEquiv 𝒜 hn).symm v, (antidiagZeroEquiv 𝒜 h.zero_eq_one n).injective <|
      (LinearMap.congr_fun (h.topMulMap_comulMulEnd hn) _).trans ?_⟩
    simp [← hu, ← Units.smul_def, show mulProj 𝒜 (n - 1) 1 n v = _ from hv, smul_smul]
  · refine Function.Injective.of_comp (f := (antidiagSubOneEquiv 𝒜 hn).toLinearMap) ?_
    rw [← coe_comp, h.topStepMap_comulMulEnd hn]
    exact hinj.comp (antidiagLastEquiv 𝒜 h.zero_eq_one n).injective
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    have cancel {M : Type v} [AddCommGroup M] [Module R M] {r : R} (hr : IsUnit r) {x : M}
        (hx : r • x = 0) : x = 0 := let ⟨u, hu⟩ := hr
      by simpa [← hu, ← Units.smul_def, smul_smul] using congrArg (u⁻¹ • ·) hx
    refine eq_bot_iff.mpr fun t ⟨ht1, ht2⟩ => ?_
    have hmul0 : mulDeg 𝒜 (m + 1) 1 (antidiagSubOneEquiv 𝒜 hn t) = 0 :=
      cancel hexp.isUnit_factorial <| by
        have h1 := LinearMap.congr_fun (h.topMulMap_comulMulEnd hn) t
        rw [LinearMap.comp_apply, mem_ker.mp ht1, map_zero] at h1
        simpa [mulProj_add 𝒜 (m + 1) 1] using h1.symm
    have hmid0 : comulMulStep 𝒜 Δ (m + 1) 1 1 (m + 1) m (antidiagSubOneEquiv 𝒜 hn t) = 0 := by
      have hker2 := mem_ker.mp ht2
      rw [midStepMap, h.proj_comulMulEnd_one_pow_incl (by dsimp only [Fin.val_mk]; omega),
        LinearMap.smul_apply] at hker2
      have hz : comulMulStep 𝒜 Δ (m + 1) (m + 2 - (m + 1)) 1 (m + 1) m t = 0 :=
        cancel hexp.isUnit_factorial_sub_two hker2
      have hcast := LinearMap.congr_fun (comulMulStep_ofEq 𝒜 Δ (k := m + 1) (k' := 1) (j := m)
        (by omega : m + 2 - (m + 1) = 1) (rfl : m + 1 = m + 1)) t
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, hz, map_zero] at hcast
      exact hcast.symm
    have hsub := LinearMap.congr_fun (h.comulMulStep_sub_one m) (antidiagSubOneEquiv 𝒜 hn t)
    simp only [hmid0, LinearMap.sub_apply, LinearMap.comp_apply, hmul0, map_zero, zero_sub,
      LinearMap.smul_apply] at hsub
    exact (Submodule.mem_bot R).mpr <| (antidiagSubOneEquiv 𝒜 hn).injective <|
      (TensorProduct.comm R _ _).injective <| (cancel ((isUnit_iff_exists_inv.mpr
        ⟨ε, by simpa [sq] using h.eps_sq⟩).pow (m + 1)) (neg_eq_zero.mp hsub.symm)).trans (by simp)

section RegularAPI
variable {W : Type v} [AddCommGroup W] [Module R W]
  {e : W ≃ₗ[R] ⨁ k : Fin (n + 1), antidiagPiece 𝒜 n k} {N : Module.End R W}
  (hreg : IsRegularComulShear 𝒜 Δ e N ε)
include hreg

theorem IsRegularComulShear.isTopLayerRegular : IsTopLayerRegular e N hreg.shearExp.two_le :=
  .of_step_eq_conj hreg.strictlyLowers hreg.agreesOnStepOne
    (hreg.primGen.isTopLayerRegular_comulMulEnd hreg.shearExp hreg.injective_comul)

theorem IsRegularComulShear.pow_n_eq_zero : N ^ n = 0 := hreg.isTopLayerRegular.pow_n_eq_zero

noncomputable def IsRegularComulShear.bottomLayerSubOneEquiv :
    BottomLayer N (n - 1) ≃ₗ[R] 𝒜 n × 𝒜 n :=
  (GradedLowering.bottomLayerSubOneEquiv hreg.isTopLayerRegular).trans <|
    (antidiagZeroEquiv 𝒜 hreg.primGen.zero_eq_one n).prodCongr
      (antidiagLastEquiv 𝒜 hreg.primGen.zero_eq_one n)

noncomputable def IsRegularComulShear.bottomLayerSubTwoEquiv
    {X : Type*} [AddCommGroup X] [Module R X] (P : SubOnePresentation 𝒜 Δ n X) :
    BottomLayer N (n - 2) ≃ₗ[R] ↥(ker P.mul) ⧸ (range P.comul).submoduleOf (ker P.mul) := by
  have hn := hreg.shearExp.two_le
  let ψ := antidiagSubOneEquiv 𝒜 hn ≪≫ₗ P.equiv
  have hker : ker (topMulMap e N hn) = (ker P.mul).comap ψ.toLinearMap := by
    obtain ⟨u, hu⟩ := hreg.shearExp.isUnit_factorial
    have hmul : (antidiagZeroEquiv 𝒜 hreg.primGen.zero_eq_one n).toLinearMap ∘ₗ topMulMap e N hn =
        ((n - 1).factorial : R) • (P.mul ∘ₗ ψ.toLinearMap) := by
      rw [topMulMap, proj_pow_incl_eq_of_step_eq_conj e hreg.strictlyLowers
        (strictlyLowersGrade_comulMulEnd 𝒜 Δ n) hreg.agreesOnStepOne (by dsimp; omega)]
      exact (hreg.primGen.topMulMap_comulMulEnd hn).trans
        (by rw [← P.mul_comp_equiv, LinearEquiv.coe_trans, comp_assoc])
    refine Submodule.ker_eq_comap_ker_of_comp (ψ := u⁻¹ •
      (antidiagZeroEquiv 𝒜 hreg.primGen.zero_eq_one n).toLinearMap) (ext fun t => by
        have hmt := LinearMap.congr_fun hmul t
        simp only [LinearMap.comp_apply, LinearMap.smul_apply] at hmt ⊢
        simpa [← hu, ← Units.smul_def, smul_smul] using (congrArg (u⁻¹ • ·) hmt).symm)
      ((MulAction.injective u⁻¹).comp (antidiagZeroEquiv 𝒜 hreg.primGen.zero_eq_one n).injective)
  have hrange : range (topStepMap e N hn) = (range P.comul).comap ψ.toLinearMap :=
    Submodule.range_eq_comap_range_of_comp (by
      rw [LinearEquiv.coe_trans, comp_assoc,
        show topStepMap e N hn = topStepMap (.refl R _) (comulMulEnd 𝒜 Δ n 1) hn from
          ext fun t => by
            simpa [topStepMap, GradedLowering.proj, GradedLowering.incl] using LinearMap.congr_fun
              (hreg.agreesOnStepOne (Fin.last n) ⟨n - 1, by omega⟩ (by dsimp; omega)) t,
        hreg.primGen.topStepMap_comulMulEnd hn, ← comp_assoc, ← P.comul_eq])
      ψ.injective (antidiagLastEquiv 𝒜 hreg.primGen.zero_eq_one n).surjective
  exact (GradedLowering.bottomLayerSubTwoEquiv hreg.isTopLayerRegular).trans
    (Submodule.subquotientEquivOfKerRange ψ _ _ P.mul P.comul hker hrange)

theorem IsRegularComulShear.additiveInvariant_bottomLayer_sub_one {α : Type w} [AddCommMonoid α]
    (μ : AdditiveInvariant.{u, v, w} R α) :
    μ.eval (BottomLayer N (n - 1)) = μ.eval (𝒜 n) + μ.eval (𝒜 n) :=
  (μ.map_equiv hreg.bottomLayerSubOneEquiv).trans (μ.map_prod (𝒜 n) (𝒜 n))

theorem IsRegularComulShear.length_bottomLayer_sub_one :
    length R (BottomLayer N (n - 1)) = length R (𝒜 n) + length R (𝒜 n) :=
  hreg.additiveInvariant_bottomLayer_sub_one (.length R)

theorem IsRegularComulShear.rank_bottomLayer_sub_one [HasRankNullity.{v, u} R] :
    Module.rank R (BottomLayer N (n - 1)) = Module.rank R (𝒜 n) + Module.rank R (𝒜 n) :=
  hreg.additiveInvariant_bottomLayer_sub_one (.rank R)

theorem IsRegularComulShear.finrank_bottomLayer_sub_one [HasRankNullity.{v, u} R]
    (hfin : Module.rank R (𝒜 n) < Cardinal.aleph0) :
    finrank R (BottomLayer N (n - 1)) = finrank R (𝒜 n) + finrank R (𝒜 n) := by
  simpa [finrank, Cardinal.toNat_add hfin hfin] using
    congrArg Cardinal.toNat hreg.rank_bottomLayer_sub_one

theorem IsRegularComulShear.additiveInvariant_bottomLayer_sub_two_add {X : Type v}
    [AddCommGroup X] [Module R X] (P : SubOnePresentation 𝒜 Δ n X) {α : Type w} [AddCommMonoid α]
    (μ : AdditiveInvariant.{u, v, w} R α) :
    μ.eval (BottomLayer N (n - 2)) + μ.eval (𝒜 n) + μ.eval (𝒜 n) = μ.eval X := by
  simpa only [μ.map_equiv (antidiagZeroEquiv 𝒜 hreg.primGen.zero_eq_one n),
    μ.map_equiv (antidiagLastEquiv 𝒜 hreg.primGen.zero_eq_one n),
    μ.map_equiv ((antidiagSubOneEquiv 𝒜 hreg.shearExp.two_le).trans P.equiv)] using
    GradedLowering.additiveInvariant_bottomLayer_sub_two_add hreg.isTopLayerRegular μ

theorem IsRegularComulShear.length_bottomLayer_sub_two_add {X : Type v} [AddCommGroup X]
    [Module R X] (P : SubOnePresentation 𝒜 Δ n X) :
    length R (BottomLayer N (n - 2)) + length R (𝒜 n) + length R (𝒜 n) = length R X :=
  hreg.additiveInvariant_bottomLayer_sub_two_add P (.length R)

theorem IsRegularComulShear.rank_bottomLayer_sub_two_add [HasRankNullity.{v, u} R] {X : Type v}
    [AddCommGroup X] [Module R X] (P : SubOnePresentation 𝒜 Δ n X) :
    Module.rank R (BottomLayer N (n - 2)) + Module.rank R (𝒜 n) + Module.rank R (𝒜 n) =
      Module.rank R X :=
  hreg.additiveInvariant_bottomLayer_sub_two_add P (.rank R)

theorem IsRegularComulShear.finrank_bottomLayer_sub_two_add [HasRankNullity.{v, u} R] {X : Type*}
    [AddCommGroup X] [Module R X] (P : SubOnePresentation 𝒜 Δ n X)
    (hfin : Module.rank R X < Cardinal.aleph0) :
    finrank R (BottomLayer N (n - 2)) + finrank R (𝒜 n) + finrank R (𝒜 n) = finrank R X := by
  have hlt : Module.rank R (antidiagPiece 𝒜 n ⟨n - 1, by have := hreg.shearExp.two_le; omega⟩) <
      Cardinal.aleph0 := Cardinal.lift_lt_aleph0.mp <|
    ((antidiagSubOneEquiv 𝒜 hreg.shearExp.two_le).trans P.equiv).lift_rank_eq ▸
      Cardinal.lift_lt_aleph0.mpr hfin
  simpa only [(antidiagZeroEquiv 𝒜 hreg.primGen.zero_eq_one n).finrank_eq,
    (antidiagLastEquiv 𝒜 hreg.primGen.zero_eq_one n).finrank_eq,
    ((antidiagSubOneEquiv 𝒜 hreg.shearExp.two_le).trans P.equiv).finrank_eq] using
    GradedLowering.finrank_bottomLayer_sub_two_add hreg.isTopLayerRegular hlt

theorem IsRegularComulShear.finrank_bottomLayer_sub_two_add_mul [HasRankNullity.{v, u} R]
    {A₁ A₂ : Type*} [AddCommGroup A₁] [Module R A₁] [AddCommGroup A₂] [Module R A₂]
    [StrongRankCondition R] [Free R A₁] [Module.Finite R A₁] [Free R A₂] [Module.Finite R A₂]
    (P : SubOnePresentation 𝒜 Δ n (A₁ ⊗[R] A₂)) :
    finrank R (BottomLayer N (n - 2)) + finrank R (𝒜 n) + finrank R (𝒜 n) =
      finrank R A₁ * finrank R A₂ := by
  rw [hreg.finrank_bottomLayer_sub_two_add P (by
    rw [rank_tensorProduct]
    exact Cardinal.mul_lt_aleph0 (Cardinal.lift_lt_aleph0.mpr (rank_lt_aleph0 R A₁))
      (Cardinal.lift_lt_aleph0.mpr (rank_lt_aleph0 R A₂))), finrank_tensorProduct]

end RegularAPI
end TopLayerRegular

section RegularNaturality
variable {B W' : Type v'} {W : Type v} [Ring B] [Algebra R B] [AddCommGroup W] [Module R W]
  [AddCommGroup W'] [Module R W'] {𝒜 : ℕ → Submodule R A} {ℬ : ℕ → Submodule R B}
  (ΔA : A →ₗ[R] A ⊗[R] A) (ΔB : B →ₗ[R] B ⊗[R] B) {n : ℕ}
  (e : W ≃ₗ[R] ⨁ k : Fin (n + 1), antidiagPiece 𝒜 n k)
  (e' : W' ≃ₗ[R] ⨁ k : Fin (n + 1), antidiagPiece ℬ n k)
  (N : End R W) (N' : End R W') (F : A →ₐ[R] B) (T : W →ₗ[R] W')

/-- Bundled intertwining morphism between two comultiplication-shear pairs. -/
structure IsComulShearHom : Prop where
  comulHom : IsGradedComulHom 𝒜 ℬ ΔA ΔB F
  intertwines : T ∘ₗ N = N' ∘ₗ T
  graded :
    e'.toLinearMap ∘ₗ T = mapAntidiagSum 𝒜 ℬ F.toLinearMap comulHom.preserves n ∘ₗ e.toLinearMap

variable {ΔA ΔB e e' N N' F T}

theorem proj_comp_of_mapAntidiagSum (hF : PreservesGrading 𝒜 ℬ F)
    (he : e'.toLinearMap ∘ₗ T = mapAntidiagSum 𝒜 ℬ F.toLinearMap hF n ∘ₗ e.toLinearMap)
    (k : Fin (n + 1)) :
    GradedLowering.proj e' k ∘ₗ T = TensorProduct.map (mapDeg 𝒜 ℬ F.toLinearMap hF k.1)
      (mapDeg 𝒜 ℬ F.toLinearMap hF (n - k.1)) ∘ₗ GradedLowering.proj e k :=
  ext fun w => by
    simpa [GradedLowering.proj, mapAntidiagSum, ← DirectSum.apply_eq_component] using
      congrArg (fun z => z k) (LinearMap.congr_fun he w)

variable [GradedAlgebra 𝒜] [GradedAlgebra ℬ]

theorem GradedProdSplitting.isComulShearHom {C : Type v} {C' : Type v'} [Ring C] [Algebra R C]
    [Ring C'] [Algebra R C'] {𝒞 : ℕ → Submodule R C} [GradedAlgebra 𝒞] {𝒞' : ℕ → Submodule R C'}
    [GradedAlgebra 𝒞'] {H : C →ₐ[R] C'} {M : End R (𝒞 n)} {M' : End R (𝒞' n)}
    (S : GradedProdSplitting 𝒜 𝒜 𝒞) (S' : GradedProdSplitting ℬ ℬ 𝒞')
    (hF : IsGradedComulHom 𝒜 ℬ ΔA ΔB F) (hH : PreservesGrading 𝒞 𝒞' H)
    (h1 : H.comp S.inl = S'.inl.comp F) (h2 : H.comp S.inr = S'.inr.comp F)
    (hM : mapDeg 𝒞 𝒞' H.toLinearMap hH n ∘ₗ M = M' ∘ₗ mapDeg 𝒞 𝒞' H.toLinearMap hH n) :
    IsComulShearHom ΔA ΔB (S.homogeneousEquiv n) (S'.homogeneousEquiv n) M M' F
      (mapDeg 𝒞 𝒞' H.toLinearMap hH n) :=
  ⟨hF, hM, S.homogeneousEquiv_naturality S' h1 h2 n⟩

variable {ε : R} (hreg : IsRegularComulShear 𝒜 ΔA e N ε) (hreg' : IsRegularComulShear ℬ ΔB e' N' ε)
  (hφ : IsComulShearHom ΔA ΔB e e' N N' F T)
include hreg hreg' hφ

theorem IsRegularComulShear.bottomLayerSubOneEquiv_natural (x : BottomLayer N (n - 1)) :
    hreg'.bottomLayerSubOneEquiv (BottomLayer.map hφ.intertwines (n - 1) x) =
      Prod.map (mapDeg 𝒜 ℬ F.toLinearMap hφ.comulHom.preserves n)
        (mapDeg 𝒜 ℬ F.toLinearMap hφ.comulHom.preserves n) (hreg.bottomLayerSubOneEquiv x) := by
  simp only [IsRegularComulShear.bottomLayerSubOneEquiv, LinearEquiv.trans_apply,
    GradedLowering.bottomLayerSubOneEquiv_natural
      (proj_comp_of_mapAntidiagSum hφ.comulHom.preserves hφ.graded) hφ.intertwines
      hreg.isTopLayerRegular hreg'.isTopLayerRegular x, LinearEquiv.prodCongr_apply, Prod.map_apply]
  exact Prod.ext
    (LinearMap.congr_fun (tensorZeroLeftEquiv_natural 𝒜 ℬ hφ.comulHom.preserves
      hreg.primGen.zero_eq_one hreg'.primGen.zero_eq_one n) _)
    (LinearMap.congr_fun (antidiagLastEquiv_natural 𝒜 ℬ hφ.comulHom.preserves
      hreg.primGen.zero_eq_one hreg'.primGen.zero_eq_one n) _)

theorem IsRegularComulShear.bottomLayerSubTwoEquiv_natural {X X' : Type*}
    [AddCommGroup X] [Module R X] [AddCommGroup X'] [Module R X']
    (P : SubOnePresentation 𝒜 ΔA n X) (P' : SubOnePresentation ℬ ΔB n X') (TX : X →ₗ[R] X')
    (hPT : P'.equiv.toLinearMap ∘ₗ TensorProduct.map
        (mapDeg 𝒜 ℬ F.toLinearMap hφ.comulHom.preserves (n - 1))
        (mapDeg 𝒜 ℬ F.toLinearMap hφ.comulHom.preserves 1) = TX ∘ₗ P.equiv.toLinearMap)
    {hp : ker P.mul ≤ (ker P'.mul).comap TX}
    {hq : ker P.mul ⊓ range P.comul ≤ (range P'.comul).comap TX} (x : BottomLayer N (n - 2)) :
    hreg'.bottomLayerSubTwoEquiv P' (BottomLayer.map hφ.intertwines (n - 2) x) =
      Submodule.subquotientMap TX hp hq (hreg.bottomLayerSubTwoEquiv P x) := by
  dsimp only [IsRegularComulShear.bottomLayerSubTwoEquiv, LinearEquiv.trans_apply]
  rw [GradedLowering.bottomLayerSubTwoEquiv_natural
    (proj_comp_of_mapAntidiagSum hφ.comulHom.preserves hφ.graded) hφ.intertwines
    hreg.isTopLayerRegular hreg'.isTopLayerRegular x]
  exact Submodule.subquotientEquivOfComap_natural (by
    rw [LinearEquiv.coe_trans, LinearEquiv.coe_trans, comp_assoc,
      antidiagSubOneEquiv_natural 𝒜 ℬ hφ.comulHom.preserves hreg.shearExp.two_le,
      ← comp_assoc, hPT, comp_assoc]) _

end RegularNaturality
end ComulShearCore
end GradedAlgebra
