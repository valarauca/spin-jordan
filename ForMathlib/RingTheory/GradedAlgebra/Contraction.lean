/-
Copyright (c) 2026 Spin-Jordan Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ForMathlib.RingTheory.GradedAlgebra.Bialgebra
import Mathlib.RingTheory.Flat.Basic
import Mathlib.Algebra.Module.Projective

/-!
# Universal Signed Right Contraction, Injectivity Descent, and Cartier Additivity Defect

Universal signed right differential/contraction (`comulRightOne`, `contractRightMap`,
`contractRight`, naturality, graded right Leibniz rule), basis-contraction and projective retract
injectivity descent (`comulProjOf_injective_of_projective`), and `comulProjOf_add_defect`.
-/

open scoped DirectSum TensorProduct

namespace GradedAlgebra

section GradedCoalgebra
variable {R A B : Type*} [CommSemiring R] [AddCommMonoid A] [Module R A]
  (𝒜 : ℕ → Submodule R A) [DirectSum.Decomposition 𝒜] (Δ : A →ₗ[R] A ⊗[R] A)

/-- Universal signed right differential `A →ₗ[R] A ⊗[R] 𝒜 1`. -/
noncomputable def comulRightOne : A →ₗ[R] A ⊗[R] 𝒜 1 :=
  TensorProduct.map LinearMap.id (projSub 𝒜 1) ∘ₗ Δ

/-- Universal right contraction `A →ₗ[R] A` along `φ : 𝒜 1 →ₗ[R] R`. -/
noncomputable def contractRightMap (φ : 𝒜 1 →ₗ[R] R) : A →ₗ[R] A :=
  (TensorProduct.rid R A).toLinearMap ∘ₗ LinearMap.lTensor A φ ∘ₗ comulRightOne 𝒜 Δ

/-- Degree-`m` right contraction `𝒜 m →ₗ[R] 𝒜 (m - 1)` along `φ : 𝒜 1 →ₗ[R] R`. -/
noncomputable def contractRight (φ : 𝒜 1 →ₗ[R] R) (m : ℕ) : 𝒜 m →ₗ[R] 𝒜 (m - 1) :=
  (TensorProduct.rid R (𝒜 (m - 1))).toLinearMap ∘ₗ LinearMap.lTensor (𝒜 (m - 1)) φ ∘ₗ
    comulProjOf 𝒜 Δ m (m - 1) 1

theorem projSub_contractRightMap (φ : 𝒜 1 →ₗ[R] R) (a : ℕ) (z : A) :
    projSub 𝒜 a (contractRightMap 𝒜 Δ φ z) =
      (TensorProduct.rid R (𝒜 a)).toLinearMap
        (LinearMap.lTensor (𝒜 a) φ (projTensor 𝒜 𝒜 a 1 (Δ z))) := by
  simp only [contractRightMap, comulRightOne, LinearMap.comp_apply]
  exact TensorProduct.inductionOn (Δ z) (fun _ _ => by simp)
    (fun _ _ ha hb => by simp only [map_add, ha, hb])

/-- Naturality of `contractRightMap` under any graded coalgebra linear homomorphism. -/
theorem contractRightMap_natural [AddCommMonoid B] [Module R B]
    (ℬ : ℕ → Submodule R B) [DirectSum.Decomposition ℬ] (ΔB : B →ₗ[R] B ⊗[R] B)
    {F : A →ₗ[R] B} (hF : PreservesGrading 𝒜 ℬ F)
    (hcomul : TensorProduct.map F F ∘ₗ Δ = ΔB ∘ₗ F) (ψ : ℬ 1 →ₗ[R] R) :
    F ∘ₗ contractRightMap 𝒜 Δ (ψ ∘ₗ mapDeg 𝒜 ℬ F hF 1) =
      contractRightMap ℬ ΔB ψ ∘ₗ F :=
  LinearMap.ext fun x => by
    have hc : ΔB (F x) = TensorProduct.map F F (Δ x) := (LinearMap.congr_fun hcomul x).symm
    simp only [LinearMap.comp_apply, contractRightMap, comulRightOne, hc]
    refine TensorProduct.inductionOn (Δ x) (fun p q => by
      have hp := LinearMap.congr_fun (mapDeg_comp_projSub 𝒜 ℬ F hF 1) q
      simp only [LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.id_apply,
        LinearMap.lTensor_tmul, LinearEquiv.coe_toLinearMap, TensorProduct.rid_tmul,
        map_smul] at hp ⊢
      rw [hp]) (fun _ _ ha hb => by simp only [map_add, ha, hb])

/-- Graded coalgebra retract descent of `comulProjOf` injectivity. -/
theorem comulProjOf_injective_of_retract [AddCommMonoid B] [Module R B]
    (ℬ : ℕ → Submodule R B) [DirectSum.Decomposition ℬ] {ΔB : B →ₗ[R] B ⊗[R] B}
    {S : A →ₗ[R] B} {R' : B →ₗ[R] A} (hS : PreservesGrading 𝒜 ℬ S)
    (hR : PreservesGrading ℬ 𝒜 R') (hRS : R' ∘ₗ S = LinearMap.id)
    (hcomul : TensorProduct.map S S ∘ₗ Δ = ΔB ∘ₗ S) {m a b : ℕ}
    (hinjB : Function.Injective (comulProjOf ℬ ΔB m a b)) :
    Function.Injective (comulProjOf 𝒜 Δ m a b) := by
  have hS_inj : Function.Injective (mapDeg 𝒜 ℬ S hS m) :=
    Function.LeftInverse.injective (g := mapDeg ℬ 𝒜 R' hR m) fun x => Subtype.ext <| by
      simpa [LinearMap.comp_apply] using LinearMap.congr_fun hRS x.1
  have hcomp : Function.Injective
      (TensorProduct.map (mapDeg 𝒜 ℬ S hS a) (mapDeg 𝒜 ℬ S hS b) ∘ₗ comulProjOf 𝒜 Δ m a b) := by
    rw [comulProjOf_naturality 𝒜 ℬ Δ ΔB S hS hcomul m a b, LinearMap.coe_comp]
    exact hinjB.comp hS_inj
  exact Function.Injective.of_comp hcomp

end GradedCoalgebra

section SignedAlgebra
variable {R A B : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
  {𝒜 : ℕ → Submodule R A} {Δ : A →ₗ[R] A ⊗[R] A}

theorem IsGradedComulHom.contractRightMap_natural [DirectSum.Decomposition 𝒜]
    [Semiring B] [Algebra R B] {ℬ : ℕ → Submodule R B} [DirectSum.Decomposition ℬ]
    {ΔB : B →ₗ[R] B ⊗[R] B} {F : A →ₐ[R] B} (hF : IsGradedComulHom 𝒜 ℬ Δ ΔB F)
    (ψ : ℬ 1 →ₗ[R] R) :
    F.toLinearMap ∘ₗ contractRightMap 𝒜 Δ (ψ ∘ₗ mapDeg 𝒜 ℬ F.toLinearMap hF.preserves 1) =
      contractRightMap ℬ ΔB ψ ∘ₗ F.toLinearMap :=
  GradedAlgebra.contractRightMap_natural 𝒜 Δ ℬ ΔB hF.preserves hF.map_comul ψ

variable [GradedAlgebra 𝒜] {ε : R}

theorem pow_mem_graded_one (𝒜 : ℕ → Submodule R A) [SetLike.GradedMonoid 𝒜]
    {x : A} (hx : x ∈ 𝒜 1) (k : ℕ) : x ^ k ∈ 𝒜 k := by simpa using SetLike.pow_mem_graded k hx

theorem pow_mul_pow_mem_graded_one (𝒜 : ℕ → Submodule R A) [SetLike.GradedMonoid 𝒜]
    {x y : A} (hx : x ∈ 𝒜 1) (hy : y ∈ 𝒜 1) {a b m : ℕ} (h : a + b = m) : x ^ a * y ^ b ∈ 𝒜 m :=
  h ▸ SetLike.mul_mem_graded (pow_mem_graded_one 𝒜 hx a) (pow_mem_graded_one 𝒜 hy b)

theorem IsSignedComulRec.coe_contractRight_eq_contractRightMap
    (h : IsSignedComulRec 𝒜 Δ ε) (φ : 𝒜 1 →ₗ[R] R) (m : ℕ) (x : 𝒜 (m + 1)) :
    (contractRight 𝒜 Δ φ (m + 1) x : A) = contractRightMap 𝒜 Δ φ x.1 := by
  have hcomp : comulRightOne 𝒜 Δ x.1 =
      TensorProduct.map (𝒜 m).subtype LinearMap.id (comulProjOf 𝒜 Δ (m + 1) m 1 x) := by
    rw [comulRightOne, LinearMap.comp_apply, h.comul_eq_sum_comulProjOf (m + 1) x, map_sum,
      Finset.sum_eq_single 1 (fun j _ hne => ?_) (by simp)]
    · exact TensorProduct.inductionOn (comulProjOf 𝒜 Δ (m + 1) m 1 x)
        (fun _ q => by simp [projSub_of_mem 𝒜 q.2])
        (fun _ _ ha hb => by simp only [map_add, ha, hb])
    · exact TensorProduct.inductionOn (comulProjOf 𝒜 Δ (m + 1) (m + 1 - j) j x)
        (fun _ q => by simp [projSub_of_mem_ne 𝒜 q.2 hne])
        (fun _ _ ha hb => by simp only [map_add, ha, hb, add_zero])
  simp only [contractRightMap, contractRight, LinearMap.comp_apply, hcomp]
  exact TensorProduct.inductionOn (comulProjOf 𝒜 Δ (m + 1) m 1 x)
    (fun _ _ => by simp) (fun _ _ ha hb => by simp only [map_add, Submodule.coe_add, ha, hb])

theorem IsSignedComulRec.contractRightMap_algebraMap
    (h : IsSignedComulRec 𝒜 Δ ε) (φ : 𝒜 1 →ₗ[R] R) (r : R) :
    contractRightMap 𝒜 Δ φ (algebraMap R A r) = 0 := by
  simp [contractRightMap, comulRightOne, h.comul_algebraMap,
    projSub_of_mem_ne 𝒜 (SetLike.one_mem_graded 𝒜) (by omega : 0 ≠ 1)]

theorem IsSignedComulRec.contractRightMap_deg_one
    (h : IsSignedComulRec 𝒜 Δ ε) (φ : 𝒜 1 →ₗ[R] R) (x : 𝒜 1) :
    contractRightMap 𝒜 Δ φ x.1 = algebraMap R A (φ x) := by
  rw [← h.coe_contractRight_eq_contractRightMap φ 0 x]
  simp [contractRight, h.comulProjOf_zero_self 1 x, Algebra.algebraMap_eq_smul_one]

theorem IsSignedPrimitivelyGenerated.comulProjOf_mul_right_deg_one
    (h : IsSignedPrimitivelyGenerated 𝒜 Δ ε) (d : ℕ) (u : 𝒜 d) (z : 𝒜 1) :
    comulProjOf 𝒜 Δ (d + 1) d 1 ⟨u.1 * z.1, SetLike.mul_mem_graded u.2 z.2⟩ =
      u ⊗ₜ[R] z + ε • TensorProduct.map (mulRightShift 𝒜 z.2 d) LinearMap.id
        (comulProjOf 𝒜 Δ d (d - 1) 1 u) := by
  simp only [comulProjOf_apply]
  rw [h.projTensor_mul_right z.2 u.1 d 1, pow_one,
    show projTensor 𝒜 𝒜 d 0 (Δ u.1) = u ⊗ₜ[R] ⟨1, SetLike.one_mem_graded 𝒜⟩ from
      h.comulProjOf_self_zero d u, add_comm, TensorProduct.map_tmul, LinearMap.id_apply,
    show mulRightShift 𝒜 z.2 1 ⟨1, SetLike.one_mem_graded 𝒜⟩ = z from Subtype.ext (one_mul z.1)]

theorem IsSignedPrimitivelyGenerated.contractRightMap_mul_deg_one
    (h : IsSignedPrimitivelyGenerated 𝒜 Δ ε) (φ : 𝒜 1 →ₗ[R] R) (u : A) (z : 𝒜 1) :
    contractRightMap 𝒜 Δ φ (u * z.1) =
      ε • (contractRightMap 𝒜 Δ φ u * z.1) + u * algebraMap R A (φ z) := by
  refine DirectSum.Decomposition.inductionOn 𝒜
    (motive := fun u => contractRightMap 𝒜 Δ φ (u * z.1) =
      ε • (contractRightMap 𝒜 Δ φ u * z.1) + u * algebraMap R A (φ z))
    (by simp) (fun {d} u => ?_)
    (fun _ _ h₁ h₂ => by simp only [add_mul, map_add, smul_add, h₁, h₂]; abel_nf) u
  rw [← h.coe_contractRight_eq_contractRightMap φ d ⟨u.1 * z.1, SetLike.mul_mem_graded u.2 z.2⟩]
  change ((TensorProduct.rid R (𝒜 d)) (LinearMap.lTensor (𝒜 d) φ
    (comulProjOf 𝒜 Δ (d + 1) d 1 ⟨u.1 * z.1, SetLike.mul_mem_graded u.2 z.2⟩)) : A) = _
  rw [h.comulProjOf_mul_right_deg_one d u z, map_add, map_add, map_smul, map_smul,
    Submodule.coe_add, SetLike.val_smul, add_comm]
  refine congrArg₂ (· + ·) (congrArg (ε • ·) ?_) (by simp [Algebra.algebraMap_eq_smul_one,
    Algebra.mul_smul_comm])
  cases d with
  | zero =>
    obtain ⟨r, hr⟩ := Submodule.mem_one.mp (h.toIsSignedComulRec.zero_eq_one ▸ u.2 :
      u.1 ∈ (1 : Submodule R A))
    rw [← hr, h.toIsSignedComulRec.contractRightMap_algebraMap, zero_mul]
    simp [mulRightShift, mapDegShiftOne]
  | succ d =>
    rw [← h.toIsSignedComulRec.coe_contractRight_eq_contractRightMap φ d u]
    simp only [contractRight, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
    exact TensorProduct.inductionOn (comulProjOf 𝒜 Δ (d + 1) d 1 u)
      (fun _ _ => by
        simp [Algebra.smul_mul_assoc]
        rfl)
      (fun _ _ ha hb => by simp only [map_add, Submodule.coe_add, add_mul, ha, hb])

/-- Graded right Leibniz rule for universal right contraction `contractRightMap`. -/
theorem IsSignedPrimitivelyGenerated.contractRightMap_mul
    (h : IsSignedPrimitivelyGenerated 𝒜 Δ ε) (φ : 𝒜 1 →ₗ[R] R) (u : A) {k : ℕ} {v : A}
    (hv : v ∈ 𝒜 k) :
    contractRightMap 𝒜 Δ φ (u * v) =
      ε ^ k • (contractRightMap 𝒜 Δ φ u * v) + u * contractRightMap 𝒜 Δ φ v :=
  Submodule.pow_induction_on_left' (𝒜 1)
    (C := fun k v _ => ∀ u, contractRightMap 𝒜 Δ φ (u * v) =
      ε ^ k • (contractRightMap 𝒜 Δ φ u * v) + u * contractRightMap 𝒜 Δ φ v)
    (fun r u => by
      rw [pow_zero, one_smul, h.toIsSignedComulRec.contractRightMap_algebraMap, mul_zero, add_zero,
        Algebra.algebraMap_eq_smul_one, Algebra.mul_smul_comm, mul_one, map_smul,
        Algebra.mul_smul_comm, mul_one])
    (fun _ _ _ _ _ h₁ h₂ u => by simp only [mul_add, map_add, smul_add, h₁, h₂]; abel_nf)
    (fun y hy _ _ _ ih u => by
      rw [← mul_assoc, ih (u * y), h.contractRightMap_mul_deg_one φ u ⟨y, hy⟩, add_mul, smul_add,
        Algebra.smul_mul_assoc, smul_smul, ← pow_succ, ih y, mul_add,
        h.toIsSignedComulRec.contractRightMap_deg_one φ ⟨y, hy⟩, Algebra.mul_smul_comm,
        mul_assoc, mul_assoc, mul_assoc, add_assoc])
    (h.gen k ▸ hv) u

/-- Coassociative lifting: step-1 injectivity `(k + 1) → (k, 1)` lifts to all `(a + b) → (a, b)`
whenever `𝒜 1` is `R`-flat. -/
theorem IsSignedComulRec.comulProjOf_injective_of_step_one
    (h : IsSignedComulRec 𝒜 Δ ε) [Module.Flat R (𝒜 1)] {a b : ℕ}
    (hstep : ∀ k, a ≤ k → k < a + b → Function.Injective (comulProjOf 𝒜 Δ (k + 1) k 1)) :
    Function.Injective (comulProjOf 𝒜 Δ (a + b) a b) := by
  induction b with
  | zero =>
    intro x y hxy
    have h0 := congrArg (tensorZeroRightEquiv 𝒜 h.zero_eq_one a)
      ((h.comulProjOf_self_zero a x).symm.trans (hxy.trans (h.comulProjOf_self_zero a y)))
    exact Subtype.ext (by simpa [coe_tensorZeroRightEquiv_tmul] using congrArg Subtype.val h0)
  | succ b ih =>
    have hco : Function.Injective ((TensorProduct.assoc R (𝒜 a) (𝒜 b) (𝒜 1)).toLinearMap ∘ₗ
        TensorProduct.map (comulProjOf 𝒜 Δ (a + b) a b) LinearMap.id ∘ₗ
        comulProjOf 𝒜 Δ (a + b + 1) (a + b) 1) :=
      (TensorProduct.assoc R (𝒜 a) (𝒜 b) (𝒜 1)).injective.comp
        ((Module.Flat.rTensor_preserves_injective_linearMap (M := 𝒜 1) _
          (ih fun k hka hkb => hstep k hka (by omega))).comp
          (hstep (a + b) (Nat.le_add_right a b) (by omega)))
    rw [h.comulProjOf_coassoc a b 1, LinearMap.coe_comp] at hco
    exact Function.Injective.of_comp hco

/-- Combined projective retract descent + coassociative lifting for all bidegrees `(a, b)`. -/
theorem IsSignedComulRec.comulProjOf_injective_of_projective
    {M : Type*} [AddCommGroup M] [Module R M] [Module.Projective R M]
    [Semiring B] [Algebra R B] {ℬ : ℕ → Submodule R B} [GradedAlgebra ℬ]
    {ΔB : B →ₗ[R] B ⊗[R] B} (h : IsSignedComulRec 𝒜 Δ ε) [Module.Flat R (𝒜 1)]
    (mapS : (M →ₗ[R] (M →₀ R)) → A →ₐ[R] B) (mapR : ((M →₀ R) →ₗ[R] M) → B →ₐ[R] A)
    (hS : ∀ f, IsGradedComulHom 𝒜 ℬ Δ ΔB (mapS f))
    (hR : ∀ g, PreservesGrading ℬ 𝒜 (mapR g))
    (hRS : ∀ f g, g.comp f = LinearMap.id → (mapR g).comp (mapS f) = AlgHom.id R A)
    {a b : ℕ} (hstep : ∀ k, a ≤ k → k < a + b →
      Function.Injective (comulProjOf ℬ ΔB (k + 1) k 1)) :
    Function.Injective (comulProjOf 𝒜 Δ (a + b) a b) := by
  obtain ⟨s, hs⟩ := Module.Projective.out (R := R) (P := M)
  have hlin : (Finsupp.linearCombination R id).comp s = LinearMap.id := LinearMap.ext hs
  exact h.comulProjOf_injective_of_step_one fun k hka hkab =>
    comulProjOf_injective_of_retract 𝒜 Δ ℬ (S := (mapS s).toLinearMap)
      (R' := (mapR (Finsupp.linearCombination R id)).toLinearMap)
      (hS s).preserves (hR _) (congrArg AlgHom.toLinearMap (hRS s _ hlin))
      (hS s).map_comul (hstep k hka hkab)

/-- Degree-`(a + b) → (a + b - 1, 1)` formula on `x ^ a * y ^ b` for `ε = 1`. -/
theorem IsSignedPrimitivelyGenerated.comulProjOf_pow_mul_pow
    (h : IsSignedPrimitivelyGenerated 𝒜 Δ (1 : R)) (x y : 𝒜 1) (a b : ℕ) :
    comulProjOf 𝒜 Δ (a + b) (a + b - 1) 1 (projSub 𝒜 (a + b) (x.1 ^ a * y.1 ^ b)) =
      (a : R) • (projSub 𝒜 (a + b - 1) (x.1 ^ (a - 1) * y.1 ^ b) ⊗ₜ[R] x) +
      (b : R) • (projSub 𝒜 (a + b - 1) (x.1 ^ a * y.1 ^ (b - 1)) ⊗ₜ[R] y) := by
  have hshift : ∀ {d : ℕ} (_ : 1 ≤ d) (z : 𝒜 1) (w : A),
      mulRightShift 𝒜 z.2 d (projSub 𝒜 (d - 1) w) = projSub 𝒜 d (w * z.1)
    | 0, hd, _, _ => absurd hd (by omega)
    | d + 1, _, z, w => Subtype.ext (coe_projSub_mul_add_right 𝒜 z.2 w).symm
  have hstep : ∀ (d : ℕ) (w : A) (hw : w ∈ 𝒜 d) (z : 𝒜 1),
      comulProjOf 𝒜 Δ (d + 1) d 1 (projSub 𝒜 (d + 1) (w * z.1)) =
        projSub 𝒜 d w ⊗ₜ[R] z + TensorProduct.map (mulRightShift 𝒜 z.2 d) LinearMap.id
          (comulProjOf 𝒜 Δ d (d - 1) 1 (projSub 𝒜 d w)) := fun d w hw z => by
    simpa only [projSub_of_mem 𝒜 (SetLike.mul_mem_graded hw z.2), projSub_of_mem 𝒜 hw, one_smul]
      using h.comulProjOf_mul_right_deg_one d (projSub 𝒜 d w) z
  induction b with
  | zero =>
    have h0 : ∀ n : ℕ, comulProjOf 𝒜 Δ n (n - 1) 1 (projSub 𝒜 n (x.1 ^ n)) =
        (n : R) • (projSub 𝒜 (n - 1) (x.1 ^ (n - 1)) ⊗ₜ[R] x) := fun n => by
      induction n with
      | zero =>
        have h1 : Δ (1 : A) = 1 ⊗ₜ[R] 1 := by
          simpa [map_one] using h.toIsSignedComulRec.comul_algebraMap 1
        simp [comulProjOf_apply, projSub_of_mem 𝒜 (SetLike.one_mem_graded 𝒜), h1,
          projSub_of_mem_ne 𝒜 (SetLike.one_mem_graded 𝒜) (by omega : 0 ≠ 1)]
      | succ n ih =>
        rw [Nat.add_sub_cancel, pow_succ, hstep n (x.1 ^ n) (pow_mem_graded_one 𝒜 x.2 n) x, ih,
          map_smul, TensorProduct.map_tmul, LinearMap.id_apply]
        rcases n with _ | n
        · simp
        · rw [hshift (Nat.succ_pos n) x (x.1 ^ (n + 1 - 1)), Nat.add_sub_cancel, ← pow_succ,
            Nat.cast_succ (n + 1), add_smul, one_smul]
          exact add_comm _ _
    simpa [add_zero, pow_zero, mul_one] using h0 a
  | succ b ih =>
    have hmem : x.1 ^ a * y.1 ^ b ∈ 𝒜 (a + b) := pow_mul_pow_mem_graded_one 𝒜 x.2 y.2 rfl
    rw [show a + (b + 1) = a + b + 1 from rfl, Nat.add_sub_cancel, pow_succ, ← mul_assoc,
      hstep (a + b) _ hmem y, ih, map_add, map_smul, map_smul, TensorProduct.map_tmul,
      TensorProduct.map_tmul, LinearMap.id_apply, LinearMap.id_apply]
    have h1 : (a : R) • (mulRightShift 𝒜 y.2 (a + b)
        (projSub 𝒜 (a + b - 1) (x.1 ^ (a - 1) * y.1 ^ b)) ⊗ₜ[R] x) =
        (a : R) • (projSub 𝒜 (a + b) (x.1 ^ (a - 1) * (y.1 ^ b * y.1)) ⊗ₜ[R] x) := by
      cases a with | zero => simp | succ a => rw [hshift (by omega) y, mul_assoc]
    have h2 : (b : R) • (mulRightShift 𝒜 y.2 (a + b)
        (projSub 𝒜 (a + b - 1) (x.1 ^ a * y.1 ^ (b - 1))) ⊗ₜ[R] y) =
        (b : R) • (projSub 𝒜 (a + b) (x.1 ^ a * y.1 ^ b) ⊗ₜ[R] y) := by
      rcases b with _ | b
      · simp
      · rw [hshift (by omega) y, mul_assoc, ← pow_succ, Nat.add_sub_cancel]
    rw [h1, h2, Nat.add_sub_cancel, Nat.cast_succ, add_smul, one_smul, add_left_comm,
      add_comm (_ ⊗ₜ[R] y)]

end SignedAlgebra

/-- Basis-contraction criterion for degree-`(m + 1) → (m, 1)` comultiplication injectivity. -/
theorem comulProjOf_step_one_injective_of_contractRight {R A I J : Type*} [CommRing R]
    [DecidableEq I] [AddCommGroup A] [Module R A] {𝒜 : ℕ → Submodule R A}
    [DirectSum.Decomposition 𝒜] {Δ : A →ₗ[R] A ⊗[R] A} {m : ℕ}
    (B : Module.Basis I R (𝒜 (m + 1))) (Bm : Module.Basis J R (𝒜 m))
    (hdiag : ∀ s₀ : I, ∃ (φ : 𝒜 1 →ₗ[R] R) (t₀ : J) (c : R), IsUnit c ∧
      ∀ s : I, Bm.repr (contractRight 𝒜 Δ φ (m + 1) (B s)) t₀ = if s = s₀ then c else 0) :
    Function.Injective (comulProjOf 𝒜 Δ (m + 1) m 1) := by
  refine (injective_iff_map_eq_zero _).mpr fun x hx => B.repr.injective (Finsupp.ext fun s₀ => ?_)
  by_contra hc0
  simp only [map_zero, Finsupp.zero_apply] at hc0
  obtain ⟨φ, t₀, c, hc, hbasis⟩ := hdiag s₀
  have h0 : Bm.repr (contractRight 𝒜 Δ φ (m + 1) x) t₀ = 0 := by simp [contractRight, hx]
  rw [← B.linearCombination_repr x, Finsupp.linearCombination_apply, Finsupp.sum,
    map_sum, map_sum, Finsupp.finsetSum_apply] at h0
  simp only [map_smul, Finsupp.smul_apply, hbasis, smul_eq_mul, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finsupp.mem_support_iff.mpr hc0, ↓reduceIte] at h0
  exact hc0 (hc.mul_left_eq_zero.mp h0)

/-- Basis-free Cartier additivity defect in any `1`-signed primitively-generated graded algebra
over `[CommRing R]` with `IsShearExponent R n`. -/
theorem IsSignedPrimitivelyGenerated.comulProjOf_add_defect {R A : Type*} [CommRing R]
    {n : ℕ} (hexp : IsShearExponent R n) [Ring A] [Algebra R A]
    {𝒜 : ℕ → Submodule R A} [GradedAlgebra 𝒜] {Δ : A →ₗ[R] A ⊗[R] A}
    (h : IsSignedPrimitivelyGenerated 𝒜 Δ (1 : R)) (x y : 𝒜 1) :
    ⟨(x.1 + y.1) ^ (n - 1), pow_mem_graded_one 𝒜 (add_mem x.2 y.2) (n - 1)⟩ ⊗ₜ[R] (x + y) -
        ⟨x.1 ^ (n - 1), pow_mem_graded_one 𝒜 x.2 (n - 1)⟩ ⊗ₜ[R] x -
        ⟨y.1 ^ (n - 1), pow_mem_graded_one 𝒜 y.2 (n - 1)⟩ ⊗ₜ[R] y =
      comulProjOf 𝒜 Δ n (n - 1) 1
        ⟨∑ k ∈ Finset.Ico 1 n,
            ((-1 : R) ^ (k - 1) * Ring.inverse (k : R)) • (x.1 ^ (n - k) * y.1 ^ k),
          sum_mem fun _ hk => Submodule.smul_mem _ _ <| pow_mul_pow_mem_graded_one 𝒜 x.2 y.2
            (Nat.sub_add_cancel (le_of_lt (Finset.mem_Ico.mp hk).2))⟩ := by
  have hn := hexp.two_le
  have hcomm : Commute x.1 y.1 := by simpa [Commute, SemiconjBy] using h.gradedComm x.2 y.2
  let w (k : ℕ) : R := (-1 : R) ^ (k - 1) * Ring.inverse (k : R)
  let c (k : ℕ) : 𝒜 (n - 1) := (-1 : R) ^ k • projSub 𝒜 (n - 1) (x.1 ^ (n - 1 - k) * y.1 ^ k)
  have hpow : (⟨(x.1 + y.1) ^ (n - 1), pow_mem_graded_one 𝒜 (add_mem x.2 y.2) (n - 1)⟩ :
      𝒜 (n - 1)) = ∑ k ∈ Finset.range n, c k := Subtype.ext <| by
    dsimp only
    rw [add_comm x.1 y.1, hcomm.symm.add_pow, show n - 1 + 1 = n by omega, Submodule.coe_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    simp only [c, SetLike.val_smul, projSub_of_mem 𝒜 (pow_mul_pow_mem_graded_one 𝒜 x.2 y.2
      (a := n - 1 - k) (b := k) (m := n - 1) (Nat.sub_add_cancel (Nat.le_pred_of_lt
        (Finset.mem_range.mp hk)))),
      ← natCast_choose_sub_one_eq_neg_one_pow (by omega) (fun _ => hexp.choose_eq_zero)
        (Finset.mem_range.mp hk)]
    rw [Algebra.smul_def, ← map_natCast (algebraMap R A), Algebra.commutes,
      (hcomm.pow_pow (n - 1 - k) k).eq]
  have hc0 : c 0 = ⟨x.1 ^ (n - 1), pow_mem_graded_one 𝒜 x.2 (n - 1)⟩ := by
    simpa [c] using projSub_of_mem 𝒜 (pow_mem_graded_one 𝒜 x.2 (n - 1))
  have hcLast : c (n - 1) = ⟨y.1 ^ (n - 1), pow_mem_graded_one 𝒜 y.2 (n - 1)⟩ := by
    simpa [c, neg_one_pow_sub_one_eq_one (by omega) (fun _ => hexp.choose_eq_zero)] using
      projSub_of_mem 𝒜 (pow_mem_graded_one 𝒜 y.2 (n - 1))
  have hIco : ∑ k ∈ Finset.Ico 1 n, c k + c 0 = ∑ k ∈ Finset.range n, c k := by
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < n), add_comm]
  have hIco' : ∑ k ∈ Finset.Ico 1 n, c (k - 1) + c (n - 1) = ∑ k ∈ Finset.range n, c k := by
    rw [Finset.sum_Ico_eq_sum_range]
    simp [← Finset.sum_range_succ, Nat.sub_add_cancel (by omega : 1 ≤ n)]
  refine Eq.trans (b := comulProjOf 𝒜 Δ n (n - 1) 1
    (∑ k ∈ Finset.Ico 1 n, w k • projSub 𝒜 n (x.1 ^ (n - k) * y.1 ^ k))) ?_
    (congrArg (comulProjOf 𝒜 Δ n (n - 1) 1) <| Subtype.ext <| by
      simpa only [Submodule.coe_sum, SetLike.val_smul] using Finset.sum_congr rfl fun k hk => by
        rw [projSub_of_mem 𝒜 (pow_mul_pow_mem_graded_one 𝒜 x.2 y.2 (a := n - k) (b := k) (m := n)
          (Nat.sub_add_cancel (le_of_lt (Finset.mem_Ico.mp hk).2)))])
  have hterm : ∀ k ∈ Finset.Ico 1 n,
      comulProjOf 𝒜 Δ n (n - 1) 1 (w k • projSub 𝒜 n (x.1 ^ (n - k) * y.1 ^ k)) =
        c k ⊗ₜ[R] x + c (k - 1) ⊗ₜ[R] y := fun k hk => by
    simp only [Finset.mem_Ico] at hk
    have hnk : n - k + k = n := Nat.sub_add_cancel (by omega)
    have hcp := hnk ▸ h.comulProjOf_pow_mul_pow x y (n - k) k
    have hsub : ((n - k : ℕ) : R) = -(k : R) := eq_neg_of_add_eq_zero_left <| by
      rw [← Nat.cast_add, hnk, hexp.natCast_eq_zero]
    rw [map_smul, hcp, smul_add, smul_smul, smul_smul, hsub,
      show n - k - 1 = n - 1 - k by omega, show n - k = n - 1 - (k - 1) by omega]
    simp only [w, mul_neg, mul_assoc,
      Ring.inverse_mul_cancel (k : R) (hexp.isUnit_natCast (by omega) hk.2), mul_one,
      show -(-1 : R) ^ (k - 1) = (-1 : R) ^ k by
        rw [← neg_one_mul, ← pow_succ', Nat.sub_add_cancel hk.1], c, TensorProduct.smul_tmul']
  rw [map_sum, Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← TensorProduct.sum_tmul,
    ← TensorProduct.sum_tmul, hpow, TensorProduct.tmul_add,
    show (∑ k ∈ Finset.range n, c k) ⊗ₜ[R] x = _ by rw [← hIco],
    show (∑ k ∈ Finset.range n, c k) ⊗ₜ[R] y = _ by rw [← hIco'],
    TensorProduct.add_tmul, TensorProduct.add_tmul, hc0, hcLast]
  abel

section DegTwoTensor

variable {R A B : Type*} [CommRing R] [Ring A] [Algebra R A] [Ring B] [Algebra R B]
  {𝒜 : ℕ → Submodule R A} [GradedAlgebra 𝒜] {Δ : A →ₗ[R] A ⊗[R] A}
  {ℬ : ℕ → Submodule R B} [GradedAlgebra ℬ] {ΔB : B →ₗ[R] B ⊗[R] B}

/-- Degree-2 signed tensor identification `ker (comm - ε • 1) ≃ₗ[R] 𝒜 2` for any
`ε`-signed primitively-generated graded algebra over `[CommRing R]` with `IsUnit (2 : R)`,
unifying `Sym^2` (`ε = 1`), `⋀^2` (`ε = -1`), and `S̄^2` (`ε = 1`). -/
noncomputable def IsSignedPrimitivelyGenerated.tensorKerEquivDegTwo {ε : R}
    (h : IsSignedPrimitivelyGenerated 𝒜 Δ ε) (h2 : IsUnit (2 : R)) :
    ↥(LinearMap.ker ((TensorProduct.comm R (𝒜 1) (𝒜 1)).toLinearMap - ε • 1)) ≃ₗ[R] ↥(𝒜 2) := by
  let S := LinearMap.ker ((TensorProduct.comm R (𝒜 1) (𝒜 1)).toLinearMap - ε • 1)
  have h2inv : (↑h2.unit⁻¹ : R) * (2 : R) = 1 :=
    (congrArg ((↑h2.unit⁻¹ : R) * ·) h2.unit_spec).symm.trans h2.unit.inv_mul
  let fwd : ↥S →ₗ[R] ↥(𝒜 2) := (↑h2.unit⁻¹ : R) • (mulDeg 𝒜 1 1 ∘ₗ S.subtype)
  let inv : ↥(𝒜 2) →ₗ[R] ↥S := (comulProjOf 𝒜 Δ 2 1 1).codRestrict S fun x =>
    LinearMap.mem_ker.mpr <| by
      change TensorProduct.comm R (𝒜 1) (𝒜 1) (comulProjOf 𝒜 Δ 2 1 1 x) -
        ε • comulProjOf 𝒜 Δ 2 1 1 x = 0
      rw [h.toIsSignedComulRec.comulProjOf_swap h.eps_sq 2 1 1 x, mul_one, pow_one, sub_self]
  refine LinearEquiv.ofLinearMap fwd inv (LinearMap.ext fun x => ?_)
    (LinearMap.ext fun t => Subtype.ext ?_)
  · change (↑h2.unit⁻¹ : R) • (mulDeg 𝒜 1 1 (comulProjOf 𝒜 Δ 2 1 1 x)) = x
    have hm := LinearMap.congr_fun (h.mulDeg_comp_comulProjOf 1 1) x
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply] at hm
    rw [hm, show Nat.choose 2 1 • x = (2 : R) • x by
      rw [← Nat.cast_smul_eq_nsmul R]; rfl, smul_smul, h2inv, one_smul]
  · have hcm : comulProjOf 𝒜 Δ 2 1 1 ∘ₗ mulDeg 𝒜 1 1 =
        LinearMap.id + ε • (TensorProduct.comm R (𝒜 1) (𝒜 1)).toLinearMap :=
      TensorProduct.ext' fun u v => by
        simp only [LinearMap.comp_apply, mulDeg_tmul, comulProjOf_apply, LinearMap.add_apply,
          LinearMap.id_apply, LinearMap.smul_apply, LinearEquiv.coe_toLinearMap,
          TensorProduct.comm_tmul]
        rw [h.projTensor_mul_left u.2 v.1 1 1, pow_one,
          show projTensor 𝒜 𝒜 0 1 (Δ v.1) = ⟨1, SetLike.one_mem_graded 𝒜⟩ ⊗ₜ[R] v from
            h.comulProjOf_zero_self 1 v,
          show projTensor 𝒜 𝒜 1 0 (Δ v.1) = v ⊗ₜ[R] ⟨1, SetLike.one_mem_graded 𝒜⟩ from
            h.comulProjOf_self_zero 1 v,
          TensorProduct.map_tmul, TensorProduct.map_tmul, LinearMap.id_apply,
          show mulLeftShift 𝒜 u.2 1 ⟨1, SetLike.one_mem_graded 𝒜⟩ = u from
            Subtype.ext (mul_one u.1)]
    have ht : TensorProduct.comm R (𝒜 1) (𝒜 1) t.1 = ε • t.1 :=
      sub_eq_zero.mp (LinearMap.mem_ker.mp t.2)
    change comulProjOf 𝒜 Δ 2 1 1 ((↑h2.unit⁻¹ : R) • mulDeg 𝒜 1 1 t.1) = t.1
    rw [map_smul, ← LinearMap.comp_apply, hcm, LinearMap.add_apply, LinearMap.id_apply,
      LinearMap.smul_apply, LinearEquiv.coe_toLinearMap, ht, smul_smul, ← sq, h.eps_sq, one_smul,
      ← two_smul R t.1, smul_smul, h2inv, one_smul]

@[simp] theorem IsSignedPrimitivelyGenerated.tensorKerEquivDegTwo_apply {ε : R}
    (h : IsSignedPrimitivelyGenerated 𝒜 Δ ε) (h2 : IsUnit (2 : R))
    (t : ↥(LinearMap.ker ((TensorProduct.comm R (𝒜 1) (𝒜 1)).toLinearMap - ε • 1))) :
    h.tensorKerEquivDegTwo h2 t = (↑h2.unit⁻¹ : R) • mulDeg 𝒜 1 1 t.1 := by
  simp [tensorKerEquivDegTwo]

/-- Naturality of `tensorKerEquivDegTwo` under ANY grading-preserving algebra homomorphism
`F : A →ₐ[R] B` (no coalgebra-homomorphism hypothesis required). -/
theorem IsSignedPrimitivelyGenerated.tensorKerEquivDegTwo_natural {ε : R}
    (hA : IsSignedPrimitivelyGenerated 𝒜 Δ ε) (hB : IsSignedPrimitivelyGenerated ℬ ΔB ε)
    (h2 : IsUnit (2 : R)) (F : A →ₐ[R] B) (hF : PreservesGrading 𝒜 ℬ F) :
    (hB.tensorKerEquivDegTwo h2).toLinearMap ∘ₗ
        ((TensorProduct.map (mapDeg 𝒜 ℬ F.toLinearMap hF 1)
          (mapDeg 𝒜 ℬ F.toLinearMap hF 1)).domRestrict _).codRestrict
          (LinearMap.ker ((TensorProduct.comm R (ℬ 1) (ℬ 1)).toLinearMap - ε • 1))
          (fun t => LinearMap.mem_ker.mpr <| by
            change TensorProduct.comm R (ℬ 1) (ℬ 1)
              (TensorProduct.map (mapDeg 𝒜 ℬ F.toLinearMap hF 1)
                (mapDeg 𝒜 ℬ F.toLinearMap hF 1) t.1) -
              ε • TensorProduct.map (mapDeg 𝒜 ℬ F.toLinearMap hF 1)
                (mapDeg 𝒜 ℬ F.toLinearMap hF 1) t.1 = 0
            rw [← TensorProduct.map_comm,
              show TensorProduct.comm R (𝒜 1) (𝒜 1) t.1 = ε • t.1 from
                sub_eq_zero.mp (LinearMap.mem_ker.mp t.2),
              map_smul, sub_self]) =
      mapDeg 𝒜 ℬ F.toLinearMap hF 2 ∘ₗ (hA.tensorKerEquivDegTwo h2).toLinearMap :=
  LinearMap.ext fun t => by
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearMap.codRestrict_apply,
      LinearMap.domRestrict_apply, tensorKerEquivDegTwo_apply, map_smul]
    exact congrArg ((↑h2.unit⁻¹ : R) • ·)
      (LinearMap.congr_fun (mapDeg_comp_mulDeg 𝒜 ℬ F hF 1 1) t.1).symm

end DegTwoTensor

end GradedAlgebra
