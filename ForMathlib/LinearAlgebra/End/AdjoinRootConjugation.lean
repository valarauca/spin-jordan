/-
Copyright (c) 2026 Spin-Jordan Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ForMathlib.LinearAlgebra.CyclicModule.RegularNorm
import ForMathlib.LinearAlgebra.End.Layer
import Mathlib.LinearAlgebra.Trace
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.RingTheory.TensorProduct.Basic

/-!
# Truncated-Polynomial Tensor-Product Lie–Group Conjugation

This file develops general conjugation isomorphisms on `AdjoinRoot (X ^ a) ⊗[R] B` and
`AdjoinRoot (X ^ a) ⊗[R] W` (uniformly for all `a : ℕ`, including `a = 0`):

* `AdjoinRoot.tensor_linearMap_ext`: uniqueness of linear maps out of `AdjoinRoot p ⊗[R] W`
  intertwining `(mulLeft R (root p)).rTensor W`.
* `AdjoinRoot.scaleLeftAlgHom`, `AdjoinRoot.scaleLeftAlgEquiv`,
  `AdjoinRoot.scaleLeftAlgEquiv_group_eq_lie`, `AlgEquiv.bottomLayerMulLeftEquiv`: algebra-level
  scaling conjugation for any `[CommRing B] [Algebra R B]` with `IsUnit (1 + y)`.
* `AdjoinRoot.scaleLeftLinearMap`, `AdjoinRoot.scaleLeftLinearEquiv`,
  `AdjoinRoot.tensorLieShift`, `AdjoinRoot.tensorGroupShift`,
  `AdjoinRoot.scaleLeftLinearEquiv_intertwine_group_lie`, `AdjoinRoot.bottomLayerGroupEquivLie`:
  arbitrary-module Lie–group conjugation and `BottomLayer` equivalence for any `[Module R W]` and
  `N : Module.End R W` with `IsUnit (1 + N)`.
-/

open scoped TensorProduct Polynomial

namespace Module.End

section TensorShifts

variable {R M₁ M₂ : Type*} [CommSemiring R]
  [AddCommMonoid M₁] [Module R M₁] [AddCommMonoid M₂] [Module R M₂]

/-- Lie-algebra tensor product `D₁ ⊗ 1 + 1 ⊗ D₂` on `M₁ ⊗[R] M₂`. -/
def lieTensor (D₁ : Module.End R M₁) (D₂ : Module.End R M₂) : Module.End R (M₁ ⊗[R] M₂) :=
  D₁.rTensor M₂ + D₂.lTensor M₁

/-- Group-algebra tensor product `D₁ ⊗ 1 + 1 ⊗ D₂ + D₁ ⊗ D₂` on `M₁ ⊗[R] M₂`. -/
def groupTensor (D₁ : Module.End R M₁) (D₂ : Module.End R M₂) : Module.End R (M₁ ⊗[R] M₂) :=
  lieTensor D₁ D₂ + TensorProduct.map D₁ D₂

@[simp] theorem groupTensor_zero_zero :
    groupTensor (0 : Module.End R M₁) (0 : Module.End R M₂) = 0 :=
  TensorProduct.ext' fun _ _ => by simp [groupTensor, lieTensor]

theorem one_add_groupTensor (D₁ : Module.End R M₁) (D₂ : Module.End R M₂) :
    1 + groupTensor D₁ D₂ = TensorProduct.map (1 + D₁) (1 + D₂) :=
  TensorProduct.ext' fun x y => by
    simp [groupTensor, lieTensor, TensorProduct.add_tmul, TensorProduct.tmul_add, add_assoc]

theorem comm_comp_lieTensor (D₁ : Module.End R M₁) (D₂ : Module.End R M₂) :
    (TensorProduct.comm R M₁ M₂).toLinearMap ∘ₗ lieTensor D₁ D₂ =
      lieTensor D₂ D₁ ∘ₗ (TensorProduct.comm R M₁ M₂).toLinearMap :=
  TensorProduct.ext' fun x y => by simp [lieTensor, add_comm]

theorem comm_comp_groupTensor (D₁ : Module.End R M₁) (D₂ : Module.End R M₂) :
    (TensorProduct.comm R M₁ M₂).toLinearMap ∘ₗ groupTensor D₁ D₂ =
      groupTensor D₂ D₁ ∘ₗ (TensorProduct.comm R M₁ M₂).toLinearMap :=
  TensorProduct.ext' fun x y => by simp [groupTensor, lieTensor, add_comm, add_left_comm]

theorem tensorMap_pow (A : Module.End R M₁) (B : Module.End R M₂) (n : ℕ) :
    TensorProduct.map A B ^ n = TensorProduct.map (A ^ n) (B ^ n) := by
  induction n with
  | zero => exact TensorProduct.ext' fun _ _ => rfl
  | succ n ih =>
    rw [pow_succ, ih, Module.End.mul_eq_comp]
    exact TensorProduct.ext' fun _ _ => rfl

section TensorMapComp

variable {M₁' M₂' : Type*} [AddCommMonoid M₁'] [Module R M₁']
  [AddCommMonoid M₂'] [Module R M₂']
  {D₁ : Module.End R M₁} {D₁' : Module.End R M₁'} {D₂ : Module.End R M₂} {D₂' : Module.End R M₂'}
  {f : M₁ →ₗ[R] M₁'} {g : M₂ →ₗ[R] M₂'} (hf : f ∘ₗ D₁ = D₁' ∘ₗ f) (hg : g ∘ₗ D₂ = D₂' ∘ₗ g)
include hf hg

theorem tensorMap_comp_lieTensor :
    TensorProduct.map f g ∘ₗ lieTensor D₁ D₂ = lieTensor D₁' D₂' ∘ₗ TensorProduct.map f g :=
  TensorProduct.ext' fun x y => by
    simp only [LinearMap.comp_apply, lieTensor, LinearMap.add_apply, LinearMap.rTensor_tmul,
      LinearMap.lTensor_tmul, map_add, TensorProduct.map_tmul]
    rw [show f (D₁ x) = D₁' (f x) from LinearMap.congr_fun hf x,
      show g (D₂ y) = D₂' (g y) from LinearMap.congr_fun hg y]

theorem tensorMap_comp_groupTensor :
    TensorProduct.map f g ∘ₗ groupTensor D₁ D₂ = groupTensor D₁' D₂' ∘ₗ TensorProduct.map f g := by
  rw [groupTensor, groupTensor, LinearMap.comp_add, LinearMap.add_comp,
    tensorMap_comp_lieTensor hf hg, ← TensorProduct.map_comp, ← TensorProduct.map_comp, hf, hg]

end TensorMapComp

end TensorShifts

theorem one_add_pow_sub_one_of_choose_eq_zero {R M : Type*} [Ring R]
    [AddCommGroup M] [Module R M] {n : ℕ} (hn : 1 ≤ n)
    (hchoose : ∀ k, 0 < k → k < n → (n.choose k : R) = 0) (D : Module.End R M) :
    (1 + D) ^ n - 1 = D ^ n := by
  have h := sub_one_pow_eq_pow_sub_one_of_choose_eq_zero (1 + D) hn
    (fun k hk0 hk => natCast_end_eq_zero_of_natCast_eq_zero (hchoose k hk0 hk))
  simpa [add_sub_cancel_left] using h.symm

theorem tensorMap_sub_one {R M₁ M₂ : Type*} [CommRing R] [AddCommGroup M₁] [Module R M₁]
    [AddCommGroup M₂] [Module R M₂] (f : Module.End R M₁) (g : Module.End R M₂) :
    TensorProduct.map f g - 1 = groupTensor (f - 1) (g - 1) :=
  (eq_sub_of_add_eq' <| (one_add_groupTensor (f - 1) (g - 1)).trans <| by
    rw [add_sub_cancel, add_sub_cancel]).symm

theorem groupTensor_pow_of_choose_eq_zero {R M₁ M₂ : Type*} [CommRing R]
    [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂]
    {n : ℕ} (hn : 1 ≤ n) (hchoose : ∀ k, 0 < k → k < n → (n.choose k : R) = 0)
    (D₁ : Module.End R M₁) (D₂ : Module.End R M₂) :
    groupTensor D₁ D₂ ^ n = groupTensor (D₁ ^ n) (D₂ ^ n) := by
  rw [← one_add_pow_sub_one_of_choose_eq_zero hn hchoose, one_add_groupTensor, tensorMap_pow,
    tensorMap_sub_one, one_add_pow_sub_one_of_choose_eq_zero hn hchoose,
    one_add_pow_sub_one_of_choose_eq_zero hn hchoose]

end Module.End

section TruncatedPolyConjugation

/-- The generator `root (X ^ a)` of `AdjoinRoot (X ^ a)` satisfies `x ^ a = 0` for all `a : ℕ`. -/
theorem AdjoinRoot.root_X_pow_pow (R : Type*) [CommRing R] (a : ℕ) :
    AdjoinRoot.root (Polynomial.X ^ a : R[X]) ^ a = 0 := by
  simpa [Polynomial.eval₂_X_pow] using AdjoinRoot.eval₂_root (Polynomial.X ^ a : R[X])

/-- The generator `root (X ^ a)` of `AdjoinRoot (X ^ a)` is nilpotent. -/
theorem AdjoinRoot.isNilpotent_root_X_pow (R : Type*) [CommRing R] (a : ℕ) :
    IsNilpotent (AdjoinRoot.root (Polynomial.X ^ a : R[X])) :=
  ⟨a, root_X_pow_pow R a⟩

/-- Two `R`-linear maps out of `AdjoinRoot p ⊗[R] W` that agree on `1 ⊗ₜ w` and intertwine
`(mulLeft R (root p)).rTensor W` with the same target endomorphism `T` are equal. -/
theorem AdjoinRoot.tensor_linearMap_ext {R W E : Type*} [CommRing R]
    [AddCommGroup W] [Module R W] [AddCommGroup E] [Module R E] {p : R[X]}
    {f g : AdjoinRoot p ⊗[R] W →ₗ[R] E} {T : Module.End R E}
    (h1 : ∀ w, f (1 ⊗ₜ[R] w) = g (1 ⊗ₜ[R] w))
    (hf : f ∘ₗ (LinearMap.mulLeft R (AdjoinRoot.root p)).rTensor W = T ∘ₗ f)
    (hg : g ∘ₗ (LinearMap.mulLeft R (AdjoinRoot.root p)).rTensor W = T ∘ₗ g) :
    f = g := by
  refine TensorProduct.ext' fun q w => ?_
  induction q using AdjoinRoot.induction_on with | _ u =>
  induction u using Polynomial.induction_on with
  | C r =>
    have hC : AdjoinRoot.mk p (Polynomial.C r) = r • (1 : AdjoinRoot p) := by
      rw [Algebra.smul_def, mul_one]
      rfl
    rw [hC, ← TensorProduct.smul_tmul', map_smul, map_smul, h1]
  | add u₁ u₂ h₁ h₂ => simp [map_add, TensorProduct.add_tmul, h₁, h₂]
  | monomial n r ih =>
    have hstep : AdjoinRoot.mk p (Polynomial.C r * Polynomial.X ^ (n + 1)) =
        AdjoinRoot.root p * AdjoinRoot.mk p (Polynomial.C r * Polynomial.X ^ n) := by
      rw [pow_succ', ← mul_assoc, mul_comm (Polynomial.C r), mul_assoc, map_mul]
      rfl
    rw [hstep]
    have h1' := LinearMap.congr_fun hf (AdjoinRoot.mk p (Polynomial.C r * Polynomial.X ^ n) ⊗ₜ w)
    have h2' := LinearMap.congr_fun hg (AdjoinRoot.mk p (Polynomial.C r * Polynomial.X ^ n) ⊗ₜ w)
    simp only [LinearMap.comp_apply, LinearMap.rTensor_tmul, LinearMap.mulLeft_apply] at h1' h2'
    rw [h1', ih, ← h2']

section LiftNoncomm

variable {R S : Type*} [CommRing R] [Semiring S] [Algebra R S]
  (p : R[X]) (x : S) (hx : Polynomial.aeval x p = 0)

/-- Lift `AdjoinRoot p →ₐ[R] S` into any (not necessarily commutative) `R`-algebra `[Semiring S]`
at a root `x : S` with `Polynomial.aeval x p = 0`. -/
noncomputable def AdjoinRoot.liftAlgHomNoncomm : AdjoinRoot p →ₐ[R] S :=
  let ψ : (R[X] ⧸ Ideal.span {p}) →ₐ[R] S :=
    Ideal.Quotient.liftₐ (Ideal.span {p}) (Polynomial.aeval x) fun q hq => by
      obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.mp hq
      rw [map_mul, hx, zero_mul]
  { toFun := fun z => ψ z
    map_one' := ψ.map_one
    map_mul' := fun z₁ z₂ => ψ.map_mul z₁ z₂
    map_zero' := ψ.map_zero
    map_add' := fun z₁ z₂ => ψ.map_add z₁ z₂
    commutes' := fun r => ψ.commutes r }

@[simp]
theorem AdjoinRoot.liftAlgHomNoncomm_root :
    liftAlgHomNoncomm p x hx (AdjoinRoot.root p) = x :=
  Polynomial.aeval_X x

end LiftNoncomm

section AlgConjugation

variable {R B : Type*} [CommRing R] [CommRing B] [Algebra R B]

/-- The `R`-algebra endomorphism of `AdjoinRoot (X ^ a) ⊗[R] B` scaling `root` by `u : B`. -/
noncomputable def AdjoinRoot.scaleLeftAlgHom (a : ℕ) (u : B) :
    AdjoinRoot (Polynomial.X ^ a : R[X]) ⊗[R] B →ₐ[R]
      AdjoinRoot (Polynomial.X ^ a : R[X]) ⊗[R] B :=
  Algebra.TensorProduct.lift
    (AdjoinRoot.liftAlgHom (Polynomial.X ^ a : R[X])
      (Algebra.ofId R (AdjoinRoot (Polynomial.X ^ a : R[X]) ⊗[R] B))
      (AdjoinRoot.root (Polynomial.X ^ a : R[X]) ⊗ₜ[R] u)
      (by
        rw [Polynomial.eval₂_X_pow, Algebra.TensorProduct.tmul_pow, root_X_pow_pow,
          TensorProduct.zero_tmul]))
    Algebra.TensorProduct.includeRight (fun _ _ => Commute.all _ _)

@[simp]
theorem AdjoinRoot.scaleLeftAlgHom_one_tmul (a : ℕ) (u b : B) :
    scaleLeftAlgHom a u (1 ⊗ₜ[R] b) = 1 ⊗ₜ[R] b := by
  simp [scaleLeftAlgHom]

@[simp]
theorem AdjoinRoot.scaleLeftAlgHom_tmul_root (a : ℕ) (u b : B) :
    scaleLeftAlgHom a u (AdjoinRoot.root (Polynomial.X ^ a : R[X]) ⊗ₜ[R] b) =
      AdjoinRoot.root (Polynomial.X ^ a : R[X]) ⊗ₜ[R] (u * b) := by
  have h : AdjoinRoot.root (Polynomial.X ^ a : R[X]) ⊗ₜ[R] b =
      (AdjoinRoot.root (Polynomial.X ^ a : R[X]) ⊗ₜ[R] (1 : B)) * (1 ⊗ₜ[R] b) := by
    simp [Algebra.TensorProduct.tmul_mul_tmul]
  rw [h, map_mul, scaleLeftAlgHom_one_tmul]
  simp [scaleLeftAlgHom, Algebra.TensorProduct.tmul_mul_tmul]

/-- The `R`-algebra automorphism of `AdjoinRoot (X ^ a) ⊗[R] B` scaling `root` by `u : Bˣ`. -/
noncomputable def AdjoinRoot.scaleLeftAlgEquiv (a : ℕ) (u : Bˣ) :
    AdjoinRoot (Polynomial.X ^ a : R[X]) ⊗[R] B ≃ₐ[R]
      AdjoinRoot (Polynomial.X ^ a : R[X]) ⊗[R] B :=
  AlgEquiv.ofAlgHom (scaleLeftAlgHom a u) (scaleLeftAlgHom a (u⁻¹ : Bˣ))
    (Algebra.TensorProduct.ext (AdjoinRoot.algHom_ext <| by simp) (AlgHom.ext fun b => by simp))
    (Algebra.TensorProduct.ext (AdjoinRoot.algHom_ext <| by simp) (AlgHom.ext fun b => by simp))

/-- On `AdjoinRoot (X ^ a) ⊗[R] B` with `IsUnit (1 + y)`, scaling `root` by `(1 + y)⁻¹` maps
`x ⊗ 1 + 1 ⊗ y + x ⊗ y` to `x ⊗ 1 + 1 ⊗ y`. -/
theorem AdjoinRoot.scaleLeftAlgEquiv_group_eq_lie (a : ℕ) {y : B} (hy : IsUnit (1 + y)) :
    scaleLeftAlgEquiv a hy.unit⁻¹
      (AdjoinRoot.root (Polynomial.X ^ a : R[X]) ⊗ₜ[R] (1 : B) +
        1 ⊗ₜ[R] y + AdjoinRoot.root (Polynomial.X ^ a : R[X]) ⊗ₜ[R] y) =
      AdjoinRoot.root (Polynomial.X ^ a : R[X]) ⊗ₜ[R] (1 : B) + 1 ⊗ₜ[R] y := by
  simp only [scaleLeftAlgEquiv, AlgEquiv.ofAlgHom_apply, map_add, scaleLeftAlgHom_tmul_root,
    scaleLeftAlgHom_one_tmul]
  rw [add_right_comm, ← TensorProduct.tmul_add, ← mul_add, hy.val_inv_mul]

/-- Any `R`-algebra equivalence induces a linear equivalence on left-multiplication bottom
layers. -/
def AlgEquiv.bottomLayerMulLeftEquiv {C D : Type*} [Ring C] [Algebra R C] [Ring D] [Algebra R D]
    (e : C ≃ₐ[R] D) (c : C) (k : ℕ) :
    Module.End.BottomLayer (LinearMap.mulLeft R c) k ≃ₗ[R]
      Module.End.BottomLayer (LinearMap.mulLeft R (e c)) k :=
  Module.End.BottomLayer.equiv e.toLinearEquiv (by ext z; simp [map_mul]) k

end AlgConjugation

section ModuleConjugation

variable {R W : Type*} [CommRing R] [AddCommGroup W] [Module R W]

/-- The Lie-algebra tensor shift `x ⊗ 1 + 1 ⊗ N` on `AdjoinRoot (X ^ a) ⊗[R] W`. -/
noncomputable abbrev AdjoinRoot.tensorLieShift (a : ℕ) (N : Module.End R W) :
    Module.End R (AdjoinRoot (Polynomial.X ^ a : R[X]) ⊗[R] W) :=
  Module.End.lieTensor (LinearMap.mulLeft R (AdjoinRoot.root (Polynomial.X ^ a : R[X]))) N

/-- The group-algebra tensor shift `x ⊗ 1 + 1 ⊗ N + x ⊗ N` on `AdjoinRoot (X ^ a) ⊗[R] W`. -/
noncomputable abbrev AdjoinRoot.tensorGroupShift (a : ℕ) (N : Module.End R W) :
    Module.End R (AdjoinRoot (Polynomial.X ^ a : R[X]) ⊗[R] W) :=
  Module.End.groupTensor (LinearMap.mulLeft R (AdjoinRoot.root (Polynomial.X ^ a : R[X]))) N

/-- `R`-linear endomorphism of `AdjoinRoot (X ^ a) ⊗[R] W` sending
`root ^ k ⊗ₜ w ↦ root ^ k ⊗ₜ (u ^ k) w`, uniformly for all `a : ℕ` and arbitrary `[Module R W]`. -/
noncomputable def AdjoinRoot.scaleLeftLinearMap (a : ℕ) (u : Module.End R W) :
    Module.End R (AdjoinRoot (Polynomial.X ^ a : R[X]) ⊗[R] W) :=
  let x : AdjoinRoot (Polynomial.X ^ a : R[X]) := AdjoinRoot.root (Polynomial.X ^ a : R[X])
  let T : Module.End R (AdjoinRoot (Polynomial.X ^ a : R[X]) ⊗[R] W) :=
    TensorProduct.map (LinearMap.mulLeft R x) u
  have hTpow : ∀ k : ℕ, T ^ k = TensorProduct.map (LinearMap.mulLeft R (x ^ k)) (u ^ k) := by
    intro k
    induction k with
    | zero => ext p w; simp
    | succ k ih =>
      rw [pow_succ, ih, Module.End.mul_eq_comp]
      ext p w
      simp [T, pow_succ, Module.End.mul_apply]
  let ψ := liftAlgHomNoncomm (Polynomial.X ^ a : R[X]) T (by
    rw [map_pow, Polynomial.aeval_X, hTpow a, root_X_pow_pow R a]
    simp)
  TensorProduct.lift
    { toFun := fun p => (ψ p).comp (TensorProduct.mk R _ W 1)
      map_add' := fun p₁ p₂ => by ext w; simp [map_add]
      map_smul' := fun r p => by ext w; simp [map_smul] }

@[simp]
theorem AdjoinRoot.scaleLeftLinearMap_one_tmul (a : ℕ) (u : Module.End R W) (w : W) :
    scaleLeftLinearMap a u (1 ⊗ₜ[R] w) = 1 ⊗ₜ[R] w := by
  simp [scaleLeftLinearMap]

theorem AdjoinRoot.scaleLeftLinearMap_comp_rTensor (a : ℕ) (u : Module.End R W) :
    scaleLeftLinearMap a u ∘ₗ
        (LinearMap.mulLeft R (AdjoinRoot.root (Polynomial.X ^ a : R[X]))).rTensor W =
      TensorProduct.map (LinearMap.mulLeft R (AdjoinRoot.root (Polynomial.X ^ a : R[X]))) u ∘ₗ
        scaleLeftLinearMap a u :=
  TensorProduct.ext' fun p w => by
    simp [scaleLeftLinearMap, Module.End.mul_apply]

theorem AdjoinRoot.scaleLeftLinearMap_comm_lTensor (a : ℕ) {u N : Module.End R W}
    (hcomm : Commute u N) :
    scaleLeftLinearMap a u ∘ₗ N.lTensor (AdjoinRoot (Polynomial.X ^ a : R[X])) =
      N.lTensor (AdjoinRoot (Polynomial.X ^ a : R[X])) ∘ₗ scaleLeftLinearMap a u := by
  let A := AdjoinRoot (Polynomial.X ^ a : R[X])
  let x : A := AdjoinRoot.root (Polynomial.X ^ a : R[X])
  refine tensor_linearMap_ext (T := TensorProduct.map (LinearMap.mulLeft R x) u)
    (fun w => by
      change scaleLeftLinearMap a u (1 ⊗ₜ[R] N w) = N.lTensor A (scaleLeftLinearMap a u (1 ⊗ₜ[R] w))
      simp) ?_ ?_
  · have hr : N.lTensor A ∘ₗ (LinearMap.mulLeft R x).rTensor W =
        (LinearMap.mulLeft R x).rTensor W ∘ₗ N.lTensor A := by ext p w; simp
    rw [LinearMap.comp_assoc, hr, ← LinearMap.comp_assoc, scaleLeftLinearMap_comp_rTensor,
      LinearMap.comp_assoc]
  · have hTN : N.lTensor A ∘ₗ TensorProduct.map (LinearMap.mulLeft R x) u =
        TensorProduct.map (LinearMap.mulLeft R x) u ∘ₗ N.lTensor A :=
      TensorProduct.ext' fun p w => by
        simp only [LinearMap.comp_apply, LinearMap.lTensor_tmul, TensorProduct.map_tmul,
          LinearMap.mulLeft_apply]
        exact congrArg ((x * p) ⊗ₜ[R] ·) (LinearMap.congr_fun hcomm.eq.symm w)
    rw [LinearMap.comp_assoc, scaleLeftLinearMap_comp_rTensor, ← LinearMap.comp_assoc, hTN,
      LinearMap.comp_assoc]

theorem AdjoinRoot.scaleLeftLinearMap_comp_map (a : ℕ) {u v : Module.End R W}
    (hcomm : Commute u v) :
    scaleLeftLinearMap a u ∘ₗ
        TensorProduct.map (LinearMap.mulLeft R (AdjoinRoot.root (Polynomial.X ^ a : R[X]))) v =
      TensorProduct.map (LinearMap.mulLeft R (AdjoinRoot.root (Polynomial.X ^ a : R[X]))) (u * v) ∘ₗ
        scaleLeftLinearMap a u := by
  let A := AdjoinRoot (Polynomial.X ^ a : R[X])
  let x : A := AdjoinRoot.root (Polynomial.X ^ a : R[X])
  have hdecomp : TensorProduct.map (LinearMap.mulLeft R x) v =
      (LinearMap.mulLeft R x).rTensor W ∘ₗ v.lTensor A := by ext q y; simp
  rw [hdecomp, ← LinearMap.comp_assoc, scaleLeftLinearMap_comp_rTensor, LinearMap.comp_assoc,
    scaleLeftLinearMap_comm_lTensor a hcomm, ← LinearMap.comp_assoc]
  congr 1
  ext q y
  rfl

/-- The `R`-linear automorphism of `AdjoinRoot (X ^ a) ⊗[R] W` scaling `root` by
`u : (Module.End R W)ˣ`. -/
noncomputable def AdjoinRoot.scaleLeftLinearEquiv (a : ℕ) (u : (Module.End R W)ˣ) :
    AdjoinRoot (Polynomial.X ^ a : R[X]) ⊗[R] W ≃ₗ[R]
      AdjoinRoot (Polynomial.X ^ a : R[X]) ⊗[R] W :=
  have hcomp : ∀ v₁ v₂ : Module.End R W, Commute v₁ v₂ → v₁ * v₂ = 1 →
      scaleLeftLinearMap a v₁ ∘ₗ scaleLeftLinearMap a v₂ = LinearMap.id := fun v₁ v₂ hc hm =>
    tensor_linearMap_ext
      (T := (LinearMap.mulLeft R (AdjoinRoot.root (Polynomial.X ^ a : R[X]))).rTensor W)
      (fun w => by simp)
      (by
        rw [LinearMap.comp_assoc, scaleLeftLinearMap_comp_rTensor, ← LinearMap.comp_assoc,
          scaleLeftLinearMap_comp_map a hc, hm, LinearMap.comp_assoc]
        rfl)
      (by simp)
  LinearEquiv.ofLinearMap (scaleLeftLinearMap a (u : Module.End R W))
    (scaleLeftLinearMap a (u⁻¹ : (Module.End R W)ˣ))
    (hcomp _ _ (by simp [Commute, SemiconjBy]) (Units.mul_inv u))
    (hcomp _ _ (by simp [Commute, SemiconjBy]) (Units.inv_mul u))

/-- Module-level Lie–group intertwining: for any `N : Module.End R W` with `IsUnit (1 + N)`,
`scaleLeftLinearEquiv a hN.unit⁻¹` conjugates `tensorGroupShift a N` to `tensorLieShift a N`. -/
theorem AdjoinRoot.scaleLeftLinearEquiv_intertwine_group_lie (a : ℕ) {N : Module.End R W}
    (hN : IsUnit (1 + N)) :
    (scaleLeftLinearEquiv a hN.unit⁻¹).toLinearMap ∘ₗ AdjoinRoot.tensorGroupShift a N =
      AdjoinRoot.tensorLieShift a N ∘ₗ (scaleLeftLinearEquiv a hN.unit⁻¹).toLinearMap := by
  let u : Module.End R W := (hN.unit⁻¹ : (Module.End R W)ˣ)
  have hcomm : Commute u N :=
    Commute.units_inv_left (Commute.add_left (Commute.one_left N) (Commute.refl N))
  change scaleLeftLinearMap a u ∘ₗ _ = _ ∘ₗ scaleLeftLinearMap a u
  rw [tensorGroupShift, tensorLieShift, Module.End.groupTensor, Module.End.lieTensor,
    LinearMap.comp_add, LinearMap.comp_add,
    scaleLeftLinearMap_comp_rTensor, scaleLeftLinearMap_comm_lTensor a hcomm,
    scaleLeftLinearMap_comp_map a hcomm, LinearMap.add_comp, add_right_comm, ← LinearMap.add_comp,
    ← TensorProduct.map_add_right]
  have hu : u + u * N = 1 := by
    rw [← mul_one_add, hN.val_inv_mul]
  rw [hu]
  rfl

/-- Canonical `BottomLayer` equivalence between `tensorGroupShift a N` and `tensorLieShift a N`
on `AdjoinRoot (X ^ a) ⊗[R] W` for any `N : Module.End R W` with `IsUnit (1 + N)`. -/
noncomputable def AdjoinRoot.bottomLayerGroupEquivLie (a : ℕ) {N : Module.End R W}
    (hN : IsUnit (1 + N)) (k : ℕ) :
    Module.End.BottomLayer (AdjoinRoot.tensorGroupShift a N) k ≃ₗ[R]
      Module.End.BottomLayer (AdjoinRoot.tensorLieShift a N) k :=
  Module.End.BottomLayer.equiv (scaleLeftLinearEquiv a hN.unit⁻¹)
    (scaleLeftLinearEquiv_intertwine_group_lie a hN) k

end ModuleConjugation

end TruncatedPolyConjugation

namespace Module.End

section PartialTrace

variable {R V₁ V₂ V₃ W ι : Type*} [CommRing R]
  [AddCommGroup V₁] [Module R V₁] [AddCommGroup V₂] [Module R V₂]
  [AddCommGroup V₃] [Module R V₃] [AddCommGroup W] [Module R W] [Fintype ι]

/-- Partial trace over a finite-basis tensor factor `W`: contracts `Φ : V₂ ⊗[R] W →ₗ[R] V₁ ⊗[R] W`
against a basis `b` of `W` to produce a linear map `V₂ →ₗ[R] V₁`. -/
noncomputable def partialTrace (b : Module.Basis ι R W)
    (Φ : V₂ ⊗[R] W →ₗ[R] V₁ ⊗[R] W) : V₂ →ₗ[R] V₁ :=
  ∑ i : ι, (TensorProduct.rid R V₁).toLinearMap ∘ₗ (b.coord i).lTensor V₁ ∘ₗ
    Φ ∘ₗ (TensorProduct.mk R V₂ W).flip (b i)

theorem partialTrace_comp_rTensor (b : Module.Basis ι R W)
    (Φ : V₂ ⊗[R] W →ₗ[R] V₁ ⊗[R] W) (A : V₃ →ₗ[R] V₂) :
    partialTrace b (Φ ∘ₗ A.rTensor W) = partialTrace b Φ ∘ₗ A :=
  LinearMap.ext fun v => by simp [partialTrace, LinearMap.sum_apply]

theorem rTensor_comp_partialTrace (b : Module.Basis ι R W)
    (A : V₁ →ₗ[R] V₃) (Φ : V₂ ⊗[R] W →ₗ[R] V₁ ⊗[R] W) :
    partialTrace b (A.rTensor W ∘ₗ Φ) = A ∘ₗ partialTrace b Φ :=
  LinearMap.ext fun v => by
    simp only [partialTrace, LinearMap.sum_apply, LinearMap.comp_apply, map_sum]
    refine Finset.sum_congr rfl fun i _ => LinearMap.congr_fun
      (TensorProduct.ext' fun _ _ => by simp :
        (TensorProduct.rid R V₃).toLinearMap ∘ₗ (b.coord i).lTensor V₃ ∘ₗ A.rTensor W =
          A ∘ₗ (TensorProduct.rid R V₁).toLinearMap ∘ₗ (b.coord i).lTensor V₁)
      (Φ (v ⊗ₜ[R] b i))

theorem partialTrace_comp_lTensor (b : Module.Basis ι R W)
    (Φ : V₂ ⊗[R] W →ₗ[R] V₁ ⊗[R] W) (A : Module.End R W) :
    partialTrace b (A.lTensor V₁ ∘ₗ Φ) = partialTrace b (Φ ∘ₗ A.lTensor V₂) := by
  have hl : ∀ i : ι, (TensorProduct.rid R V₁).toLinearMap ∘ₗ (b.coord i).lTensor V₁ ∘ₗ
      A.lTensor V₁ = ∑ j : ι, b.coord i (A (b j)) •
        ((TensorProduct.rid R V₁).toLinearMap ∘ₗ (b.coord j).lTensor V₁) := fun i =>
    TensorProduct.ext' fun v w => by
      simp only [LinearMap.comp_apply, LinearMap.lTensor_tmul, LinearEquiv.coe_toLinearMap,
        TensorProduct.rid_tmul, LinearMap.sum_apply, LinearMap.smul_apply]
      conv_lhs => rw [← b.sum_repr w]
      simp only [map_sum, map_smul, Finset.sum_smul, Module.Basis.coord_apply, smul_eq_mul,
        smul_smul, mul_comm]
  refine LinearMap.ext fun v => ?_
  simp only [partialTrace, LinearMap.sum_apply, LinearMap.comp_apply,
    ← LinearMap.comp_assoc, hl, LinearMap.smul_apply, LinearMap.lTensor_tmul,
    TensorProduct.mk_apply, LinearMap.flip_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  conv_rhs => rw [← b.sum_repr (A (b j))]
  simp only [TensorProduct.tmul_sum, TensorProduct.tmul_smul, map_sum, map_smul,
    Module.Basis.coord_apply]

theorem trace_partialTrace [Module.Free R V₁] [Module.Finite R V₁]
    (b : Module.Basis ι R W) (Φ : V₂ ⊗[R] W →ₗ[R] V₁ ⊗[R] W) (T : V₁ →ₗ[R] V₂) :
    LinearMap.trace R (V₁ ⊗[R] W) (Φ ∘ₗ T.rTensor W) =
      LinearMap.trace R V₁ (partialTrace b Φ ∘ₗ T) := by
  classical
  let bV := Module.Free.chooseBasis R V₁
  have hrepr : ∀ (i : ι) (j : Module.Free.ChooseBasisIndex R V₁) (z : V₁ ⊗[R] W),
      bV.repr ((TensorProduct.rid R V₁) ((b.coord i).lTensor V₁ z)) j =
        (bV.tensorProduct b).repr z (j, i) := fun i j z =>
    LinearMap.congr_fun (TensorProduct.ext' fun _ _ => by
      simp [Module.Basis.tensorProduct_repr_tmul_apply] :
      bV.coord j ∘ₗ (TensorProduct.rid R V₁).toLinearMap ∘ₗ (b.coord i).lTensor V₁ =
        (bV.tensorProduct b).coord (j, i)) z
  rw [LinearMap.trace_eq_matrix_trace R (bV.tensorProduct b),
    LinearMap.trace_eq_matrix_trace R bV, Matrix.trace, Matrix.trace]
  simp only [Matrix.diag_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [LinearMap.toMatrix_apply, LinearMap.comp_apply, partialTrace, LinearMap.sum_apply,
    map_sum, Finsupp.coe_finsetSum, Finset.sum_apply, Module.Basis.tensorProduct_apply,
    LinearMap.rTensor_tmul, LinearEquiv.coe_toLinearMap, LinearMap.flip_apply,
    TensorProduct.mk_apply]
  exact Finset.sum_congr rfl fun i _ => (hrepr i j _).symm

theorem partialTrace_intertwine_of_groupTensor (b : Module.Basis ι R W)
    {D₁ : Module.End R V₁} {D₂ : Module.End R V₂} {D_W : Module.End R W}
    (hW : IsUnit (1 + D_W)) {Φ : V₂ ⊗[R] W →ₗ[R] V₁ ⊗[R] W}
    (hΦ : Φ ∘ₗ groupTensor D₂ D_W = groupTensor D₁ D_W ∘ₗ Φ) :
    partialTrace b Φ ∘ₗ D₂ = D₁ ∘ₗ partialTrace b Φ := by
  let u : Module.End R W := (hW.unit⁻¹ : (Module.End R W)ˣ)
  have h1 : Φ ∘ₗ TensorProduct.map (1 + D₂) (1 + D_W) =
      TensorProduct.map (1 + D₁) (1 + D_W) ∘ₗ Φ := by
    rw [← one_add_groupTensor, ← one_add_groupTensor, LinearMap.comp_add, LinearMap.add_comp, hΦ]
    simp only [Module.End.one_eq_id, LinearMap.comp_id, LinearMap.id_comp]
  have hL : TensorProduct.map (1 + D₂) (1 + D_W) ∘ₗ u.lTensor V₂ = (1 + D₂).rTensor W := by
    rw [show TensorProduct.map (1 + D₂) (1 + D_W) = (1 + D₂).rTensor W ∘ₗ (1 + D_W).lTensor V₂ from
        TensorProduct.ext' fun _ _ => rfl,
      LinearMap.comp_assoc, ← LinearMap.lTensor_comp,
      show (1 + D_W) ∘ₗ u = LinearMap.id from hW.mul_val_inv, LinearMap.lTensor_id,
      LinearMap.comp_id]
  have hR : TensorProduct.map (1 + D₁) (1 + D_W) = (1 + D₁).rTensor W ∘ₗ (1 + D_W).lTensor V₁ :=
    TensorProduct.ext' fun _ _ => rfl
  have hm := congrArg (· ∘ₗ u.lTensor V₂) h1
  rw [LinearMap.comp_assoc, hL, hR, LinearMap.comp_assoc, LinearMap.comp_assoc] at hm
  have h3 := congrArg (partialTrace b) hm
  rw [partialTrace_comp_rTensor, rTensor_comp_partialTrace, partialTrace_comp_lTensor,
    LinearMap.comp_assoc, ← LinearMap.lTensor_comp,
    show u ∘ₗ (1 + D_W) = LinearMap.id from hW.val_inv_mul, LinearMap.lTensor_id,
    LinearMap.comp_id, LinearMap.comp_add, LinearMap.add_comp] at h3
  simp only [Module.End.one_eq_id, LinearMap.comp_id, LinearMap.id_comp] at h3
  exact add_left_cancel h3

end PartialTrace

end Module.End
