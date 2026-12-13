/-
Copyright (c) 2026 Spin-Jordan Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Algebra.DirectSum.Decomposition
import Mathlib.Algebra.DirectSum.Internal
import Mathlib.LinearAlgebra.DirectSum.TensorProduct
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.RingTheory.GradedAlgebra.Basic
import Mathlib.RingTheory.GradedAlgebra.Homogeneous.Ideal
import TauCeti.RingTheory.GradedAlgebra.Homogeneous.Quotient
import TauCeti.RingTheory.GradedAlgebra.Quotient

/-!
# Degree Operations, Graded Tensor Splitting, Ideal Kernels, and Nilpotent Vanishing

General graded-module and graded-algebra operations over arbitrary grading indices `ι`:
* `GradedAlgebra.projSub`, `GradedAlgebra.mapDeg`, `GradedAlgebra.projTensor`, and
  `GradedAlgebra.gradedTensorEquiv` (+ naturality) for `[DirectSum.Decomposition]` modules.
* `GradedAlgebra.mulDeg`, `GradedAlgebra.mulProj`, and general degree-`d` left/right projection
  shift lemmas over `[Semiring A] [Algebra R A] [GradedAlgebra 𝒜]`.
* Homogeneous ideal kernels over `[Semiring A]` and graded quotient API (`quotientMkDeg`,
  `quotientPieceEquivOfDisjoint` + naturality, `quotientPiece_eq_pow_one`).
* Variable-exponent nilpotent vanishing (`List.prod_map_eq_zero_of_pow_eq_zero` and
  `Submodule.span_range_pow_eq_bot_of_pow_eq_zero`).
-/

open scoped DirectSum TensorProduct

section NilpotentVanishing

/-- Pigeonhole nilpotence in a commutative semiring with variable exponents `n : ι → ℕ`. -/
theorem List.prod_map_eq_zero_of_pow_eq_zero {ι A : Type*} [Fintype ι] [CommSemiring A]
    (n : ι → ℕ) (f : ι → A) (hf : ∀ i, f i ^ n i = 0) (l : List ι)
    (hl : ∑ i, (n i - 1) < l.length) : (l.map f).prod = 0 := by
  classical
  by_cases h0 : ∃ i, n i = 0
  · obtain ⟨i, hi⟩ := h0
    have h1 : (1 : A) = 0 := by simpa [hi] using hf i
    rw [← mul_one (l.map f).prod, h1, mul_zero]
  · push Not at h0
    have hlen : l.length = ∑ i : ι, (l : Multiset ι).count i := by
      rw [← Multiset.coe_card, ← Multiset.toFinset_sum_count_eq (l : Multiset ι)]
      exact Finset.sum_subset (Finset.subset_univ _) fun i _ hi =>
        Multiset.count_eq_zero.mpr (by simpa using hi)
    have hex : ∃ i : ι, n i ≤ (l : Multiset ι).count i := by
      by_contra hall; push Not at hall
      have hle : ∑ i : ι, (l : Multiset ι).count i ≤ ∑ i : ι, (n i - 1) :=
        Finset.sum_le_sum fun i _ => Nat.le_sub_one_of_lt (hall i)
      omega
    obtain ⟨i, hi⟩ := hex
    have hrep : Multiset.replicate (n i) i ≤ (l : Multiset ι) :=
      Multiset.le_iff_count.mpr fun j => by
        by_cases hji : j = i
        · subst hji; simpa using hi
        · simp [Multiset.count_replicate, Ne.symm hji]
    obtain ⟨t, ht⟩ := Multiset.le_iff_exists_add.mp hrep
    have hprod : ((l : Multiset ι).map f).prod = 0 := by
      rw [ht, Multiset.map_add, Multiset.prod_add, Multiset.map_replicate,
        Multiset.prod_replicate, hf i, zero_mul]
    simpa using hprod

/-- A power of the submodule spanned by a finite nilpotent family vanishes past `∑ i, (n i - 1)`. -/
theorem Submodule.span_range_pow_eq_bot_of_pow_eq_zero {ι R A : Type*} [Fintype ι]
    [CommSemiring R] [CommSemiring A] [Algebra R A] (n : ι → ℕ) (f : ι → A)
    (hf : ∀ i, f i ^ n i = 0) {m : ℕ} (hm : ∑ i, (n i - 1) < m) :
    Submodule.span R (Set.range f) ^ m = ⊥ := by
  rw [Submodule.span_pow, eq_bot_iff, Submodule.span_le]
  intro a ha
  obtain ⟨g, rfl⟩ := Set.mem_pow.mp ha
  choose idx hidx using fun k : Fin m => (g k).2
  have hmap : (List.ofFn fun k : Fin m => (g k : A)) = (List.ofFn idx).map f := by
    rw [List.map_ofFn]; exact congrArg List.ofFn (funext fun k => (hidx k).symm)
  rw [SetLike.mem_coe, Submodule.mem_bot, hmap]
  exact List.prod_map_eq_zero_of_pow_eq_zero n f hf (List.ofFn idx) (by simpa using hm)

end NilpotentVanishing

namespace GradedAlgebra

section DecompositionOps
variable {ι R M N P : Type*} [Semiring R]
  [AddCommMonoid M] [Module R M] (ℳ : ι → Submodule R M)
  [AddCommMonoid N] [Module R N] (𝒩 : ι → Submodule R N)
  [AddCommMonoid P] [Module R P] (𝒬 : ι → Submodule R P)

/-- Degree-`d` restriction of a degree-preserving linear map `F : M →ₗ[R] N`. -/
def mapDeg (F : M →ₗ[R] N) (hF : ∀ d, ∀ x ∈ ℳ d, F x ∈ 𝒩 d) (d : ι) : ℳ d →ₗ[R] 𝒩 d :=
  (F.domRestrict (ℳ d)).codRestrict (𝒩 d) fun x => hF d x.1 x.2

@[simp] theorem coe_mapDeg_apply (F : M →ₗ[R] N) (hF : ∀ d, ∀ x ∈ ℳ d, F x ∈ 𝒩 d)
    (d : ι) (x : ℳ d) : (mapDeg ℳ 𝒩 F hF d x : N) = F x.1 := rfl

@[simp] theorem mapDeg_id (d : ι) :
    mapDeg ℳ ℳ LinearMap.id (fun _ _ hx => hx) d = LinearMap.id := LinearMap.ext fun _ => rfl

@[simp] theorem mapDeg_comp (F : M →ₗ[R] N) (G : N →ₗ[R] P)
    (hF : ∀ d, ∀ x ∈ ℳ d, F x ∈ 𝒩 d) (hG : ∀ d, ∀ x ∈ 𝒩 d, G x ∈ 𝒬 d) (d : ι) :
    mapDeg 𝒩 𝒬 G hG d ∘ₗ mapDeg ℳ 𝒩 F hF d =
      mapDeg ℳ 𝒬 (G ∘ₗ F) (fun k x hx => hG k (F x) (hF k x hx)) d := LinearMap.ext fun _ => rfl

theorem mapDeg_congr {F G : M →ₗ[R] N} (h : F = G)
    (hF : ∀ d, ∀ x ∈ ℳ d, F x ∈ 𝒩 d) (hG : ∀ d, ∀ x ∈ ℳ d, G x ∈ 𝒩 d) (d : ι) :
    mapDeg ℳ 𝒩 F hF d = mapDeg ℳ 𝒩 G hG d := by subst h; rfl

section ProjSub
variable [DecidableEq ι] [DirectSum.Decomposition ℳ]

/-- Degree-`d` projection valued in `ℳ d`, for any `[DirectSum.Decomposition ℳ]`. -/
noncomputable def projSub (d : ι) : M →ₗ[R] ℳ d :=
  (DirectSum.component R ι (fun i => ℳ i) d).comp (DirectSum.decomposeLinearEquiv ℳ).toLinearMap

@[simp] theorem projSub_apply (d : ι) (x : M) :
    projSub ℳ d x = DirectSum.decompose ℳ x d := rfl

@[simp] theorem projSub_of_mem {d : ι} {x : M} (hx : x ∈ ℳ d) :
    projSub ℳ d x = ⟨x, hx⟩ := Subtype.ext (DirectSum.decompose_of_mem_same ℳ hx)

theorem projSub_of_mem_ne {i d : ι} {x : M} (hx : x ∈ ℳ i) (h : i ≠ d) :
    projSub ℳ d x = 0 := Subtype.ext (DirectSum.decompose_of_mem_ne ℳ hx h)

@[simp] theorem projSub_comp_subtype (d : ι) :
    projSub ℳ d ∘ₗ (ℳ d).subtype = LinearMap.id := LinearMap.ext fun x => projSub_of_mem ℳ x.2

theorem sum_projSub [∀ i (x : ℳ i), Decidable (x ≠ 0)] (x : M) :
    ∑ i ∈ (DirectSum.decompose ℳ x).support, (projSub ℳ i x : M) = x := by
  simpa using DirectSum.sum_support_decompose ℳ x

theorem mapDeg_comp_projSub [DirectSum.Decomposition 𝒩]
    (F : M →ₗ[R] N) (hF : ∀ d, ∀ x ∈ ℳ d, F x ∈ 𝒩 d) (d : ι) :
    mapDeg ℳ 𝒩 F hF d ∘ₗ projSub ℳ d = projSub 𝒩 d ∘ₗ F := by
  have hcomp : (mapDeg ℳ 𝒩 F hF d ∘ₗ projSub ℳ d) ∘ₗ
      (DirectSum.decomposeLinearEquiv ℳ).symm.toLinearMap =
      (projSub 𝒩 d ∘ₗ F) ∘ₗ (DirectSum.decomposeLinearEquiv ℳ).symm.toLinearMap := by
    refine DirectSum.linearMap_ext R fun i => LinearMap.ext fun x => ?_
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, DirectSum.decomposeLinearEquiv_symm_lof]
    by_cases hid : i = d
    · subst hid; rw [projSub_of_mem ℳ x.2, projSub_of_mem 𝒩 (hF i x.1 x.2)]; rfl
    · simp [projSub_of_mem_ne ℳ x.2 hid, projSub_of_mem_ne 𝒩 (hF i x.1 x.2) hid]
  exact LinearMap.ext fun x => by
    simpa using LinearMap.congr_fun hcomp (DirectSum.decomposeLinearEquiv ℳ x)

end ProjSub
end DecompositionOps

section AlgebraOps
variable {ι R A B : Type*} [CommSemiring R]
  [Semiring A] [Algebra R A] (𝒜 : ι → Submodule R A)
  [Semiring B] [Algebra R B] (ℬ : ι → Submodule R B)

/-- Multiplication of homogeneous elements `𝒜 d₁ ⊗[R] 𝒜 d₂ →ₗ[R] 𝒜 (d₁ + d₂)`. -/
noncomputable def mulDeg [Add ι] [SetLike.GradedMul 𝒜] (d₁ d₂ : ι) :
    𝒜 d₁ ⊗[R] 𝒜 d₂ →ₗ[R] 𝒜 (d₁ + d₂) :=
  TensorProduct.lift (LinearMap.mk₂ R (fun x y => ⟨x.1 * y.1, SetLike.mul_mem_graded x.2 y.2⟩)
    (fun _ _ _ => Subtype.ext (add_mul _ _ _)) (fun _ _ _ => Subtype.ext (smul_mul_assoc _ _ _))
    (fun _ _ _ => Subtype.ext (mul_add _ _ _)) (fun _ _ _ => Subtype.ext (mul_smul_comm _ _ _)))

@[simp] theorem mulDeg_tmul [Add ι] [SetLike.GradedMul 𝒜] (d₁ d₂ : ι) (x : 𝒜 d₁) (y : 𝒜 d₂) :
    mulDeg 𝒜 d₁ d₂ (x ⊗ₜ[R] y) = ⟨x.1 * y.1, SetLike.mul_mem_graded x.2 y.2⟩ := rfl

theorem mapDeg_comp_mulDeg [Add ι] [SetLike.GradedMul 𝒜] [SetLike.GradedMul ℬ]
    (F : A →ₐ[R] B) (hF : ∀ d, ∀ x ∈ 𝒜 d, F x ∈ ℬ d) (d₁ d₂ : ι) :
    mapDeg 𝒜 ℬ F.toLinearMap hF (d₁ + d₂) ∘ₗ mulDeg 𝒜 d₁ d₂ =
      mulDeg ℬ d₁ d₂ ∘ₗ
        TensorProduct.map (mapDeg 𝒜 ℬ F.toLinearMap hF d₁) (mapDeg 𝒜 ℬ F.toLinearMap hF d₂) :=
  TensorProduct.ext' fun x y => Subtype.ext (map_mul F x.1 y.1)

section GradedAlgOps
variable [DecidableEq ι] [AddMonoid ι] [GradedAlgebra 𝒜]

@[simp] theorem coe_projSub_eq_proj (d : ι) (x : A) :
    (projSub 𝒜 d x : A) = GradedAlgebra.proj 𝒜 d x := rfl

/-- Homogeneous multiplication projected to target degree `m`. -/
noncomputable def mulProj (d₁ d₂ m : ι) : 𝒜 d₁ ⊗[R] 𝒜 d₂ →ₗ[R] 𝒜 m :=
  projSub 𝒜 m ∘ₗ LinearMap.mul' R A ∘ₗ TensorProduct.map (𝒜 d₁).subtype (𝒜 d₂).subtype

@[simp] theorem mulProj_tmul (d₁ d₂ m : ι) (x : 𝒜 d₁) (y : 𝒜 d₂) :
    mulProj 𝒜 d₁ d₂ m (x ⊗ₜ[R] y) = projSub 𝒜 m (x.1 * y.1) := rfl

@[simp] theorem mulProj_add (d₁ d₂ : ι) : mulProj 𝒜 d₁ d₂ (d₁ + d₂) = mulDeg 𝒜 d₁ d₂ :=
  TensorProduct.ext' fun x y => projSub_of_mem 𝒜 (SetLike.mul_mem_graded x.2 y.2)

theorem mulProj_eq_ofEq_comp_mulDeg {d₁ d₂ m : ι} (h : d₁ + d₂ = m) :
    mulProj 𝒜 d₁ d₂ m = (LinearEquiv.ofEq _ _ (congrArg 𝒜 h)).toLinearMap ∘ₗ mulDeg 𝒜 d₁ d₂ := by
  subst h; exact TensorProduct.ext' fun x y => by simp

/-- Left-multiplication by a degree-`d` element kills degree `m` whenever `∀ j, d + j ≠ m`. -/
theorem projSub_mul_eq_zero_of_forall_ne_left {d m : ι} {y : A} (hy : y ∈ 𝒜 d)
    (h : ∀ j, d + j ≠ m) (u : A) : projSub 𝒜 m (y * u) = 0 := by
  classical
  rw [← sum_projSub 𝒜 u, Finset.mul_sum, map_sum]
  exact Finset.sum_eq_zero fun j _ =>
    projSub_of_mem_ne 𝒜 (SetLike.mul_mem_graded hy (projSub 𝒜 j u).2) (h j)

/-- Right-multiplication by a degree-`d` element kills degree `m` whenever `∀ j, j + d ≠ m`. -/
theorem projSub_mul_eq_zero_of_forall_ne_right {d m : ι} {y : A} (hy : y ∈ 𝒜 d)
    (h : ∀ j, j + d ≠ m) (u : A) : projSub 𝒜 m (u * y) = 0 := by
  classical
  rw [← sum_projSub 𝒜 u, Finset.sum_mul, map_sum]
  exact Finset.sum_eq_zero fun j _ =>
    projSub_of_mem_ne 𝒜 (SetLike.mul_mem_graded (projSub 𝒜 j u).2 hy) (h j)

/-- Left degree-`d` projection shift under `[IsLeftCancelAdd ι]`. -/
theorem coe_projSub_mul_add_left [IsLeftCancelAdd ι] {d k : ι} {y : A} (hy : y ∈ 𝒜 d) (u : A) :
    (projSub 𝒜 (d + k) (y * u) : A) = y * (projSub 𝒜 k u : A) := by
  simpa [projSub_apply, DirectSum.decompose_mul, DirectSum.decompose_of_mem 𝒜 hy] using
    DirectSum.coe_of_mul_apply_aux 𝒜 ⟨y, hy⟩ (DirectSum.decompose 𝒜 u) (fun _ => add_right_inj d)

/-- Right degree-`d` projection shift under `[IsRightCancelAdd ι]`. -/
theorem coe_projSub_mul_add_right [IsRightCancelAdd ι] {d k : ι} {y : A} (hy : y ∈ 𝒜 d) (u : A) :
    (projSub 𝒜 (k + d) (u * y) : A) = (projSub 𝒜 k u : A) * y := by
  simpa [projSub_apply, DirectSum.decompose_mul, DirectSum.decompose_of_mem 𝒜 hy] using
    DirectSum.coe_mul_of_apply_aux 𝒜 (DirectSum.decompose 𝒜 u) ⟨y, hy⟩ (fun _ => add_left_inj d)

end GradedAlgOps

section NatShifts
variable (𝒜 : ℕ → Submodule R A) [GradedAlgebra 𝒜] {d m : ℕ} {y : A}

theorem projSub_mul_eq_zero_of_lt_left (hy : y ∈ 𝒜 d) (hm : m < d) (u : A) :
    projSub 𝒜 m (y * u) = 0 :=
  projSub_mul_eq_zero_of_forall_ne_left 𝒜 hy (fun _ => by omega) u

theorem projSub_mul_eq_zero_of_lt_right (hy : y ∈ 𝒜 d) (hm : m < d) (u : A) :
    projSub 𝒜 m (u * y) = 0 :=
  projSub_mul_eq_zero_of_forall_ne_right 𝒜 hy (fun _ => by omega) u

end NatShifts
end AlgebraOps

section TensorSplitting
variable {ι₁ ι₂ R M N M' N' : Type*} [CommSemiring R]
  [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]
  [AddCommMonoid M'] [Module R M'] [AddCommMonoid N'] [Module R N']

section ProjTensor
variable [DecidableEq ι₁] [DecidableEq ι₂]
  (ℳ : ι₁ → Submodule R M) (𝒩 : ι₂ → Submodule R N)
  [DirectSum.Decomposition ℳ] [DirectSum.Decomposition 𝒩]

/-- Bidegree `(d₁, d₂)` projection on a tensor product of graded modules. -/
noncomputable def projTensor (d₁ : ι₁) (d₂ : ι₂) : M ⊗[R] N →ₗ[R] ℳ d₁ ⊗[R] 𝒩 d₂ :=
  TensorProduct.map (projSub ℳ d₁) (projSub 𝒩 d₂)

@[simp] theorem projTensor_tmul (d₁ : ι₁) (d₂ : ι₂) (x : M) (y : N) :
    projTensor ℳ 𝒩 d₁ d₂ (x ⊗ₜ[R] y) = projSub ℳ d₁ x ⊗ₜ[R] projSub 𝒩 d₂ y := rfl

theorem mapDeg_comp_projTensor
    (ℳ' : ι₁ → Submodule R M') (𝒩' : ι₂ → Submodule R N')
    [DirectSum.Decomposition ℳ'] [DirectSum.Decomposition 𝒩']
    (F : M →ₗ[R] M') (G : N →ₗ[R] N')
    (hF : ∀ d, ∀ x ∈ ℳ d, F x ∈ ℳ' d) (hG : ∀ d, ∀ y ∈ 𝒩 d, G y ∈ 𝒩' d)
    (d₁ : ι₁) (d₂ : ι₂) :
    TensorProduct.map (mapDeg ℳ ℳ' F hF d₁) (mapDeg 𝒩 𝒩' G hG d₂) ∘ₗ projTensor ℳ 𝒩 d₁ d₂ =
      projTensor ℳ' 𝒩' d₁ d₂ ∘ₗ TensorProduct.map F G :=
  TensorProduct.ext' fun x y => by
    simpa [projTensor] using congrArg₂ (TensorProduct.tmul R)
      (LinearMap.congr_fun (mapDeg_comp_projSub ℳ ℳ' F hF d₁) x)
      (LinearMap.congr_fun (mapDeg_comp_projSub 𝒩 𝒩' G hG d₂) y)

end ProjTensor

section GradedTensorEquiv
variable {P : Type*} [AddCommMonoid P] [Module R P]
  (ℳ : ℕ → Submodule R M) (𝒩 : ℕ → Submodule R N) (𝒬 : ℕ → Submodule R P)
  [DirectSum.Decomposition ℳ] [DirectSum.Decomposition 𝒩] [DirectSum.Decomposition 𝒬]
  (e : P ≃ₗ[R] M ⊗[R] N)
  (hinv : ∀ d₁ d₂ (x : ℳ d₁) (y : 𝒩 d₂), e.symm (x.1 ⊗ₜ[R] y.1) ∈ 𝒬 (d₁ + d₂))

/-- Degree-`m` direct-sum splitting induced by any linear equivalence `e : P ≃ₗ[R] M ⊗[R] N`
between `ℕ`-graded modules whose inverse sends `ℳ d₁ ⊗ 𝒩 d₂` into `𝒬 (d₁ + d₂)`. -/
noncomputable def gradedTensorEquiv (m : ℕ) :
    𝒬 m ≃ₗ[R] ⨁ j : Fin (m + 1), ℳ j.1 ⊗[R] 𝒩 (m - j.1) := by
  let fwdAux : M ⊗[R] N →ₗ[R] ⨁ j : Fin (m + 1), ℳ j.1 ⊗[R] 𝒩 (m - j.1) :=
    ∑ j : Fin (m + 1), (DirectSum.lof R (Fin (m + 1)) (fun k => ℳ k.1 ⊗[R] 𝒩 (m - k.1)) j).comp
      (projTensor ℳ 𝒩 j.1 (m - j.1))
  let bwd : (⨁ j : Fin (m + 1), ℳ j.1 ⊗[R] 𝒩 (m - j.1)) →ₗ[R] 𝒬 m :=
    DirectSum.toModule R (Fin (m + 1)) (𝒬 m) fun j =>
      let g := e.symm.toLinearMap ∘ₗ TensorProduct.map (ℳ j.1).subtype (𝒩 (m - j.1)).subtype
      g.codRestrict (𝒬 m) fun z => TensorProduct.inductionOn (motive := fun z => g z ∈ 𝒬 m) z
        (fun x y => by
          have hm : j.1 + (m - j.1) = m := Nat.add_sub_of_le (Nat.le_of_lt_succ j.2)
          simpa [g, hm] using hinv j.1 (m - j.1) x y)
        (fun _ _ h₁ h₂ => by rw [map_add]; exact add_mem h₁ h₂)
  refine LinearEquiv.ofLinearMap (fwdAux ∘ₗ e.toLinearMap ∘ₗ (𝒬 m).subtype) bwd ?_ ?_
  · refine DirectSum.linearMap_ext R fun j => TensorProduct.ext' fun x y => DFinsupp.ext fun k => ?_
    dsimp only [LinearMap.comp_apply, LinearMap.id_apply, fwdAux, bwd]
    rw [DirectSum.toModule_lof]
    simp only [LinearMap.codRestrict_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
      TensorProduct.map_tmul, Submodule.coe_subtype, LinearEquiv.apply_symm_apply,
      LinearMap.coe_sum, Finset.sum_apply, projTensor_tmul, DirectSum.lof_eq_of]
    rw [DirectSum.apply_eq_component R, map_sum, Finset.sum_eq_single k (fun i _ hik => by
      rw [← DirectSum.apply_eq_component R]; exact DirectSum.of_eq_of_ne i k _ hik.symm)
      (by simp), ← DirectSum.apply_eq_component R, DirectSum.of_eq_same]
    by_cases hkj : k = j
    · subst hkj; simp [projSub_of_mem ℳ x.2, projSub_of_mem 𝒩 y.2]
    · rw [projSub_of_mem_ne ℳ x.2 (fun h => hkj (Fin.ext h.symm)), TensorProduct.zero_tmul,
        DirectSum.of_eq_of_ne j k _ hkj]
  · let Θ : M ⊗[R] N ≃ₗ[R] ⨁ p : ℕ × ℕ, ℳ p.1 ⊗[R] 𝒩 p.2 :=
      (TensorProduct.congr (DirectSum.decomposeLinearEquiv ℳ)
        (DirectSum.decomposeLinearEquiv 𝒩)).trans
        (TensorProduct.directSum R R (fun i => ℳ i) (fun j => 𝒩 j))
    have hprojEq : (projSub 𝒬 m ∘ₗ e.symm.toLinearMap) ∘ₗ Θ.symm.toLinearMap =
        (bwd ∘ₗ fwdAux) ∘ₗ Θ.symm.toLinearMap := by
      refine DirectSum.linearMap_ext R fun ⟨d₁, d₂⟩ => TensorProduct.ext' fun x y => ?_
      have hΘ : Θ.symm (DirectSum.lof R (ℕ × ℕ) (fun p => ℳ p.1 ⊗[R] 𝒩 p.2) (d₁, d₂)
          (x ⊗ₜ[R] y)) = x.1 ⊗ₜ[R] y.1 := by
        simp [Θ, TensorProduct.directSum_symm_lof_tmul, DirectSum.decomposeLinearEquiv_symm_lof]
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, hΘ, fwdAux, LinearMap.coe_sum,
        Finset.sum_apply, map_sum]
      by_cases hsum : d₁ + d₂ = m
      · rw [Finset.sum_eq_single (⟨d₁, by omega⟩ : Fin (m + 1))]
        · have hd₂ : m - d₁ = d₂ := by omega
          subst hd₂; refine Subtype.ext ?_
          simp [bwd, projTensor_tmul, projSub_of_mem ℳ x.2, projSub_of_mem 𝒩 y.2,
            projSub_of_mem 𝒬 (hsum ▸ hinv d₁ (m - d₁) x y)]
        · intro j _ hne
          simp [projTensor_tmul, projSub_of_mem_ne ℳ x.2 (fun h => hne (Fin.ext h.symm))]
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [projSub_of_mem_ne 𝒬 (hinv d₁ d₂ x y) hsum, Finset.sum_eq_zero]
        intro j _
        by_cases h1 : d₁ = j.1
        · simp [projTensor_tmul, projSub_of_mem_ne 𝒩 y.2 (by omega : d₂ ≠ m - j.1)]
        · simp [projTensor_tmul, projSub_of_mem_ne ℳ x.2 h1]
    refine LinearMap.ext fun c => ?_
    have hc := LinearMap.congr_fun hprojEq (Θ (e c.1))
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, Θ.symm_apply_apply,
      e.symm_apply_apply, projSub_of_mem 𝒬 c.2] at hc
    exact hc.symm

@[simp] theorem gradedTensorEquiv_apply (m : ℕ) (c : 𝒬 m) (j : Fin (m + 1)) :
    gradedTensorEquiv ℳ 𝒩 𝒬 e hinv m c j = projTensor ℳ 𝒩 j.1 (m - j.1) (e c.1) := by
  simp only [gradedTensorEquiv, LinearEquiv.coe_ofLinearMap, LinearMap.comp_apply,
    LinearMap.coe_sum, Finset.sum_apply, DirectSum.lof_eq_of, LinearEquiv.coe_coe,
    Submodule.coe_subtype]
  rw [DirectSum.apply_eq_component R, map_sum, Finset.sum_eq_single j (fun k _ hkj => by
    rw [← DirectSum.apply_eq_component R]; exact DirectSum.of_eq_of_ne k j _ hkj.symm)
    (by simp), ← DirectSum.apply_eq_component R, DirectSum.of_eq_same]

@[simp] theorem coe_gradedTensorEquiv_symm_lof_tmul (m : ℕ) (j : Fin (m + 1))
    (x : ℳ j.1) (y : 𝒩 (m - j.1)) :
    ((gradedTensorEquiv ℳ 𝒩 𝒬 e hinv m).symm
      (DirectSum.lof R (Fin (m + 1)) (fun k => ℳ k.1 ⊗[R] 𝒩 (m - k.1)) j (x ⊗ₜ[R] y)) : P) =
      e.symm (x.1 ⊗ₜ[R] y.1) := by
  simp [gradedTensorEquiv]

/-- Naturality of `gradedTensorEquiv` with respect to degree-preserving linear maps. -/
theorem gradedTensorEquiv_naturality {P' : Type*} [AddCommMonoid P'] [Module R P']
    (ℳ' : ℕ → Submodule R M') (𝒩' : ℕ → Submodule R N') (𝒬' : ℕ → Submodule R P')
    [DirectSum.Decomposition ℳ'] [DirectSum.Decomposition 𝒩'] [DirectSum.Decomposition 𝒬']
    (e' : P' ≃ₗ[R] M' ⊗[R] N')
    (hinv' : ∀ d₁ d₂ (x : ℳ' d₁) (y : 𝒩' d₂), e'.symm (x.1 ⊗ₜ[R] y.1) ∈ 𝒬' (d₁ + d₂))
    (F : M →ₗ[R] M') (G : N →ₗ[R] N') (H : P →ₗ[R] P')
    (hF : ∀ d, ∀ x ∈ ℳ d, F x ∈ ℳ' d) (hG : ∀ d, ∀ y ∈ 𝒩 d, G y ∈ 𝒩' d)
    (hH : ∀ d, ∀ c ∈ 𝒬 d, H c ∈ 𝒬' d)
    (he : e'.toLinearMap ∘ₗ H = TensorProduct.map F G ∘ₗ e.toLinearMap) (m : ℕ) :
    (gradedTensorEquiv ℳ' 𝒩' 𝒬' e' hinv' m).toLinearMap ∘ₗ mapDeg 𝒬 𝒬' H hH m =
      DirectSum.lmap (fun j : Fin (m + 1) =>
        TensorProduct.map (mapDeg ℳ ℳ' F hF j.1) (mapDeg 𝒩 𝒩' G hG (m - j.1))) ∘ₗ
        (gradedTensorEquiv ℳ 𝒩 𝒬 e hinv m).toLinearMap := by
  refine LinearMap.ext fun c => DFinsupp.ext fun j => ?_
  have hec : e' (H c.1) = TensorProduct.map F G (e c.1) := LinearMap.congr_fun he c.1
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, gradedTensorEquiv_apply,
    coe_mapDeg_apply, hec, DirectSum.lmap_apply]
  exact (LinearMap.congr_fun
    (mapDeg_comp_projTensor ℳ 𝒩 ℳ' 𝒩' F G hF hG j.1 (m - j.1)) (e c.1)).symm

end GradedTensorEquiv
end TensorSplitting

section HomogeneousIdealKernel
variable {ι R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A] (𝒜 : ι → Submodule R A)

section GeneralIdx
variable [DecidableEq ι] [AddMonoid ι] [GradedAlgebra 𝒜]

theorem isHomogeneous_ideal_span_of_subset {n : ι} {S : Set A} (hS : S ⊆ (𝒜 n : Set A)) :
    (Ideal.span S).IsHomogeneous 𝒜 :=
  Ideal.homogeneous_span 𝒜 S fun _ hs => ⟨n, hS hs⟩

theorem inf_ideal_span_eq_bot_of_forall_ne {m : ι} {S : Set A}
    (hS : ∀ s ∈ S, ∃ d, s ∈ 𝒜 d ∧ ∀ j, j + d ≠ m) :
    𝒜 m ⊓ (Ideal.span S).restrictScalars R = ⊥ := by
  rw [eq_bot_iff]
  rintro x ⟨hxm, hxI⟩
  obtain ⟨f, t, hts, _, hsum⟩ := Submodule.mem_span_iff_exists_finset_subset.mp hxI
  have hzero : projSub 𝒜 m x = 0 := by
    rw [← hsum, map_sum]
    refine Finset.sum_eq_zero fun s hs => ?_
    obtain ⟨d, hsd, hne⟩ := hS s (hts hs)
    exact projSub_mul_eq_zero_of_forall_ne_right 𝒜 hsd hne (f s)
  rw [projSub_of_mem 𝒜 hxm] at hzero
  exact (Submodule.mem_bot R).mpr (congrArg Subtype.val hzero)

theorem inf_ideal_span_add_eq_mul_span [IsRightCancelAdd ι]
    {n : ι} {S : Set A} (hS : S ⊆ (𝒜 n : Set A)) (d : ι) :
    𝒜 (d + n) ⊓ (Ideal.span S).restrictScalars R = 𝒜 d * Submodule.span R S := by
  refine le_antisymm ?_ (le_inf ?_ ?_)
  · rintro x ⟨hxm, hxI⟩
    obtain ⟨f, t, hts, _, hsum⟩ := Submodule.mem_span_iff_exists_finset_subset.mp hxI
    have hx : x = ∑ s ∈ t, (projSub 𝒜 d (f s) : A) * s := by
      have h : (projSub 𝒜 (d + n) x : A) = x := congrArg Subtype.val (projSub_of_mem 𝒜 hxm)
      rw [← h, ← hsum, map_sum, AddSubmonoidClass.coe_finsetSum]
      exact Finset.sum_congr rfl fun s hs => coe_projSub_mul_add_right 𝒜 (hS (hts hs)) (f s)
    rw [hx]
    exact sum_mem fun s hs =>
      Submodule.mul_mem_mul (projSub 𝒜 d (f s)).2 (Submodule.subset_span (hts hs))
  · exact Submodule.mul_le.mpr fun a ha b hb =>
      SetLike.mul_mem_graded ha ((Submodule.span_le.mpr hS) hb)
  · exact Submodule.mul_le.mpr fun a _ b hb =>
      Ideal.mul_mem_left _ a ((Submodule.span_le.mpr Ideal.subset_span :
        Submodule.span R S ≤ (Ideal.span S).restrictScalars R) hb)

theorem inf_ideal_span_eq_span_of_zero_eq_one [IsRightCancelAdd ι]
    {n : ι} {S : Set A} (hS : S ⊆ (𝒜 n : Set A)) (h0 : 𝒜 0 = 1) :
    𝒜 n ⊓ (Ideal.span S).restrictScalars R = Submodule.span R S := by
  simpa [h0] using inf_ideal_span_add_eq_mul_span 𝒜 hS 0

end GeneralIdx

theorem inf_ideal_span_eq_bot_of_lt (𝒜 : ℕ → Submodule R A) [GradedAlgebra 𝒜]
    {n m : ℕ} {S : Set A} (hS : ∀ s ∈ S, ∃ d ≥ n, s ∈ 𝒜 d) (hm : m < n) :
    𝒜 m ⊓ (Ideal.span S).restrictScalars R = ⊥ :=
  inf_ideal_span_eq_bot_of_forall_ne 𝒜 fun s hs => by
    obtain ⟨d, hdn, hsd⟩ := hS s hs; exact ⟨d, hsd, fun _ => by omega⟩

end HomogeneousIdealKernel

section GradedQuotient
variable {ι R A B : Type*} [CommSemiring R] [Ring A] [Algebra R A]
  (𝒜 : ι → Submodule R A) (I : Ideal A) [I.IsTwoSided]

/-- Canonical degree-`m` quotient projection `𝒜 m →ₗ[R] quotientPiece 𝒜 I m`. -/
noncomputable def quotientMkDeg (m : ι) : 𝒜 m →ₗ[R] TauCeti.GradedAlgebra.quotientPiece 𝒜 I m :=
  mapDeg 𝒜 (TauCeti.GradedAlgebra.quotientPiece 𝒜 I) (Ideal.Quotient.mkₐ R I).toLinearMap
    (fun d x hx => by rw [TauCeti.GradedAlgebra.quotientPiece_def]; exact ⟨x, hx, rfl⟩) m

@[simp] theorem coe_quotientMkDeg_apply (m : ι) (x : 𝒜 m) :
    (quotientMkDeg 𝒜 I m x : A ⧸ I) = Ideal.Quotient.mk I x.1 := rfl

theorem quotientMkDeg_surjective (m : ι) : Function.Surjective (quotientMkDeg 𝒜 I m) := by
  rintro ⟨y, hy⟩; rw [TauCeti.GradedAlgebra.quotientPiece_def] at hy
  obtain ⟨x, hx, rfl⟩ := hy; exact ⟨⟨x, hx⟩, rfl⟩

theorem ker_quotientMkDeg (m : ι) :
    LinearMap.ker (quotientMkDeg 𝒜 I m) = (I.restrictScalars R).comap (𝒜 m).subtype := by
  ext ⟨x, hx⟩; simp [LinearMap.mem_ker, Subtype.ext_iff, Ideal.Quotient.eq_zero_iff_mem]

end GradedQuotient

/-- Quotient of a degree-1-generated `ℕ`-graded algebra stays generated in degree `1`. -/
theorem quotientPiece_eq_pow_one {R A : Type*} [CommSemiring R] [Ring A] [Algebra R A]
    (𝒜 : ℕ → Submodule R A) (I : Ideal A) [I.IsTwoSided] (hgen : ∀ m, 𝒜 m = 𝒜 1 ^ m) (m : ℕ) :
    TauCeti.GradedAlgebra.quotientPiece 𝒜 I m = TauCeti.GradedAlgebra.quotientPiece 𝒜 I 1 ^ m := by
  rw [TauCeti.GradedAlgebra.quotientPiece_def, TauCeti.GradedAlgebra.quotientPiece_def,
    hgen m, Submodule.map_pow]

section GradedQuotientEquiv
variable {ι R A B : Type*} [CommRing R] [Ring A] [Algebra R A]
  (𝒜 : ι → Submodule R A) (I : Ideal A) [I.IsTwoSided]

/-- Degree-`m` isomorphism `𝒜 m ≃ₗ[R] quotientPiece 𝒜 I m` when `𝒜 m ⊓ I.restrictScalars R = ⊥`. -/
noncomputable def quotientPieceEquivOfDisjoint (m : ι) (h : 𝒜 m ⊓ I.restrictScalars R = ⊥) :
    𝒜 m ≃ₗ[R] TauCeti.GradedAlgebra.quotientPiece 𝒜 I m :=
  have hinj : Function.Injective (quotientMkDeg 𝒜 I m) :=
    LinearMap.ker_eq_bot.mp (by
      rw [ker_quotientMkDeg, eq_bot_iff]
      rintro ⟨x, hx⟩ hxI
      have hmem : x ∈ 𝒜 m ⊓ I.restrictScalars R := ⟨hx, hxI⟩
      rw [h] at hmem; exact (Submodule.mem_bot R).mpr (Subtype.ext ((Submodule.mem_bot R).mp hmem)))
  LinearEquiv.ofBijective (quotientMkDeg 𝒜 I m) ⟨hinj, quotientMkDeg_surjective 𝒜 I m⟩

@[simp] theorem quotientPieceEquivOfDisjoint_apply (m : ι) (h : 𝒜 m ⊓ I.restrictScalars R = ⊥)
    (x : 𝒜 m) : quotientPieceEquivOfDisjoint 𝒜 I m h x = quotientMkDeg 𝒜 I m x := rfl

/-- Naturality of `quotientPieceEquivOfDisjoint` under compatible degree-preserving maps. -/
theorem quotientPieceEquivOfDisjoint_naturality [Ring B] [Algebra R B]
    (ℬ : ι → Submodule R B) (J : Ideal B) [J.IsTwoSided] (F : A →ₗ[R] B)
    (hF : ∀ d, ∀ x ∈ 𝒜 d, F x ∈ ℬ d) (Fbar : A ⧸ I →ₗ[R] B ⧸ J)
    (hFbar : ∀ d, ∀ y ∈ TauCeti.GradedAlgebra.quotientPiece 𝒜 I d,
      Fbar y ∈ TauCeti.GradedAlgebra.quotientPiece ℬ J d)
    (hcomm : Fbar ∘ₗ (Ideal.Quotient.mkₐ R I).toLinearMap =
      (Ideal.Quotient.mkₐ R J).toLinearMap ∘ₗ F)
    (m : ι) (hA : 𝒜 m ⊓ I.restrictScalars R = ⊥) (hB : ℬ m ⊓ J.restrictScalars R = ⊥) :
    mapDeg (TauCeti.GradedAlgebra.quotientPiece 𝒜 I) (TauCeti.GradedAlgebra.quotientPiece ℬ J)
        Fbar hFbar m ∘ₗ (quotientPieceEquivOfDisjoint 𝒜 I m hA).toLinearMap =
      (quotientPieceEquivOfDisjoint ℬ J m hB).toLinearMap ∘ₗ mapDeg 𝒜 ℬ F hF m :=
  LinearMap.ext fun x => Subtype.ext (by
    simpa [quotientPieceEquivOfDisjoint_apply] using LinearMap.congr_fun hcomm x.1)

/-- Low-degree canonical isomorphism `𝒜 m ≃ₗ[R] quotientPiece 𝒜 (Ideal.span S) m` for `m < n`. -/
noncomputable def quotientPieceEquivOfLt (𝒜 : ℕ → Submodule R A) [GradedAlgebra 𝒜]
    {n m : ℕ} {S : Set A} [(Ideal.span S).IsTwoSided]
    (hS : ∀ s ∈ S, ∃ d ≥ n, s ∈ 𝒜 d) (hm : m < n) :
    𝒜 m ≃ₗ[R] TauCeti.GradedAlgebra.quotientPiece 𝒜 (Ideal.span S) m :=
  quotientPieceEquivOfDisjoint 𝒜 (Ideal.span S) m (inf_ideal_span_eq_bot_of_lt 𝒜 hS hm)
end GradedQuotientEquiv
end GradedAlgebra
