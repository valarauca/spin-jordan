/-
Copyright (c) 2026 Spin-Jordan Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ForMathlib.RingTheory.GradedAlgebra.DegreeOps

/-!
# Signed Primitively-Generated Graded Comultiplication

Unified `[CommSemiring R]` theory for graded comultiplications `Δ : A →ₗ[R] A ⊗[R] A` (`ε ^ 2 = 1`):
antidiagonal expansion, coassociativity, signed cocommutativity, right-shift duality, Vandermonde.
-/

open scoped DirectSum TensorProduct

namespace GradedAlgebra

/-- In any monoid, `ε ^ 2 = 1` implies `ε ^ k * ε ^ k = 1` for all `k : ℕ`. -/
theorem eps_pow_mul_self {R : Type*} [Monoid R] {ε : R} (hε : ε ^ 2 = 1) (k : ℕ) :
    ε ^ k * ε ^ k = 1 := by rw [← pow_add, ← two_mul, pow_mul, hε, one_pow]

section MapDegShift
variable {ι R M N : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
  [AddCommMonoid N] [Module R N]

section GeneralShift
variable [Add ι] (ℳ : ι → Submodule R M) (𝒩 : ι → Submodule R N) (f : M →ₗ[R] N)

/-- Restriction of a degree-`+d` linear map `f : M →ₗ[R] N` to `ℳ k →ₗ[R] 𝒩 (k + d)`. -/
def mapDegShift (d : ι) (hf : ∀ k, ∀ x ∈ ℳ k, f x ∈ 𝒩 (k + d)) (k : ι) : ℳ k →ₗ[R] 𝒩 (k + d) :=
  (f.domRestrict (ℳ k)).codRestrict (𝒩 (k + d)) fun a => hf k a.1 a.2

@[simp] theorem coe_mapDegShift {d : ι} {hf : ∀ k, ∀ x ∈ ℳ k, f x ∈ 𝒩 (k + d)} {k : ι}
    (a : ℳ k) : (mapDegShift ℳ 𝒩 f d hf k a : N) = f a.1 := rfl
end GeneralShift

section ShiftOne
variable (ℳ : ℕ → Submodule R M) (𝒩 : ℕ → Submodule R N) (f : M →ₗ[R] N)

/-- Degree-`+1` linear shift `ℳ (k - 1) →ₗ[R] 𝒩 k` (zero at `k = 0`). -/
def mapDegShiftOne (hf : ∀ k, ∀ x ∈ ℳ k, f x ∈ 𝒩 (k + 1)) : (k : ℕ) → ℳ (k - 1) →ₗ[R] 𝒩 k
  | 0 => 0
  | k + 1 => mapDegShift ℳ 𝒩 f 1 hf k

@[simp] theorem mapDegShiftOne_zero (hf : ∀ k, ∀ x ∈ ℳ k, f x ∈ 𝒩 (k + 1)) :
    mapDegShiftOne ℳ 𝒩 f hf 0 = 0 := rfl
end ShiftOne
end MapDegShift

section ComulProjOf
variable {ι R A B : Type*} [DecidableEq ι] [CommSemiring R]
  [AddCommMonoid A] [Module R A] (𝒜 : ι → Submodule R A) [DirectSum.Decomposition 𝒜]

/-- Bidegree `(d₁, d₂)` component of an arbitrary linear map `Δ : A →ₗ[R] A ⊗[R] A` on `𝒜 m`. -/
noncomputable def comulProjOf (Δ : A →ₗ[R] A ⊗[R] A) (m d₁ d₂ : ι) : 𝒜 m →ₗ[R] 𝒜 d₁ ⊗[R] 𝒜 d₂ :=
  projTensor 𝒜 𝒜 d₁ d₂ ∘ₗ Δ ∘ₗ (𝒜 m).subtype

@[simp] theorem comulProjOf_apply (Δ : A →ₗ[R] A ⊗[R] A) (m d₁ d₂ : ι) (x : 𝒜 m) :
    comulProjOf 𝒜 Δ m d₁ d₂ x = projTensor 𝒜 𝒜 d₁ d₂ (Δ x.1) := rfl

theorem comulProjOf_naturality [AddCommMonoid B] [Module R B]
    (ℬ : ι → Submodule R B) [DirectSum.Decomposition ℬ]
    (ΔA : A →ₗ[R] A ⊗[R] A) (ΔB : B →ₗ[R] B ⊗[R] B) (F : A →ₗ[R] B)
    (hF : PreservesGrading 𝒜 ℬ F) (hΔ : TensorProduct.map F F ∘ₗ ΔA = ΔB ∘ₗ F) (m d₁ d₂ : ι) :
    TensorProduct.map (mapDeg 𝒜 ℬ F hF d₁) (mapDeg 𝒜 ℬ F hF d₂) ∘ₗ comulProjOf 𝒜 ΔA m d₁ d₂ =
      comulProjOf ℬ ΔB m d₁ d₂ ∘ₗ mapDeg 𝒜 ℬ F hF m :=
  LinearMap.ext fun x =>
    (LinearMap.congr_fun (mapDeg_comp_projTensor 𝒜 𝒜 ℬ ℬ F F hF hF d₁ d₂) (ΔA x.1)).trans
      (congrArg (projTensor ℬ ℬ d₁ d₂) (LinearMap.congr_fun hΔ x.1))
end ComulProjOf

/-- Antidiagonal `projTensor` expansion for any `z : M ⊗[R] N` vanishing off total degree `m`. -/
theorem sum_antidiagonal_projTensor_eq {R M N : Type*} [CommSemiring R]
    [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]
    (ℳ : ℕ → Submodule R M) (𝒩 : ℕ → Submodule R N)
    [DirectSum.Decomposition ℳ] [DirectSum.Decomposition 𝒩]
    (m : ℕ) (z : M ⊗[R] N) (hz : ∀ a b, a + b ≠ m → projTensor ℳ 𝒩 a b z = 0) :
    z = ∑ j ∈ Finset.range (m + 1),
      TensorProduct.map (ℳ (m - j)).subtype (𝒩 j).subtype (projTensor ℳ 𝒩 (m - j) j z) := by
  classical
  refine (sum_projTensor ℳ 𝒩 z).symm.trans <| (Finset.sum_subset
    (s₂ := (Finset.range (m + 1)).image fun j => (m - j, j)) (fun ⟨a, b⟩ hp =>
      Classical.byContradiction fun hnt => (DFinsupp.mem_support_iff.mp hp) <|
        (decomposeTensorEquiv_apply ℳ 𝒩 z (a, b)).trans <| hz a b fun hab => hnt <|
          Finset.mem_image.mpr ⟨b, Finset.mem_range.mpr (by omega), Prod.ext (by omega) rfl⟩)
    fun p _ hp => by
      rw [← decomposeTensorEquiv_apply ℳ 𝒩, DFinsupp.notMem_support_iff.mp hp, map_zero]).trans
    (Finset.sum_image fun _ _ _ _ h => (Prod.mk.inj h).2)

section GeneralGradedMul
variable {ι R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A] (𝒜 : ι → Submodule R A)

theorem algebraMap_mem_graded_zero [Zero ι] [SetLike.GradedOne 𝒜] (r : R) :
    algebraMap R A r ∈ 𝒜 0 :=
  (Algebra.algebraMap_eq_smul_one (A := A) r).symm ▸
    Submodule.smul_mem _ r (SetLike.one_mem_graded 𝒜)

variable {d : ι} {y : A} (hy : y ∈ 𝒜 d) (k : ι)

/-- Left multiplication by `y ∈ 𝒜 d` as a degree-shifting map `𝒜 k →ₗ[R] 𝒜 (k + d)`. -/
def mulLeftDeg [AddCommMagma ι] [SetLike.GradedMul 𝒜] : 𝒜 k →ₗ[R] 𝒜 (k + d) :=
  mapDegShift 𝒜 𝒜 (LinearMap.mulLeft R y) d
    (fun k _ ha => add_comm k d ▸ SetLike.mul_mem_graded hy ha) k

@[simp] theorem coe_mulLeftDeg [AddCommMagma ι] [SetLike.GradedMul 𝒜] (a : 𝒜 k) :
    (mulLeftDeg 𝒜 hy k a : A) = y * a.1 := rfl

/-- Right multiplication by `y ∈ 𝒜 d` as a degree-shifting map `𝒜 k →ₗ[R] 𝒜 (k + d)`. -/
def mulRightDeg [Add ι] [SetLike.GradedMul 𝒜] : 𝒜 k →ₗ[R] 𝒜 (k + d) :=
  mapDegShift 𝒜 𝒜 (LinearMap.mulRight R y) d (fun _ _ ha => SetLike.mul_mem_graded ha hy) k

@[simp] theorem coe_mulRightDeg [Add ι] [SetLike.GradedMul 𝒜] (a : 𝒜 k) :
    (mulRightDeg 𝒜 hy k a : A) = a.1 * y := rfl
end GeneralGradedMul

section NatGraded
variable {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A] (𝒜 : ℕ → Submodule R A)

theorem mulDeg_surjective_of_eq_pow_one [SetLike.GradedMul 𝒜]
    (hgen : ∀ n, 𝒜 n = 𝒜 1 ^ n) (d₁ d₂ : ℕ) : Function.Surjective (mulDeg 𝒜 d₁ d₂) := by
  intro ⟨z, hz⟩
  have hmem : z ∈ 𝒜 d₁ * 𝒜 d₂ := by rwa [hgen d₁, hgen d₂, ← pow_add, ← hgen (d₁ + d₂)]
  obtain ⟨t, ht⟩ : ∃ t : 𝒜 d₁ ⊗[R] 𝒜 d₂, (mulDeg 𝒜 d₁ d₂ t : A) = z :=
    Submodule.mul_induction_on hmem (fun a ha b hb => ⟨⟨a, ha⟩ ⊗ₜ[R] ⟨b, hb⟩, rfl⟩)
      fun _ _ ⟨t₁, h₁⟩ ⟨t₂, h₂⟩ => ⟨t₁ + t₂, by rw [map_add, Submodule.coe_add, h₁, h₂]⟩
  exact ⟨t, Subtype.ext ht⟩

@[simp] theorem mulLeftDeg_one [SetLike.GradedMonoid 𝒜] (k : ℕ) :
    mulLeftDeg 𝒜 (SetLike.one_mem_graded 𝒜) k = LinearMap.id :=
  LinearMap.ext fun a => Subtype.ext (one_mul a.1)

section DegOneShifts
variable [SetLike.GradedMul 𝒜] {y : A} (hy : y ∈ 𝒜 1)

/-- Degree-1 left-multiplication shift `𝒜 (d - 1) →ₗ[R] 𝒜 d` (zero at `d = 0`). -/
def mulLeftShift : (d : ℕ) → 𝒜 (d - 1) →ₗ[R] 𝒜 d :=
  mapDegShiftOne 𝒜 𝒜 (LinearMap.mulLeft R y)
    fun k _ ha => add_comm k 1 ▸ SetLike.mul_mem_graded hy ha

@[simp] theorem mulLeftShift_zero : mulLeftShift 𝒜 hy 0 = 0 := rfl

/-- Degree-1 right-multiplication shift `𝒜 (d - 1) →ₗ[R] 𝒜 d` (zero at `d = 0`). -/
def mulRightShift : (d : ℕ) → 𝒜 (d - 1) →ₗ[R] 𝒜 d :=
  mapDegShiftOne 𝒜 𝒜 (LinearMap.mulRight R y) fun _ _ ha => SetLike.mul_mem_graded ha hy

@[simp] theorem mulRightShift_zero : mulRightShift 𝒜 hy 0 = 0 := rfl
end DegOneShifts

variable [GradedAlgebra 𝒜]

theorem projSub_comp_mulLeft {y : A} (hy : y ∈ 𝒜 1) :
    ∀ d : ℕ, projSub 𝒜 d ∘ₗ LinearMap.mulLeft R y = mulLeftShift 𝒜 hy d ∘ₗ projSub 𝒜 (d - 1)
  | 0 => LinearMap.ext fun u => projSub_mul_eq_zero_of_lt_left 𝒜 hy zero_lt_one u
  | d + 1 => LinearMap.ext fun u => Subtype.ext <| by
      change (projSub 𝒜 (d + 1) (y * u) : A) = y * (projSub 𝒜 d u : A)
      exact Nat.add_comm 1 d ▸ coe_projSub_mul_add_left 𝒜 hy u

/-- Primitive left-multiplication recursion for `Δ : A →ₗ[R] A ⊗[R] A` with sign `ε : R`. -/
structure IsSignedComulRec (Δ : A →ₗ[R] A ⊗[R] A) (ε : R) : Prop where
  gen : ∀ n, 𝒜 n = 𝒜 1 ^ n
  comul_algebraMap : ∀ r : R, Δ (algebraMap R A r) = algebraMap R A r ⊗ₜ[R] 1
  projTensor_mul_left : ∀ {y : A} (hy : y ∈ 𝒜 1) (u : A) (a b : ℕ),
    projTensor 𝒜 𝒜 a b (Δ (y * u)) =
      TensorProduct.map (mulLeftShift 𝒜 hy a) LinearMap.id (projTensor 𝒜 𝒜 (a - 1) b (Δ u)) +
      ε ^ a • TensorProduct.map LinearMap.id (mulLeftShift 𝒜 hy b) (projTensor 𝒜 𝒜 a (b - 1) (Δ u))

/-- `ε`-signed primitively-generated `ℕ`-graded algebra (`ε ^ 2 = 1`, graded commutativity). -/
structure IsSignedPrimitivelyGenerated (Δ : A →ₗ[R] A ⊗[R] A) (ε : R) : Prop extends
    IsSignedComulRec 𝒜 Δ ε where
  eps_sq : ε ^ 2 = 1
  gradedComm : ∀ {i j} {x y : A}, x ∈ 𝒜 i → y ∈ 𝒜 j → x * y = ε ^ (i * j) • (y * x)

variable {𝒜} {Δ : A →ₗ[R] A ⊗[R] A} {ε : R}

theorem IsSignedComulRec.projTensor_comul_algebraMap_zero (h : IsSignedComulRec 𝒜 Δ ε) (r : R) :
    projTensor 𝒜 𝒜 0 0 (Δ (algebraMap R A r)) =
      ⟨algebraMap R A r, algebraMap_mem_graded_zero 𝒜 r⟩ ⊗ₜ[R] ⟨1, SetLike.one_mem_graded 𝒜⟩ := by
  rw [h.comul_algebraMap, projTensor_tmul, projSub_of_mem 𝒜 (algebraMap_mem_graded_zero 𝒜 r),
    projSub_of_mem 𝒜 (SetLike.one_mem_graded 𝒜)]

theorem IsSignedComulRec.comulProjOf_self_zero (h : IsSignedComulRec 𝒜 Δ ε) (m : ℕ) (x : 𝒜 m) :
    comulProjOf 𝒜 Δ m m 0 x = x ⊗ₜ[R] ⟨1, SetLike.one_mem_graded 𝒜⟩ :=
  Submodule.pow_induction_on_left' (𝒜 1) (C := fun k u hu => projTensor 𝒜 𝒜 k 0 (Δ u) =
      ⟨u, h.gen k ▸ hu⟩ ⊗ₜ[R] ⟨1, SetLike.one_mem_graded 𝒜⟩) h.projTensor_comul_algebraMap_zero
    (fun _ _ _ _ _ hu hv => by simp [map_add, hu, hv, ← TensorProduct.add_tmul])
    (fun y hy k u _ ih => by
      simp [h.projTensor_mul_left hy u (k + 1) 0, ih]
      rfl)
    (h.gen m ▸ x.2)

theorem IsSignedComulRec.comulProjOf_zero_self (h : IsSignedComulRec 𝒜 Δ ε) (m : ℕ) (x : 𝒜 m) :
    comulProjOf 𝒜 Δ m 0 m x = ⟨1, SetLike.one_mem_graded 𝒜⟩ ⊗ₜ[R] x :=
  Submodule.pow_induction_on_left' (𝒜 1) (C := fun k u hu => projTensor 𝒜 𝒜 0 k (Δ u) =
      ⟨1, SetLike.one_mem_graded 𝒜⟩ ⊗ₜ[R] ⟨u, h.gen k ▸ hu⟩)
    (fun r => by
      have h0 : (⟨algebraMap R A r, algebraMap_mem_graded_zero 𝒜 r⟩ : 𝒜 0) =
          r • ⟨1, SetLike.one_mem_graded 𝒜⟩ := Subtype.ext (Algebra.algebraMap_eq_smul_one r)
      rw [h.projTensor_comul_algebraMap_zero, h0, TensorProduct.smul_tmul])
    (fun _ _ _ _ _ hu hv => by simp [map_add, hu, hv, ← TensorProduct.tmul_add])
    (fun y hy k u _ ih => by
      simp [h.projTensor_mul_left hy u 0 (k + 1), ih]
      rfl)
    (h.gen m ▸ x.2)

theorem IsSignedComulRec.comulProjOf_eq_zero_of_add_ne (h : IsSignedComulRec 𝒜 Δ ε)
    {m a b : ℕ} (hab : a + b ≠ m) : comulProjOf 𝒜 Δ m a b = 0 :=
  LinearMap.ext fun x => Submodule.pow_induction_on_left' (𝒜 1)
    (C := fun k u _ => ∀ a b, a + b ≠ k → projTensor 𝒜 𝒜 a b (Δ u) = 0)
    (fun r a b hne => by
      rw [h.comul_algebraMap, projTensor_tmul]
      rcases eq_or_ne a 0 with rfl | ha
      · rw [projSub_of_mem_ne 𝒜 (SetLike.one_mem_graded 𝒜) (by omega), TensorProduct.tmul_zero]
      · rw [projSub_of_mem_ne 𝒜 (algebraMap_mem_graded_zero 𝒜 r) ha.symm, TensorProduct.zero_tmul])
    (fun _ _ _ _ _ hu hv a b hne => by rw [map_add, map_add, hu a b hne, hv a b hne, add_zero])
    (fun y hy _ u _ ih a b hne => by
      rw [h.projTensor_mul_left hy u a b]
      rcases a with _ | a' <;> rcases b with _ | b'
      · simp
      · simp [ih 0 b' (by omega)]
      · simp [ih a' 0 (by omega)]
      · simp [ih a' (b' + 1) (by omega), ih (a' + 1) b' (by omega)]) (h.gen m ▸ x.2) a b hab

/-- Antidiagonal comultiplication expansion for any `IsSignedComulRec 𝒜 Δ ε`. -/
theorem IsSignedComulRec.comul_eq_sum_comulProjOf (h : IsSignedComulRec 𝒜 Δ ε) (m : ℕ) (x : 𝒜 m) :
    Δ x.1 = ∑ j ∈ Finset.range (m + 1),
      TensorProduct.map (𝒜 (m - j)).subtype (𝒜 j).subtype (comulProjOf 𝒜 Δ m (m - j) j x) :=
  sum_antidiagonal_projTensor_eq 𝒜 𝒜 m (Δ x.1) fun _ _ hab =>
    LinearMap.congr_fun (h.comulProjOf_eq_zero_of_add_ne hab) x

theorem IsSignedComulRec.projTensor_comul_algebraMap_eq_zero (h : IsSignedComulRec 𝒜 Δ ε)
    (r : R) {a b : ℕ} (hab : a + b ≠ 0) : projTensor 𝒜 𝒜 a b (Δ (algebraMap R A r)) = 0 :=
  LinearMap.congr_fun (h.comulProjOf_eq_zero_of_add_ne hab) ⟨_, algebraMap_mem_graded_zero 𝒜 r⟩

theorem IsSignedComulRec.comulProjOf_comp_projSub (h : IsSignedComulRec 𝒜 Δ ε) (a b : ℕ) :
    comulProjOf 𝒜 Δ (a + b) a b ∘ₗ projSub 𝒜 (a + b) = projTensor 𝒜 𝒜 a b ∘ₗ Δ := by
  classical
  refine LinearMap.ext fun x => ?_
  have hsum : projTensor 𝒜 𝒜 a b (Δ x) =
      ∑ k ∈ (DirectSum.decompose 𝒜 x).support, comulProjOf 𝒜 Δ k a b (projSub 𝒜 k x) :=
    (congrArg (fun u => projTensor 𝒜 𝒜 a b (Δ u)) (sum_projSub 𝒜 x)).symm.trans <| by
      simp [map_sum, comulProjOf_apply]
  rw [LinearMap.comp_apply, LinearMap.comp_apply, hsum, Finset.sum_eq_single (a + b)
    (fun k _ hk => by rw [h.comulProjOf_eq_zero_of_add_ne hk.symm, LinearMap.zero_apply])
    fun hmem => by rw [show projSub 𝒜 (a + b) x = 0 by simpa [projSub_apply] using hmem, map_zero]]

theorem IsSignedComulRec.comulProjOf_comp_mulLeftShift (h : IsSignedComulRec 𝒜 Δ ε)
    {y : A} (hy : y ∈ 𝒜 1) (p q : ℕ) :
    comulProjOf 𝒜 Δ (p + q) p q ∘ₗ mulLeftShift 𝒜 hy (p + q) ∘ₗ projSub 𝒜 (p + q - 1) =
      TensorProduct.map (mulLeftShift 𝒜 hy p) LinearMap.id ∘ₗ
        comulProjOf 𝒜 Δ (p - 1 + q) (p - 1) q ∘ₗ projSub 𝒜 (p - 1 + q) +
      ε ^ p • (TensorProduct.map LinearMap.id (mulLeftShift 𝒜 hy q) ∘ₗ
        comulProjOf 𝒜 Δ (p + (q - 1)) p (q - 1) ∘ₗ projSub 𝒜 (p + (q - 1))) := by
  rw [h.comulProjOf_comp_projSub (p - 1) q, h.comulProjOf_comp_projSub p (q - 1),
    ← projSub_comp_mulLeft 𝒜 hy (p + q), ← LinearMap.comp_assoc, h.comulProjOf_comp_projSub p q,
    LinearMap.comp_assoc]
  exact LinearMap.ext fun u => by simpa [LinearMap.comp_apply] using h.projTensor_mul_left hy u p q

/-- Zero-sign coassociativity of `comulProjOf` for any `IsSignedComulRec` (no `gradedComm`). -/
theorem IsSignedComulRec.comulProjOf_coassoc (h : IsSignedComulRec 𝒜 Δ ε) (a b c : ℕ) :
    (TensorProduct.assoc R (𝒜 a) (𝒜 b) (𝒜 c)).toLinearMap ∘ₗ
        TensorProduct.map (comulProjOf 𝒜 Δ (a + b) a b) LinearMap.id ∘ₗ
        comulProjOf 𝒜 Δ (a + b + c) (a + b) c =
      TensorProduct.map LinearMap.id (comulProjOf 𝒜 Δ (b + c) b c) ∘ₗ
        comulProjOf 𝒜 Δ (a + b + c) a (b + c) := by
  let L (a b c : ℕ) :=
    (TensorProduct.assoc R (𝒜 a) (𝒜 b) (𝒜 c)).toLinearMap ∘ₗ
      TensorProduct.map (comulProjOf 𝒜 Δ (a + b) a b) LinearMap.id ∘ₗ projTensor 𝒜 𝒜 (a + b) c ∘ₗ Δ
  let M (a b c : ℕ) :=
    TensorProduct.map LinearMap.id (comulProjOf 𝒜 Δ (b + c) b c) ∘ₗ projTensor 𝒜 𝒜 a (b + c) ∘ₗ Δ
  let step (F : ∀ a b c, A →ₗ[R] 𝒜 a ⊗[R] (𝒜 b ⊗[R] 𝒜 c)) : Prop :=
    ∀ {y : A} (hy : y ∈ 𝒜 1) a b c, F a b c ∘ₗ LinearMap.mulLeft R y =
      TensorProduct.map (mulLeftShift 𝒜 hy a) LinearMap.id ∘ₗ F (a - 1) b c +
      ε ^ a • (TensorProduct.map LinearMap.id
        (TensorProduct.map (mulLeftShift 𝒜 hy b) LinearMap.id) ∘ₗ F a (b - 1) c) +
      ε ^ (a + b) • (TensorProduct.map LinearMap.id
        (TensorProduct.map LinearMap.id (mulLeftShift 𝒜 hy c)) ∘ₗ F a b (c - 1))
  have hml {y : A} (hy : y ∈ 𝒜 1) (p q : ℕ) : projTensor 𝒜 𝒜 p q ∘ₗ Δ ∘ₗ LinearMap.mulLeft R y =
      TensorProduct.map (mulLeftShift 𝒜 hy p) LinearMap.id ∘ₗ projTensor 𝒜 𝒜 (p - 1) q ∘ₗ Δ +
      ε ^ p • (TensorProduct.map LinearMap.id (mulLeftShift 𝒜 hy q) ∘ₗ
        projTensor 𝒜 𝒜 p (q - 1) ∘ₗ Δ) :=
    LinearMap.ext fun u => by simpa [LinearMap.comp_apply] using h.projTensor_mul_left hy u p q
  have hL : step L := fun {y} hy a b c => by
    have hA {i j k i' j' k'} (f : 𝒜 i →ₗ[R] 𝒜 i') (g : 𝒜 j →ₗ[R] 𝒜 j') (l : 𝒜 k →ₗ[R] 𝒜 k') :
        (TensorProduct.assoc R (𝒜 i') (𝒜 j') (𝒜 k')).toLinearMap ∘ₗ
          TensorProduct.map (TensorProduct.map f g ∘ₗ comulProjOf 𝒜 Δ (i + j) i j ∘ₗ
            projSub 𝒜 (i + j)) (l ∘ₗ projSub 𝒜 k) ∘ₗ Δ =
        TensorProduct.map f (TensorProduct.map g l) ∘ₗ L i j k := by
      simp only [L, ← LinearMap.comp_assoc]
      refine congrArg (· ∘ₗ Δ) (TensorProduct.map_map_comp_assoc_eq f g l ▸ ?_)
      simp only [projTensor, LinearMap.comp_assoc, ← TensorProduct.map_comp, LinearMap.id_comp]
    rw [show L a b c ∘ₗ LinearMap.mulLeft R y = _ from rfl, LinearMap.comp_assoc,
      LinearMap.comp_assoc, LinearMap.comp_assoc, hml hy (a + b) c, LinearMap.comp_add,
      LinearMap.comp_smul, LinearMap.comp_add, LinearMap.comp_smul]
    simp only [projTensor, ← LinearMap.comp_assoc, ← TensorProduct.map_comp, LinearMap.id_comp]
    congr 1
    · rw [LinearMap.comp_assoc (projSub 𝒜 _), h.comulProjOf_comp_mulLeftShift hy a b,
        TensorProduct.map_add_left, TensorProduct.map_smul_left, LinearMap.comp_add,
        LinearMap.comp_smul, LinearMap.add_comp, LinearMap.smul_comp]
      congr 1
      · simpa [TensorProduct.map_id, LinearMap.id_comp, LinearMap.comp_assoc] using
          hA (mulLeftShift 𝒜 hy a) LinearMap.id LinearMap.id
      · congr 1
        simpa [LinearMap.id_comp, LinearMap.comp_assoc] using
          hA LinearMap.id (mulLeftShift 𝒜 hy b) LinearMap.id
    · congr 1
      simpa [TensorProduct.map_id, LinearMap.id_comp, LinearMap.comp_assoc] using
        hA LinearMap.id LinearMap.id (mulLeftShift 𝒜 hy c)
  have hM : step M := fun {y} hy a b c => by
    rw [show M a b c ∘ₗ LinearMap.mulLeft R y = _ from rfl, LinearMap.comp_assoc,
      LinearMap.comp_assoc, hml hy a (b + c), LinearMap.comp_add, LinearMap.comp_smul, add_assoc]
    simp only [projTensor, ← LinearMap.comp_assoc, ← TensorProduct.map_comp, LinearMap.id_comp]
    rw [LinearMap.comp_assoc (projSub 𝒜 _), h.comulProjOf_comp_mulLeftShift hy b c,
      TensorProduct.map_add_right, TensorProduct.map_smul_right, LinearMap.add_comp,
      LinearMap.smul_comp, smul_add, smul_smul, ← pow_add]
    simp only [M, projTensor, ← LinearMap.comp_assoc, ← TensorProduct.map_comp, LinearMap.id_comp]
  refine LinearMap.ext fun x => Submodule.pow_induction_on_left' (𝒜 1)
    (C := fun _ u _ => ∀ a b c, L a b c u = M a b c u) (fun r a b c => by
      by_cases h0 : a = 0 ∧ b = 0 ∧ c = 0
      · rcases h0 with ⟨rfl, rfl, rfl⟩
        simp [L, M, comulProjOf, h.projTensor_comul_algebraMap_zero,
          show projTensor 𝒜 𝒜 0 0 (Δ 1) = _ by simpa using h.projTensor_comul_algebraMap_zero 1]
      · simp [L, M, h.projTensor_comul_algebraMap_eq_zero r (a := a + b) (b := c) (by omega),
          h.projTensor_comul_algebraMap_eq_zero r (a := a) (b := b + c) (by omega)])
    (fun _ _ _ _ _ hu hv a b c => by rw [map_add, map_add, hu, hv])
    (fun y hy _ u _ ih a b c => by
      change (L a b c ∘ₗ LinearMap.mulLeft R y) u = (M a b c ∘ₗ LinearMap.mulLeft R y) u
      rw [hL hy, hM hy]
      simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.comp_apply, ih])
    (show x.1 ∈ 𝒜 1 ^ (a + b + c) from h.gen (a + b + c) ▸ x.2) a b c

/-- Signed cocommutativity of `comulProjOf` under `ε ^ 2 = 1` (no `gradedComm` needed). -/
theorem IsSignedComulRec.comulProjOf_swap (h : IsSignedComulRec 𝒜 Δ ε) (hε : ε ^ 2 = 1)
    (m a b : ℕ) (x : 𝒜 m) :
    TensorProduct.comm R (𝒜 a) (𝒜 b) (comulProjOf 𝒜 Δ m a b x) =
      ε ^ (a * b) • comulProjOf 𝒜 Δ m b a x :=
  Submodule.pow_induction_on_left' (𝒜 1)
    (C := fun _ u _ => ∀ a b, TensorProduct.comm R (𝒜 a) (𝒜 b) (projTensor 𝒜 𝒜 a b (Δ u)) =
      ε ^ (a * b) • projTensor 𝒜 𝒜 b a (Δ u))
    (fun r a b => by
      by_cases h0 : a = 0 ∧ b = 0
      · rcases h0 with ⟨rfl, rfl⟩
        simpa [h.projTensor_comul_algebraMap_zero, comulProjOf_apply] using
          (h.comulProjOf_zero_self 0 ⟨_, algebraMap_mem_graded_zero 𝒜 r⟩).symm
      · rw [h.projTensor_comul_algebraMap_eq_zero r (by omega),
          h.projTensor_comul_algebraMap_eq_zero r (by omega), map_zero, smul_zero])
    (fun _ _ _ _ _ hu hv a b => by rw [map_add, map_add, map_add, map_add, hu, hv, smul_add])
    (fun y hy _ u _ ih a b => by
      rw [h.projTensor_mul_left hy u a b, h.projTensor_mul_left hy u b a, map_add, map_smul,
        smul_add, add_comm, ← TensorProduct.map_comm, ← TensorProduct.map_comm, ih, ih, map_smul,
        map_smul, smul_smul, smul_smul]
      congr 1
      · rcases b with _ | b'
        · simp
        · exact congrArg (· • _) <| by
            rw [← pow_add, Nat.add_sub_cancel, add_comm, ← Nat.mul_succ]
      · rcases a with _ | a'
        · simp
        · congr 1
          rw [Nat.add_sub_cancel, Nat.succ_mul, pow_add, mul_assoc, eps_pow_mul_self hε b, mul_one])
    (show x.1 ∈ 𝒜 1 ^ m from h.gen m ▸ x.2) a b

/-- Degree-1 power rule for `comulProjOf 𝒜 Δ k (k - 1) 1 (x ^ k)` (all `k : ℕ`). -/
theorem IsSignedComulRec.comulProjOf_pow_one (h : IsSignedComulRec 𝒜 Δ ε) (k : ℕ) (x : 𝒜 1) :
    comulProjOf 𝒜 Δ k (k - 1) 1 ⟨x.1 ^ k, by simpa using SetLike.pow_mem_graded k x.2⟩ =
      (∑ i ∈ Finset.range k, ε ^ i) •
        (⟨x.1 ^ (k - 1), by simpa using SetLike.pow_mem_graded (k - 1) x.2⟩ ⊗ₜ[R] x) := by
  let xp (n : ℕ) : 𝒜 n := ⟨x.1 ^ n, by simpa using SetLike.pow_mem_graded n x.2⟩
  change comulProjOf 𝒜 Δ k (k - 1) 1 (xp k) = (∑ i ∈ Finset.range k, ε ^ i) • (xp (k - 1) ⊗ₜ[R] x)
  induction k with
  | zero => simpa using LinearMap.congr_fun (h.comulProjOf_eq_zero_of_add_ne Nat.one_ne_zero) (xp 0)
  | succ k ih =>
    simp only [comulProjOf_apply] at ih ⊢
    change projTensor 𝒜 𝒜 k 1 (Δ (xp (k + 1)).1) = _
    rw [show (xp (k + 1) : A) = x.1 * (xp k).1 from pow_succ' x.1 k,
      h.projTensor_mul_left x.2 (xp k).1 k 1, ih,
      show projTensor 𝒜 𝒜 k 0 (Δ (xp k).1) = xp k ⊗ₜ[R] ⟨1, SetLike.one_mem_graded 𝒜⟩ from
        h.comulProjOf_self_zero k (xp k), TensorProduct.map_tmul, LinearMap.id_apply,
      show mulLeftShift 𝒜 x.2 1 ⟨1, SetLike.one_mem_graded 𝒜⟩ = x from Subtype.ext (mul_one x.1),
      Finset.sum_range_succ, add_smul]
    rcases k with _ | k'
    · simp
    · simp only [map_smul, TensorProduct.map_tmul, LinearMap.id_apply]
      exact congrArg (· + _) <| congrArg (_ • ·) <|
        congrArg (· ⊗ₜ[R] x) (Subtype.ext (pow_succ' x.1 k').symm)

/-- Right-multiplication dual of `projTensor_mul_left` for all `u : A`, `y ∈ 𝒜 1`, `a b : ℕ`. -/
theorem IsSignedPrimitivelyGenerated.projTensor_mul_right
    (h : IsSignedPrimitivelyGenerated 𝒜 Δ ε) {y : A} (hy : y ∈ 𝒜 1) (u : A) (a b : ℕ) :
    projTensor 𝒜 𝒜 a b (Δ (u * y)) =
      ε ^ b • TensorProduct.map (mulRightShift 𝒜 hy a) LinearMap.id
          (projTensor 𝒜 𝒜 (a - 1) b (Δ u)) +
      TensorProduct.map LinearMap.id (mulRightShift 𝒜 hy b)
          (projTensor 𝒜 𝒜 a (b - 1) (Δ u)) := by
  have hshift : ∀ d, mulLeftShift 𝒜 hy d = ε ^ (d - 1) • mulRightShift 𝒜 hy d
    | 0 => by simp
    | d' + 1 => LinearMap.ext fun p => Subtype.ext (by
        change y * p.1 = ε ^ d' • (p.1 * y)
        simpa using h.gradedComm hy p.2)
  rcases Nat.eq_zero_or_pos (a + b) with hab | hab
  · obtain ⟨rfl, rfl⟩ : a = 0 ∧ b = 0 := ⟨by omega, by omega⟩
    simpa [projSub_mul_eq_zero_of_lt_right 𝒜 hy zero_lt_one u] using
      (LinearMap.congr_fun (h.comulProjOf_comp_projSub 0 0) (u * y)).symm
  · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hab)
    have hproj {p q} (hpq : p + q = m) : projTensor 𝒜 𝒜 p q (Δ (projSub 𝒜 m u).1) =
        projTensor 𝒜 𝒜 p q (Δ u) := hpq ▸ LinearMap.congr_fun (h.comulProjOf_comp_projSub p q) u
    have hΔ : projTensor 𝒜 𝒜 a b (Δ (u * y)) =
        ε ^ m • projTensor 𝒜 𝒜 a b (Δ (y * (projSub 𝒜 m u).1)) :=
      (LinearMap.congr_fun (h.comulProjOf_comp_projSub a b) (u * y)).symm.trans <| by
        rw [LinearMap.comp_apply, comulProjOf_apply,
          show (projSub 𝒜 (a + b) (u * y) : A) = ε ^ m • (y * (projSub 𝒜 m u).1) by
            rw [hm, coe_projSub_mul_add_right 𝒜 hy u, h.gradedComm (projSub 𝒜 m u).2 hy, mul_one],
          map_smul, map_smul]
    rw [hΔ, h.projTensor_mul_left hy (projSub 𝒜 m u).1 a b, smul_add, smul_smul, hshift a,
      hshift b, TensorProduct.map_smul_left, TensorProduct.map_smul_right, LinearMap.smul_apply,
      LinearMap.smul_apply, smul_smul, smul_smul]
    congr 1
    · rcases a with _ | a'
      · simp
      · rw [hproj (by omega), show ε ^ m * ε ^ (a' + 1 - 1) = ε ^ b by rw [Nat.add_sub_cancel,
          show m = a' + b by omega, pow_add, mul_right_comm, eps_pow_mul_self h.eps_sq, one_mul]]
    · rcases b with _ | b'
      · simp
      · rw [hproj (by omega), show ε ^ m * ε ^ a * ε ^ (b' + 1 - 1) = 1 by rw [Nat.add_sub_cancel,
          mul_assoc, ← pow_add, show m = a + b' by omega, eps_pow_mul_self h.eps_sq], one_smul]

/-- Zero-sign Vandermonde retraction for any `IsSignedPrimitivelyGenerated 𝒜 Δ ε`. -/
theorem IsSignedPrimitivelyGenerated.mulDeg_comp_comulProjOf
    (h : IsSignedPrimitivelyGenerated 𝒜 Δ ε) (d₁ d₂ : ℕ) :
    mulDeg 𝒜 d₁ d₂ ∘ₗ comulProjOf 𝒜 Δ (d₁ + d₂) d₁ d₂ =
      (Nat.choose (d₁ + d₂) d₁) • LinearMap.id :=
  LinearMap.ext fun x => Subtype.ext <| Submodule.pow_induction_on_left' (𝒜 1)
    (C := fun k u _ => ∀ a b, a + b = k →
      (mulDeg 𝒜 a b (projTensor 𝒜 𝒜 a b (Δ u)) : A) = k.choose a • u)
    (fun r a b hab => by
      obtain ⟨rfl, rfl⟩ : a = 0 ∧ b = 0 := ⟨by omega, by omega⟩
      simp [h.projTensor_comul_algebraMap_zero])
    (fun _ _ _ _ _ hu hv a b hab => by
      rw [map_add, map_add, map_add, Submodule.coe_add, hu a b hab, hv a b hab, smul_add])
    (fun y hy k u _ ih a b hab => by
      rw [h.projTensor_mul_left hy u a b, map_add, map_smul, Submodule.coe_add, SetLike.val_smul]
      have hL {a' b'} (t : 𝒜 a' ⊗[R] 𝒜 b') :
          (mulDeg 𝒜 (a' + 1) b' (TensorProduct.map (mulLeftShift 𝒜 hy (a' + 1)) LinearMap.id t) : A)
            = y * (mulDeg 𝒜 a' b' t : A) := TensorProduct.inductionOn t
        (fun _ _ => by simp [mulLeftShift, mapDegShiftOne, mul_assoc])
        (fun _ _ h₁ h₂ => by simp [map_add, mul_add, h₁, h₂])
      have hR {a' b'} (t : 𝒜 a' ⊗[R] 𝒜 b') :
          (mulDeg 𝒜 a' (b' + 1) (TensorProduct.map LinearMap.id (mulLeftShift 𝒜 hy (b' + 1)) t) : A)
            = ε ^ a' • (y * (mulDeg 𝒜 a' b' t : A)) := TensorProduct.inductionOn t
        (fun p _ => by
          simp only [TensorProduct.map_tmul, mulDeg_tmul, LinearMap.id_apply, mulLeftShift,
            mapDegShiftOne, coe_mapDegShift, LinearMap.mulLeft_apply, ← mul_assoc]
          rw [h.gradedComm p.2 hy, mul_one, smul_mul_assoc, mul_assoc])
        (fun _ _ h₁ h₂ => by simp [map_add, smul_add, mul_add, h₁, h₂])
      rcases a with _ | a' <;> rcases b with _ | b'
      · omega
      · simp [hR, ih 0 b' (by omega)]
      · simp [hL, ih a' 0 (by omega), show a' = k by omega, Nat.succ_eq_add_one]
      · rw [hL, hR, smul_smul, eps_pow_mul_self h.eps_sq, one_smul]
        exact (congrArg₂ (y * · + y * ·) (ih a' (b' + 1) (by omega))
          (ih (a' + 1) b' (by omega))).trans (by
            rw [← mul_add, ← add_smul, mul_smul_comm, Nat.succ_eq_add_one, Nat.choose_succ_succ]))
    (h.gen (d₁ + d₂) ▸ x.2) d₁ d₂ rfl

/-- Operator Vandermonde identity for any `IsSignedPrimitivelyGenerated` algebra and `AlgHom`. -/
theorem IsSignedPrimitivelyGenerated.choose_smul_mapDeg
    (h : IsSignedPrimitivelyGenerated 𝒜 Δ ε) {B : Type*} [Semiring B] [Algebra R B]
    (ℬ : ℕ → Submodule R B) [SetLike.GradedMul ℬ] (F : A →ₐ[R] B)
    (hF : PreservesGrading 𝒜 ℬ F) (d₁ d₂ : ℕ) :
    (Nat.choose (d₁ + d₂) d₁) • mapDeg 𝒜 ℬ F.toLinearMap hF (d₁ + d₂) =
      mulDeg ℬ d₁ d₂ ∘ₗ TensorProduct.map (mapDeg 𝒜 ℬ F.toLinearMap hF d₁)
        (mapDeg 𝒜 ℬ F.toLinearMap hF d₂) ∘ₗ comulProjOf 𝒜 Δ (d₁ + d₂) d₁ d₂ := by
  rw [← LinearMap.comp_assoc, ← mapDeg_comp_mulDeg 𝒜 ℬ F hF d₁ d₂, LinearMap.comp_assoc,
    h.mulDeg_comp_comulProjOf d₁ d₂, LinearMap.comp_smul, LinearMap.comp_id]
end NatGraded
end GradedAlgebra
