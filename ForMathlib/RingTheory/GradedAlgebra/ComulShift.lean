/-
Copyright (c) 2026 Spin-Jordan Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ForMathlib.RingTheory.GradedAlgebra.SignedComul
import Mathlib.RingTheory.TensorProduct.Basic

/-!
# Unit-Degree Equivalences, Multiplicative Splittings, and Comultiplication Shift Operators

`LinearMap.prodShear`, `tensorZero{Left,Right}Equiv`, `ProdSplitting`, and `comulMul{Step,End}`.
-/

open scoped DirectSum TensorProduct

namespace LinearMap
variable (R M : Type*) [Semiring R] [AddCommMonoid M] [Module R M]

/-- The shear linear endomorphism `(u, v) ↦ (u, u + v)` on `M × M`. -/
def prodShear : M × M →ₗ[R] M × M :=
  LinearMap.prod (LinearMap.fst R M M) (LinearMap.fst R M M + LinearMap.snd R M M)

@[simp] theorem prodShear_apply (p : M × M) : prodShear R M p = (p.1, p.1 + p.2) := rfl

@[simp] theorem prodShear_comp_inl : prodShear R M ∘ₗ inl R M M = prod id id :=
  ext fun x => Prod.ext rfl (add_zero x)

@[simp] theorem prodShear_comp_inr : prodShear R M ∘ₗ inr R M M = inr R M M :=
  ext fun y => Prod.ext rfl (zero_add y)

theorem prodMap_comp_prodShear {N : Type*} [AddCommMonoid N] [Module R N] (f : M →ₗ[R] N) :
    prodMap f f ∘ₗ prodShear R M = prodShear R N ∘ₗ prodMap f f :=
  ext fun p => Prod.ext rfl (map_add f p.1 p.2)

section ProdMap
variable {N M' N' : Type*} [AddCommMonoid N] [Module R N]
  [AddCommMonoid M'] [Module R M'] [AddCommMonoid N'] [Module R N']

@[simp] theorem prodMap_comp_inl (f : M →ₗ[R] M') (g : N →ₗ[R] N') :
    f.prodMap g ∘ₗ inl R M N = inl R M' N' ∘ₗ f :=
  ext fun _ => Prod.ext rfl (map_zero g)

@[simp] theorem prodMap_comp_inr (f : M →ₗ[R] M') (g : N →ₗ[R] N') :
    f.prodMap g ∘ₗ inr R M N = inr R M' N' ∘ₗ g :=
  ext fun _ => Prod.ext (map_zero f) rfl

end ProdMap
end LinearMap

namespace GradedAlgebra

section GradedMaps
variable {ι R A B : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
  [Semiring B] [Algebra R B] (𝒜 : ι → Submodule R A) (ℬ : ι → Submodule R B)

theorem mapDeg_eq_id_of_algHom {F : A →ₐ[R] A} (hF : PreservesGrading 𝒜 𝒜 F)
    (h : F = AlgHom.id R A) (d : ι) : mapDeg 𝒜 𝒜 F.toLinearMap hF d = LinearMap.id :=
  h ▸ mapDeg_id 𝒜 d

theorem mapDeg_eq_comp_of_algHom {C : Type*} [Semiring C] [Algebra R C] (𝒞 : ι → Submodule R C)
    {F : A →ₐ[R] B} {G : B →ₐ[R] C} {H : A →ₐ[R] C}
    (hF : PreservesGrading 𝒜 ℬ F) (hG : PreservesGrading ℬ 𝒞 G) (hH : PreservesGrading 𝒜 𝒞 H)
    (h : H = G.comp F) (d : ι) :
    mapDeg 𝒜 𝒞 H.toLinearMap hH d =
      (mapDeg ℬ 𝒞 G.toLinearMap hG d).comp (mapDeg 𝒜 ℬ F.toLinearMap hF d) :=
  h ▸ (mapDeg_comp 𝒜 ℬ 𝒞 F.toLinearMap G.toLinearMap hF hG d).symm

/-- Degree-`d` linear equivalence induced by a grading-preserving algebra equivalence. -/
def mapDegEquiv (E : A ≃ₐ[R] B) (hE : PreservesGrading 𝒜 ℬ E)
    (hEsymm : PreservesGrading ℬ 𝒜 E.symm) (d : ι) : 𝒜 d ≃ₗ[R] ℬ d :=
  LinearEquiv.ofSubmodules E.toLinearEquiv (𝒜 d) (ℬ d) <| le_antisymm
    (Submodule.map_le_iff_le_comap.mpr fun x hx => hE d x hx)
    fun y hy => ⟨E.symm y, hEsymm d y hy, E.apply_symm_apply y⟩

@[simp] theorem coe_mapDegEquiv_apply (E : A ≃ₐ[R] B) (hE : PreservesGrading 𝒜 ℬ E)
    (hEsymm : PreservesGrading ℬ 𝒜 E.symm) (d : ι) (x : 𝒜 d) :
    (mapDegEquiv 𝒜 ℬ E hE hEsymm d x : B) = E x.1 := rfl

@[simp] theorem coe_mapDegEquiv_symm_apply (E : A ≃ₐ[R] B) (hE : PreservesGrading 𝒜 ℬ E)
    (hEsymm : PreservesGrading ℬ 𝒜 E.symm) (d : ι) (y : ℬ d) :
    ((mapDegEquiv 𝒜 ℬ E hE hEsymm d).symm y : A) = E.symm y.1 := rfl

/-- Bundled witness that an algebra hom preserves grading and intertwines comultiplications. -/
structure IsGradedComulHom (ΔA : A →ₗ[R] A ⊗[R] A) (ΔB : B →ₗ[R] B ⊗[R] B) (F : A →ₐ[R] B) :
    Prop where
  preserves : PreservesGrading 𝒜 ℬ F
  map_comul : TensorProduct.map F.toLinearMap F.toLinearMap ∘ₗ ΔA = ΔB ∘ₗ F.toLinearMap

end GradedMaps

/-- Degree-1 surjectivity lifts to all degrees for any graded algebra hom into a
degree-1-generated `ℕ`-graded algebra. -/
theorem mapDeg_surjective_of_eq_pow_one {R A B : Type*} [CommSemiring R]
    [Semiring A] [Algebra R A] [Semiring B] [Algebra R B]
    (𝒜 : ℕ → Submodule R A) [SetLike.GradedMonoid 𝒜]
    (ℬ : ℕ → Submodule R B) (hgen : ∀ n, ℬ n = ℬ 1 ^ n)
    {F : A →ₐ[R] B} (hF : PreservesGrading 𝒜 ℬ F)
    (h1 : Function.Surjective (mapDeg 𝒜 ℬ F.toLinearMap hF 1)) (m : ℕ) :
    Function.Surjective (mapDeg 𝒜 ℬ F.toLinearMap hF m) := by
  rintro ⟨y, hy⟩
  have hmem : ∀ k z, z ∈ ℬ 1 ^ k → ∃ x ∈ 𝒜 k, F x = z := fun k z hz =>
    Submodule.pow_induction_on_left' (ℬ 1) (C := fun d w _ => ∃ x ∈ 𝒜 d, F x = w)
      (fun r => ⟨algebraMap R A r, by
        rw [Algebra.algebraMap_eq_smul_one]
        exact Submodule.smul_mem _ r (SetLike.one_mem_graded 𝒜), AlgHom.commutes F r⟩)
      (fun _ _ _ _ _ ⟨x₁, hx₁, h₁⟩ ⟨x₂, hx₂, h₂⟩ =>
        ⟨x₁ + x₂, add_mem hx₁ hx₂, by rw [map_add, h₁, h₂]⟩)
      (fun w hw d u _ ⟨x, hx, hux⟩ => by
        obtain ⟨⟨x₁, hx₁⟩, hx₁w⟩ := h1 ⟨w, hw⟩
        have hx₁' : F x₁ = w := congrArg Subtype.val hx₁w
        refine ⟨x₁ * x, ?_, by rw [map_mul, hx₁', hux]⟩
        rw [Nat.succ_eq_add_one, Nat.add_comm d 1]
        exact SetLike.mul_mem_graded hx₁ hx) hz
  obtain ⟨x, hx, hxy⟩ := hmem m y (hgen m ▸ hy)
  exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩

section UnitTensorEquiv
variable {ι R A B : Type*} [AddMonoid ι] [CommSemiring R] [Semiring A] [Algebra R A]
  (𝒜 : ι → Submodule R A) [SetLike.GradedMonoid 𝒜]

noncomputable def tensorZeroLeftEquiv (h0 : 𝒜 0 = 1) (m : ι) : 𝒜 0 ⊗[R] 𝒜 m ≃ₗ[R] 𝒜 m :=
  LinearEquiv.ofLinearMap
    ((LinearEquiv.ofEq (𝒜 (0 + m)) (𝒜 m) (congrArg 𝒜 (zero_add m))).toLinearMap ∘ₗ mulDeg 𝒜 0 m)
    (TensorProduct.mk R (𝒜 0) (𝒜 m) ⟨1, SetLike.one_mem_graded 𝒜⟩)
    (LinearMap.ext fun y => Subtype.ext (one_mul y.1))
    (TensorProduct.ext' fun x y => by
      obtain ⟨r, hr⟩ := Submodule.mem_one.mp (h0 ▸ x.2 : x.1 ∈ (1 : Submodule R A))
      obtain rfl : x = r • ⟨1, SetLike.one_mem_graded 𝒜⟩ :=
        Subtype.ext (by rw [SetLike.val_smul, ← Algebra.algebraMap_eq_smul_one, hr])
      rw [← TensorProduct.smul_tmul', map_smul, map_smul]
      simp only [LinearMap.comp_apply, LinearMap.id_apply, TensorProduct.mk_apply,
        LinearEquiv.coe_toLinearMap, mulDeg_tmul]
      exact congrArg (r • (⟨1, SetLike.one_mem_graded 𝒜⟩ : 𝒜 0) ⊗ₜ[R] ·)
        (Subtype.ext (one_mul y.1)))

@[simp] theorem coe_tensorZeroLeftEquiv_tmul (h0 : 𝒜 0 = 1) (m : ι) (x : 𝒜 0) (y : 𝒜 m) :
    (tensorZeroLeftEquiv 𝒜 h0 m (x ⊗ₜ[R] y) : A) = x.1 * y.1 := by simp [tensorZeroLeftEquiv]

@[simp] theorem tensorZeroLeftEquiv_symm_apply (h0 : 𝒜 0 = 1) (m : ι) (y : 𝒜 m) :
    (tensorZeroLeftEquiv 𝒜 h0 m).symm y = ⟨1, SetLike.one_mem_graded 𝒜⟩ ⊗ₜ[R] y := rfl

noncomputable def tensorZeroRightEquiv (h0 : 𝒜 0 = 1) (m : ι) : 𝒜 m ⊗[R] 𝒜 0 ≃ₗ[R] 𝒜 m :=
  (TensorProduct.comm R (𝒜 m) (𝒜 0)).trans (tensorZeroLeftEquiv 𝒜 h0 m)

@[simp] theorem coe_tensorZeroRightEquiv_tmul (h0 : 𝒜 0 = 1) (m : ι) (x : 𝒜 m) (y : 𝒜 0) :
    (tensorZeroRightEquiv 𝒜 h0 m (x ⊗ₜ[R] y) : A) = x.1 * y.1 := by
  obtain ⟨r, hr⟩ := Submodule.mem_one.mp (h0 ▸ y.2 : y.1 ∈ (1 : Submodule R A))
  simp [tensorZeroRightEquiv, ← hr, Algebra.commutes]

@[simp] theorem tensorZeroRightEquiv_symm_apply (h0 : 𝒜 0 = 1) (m : ι) (x : 𝒜 m) :
    (tensorZeroRightEquiv 𝒜 h0 m).symm x = x ⊗ₜ[R] ⟨1, SetLike.one_mem_graded 𝒜⟩ := rfl

variable [Semiring B] [Algebra R B] (ℬ : ι → Submodule R B) [SetLike.GradedMonoid ℬ]
  {F : A →ₐ[R] B} (hF : PreservesGrading 𝒜 ℬ F) (h0A : 𝒜 0 = 1) (h0B : ℬ 0 = 1) (m : ι)

theorem tensorZeroLeftEquiv_natural :
    (tensorZeroLeftEquiv ℬ h0B m).toLinearMap ∘ₗ
        TensorProduct.map (mapDeg 𝒜 ℬ F.toLinearMap hF 0) (mapDeg 𝒜 ℬ F.toLinearMap hF m) =
      mapDeg 𝒜 ℬ F.toLinearMap hF m ∘ₗ (tensorZeroLeftEquiv 𝒜 h0A m).toLinearMap :=
  TensorProduct.ext' fun x y => Subtype.ext <|
    (coe_tensorZeroLeftEquiv_tmul ℬ h0B m _ _).trans <|
      (map_mul F x.1 y.1).symm.trans (congrArg F (coe_tensorZeroLeftEquiv_tmul 𝒜 h0A m x y).symm)

theorem tensorZeroRightEquiv_natural :
    (tensorZeroRightEquiv ℬ h0B m).toLinearMap ∘ₗ
        TensorProduct.map (mapDeg 𝒜 ℬ F.toLinearMap hF m) (mapDeg 𝒜 ℬ F.toLinearMap hF 0) =
      mapDeg 𝒜 ℬ F.toLinearMap hF m ∘ₗ (tensorZeroRightEquiv 𝒜 h0A m).toLinearMap :=
  TensorProduct.ext' fun x y =>
    LinearMap.congr_fun (tensorZeroLeftEquiv_natural 𝒜 ℬ hF h0A h0B m) (y ⊗ₜ[R] x)

end UnitTensorEquiv

section MultiplicativeSplitting
variable {R A B C : Type*} [CommSemiring R]
  [Semiring A] [Algebra R A] [Semiring B] [Algebra R B] [Semiring C] [Algebra R C]

/-- Multiplicative splitting `e : C ≃ₗ[R] A ⊗[R] B` with `e.symm (a ⊗ₜ b) = inl a * inr b`. -/
structure ProdSplitting (R A B C : Type*) [CommSemiring R]
    [Semiring A] [Algebra R A] [Semiring B] [Algebra R B] [Semiring C] [Algebra R C] where
  equiv : C ≃ₗ[R] A ⊗[R] B
  inl : A →ₐ[R] C
  inr : B →ₐ[R] C
  symm_tmul : ∀ a b, equiv.symm (a ⊗ₜ[R] b) = inl a * inr b

noncomputable def ProdSplitting.ofAlgEquiv (E : C ≃ₐ[R] A ⊗[R] B) : ProdSplitting R A B C :=
  ⟨E.toLinearEquiv, E.symm.toAlgHom.comp Algebra.TensorProduct.includeLeft,
    E.symm.toAlgHom.comp Algebra.TensorProduct.includeRight, fun _ _ => by simp [← map_mul]⟩

theorem ProdSplitting.prodShear_tmul (S : ProdSplitting R A A B) (U : B →ₐ[R] B)
    (Δ : A →ₗ[R] A ⊗[R] A) (h1 : ∀ x : A, S.equiv (U (S.inl x)) = Δ x)
    (h2 : ∀ y : A, U (S.inr y) = S.inr y) (x y : A) :
    S.equiv (U (S.equiv.symm (x ⊗ₜ[R] y))) =
      LinearMap.lTensor A (LinearMap.mulRight R y) (Δ x) := by
  rw [S.symm_tmul, map_mul, h2 y, ← S.equiv.symm_apply_apply (U (S.inl x)), h1 x]
  exact TensorProduct.inductionOn (Δ x)
    (fun _ _ => S.equiv.symm.injective <| by simp [S.symm_tmul, mul_assoc])
    (fun _ _ ha hb => by rw [map_add, add_mul, map_add, map_add, ha, hb])

structure GradedProdSplitting (𝒜 : ℕ → Submodule R A) (ℬ : ℕ → Submodule R B)
    (𝒞 : ℕ → Submodule R C) [DirectSum.Decomposition 𝒜] [DirectSum.Decomposition ℬ]
    [GradedAlgebra 𝒞] extends ProdSplitting R A B C where
  inl_preserves : PreservesGrading 𝒜 𝒞 inl
  inr_preserves : PreservesGrading ℬ 𝒞 inr

variable {𝒜 : ℕ → Submodule R A} {ℬ : ℕ → Submodule R B} {𝒞 : ℕ → Submodule R C}
  [DirectSum.Decomposition 𝒜] [DirectSum.Decomposition ℬ] [GradedAlgebra 𝒞]

theorem GradedProdSplitting.symm_tmul_mem (S : GradedProdSplitting 𝒜 ℬ 𝒞)
    (d₁ d₂ : ℕ) (x : 𝒜 d₁) (y : ℬ d₂) : S.equiv.symm (x.1 ⊗ₜ[R] y.1) ∈ 𝒞 (d₁ + d₂) :=
  S.symm_tmul x.1 y.1 ▸ SetLike.mul_mem_graded (S.inl_preserves d₁ x.1 x.2)
    (S.inr_preserves d₂ y.1 y.2)

noncomputable def GradedProdSplitting.homogeneousEquiv (S : GradedProdSplitting 𝒜 ℬ 𝒞) (m : ℕ) :
    𝒞 m ≃ₗ[R] ⨁ j : Fin (m + 1), 𝒜 j.1 ⊗[R] ℬ (m - j.1) :=
  gradedTensorEquiv 𝒜 ℬ 𝒞 S.equiv S.symm_tmul_mem m

variable {A' B' C' : Type*} [Semiring A'] [Algebra R A'] [Semiring B'] [Algebra R B']
  [Semiring C'] [Algebra R C']

theorem ProdSplitting.naturality (S : ProdSplitting R A B C) (S' : ProdSplitting R A' B' C')
    {F : A →ₐ[R] A'} {G : B →ₐ[R] B'} {H : C →ₐ[R] C'}
    (h1 : H.comp S.inl = S'.inl.comp F) (h2 : H.comp S.inr = S'.inr.comp G) :
    S'.equiv.toLinearMap ∘ₗ H.toLinearMap =
      TensorProduct.map F.toLinearMap G.toLinearMap ∘ₗ S.equiv.toLinearMap :=
  LinearMap.ext fun c => by
    obtain ⟨z, rfl⟩ := S.equiv.symm.surjective c
    exact TensorProduct.inductionOn z (fun a b => S'.equiv.symm.injective <| by
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, AlgHom.toLinearMap_apply,
        LinearEquiv.apply_symm_apply, LinearEquiv.symm_apply_apply, TensorProduct.map_tmul]
      rw [S.symm_tmul, S'.symm_tmul, map_mul]
      exact congrArg₂ (· * ·) (AlgHom.congr_fun h1 a) (AlgHom.congr_fun h2 b))
      (fun _ _ ha hb => by simp only [map_add, ha, hb])

theorem GradedProdSplitting.homogeneousEquiv_naturality
    {𝒜' : ℕ → Submodule R A'} {ℬ' : ℕ → Submodule R B'} {𝒞' : ℕ → Submodule R C'}
    [DirectSum.Decomposition 𝒜'] [DirectSum.Decomposition ℬ'] [GradedAlgebra 𝒞']
    (S : GradedProdSplitting 𝒜 ℬ 𝒞) (S' : GradedProdSplitting 𝒜' ℬ' 𝒞')
    {F : A →ₐ[R] A'} {G : B →ₐ[R] B'} {H : C →ₐ[R] C'}
    {hF : PreservesGrading 𝒜 𝒜' F} {hG : PreservesGrading ℬ ℬ' G} {hH : PreservesGrading 𝒞 𝒞' H}
    (h1 : H.comp S.inl = S'.inl.comp F) (h2 : H.comp S.inr = S'.inr.comp G) (m : ℕ) :
    (S'.homogeneousEquiv m).toLinearMap ∘ₗ mapDeg 𝒞 𝒞' H.toLinearMap hH m =
      DirectSum.lmap (fun j : Fin (m + 1) => TensorProduct.map (mapDeg 𝒜 𝒜' F.toLinearMap hF j.1)
          (mapDeg ℬ ℬ' G.toLinearMap hG (m - j.1))) ∘ₗ (S.homogeneousEquiv m).toLinearMap :=
  gradedTensorEquiv_naturality 𝒜 ℬ 𝒞 S.equiv S.symm_tmul_mem 𝒜' ℬ' 𝒞' S'.equiv S'.symm_tmul_mem
    F.toLinearMap G.toLinearMap H.toLinearMap hF hG hH
    (S.toProdSplitting.naturality S'.toProdSplitting h1 h2) m

end MultiplicativeSplitting

section ComulMulStepGeneral
variable {ι R A B : Type*} [DecidableEq ι] [AddMonoid ι] [CommSemiring R]
  [Semiring A] [Algebra R A] (𝒜 : ι → Submodule R A) [GradedAlgebra 𝒜]

/-- Bidegree `(k, l) → (k', l')` comultiplication-multiplication shift operator. -/
noncomputable def comulMulStep (Δ : A →ₗ[R] A ⊗[R] A) (k l k' l' j : ι) :
    𝒜 k ⊗[R] 𝒜 l →ₗ[R] 𝒜 k' ⊗[R] 𝒜 l' :=
  TensorProduct.map LinearMap.id (mulProj 𝒜 j l l') ∘ₗ
    (TensorProduct.assoc R (𝒜 k') (𝒜 j) (𝒜 l)).toLinearMap ∘ₗ
    TensorProduct.map (comulProjOf 𝒜 Δ k k' j) LinearMap.id

theorem comulMulStep_from_zero (Δ : A →ₗ[R] A ⊗[R] A) (m a b : ι) :
    comulMulStep 𝒜 Δ m 0 a b b ∘ₗ
        (TensorProduct.mk R (𝒜 m) (𝒜 0)).flip ⟨1, SetLike.one_mem_graded 𝒜⟩ =
      comulProjOf 𝒜 Δ m a b :=
  LinearMap.ext fun x => by
    simp only [LinearMap.comp_apply, LinearMap.flip_apply, TensorProduct.mk_apply, comulMulStep,
      TensorProduct.map_tmul, LinearMap.id_apply]
    exact TensorProduct.inductionOn (comulProjOf 𝒜 Δ m a b x)
      (fun _ q => by simp [mul_one, projSub_of_mem 𝒜 q.2])
      (fun _ _ h₁ h₂ => by rw [TensorProduct.add_tmul, map_add, map_add, h₁, h₂])

theorem comulMulStep_naturality [Semiring B] [Algebra R B] (ℬ : ι → Submodule R B)
    [GradedAlgebra ℬ] {ΔA : A →ₗ[R] A ⊗[R] A} {ΔB : B →ₗ[R] B ⊗[R] B} {F : A →ₐ[R] B}
    (hF : IsGradedComulHom 𝒜 ℬ ΔA ΔB F) (k l k' l' j : ι) :
    TensorProduct.map (mapDeg 𝒜 ℬ F.toLinearMap hF.preserves k')
        (mapDeg 𝒜 ℬ F.toLinearMap hF.preserves l') ∘ₗ comulMulStep 𝒜 ΔA k l k' l' j =
      comulMulStep ℬ ΔB k l k' l' j ∘ₗ TensorProduct.map (mapDeg 𝒜 ℬ F.toLinearMap hF.preserves k)
          (mapDeg 𝒜 ℬ F.toLinearMap hF.preserves l) :=
  TensorProduct.ext' fun x y => by
    simp only [LinearMap.comp_apply, comulMulStep, TensorProduct.map_tmul, LinearMap.id_apply]
    rw [← show TensorProduct.map _ _ (comulProjOf 𝒜 ΔA k k' j x) =
        comulProjOf ℬ ΔB k k' j (mapDeg 𝒜 ℬ F.toLinearMap hF.preserves k x) from LinearMap.congr_fun
      (comulProjOf_naturality 𝒜 ℬ ΔA ΔB F.toLinearMap hF.preserves hF.map_comul k k' j) x]
    exact TensorProduct.inductionOn (comulProjOf 𝒜 ΔA k k' j x) (fun p q => by
      simp only [LinearEquiv.coe_toLinearMap, TensorProduct.assoc_tmul, TensorProduct.map_tmul,
        LinearMap.id_apply, mulProj_tmul]
      exact congrArg (mapDeg 𝒜 ℬ F.toLinearMap hF.preserves k' p ⊗ₜ[R] ·) <|
        (LinearMap.congr_fun (mapDeg_comp_projSub 𝒜 ℬ F.toLinearMap hF.preserves l')
          (q.1 * y.1)).trans (congrArg (projSub ℬ l') (map_mul F q.1 y.1)))
      (fun _ _ h₁ h₂ => by simp only [map_add, TensorProduct.add_tmul, h₁, h₂])

end ComulMulStepGeneral

/-- The `k`-th antidiagonal tensor summand `𝒜 k.1 ⊗[R] 𝒜 (n - k.1)` of total degree `n`. -/
abbrev antidiagPiece {R A : Type*} [CommSemiring R] [AddCommMonoid A] [Module R A]
    (𝒜 : ℕ → Submodule R A) (n : ℕ) (k : Fin (n + 1)) : Type _ := 𝒜 k.1 ⊗[R] 𝒜 (n - k.1)

/-- Induced grade-preserving linear map on `⨁ k : Fin (n + 1), antidiagPiece 𝒜 n k`. -/
noncomputable def mapAntidiagSum {R A B : Type*} [CommSemiring R] [AddCommMonoid A] [Module R A]
    [AddCommMonoid B] [Module R B] (𝒜 : ℕ → Submodule R A) (ℬ : ℕ → Submodule R B) (F : A →ₗ[R] B)
    (hF : PreservesGrading 𝒜 ℬ F) (n : ℕ) :
    (⨁ k : Fin (n + 1), antidiagPiece 𝒜 n k) →ₗ[R] (⨁ k : Fin (n + 1), antidiagPiece ℬ n k) :=
  DirectSum.lmap fun k => TensorProduct.map (mapDeg 𝒜 ℬ F hF k.1) (mapDeg 𝒜 ℬ F hF (n - k.1))

section NatShift
variable {R A B : Type*} [CommSemiring R] [Semiring A] [Algebra R A]

section EndDefs
variable (𝒜 : ℕ → Submodule R A) [GradedAlgebra 𝒜] (Δ : A →ₗ[R] A ⊗[R] A) (n j : ℕ)

/-- Degree-`(-j)` shift endomorphism on `⨁ k : Fin (n + 1), 𝒜 k.1 ⊗[R] 𝒜 (n - k.1)`. -/
noncomputable def comulMulEnd : Module.End R (⨁ k : Fin (n + 1), antidiagPiece 𝒜 n k) :=
  DirectSum.toModule R (Fin (n + 1)) _ fun k => if _ : j ≤ k.1 then
    DirectSum.lof R (Fin (n + 1)) (antidiagPiece 𝒜 n) ⟨k.1 - j, by omega⟩ ∘ₗ
      comulMulStep 𝒜 Δ k.1 (n - k.1) (k.1 - j) (n - (k.1 - j)) j else 0

theorem comulMulEnd_lof_of_le {k : Fin (n + 1)} (hk : j ≤ k.1) (t : antidiagPiece 𝒜 n k) :
    comulMulEnd 𝒜 Δ n j (DirectSum.lof R (Fin (n + 1)) (antidiagPiece 𝒜 n) k t) =
      DirectSum.lof R (Fin (n + 1)) (antidiagPiece 𝒜 n) ⟨k.1 - j, by omega⟩
        (comulMulStep 𝒜 Δ k.1 (n - k.1) (k.1 - j) (n - (k.1 - j)) j t) := by simp [comulMulEnd, hk]

theorem comulMulEnd_lof_of_lt {k : Fin (n + 1)} (hk : k.1 < j) (t : antidiagPiece 𝒜 n k) :
    comulMulEnd 𝒜 Δ n j (DirectSum.lof R (Fin (n + 1)) (antidiagPiece 𝒜 n) k t) = 0 := by
  simp [comulMulEnd, Nat.not_le.mpr hk]

theorem component_comulMulEnd_lof {k i : Fin (n + 1)} :
    DirectSum.component R (Fin (n + 1)) (antidiagPiece 𝒜 n) i ∘ₗ comulMulEnd 𝒜 Δ n j ∘ₗ
        DirectSum.lof R (Fin (n + 1)) (antidiagPiece 𝒜 n) k =
      if i.1 + j = k.1 then comulMulStep 𝒜 Δ k.1 (n - k.1) i.1 (n - i.1) j else 0 := by
  split_ifs with h
  · obtain rfl : i = ⟨k.1 - j, Nat.lt_of_le_of_lt (Nat.sub_le _ _) k.2⟩ := Fin.ext (by dsimp; omega)
    exact LinearMap.ext fun _ => by simp [comulMulEnd_lof_of_le 𝒜 Δ n j (by omega : j ≤ k.1)]
  · refine LinearMap.ext fun t => by_cases (fun hjk : j ≤ k.1 => ?_) fun hjk => by
      simp [comulMulEnd_lof_of_lt 𝒜 Δ n j (by omega : k.1 < j)]
    rw [LinearMap.comp_apply, LinearMap.comp_apply, comulMulEnd_lof_of_le 𝒜 Δ n j hjk,
      DirectSum.lof_eq_of, ← DirectSum.apply_eq_component, LinearMap.zero_apply]
    exact DirectSum.of_eq_of_ne (β := antidiagPiece 𝒜 n) ⟨k.1 - j, by omega⟩ i _ fun e =>
      h (by have := congrArg Fin.val e; dsimp at this; omega)

theorem comulMulEnd_eq_zero_of_lt {n j : ℕ} (hjn : n < j) : comulMulEnd 𝒜 Δ n j = 0 :=
  DirectSum.linearMap_ext R fun _ => LinearMap.ext fun t =>
    comulMulEnd_lof_of_lt 𝒜 Δ n j (by omega) t

theorem comulMulEnd_naturality [Semiring B] [Algebra R B] (ℬ : ℕ → Submodule R B)
    [GradedAlgebra ℬ] {ΔB : B →ₗ[R] B ⊗[R] B} {F : A →ₐ[R] B} (hF : IsGradedComulHom 𝒜 ℬ Δ ΔB F) :
    mapAntidiagSum 𝒜 ℬ F.toLinearMap hF.preserves n ∘ₗ comulMulEnd 𝒜 Δ n j =
      comulMulEnd ℬ ΔB n j ∘ₗ mapAntidiagSum 𝒜 ℬ F.toLinearMap hF.preserves n :=
  DirectSum.linearMap_ext R fun k => LinearMap.ext fun t => by
    by_cases hjk : j ≤ k.1
    · simpa only [mapAntidiagSum, LinearMap.comp_apply, DirectSum.lmap_lof,
        comulMulEnd_lof_of_le _ _ _ _ hjk] using congrArg _ (LinearMap.congr_fun
        (comulMulStep_naturality 𝒜 ℬ hF k.1 (n - k.1) (k.1 - j) (n - (k.1 - j)) j) t)
    · simp [mapAntidiagSum, comulMulEnd_lof_of_lt _ _ _ _ (by omega : k.1 < j)]

end EndDefs

section StepAndEndLaws
variable {𝒜 : ℕ → Submodule R A} [GradedAlgebra 𝒜] {Δ : A →ₗ[R] A ⊗[R] A} {ε : R}

theorem IsSignedComulRec.zero_eq_one (h : IsSignedComulRec 𝒜 Δ ε) : 𝒜 0 = 1 :=
  (h.gen 0).trans (pow_zero _)

theorem IsSignedComulRec.comulMulStep_zero (h : IsSignedComulRec 𝒜 Δ ε) (k l : ℕ) :
    comulMulStep 𝒜 Δ k l k l 0 = LinearMap.id :=
  TensorProduct.ext' fun _ y => by
    simp [comulMulStep, h.comulProjOf_self_zero, projSub_of_mem 𝒜 y.2]

theorem IsSignedComulRec.comulMulStep_to_zero (h : IsSignedComulRec 𝒜 Δ ε) (m l : ℕ) :
    comulMulStep 𝒜 Δ m l 0 (m + l) m =
      TensorProduct.mk R (𝒜 0) (𝒜 (m + l)) ⟨1, SetLike.one_mem_graded 𝒜⟩ ∘ₗ mulDeg 𝒜 m l :=
  TensorProduct.ext' fun _ _ => by simp [comulMulStep, h.comulProjOf_zero_self]

theorem IsSignedPrimitivelyGenerated.comulMulStep_comp
    (h : IsSignedPrimitivelyGenerated 𝒜 Δ ε) {k₀ l₀ k₁ l₁ k₂ l₂ j₁ j₂ : ℕ}
    (hk₁ : k₁ + j₁ = k₀) (hk₂ : k₂ + j₂ = k₁) (hl₁ : j₁ + l₀ = l₁) (hl₂ : j₂ + l₁ = l₂) :
    comulMulStep 𝒜 Δ k₁ l₁ k₂ l₂ j₂ ∘ₗ comulMulStep 𝒜 Δ k₀ l₀ k₁ l₁ j₁ =
      (Nat.choose (j₂ + j₁) j₂) • comulMulStep 𝒜 Δ k₀ l₀ k₂ l₂ (j₂ + j₁) := by
  subst hk₁ hk₂ hl₁ hl₂
  let Φ (y : 𝒜 l₀) : 𝒜 k₂ ⊗[R] (𝒜 j₂ ⊗[R] 𝒜 j₁) →ₗ[R] 𝒜 k₂ ⊗[R] 𝒜 (j₂ + (j₁ + l₀)) :=
    TensorProduct.map .id (mulProj 𝒜 (j₂ + j₁) l₀ (j₂ + (j₁ + l₀))) ∘ₗ
      (TensorProduct.assoc R (𝒜 k₂) (𝒜 (j₂ + j₁)) (𝒜 l₀)).toLinearMap ∘ₗ
      (TensorProduct.mk R (𝒜 k₂ ⊗[R] 𝒜 (j₂ + j₁)) (𝒜 l₀)).flip y ∘ₗ
      TensorProduct.map .id (mulDeg 𝒜 j₂ j₁)
  refine TensorProduct.ext' fun x y => Eq.trans (b := Φ y
      (((TensorProduct.assoc R (𝒜 k₂) (𝒜 j₂) (𝒜 j₁)).toLinearMap ∘ₗ
        TensorProduct.map (comulProjOf 𝒜 Δ (k₂ + j₂) k₂ j₂) .id ∘ₗ
        comulProjOf 𝒜 Δ (k₂ + j₂ + j₁) (k₂ + j₂) j₁) x)) ?_ ?_
  · simp only [comulMulStep, LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.id_apply]
    refine TensorProduct.inductionOn (comulProjOf 𝒜 Δ (k₂ + j₂ + j₁) (k₂ + j₂) j₁ x)
      (fun p q => by
        simp only [LinearEquiv.coe_toLinearMap, TensorProduct.assoc_tmul, TensorProduct.map_tmul,
          LinearMap.id_apply]
        exact TensorProduct.inductionOn (comulProjOf 𝒜 Δ (k₂ + j₂) k₂ j₂ p) (fun _ s => by
          simp [Φ, mulProj_tmul, mulDeg_tmul, mul_assoc,
            projSub_of_mem 𝒜 (SetLike.mul_mem_graded s.2 (SetLike.mul_mem_graded q.2 y.2))])
          (fun _ _ h₁ h₂ => by simp only [TensorProduct.add_tmul, map_add, h₁, h₂]))
      (fun _ _ h₁ h₂ => by simp only [TensorProduct.add_tmul, map_add, h₁, h₂])
  · rw [h.comulProjOf_coassoc]
    simp only [Φ, LinearMap.comp_apply,
      ← LinearMap.comp_apply (f := TensorProduct.map .id (mulDeg _ _ _)), ← TensorProduct.map_comp,
      LinearMap.id_comp, h.mulDeg_comp_comulProjOf j₂ j₁, ← Nat.cast_smul_eq_nsmul R,
      TensorProduct.map_smul_right, TensorProduct.map_id, LinearMap.smul_apply, LinearMap.id_apply,
      map_smul, LinearMap.flip_apply, TensorProduct.mk_apply, comulMulStep, TensorProduct.map_tmul]

theorem IsSignedPrimitivelyGenerated.comulMulStep_sub_one_add
    (h : IsSignedPrimitivelyGenerated 𝒜 Δ ε) (m : ℕ) :
    comulMulStep 𝒜 Δ (m + 1) 1 1 (m + 1) m +
        ε ^ (m + 1) • (TensorProduct.comm R (𝒜 (m + 1)) (𝒜 1)).toLinearMap =
      comulProjOf 𝒜 Δ (m + 2) 1 (m + 1) ∘ₗ mulDeg 𝒜 (m + 1) 1 :=
  TensorProduct.ext' fun x y => by
    simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.comp_apply, comulMulStep,
      TensorProduct.map_tmul, LinearMap.id_apply, mulDeg_tmul, comulProjOf_apply,
      LinearEquiv.coe_toLinearMap, TensorProduct.comm_tmul]
    rw [h.projTensor_mul_right y.2 x.1 1 (m + 1),
      show projTensor 𝒜 𝒜 0 (m + 1) (Δ x.1) = ⟨1, SetLike.one_mem_graded 𝒜⟩ ⊗ₜ[R] x from
        h.comulProjOf_zero_self (m + 1) x, TensorProduct.map_tmul, LinearMap.id_apply,
      show mulRightShift 𝒜 y.2 1 ⟨1, SetLike.one_mem_graded 𝒜⟩ = y from Subtype.ext (one_mul y.1),
      add_comm _ (ε ^ (m + 1) • (y ⊗ₜ[R] x))]
    congr 1
    exact TensorProduct.inductionOn (projTensor 𝒜 𝒜 1 m (Δ x.1)) (fun p _ => by
      simp only [TensorProduct.map_tmul, TensorProduct.assoc_tmul, LinearMap.id_apply, mulProj_add]
      exact congrArg (p ⊗ₜ[R] ·) (Subtype.ext rfl))
      (fun _ _ ha hb => by simp only [TensorProduct.add_tmul, map_add, ha, hb])

theorem IsSignedComulRec.comulMulEnd_zero (h : IsSignedComulRec 𝒜 Δ ε) (n : ℕ) :
    comulMulEnd 𝒜 Δ n 0 = 1 := DirectSum.linearMap_ext R fun k => LinearMap.ext fun _ => by
  simp [comulMulEnd_lof_of_le 𝒜 Δ n 0 (Nat.zero_le k.1), h.comulMulStep_zero]

theorem IsSignedPrimitivelyGenerated.comulMulEnd_comp
    (h : IsSignedPrimitivelyGenerated 𝒜 Δ ε) (n j₁ j₂ : ℕ) :
    comulMulEnd 𝒜 Δ n j₂ ∘ₗ comulMulEnd 𝒜 Δ n j₁ =
      (Nat.choose (j₂ + j₁) j₂) • comulMulEnd 𝒜 Δ n (j₂ + j₁) :=
  DirectSum.linearMap_ext R fun k => LinearMap.ext fun t => by
    by_cases h12 : j₂ + j₁ ≤ k.1
    · have hcomp := LinearMap.congr_fun (h.comulMulStep_comp (k₀ := k.1) (l₀ := n - k.1)
        (k₁ := k.1 - j₁) (l₁ := n - (k.1 - j₁)) (k₂ := k.1 - j₁ - j₂) (l₂ := n - (k.1 - j₁ - j₂))
        (j₁ := j₁) (j₂ := j₂) (by omega) (by omega) (by omega) (by omega)) t
      simp only [LinearMap.comp_apply, LinearMap.smul_apply] at hcomp ⊢
      rw [comulMulEnd_lof_of_le 𝒜 Δ n j₁ (k := k) (by omega),
        comulMulEnd_lof_of_le 𝒜 Δ n j₂ (k := ⟨k.1 - j₁, by omega⟩) (by dsimp; omega),
        comulMulEnd_lof_of_le 𝒜 Δ n (j₂ + j₁) (k := k) h12, ← map_nsmul, hcomp]
      let g (m : ℕ) (hm : m < n + 1) := DirectSum.lof R (Fin (n + 1)) (antidiagPiece 𝒜 n) ⟨m, hm⟩
        ((j₂ + j₁).choose j₂ • comulMulStep 𝒜 Δ k.1 (n - k.1) m (n - m) (j₂ + j₁) t)
      exact (show ∀ {m₁ m₂} h₁ h₂ (_ : m₁ = m₂), g m₁ h₁ = g m₂ h₂ from fun _ _ h => h ▸ rfl)
        _ _ (by dsimp; omega)
    · by_cases h1 : j₁ ≤ k.1
      · simp [comulMulEnd_lof_of_lt 𝒜 Δ n (j₂ + j₁) (k := k) (by omega),
          comulMulEnd_lof_of_le 𝒜 Δ n j₁ (k := k) h1,
          comulMulEnd_lof_of_lt 𝒜 Δ n j₂ (k := ⟨k.1 - j₁, by omega⟩) (by dsimp; omega)]
      · simp [comulMulEnd_lof_of_lt 𝒜 Δ n (j₂ + j₁) (k := k) (by omega),
          comulMulEnd_lof_of_lt 𝒜 Δ n j₁ (k := k) (by omega)]

theorem IsSignedPrimitivelyGenerated.comulMulEnd_one_pow
    (h : IsSignedPrimitivelyGenerated 𝒜 Δ ε) (n r : ℕ) :
    comulMulEnd 𝒜 Δ n 1 ^ r = r.factorial • comulMulEnd 𝒜 Δ n r := by
  induction r with
  | zero => simp [h.comulMulEnd_zero n]
  | succ r ih =>
    rw [pow_succ', Module.End.mul_eq_comp, ih, LinearMap.comp_smul, h.comulMulEnd_comp, smul_smul,
      Nat.add_comm 1 r, Nat.choose_one_right, mul_comm, ← Nat.factorial_succ]

end StepAndEndLaws
end NatShift

theorem IsSignedPrimitivelyGenerated.comulMulStep_sub_one {R A : Type*} [CommRing R] [Ring A]
    [Algebra R A] {𝒜 : ℕ → Submodule R A} [GradedAlgebra 𝒜] {Δ : A →ₗ[R] A ⊗[R] A} {ε : R}
    (h : IsSignedPrimitivelyGenerated 𝒜 Δ ε) (m : ℕ) :
    comulMulStep 𝒜 Δ (m + 1) 1 1 (m + 1) m =
      comulProjOf 𝒜 Δ (m + 2) 1 (m + 1) ∘ₗ mulDeg 𝒜 (m + 1) 1 -
        ε ^ (m + 1) • (TensorProduct.comm R (𝒜 (m + 1)) (𝒜 1)).toLinearMap :=
  eq_sub_of_add_eq (h.comulMulStep_sub_one_add m)

/-- An algebra map vanishing on degree `1` vanishes on all positive degrees of a
degree-`1`-generated graded algebra. -/
theorem algHom_eq_zero_of_mem_succ {R A B : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    [Semiring B] [Algebra R B] (𝒜 : ℕ → Submodule R A) (hgen : ∀ n, 𝒜 n = (𝒜 1) ^ n)
    (F : A →ₐ[R] B) (h1 : ∀ x ∈ 𝒜 1, F x = 0) {r : ℕ} {x : A} (hx : x ∈ 𝒜 (r + 1)) :
    F x = 0 := by
  rw [hgen, pow_succ'] at hx
  refine Submodule.mul_induction_on hx (fun u hu _ _ => by rw [map_mul, h1 u hu, zero_mul])
    fun _ _ ha hb => by rw [map_add, ha, hb, add_zero]

/-- Any algebra endomorphism fixes degree `0` when `𝒜 0 = 1`. -/
theorem algHom_eq_self_of_mem_zero {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    (𝒜 : ℕ → Submodule R A) (h0 : 𝒜 0 = 1) (F : A →ₐ[R] A) {x : A} (hx : x ∈ 𝒜 0) :
    F x = x := by
  rw [h0, Submodule.one_eq_range] at hx
  obtain ⟨r, rfl⟩ := hx
  exact AlgHom.commutes F r

end GradedAlgebra
