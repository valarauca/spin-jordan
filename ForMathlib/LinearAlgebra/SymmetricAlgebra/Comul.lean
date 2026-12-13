/-
Copyright (c) 2026 Spin-Jordan Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ForMathlib.LinearAlgebra.End.Iterate
import ForMathlib.RingTheory.GradedAlgebra.Contraction
import Mathlib.RingTheory.Bialgebra.SymmetricAlgebra
import TauCeti.LinearAlgebra.SymmetricAlgebra.Functoriality
import TauCeti.LinearAlgebra.SymmetricAlgebra.Grading
import TauCeti.LinearAlgebra.SymmetricAlgebra.Homogeneous
import TauCeti.LinearAlgebra.SymmetricAlgebra.Semilinear

/-!
# Comultiplication, Convolution, Vandermonde Retraction, and Tensor Splitting for `SymmetricAlgebra`

Thin instantiation of `ForMathlib.RingTheory.Bialgebra.Convolution` and
`ForMathlib.RingTheory.GradedAlgebra.{DegreeOps,Bialgebra}` for `SymmetricAlgebra R M` over
arbitrary `[CommSemiring R]` and `[AddCommMonoid M] [Module R M]`:
* Functorial bialgebra hom `SymmetricAlgebra.mapBialgHom` and primitive generation
  `SymmetricAlgebra.isPrimitivelyGenerated`.
* Graded operations `mapDeg` (bridged to `TauCeti.SymmetricAlgebra.homogeneousSubmoduleMapₛₗ`),
  `mulDeg`, `comulDeg`, `comulDeg_naturality`.
* Vandermonde retraction `mulDeg_comp_comulDeg` and operator Vandermonde `choose_smul_mapDeg`.
* Convolution identities `map_add`, `map_sum`, and graded perturbation expansions
  `mapDeg_add`, `mapDeg_add_sub`, `mapDeg_one_add`, `mapDeg_one_add_sub_one`.
* Universal biproduct-to-tensor splittings `prodEquiv`, `prodHomogeneousEquiv` (+ naturality),
  and `piEquiv` (with no `[DecidableEq]` requirement).
-/

open scoped DirectSum TensorProduct

namespace SymmetricAlgebra

section BialgebraCore
variable (R : Type*) [CommSemiring R]
  {M N P : Type*} [AddCommMonoid M] [Module R M]
  [AddCommMonoid N] [Module R N] [AddCommMonoid P] [Module R P]

/-- Comultiplication of `SymmetricAlgebra R M` as an algebra homomorphism. -/
noncomputable abbrev comul (M : Type*) [AddCommMonoid M] [Module R M] :
    SymmetricAlgebra R M →ₐ[R] SymmetricAlgebra R M ⊗[R] SymmetricAlgebra R M :=
  Bialgebra.comulAlgHom R (SymmetricAlgebra R M)

theorem map_comp_comul_algHom (f : M →ₗ[R] N) :
    (Algebra.TensorProduct.map (map R f) (map R f)).comp (comul R M) =
      (comul R N).comp (map R f) := by
  refine algHom_ext ?_; ext v
  simp [comul, Bialgebra.comulAlgHom_apply, comul_ι]

theorem map_comp_comul (f : M →ₗ[R] N) :
    TensorProduct.map (map R f).toLinearMap (map R f).toLinearMap ∘ₗ Coalgebra.comul =
      Coalgebra.comul ∘ₗ (map R f).toLinearMap :=
  congrArg AlgHom.toLinearMap (map_comp_comul_algHom R f)

theorem counit_comp_map_algHom (f : M →ₗ[R] N) :
    (Bialgebra.counitAlgHom R (SymmetricAlgebra R N)).comp (map R f) =
      Bialgebra.counitAlgHom R (SymmetricAlgebra R M) := by
  refine algHom_ext ?_; ext v
  change Coalgebra.counit (R := R) (map R f (ι R M v)) = Coalgebra.counit (R := R) (ι R M v)
  rw [map_apply_ι, counit_ι, counit_ι]

theorem counit_comp_map (f : M →ₗ[R] N) :
    Coalgebra.counit ∘ₗ (map R f).toLinearMap = Coalgebra.counit :=
  congrArg AlgHom.toLinearMap (counit_comp_map_algHom R f)

/-- Functorial bialgebra homomorphism induced by `f : M →ₗ[R] N`. -/
noncomputable def mapBialgHom (f : M →ₗ[R] N) :
    SymmetricAlgebra R M →ₐc[R] SymmetricAlgebra R N :=
  { map R f with
    map_smul' := map_smul (map R f)
    counit_comp := counit_comp_map R f
    map_comp_comul := map_comp_comul R f }

@[simp] theorem mapBialgHom_toAlgHom (f : M →ₗ[R] N) :
    (mapBialgHom R f).toAlgHom = map R f := rfl

@[simp] theorem mapBialgHom_apply (f : M →ₗ[R] N) (x : SymmetricAlgebra R M) :
    mapBialgHom R f x = map R f x := rfl

@[simp] theorem map_zero :
    map R (0 : M →ₗ[R] N) =
      Bialgebra.counitTo R (SymmetricAlgebra R M) (SymmetricAlgebra R N) :=
  Bialgebra.eq_counitTo_of_apply_eq_zero (ι R M) algHom_ext (counit_ι R M) fun v => by simp

/-- `SymmetricAlgebra R M` is primitively generated in degree `1`. -/
theorem isPrimitivelyGenerated (M : Type*) [AddCommMonoid M] [Module R M] :
    GradedAlgebra.IsPrimitivelyGenerated (TauCeti.SymmetricAlgebra.homogeneousSubmodule R M) where
  gen n := by simp [TauCeti.SymmetricAlgebra.homogeneousSubmodule]
  prim x hx := by
    rw [TauCeti.SymmetricAlgebra.homogeneousSubmodule, pow_one] at hx
    obtain ⟨v, rfl⟩ := hx
    exact comul_ι R M v

end BialgebraCore

section GradedBialgebra
variable (R : Type*) [CommSemiring R]
  {M N : Type*} [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]

theorem preservesGrading_map (f : M →ₗ[R] N) :
    GradedAlgebra.PreservesGrading (TauCeti.SymmetricAlgebra.homogeneousSubmodule R M)
      (TauCeti.SymmetricAlgebra.homogeneousSubmodule R N) (map R f) :=
  fun _ _ hx => TauCeti.SymmetricAlgebra.map_mem_homogeneousSubmodule f hx

/-- Degree-`m` restriction of `SymmetricAlgebra.map R f`. -/
noncomputable abbrev mapDeg (f : M →ₗ[R] N) (m : ℕ) :
    TauCeti.SymmetricAlgebra.homogeneousSubmodule R M m →ₗ[R]
      TauCeti.SymmetricAlgebra.homogeneousSubmodule R N m :=
  GradedAlgebra.mapDeg (TauCeti.SymmetricAlgebra.homogeneousSubmodule R M)
    (TauCeti.SymmetricAlgebra.homogeneousSubmodule R N) (map R f).toLinearMap
    (preservesGrading_map R f) m

/-- Bridge between `SymmetricAlgebra.mapDeg` and `TauCeti`'s semilinear graded map. -/
theorem mapDeg_eq_homogeneousSubmoduleMapₛₗ (f : M →ₗ[R] N) (m : ℕ) :
    mapDeg R f m = TauCeti.SymmetricAlgebra.homogeneousSubmoduleMapₛₗ f m :=
  LinearMap.ext fun x => Subtype.ext (by
    rw [TauCeti.SymmetricAlgebra.coe_homogeneousSubmoduleMapₛₗ_apply, mapₛₗ_eq_map]; rfl)

@[simp] theorem mapDeg_id (m : ℕ) :
    mapDeg R (LinearMap.id : M →ₗ[R] M) m = LinearMap.id :=
  GradedAlgebra.mapDeg_eq_id_of_algHom _ _ (map_id R) m

theorem mapDeg_comp {P : Type*} [AddCommMonoid P] [Module R P]
    (g : N →ₗ[R] P) (f : M →ₗ[R] N) (m : ℕ) :
    mapDeg R (g.comp f) m = (mapDeg R g m).comp (mapDeg R f m) :=
  GradedAlgebra.mapDeg_eq_comp_of_algHom _ _ _ _ _ _ (map_comp_map R f g).symm m

theorem mapDeg_surjective {f : M →ₗ[R] N} (hf : Function.Surjective f) (m : ℕ) :
    Function.Surjective (mapDeg R f m) :=
  GradedAlgebra.mapDeg_surjective_of_eq_pow_one _ _ (fun k => by
      simp [TauCeti.SymmetricAlgebra.homogeneousSubmodule]) (preservesGrading_map R f)
    (fun ⟨y, hy⟩ => by
      rw [TauCeti.SymmetricAlgebra.homogeneousSubmodule, pow_one] at hy
      obtain ⟨w, rfl⟩ := hy
      obtain ⟨v, rfl⟩ := hf w
      exact ⟨⟨ι R M v, by simp [TauCeti.SymmetricAlgebra.homogeneousSubmodule]⟩,
        Subtype.ext (map_apply_ι R f v)⟩) m

/-- Linear equivalence on `Sym^m` induced by a linear equivalence `e : M ≃ₗ[R] N`. -/
noncomputable def mapDegEquiv (e : M ≃ₗ[R] N) (m : ℕ) :
    ↥(TauCeti.SymmetricAlgebra.homogeneousSubmodule R M m) ≃ₗ[R]
      ↥(TauCeti.SymmetricAlgebra.homogeneousSubmodule R N m) :=
  GradedAlgebra.mapDegEquiv _ _ (mapEquiv R e)
    (fun d x hx => by simpa [mapEquiv_apply] using preservesGrading_map R e.toLinearMap d x hx)
    (fun d y hy => by
      simpa [mapEquiv_symm, mapEquiv_apply] using
        preservesGrading_map R e.symm.toLinearMap d y hy) m

@[simp] theorem mapDegEquiv_toLinearMap (e : M ≃ₗ[R] N) (m : ℕ) :
    (mapDegEquiv R e m).toLinearMap = mapDeg R e.toLinearMap m :=
  LinearMap.ext fun x => Subtype.ext (mapEquiv_apply R e x.1)

@[simp] theorem mapDegEquiv_symm_toLinearMap (e : M ≃ₗ[R] N) (m : ℕ) :
    (mapDegEquiv R e m).symm.toLinearMap = mapDeg R e.symm.toLinearMap m :=
  LinearMap.ext fun y => Subtype.ext <| by
    change (mapEquiv R e).symm y.1 = map R e.symm.toLinearMap y.1
    rw [mapEquiv_symm, mapEquiv_apply]

/-- Homogeneous multiplication `Sym^{d₁} M ⊗ Sym^{d₂} M →ₗ[R] Sym^{d₁+d₂} M`. -/
noncomputable abbrev mulDeg (M : Type*) [AddCommMonoid M] [Module R M] (d₁ d₂ : ℕ) :=
  GradedAlgebra.mulDeg (TauCeti.SymmetricAlgebra.homogeneousSubmodule R M) d₁ d₂

/-- Homogeneous comultiplication `Sym^{d₁+d₂} M →ₗ[R] Sym^{d₁} M ⊗ Sym^{d₂} M`. -/
noncomputable abbrev comulDeg (M : Type*) [AddCommMonoid M] [Module R M] (d₁ d₂ : ℕ) :=
  GradedAlgebra.comulDeg (TauCeti.SymmetricAlgebra.homogeneousSubmodule R M) d₁ d₂

theorem comulDeg_naturality (f : M →ₗ[R] N) (d₁ d₂ : ℕ) :
    TensorProduct.map (mapDeg R f d₁) (mapDeg R f d₂) ∘ₗ comulDeg R M d₁ d₂ =
      comulDeg R N d₁ d₂ ∘ₗ mapDeg R f (d₁ + d₂) :=
  GradedAlgebra.comulDeg_naturality
    (TauCeti.SymmetricAlgebra.homogeneousSubmodule R M)
    (TauCeti.SymmetricAlgebra.homogeneousSubmodule R N)
    (mapBialgHom R f).toCoalgHom
    (fun _ _ hx => TauCeti.SymmetricAlgebra.map_mem_homogeneousSubmodule f hx) d₁ d₂

theorem mulDeg_comp_comulDeg (M : Type*) [AddCommMonoid M] [Module R M] (d₁ d₂ : ℕ) :
    mulDeg R M d₁ d₂ ∘ₗ comulDeg R M d₁ d₂ = (Nat.choose (d₁ + d₂) d₁) • LinearMap.id :=
  GradedAlgebra.mulDeg_comp_comulDeg (TauCeti.SymmetricAlgebra.homogeneousSubmodule R M)
    (isPrimitivelyGenerated R M) d₁ d₂

theorem choose_smul_mapDeg (f : M →ₗ[R] N) (d₁ d₂ : ℕ) :
    (Nat.choose (d₁ + d₂) d₁) • mapDeg R f (d₁ + d₂) =
      mulDeg R N d₁ d₂ ∘ₗ TensorProduct.map (mapDeg R f d₁) (mapDeg R f d₂) ∘ₗ
        comulDeg R M d₁ d₂ :=
  (isPrimitivelyGenerated R M).choose_smul_mapDeg _ _ (map R f) (preservesGrading_map R f) d₁ d₂

end GradedBialgebra

section Convolution
variable (R : Type*) [CommSemiring R]
  {M N : Type*} [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]

/-- `SymmetricAlgebra.map` turns addition of linear maps into bialgebra convolution. -/
theorem map_add (f g : M →ₗ[R] N) :
    map R (f + g) = Bialgebra.convAlgHom (map R f) (map R g) :=
  Bialgebra.eq_convAlgHom_of_apply_eq_add (ι R M) algHom_ext (comul_ι R M) fun v => by simp

/-- `SymmetricAlgebra.map` turns finite sums of linear maps into iterated convolution. -/
theorem map_sum {κ : Type*} (s : Finset κ) (f : κ → M →ₗ[R] N) :
    map R (∑ i ∈ s, f i) = Bialgebra.convProd s (fun i => map R (f i)) :=
  Bialgebra.eq_convProd_of_apply_eq_sum (ι R M) algHom_ext (comul_ι R M) (counit_ι R M) s _
    fun v => by simp

/-- Bundled graded-convolution witness for `map R (f + g) = map R f * map R g`. -/
theorem isGradedConv_add (f g : M →ₗ[R] N) :
    GradedAlgebra.IsGradedConv (TauCeti.SymmetricAlgebra.homogeneousSubmodule R M)
      (TauCeti.SymmetricAlgebra.homogeneousSubmodule R N)
      (map R f).toLinearMap (map R g).toLinearMap (map R (f + g)).toLinearMap :=
  GradedAlgebra.IsGradedConv.of_convAlgHom_family (preservesGrading_map R) (map_add R f g)

/-- Degree-`m` additive perturbation expansion for `mapDeg R (f + g) m`. -/
theorem mapDeg_add (f g : M →ₗ[R] N) (m : ℕ) :
    mapDeg R (f + g) m = mapDeg R f m + (isGradedConv_add R f g).perturb _ _ m :=
  (isPrimitivelyGenerated R M).mapDeg_convAlgHom (isGradedConv_add R f g) m

/-- Degree-`m` additive perturbation expansion for `mapDeg R (1 + g) m`. -/
theorem mapDeg_one_add (g : Module.End R M) (m : ℕ) :
    mapDeg R (1 + g) m = LinearMap.id + (isGradedConv_add R 1 g).perturb _ _ m :=
  (isPrimitivelyGenerated R M).mapDeg_convAlgHom_one (isGradedConv_add R 1 g) (map_id R) m

end Convolution

section ConvolutionRing
variable (R : Type*) [CommRing R]
  {M N : Type*} [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]

/-- Degree-`m` subtraction perturbation expansion `mapDeg (f + g) m - mapDeg f m`. -/
theorem mapDeg_add_sub (f g : M →ₗ[R] N) (m : ℕ) :
    mapDeg R (f + g) m - mapDeg R f m = (isGradedConv_add R f g).perturb _ _ m :=
  (isPrimitivelyGenerated R M).mapDeg_convAlgHom_sub (isGradedConv_add R f g) m

/-- Degree-`m` subtraction perturbation expansion `mapDeg (1 + g) m - 1`. -/
theorem mapDeg_one_add_sub_one (g : Module.End R M) (m : ℕ) :
    mapDeg R (1 + g) m - LinearMap.id = (isGradedConv_add R 1 g).perturb _ _ m :=
  (isPrimitivelyGenerated R M).mapDeg_convAlgHom_one_sub (isGradedConv_add R 1 g) (map_id R) m

end ConvolutionRing

section Splittings
variable (R : Type*) [CommSemiring R]
  (M N : Type*) [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]

/-- Exponential splitting `Sym(M × N) ≃ₐ[R] Sym(M) ⊗[R] Sym(N)` via `Bialgebra.tensorEquiv`. -/
noncomputable def prodEquiv :
    SymmetricAlgebra R (M × N) ≃ₐ[R] SymmetricAlgebra R M ⊗[R] SymmetricAlgebra R N :=
  Bialgebra.tensorEquiv (map R (LinearMap.fst R M N)) (map R (LinearMap.snd R M N))
    (mapBialgHom R (LinearMap.inl R M N)) (mapBialgHom R (LinearMap.inr R M N))
    (by simp [map_comp_map]) (by simp [map_comp_map])
    (by simp [map_comp_map]) (by simp [map_comp_map])
    (by
      rw [mapBialgHom_toAlgHom, mapBialgHom_toAlgHom, map_comp_map, map_comp_map, ← map_add]
      have h : (LinearMap.inl R M N).comp (LinearMap.fst R M N) +
          (LinearMap.inr R M N).comp (LinearMap.snd R M N) = LinearMap.id :=
        LinearMap.ext fun ⟨_, _⟩ => by simp
      rw [h, map_id])

@[simp] theorem prodEquiv_symm_tmul (x : SymmetricAlgebra R M) (y : SymmetricAlgebra R N) :
    (prodEquiv R M N).symm (x ⊗ₜ[R] y) =
      map R (LinearMap.inl R M N) x * map R (LinearMap.inr R M N) y := by
  unfold prodEquiv
  exact Bialgebra.tensorEquiv_symm_tmul _ _ _ _ _ _ _ _ _ x y

@[simp] theorem prodEquiv_ι (x : M × N) :
    prodEquiv R M N (ι R (M × N) x) = ι R M x.1 ⊗ₜ[R] 1 + 1 ⊗ₜ[R] ι R N x.2 := by
  have hx : ι R (M × N) x =
      mapBialgHom R (LinearMap.inl R M N) (ι R M x.1) +
        mapBialgHom R (LinearMap.inr R M N) (ι R N x.2) := by
    rw [mapBialgHom_apply, mapBialgHom_apply, map_apply_ι, map_apply_ι, ← _root_.map_add]
    congr 1; ext <;> simp
  rw [hx, _root_.map_add]
  unfold prodEquiv
  rw [Bialgebra.tensorEquiv_apply_i₁, Bialgebra.tensorEquiv_apply_i₂]

/-- Bundled graded multiplicative splitting `Sym(M × N) ≃ₗ[R] Sym(M) ⊗[R] Sym(N)`. -/
noncomputable def prodSplitting :
    GradedAlgebra.GradedProdSplitting (TauCeti.SymmetricAlgebra.homogeneousSubmodule R M)
      (TauCeti.SymmetricAlgebra.homogeneousSubmodule R N)
      (TauCeti.SymmetricAlgebra.homogeneousSubmodule R (M × N)) :=
  ⟨⟨(prodEquiv R M N).toLinearEquiv, map R _, map R _, prodEquiv_symm_tmul R M N⟩,
    preservesGrading_map R _, preservesGrading_map R _⟩

/-- Graded exponential splitting `Sym^m(M × N) ≃ₗ[R] ⨁_{j ≤ m} Sym^j M ⊗ Sym^{m-j} N`. -/
noncomputable def prodHomogeneousEquiv (m : ℕ) :
    TauCeti.SymmetricAlgebra.homogeneousSubmodule R (M × N) m ≃ₗ[R]
      ⨁ j : Fin (m + 1),
        TauCeti.SymmetricAlgebra.homogeneousSubmodule R M j.1 ⊗[R]
          TauCeti.SymmetricAlgebra.homogeneousSubmodule R N (m - j.1) :=
  (prodSplitting R M N).homogeneousEquiv m

/-- Naturality of `prodHomogeneousEquiv` under `Prod.map` linear maps `f.prodMap g`. -/
theorem prodHomogeneousEquiv_naturality {M' N' : Type*}
    [AddCommMonoid M'] [Module R M'] [AddCommMonoid N'] [Module R N']
    (f : M →ₗ[R] M') (g : N →ₗ[R] N') (m : ℕ) :
    (prodHomogeneousEquiv R M' N' m).toLinearMap ∘ₗ mapDeg R (f.prodMap g) m =
      DirectSum.lmap (fun j : Fin (m + 1) =>
          TensorProduct.map (mapDeg R f j.1) (mapDeg R g (m - j.1))) ∘ₗ
        (prodHomogeneousEquiv R M N m).toLinearMap :=
  (prodSplitting R M N).homogeneousEquiv_naturality (prodSplitting R M' N')
    (by simp [prodSplitting, map_comp_map]) (by simp [prodSplitting, map_comp_map]) m

end Splittings

section PiSplitting
variable (R : Type*) [CommSemiring R] {κ : Type*} [Fintype κ] (M : κ → Type*)
  [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)]

/-- Finite-product exponential splitting `Sym(∀ i, M i) ≃ₐ[R] ⨂[R] i, Sym(M i)` (no
`[DecidableEq κ]` required). -/
noncomputable def piEquiv :
    SymmetricAlgebra R (∀ i, M i) ≃ₐ[R] ⨂[R] i, SymmetricAlgebra R (M i) := by
  classical
  refine Bialgebra.piTensorEquiv
    (fun i => map R (LinearMap.proj (R := R) (φ := M) i))
    (fun i => mapBialgHom R (LinearMap.single R M i))
    (fun i => by rw [mapBialgHom_toAlgHom, map_comp_map, LinearMap.proj_comp_single_same, map_id])
    (fun i k hik => by
      rw [mapBialgHom_toAlgHom, map_comp_map, LinearMap.proj_comp_single_ne R M i k hik, map_zero])
    ?_
  have hconv : Bialgebra.convProd Finset.univ
      (fun i => (mapBialgHom R (LinearMap.single R M i)).toAlgHom.comp
        (map R (LinearMap.proj (R := R) (φ := M) i))) =
      map R (∑ i : κ, (LinearMap.single R M i).comp (LinearMap.proj (R := R) (φ := M) i)) := by
    rw [map_sum]; simp [map_comp_map]
  rw [hconv, Bialgebra.sum_single_comp_proj, map_id]

@[simp] theorem piEquiv_symm_tprod [DecidableEq κ] (x : ∀ i, SymmetricAlgebra R (M i)) :
    (piEquiv R M).symm (PiTensorProduct.tprod R x) =
      ∏ i : κ, map R (LinearMap.single R M i) (x i) := by
  unfold piEquiv
  simp [Bialgebra.single_eq_classical]

end PiSplitting

section SymTwo

/-- Basis-free identification `ker (comm - 1) ≃ₗ[R] Sym^2(V)` over `[CommRing R]` with
`IsUnit (2 : R)`, instantiated from `IsSignedPrimitivelyGenerated.tensorKerEquivDegTwo`. -/
noncomputable def tensorSymEquivSymTwo (R V : Type*) [CommRing R] [AddCommGroup V] [Module R V]
    (h2 : IsUnit (2 : R)) :
    ↥(LinearMap.ker ((TensorProduct.comm R V V).toLinearMap - 1)) ≃ₗ[R]
      ↥(TauCeti.SymmetricAlgebra.homogeneousSubmodule R V 2) :=
  let e₁ := (TauCeti.SymmetricAlgebra.homogeneousSubmoduleOneEquiv R V).symm
  (Module.End.kerEquiv (N' := (TensorProduct.comm R _ _).toLinearMap - (1 : R) • 1)
    (TensorProduct.congr e₁ e₁)
    (TensorProduct.ext' fun _ _ => by simp [Module.End.one_eq_id])).trans
    (((isPrimitivelyGenerated R V).toSigned _).tensorKerEquivDegTwo h2)

theorem tensorSymEquivSymTwo_natural {R V W : Type*} [CommRing R]
    [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
    (h2 : IsUnit (2 : R)) (f : V →ₗ[R] W) :
    (tensorSymEquivSymTwo R W h2).toLinearMap ∘ₗ
        ((TensorProduct.map f f).domRestrict _).codRestrict
          (LinearMap.ker ((TensorProduct.comm R W W).toLinearMap - 1))
          (fun t => LinearMap.mem_ker.mpr <| by
            change TensorProduct.comm R W W (TensorProduct.map f f t.1) -
              TensorProduct.map f f t.1 = 0
            rw [← TensorProduct.map_comm, ← _root_.map_sub,
              show TensorProduct.comm R V V t.1 - t.1 = 0 from LinearMap.mem_ker.mp t.2,
              _root_.map_zero]) =
      mapDeg R f 2 ∘ₗ (tensorSymEquivSymTwo R V h2).toLinearMap := by
  let eV := (TauCeti.SymmetricAlgebra.homogeneousSubmoduleOneEquiv R V).symm
  let eW := (TauCeti.SymmetricAlgebra.homogeneousSubmoduleOneEquiv R W).symm
  have htm : (TensorProduct.congr eW eW).toLinearMap ∘ₗ TensorProduct.map f f =
      TensorProduct.map (mapDeg R f 1) (mapDeg R f 1) ∘ₗ (TensorProduct.congr eV eV).toLinearMap :=
    TensorProduct.ext' fun _ _ => by
      have h1 : ∀ x, mapDeg R f 1 (eV x) = eW (f x) := fun x => Subtype.ext (map_apply_ι R f x)
      simp [h1]
  refine LinearMap.ext fun t => ?_
  have ht := (Module.End.kerEquiv (N' := (TensorProduct.comm R _ _).toLinearMap - (1 : R) • 1)
    (TensorProduct.congr eV eV) (TensorProduct.ext' fun _ _ => by simp [Module.End.one_eq_id]) t).2
  have hnat := LinearMap.congr_fun
    (((isPrimitivelyGenerated R V).toSigned _).tensorKerEquivDegTwo_natural
      ((isPrimitivelyGenerated R W).toSigned _) h2 (map R f) (preservesGrading_map R f)) ⟨_, ht⟩
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearMap.codRestrict_apply,
    LinearMap.domRestrict_apply, tensorSymEquivSymTwo, LinearEquiv.trans_apply,
    GradedAlgebra.IsSignedPrimitivelyGenerated.tensorKerEquivDegTwo_apply, Module.End.kerEquiv,
    Module.End.kerPowEquiv, Module.End.submoduleEquivOfMapsTo] at hnat ⊢
  change (↑h2.unit⁻¹ : R) • mulDeg R W 1 1 ((TensorProduct.congr eW eW) (TensorProduct.map f f t.1))
    = _
  rw [show (TensorProduct.congr eW eW) (TensorProduct.map f f t.1) =
    TensorProduct.map (mapDeg R f 1) (mapDeg R f 1) ((TensorProduct.congr eV eV) t.1) from
      LinearMap.congr_fun htm t.1]
  exact hnat

end SymTwo

end SymmetricAlgebra
