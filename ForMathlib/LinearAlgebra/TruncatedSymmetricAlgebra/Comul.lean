/-
Copyright (c) 2026 Spin-Jordan Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ForMathlib.LinearAlgebra.SymmetricAlgebra.Comul
import ForMathlib.LinearAlgebra.TruncatedSymmetricAlgebra.Basic
import ForMathlib.RingTheory.GradedAlgebra.Bialgebra
import ForMathlib.RingTheory.GradedAlgebra.PiSplitting
import Mathlib.Algebra.MonoidAlgebra.Basic

/-!
# Comultiplication, Coideal Criteria, Vandermonde–Lucas Retraction, and Splitting for
`TruncatedSymmetricAlgebra`

Thin instantiation of `ForMathlib.RingTheory.Bialgebra.Convolution` and
`ForMathlib.RingTheory.GradedAlgebra.{DegreeOps,Bialgebra}` for `TruncatedSymmetricAlgebra R n M`:
* Coideal pullback along module retracts (`isCoideal_truncIdeal_of_retract`) and exact
  binomial-vanishing coideal criterion (`isCoideal_truncIdeal_of_choose_eq_zero`), with automatic
  `Prop`-valued `Submodule.IsCoideal` instances for `n = 1`, `n = p`, and `n = p ^ e`.
* Parameterized solely by `[((truncIdeal R n _).restrictScalars R).IsCoideal]`:
  `comul`, `comul_ι`, `counit_ι`, `mapBialgHom`, `isPrimitivelyGenerated`, `comulDeg`,
  `comulDeg_naturality`, `mulDeg_comp_comulDeg`, `choose_smul_mapDeg`, `map_add`, `map_sum`,
  `mapDeg_add`, `mapDeg_add_sub`, `mapDeg_one_add`, `mapDeg_one_add_sub_one`, `prodEquiv`,
  `prodHomogeneousEquiv` (+ naturality), and `piEquiv` (with no `[DecidableEq]` requirement).
-/

open scoped DirectSum TensorProduct

namespace TruncatedSymmetricAlgebra

section Coideal
variable (R : Type*) [CommRing R] (n : ℕ)

/-- `SymmetricAlgebra.map R f` maps `truncIdeal R n M` into `truncIdeal R n N`. -/
theorem truncIdeal_le_comap_map {M N : Type*} [AddCommMonoid M] [Module R M]
    [AddCommMonoid N] [Module R N] (f : M →ₗ[R] N) :
    truncIdeal R n M ≤ (truncIdeal R n N).comap (SymmetricAlgebra.map R f).toRingHom := by
  refine Ideal.span_le.mpr ?_
  rintro _ ⟨v, rfl⟩
  exact Ideal.subset_span ⟨f v, by simp [SymmetricAlgebra.map_apply_ι]⟩

/-- Retract pullback of `IsCoideal` for `truncIdeal`: if `M` is a retract of `N` and
`truncIdeal R n N` is a coideal, then `truncIdeal R n M` is a coideal. -/
theorem isCoideal_truncIdeal_of_retract {M N : Type*} [AddCommMonoid M] [Module R M]
    [AddCommMonoid N] [Module R N] (s : M →ₗ[R] N) (r : N →ₗ[R] M) (hrs : r.comp s = LinearMap.id)
    [((truncIdeal R n N).restrictScalars R).IsCoideal] :
    ((truncIdeal R n M).restrictScalars R).IsCoideal :=
  Ideal.isCoideal_of_retract (SymmetricAlgebra.mapBialgHom R s) (SymmetricAlgebra.mapBialgHom R r)
    (BialgHom.coe_toAlgHom_injective (by
      change (SymmetricAlgebra.map R r).comp (SymmetricAlgebra.map R s) = AlgHom.id R _
      rw [SymmetricAlgebra.map_comp_map, hrs, SymmetricAlgebra.map_id]))
    (truncIdeal R n M) (truncIdeal R n N)
    (truncIdeal_le_comap_map R n s) (truncIdeal_le_comap_map R n r)

/-- Exact binomial-vanishing coideal criterion for `truncIdeal R n M`. -/
theorem isCoideal_truncIdeal_of_choose_eq_zero (M : Type*) [AddCommMonoid M] [Module R M]
    (hn : n ≠ 0) (hchoose : ∀ k, 0 < k → k < n → (n.choose k : R) = 0) :
    ((truncIdeal R n M).restrictScalars R).IsCoideal := by
  rw [truncIdeal, Ideal.isCoideal_span_iff]
  refine ⟨?_, ?_⟩
  · rintro _ ⟨v, rfl⟩
    change Bialgebra.counitAlgHom R (SymmetricAlgebra R M) ((SymmetricAlgebra.ι R M v) ^ n) = 0
    rw [map_pow]
    change (Coalgebra.counit (R := R) (SymmetricAlgebra.ι R M v)) ^ n = 0
    rw [SymmetricAlgebra.counit_ι, zero_pow hn]
  · rintro _ ⟨v, rfl⟩
    change (Algebra.TensorProduct.map (mk R n M) (mk R n M)).comp
      (Bialgebra.comulAlgHom R (SymmetricAlgebra R M)) ((SymmetricAlgebra.ι R M v) ^ n) = 0
    rw [map_pow, AlgHom.comp_apply, Bialgebra.comulAlgHom_apply, SymmetricAlgebra.comul_ι,
      _root_.map_add, Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul, map_one,
      mk_ι, add_pow_eq_add_pow_of_choose_eq_zero hn hchoose,
      Algebra.TensorProduct.tmul_pow, Algebra.TensorProduct.tmul_pow,
      ι_pow_eq_zero, one_pow, TensorProduct.zero_tmul, TensorProduct.tmul_zero, add_zero]

/-- Every shear exponent `IsShearExponent R n` makes `truncIdeal R n M` a coideal. -/
theorem _root_.GradedAlgebra.IsShearExponent.isCoideal_truncIdeal {R : Type*} [CommRing R] {n : ℕ}
    (h : GradedAlgebra.IsShearExponent R n) (M : Type*) [AddCommMonoid M] [Module R M] :
    ((truncIdeal R n M).restrictScalars R).IsCoideal :=
  isCoideal_truncIdeal_of_choose_eq_zero R n M h.ne_zero fun _ => h.choose_eq_zero

/-- `truncIdeal R 1 M` is always a coideal over any commutative ring `R`. -/
instance instIsCoideal_one (M : Type*) [AddCommMonoid M] [Module R M] :
    ((truncIdeal R 1 M).restrictScalars R).IsCoideal :=
  isCoideal_truncIdeal_of_choose_eq_zero R 1 M one_ne_zero fun _ h₀ h₁ => by omega

/-- `truncIdeal R (p ^ e) M` is a coideal in characteristic `p` for every `e : ℕ`. -/
instance instIsCoideal_prime_pow (M : Type*) [AddCommMonoid M] [Module R M]
    (p e : ℕ) [hp : Fact p.Prime] [CharP R p] :
    ((truncIdeal R (p ^ e) M).restrictScalars R).IsCoideal :=
  isCoideal_truncIdeal_of_choose_eq_zero R (p ^ e) M (pow_ne_zero e hp.out.ne_zero)
    (choose_prime_pow_eq_zero e)

/-- `truncIdeal R p M` is a coideal in prime characteristic `p`. -/
instance instIsCoideal_prime (M : Type*) [AddCommMonoid M] [Module R M]
    (p : ℕ) [Fact p.Prime] [CharP R p] :
    ((truncIdeal R p M).restrictScalars R).IsCoideal := by
  simpa using instIsCoideal_prime_pow R M p 1

end Coideal

section BialgebraCore
variable (R : Type*) [CommRing R] (n : ℕ)
  (M : Type*) [AddCommMonoid M] [Module R M]
  [((truncIdeal R n M).restrictScalars R).IsCoideal]

/-- Comultiplication of `TruncatedSymmetricAlgebra R n M` as an algebra homomorphism. -/
noncomputable abbrev comul :
    TruncatedSymmetricAlgebra R n M →ₐ[R]
      TruncatedSymmetricAlgebra R n M ⊗[R] TruncatedSymmetricAlgebra R n M :=
  Bialgebra.comulAlgHom R (TruncatedSymmetricAlgebra R n M)

@[simp] theorem comul_mk (x : SymmetricAlgebra R M) :
    Coalgebra.comul (R := R) (mk R n M x) =
      TensorProduct.map (mk R n M).toLinearMap (mk R n M).toLinearMap
        (Coalgebra.comul (R := R) x) :=
  Bialgebra.Quotient.comul_mk (truncIdeal R n M) x

@[simp] theorem counit_mk (x : SymmetricAlgebra R M) :
    Coalgebra.counit (R := R) (mk R n M x) = Coalgebra.counit (R := R) x :=
  Bialgebra.Quotient.counit_mk (truncIdeal R n M) x

@[simp] theorem comul_ι (v : M) :
    Coalgebra.comul (R := R) (ι R n M v) = ι R n M v ⊗ₜ[R] 1 + 1 ⊗ₜ[R] ι R n M v := by
  rw [← mk_ι, comul_mk, SymmetricAlgebra.comul_ι]; simp

@[simp] theorem counit_ι (v : M) :
    Coalgebra.counit (R := R) (ι R n M v) = 0 := by
  rw [← mk_ι, counit_mk, SymmetricAlgebra.counit_ι]

/-- `TruncatedSymmetricAlgebra R n M` is primitively generated in degree `1`. -/
theorem isPrimitivelyGenerated :
    GradedAlgebra.IsPrimitivelyGenerated (homogeneousSubmodule R n M) where
  gen := homogeneousSubmodule_eq_pow_one R n M
  prim x hx := by
    rw [homogeneousSubmodule_one_eq_range_ι] at hx
    obtain ⟨v, rfl⟩ := hx
    exact comul_ι R n M v

/-- Homogeneous comultiplication `TruncSym^{d₁+d₂} M →ₗ[R] TruncSym^{d₁} M ⊗ TruncSym^{d₂} M`. -/
noncomputable abbrev comulDeg (d₁ d₂ : ℕ) :=
  GradedAlgebra.comulDeg (homogeneousSubmodule R n M) d₁ d₂

/-- Vandermonde–Lucas Retraction Identity for `TruncatedSymmetricAlgebra`. -/
theorem mulDeg_comp_comulDeg (d₁ d₂ : ℕ) :
    mulDeg R n M d₁ d₂ ∘ₗ comulDeg R n M d₁ d₂ = (Nat.choose (d₁ + d₂) d₁) • LinearMap.id :=
  GradedAlgebra.mulDeg_comp_comulDeg (homogeneousSubmodule R n M)
    (isPrimitivelyGenerated R n M) d₁ d₂

end BialgebraCore

section MapsAndConvolution
variable (R : Type*) [CommRing R] (n : ℕ)
  {M N : Type*} [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]
  [((truncIdeal R n M).restrictScalars R).IsCoideal]

/-- Functorial bialgebra homomorphism on `TruncatedSymmetricAlgebra`. -/
noncomputable def mapBialgHom [((truncIdeal R n N).restrictScalars R).IsCoideal] (f : M →ₗ[R] N) :
    TruncatedSymmetricAlgebra R n M →ₐc[R] TruncatedSymmetricAlgebra R n N :=
  Bialgebra.Quotient.mapBialgHom (truncIdeal R n M) (truncIdeal R n N)
    (SymmetricAlgebra.mapBialgHom R f) (truncIdeal_le_comap_map R n f)

@[simp] theorem mapBialgHom_toAlgHom [((truncIdeal R n N).restrictScalars R).IsCoideal]
    (f : M →ₗ[R] N) : (mapBialgHom R n f).toAlgHom = map R n f := by
  refine algHom_ext R n (LinearMap.ext fun v => ?_)
  exact (Bialgebra.Quotient.mapBialgHom_mk (truncIdeal R n M) (truncIdeal R n N)
    (SymmetricAlgebra.mapBialgHom R f) (truncIdeal_le_comap_map R n f)
    (SymmetricAlgebra.ι R M v)).trans (by simp [SymmetricAlgebra.map_apply_ι]; rfl)

@[simp] theorem mapBialgHom_toLinearMap [((truncIdeal R n N).restrictScalars R).IsCoideal]
    (f : M →ₗ[R] N) : (mapBialgHom R n f).toLinearMap = (map R n f).toLinearMap :=
  congrArg AlgHom.toLinearMap (mapBialgHom_toAlgHom R n f)

@[simp] theorem mapBialgHom_apply [((truncIdeal R n N).restrictScalars R).IsCoideal]
    (f : M →ₗ[R] N) (x : TruncatedSymmetricAlgebra R n M) :
    mapBialgHom R n f x = map R n f x :=
  AlgHom.congr_fun (mapBialgHom_toAlgHom R n f) x

theorem map_comp_comul [((truncIdeal R n N).restrictScalars R).IsCoideal] (f : M →ₗ[R] N) :
    TensorProduct.map (map R n f).toLinearMap (map R n f).toLinearMap ∘ₗ Coalgebra.comul =
      Coalgebra.comul ∘ₗ (map R n f).toLinearMap := by
  rw [← mapBialgHom_toLinearMap]; exact (mapBialgHom R n f).map_comp_comul

theorem counit_comp_map [((truncIdeal R n N).restrictScalars R).IsCoideal] (f : M →ₗ[R] N) :
    Coalgebra.counit ∘ₗ (map R n f).toLinearMap = Coalgebra.counit := by
  rw [← mapBialgHom_toLinearMap]; exact (mapBialgHom R n f).counit_comp

theorem isGradedComulHom_map [((truncIdeal R n N).restrictScalars R).IsCoideal] (f : M →ₗ[R] N) :
    GradedAlgebra.IsGradedComulHom (homogeneousSubmodule R n M) (homogeneousSubmodule R n N)
      Coalgebra.comul Coalgebra.comul (map R n f) :=
  ⟨preservesGrading_map R n f, map_comp_comul R n f⟩

@[simp] theorem map_zero :
    map R n (0 : M →ₗ[R] N) =
      Bialgebra.counitTo R (TruncatedSymmetricAlgebra R n M) (TruncatedSymmetricAlgebra R n N) :=
  Bialgebra.eq_counitTo_of_apply_eq_zero (ι R n M) (algHom_ext R n) (counit_ι R n M) fun v => by
    simp

theorem comulDeg_naturality [((truncIdeal R n N).restrictScalars R).IsCoideal]
    (f : M →ₗ[R] N) (d₁ d₂ : ℕ) :
    TensorProduct.map (mapDeg R n f d₁) (mapDeg R n f d₂) ∘ₗ comulDeg R n M d₁ d₂ =
      comulDeg R n N d₁ d₂ ∘ₗ mapDeg R n f (d₁ + d₂) :=
  GradedAlgebra.comulProjOf_naturality _ _ _ _ _ (preservesGrading_map R n f)
    (map_comp_comul R n f) (d₁ + d₂) d₁ d₂

/-- Operator Vandermonde–Lucas Identity for `TruncatedSymmetricAlgebra`. -/
theorem choose_smul_mapDeg (f : M →ₗ[R] N) (d₁ d₂ : ℕ) :
    (Nat.choose (d₁ + d₂) d₁) • mapDeg R n f (d₁ + d₂) =
      mulDeg R n N d₁ d₂ ∘ₗ TensorProduct.map (mapDeg R n f d₁) (mapDeg R n f d₂) ∘ₗ
        comulDeg R n M d₁ d₂ :=
  (isPrimitivelyGenerated R n M).choose_smul_mapDeg _ _ (map R n f) (preservesGrading_map R n f)
    d₁ d₂

/-- `TruncatedSymmetricAlgebra.map` turns addition of linear maps into bialgebra convolution. -/
theorem map_add (f g : M →ₗ[R] N) :
    map R n (f + g) = Bialgebra.convAlgHom (map R n f) (map R n g) :=
  Bialgebra.eq_convAlgHom_of_apply_eq_add (ι R n M) (algHom_ext R n) (comul_ι R n M) fun v => by
    simp

/-- `TruncatedSymmetricAlgebra.map` turns finite sums into iterated convolution. -/
theorem map_sum {κ : Type*} (s : Finset κ) (f : κ → M →ₗ[R] N) :
    map R n (∑ i ∈ s, f i) = Bialgebra.convProd s (fun i => map R n (f i)) :=
  Bialgebra.eq_convProd_of_apply_eq_sum (ι R n M) (algHom_ext R n) (comul_ι R n M) (counit_ι R n M)
    s _ fun v => by simp

/-- Bundled graded-convolution witness for `map R n (f + g) = map R n f * map R n g`. -/
theorem isGradedConv_add (f g : M →ₗ[R] N) :
    GradedAlgebra.IsGradedConv (homogeneousSubmodule R n M) (homogeneousSubmodule R n N)
      (map R n f).toLinearMap (map R n g).toLinearMap (map R n (f + g)).toLinearMap :=
  GradedAlgebra.IsGradedConv.of_convAlgHom_family (preservesGrading_map R n) (map_add R n f g)

/-- Degree-`m` additive perturbation expansion for `mapDeg R n (f + g) m`. -/
theorem mapDeg_add (f g : M →ₗ[R] N) (m : ℕ) :
    mapDeg R n (f + g) m = mapDeg R n f m + (isGradedConv_add R n f g).perturb _ _ m :=
  (isPrimitivelyGenerated R n M).mapDeg_convAlgHom (isGradedConv_add R n f g) m

/-- Degree-`m` subtraction perturbation expansion `mapDeg (f + g) m - mapDeg f m`. -/
theorem mapDeg_add_sub (f g : M →ₗ[R] N) (m : ℕ) :
    mapDeg R n (f + g) m - mapDeg R n f m = (isGradedConv_add R n f g).perturb _ _ m :=
  (isPrimitivelyGenerated R n M).mapDeg_convAlgHom_sub (isGradedConv_add R n f g) m

/-- Degree-`m` additive perturbation expansion for `mapDeg R n (1 + g) m`. -/
theorem mapDeg_one_add (g : Module.End R M) (m : ℕ) :
    mapDeg R n (1 + g) m = LinearMap.id + (isGradedConv_add R n 1 g).perturb _ _ m :=
  (isPrimitivelyGenerated R n M).mapDeg_convAlgHom_one (isGradedConv_add R n 1 g) (map_id R n) m

/-- Degree-`m` subtraction perturbation expansion `mapDeg (1 + g) m - 1`. -/
theorem mapDeg_one_add_sub_one (g : Module.End R M) (m : ℕ) :
    mapDeg R n (1 + g) m - LinearMap.id = (isGradedConv_add R n 1 g).perturb _ _ m :=
  (isPrimitivelyGenerated R n M).mapDeg_convAlgHom_one_sub (isGradedConv_add R n 1 g) (map_id R n) m

end MapsAndConvolution

section Splittings
variable (R : Type*) [CommRing R] (n : ℕ)
  (M N : Type*) [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]

/-- Exponential splitting `TruncSym(M × N) ≃ₐ[R] TruncSym(M) ⊗[R] TruncSym(N)` parameterized
solely by `[IsCoideal]` on `M × N`. -/
noncomputable def prodEquiv [((truncIdeal R n (M × N)).restrictScalars R).IsCoideal] :
    TruncatedSymmetricAlgebra R n (M × N) ≃ₐ[R]
      TruncatedSymmetricAlgebra R n M ⊗[R] TruncatedSymmetricAlgebra R n N :=
  have : ((truncIdeal R n M).restrictScalars R).IsCoideal :=
    isCoideal_truncIdeal_of_retract R n (LinearMap.inl R M N) (LinearMap.fst R M N)
      (LinearMap.fst_comp_inl R M N)
  have : ((truncIdeal R n N).restrictScalars R).IsCoideal :=
    isCoideal_truncIdeal_of_retract R n (LinearMap.inr R M N) (LinearMap.snd R M N)
      (LinearMap.snd_comp_inr R M N)
  Bialgebra.tensorEquiv (map R n (LinearMap.fst R M N)) (map R n (LinearMap.snd R M N))
    (mapBialgHom R n (LinearMap.inl R M N)) (mapBialgHom R n (LinearMap.inr R M N))
    (by rw [mapBialgHom_toAlgHom, ← map_comp, LinearMap.fst_comp_inl, map_id])
    (by rw [mapBialgHom_toAlgHom, ← map_comp, LinearMap.snd_comp_inr, map_id])
    (by rw [mapBialgHom_toAlgHom, ← map_comp, LinearMap.snd_comp_inl, map_zero])
    (by rw [mapBialgHom_toAlgHom, ← map_comp, LinearMap.fst_comp_inr, map_zero])
    (by
      rw [mapBialgHom_toAlgHom, mapBialgHom_toAlgHom, ← map_comp, ← map_comp, ← map_add]
      convert map_id R n
      exact LinearMap.ext fun ⟨_, _⟩ => by simp)

@[simp] theorem prodEquiv_symm_tmul [((truncIdeal R n (M × N)).restrictScalars R).IsCoideal]
    (x : TruncatedSymmetricAlgebra R n M) (y : TruncatedSymmetricAlgebra R n N) :
    (prodEquiv R n M N).symm (x ⊗ₜ[R] y) =
      map R n (LinearMap.inl R M N) x * map R n (LinearMap.inr R M N) y := by
  unfold prodEquiv; simp [mapBialgHom_apply]

@[simp] theorem prodEquiv_ι [((truncIdeal R n (M × N)).restrictScalars R).IsCoideal] (x : M × N) :
    prodEquiv R n M N (ι R n (M × N) x) = ι R n M x.1 ⊗ₜ[R] 1 + 1 ⊗ₜ[R] ι R n N x.2 :=
  (prodEquiv R n M N).symm.injective (by
    rw [AlgEquiv.symm_apply_apply, _root_.map_add, prodEquiv_symm_tmul, prodEquiv_symm_tmul,
      map_one, map_one, mul_one, one_mul, map_ι, map_ι, ← _root_.map_add]
    congr 1; ext <;> simp)

/-- Bundled graded multiplicative splitting `TruncSym(M × N) ≃ₗ[R] TruncSym(M) ⊗[R] TruncSym(N)`. -/
noncomputable def prodSplitting [((truncIdeal R n (M × N)).restrictScalars R).IsCoideal] :
    GradedAlgebra.GradedProdSplitting (homogeneousSubmodule R n M) (homogeneousSubmodule R n N)
      (homogeneousSubmodule R n (M × N)) :=
  have := isCoideal_truncIdeal_of_retract R n (LinearMap.inl R M N) (LinearMap.fst R M N)
    (LinearMap.fst_comp_inl R M N)
  have := isCoideal_truncIdeal_of_retract R n (LinearMap.inr R M N) (LinearMap.snd R M N)
    (LinearMap.snd_comp_inr R M N)
  ⟨⟨(prodEquiv R n M N).toLinearEquiv, map R n _, map R n _, prodEquiv_symm_tmul R n M N⟩,
    preservesGrading_map R n _, preservesGrading_map R n _⟩

/-- Graded exponential splitting `TruncSym^m(M × N) ≃ₗ[R] ⨁_{j ≤ m} TruncSym^j M ⊗
TruncSym^{m-j} N`. -/
noncomputable def prodHomogeneousEquiv [((truncIdeal R n (M × N)).restrictScalars R).IsCoideal]
    (m : ℕ) :
    homogeneousSubmodule R n (M × N) m ≃ₗ[R]
      ⨁ j : Fin (m + 1),
        homogeneousSubmodule R n M j.1 ⊗[R] homogeneousSubmodule R n N (m - j.1) :=
  (prodSplitting R n M N).homogeneousEquiv m

/-- Naturality of `prodHomogeneousEquiv` under `f.prodMap g`. -/
theorem prodHomogeneousEquiv_naturality {M' N' : Type*}
    [AddCommMonoid M'] [Module R M'] [AddCommMonoid N'] [Module R N']
    [((truncIdeal R n (M × N)).restrictScalars R).IsCoideal]
    [((truncIdeal R n (M' × N')).restrictScalars R).IsCoideal]
    (f : M →ₗ[R] M') (g : N →ₗ[R] N') (m : ℕ) :
    (prodHomogeneousEquiv R n M' N' m).toLinearMap ∘ₗ mapDeg R n (f.prodMap g) m =
      DirectSum.lmap (fun j : Fin (m + 1) =>
          TensorProduct.map (mapDeg R n f j.1) (mapDeg R n g (m - j.1))) ∘ₗ
        (prodHomogeneousEquiv R n M N m).toLinearMap :=
  (prodSplitting R n M N).homogeneousEquiv_naturality (prodSplitting R n M' N')
    (by simp [prodSplitting, ← map_comp]) (by simp [prodSplitting, ← map_comp]) m

end Splittings

section PiSplitting
variable (R : Type*) [CommRing R] (n : ℕ) {κ : Type*} (M : κ → Type*)
  [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)]
  [((truncIdeal R n (∀ i, M i)).restrictScalars R).IsCoideal]

/-- Each coordinate `M i` inherits `IsCoideal` from `∀ i, M i` via module retraction. -/
theorem isCoideal_truncIdeal_pi_eval (i : κ) :
    ((truncIdeal R n (M i)).restrictScalars R).IsCoideal := by
  classical
  exact isCoideal_truncIdeal_of_retract R n (LinearMap.single R M i) (LinearMap.proj i)
    (LinearMap.proj_comp_single_same R M i)

/-- Finite-product exponential splitting `TruncSym(∀ i, M i) ≃ₐ[R] ⨂[R] i, TruncSym(M i)`
parameterized solely by `[IsCoideal]` on `∀ i, M i` (no `[DecidableEq κ]` required). -/
noncomputable def piEquiv [Fintype κ] :
    TruncatedSymmetricAlgebra R n (∀ i, M i) ≃ₐ[R]
      ⨂[R] i, TruncatedSymmetricAlgebra R n (M i) := by
  classical
  have := isCoideal_truncIdeal_pi_eval R n M
  refine Bialgebra.piTensorEquiv (fun i => map R n (LinearMap.proj i))
    (fun i => mapBialgHom R n (LinearMap.single R M i))
    (fun i => by rw [mapBialgHom_toAlgHom, ← map_comp, LinearMap.proj_comp_single_same, map_id])
    (fun i k hik => by
      rw [mapBialgHom_toAlgHom, ← map_comp, LinearMap.proj_comp_single_ne R M i k hik, map_zero])
    ?_
  rw [show (fun i => (mapBialgHom R n (LinearMap.single R M i)).toAlgHom.comp
      (map R n (LinearMap.proj i))) =
      fun i => map R n ((LinearMap.single R M i).comp (LinearMap.proj i)) by
    funext i; rw [mapBialgHom_toAlgHom, ← map_comp], ← map_sum,
    Bialgebra.sum_single_comp_proj, map_id]

@[simp] theorem piEquiv_symm_tprod [Fintype κ] [DecidableEq κ]
    (x : ∀ i, TruncatedSymmetricAlgebra R n (M i)) :
    (piEquiv R n M).symm (PiTensorProduct.tprod R x) =
      ∏ i : κ, map R n (LinearMap.single R M i) (x i) := by
  have := isCoideal_truncIdeal_pi_eval R n M
  unfold piEquiv
  simp [Bialgebra.single_eq_classical]

/-- Bundled graded multiplicative finite-product splitting for `TruncatedSymmetricAlgebra`. -/
noncomputable def piSplitting [Fintype κ] [DecidableEq κ] :
    GradedAlgebra.GradedPiSplitting (fun i => homogeneousSubmodule R n (M i))
      (homogeneousSubmodule R n (∀ i, M i)) :=
  ⟨(piEquiv R n M).toLinearEquiv, fun i => map R n (LinearMap.single R M i),
    piEquiv_symm_tprod R n M, fun i => preservesGrading_map R n (LinearMap.single R M i)⟩

/-- Graded finite-product exponential splitting `TruncSym^m(∀ i, M i) ≃ₗ[R]
⨁_{∑ d = m} ⨂ i, TruncSym^{d i}(M i)`. -/
noncomputable def piHomogeneousEquiv [Fintype κ] (m : ℕ) :
    homogeneousSubmodule R n (∀ i, M i) m ≃ₗ[R]
      ⨁ d : { d : κ → ℕ // ∑ i, d i = m }, ⨂[R] i, homogeneousSubmodule R n (M i) (d.1 i) := by
  classical
  exact (piSplitting R n M).homogeneousEquiv m

@[simp] theorem coe_piHomogeneousEquiv_symm_lof_tprod [Fintype κ] [DecidableEq κ] (m : ℕ)
    (d : { d : κ → ℕ // ∑ i, d i = m }) (x : ∀ i, homogeneousSubmodule R n (M i) (d.1 i)) :
    ((piHomogeneousEquiv R n M m).symm
      (DirectSum.lof R _ _ d (PiTensorProduct.tprod R x)) :
        TruncatedSymmetricAlgebra R n (∀ i, M i)) =
      ∏ i : κ, map R n (LinearMap.single R M i) (x i).1 := by
  classical
  simp [piHomogeneousEquiv, piSplitting, Bialgebra.single_eq_classical]

/-- Naturality of `piHomogeneousEquiv` under `LinearMap.piMap f`. -/
theorem piHomogeneousEquiv_naturality [Fintype κ] {N : κ → Type*}
    [∀ i, AddCommMonoid (N i)] [∀ i, Module R (N i)]
    [((truncIdeal R n (∀ i, N i)).restrictScalars R).IsCoideal]
    (f : ∀ i, M i →ₗ[R] N i) (m : ℕ) :
    (piHomogeneousEquiv R n N m).toLinearMap ∘ₗ mapDeg R n (LinearMap.piMap f) m =
      DirectSum.lmap (fun d : { d : κ → ℕ // ∑ i, d i = m } =>
          PiTensorProduct.map fun i => mapDeg R n (f i) (d.1 i)) ∘ₗ
        (piHomogeneousEquiv R n M m).toLinearMap := by
  classical
  refine (piSplitting R n M).homogeneousEquiv_naturality (piSplitting R n N) (fun i => ?_) m
  simp only [piSplitting, ← map_comp]
  congr 1
  ext v j
  rcases eq_or_ne j i with rfl | hji
  · simp
  · simp [Pi.single_eq_of_ne hji]

end PiSplitting

/-- Universal Frobenius-power sum collapse in `SymmetricAlgebra R M` over any `[AddCommMonoid α]`:
whenever `n ≠ 0` and all middle binomials vanish in `R`, summing `∏ i : Fin n, ι (g (a i))` over
tuples summing to `μ` collapses to `∑ k, (ι (g k))^n` over `n • k = μ`. -/
theorem sum_piFinset_prod_ι_eq_of_choose_eq_zero {R M α : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] [AddCommMonoid α] [DecidableEq α] {n : ℕ} (hn : n ≠ 0)
    (hchoose : ∀ k, 0 < k → k < n → (n.choose k : R) = 0) (s : Finset α) (g : α → M) (μ : α) :
    ∑ a ∈ (Fintype.piFinset fun _ : Fin n => s).filter (fun a => ∑ i, a i = μ),
        ∏ i : Fin n, SymmetricAlgebra.ι R M (g (a i)) =
      ∑ k ∈ s.filter (fun k => n • k = μ), (SymmetricAlgebra.ι R M (g k)) ^ n := by
  let S := SymmetricAlgebra R M
  let f : α → AddMonoidAlgebra S α := fun k =>
    AddMonoidAlgebra.single k (SymmetricAlgebra.ι R M (g k))
  have hpow : (∑ k ∈ s, f k) ^ n =
      ∑ k ∈ s, AddMonoidAlgebra.single (n • k) ((SymmetricAlgebra.ι R M (g k)) ^ n) := by
    rw [Finset.sum_pow_eq_sum_pow_of_choose_eq_zero hn hchoose]
    exact Finset.sum_congr rfl fun k _ => AddMonoidAlgebra.single_pow k _ n
  have hexp : (∑ k ∈ s, f k) ^ n =
      ∑ a ∈ Fintype.piFinset (fun _ : Fin n => s),
        AddMonoidAlgebra.single (∑ i : Fin n, a i)
          (∏ i : Fin n, SymmetricAlgebra.ι R M (g (a i))) := by
    have hprod (a : Fin n → α) : (∏ i : Fin n, f (a i)) =
        AddMonoidAlgebra.single (∑ i : Fin n, a i)
          (∏ i : Fin n, SymmetricAlgebra.ι R M (g (a i))) := by
      induction (Finset.univ : Finset (Fin n)) using Finset.cons_induction with
      | empty => simp [AddMonoidAlgebra.one_def]
      | cons i t hi ih =>
        rw [Finset.prod_cons, Finset.prod_cons, Finset.sum_cons, ih,
          AddMonoidAlgebra.single_mul_single]
    conv_lhs =>
      rw [← Finset.card_fin n, ← Finset.prod_const (s := (Finset.univ : Finset (Fin n))),
        Finset.prod_univ_sum (t := fun _ : Fin n => s) (f := fun _ k => f k)]
    simp_rw [hprod]
  have hev := congrArg (fun p : AddMonoidAlgebra S α => p.coeff μ) (hexp.symm.trans hpow)
  simp only [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, AddMonoidAlgebra.coeff_single,
    Finsupp.single_apply, ← Finset.sum_filter] at hev
  exact hev

theorem mapDeg_comp_mkDeg {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (f : M →ₗ[R] N) (n : ℕ) :
    mapDeg R n f n ∘ₗ mkDeg R n M n = mkDeg R n N n ∘ₗ SymmetricAlgebra.mapDeg R f n :=
  LinearMap.ext fun x => Subtype.ext <| by
    change map R n f (mk R n M x.1) = mk R n N (SymmetricAlgebra.map R f x.1)
    rw [← AlgHom.comp_apply, map_comp_mk]
    rfl

section MapDegEquiv
variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

/-- Functorial linear equivalence on `Trunc[R, n, -]^m` induced by `e : M ≃ₗ[R] N`. -/
noncomputable def mapDegEquiv (n : ℕ) (e : M ≃ₗ[R] N) (m : ℕ) :
    ↥(homogeneousSubmodule R n M m) ≃ₗ[R] ↥(homogeneousSubmodule R n N m) :=
  LinearEquiv.ofLinearMap (mapDeg R n e.toLinearMap m) (mapDeg R n e.symm.toLinearMap m)
    (by rw [← mapDeg_comp, LinearEquiv.comp_coe, LinearEquiv.symm_trans_self,
      LinearEquiv.refl_toLinearMap, mapDeg_id])
    (by rw [← mapDeg_comp, LinearEquiv.comp_coe, LinearEquiv.self_trans_symm,
      LinearEquiv.refl_toLinearMap, mapDeg_id])

@[simp] theorem mapDegEquiv_toLinearMap (n : ℕ) (e : M ≃ₗ[R] N) (m : ℕ) :
    (mapDegEquiv n e m).toLinearMap = mapDeg R n e.toLinearMap m :=
  rfl

section Intertwine

variable (n m : ℕ) (e : M ≃ₗ[R] N) {f : Module.End R M} {g : Module.End R N}
  (he : e.toLinearMap ∘ₗ f = g ∘ₗ e.toLinearMap)
include he

theorem mapDegEquiv_intertwine :
    (mapDegEquiv n e m).toLinearMap ∘ₗ mapDeg R n f m =
      mapDeg R n g m ∘ₗ (mapDegEquiv n e m).toLinearMap :=
  LinearMap.ext fun z => Subtype.ext <| by
    change map R n e.toLinearMap (map R n f z.1) = map R n g (map R n e.toLinearMap z.1)
    rw [← AlgHom.comp_apply, ← AlgHom.comp_apply, ← map_comp, ← map_comp, he]

theorem mapDegEquiv_intertwine_one_add :
    (mapDegEquiv n e m).toLinearMap ∘ₗ (mapDeg R n (1 + f) m - 1) =
      (mapDeg R n (1 + g) m - 1) ∘ₗ (mapDegEquiv n e m).toLinearMap := by
  simp only [LinearMap.comp_sub, LinearMap.sub_comp, Module.End.one_eq_id, LinearMap.comp_id,
    LinearMap.id_comp]
  exact congrArg (· - (mapDegEquiv n e m).toLinearMap) (mapDegEquiv_intertwine n m e (by
    simp only [LinearMap.comp_add, LinearMap.add_comp, LinearMap.comp_id, LinearMap.id_comp, he]))

end Intertwine

end MapDegEquiv

end TruncatedSymmetricAlgebra
