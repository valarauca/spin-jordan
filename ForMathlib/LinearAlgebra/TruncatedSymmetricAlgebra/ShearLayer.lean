/-
Copyright (c) 2026 Spin-Jordan Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ForMathlib.LinearAlgebra.TruncatedSymmetricAlgebra.Comul
import ForMathlib.RingTheory.GradedAlgebra.Contraction
import ForMathlib.RingTheory.GradedAlgebra.ShearLayer
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.LinearAlgebra.SymmetricAlgebra.Basis
import TauCeti.LinearAlgebra.SymmetricAlgebra.BasisComparison

/-!
# Truncated Symmetric Comultiplication Injectivity and Top-Two-Layer Shear Analysis

Over `[CommRing R]` with `GradedAlgebra.IsShearExponent R n`: polynomial ideal bridge, all-bidegree
projective `comulProj_injective`, and thin instantiation of `GradedAlgebra.ShearLayer`.
-/

open scoped DirectSum TensorProduct
open Module Module.End GradedAlgebra
open MvPolynomial (X C pderiv monomial)
open TauCeti.SymmetricAlgebra (homogeneousSubmoduleOneEquiv ι_homogeneousSubmoduleOneEquiv_apply
  coe_homogeneousSubmoduleOneEquiv_symm_apply)

namespace TruncatedSymmetricAlgebra

universe u v v' w

local notation "Sym[" R ", " M "]^" k:arg => TauCeti.SymmetricAlgebra.homogeneousSubmodule R M k
local notation "Trunc[" R ", " n ", " M "]^" k:arg => homogeneousSubmodule R n M k

variable (R : Type u) [CommRing R]

section PolynomialBridge

/-- A polynomial lies in `⟨X_i^n⟩` iff every monomial with all exponents `< n` has coeff `0`. -/
theorem mem_ideal_span_X_pow_iff {I : Type*} {n : ℕ} (f : MvPolynomial I R) :
    f ∈ Ideal.span (Set.range fun i : I => (X i : MvPolynomial I R) ^ n) ↔
      ∀ d : I →₀ ℕ, (∀ i, d i < n) → f.coeff d = 0 := by
  classical
  constructor
  · refine Submodule.span_induction
      (p := fun (g : MvPolynomial I R) _ => ∀ d : I →₀ ℕ, (∀ i, d i < n) → g.coeff d = 0)
      ?_ (fun _ _ => by simp) (fun _ _ _ _ ha hb d hd => by simp [ha d hd, hb d hd])
      (fun p q _ hq d hd => by
        rw [smul_eq_mul, MvPolynomial.coeff_mul]
        exact Finset.sum_eq_zero fun x hx => by
          rw [hq x.2 fun i => lt_of_le_of_lt (by simp [← Finset.mem_antidiagonal.mp hx]) (hd i),
            mul_zero])
    rintro _ ⟨i, rfl⟩ d hd
    simp only [MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial]
    exact ite_eq_right_iff.mpr fun he =>
      absurd (he ▸ Finsupp.single_eq_same : d i = n) (Nat.ne_of_lt (hd i))
  · intro h
    rw [f.as_sum]
    refine sum_mem fun d hd => ?_
    obtain ⟨i, hi⟩ : ∃ i, n ≤ d i := not_forall_not.mp fun hall =>
      MvPolynomial.mem_support_iff.mp hd (h d fun i => Nat.lt_of_not_ge (hall i))
    rw [show monomial d (f.coeff d) = X i ^ n * monomial (d - Finsupp.single i n) (f.coeff d) by
      rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, one_mul,
        add_tsub_cancel_of_le (Finsupp.single_le_iff.mpr hi)]]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨i, rfl⟩)

/-- Under vanishing middle binomial coefficients (`n ≠ 0`), `equivMvPolynomial b` maps
`truncIdeal R n M` onto `⟨X_i^n⟩`. -/
theorem ideal_map_equivMvPolynomial_truncIdeal {n : ℕ} (hn : n ≠ 0)
    (hchoose : ∀ k, 0 < k → k < n → (n.choose k : R) = 0)
    {M : Type v} [AddCommMonoid M] [Module R M] {I : Type*} (b : Basis I R M) :
    Ideal.map (SymmetricAlgebra.equivMvPolynomial b).toRingHom (truncIdeal R n M) =
      Ideal.span (Set.range fun i : I => (X i : MvPolynomial I R) ^ n) := by
  classical
  rw [truncIdeal, Ideal.map_span]
  refine le_antisymm (Ideal.span_le.mpr ?_) (Ideal.span_le.mpr ?_)
  · rintro _ ⟨_, ⟨v, rfl⟩, rfl⟩
    change SymmetricAlgebra.equivMvPolynomial b ((SymmetricAlgebra.ι R M v) ^ n) ∈ _
    rw [map_pow, SymmetricAlgebra.equivMvPolynomial_ι, Basis.constr_apply, Finsupp.sum,
      Finset.sum_pow_eq_sum_pow_of_choose_eq_zero hn hchoose]
    exact sum_mem fun i _ => by
      rw [MvPolynomial.smul_eq_C_mul, mul_pow]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)
  · rintro _ ⟨i, rfl⟩
    refine Ideal.subset_span ⟨(SymmetricAlgebra.ι R M (b i)) ^ n, ⟨b i, rfl⟩, ?_⟩
    change SymmetricAlgebra.equivMvPolynomial b ((SymmetricAlgebra.ι R M (b i)) ^ n) = _
    rw [map_pow, ← SymmetricAlgebra.equivMvPolynomial_symm_X b i, AlgEquiv.apply_symm_apply]

/-- Right contraction along `b.coord i` corresponds under `equivMvPolynomial b` to `pderiv i`. -/
theorem equivMvPolynomial_contractRightMap {M : Type v} [AddCommMonoid M] [Module R M]
    {I : Type*} (b : Basis I R M) (i : I) (x : SymmetricAlgebra R M) :
    SymmetricAlgebra.equivMvPolynomial b (contractRightMap (fun k => Sym[R, M]^k) Coalgebra.comul
      (b.coord i ∘ₗ (homogeneousSubmoduleOneEquiv R M).toLinearMap) x) =
        pderiv i (SymmetricAlgebra.equivMvPolynomial b x) := by
  classical
  let φ := b.coord i ∘ₗ (homogeneousSubmoduleOneEquiv R M).toLinearMap
  have hsig := (SymmetricAlgebra.isPrimitivelyGenerated R M).toSigned _
  have hder : ∀ u v, contractRightMap (fun k => Sym[R, M]^k) Coalgebra.comul φ (u * v) =
      contractRightMap (fun k => Sym[R, M]^k) Coalgebra.comul φ u * v +
        u * contractRightMap (fun k => Sym[R, M]^k) Coalgebra.comul φ v := fun u v =>
    DirectSum.Decomposition.inductionOn (fun k => Sym[R, M]^k) (by simp)
      (fun {k} v => by simpa using hsig.contractRightMap_mul φ u v.2)
      (fun _ _ h₁ h₂ => by
        rw [mul_add, _root_.map_add, h₁, h₂, mul_add, _root_.map_add, mul_add]
        abel) v
  induction x using SymmetricAlgebra.induction with
  | algebraMap r =>
    rw [hsig.toIsSignedComulRec.contractRightMap_algebraMap, _root_.map_zero, AlgEquiv.commutes]
    exact MvPolynomial.pderiv_C.symm
  | ι v =>
    have hv : SymmetricAlgebra.ι R M v ∈ Sym[R, M]^1 := by
      simp [TauCeti.SymmetricAlgebra.homogeneousSubmodule]
    have hone : homogeneousSubmoduleOneEquiv R M ⟨_, hv⟩ = v :=
      TauCeti.SymmetricAlgebra.ι_injective R M (ι_homogeneousSubmoduleOneEquiv_apply R M _)
    rw [show contractRightMap _ _ φ (SymmetricAlgebra.ι R M v) = algebraMap R _ (b.repr v i) by
        simpa [φ, hone] using hsig.toIsSignedComulRec.contractRightMap_deg_one φ ⟨_, hv⟩,
      AlgEquiv.commutes, SymmetricAlgebra.equivMvPolynomial_ι, Basis.constr_apply, Finsupp.sum,
      _root_.map_sum]
    simp only [MvPolynomial.smul_eq_C_mul, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_C,
      zero_mul, zero_add, MvPolynomial.pderiv_X]
    rw [Finset.sum_eq_single i (fun _ _ hji => by simp [Pi.single_eq_of_ne hji])
      (fun hi => by simp [Finsupp.notMem_support_iff.mp hi]), Pi.single_eq_same, mul_one,
      MvPolynomial.algebraMap_eq]
  | mul x y hx hy =>
    rw [hder, _root_.map_add, _root_.map_mul, _root_.map_mul, _root_.map_mul,
      MvPolynomial.pderiv_mul, hx, hy]
  | add x y hx hy => simp [hx, hy]

/-- Degree-`(m + 1) → (m, 1)` comultiplication injectivity for any free module. -/
theorem comulProj_step_one_injective_of_basis {n : ℕ} (h : IsShearExponent R n)
    {M : Type v} [AddCommGroup M] [Module R M] [((truncIdeal R n M).restrictScalars R).IsCoideal]
    {I : Type*} (b : Basis I R M) (m : ℕ) :
    Function.Injective (comulProjOf (homogeneousSubmodule R n M) Coalgebra.comul (m + 1) m 1) := by
  classical
  have h1n : 1 < n := lt_of_lt_of_le Nat.one_lt_two h.two_le
  have hmk : IsGradedComulHom (fun k => Sym[R, M]^k) (homogeneousSubmodule R n M)
      Coalgebra.comul Coalgebra.comul (mk R n M) :=
    ⟨fun _ _ hx => ⟨_, hx, rfl⟩, LinearMap.ext fun y => (comul_mk R n M y).symm⟩
  refine (injective_iff_map_eq_zero _).mpr fun x hx => ?_
  obtain ⟨y, hy⟩ := mkDeg_surjective R n M (m + 1) x
  have hcoe : mk R n M y.1 = x.1 := congrArg Subtype.val hy
  set f := SymmetricAlgebra.equivMvPolynomial b y.1
  have hpderiv (i : I) : pderiv i f ∈
      Ideal.span (Set.range fun j : I => (X j : MvPolynomial I R) ^ n) := by
    let ψ := b.coord i ∘ₗ (homogeneousSubmoduleOneEquiv R M).toLinearMap ∘ₗ
      (lowDegEquiv R n M h1n).symm.toLinearMap
    have hnat := LinearMap.congr_fun (hmk.contractRightMap_natural ψ) y.1
    rw [show ψ ∘ₗ GradedAlgebra.mapDeg _ _ (mk R n M).toLinearMap hmk.preserves 1 =
        b.coord i ∘ₗ (homogeneousSubmoduleOneEquiv R M).toLinearMap from
        LinearMap.ext fun z => congrArg (b.coord i ∘ homogeneousSubmoduleOneEquiv R M)
          ((lowDegEquiv R n M h1n).symm_apply_apply z)] at hnat
    rw [← equivMvPolynomial_contractRightMap R b i y.1,
      ← ideal_map_equivMvPolynomial_truncIdeal R h.ne_zero (fun _ => h.choose_eq_zero) b]
    refine Ideal.mem_map_of_mem _ (Ideal.Quotient.eq_zero_iff_mem.mp ?_)
    change mk R n M _ = 0
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, hcoe] at hnat
    have hcr :=
      (isPrimitivelyGenerated R n M).toSignedComulRec.coe_contractRight_eq_contractRightMap
    rw [hnat, ← hcr ψ m x]
    change ((TensorProduct.rid R (Trunc[R, n, M]^m) (LinearMap.lTensor (Trunc[R, n, M]^m) ψ
      (comulProjOf (homogeneousSubmodule R n M) Coalgebra.comul (m + 1) m 1 x))) :
        TruncatedSymmetricAlgebra R n M) = 0
    rw [hx, _root_.map_zero, _root_.map_zero, Submodule.coe_zero]
  have hfmem : f ∈ Ideal.span (Set.range fun j : I => (X j : MvPolynomial I R) ^ n) :=
    (mem_ideal_span_X_pow_iff R f).mpr fun d hd => by_contra fun hne => by
      have hdeg :=
        (SymmetricAlgebra.equivMvPolynomial_isHomogeneous_iff R M b (m + 1) y.1).mpr y.2 hne
      obtain ⟨i, hi⟩ : ∃ i, 0 < d i := not_forall_not.mp fun hall => by
        have : d = 0 := Finsupp.ext fun j => Nat.eq_zero_of_not_pos (hall j)
        simp [this] at hdeg
      have h0 := (mem_ideal_span_X_pow_iff R (pderiv i f)).mp (hpderiv i)
        (d - Finsupp.single i 1) fun j => lt_of_le_of_lt tsub_le_self (hd j)
      rw [MvPolynomial.coeff_pderiv, tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr hi),
        ← Nat.cast_succ, Finsupp.tsub_apply, Finsupp.single_eq_same, Nat.succ_eq_add_one,
        Nat.sub_add_cancel hi] at h0
      exact hne ((h.isUnit_natCast hi (hd i)).mul_left_eq_zero.mp h0)
  rw [← ideal_map_equivMvPolynomial_truncIdeal R h.ne_zero (fun _ => h.choose_eq_zero) b] at hfmem
  obtain ⟨z, hz, hzeq⟩ :=
    (Ideal.mem_map_iff_of_surjective _ (SymmetricAlgebra.equivMvPolynomial b).surjective).mp hfmem
  exact Subtype.ext (hcoe.symm.trans (Ideal.Quotient.eq_zero_iff_mem.mpr
    ((SymmetricAlgebra.equivMvPolynomial b).injective hzeq ▸ hz)))

/-- All-bidegree injectivity of truncated symmetric comultiplication for every projective module. -/
theorem comulProj_injective {n : ℕ} (h : IsShearExponent R n) (M : Type v)
    [AddCommGroup M] [Module R M] [Projective R M]
    [((truncIdeal R n M).restrictScalars R).IsCoideal] (a b : ℕ) :
    Function.Injective (comulProjOf (homogeneousSubmodule R n M) Coalgebra.comul (a + b) a b) := by
  have := h.isCoideal_truncIdeal (M →₀ R)
  have : Module.Flat R (Trunc[R, n, M]^1) := Module.Flat.of_linearEquiv
    ((lowDegEquiv R n M (lt_of_lt_of_le Nat.one_lt_two h.two_le)).symm.trans
      (homogeneousSubmoduleOneEquiv R M))
  exact (isPrimitivelyGenerated R n M).toSignedComulRec.comulProjOf_injective_of_projective
    (M := M) (ℬ := homogeneousSubmodule R n (M →₀ R)) (ΔB := Coalgebra.comul)
    (fun f => map R n f) (fun g => map R n g) (fun f => isGradedComulHom_map R n f)
    (fun g => preservesGrading_map R n g) (fun f g hgf => by rw [← map_comp, hgf, map_id])
    fun k _ _ => comulProj_step_one_injective_of_basis R h
      (Finsupp.basisSingleOne : Basis M R (M →₀ R)) k

end PolynomialBridge

section ShearSetup
variable (n : ℕ) (M : Type v) [AddCommGroup M] [Module R M]

/-- Right multiplication `Sym^{n-1} M ⊗ M →ₗ[R] Sym^n M`. -/
noncomputable def symMulVec : Sym[R, M]^(n - 1) ⊗[R] M →ₗ[R] Sym[R, M]^n :=
  mulProj (fun k => Sym[R, M]^k) (n - 1) 1 n ∘ₗ
    TensorProduct.map LinearMap.id (homogeneousSubmoduleOneEquiv R M).symm.toLinearMap

@[simp] theorem coe_symMulVec_tmul {n : ℕ} (hn : 1 ≤ n) (x : Sym[R, M]^(n - 1)) (v : M) :
    ((symMulVec R n M (x ⊗ₜ[R] v) : Sym[R, M]^n) : SymmetricAlgebra R M) =
      x.1 * SymmetricAlgebra.ι R M v := by
  simp only [symMulVec, LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.id_apply,
    LinearEquiv.coe_toLinearMap, coe_mulProj_of_add _ (Nat.sub_add_cancel hn),
    coe_homogeneousSubmoduleOneEquiv_symm_apply]

/-- Truncated right multiplication `Sym^{n-1} M ⊗ M →ₗ[R] TruncSym^n M`. -/
noncomputable def truncMulVec : Sym[R, M]^(n - 1) ⊗[R] M →ₗ[R] Trunc[R, n, M]^n :=
  mkDeg R n M n ∘ₗ symMulVec R n M

/-- The degree-`n` truncated symmetric shear endomorphism `mapDeg (prodShear) n - 1`. -/
noncomputable def shearEnd : End R (Trunc[R, n, M × M]^n) :=
  mapDeg R n (LinearMap.prodShear R M) n - 1

section MapNaturality
variable {M} {N : Type v'} [AddCommGroup N] [Module R N]

theorem shearEnd_naturality (f : M →ₗ[R] N) :
    mapDeg R n (f.prodMap f) n ∘ₗ shearEnd R n M =
      shearEnd R n N ∘ₗ mapDeg R n (f.prodMap f) n := by
  rw [shearEnd, shearEnd, LinearMap.comp_sub, LinearMap.sub_comp, Module.End.one_eq_id,
    Module.End.one_eq_id, LinearMap.comp_id, LinearMap.id_comp, ← mapDeg_comp R n (f.prodMap f),
    ← mapDeg_comp R n (LinearMap.prodShear R N), LinearMap.prodMap_comp_prodShear]

theorem symMulVec_naturality (f : M →ₗ[R] N) (hn : 1 ≤ n) :
    SymmetricAlgebra.mapDeg R f n ∘ₗ symMulVec R n M =
      symMulVec R n N ∘ₗ TensorProduct.map (SymmetricAlgebra.mapDeg R f (n - 1)) f :=
  TensorProduct.ext' fun x v => Subtype.ext <| by
    simp only [LinearMap.comp_apply, TensorProduct.map_tmul, coe_symMulVec_tmul R _ hn]
    change SymmetricAlgebra.map R f (symMulVec R n M (x ⊗ₜ[R] v)).1 = _
    simp only [coe_symMulVec_tmul R _ hn, _root_.map_mul, SymmetricAlgebra.map_apply_ι]
    rfl

end MapNaturality

section CoidealShear
variable [((truncIdeal R n M).restrictScalars R).IsCoideal]

/-- Truncated codifferential `TruncSym^n M →ₗ[R] Sym^{n-1} M ⊗ M` (for `2 ≤ n`). -/
noncomputable def truncCodiff (hn : 2 ≤ n) : Trunc[R, n, M]^n →ₗ[R] Sym[R, M]^(n - 1) ⊗[R] M :=
  TensorProduct.map (lowDegEquiv R n M (by omega)).symm.toLinearMap
      ((lowDegEquiv R n M (by omega)).symm.trans (homogeneousSubmoduleOneEquiv R M)).toLinearMap ∘ₗ
    comulProjOf (homogeneousSubmodule R n M) Coalgebra.comul n (n - 1) 1

/-- Bridge: `truncCodiff ∘ mkDeg` equals `(id ⊗ oneEquiv) ∘ comulProj` on `Sym^n M`. -/
theorem truncCodiff_comp_mkDeg (hn : 2 ≤ n) :
    truncCodiff R n M hn ∘ₗ mkDeg R n M n =
      TensorProduct.map LinearMap.id (homogeneousSubmoduleOneEquiv R M).toLinearMap ∘ₗ
        comulProj (fun k => Sym[R, M]^k) n (n - 1) 1 := by
  have hmk : PreservesGrading (fun k => Sym[R, M]^k) (homogeneousSubmodule R n M) (mk R n M) :=
    fun _ _ hx => ⟨_, hx, rfl⟩
  have hnat := comulProjOf_naturality (fun k => Sym[R, M]^k) (homogeneousSubmodule R n M)
    Coalgebra.comul Coalgebra.comul (mk R n M).toLinearMap hmk
    (LinearMap.ext fun y => (comul_mk R n M y).symm) n (n - 1) 1
  rw [truncCodiff, LinearMap.comp_assoc, show mkDeg R n M n = GradedAlgebra.mapDeg _ _
      (mk R n M).toLinearMap hmk n from rfl, ← hnat, ← LinearMap.comp_assoc,
    ← TensorProduct.map_comp]
  exact congrArg (· ∘ₗ _) <| congrArg₂ TensorProduct.map
    (LinearMap.ext (lowDegEquiv R n M (by omega)).symm_apply_apply)
    (LinearMap.ext fun y => congrArg (homogeneousSubmoduleOneEquiv R M)
      ((lowDegEquiv R n M (by omega)).symm_apply_apply y))

/-- Bundled `(n - 1, 1)` presentation on `Sym^{n-1} M ⊗ M`. -/
noncomputable def subOnePresentation (hn : 2 ≤ n) :
    SubOnePresentation (homogeneousSubmodule R n M) Coalgebra.comul n (Sym[R, M]^(n - 1) ⊗[R] M)
    where
  equiv := TensorProduct.congr (lowDegEquiv R n M (by omega)).symm
    ((lowDegEquiv R n M (by omega)).symm.trans (homogeneousSubmoduleOneEquiv R M))
  mul := truncMulVec R n M
  comul := truncCodiff R n M hn
  mul_comp_equiv := TensorProduct.ext' fun x y => Subtype.ext <| by
    obtain ⟨x, rfl⟩ := (lowDegEquiv R n M (by omega)).surjective x
    obtain ⟨y, rfl⟩ := (lowDegEquiv R n M (by omega)).surjective y
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, TensorProduct.congr_tmul,
      LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply, truncMulVec, coe_mkDeg_apply,
      coe_symMulVec_tmul R M (by omega : 1 ≤ n), ι_homogeneousSubmoduleOneEquiv_apply,
      coe_mulProj_of_add _ (by omega : n - 1 + 1 = n)]
    simp only [lowDegEquiv_apply, coe_mkDeg_apply, _root_.map_mul]
  comul_eq := rfl

/-- Shear-comultiplication formula for `TruncatedSymmetricAlgebra`. -/
theorem prodShear_tmul [((truncIdeal R n (M × M)).restrictScalars R).IsCoideal]
    (x y : TruncatedSymmetricAlgebra R n M) :
    prodEquiv R n M M (map R n (LinearMap.prodShear R M)
        ((prodEquiv R n M M).symm (x ⊗ₜ[R] y))) =
      LinearMap.lTensor _ (LinearMap.mulRight R y) (Coalgebra.comul (R := R) x) :=
  (prodSplitting R n M M).toProdSplitting.prodShear_tmul (map R n (LinearMap.prodShear R M))
    Coalgebra.comul (fun a => AlgHom.congr_fun (by
      rw [AlgHom.comp_assoc, ← map_comp, LinearMap.prodShear_comp_inl]
      exact algHom_ext R n <| LinearMap.ext fun v => by simp :
        ((prodEquiv R n M M).toAlgHom.comp (map R n (LinearMap.prodShear R M))).comp
          (map R n (LinearMap.inl R M M)) = Bialgebra.comulAlgHom R _) a)
    (fun b => AlgHom.congr_fun (by rw [← map_comp, LinearMap.prodShear_comp_inr] :
      (map R n (LinearMap.prodShear R M)).comp (map R n (LinearMap.inr R M M)) =
        map R n (LinearMap.inr R M M)) b) x y

theorem isComulShear [((truncIdeal R n (M × M)).restrictScalars R).IsCoideal] :
    IsComulShear (homogeneousSubmodule R n M) Coalgebra.comul
      (prodHomogeneousEquiv R n M M n) (shearEnd R n M) :=
  (isPrimitivelyGenerated R n M).toSignedComulRec.isComulShear_of_prodSplitting
    (prodSplitting R n M M) (map R n (LinearMap.prodShear R M)) (preservesGrading_map R n _)
    (prodShear_tmul R n M) n

variable {n} (h : IsShearExponent R n)
include h

theorem truncMulVec_surjective : Function.Surjective (truncMulVec R n M) :=
  (subOnePresentation R n M h.two_le).mul_surjective (homogeneousSubmodule_eq_pow_one R n M)
    (Nat.le_of_succ_le h.two_le)

section Projective
variable [Projective R M]

theorem isRegularComulShear :
    have := h.isCoideal_truncIdeal (M × M)
    IsRegularComulShear (homogeneousSubmodule R n M) Coalgebra.comul
      (prodHomogeneousEquiv R n M M n) (shearEnd R n M) (1 : R) := by
  have := h.isCoideal_truncIdeal (M × M)
  refine ⟨isComulShear R n M, (isPrimitivelyGenerated R n M).toSigned _, h, ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 :=
    ⟨n - 1, (Nat.sub_add_cancel (Nat.le_of_succ_le h.two_le)).symm⟩
  exact comulProj_injective R h M m 1

theorem truncCodiff_injective : Function.Injective (truncCodiff R n M h.two_le) :=
  (subOnePresentation R n M h.two_le).comul_injective (isRegularComulShear R M h).injective_comul

theorem shearEnd_pow_eq_zero : shearEnd R n M ^ n = 0 :=
  (isRegularComulShear R M h).pow_n_eq_zero

noncomputable def bottomLayerSubOneEquiv :
    BottomLayer (shearEnd R n M) (n - 1) ≃ₗ[R] (Trunc[R, n, M]^n) × (Trunc[R, n, M]^n) :=
  (isRegularComulShear R M h).bottomLayerSubOneEquiv

noncomputable def bottomLayerSubTwoEquiv :
    BottomLayer (shearEnd R n M) (n - 2) ≃ₗ[R] ↥(LinearMap.ker (truncMulVec R n M)) ⧸
      (LinearMap.range (truncCodiff R n M h.two_le)).submoduleOf
        (LinearMap.ker (truncMulVec R n M)) :=
  (isRegularComulShear R M h).bottomLayerSubTwoEquiv (subOnePresentation R n M h.two_le)

theorem additiveInvariant_bottomLayer_sub_one {α : Type w} [AddCommMonoid α]
    (μ : AdditiveInvariant.{u, max u v, w} R α) :
    μ.eval (BottomLayer (shearEnd R n M) (n - 1)) =
      μ.eval (Trunc[R, n, M]^n) + μ.eval (Trunc[R, n, M]^n) :=
  (isRegularComulShear R M h).additiveInvariant_bottomLayer_sub_one μ

theorem length_bottomLayer_sub_one :
    length R (BottomLayer (shearEnd R n M) (n - 1)) =
      length R (Trunc[R, n, M]^n) + length R (Trunc[R, n, M]^n) :=
  (isRegularComulShear R M h).length_bottomLayer_sub_one

theorem additiveInvariant_bottomLayer_sub_two_add {α : Type w} [AddCommMonoid α]
    (μ : AdditiveInvariant.{u, max u v, w} R α) :
    μ.eval (BottomLayer (shearEnd R n M) (n - 2)) + μ.eval (Trunc[R, n, M]^n) +
        μ.eval (Trunc[R, n, M]^n) = μ.eval (Sym[R, M]^(n - 1) ⊗[R] M) :=
  (isRegularComulShear R M h).additiveInvariant_bottomLayer_sub_two_add
    (subOnePresentation R n M h.two_le) μ

theorem length_bottomLayer_sub_two_add :
    length R (BottomLayer (shearEnd R n M) (n - 2)) + length R (Trunc[R, n, M]^n) +
        length R (Trunc[R, n, M]^n) = length R (Sym[R, M]^(n - 1) ⊗[R] M) :=
  (isRegularComulShear R M h).length_bottomLayer_sub_two_add (subOnePresentation R n M h.two_le)

section RankNullity
variable [HasRankNullity.{max u v, u} R]

theorem rank_bottomLayer_sub_one :
    Module.rank R (BottomLayer (shearEnd R n M) (n - 1)) =
      Module.rank R (Trunc[R, n, M]^n) + Module.rank R (Trunc[R, n, M]^n) :=
  (isRegularComulShear R M h).rank_bottomLayer_sub_one

theorem finrank_bottomLayer_sub_one (hfin : Module.rank R (Trunc[R, n, M]^n) < Cardinal.aleph0) :
    finrank R (BottomLayer (shearEnd R n M) (n - 1)) =
      finrank R (Trunc[R, n, M]^n) + finrank R (Trunc[R, n, M]^n) :=
  (isRegularComulShear R M h).finrank_bottomLayer_sub_one hfin

theorem rank_bottomLayer_sub_two_add :
    Module.rank R (BottomLayer (shearEnd R n M) (n - 2)) + Module.rank R (Trunc[R, n, M]^n) +
        Module.rank R (Trunc[R, n, M]^n) = Module.rank R (Sym[R, M]^(n - 1) ⊗[R] M) :=
  (isRegularComulShear R M h).rank_bottomLayer_sub_two_add (subOnePresentation R n M h.two_le)

theorem finrank_bottomLayer_sub_two_add
    (hfin : Module.rank R (Sym[R, M]^(n - 1) ⊗[R] M) < Cardinal.aleph0) :
    finrank R (BottomLayer (shearEnd R n M) (n - 2)) + finrank R (Trunc[R, n, M]^n) +
        finrank R (Trunc[R, n, M]^n) = finrank R (Sym[R, M]^(n - 1) ⊗[R] M) :=
  (isRegularComulShear R M h).finrank_bottomLayer_sub_two_add
    (subOnePresentation R n M h.two_le) hfin

theorem finrank_bottomLayer_sub_two_add_mul [StrongRankCondition R]
    [Module.Free R (Sym[R, M]^(n - 1))] [Module.Finite R (Sym[R, M]^(n - 1))]
    [Module.Free R M] [Module.Finite R M] :
    finrank R (BottomLayer (shearEnd R n M) (n - 2)) + 2 * finrank R (Trunc[R, n, M]^n) =
      finrank R (Sym[R, M]^(n - 1)) * finrank R M := by
  rw [two_mul, ← add_assoc]
  exact (isRegularComulShear R M h).finrank_bottomLayer_sub_two_add_mul
    (subOnePresentation R n M h.two_le)

end RankNullity
end Projective

section NaturalEquivs
variable {N : Type v'} [AddCommGroup N] [Module R N]
  [((truncIdeal R n N).restrictScalars R).IsCoideal] (f : M →ₗ[R] N)

theorem subOnePresentation_equiv_natural :
    (subOnePresentation R n N h.two_le).equiv.toLinearMap ∘ₗ
        TensorProduct.map (mapDeg R n f (n - 1)) (mapDeg R n f 1) =
      TensorProduct.map (SymmetricAlgebra.mapDeg R f (n - 1)) f ∘ₗ
        (subOnePresentation R n M h.two_le).equiv.toLinearMap :=
  TensorProduct.ext' fun x y => by
    have hn := h.two_le
    obtain ⟨x', rfl⟩ := (lowDegEquiv R n M (by omega)).surjective x
    obtain ⟨y', rfl⟩ := (lowDegEquiv R n M (by omega)).surjective y
    have h1 := LinearMap.congr_fun (lowDegEquiv_naturality R n f (by omega : n - 1 < n)) x'
    have h2 := LinearMap.congr_fun (lowDegEquiv_naturality R n f (by omega : 1 < n)) y'
    have h3 : homogeneousSubmoduleOneEquiv R N (SymmetricAlgebra.mapDeg R f 1 y') =
        f (homogeneousSubmoduleOneEquiv R M y') := TauCeti.SymmetricAlgebra.ι_injective R N <| by
      rw [ι_homogeneousSubmoduleOneEquiv_apply, ← SymmetricAlgebra.map_apply_ι,
        ι_homogeneousSubmoduleOneEquiv_apply]
      rfl
    simp only [subOnePresentation, LinearMap.comp_apply, TensorProduct.map_tmul,
      LinearEquiv.coe_toLinearMap, TensorProduct.congr_tmul, LinearEquiv.trans_apply,
      LinearEquiv.symm_apply_apply] at h1 h2 ⊢
    rw [h1, h2, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply, h3]

theorem isComulShearHom :
    have := h.isCoideal_truncIdeal (M × M)
    have := h.isCoideal_truncIdeal (N × N)
    IsComulShearHom (Coalgebra.comul (R := R)) (Coalgebra.comul (R := R))
      (prodHomogeneousEquiv R n M M n) (prodHomogeneousEquiv R n N N n)
      (shearEnd R n M) (shearEnd R n N) (map R n f) (mapDeg R n (f.prodMap f) n) :=
  have := h.isCoideal_truncIdeal (M × M)
  have := h.isCoideal_truncIdeal (N × N)
  (prodSplitting R n M M).isComulShearHom (prodSplitting R n N N) (isGradedComulHom_map R n f)
    (preservesGrading_map R n _) (by simp [prodSplitting, ← map_comp])
    (by simp [prodSplitting, ← map_comp]) (shearEnd_naturality R n f)

theorem bottomLayerSubOneEquiv_natural [Projective R M] [Projective R N]
    (x : BottomLayer (shearEnd R n M) (n - 1)) :
    bottomLayerSubOneEquiv R N h (BottomLayer.map (shearEnd_naturality R n f) (n - 1) x) =
      Prod.map (mapDeg R n f n) (mapDeg R n f n) (bottomLayerSubOneEquiv R M h x) :=
  (isRegularComulShear R M h).bottomLayerSubOneEquiv_natural (isRegularComulShear R N h)
    (isComulShearHom R M h f) x

theorem bottomLayerSubTwoEquiv_natural [Projective R M] [Projective R N]
    {hp : LinearMap.ker (truncMulVec R n M) ≤ (LinearMap.ker (truncMulVec R n N)).comap
      (TensorProduct.map (SymmetricAlgebra.mapDeg R f (n - 1)) f)}
    {hq : LinearMap.ker (truncMulVec R n M) ⊓ LinearMap.range (truncCodiff R n M h.two_le) ≤
      (LinearMap.range (truncCodiff R n N h.two_le)).comap
        (TensorProduct.map (SymmetricAlgebra.mapDeg R f (n - 1)) f)}
    (x : BottomLayer (shearEnd R n M) (n - 2)) :
    bottomLayerSubTwoEquiv R N h (BottomLayer.map (shearEnd_naturality R n f) (n - 2) x) =
      Submodule.subquotientMap (TensorProduct.map (SymmetricAlgebra.mapDeg R f (n - 1)) f) hp hq
        (bottomLayerSubTwoEquiv R M h x) :=
  (isRegularComulShear R M h).bottomLayerSubTwoEquiv_natural (isRegularComulShear R N h)
    (isComulShearHom R M h f) (subOnePresentation R n M h.two_le)
    (subOnePresentation R n N h.two_le) _ (subOnePresentation_equiv_natural R M h f) x

end NaturalEquivs
end CoidealShear
end ShearSetup

end TruncatedSymmetricAlgebra
