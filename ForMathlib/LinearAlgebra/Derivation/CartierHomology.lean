/-
Copyright (c) 2026 Spin-Jordan Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ForMathlib.LinearAlgebra.CyclicModule.RegularSymmetric
import ForMathlib.LinearAlgebra.Derivation.CartierSplitting
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.LinearAlgebra.TensorProduct.Pi

/-!
# Cartier Homology Functoriality, Cyclic Vanishing, and Monomial Comultiplication

Ring-level (`[CommRing R]`) general API extending `CartierSplitting`:
* `SymmetricAlgebra.comulProj_monomialBasis` (all degrees `m + 1`, arbitrary basis, no `Fintype`,
  no `IsCoideal`) and its `TruncatedSymmetricAlgebra.truncCodiff_mkDeg_monomialBasis` corollary.
* `TruncatedSymmetricAlgebra.symMulVec_surjective`, basis-free cyclic-module bijectivity
  `symMulVec_bijective_of_span_singleton`, and vanishing `subsingleton_cartierH_of_span_singleton`.
* Functoriality (`cartierHMap_id`, `cartierHMap_comp`, `cartierHEquiv`, `cartierHEquiv_intertwine`),
  general nilpotency `cartierHMap_sub_one_pow_eq_zero`, and the projective short exact sequence
  `cartierQShortExact`.
-/

open scoped TensorProduct
open Module GradedAlgebra
open TauCeti.SymmetricAlgebra (homogeneousSubmoduleOneEquiv
  coe_homogeneousSubmoduleOneEquiv_symm_apply)

local notation "Sym[" R ", " M "]^" k:arg => TauCeti.SymmetricAlgebra.homogeneousSubmodule R M k

theorem Finsupp.degree_sub_single {κ : Type*} {d : κ →₀ ℕ} {i : κ} (hi : i ∈ d.support) :
    (d - Finsupp.single i 1).degree = d.degree - 1 := by
  have hle : Finsupp.single i 1 ≤ d :=
    Finsupp.single_le_iff.mpr (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi))
  have hadd : (d - Finsupp.single i 1).degree + (Finsupp.single i 1).degree = d.degree := by
    conv_rhs => rw [← tsub_add_cancel_of_le hle]
    exact (Finsupp.sum_add_index' (f := d - Finsupp.single i 1) (g := Finsupp.single i 1)
      (h := fun _ v => v) (fun _ => rfl) (fun _ _ _ => rfl)).symm
  change (d - Finsupp.single i 1).degree + (Finsupp.single i 1).sum (fun _ v => v) = d.degree
    at hadd
  rw [Finsupp.sum_single_index rfl] at hadd
  exact Nat.eq_sub_of_add_eq hadd

/-- A composite `IsShearExponent R n` forces `Subsingleton R` via `n.minFac`. -/
theorem GradedAlgebra.IsShearExponent.subsingleton_of_not_prime {R : Type*} [Semiring R] {n : ℕ}
    (h : GradedAlgebra.IsShearExponent R n) (hnp : ¬ n.Prime) : Subsingleton R := by
  have hn2 := h.two_le
  set q := n.minFac
  have hqp : q.Prime := Nat.minFac_prime (by omega)
  have hq_lt : q < n := lt_of_le_of_ne (Nat.minFac_le (by omega)) fun heq => hnp (heq ▸ hqp)
  have hqm : q * (n / q) = n := Nat.mul_div_cancel' (Nat.minFac_dvd n)
  have h0 : IsUnit (0 : R) := by
    rw [← h.natCast_eq_zero, ← hqm, Nat.cast_mul]
    exact (h.isUnit_natCast hqp.pos hq_lt).mul
      (h.isUnit_natCast (Nat.div_pos (le_of_lt hq_lt) hqp.pos)
        (Nat.div_lt_self (by omega) hqp.one_lt))
  exact subsingleton_of_zero_eq_one (isUnit_zero_iff.mp h0)

namespace SymmetricAlgebra

/-- Right-comultiplication formula on any monomial basis of `Sym^{m+1} M` over an arbitrary
`[CommRing R]` (no `Fintype`, no `IsCoideal`, all `m : ℕ`). -/
theorem comulProj_monomialBasis (R : Type*) [CommRing R] {M κ : Type*}
    [AddCommGroup M] [Module R M] (b : Module.Basis κ R M) (m : ℕ)
    (d : {d : κ →₀ ℕ // d.degree = m + 1}) :
    TensorProduct.map LinearMap.id (homogeneousSubmoduleOneEquiv R M).toLinearMap
        (comulProj (fun k => Sym[R, M]^k) (m + 1) m 1 (monomialBasis R b (m + 1) d)) =
      ∑ i : d.1.support, (d.1 i.1 : R) •
        (monomialBasis R b m ⟨d.1 - Finsupp.single i.1 1, by
          rw [Finsupp.degree_sub_single i.2, d.2]
          rfl⟩ ⊗ₜ[R] b i.1) := by
  classical
  let e := (TensorProduct.congr (LinearEquiv.refl R (Sym[R, M]^m)) b.repr).trans
    (TensorProduct.finsuppScalarRight R R (Sym[R, M]^m) κ)
  have he_eval : ∀ (z : Sym[R, M]^m ⊗[R] M) (i : κ),
      e z i = (TensorProduct.rid R (Sym[R, M]^m)).toLinearMap
        ((b.coord i).lTensor (Sym[R, M]^m) z) := fun z i =>
    TensorProduct.inductionOn z
      (fun x v => by
        simp only [e, LinearEquiv.trans_apply, TensorProduct.congr_tmul, LinearEquiv.refl_apply,
          TensorProduct.finsuppScalarRight_apply_tmul, Finsupp.sum, Finsupp.finsetSum_apply,
          LinearEquiv.coe_toLinearMap, LinearMap.lTensor_tmul, Module.Basis.coord_apply,
          TensorProduct.rid_tmul]
        by_cases hi : i ∈ (b.repr v).support
        · rw [Finset.sum_eq_single i]
          · simp
          · intro j _ hji
            exact Finsupp.single_eq_of_ne hji.symm
          · intro h
            exact absurd hi h
        · rw [Finsupp.notMem_support_iff.mp hi, zero_smul, Finset.sum_eq_zero]
          intro j hj
          exact Finsupp.single_eq_of_ne (fun h => hi (h ▸ hj)))
      (fun x y hx hy => by
        rw [_root_.map_add, Finsupp.add_apply, _root_.map_add, _root_.map_add, hx, hy])
  apply e.injective
  ext1 i
  rw [he_eval, he_eval]
  apply Subtype.ext
  apply (equivMvPolynomial b).injective
  have hlhs : ((TensorProduct.rid R (Sym[R, M]^m)).toLinearMap ((b.coord i).lTensor (Sym[R, M]^m)
      (TensorProduct.map LinearMap.id (homogeneousSubmoduleOneEquiv R M).toLinearMap
        (comulProj (fun k => Sym[R, M]^k) (m + 1) m 1 (monomialBasis R b (m + 1) d))))).1 =
      contractRightMap (fun k => Sym[R, M]^k) Coalgebra.comul
        (b.coord i ∘ₗ (homogeneousSubmoduleOneEquiv R M).toLinearMap)
        (monomialBasis R b (m + 1) d).1 := by
    have hcomp : (b.coord i).lTensor (Sym[R, M]^m) ∘ₗ
        TensorProduct.map LinearMap.id (homogeneousSubmoduleOneEquiv R M).toLinearMap =
        (b.coord i ∘ₗ (homogeneousSubmoduleOneEquiv R M).toLinearMap).lTensor (Sym[R, M]^m) := by
      rw [LinearMap.lTensor, LinearMap.lTensor, ← TensorProduct.map_comp, LinearMap.id_comp]
    rw [LinearEquiv.coe_toLinearMap, ← LinearMap.comp_apply, hcomp]
    have hcr := (SymmetricAlgebra.isPrimitivelyGenerated R M).toSignedComulRec
    exact hcr.coe_contractRight_eq_contractRightMap
      (b.coord i ∘ₗ (homogeneousSubmoduleOneEquiv R M).toLinearMap) m
      (monomialBasis R b (m + 1) d)
  rw [hlhs, TruncatedSymmetricAlgebra.equivMvPolynomial_contractRightMap,
    equivMvPolynomial_monomialBasis, _root_.map_sum, _root_.map_sum,
    AddSubmonoidClass.coe_finsetSum, _root_.map_sum]
  ext f
  rw [MvPolynomial.coeff_pderiv, MvPolynomial.coeff_monomial, MvPolynomial.coeff_sum]
  by_cases hi : i ∈ d.1.support
  · rw [Finset.sum_eq_single ⟨i, hi⟩]
    · simp only [map_smul, LinearMap.lTensor_tmul, Module.Basis.coord_apply, Module.Basis.repr_self,
        Finsupp.single_eq_same, LinearEquiv.coe_toLinearMap, TensorProduct.rid_tmul, one_smul,
        SetLike.val_smul, equivMvPolynomial_monomialBasis, MvPolynomial.coeff_smul,
        MvPolynomial.coeff_monomial, smul_eq_mul]
      by_cases hf : d.1 = f + Finsupp.single i 1
      · have hsub : d.1 - Finsupp.single i 1 = f := by rw [hf, add_tsub_cancel_right]
        have hdi : d.1 i = f i + 1 := by rw [hf, Finsupp.add_apply, Finsupp.single_eq_same]
        rw [ite_eq_left hf, ite_eq_left hsub, hdi, Nat.cast_add, Nat.cast_one, one_mul, mul_one]
      · have hsub : d.1 - Finsupp.single i 1 ≠ f := fun h => hf <| by
          have hle : Finsupp.single i 1 ≤ d.1 :=
            Finsupp.single_le_iff.mpr (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi))
          rw [← h, tsub_add_cancel_of_le hle]
        simp [hf, hsub]
    · intro j _ hji
      have hne : i ≠ j.1 := fun h => hji (Subtype.ext h.symm)
      simp only [map_smul, LinearMap.lTensor_tmul, Module.Basis.coord_apply, Module.Basis.repr_self,
        Finsupp.single_eq_of_ne hne, TensorProduct.tmul_zero, _root_.map_zero, smul_zero,
        Submodule.coe_zero, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
    · intro h
      exact absurd (Finset.mem_univ _) h
  · have hdi : d.1 i = 0 := Finsupp.notMem_support_iff.mp hi
    have hne : d.1 ≠ f + Finsupp.single i 1 := fun h => by
      have := congrArg (fun g : κ →₀ ℕ => g i) h
      simp [hdi] at this
    rw [ite_eq_right hne, zero_mul, Finset.sum_eq_zero]
    intro j _
    have hne' : i ≠ j.1 := fun h => hi (h ▸ j.2)
    simp only [map_smul, LinearMap.lTensor_tmul, Module.Basis.coord_apply, Module.Basis.repr_self,
      Finsupp.single_eq_of_ne hne', TensorProduct.tmul_zero, _root_.map_zero, smul_zero,
      Submodule.coe_zero, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]

end SymmetricAlgebra

namespace TruncatedSymmetricAlgebra

universe u v v'

variable (R : Type u) [CommRing R]

section MonomialCodiff

/-- Explicit monomial formula for `truncCodiff` over an arbitrary `[CommRing R]` and basis `b`. -/
theorem truncCodiff_mkDeg_monomialBasis {M κ : Type*} [AddCommGroup M] [Module R M]
    (b : Module.Basis κ R M) {n : ℕ} (hn : 2 ≤ n)
    [((truncIdeal R n M).restrictScalars R).IsCoideal] (d : {d : κ →₀ ℕ // d.degree = n}) :
    truncCodiff R n M hn (mkDeg R n M n (SymmetricAlgebra.monomialBasis R b n d)) =
      ∑ i : d.1.support, (d.1 i.1 : R) •
        (SymmetricAlgebra.monomialBasis R b (n - 1)
          ⟨d.1 - Finsupp.single i.1 1,
            by rw [Finsupp.degree_sub_single i.2, d.2]⟩ ⊗ₜ[R] b i.1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, (Nat.sub_add_cancel (by omega)).symm⟩
  rw [← LinearMap.comp_apply, truncCodiff_comp_mkDeg]
  exact SymmetricAlgebra.comulProj_monomialBasis R b m d

end MonomialCodiff

section CyclicVanishing

/-- Right multiplication `symMulVec : Sym^{n-1} M ⊗ M →ₗ[R] Sym^n M` is surjective for `1 ≤ n`. -/
theorem symMulVec_surjective (M : Type v) [AddCommGroup M] [Module R M] {n : ℕ} (hn : 1 ≤ n) :
    Function.Surjective (symMulVec R n M) := by
  rw [symMulVec, mulProj_eq_ofEq_comp_mulDeg (fun k => Sym[R, M]^k) (Nat.sub_add_cancel hn),
    LinearMap.coe_comp, LinearMap.coe_comp]
  refine (LinearEquiv.ofEq _ _ _).surjective.comp <|
    (mulDeg_surjective_of_eq_pow_one (fun k => Sym[R, M]^k)
      (SymmetricAlgebra.isPrimitivelyGenerated R M).gen (n - 1) 1).comp ?_
  exact TensorProduct.map_surjective Function.surjective_id
    (homogeneousSubmoduleOneEquiv R M).symm.surjective

/-- Basis-free cyclic-module bijectivity: if `M = R ∙ v` (covering `w = 0`, `w = 1`,
`[Subsingleton κ]` bases, and non-free quotients `R ⧸ I`), then `symMulVec R n M` is bijective
for all `1 ≤ n`. -/
theorem symMulVec_bijective_of_span_singleton {M : Type v} [AddCommGroup M] [Module R M]
    {n : ℕ} (hn : 1 ≤ n) {v : M} (hv : Submodule.span R {v} = ⊤) :
    Function.Bijective (symMulVec R n M) := by
  refine ⟨?_, symMulVec_surjective R M hn⟩
  have hpow_mem : ∀ k : ℕ, (SymmetricAlgebra.ι R M v) ^ k ∈ Sym[R, M]^k := fun k =>
    pow_mem_graded_one (fun j => Sym[R, M]^j)
      (by simp [TauCeti.SymmetricAlgebra.homogeneousSubmodule]) k
  have haeval_surj :
      Function.Surjective (Polynomial.aeval (R := R) (SymmetricAlgebra.ι R M v)) := by
    intro y
    induction y using SymmetricAlgebra.induction with
    | algebraMap r => exact ⟨Polynomial.C r, by simp⟩
    | ι m =>
      obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp (hv ▸ Submodule.mem_top : m ∈ _)
      exact ⟨Polynomial.C r * Polynomial.X, by simp [Algebra.smul_def]⟩
    | mul a b ha hb =>
      obtain ⟨p, rfl⟩ := ha
      obtain ⟨q, rfl⟩ := hb
      exact ⟨p * q, _root_.map_mul _ p q⟩
    | add a b ha hb =>
      obtain ⟨p, rfl⟩ := ha
      obtain ⟨q, rfl⟩ := hb
      exact ⟨p + q, _root_.map_add _ p q⟩
  have hspan_deg : ∀ (k : ℕ) (x : Sym[R, M]^k),
      ∃ r : R, x = r • ⟨(SymmetricAlgebra.ι R M v) ^ k, hpow_mem k⟩ := fun k x => by
    obtain ⟨P, hP⟩ := haeval_surj x.1
    refine ⟨P.coeff k, ?_⟩
    have hproj := congrArg (projSub (fun j => Sym[R, M]^j) k) hP
    rw [projSub_of_mem _ x.2, Polynomial.as_sum_support_C_mul_X_pow P, _root_.map_sum,
      _root_.map_sum] at hproj
    rw [show x = ⟨x.1, x.2⟩ from rfl, ← hproj]
    by_cases hk : k ∈ P.support
    · rw [Finset.sum_eq_single k]
      · simp only [_root_.map_mul, Polynomial.aeval_C, _root_.map_pow, Polynomial.aeval_X,
          ← Algebra.smul_def, map_smul, projSub_of_mem _ (hpow_mem k)]
      · intro j _ hjk
        simp only [_root_.map_mul, Polynomial.aeval_C, _root_.map_pow, Polynomial.aeval_X,
          ← Algebra.smul_def, map_smul, projSub_of_mem_ne _ (hpow_mem j) hjk, smul_zero]
      · intro h
        exact absurd hk h
    · rw [Polynomial.notMem_support_iff.mp hk, zero_smul, Finset.sum_eq_zero]
      intro j hj
      have hjk : j ≠ k := fun h => hk (h ▸ hj)
      simp only [_root_.map_mul, Polynomial.aeval_C, _root_.map_pow, Polynomial.aeval_X,
        ← Algebra.smul_def, map_smul, projSub_of_mem_ne _ (hpow_mem j) hjk, smul_zero]
  have hspan_ten : ∀ z : Sym[R, M]^(n - 1) ⊗[R] M, ∃ r : R, z = r • symPowTensor R M v := fun z =>
    TensorProduct.inductionOn z
      (fun x m => by
        obtain ⟨r₁, rfl⟩ := hspan_deg (n - 1) x
        obtain ⟨r₂, rfl⟩ := Submodule.mem_span_singleton.mp (hv ▸ Submodule.mem_top : m ∈ _)
        exact ⟨r₁ * r₂, by rw [symPowTensor, TensorProduct.tmul_smul, TensorProduct.smul_tmul',
          smul_smul, mul_comm, TensorProduct.smul_tmul']⟩)
      (fun x y ⟨r₁, hr₁⟩ ⟨r₂, hr₂⟩ => ⟨r₁ + r₂, by rw [hr₁, hr₂, add_smul]⟩)
  rw [injective_iff_map_eq_zero]
  intro z hz
  obtain ⟨r, rfl⟩ := hspan_ten z
  let toSpan := LinearMap.toSpanSingleton R M v
  have hsurj : Function.Surjective toSpan := LinearMap.range_eq_top.mp (by
    rw [LinearMap.range_toSpanSingleton, hv])
  let I : Ideal R := LinearMap.ker toSpan
  let e : (R ⧸ I) ≃ₗ[R] M := toSpan.quotKerEquivOfSurjective hsurj
  let φ : M →ₗ[R] Polynomial (R ⧸ I) :=
    { toFun := fun m => Polynomial.C (e.symm m) * Polynomial.X
      map_add' := fun a b => by simp [add_mul]
      map_smul' := fun r m => by
        simp only [map_smul, RingHom.id_apply, Algebra.smul_def, _root_.map_mul, mul_assoc]
        rfl }
  have hφv : φ v = Polynomial.X := by
    have he1 : e.symm v = 1 := e.injective <| by
      rw [LinearEquiv.apply_symm_apply]
      exact (show toSpan 1 = v by simp [toSpan]).symm
    change Polynomial.C (e.symm v) * Polynomial.X = Polynomial.X
    rw [he1, _root_.map_one, one_mul]
  have h0 : r • (SymmetricAlgebra.ι R M v) ^ n = 0 := by
    have hval := congrArg Subtype.val hz
    simp only [map_smul, SetLike.val_smul, Submodule.coe_zero] at hval
    rw [symPowTensor, coe_symMulVec_tmul R M hn, ← pow_succ, Nat.sub_add_cancel hn] at hval
    exact hval
  have hΦ : SymmetricAlgebra.lift φ (r • (SymmetricAlgebra.ι R M v) ^ n) = 0 := by
    rw [h0, _root_.map_zero]
  rw [map_smul, _root_.map_pow, SymmetricAlgebra.lift_ι_apply, hφv] at hΦ
  have hcoeff : Ideal.Quotient.mk I r = 0 := by
    have := congrArg (fun p : Polynomial (R ⧸ I) => p.coeff n) hΦ
    simpa [Polynomial.coeff_X_pow, Algebra.smul_def, Polynomial.coeff_C_mul] using this
  have hrv : r • v = 0 := LinearMap.mem_ker.mp (Ideal.Quotient.eq_zero_iff_mem.mp hcoeff)
  rw [symPowTensor, ← TensorProduct.tmul_smul, hrv, TensorProduct.tmul_zero]

/-- Basis-free cyclic-module Cartier vanishing: `cartierH R M hn` is subsingleton whenever
`Submodule.span R {v} = ⊤` (uniformly covering `w = 0`, `w = 1`, and non-free cyclic modules). -/
theorem subsingleton_cartierH_of_span_singleton {M : Type v} [AddCommGroup M] [Module R M]
    {n : ℕ} (hn : 2 ≤ n) [((truncIdeal R n M).restrictScalars R).IsCoideal]
    {v : M} (hv : Submodule.span R {v} = ⊤) :
    Subsingleton (cartierH R M hn) := by
  have hbot : LinearMap.ker (symMulVec R n M) = ⊥ :=
    LinearMap.ker_eq_bot.mpr (symMulVec_bijective_of_span_singleton R (by omega) hv).1
  have : Subsingleton ↥(LinearMap.ker (symMulVec R n M)) := by
    rw [hbot]
    infer_instance
  exact Submodule.Quotient.mk_surjective _ |>.subsingleton

end CyclicVanishing

section FunctorialityAndShortExact

section SingleModule

variable {n : ℕ} {M : Type v} [AddCommGroup M] [Module R M]
  [((truncIdeal R n M).restrictScalars R).IsCoideal]

@[simp] theorem cartierHMap_id (h : IsShearExponent R n) :
    cartierHMap R h (LinearMap.id : M →ₗ[R] M) = LinearMap.id :=
  LinearMap.ext fun z => Submodule.Quotient.induction_on _ z fun ⟨x, _⟩ =>
    congrArg Submodule.Quotient.mk <| Subtype.ext <| by
      change TensorProduct.map (SymmetricAlgebra.mapDeg R LinearMap.id (n - 1)) LinearMap.id x = x
      rw [SymmetricAlgebra.mapDeg_id, TensorProduct.map_id, LinearMap.id_apply]

end SingleModule

section TwoModules

variable {n : ℕ} {M : Type v} {N : Type v'} [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N]
  [((truncIdeal R n M).restrictScalars R).IsCoideal]
  [((truncIdeal R n N).restrictScalars R).IsCoideal]

theorem cartierHMap_comp {P : Type*} [AddCommGroup P] [Module R P]
    [((truncIdeal R n P).restrictScalars R).IsCoideal] (h : IsShearExponent R n)
    (g : N →ₗ[R] P) (f : M →ₗ[R] N) :
    cartierHMap R h (g.comp f) = (cartierHMap R h g).comp (cartierHMap R h f) :=
  LinearMap.ext fun z => Submodule.Quotient.induction_on _ z fun ⟨x, _⟩ =>
    congrArg Submodule.Quotient.mk <| Subtype.ext <| by
      change TensorProduct.map (SymmetricAlgebra.mapDeg R (g.comp f) (n - 1)) (g.comp f) x =
        TensorProduct.map (SymmetricAlgebra.mapDeg R g (n - 1)) g
          (TensorProduct.map (SymmetricAlgebra.mapDeg R f (n - 1)) f x)
      rw [SymmetricAlgebra.mapDeg_comp, TensorProduct.map_comp, LinearMap.comp_apply]

/-- Linear equivalence on `cartierH` induced by `e : M ≃ₗ[R] N`. -/
noncomputable def cartierHEquiv (h : IsShearExponent R n) (e : M ≃ₗ[R] N) :
    cartierH R M h.two_le ≃ₗ[R] cartierH R N h.two_le :=
  LinearEquiv.ofLinearMap (cartierHMap R h e.toLinearMap) (cartierHMap R h e.symm.toLinearMap)
    (by rw [← cartierHMap_comp, LinearEquiv.comp_coe, LinearEquiv.symm_trans_self,
      LinearEquiv.refl_toLinearMap, cartierHMap_id])
    (by rw [← cartierHMap_comp, LinearEquiv.comp_coe, LinearEquiv.self_trans_symm,
      LinearEquiv.refl_toLinearMap, cartierHMap_id])

@[simp] theorem cartierHEquiv_toLinearMap (h : IsShearExponent R n) (e : M ≃ₗ[R] N) :
    (cartierHEquiv R h e).toLinearMap = cartierHMap R h e.toLinearMap := rfl

theorem cartierHEquiv_intertwine (h : IsShearExponent R n) (e : M ≃ₗ[R] N)
    {f : Module.End R M} {g : Module.End R N} (hfg : e.toLinearMap ∘ₗ f = g ∘ₗ e.toLinearMap) :
    (cartierHEquiv R h e).toLinearMap ∘ₗ (cartierHMap R h f - 1) =
      (cartierHMap R h g - 1) ∘ₗ (cartierHEquiv R h e).toLinearMap := by
  simp only [cartierHEquiv_toLinearMap, LinearMap.comp_sub, LinearMap.sub_comp,
    Module.End.one_eq_id, LinearMap.comp_id, LinearMap.id_comp, ← cartierHMap_comp, hfg]

end TwoModules

section EndomorphismAPI

variable {n : ℕ} {M : Type v} [AddCommGroup M] [Module R M]
  [((truncIdeal R n M).restrictScalars R).IsCoideal]

/-- General nilpotency of `cartierHMap R h g - 1` whenever `g ^ m = 1` and middle binomials
of `m ≥ 1` vanish in `R`. -/
theorem cartierHMap_sub_one_pow_eq_zero (h : IsShearExponent R n) {m : ℕ} (hm : 1 ≤ m)
    (hchoose : ∀ k, 0 < k → k < m → (m.choose k : R) = 0) {g : Module.End R M} (hg : g ^ m = 1) :
    (cartierHMap R h g - 1) ^ m = 0 := by
  have hpow : ∀ k : ℕ, cartierHMap R h g ^ k = cartierHMap R h (g ^ k) := fun k => by
    induction k with
    | zero => exact (cartierHMap_id R h).symm
    | succ k ih =>
      rw [pow_succ, pow_succ, ih, Module.End.mul_eq_comp, Module.End.mul_eq_comp,
        ← cartierHMap_comp]
  exact sub_one_pow_eq_zero_of_pow_eq_one (cartierHMap R h g) hm
    (fun k hk₀ hk => natCast_end_eq_zero_of_natCast_eq_zero (hchoose k hk₀ hk))
    (by rw [hpow, hg, Module.End.one_eq_id, cartierHMap_id]; rfl)

/-- Restriction of `(Sym^{n-1} f ⊗ f) - 1` to `ker φ` for any intertwining map
`φ : Sym^{n-1} M ⊗ M →ₗ[R] E`. -/
noncomputable def tensorKerEnd (f : Module.End R M) {E : Type*} [AddCommGroup E] [Module R E]
    (φ : Sym[R, M]^(n - 1) ⊗[R] M →ₗ[R] E) {N_E : Module.End R E}
    (hφ_int : N_E ∘ₗ φ = φ ∘ₗ TensorProduct.map (SymmetricAlgebra.mapDeg R f (n - 1)) f) :
    Module.End R ↥(LinearMap.ker φ) :=
  (TensorProduct.map (SymmetricAlgebra.mapDeg R f (n - 1)) f - 1).restrict
    (p := LinearMap.ker φ) fun x hx => LinearMap.mem_ker.mpr <| by
      rw [LinearMap.sub_apply, _root_.map_sub, Module.End.one_eq_id, LinearMap.id_apply,
        LinearMap.mem_ker.mp hx, sub_zero, ← LinearMap.comp_apply, ← hφ_int,
        LinearMap.comp_apply, LinearMap.mem_ker.mp hx, _root_.map_zero]

/-- Canonical short exact sequence `0 → Trunc^n M → ker φ → (ker φ) ⧸ range (truncCodiff) → 0`
for any linear map `φ : Sym^{n-1} M ⊗ M →ₗ[R] E` vanishing on `truncCodiff` and intertwining the
induced tensor action of `f` with an endomorphism `N_E` of `E`. -/
noncomputable def codiffShortExact [Projective R M] (h : IsShearExponent R n) (f : Module.End R M)
    {E : Type*} [AddCommGroup E] [Module R E]
    (φ : Sym[R, M]^(n - 1) ⊗[R] M →ₗ[R] E)
    (hφ_cod : φ ∘ₗ truncCodiff R n M h.two_le = 0)
    {N_E : Module.End R E}
    (hφ_int : N_E ∘ₗ φ = φ ∘ₗ TensorProduct.map (SymmetricAlgebra.mapDeg R f (n - 1)) f) :
    Module.End.ShortExact (mapDeg R n f n - 1) (tensorKerEnd R f φ hφ_int)
      (Submodule.subquotientMapOfKerRange
        (TensorProduct.map (SymmetricAlgebra.mapDeg R f (n - 1)) f)
        hφ_int.symm (truncCodiff_naturality R h f) - 1) where
  i := (truncCodiff R n M h.two_le).codRestrict (LinearMap.ker φ) fun z =>
    LinearMap.mem_ker.mpr <| by rw [← LinearMap.comp_apply, hφ_cod, LinearMap.zero_apply]
  q := Submodule.mkQ _
  injective_i := fun _ _ hval => truncCodiff_injective R M h (congrArg Subtype.val hval)
  surjective_q := Submodule.mkQ_surjective _
  exact := LinearMap.exact_iff.mpr <| Submodule.ext fun ⟨x, hx⟩ => by
    simp only [LinearMap.mem_range, LinearMap.mem_ker, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero]
    exact ⟨fun ⟨z, hz⟩ => ⟨z, Subtype.ext hz⟩, fun ⟨z, hz⟩ => ⟨z, congrArg Subtype.val hz⟩⟩
  intertwine_i := LinearMap.ext fun z => Subtype.ext <| by
    simp only [LinearMap.comp_apply, LinearMap.sub_apply, Module.End.one_eq_id, LinearMap.id_apply,
      tensorKerEnd, LinearMap.restrict_apply, _root_.map_sub]
    exact congrArg (· - truncCodiff R n M h.two_le z)
      (LinearMap.congr_fun (truncCodiff_naturality R h f) z).symm
  intertwine_q := LinearMap.ext fun _ => rfl

/-- Projective-module short exact sequence `0 → Trunc^n M → ker (truncMulVec) → cartierQ → 0`
intertwining the `f - 1` endomorphisms over any `[CommRing R]`. -/
noncomputable def cartierQShortExact [Projective R M] (h : IsShearExponent R n)
    (f : Module.End R M) :
    Module.End.ShortExact (mapDeg R n f n - 1)
      (tensorKerEnd R f (truncMulVec R n M)
        (truncMulVec_naturality R (Nat.le_of_succ_le h.two_le) f))
      (cartierQMap R h f - 1) :=
  codiffShortExact R h f (truncMulVec R n M)
    (LinearMap.ext fun z => by
      rw [LinearMap.comp_apply, truncMulVec, LinearMap.comp_apply,
        ← LinearMap.comp_apply (f := symMulVec R n M), symMulVec_comp_truncCodiff R M h,
        LinearMap.zero_apply, _root_.map_zero, LinearMap.zero_apply])
    (truncMulVec_naturality R (Nat.le_of_succ_le h.two_le) f)

/-- Naturality of `cartierSplitting` on `f - 1` over any `[CommRing R]` and `[Projective R M]`. -/
theorem cartierSplitting_intertwine [Projective R M] (h : IsShearExponent R n)
    (f : Module.End R M) :
    (cartierSplitting R h M).toLinearMap ∘ₗ (cartierQMap R h f - 1) =
      ((cartierHMap R h f - 1).prodMap (frobTwistMap R n f - 1)) ∘ₗ
        (cartierSplitting R h M).toLinearMap :=
  LinearMap.ext fun z => by
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearMap.sub_apply,
      Module.End.one_eq_id, LinearMap.id_apply, _root_.map_sub, cartierSplitting_natural,
      LinearMap.prodMap_apply]
    rfl

end EndomorphismAPI

section FrobTwistProd

variable {n : ℕ} (hn : n ≠ 0) (hchoose : ∀ k, 0 < k → k < n → (n.choose k : R) = 0)
  {M N : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
include hn hchoose

/-- Binary-product additivity `frobTwist R (M × N) n ≃ₗ[R] frobTwist R M n × frobTwist R N n`
over any `[CommRing R]`, arbitrary `[Module R M] [Module R N]`, `n ≠ 0`, and vanishing middle
binomials (non-vacuous for all `n ≥ 1`, including `n = 1`). -/
noncomputable def frobTwistProdEquiv :
    frobTwist R (M × N) n ≃ₗ[R] frobTwist R M n × frobTwist R N n :=
  LinearEquiv.ofLinearMap
    ((frobTwistMap R n (LinearMap.fst R M N)).prod (frobTwistMap R n (LinearMap.snd R M N)))
    ((frobTwistMap R n (LinearMap.inl R M N)).coprod (frobTwistMap R n (LinearMap.inr R M N)))
    (LinearMap.ext fun ⟨x, y⟩ => by
      have h1 := LinearMap.comp_coprod (frobTwistMap R n (LinearMap.fst R M N))
        (frobTwistMap R n (LinearMap.inl R M N)) (frobTwistMap R n (LinearMap.inr R M N))
      have h2 := LinearMap.comp_coprod (frobTwistMap R n (LinearMap.snd R M N))
        (frobTwistMap R n (LinearMap.inl R M N)) (frobTwistMap R n (LinearMap.inr R M N))
      simp only [← frobTwistMap_comp, LinearMap.fst_comp_inl, LinearMap.fst_comp_inr,
        LinearMap.snd_comp_inl, LinearMap.snd_comp_inr, frobTwistMap_id,
        frobTwistMap_zero R hn] at h1 h2
      exact Prod.ext (by simpa using LinearMap.congr_fun h1 (x, y))
        (by simpa using LinearMap.congr_fun h2 (x, y)))
    (frobTwist_linearMap_ext R fun ⟨u, v⟩ => by
      change frobTwistMap R n (LinearMap.inl R M N)
            (frobTwistMap R n (LinearMap.fst R M N) (frobTwistPow R (M × N) n (u, v))) +
          frobTwistMap R n (LinearMap.inr R M N)
            (frobTwistMap R n (LinearMap.snd R M N) (frobTwistPow R (M × N) n (u, v))) =
        frobTwistPow R (M × N) n (u, v)
      rw [frobTwistMap_pow, frobTwistMap_pow, frobTwistMap_pow, frobTwistMap_pow]
      refine Subtype.ext <| Subtype.ext ?_
      change (SymmetricAlgebra.ι R (M × N) (u, 0)) ^ n +
          (SymmetricAlgebra.ι R (M × N) (0, v)) ^ n =
        (SymmetricAlgebra.ι R (M × N) (u, v)) ^ n
      rw [← add_pow_eq_add_pow_of_choose_eq_zero hn hchoose, ← _root_.map_add]
      congr 2; ext <;> simp)

@[simp] theorem frobTwistProdEquiv_pow (u : M) (v : N) :
    frobTwistProdEquiv R hn hchoose (frobTwistPow R (M × N) n (u, v)) =
      (frobTwistPow R M n u, frobTwistPow R N n v) :=
  Prod.ext (frobTwistMap_pow R n (LinearMap.fst R M N) (u, v))
    (frobTwistMap_pow R n (LinearMap.snd R M N) (u, v))

theorem frobTwistProdEquiv_natural {M' N' : Type*} [AddCommGroup M'] [Module R M']
    [AddCommGroup N'] [Module R N'] (f : M →ₗ[R] M') (g : N →ₗ[R] N') :
    (frobTwistProdEquiv R hn hchoose (M := M') (N := N')).toLinearMap ∘ₗ
        frobTwistMap R n (f.prodMap g) =
      (frobTwistMap R n f).prodMap (frobTwistMap R n g) ∘ₗ
        (frobTwistProdEquiv R hn hchoose (M := M) (N := N)).toLinearMap :=
  frobTwist_linearMap_ext R fun ⟨u, v⟩ => Prod.ext (by simp) (by simp)

end FrobTwistProd

end FunctorialityAndShortExact

end TruncatedSymmetricAlgebra
