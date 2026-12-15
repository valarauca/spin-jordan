/-
Copyright (c) 2026 Spin-Jordan Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ForMathlib.RingTheory.GradedAlgebra.SignedComul
import Mathlib.LinearAlgebra.PiTensorProduct.DirectSum
import Mathlib.RingTheory.TensorProduct.Finite

/-!
# Arbitrary-Arity Graded Tensor Splitting and Base-Collapse Equivalences

Over an arbitrary `[CommSemiring R]`, `[Fintype ι]`, and `[AddCommMonoid κ] [DecidableEq κ]`:
* `GradedAlgebra.finite_of_eq_pow_one`: finite generation of all degrees of a degree-`1`-generated
  graded algebra from finite generation in degrees `0` and `1`.
* `GradedAlgebra.finite_sum_eq`: finiteness of compositions `{ d : ι → ℕ // ∑ i, d i = m }`.
* `GradedAlgebra.gradedPiTensorEquiv`, `coe_gradedPiTensorEquiv_symm_lof_tprod`, and
  `gradedPiTensorEquiv_naturality`: degree-`m` direct-sum decomposition of a finite tensor product
  of graded modules.
* `GradedAlgebra.GradedPiSplitting`: bundled multiplicative graded finite-product splitting with
  `homogeneousEquiv`, `coe_homogeneousEquiv_symm_lof_tprod`, and `homogeneousEquiv_naturality`.
* `PiTensorProduct.equivAtOfEquivBase`, `equivAtOfEquivBase_symm_apply`, and
  `equivAtOfEquivBase_naturality`: collapses `⨂[R] i, G i` to `G i₀` when `G i ≃ₗ[R] R` for
  `i ≠ i₀`.
-/

open scoped DirectSum TensorProduct

namespace GradedAlgebra

/-- If `𝒜` is generated in degree `1` (`∀ k, 𝒜 k = 𝒜 1 ^ k`) and `𝒜 0`, `𝒜 1` are finite
`R`-modules, then every homogeneous piece `𝒜 n` is a finite `R`-module. -/
theorem finite_of_eq_pow_one {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    (𝒜 : ℕ → Submodule R A) [SetLike.GradedMul 𝒜] (hgen : ∀ k, 𝒜 k = 𝒜 1 ^ k)
    [Module.Finite R (𝒜 0)] [Module.Finite R (𝒜 1)] (n : ℕ) : Module.Finite R (𝒜 n) := by
  induction n with
  | zero => infer_instance
  | succ k ih =>
    exact Module.Finite.of_surjective (mulDeg 𝒜 k 1)
      (mulDeg_surjective_of_eq_pow_one 𝒜 hgen k 1)

/-- Finiteness of `ℕ`-valued compositions on a finite index set with fixed sum `m`. -/
theorem finite_sum_eq (ι : Type*) [Fintype ι] (m : ℕ) :
    Finite { d : ι → ℕ // ∑ i, d i = m } := by
  refine Finite.of_injective
    (fun d : { d : ι → ℕ // ∑ i, d i = m } =>
      fun i : ι => (⟨d.1 i, Nat.lt_succ_of_le <|
        le_trans (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)) d.2.le⟩ :
        Fin (m + 1)))
    fun d₁ d₂ h => Subtype.ext <| funext fun i => congrArg Fin.val (congrFun h i)

/-- If a `ℕ`-valued family sums to `m` and takes value `m` at `i₀`, it equals `Pi.single i₀ m`. -/
theorem _root_.Pi.eq_single_of_sum_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {d : ι → ℕ} {m : ℕ} {i₀ : ι} (hsum : ∑ i, d i = m) (hi₀ : d i₀ = m) :
    d = Pi.single i₀ m := funext fun j => by
  by_cases hji : j = i₀
  · subst hji
    simpa using hi₀
  · have hle : d i₀ + d j ≤ ∑ i, d i := by
      rw [← Finset.sum_pair (Ne.symm hji)]
      exact Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
    simp [hji, show d j = 0 by omega]

section GradedPiTensorEquiv

variable {ι κ R P : Type*} [Fintype ι] [AddCommMonoid κ] [DecidableEq κ] [CommSemiring R]
  {M : ι → Type*} [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)]
  [AddCommMonoid P] [Module R P]
  (ℳ : ∀ i, κ → Submodule R (M i)) (𝒬 : κ → Submodule R P)
  [∀ i, DirectSum.Decomposition (ℳ i)] [DirectSum.Decomposition 𝒬]
  (e : P ≃ₗ[R] ⨂[R] i, M i)
  (hinv : ∀ (d : ι → κ) (x : ∀ i, ℳ i (d i)),
    e.symm (PiTensorProduct.tprod R fun i => (x i : M i)) ∈ 𝒬 (∑ i, d i))

/-- Degree-`m` direct-sum splitting induced by a linear equivalence `e : P ≃ₗ[R] ⨂[R] i, M i`
whose inverse maps `⨂ i, ℳ i (d i)` into `𝒬 (∑ i, d i)`. -/
noncomputable def gradedPiTensorEquiv (m : κ) :
    𝒬 m ≃ₗ[R] ⨁ d : { d : ι → κ // ∑ i, d i = m }, ⨂[R] i, ℳ i (d.1 i) := by
  classical
  let E : (⨁ d : ι → κ, ⨂[R] i, ℳ i (d i)) ≃ₗ[R] ⨂[R] i, M i :=
    PiTensorProduct.ofDirectSumEquiv.symm.trans
      (PiTensorProduct.congr fun i => (DirectSum.decomposeLinearEquiv (ℳ i)).symm)
  let Θ : (⨂[R] i, M i) ≃ₗ[R] ⨁ d : ι → κ, ⨂[R] i, ℳ i (d i) := E.symm
  have hΘ_symm : ∀ (d : ι → κ) (x : ∀ i, ℳ i (d i)),
      Θ.symm (DirectSum.lof R (ι → κ) (fun d => ⨂[R] i, ℳ i (d i)) d (PiTensorProduct.tprod R x)) =
        PiTensorProduct.tprod R fun i => (x i : M i) := fun d x => by
    simp only [Θ, LinearEquiv.symm_symm, E, LinearEquiv.trans_apply,
      PiTensorProduct.ofDirectSumEquiv_symm_lof_tprod, PiTensorProduct.congr_tprod]
    exact congrArg (PiTensorProduct.tprod R) (funext fun i =>
      DirectSum.decomposeLinearEquiv_symm_lof (ℳ i) (d i) (x i))
  have hΘ_tprod : ∀ (d : ι → κ) (x : ∀ i, ℳ i (d i)),
      Θ (PiTensorProduct.tprod R fun i => (x i : M i)) =
        DirectSum.lof R (ι → κ) (fun d => ⨂[R] i, ℳ i (d i)) d (PiTensorProduct.tprod R x) :=
    fun d x => by rw [← hΘ_symm d x, Θ.apply_symm_apply]
  let projSum : (⨁ d : ι → κ, ⨂[R] i, ℳ i (d i)) →ₗ[R]
      ⨁ d : { d : ι → κ // ∑ i, d i = m }, ⨂[R] i, ℳ i (d.1 i) :=
    DirectSum.toModule R (ι → κ) _ fun d =>
      if h : ∑ i, d i = m then
        DirectSum.lof R { d : ι → κ // ∑ i, d i = m } (fun d => ⨂[R] i, ℳ i (d.1 i)) ⟨d, h⟩
      else 0
  let fwdAux := projSum ∘ₗ Θ.toLinearMap
  let bwd : (⨁ d : { d : ι → κ // ∑ i, d i = m }, ⨂[R] i, ℳ i (d.1 i)) →ₗ[R] 𝒬 m :=
    DirectSum.toModule R _ (𝒬 m) fun d =>
      (e.symm.toLinearMap ∘ₗ PiTensorProduct.map fun i => (ℳ i (d.1 i)).subtype).codRestrict
        (𝒬 m) fun z => PiTensorProduct.induction_on z
          (fun r x => by
            simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, map_smul,
              PiTensorProduct.map_tprod, Submodule.coe_subtype]
            have hmem := hinv d.1 x
            rw [d.2] at hmem
            exact Submodule.smul_mem _ r hmem)
          (fun _ _ ha hb => by rw [map_add]; exact add_mem ha hb)
  refine LinearEquiv.ofLinearMap (fwdAux ∘ₗ e.toLinearMap ∘ₗ (𝒬 m).subtype) bwd ?_ ?_
  · refine DirectSum.linearMap_ext R fun d => PiTensorProduct.ext <| MultilinearMap.ext fun x => ?_
    simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, LinearMap.id_apply,
      fwdAux, bwd, DirectSum.toModule_lof, LinearMap.codRestrict_apply, LinearEquiv.coe_toLinearMap,
      Submodule.coe_subtype, PiTensorProduct.map_tprod, e.apply_symm_apply, hΘ_tprod, projSum,
      d.2, ↓reduceDIte]
  · have hprojEq : (projSub 𝒬 m ∘ₗ e.symm.toLinearMap) ∘ₗ Θ.symm.toLinearMap =
        (bwd ∘ₗ fwdAux) ∘ₗ Θ.symm.toLinearMap := by
      refine DirectSum.linearMap_ext R fun d => PiTensorProduct.ext <|
        MultilinearMap.ext fun x => ?_
      simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply,
        LinearEquiv.coe_toLinearMap, fwdAux, Θ.apply_symm_apply, projSum, DirectSum.toModule_lof]
      rw [hΘ_symm]
      by_cases hsum : ∑ i, d i = m
      · simp only [hsum, ↓reduceDIte, bwd, DirectSum.toModule_lof]
        exact Subtype.ext (by
          rw [projSub_of_mem 𝒬 (hsum ▸ hinv d x)]
          simp)
      · rw [projSub_of_mem_ne 𝒬 (hinv d x) hsum, dite_eq_right hsum, LinearMap.zero_apply,
          map_zero]
    refine LinearMap.ext fun c => ?_
    have hc := LinearMap.congr_fun hprojEq (Θ (e c.1))
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, Θ.symm_apply_apply,
      e.symm_apply_apply, projSub_of_mem 𝒬 c.2] at hc
    exact hc.symm

@[simp]
theorem coe_gradedPiTensorEquiv_symm_lof_tprod (m : κ)
    (d : { d : ι → κ // ∑ i, d i = m }) (x : ∀ i, ℳ i (d.1 i)) :
    ((gradedPiTensorEquiv ℳ 𝒬 e hinv m).symm
      (DirectSum.lof R _ _ d (PiTensorProduct.tprod R x)) : P) =
      e.symm (PiTensorProduct.tprod R fun i => (x i : M i)) := by
  classical
  simp [gradedPiTensorEquiv]

/-- Naturality of `gradedPiTensorEquiv` with respect to degree-preserving linear maps. -/
theorem gradedPiTensorEquiv_naturality {P' : Type*} [AddCommMonoid P'] [Module R P']
    {M' : ι → Type*} [∀ i, AddCommMonoid (M' i)] [∀ i, Module R (M' i)]
    {ℳ' : ∀ i, κ → Submodule R (M' i)} {𝒬' : κ → Submodule R P'}
    [∀ i, DirectSum.Decomposition (ℳ' i)] [DirectSum.Decomposition 𝒬']
    {e' : P' ≃ₗ[R] ⨂[R] i, M' i}
    {hinv' : ∀ (d : ι → κ) (x : ∀ i, ℳ' i (d i)),
      e'.symm (PiTensorProduct.tprod R fun i => (x i : M' i)) ∈ 𝒬' (∑ i, d i)}
    {F : ∀ i, M i →ₗ[R] M' i} {H : P →ₗ[R] P'}
    {hF : ∀ i d, ∀ x ∈ ℳ i d, F i x ∈ ℳ' i d} {hH : ∀ d, ∀ c ∈ 𝒬 d, H c ∈ 𝒬' d}
    (he : e'.toLinearMap ∘ₗ H = PiTensorProduct.map F ∘ₗ e.toLinearMap) (m : κ) :
    (gradedPiTensorEquiv ℳ' 𝒬' e' hinv' m).toLinearMap ∘ₗ mapDeg 𝒬 𝒬' H hH m =
      DirectSum.lmap (fun d : { d : ι → κ // ∑ i, d i = m } =>
        PiTensorProduct.map fun i => mapDeg (ℳ i) (ℳ' i) (F i) (hF i) (d.1 i)) ∘ₗ
        (gradedPiTensorEquiv ℳ 𝒬 e hinv m).toLinearMap := by
  classical
  refine LinearMap.ext fun c => ?_
  obtain ⟨z, rfl⟩ := (gradedPiTensorEquiv ℳ 𝒬 e hinv m).symm.surjective c
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply]
  refine DirectSum.induction_on z (by simp) (fun d t => ?_)
    (fun _ _ ha hb => by simp only [map_add, ha, hb])
  refine PiTensorProduct.induction_on t (fun r x => ?_)
    (fun _ _ ha hb => by simp only [map_add, ha, hb])
  rw [← DirectSum.lof_eq_of R, map_smul, map_smul, map_smul, map_smul, map_smul]
  refine congrArg (r • ·) ((gradedPiTensorEquiv ℳ' 𝒬' e' hinv' m).symm.injective (Subtype.ext ?_))
  rw [LinearEquiv.symm_apply_apply, DirectSum.lmap_lof, PiTensorProduct.map_tprod,
    coe_mapDeg_apply, coe_gradedPiTensorEquiv_symm_lof_tprod,
    coe_gradedPiTensorEquiv_symm_lof_tprod]
  apply e'.injective
  rw [e'.apply_symm_apply]
  have hHe := LinearMap.congr_fun he (e.symm (PiTensorProduct.tprod R fun i => (x i : M i)))
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, e.apply_symm_apply,
    PiTensorProduct.map_tprod] at hHe
  exact hHe

end GradedPiTensorEquiv

section GradedPiSplitting

variable {ι κ R C : Type*} [Fintype ι] [AddCommMonoid κ] [DecidableEq κ] [CommSemiring R]
  {A : ι → Type*} [∀ i, Semiring (A i)] [∀ i, Algebra R (A i)]
  [CommSemiring C] [Algebra R C]

/-- Bundled multiplicative graded finite-product splitting `C ≃ₗ[R] ⨂[R] i, A i`. -/
structure GradedPiSplitting (𝒜 : ∀ i, κ → Submodule R (A i)) (𝒞 : κ → Submodule R C)
    [∀ i, DirectSum.Decomposition (𝒜 i)] [GradedAlgebra 𝒞] where
  equiv : C ≃ₗ[R] ⨂[R] i, A i
  single : ∀ i, A i →ₐ[R] C
  symm_tprod : ∀ x : ∀ i, A i, equiv.symm (PiTensorProduct.tprod R x) = ∏ i, single i (x i)
  single_preserves : ∀ i, PreservesGrading (𝒜 i) 𝒞 (single i)

section GradedPiSplittingOps

variable {𝒜 : ∀ i, κ → Submodule R (A i)} {𝒞 : κ → Submodule R C}
  [∀ i, DirectSum.Decomposition (𝒜 i)] [GradedAlgebra 𝒞]

theorem GradedPiSplitting.symm_tprod_mem (S : GradedPiSplitting 𝒜 𝒞)
    (d : ι → κ) (x : ∀ i, 𝒜 i (d i)) :
    S.equiv.symm (PiTensorProduct.tprod R fun i => (x i : A i)) ∈ 𝒞 (∑ i, d i) := by
  rw [S.symm_tprod]
  induction (Finset.univ : Finset ι) using Finset.cons_induction with
  | empty => simpa using SetLike.one_mem_graded 𝒞
  | cons i s hi ih =>
    rw [Finset.prod_cons, Finset.sum_cons]
    exact SetLike.mul_mem_graded (S.single_preserves i (d i) (x i).1 (x i).2) ih

/-- Degree-`m` homogeneous direct-sum splitting induced by a `GradedPiSplitting`. -/
noncomputable def GradedPiSplitting.homogeneousEquiv (S : GradedPiSplitting 𝒜 𝒞) (m : κ) :
    𝒞 m ≃ₗ[R] ⨁ d : { d : ι → κ // ∑ i, d i = m }, ⨂[R] i, 𝒜 i (d.1 i) :=
  gradedPiTensorEquiv 𝒜 𝒞 S.equiv S.symm_tprod_mem m

@[simp]
theorem GradedPiSplitting.coe_homogeneousEquiv_symm_lof_tprod (S : GradedPiSplitting 𝒜 𝒞) (m : κ)
    (d : { d : ι → κ // ∑ i, d i = m }) (x : ∀ i, 𝒜 i (d.1 i)) :
    ((S.homogeneousEquiv m).symm
      (DirectSum.lof R _ _ d (PiTensorProduct.tprod R x)) : C) =
      ∏ i, S.single i (x i).1 :=
  (coe_gradedPiTensorEquiv_symm_lof_tprod 𝒜 𝒞 S.equiv S.symm_tprod_mem m d x).trans
    (S.symm_tprod _)

/-- Naturality of `GradedPiSplitting.homogeneousEquiv`. -/
theorem GradedPiSplitting.homogeneousEquiv_naturality {C' : Type*} [CommSemiring C'] [Algebra R C']
    {A' : ι → Type*} [∀ i, Semiring (A' i)] [∀ i, Algebra R (A' i)]
    {𝒜' : ∀ i, κ → Submodule R (A' i)} {𝒞' : κ → Submodule R C'}
    [∀ i, DirectSum.Decomposition (𝒜' i)] [GradedAlgebra 𝒞']
    (S : GradedPiSplitting 𝒜 𝒞) (S' : GradedPiSplitting 𝒜' 𝒞')
    {F : ∀ i, A i →ₐ[R] A' i} {H : C →ₐ[R] C'}
    {hF : ∀ i, PreservesGrading (𝒜 i) (𝒜' i) (F i)} {hH : PreservesGrading 𝒞 𝒞' H}
    (hsingle : ∀ i, H.comp (S.single i) = (S'.single i).comp (F i)) (m : κ) :
    (S'.homogeneousEquiv m).toLinearMap ∘ₗ mapDeg 𝒞 𝒞' H.toLinearMap hH m =
      DirectSum.lmap (fun d : { d : ι → κ // ∑ i, d i = m } =>
        PiTensorProduct.map fun i => mapDeg (𝒜 i) (𝒜' i) (F i).toLinearMap (hF i) (d.1 i)) ∘ₗ
        (S.homogeneousEquiv m).toLinearMap := by
  refine gradedPiTensorEquiv_naturality 𝒜 𝒞 S.equiv S.symm_tprod_mem
    (F := fun i => (F i).toLinearMap) (H := H.toLinearMap) (hF := hF) (hH := hH) ?_ m
  refine LinearMap.ext fun c => ?_
  obtain ⟨z, rfl⟩ := S.equiv.symm.surjective c
  refine PiTensorProduct.induction_on z (fun r x => ?_)
    (fun _ _ ha hb => by simp only [map_add, ha, hb])
  apply S'.equiv.symm.injective
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, AlgHom.toLinearMap_apply, map_smul,
    S.equiv.apply_symm_apply, PiTensorProduct.map_tprod, S'.equiv.symm_apply_apply]
  rw [S.symm_tprod, S'.symm_tprod, map_prod]
  exact congrArg (r • ·) (Finset.prod_congr rfl fun i _ => AlgHom.congr_fun (hsingle i) (x i))

end GradedPiSplittingOps

end GradedPiSplitting

end GradedAlgebra

namespace PiTensorProduct

section EquivAtOfEquivBase

variable {R ι : Type*} [CommSemiring R] [Fintype ι] [hdec : DecidableEq ι]
  {G : ι → Type*} [∀ i, AddCommMonoid (G i)] [∀ i, Module R (G i)]

/-- Collapse `⨂[R] i, G i` to `G i₀` whenever every other factor `G i` (`i ≠ i₀`) is identified
with the base ring `R`. -/
noncomputable def equivAtOfEquivBase (i₀ : ι) (e0 : ∀ i, i ≠ i₀ → G i ≃ₗ[R] R) :
    (⨂[R] i : ι, G i) ≃ₗ[R] G i₀ := by
  let coeff : ∀ i, G i → R := fun i y => if h : i = i₀ then 1 else e0 i h y
  have hprod_eq (x : ∀ j, G j) (y : G i₀) :
      ∏ j ∈ Finset.univ.erase i₀, coeff j (Function.update x i₀ y j) =
        ∏ j ∈ Finset.univ.erase i₀, coeff j (x j) :=
    Finset.prod_congr rfl fun j hj => by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  have hprod_ne (x : ∀ j, G j) {i : ι} (hi : i ≠ i₀) (y : G i) :
      ∏ j ∈ Finset.univ.erase i₀, coeff j (Function.update x i y j) =
        e0 i hi y * ∏ j ∈ (Finset.univ.erase i₀).erase i, coeff j (x j) := by
    have himem : i ∈ Finset.univ.erase i₀ := Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩
    rw [← Finset.mul_prod_erase _ _ himem, Function.update_self]
    simp only [coeff, hi, ↓reduceDIte]
    exact congrArg (e0 i hi y * ·) (Finset.prod_congr rfl fun j hj => by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)])
  let fwdM : MultilinearMap R G (G i₀) :=
    { toFun := fun x => (∏ i ∈ Finset.univ.erase i₀, coeff i (x i)) • x i₀
      map_update_add' := by
        intro dec x i a b
        obtain rfl : dec = hdec := Subsingleton.elim _ _
        by_cases hi : i = i₀
        · subst hi
          rw [hprod_eq, hprod_eq, hprod_eq, Function.update_self, Function.update_self,
            Function.update_self, smul_add]
        · rw [hprod_ne x hi, hprod_ne x hi, hprod_ne x hi,
            Function.update_of_ne (Ne.symm hi), Function.update_of_ne (Ne.symm hi),
            Function.update_of_ne (Ne.symm hi), map_add, add_mul, add_smul]
      map_update_smul' := by
        intro dec x i r a
        obtain rfl : dec = hdec := Subsingleton.elim _ _
        by_cases hi : i = i₀
        · subst hi
          rw [hprod_eq, hprod_eq, Function.update_self, Function.update_self, smul_comm]
        · rw [hprod_ne x hi, hprod_ne x hi, Function.update_of_ne (Ne.symm hi),
            Function.update_of_ne (Ne.symm hi), map_smul, smul_eq_mul, mul_assoc, mul_smul] }
  let base : ∀ i, G i := fun i => if h : i = i₀ then 0 else (e0 i h).symm 1
  let bwd : G i₀ →ₗ[R] ⨂[R] i : ι, G i :=
    { toFun := fun y => PiTensorProduct.tprod R (Function.update base i₀ y)
      map_add' := fun a b => (PiTensorProduct.tprod R).map_update_add base i₀ a b
      map_smul' := fun r a => (PiTensorProduct.tprod R).map_update_smul base i₀ r a }
  refine LinearEquiv.ofLinearMap (PiTensorProduct.lift fwdM) bwd ?_ ?_
  · refine LinearMap.ext fun y => ?_
    simp only [LinearMap.comp_apply, LinearMap.id_apply, bwd, LinearMap.coe_mk, AddHom.coe_mk,
      PiTensorProduct.lift.tprod, fwdM, MultilinearMap.coe_mk, Function.update_self]
    have h1 : ∏ i ∈ Finset.univ.erase i₀, coeff i (Function.update base i₀ y i) = 1 :=
      Finset.prod_eq_one fun i hi => by
        have hne : i ≠ i₀ := Finset.ne_of_mem_erase hi
        simp [coeff, base, hne]
    rw [h1, one_smul]
  · refine PiTensorProduct.ext <| MultilinearMap.ext fun x => ?_
    simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, LinearMap.id_apply,
      PiTensorProduct.lift.tprod, fwdM, MultilinearMap.coe_mk, bwd, LinearMap.coe_mk, AddHom.coe_mk]
    have hprod : ∏ i ∈ Finset.univ.erase i₀, coeff i (x i) = ∏ i : ι, coeff i (x i) := by
      rw [← Finset.mul_prod_erase Finset.univ (fun i => coeff i (x i)) (Finset.mem_univ i₀)]
      simp [coeff]
    rw [hprod, (PiTensorProduct.tprod R).map_update_smul, ← (PiTensorProduct.tprod R).map_smul_univ]
    refine congrArg (PiTensorProduct.tprod R) (funext fun i => ?_)
    by_cases hi : i = i₀
    · subst hi
      simp [coeff]
    · simp only [coeff, hi, ↓reduceDIte, Function.update_of_ne hi, base]
      rw [← map_smul, smul_eq_mul, mul_one, LinearEquiv.symm_apply_apply]

@[simp]
theorem equivAtOfEquivBase_symm_apply (i₀ : ι) (e0 : ∀ i, i ≠ i₀ → G i ≃ₗ[R] R) (y : G i₀) :
    (equivAtOfEquivBase i₀ e0).symm y =
      PiTensorProduct.tprod R (fun i => if h : i = i₀ then h ▸ y else (e0 i h).symm 1) := by
  change PiTensorProduct.tprod R _ = _
  refine congrArg (PiTensorProduct.tprod R) (funext fun i => ?_)
  by_cases hi : i = i₀
  · subst hi; simp
  · simp [hi]

/-- Naturality of `equivAtOfEquivBase` under factorwise maps preserving the base identifications. -/
theorem equivAtOfEquivBase_naturality {G' : ι → Type*} [∀ i, AddCommMonoid (G' i)]
    [∀ i, Module R (G' i)] (i₀ : ι) (e0 : ∀ i, i ≠ i₀ → G i ≃ₗ[R] R)
    (e0' : ∀ i, i ≠ i₀ → G' i ≃ₗ[R] R) (f : ∀ i, G i →ₗ[R] G' i)
    (hf0 : ∀ i (h : i ≠ i₀), (e0' i h).toLinearMap ∘ₗ f i = (e0 i h).toLinearMap) :
    (equivAtOfEquivBase i₀ e0').toLinearMap ∘ₗ PiTensorProduct.map f =
      f i₀ ∘ₗ (equivAtOfEquivBase i₀ e0).toLinearMap := by
  refine PiTensorProduct.ext <| MultilinearMap.ext fun x => ?_
  simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    PiTensorProduct.map_tprod, equivAtOfEquivBase, LinearEquiv.coe_ofLinearMap,
    PiTensorProduct.lift.tprod, MultilinearMap.coe_mk, map_smul]
  refine congrArg (· • f i₀ (x i₀)) (Finset.prod_congr rfl fun i hi => ?_)
  have hne : i ≠ i₀ := Finset.ne_of_mem_erase hi
  simp only [hne, ↓reduceDIte]
  exact LinearMap.congr_fun (hf0 i hne) (x i)

end EquivAtOfEquivBase

end PiTensorProduct

namespace DirectSum

section EquivPiOfSubsingleton

variable {R ι α : Type*} [Semiring R] [Fintype ι] [DecidableEq α]
  {G : α → Type*} [∀ d, AddCommMonoid (G d)] [∀ d, Module R (G d)]
  (f : ι → α) (hf : Function.Injective f)
  (hsub : ∀ d, (∀ i, d ≠ f i) → Subsingleton (G d))
include hf hsub

/-- When every summand outside the image of an injection `f : ι → α` is subsingleton (for
`[Fintype ι]`), `⨁ d : α, G d` is linearly equivalent to `∀ i : ι, G (f i)`. -/
noncomputable def equivPiOfSubsingleton : (⨁ d : α, G d) ≃ₗ[R] ∀ i : ι, G (f i) :=
  have heval : ∀ (g : ∀ i, G (f i)) (i : ι),
      (∑ j : ι, DirectSum.lof R α G (f j) (g j)) (f i) = g i := fun g i => by
    rw [DFinsupp.finsetSum_apply, Finset.sum_eq_single i]
    · simp [DirectSum.lof_eq_of]
    · intro j _ hne
      rw [DirectSum.lof_eq_of]
      exact DirectSum.of_eq_of_ne (β := G) (f j) (f i) (g j) (fun heq => hne (hf heq.symm))
    · exact fun hn => absurd (Finset.mem_univ _) hn
  { toFun := fun y i => y (f i)
    invFun := fun g => ∑ i : ι, DirectSum.lof R α G (f i) (g i)
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl
    left_inv := fun y => DFinsupp.ext fun d => by
      by_cases h : ∃ i, d = f i
      · obtain ⟨i, rfl⟩ := h
        exact heval (fun j => y (f j)) i
      · push Not at h
        have := hsub d h
        exact Subsingleton.elim _ _
    right_inv := fun g => funext (heval g) }

/-- Naturality of `DirectSum.equivPiOfSubsingleton` with respect to fiberwise linear maps. -/
theorem equivPiOfSubsingleton_naturality
    {H : α → Type*} [∀ d, AddCommMonoid (H d)] [∀ d, Module R (H d)]
    (hsubH : ∀ d, (∀ i, d ≠ f i) → Subsingleton (H d)) (φ : ∀ d, G d →ₗ[R] H d) :
    (equivPiOfSubsingleton (R := R) f hf hsubH).toLinearMap ∘ₗ DirectSum.lmap φ =
      LinearMap.piMap (fun i => φ (f i)) ∘ₗ
        (equivPiOfSubsingleton (R := R) f hf hsub).toLinearMap :=
  LinearMap.ext fun _ => funext fun _ => rfl

@[simp]
theorem equivPiOfSubsingleton_symm_single [DecidableEq ι] (i : ι) (x : G (f i)) :
    (equivPiOfSubsingleton (R := R) f hf hsub).symm (Pi.single i x) =
      DirectSum.lof R α G (f i) x := by
  change ∑ j : ι, DirectSum.lof R α G (f j) (Pi.single (M := fun k => G (f k)) i x j) = _
  rw [Finset.sum_eq_single i]
  · rw [Pi.single_eq_same]
  · intro j _ hne
    rw [Pi.single_eq_of_ne hne, map_zero]
  · exact fun hn => absurd (Finset.mem_univ _) hn

section EquivBasis

variable {M W : Type*} [AddCommMonoid M] [Module R M] [AddCommMonoid W] [Module R W]
  (eBot : M ≃ₗ[R] ⨁ d : α, G d) (e : ∀ i, G (f i) ≃ₗ[R] R) (pb : Module.Basis ι R W)

/-- Composes a direct-sum splitting `eBot : M ≃ₗ[R] ⨁ d, G d` (whose non-image summands are
subsingleton) with factorwise base equivalences `e i : G (f i) ≃ₗ[R] R` and a target basis
`pb : Module.Basis ι R W` to obtain `M ≃ₗ[R] W`. -/
noncomputable def equivBasisOfSubsingleton : M ≃ₗ[R] W :=
  ((eBot.trans (equivPiOfSubsingleton (R := R) f hf hsub)).trans
    (LinearEquiv.piCongrRight e)).trans pb.equivFun.symm

theorem equivBasisOfSubsingleton_symm_basis_eq {y : M} {i : ι}
    (hy : eBot y = DirectSum.lof R α G (f i) ((e i).symm 1)) :
    (equivBasisOfSubsingleton (R := R) f hf hsub eBot e pb).symm (pb i) = y := by
  classical
  apply eBot.injective
  rw [hy]
  simp only [equivBasisOfSubsingleton, LinearEquiv.trans_symm, LinearEquiv.symm_symm,
    LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply, LinearEquiv.piCongrRight_symm]
  have hpi : (LinearEquiv.piCongrRight fun k => (e k).symm) (pb.equivFun (pb i)) =
      Pi.single i ((e i).symm 1) :=
    funext fun k => by
      change (e k).symm (pb.equivFun (pb i) k) = _
      rw [Module.Basis.equivFun_self]
      by_cases hk : k = i
      · subst hk
        simp
      · simp [hk, Ne.symm hk]
  rw [hpi, equivPiOfSubsingleton_symm_single]

end EquivBasis

end EquivPiOfSubsingleton

/-- The pure composition `Pi.single i n` in `{ d : ι → ℕ // ∑ k, d k = n }`. -/
def _root_.Pi.singleComp {ι : Type*} [Fintype ι] [DecidableEq ι] (n : ℕ) (i : ι) :
    { d : ι → ℕ // ∑ k, d k = n } :=
  ⟨Pi.single (M := fun _ => ℕ) i n, by simp⟩

theorem _root_.Pi.singleComp_injective {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}
    (hn : n ≠ 0) : Function.Injective (Pi.singleComp (ι := ι) n) := fun i₁ i₂ heq => by
  have hval := congrFun (congrArg Subtype.val heq) i₁
  dsimp only [Pi.singleComp] at hval
  by_contra hne
  rw [Pi.single_eq_same, Pi.single_eq_of_ne hne] at hval
  exact hn hval

/-- Dichotomy for compositions summing to `n`: either pure (`d = Pi.singleComp n i₀`) or strictly
below `n` in every coordinate. -/
theorem _root_.Pi.eq_singleComp_or_lt {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}
    (d : { d : ι → ℕ // ∑ i, d i = n }) :
    (∃ i₀, d = Pi.singleComp n i₀) ∨ ∀ i, d.1 i < n := by
  by_cases hpure : ∃ i₀, d = Pi.singleComp n i₀
  · exact Or.inl hpure
  · refine Or.inr fun i => lt_of_le_of_ne
      (le_trans (Finset.single_le_sum (f := d.1) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
        d.2.le) fun heq => hpure ⟨i, Subtype.ext (Pi.eq_single_of_sum_eq d.2 heq)⟩

/-- Pigeonhole principle for compositions: if `∑ i, d i = n > card ι * t`, then some coordinate
exceeds `t`. -/
theorem _root_.Pi.exists_gt_of_sum_gt_mul {ι : Type*} [Fintype ι] {n t : ℕ} {d : ι → ℕ}
    (hsum : ∑ i, d i = n) (hgt : Fintype.card ι * t < n) : ∃ i₀, t < d i₀ := by
  by_contra hle
  push Not at hle
  have h1 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hle i
  rw [hsum, Finset.sum_const, Finset.card_univ, smul_eq_mul] at h1
  omega

theorem lmap_sub_one {R α : Type*} [Ring R] {G : α → Type*}
    [∀ d, AddCommGroup (G d)] [∀ d, Module R (G d)] (f : ∀ d, Module.End R (G d)) :
    DirectSum.lmap (fun d => f d - 1) = DirectSum.lmap f - 1 := by
  classical
  exact DirectSum.linearMap_ext R fun d => LinearMap.ext fun x => by simp

end DirectSum
