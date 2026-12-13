/-
Copyright (c) 2026 Spin-Jordan Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ForMathlib.LinearAlgebra.End.EndTensor
import ForMathlib.LinearAlgebra.ExteriorAlgebra.WedgeDuality
import ForMathlib.RepresentationTheory.SL2.ExteriorWeightBound
import ForMathlib.RepresentationTheory.SL2.WeightGradedLayer

/-!
# Top Two Weight Spaces of `exteriorF R (Trivial V ⊗ L(1)) n` under a Volume Form

Over an arbitrary `[CommRing R]`, finite free module `V`, and volume form
`ω : ↥(⋀[R]^(n - 1) V) ≃ₗ[R] R`:
* `DistSl2.ExteriorAlgebra.exteriorF_weightSpaceTopEquiv` (+ `_natural` for all `g : End R V`):
  `weightSpace R (exteriorF R (Trivial V ⊗ L(1)) n) n ≃ₗ[R] V`.
* `DistSl2.ExteriorAlgebra.exteriorF_weightSpaceSubTwoEquivKerTrId` (+ `_natural` for all
  `g : V ≃ₗ[R] V` with `(n : R) = 0`): `weightSpace R (exteriorF ...) (n - 2) ≃ₗ[R] ker trId`.
* `DistSl2.ExteriorAlgebra.exteriorF_E_F_top_eq`: single-step operators `E_topSubTwo` and `F_top`
  match `endTensorEv|_kerTrId` and `endTensorSymId` identically.
-/

open LinearMap Module Module.End
open DistSl2 (Trivial StandardModule weightSpace weightSpaceCongr stdOneInl stdOneInr)
open ExteriorAlgebra (exteriorF exteriorFMap wedgeRight codiff wedgeDualEndEquiv)
open scoped TensorProduct

namespace DistSl2.ExteriorAlgebra

section ExteriorSubOne

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
  [Module.Free R V] [Module.Finite R V] {n : ℕ}

local notation "W₂" => Trivial V ⊗[R] StandardModule R 1

private theorem weightSpace_top_exteriorPower_eq_bot (hn : 2 ≤ n)
    (ω : ↥(⋀[R]^(n - 1) V) ≃ₗ[R] R) :
    weightSpace R ↥(⋀[R]^n W₂) (n : ℤ) = ⊥ := by
  have : Subsingleton ↥(⋀[R]^n V) := by
    rcases subsingleton_or_nontrivial R with _ | _
    · exact Module.subsingleton R _
    · have := exteriorPower.finrank_eq_of_equiv (by omega : 1 ≤ n - 1) ω
      exact exteriorPower.subsingleton_of_finrank_lt (by omega)
  have : Subsingleton ↥(weightSpace R ↥(⋀[R]^n W₂) (n : ℤ)) :=
    (DistSl2.exteriorPower.weightSpaceTopEquiv n).injective.subsingleton
  exact Submodule.eq_bot_of_subsingleton

private theorem trace_id_eq_neg_one (hn : 2 ≤ n) (hn0 : (n : R) = 0)
    (ω : ↥(⋀[R]^(n - 1) V) ≃ₗ[R] R) :
    LinearMap.trace R V LinearMap.id = -1 := by
  rcases subsingleton_or_nontrivial R with _ | _
  · exact Subsingleton.elim _ _
  · rw [LinearMap.trace_id, exteriorPower.finrank_eq_of_equiv (by omega : 1 ≤ n - 1) ω]
    exact eq_neg_of_add_eq_zero_left <| by
      rw [← Nat.cast_one (R := R), ← Nat.cast_add, Nat.sub_add_cancel (by omega : 1 ≤ n), hn0]

private theorem endTensor_ext_wedgeDual {N : Type*} [AddCommGroup N] [Module R N]
    (hn : 2 ≤ n) (ω : ↥(⋀[R]^(n - 1) V) ≃ₗ[R] R)
    {f g : Module.End R V ⊗[R] V →ₗ[R] N}
    (h : ∀ (α : ⋀[R]^(n - 1 - 1) V) (w v : V),
      f (wedgeDualEndEquiv (by omega : 1 ≤ n - 1) ω (α ⊗ₜ[R] w) ⊗ₜ[R] v) =
        g (wedgeDualEndEquiv (by omega : 1 ≤ n - 1) ω (α ⊗ₜ[R] w) ⊗ₜ[R] v)) : f = g := by
  refine TensorProduct.ext' fun A v => ?_
  obtain ⟨t, rfl⟩ := (wedgeDualEndEquiv (by omega : 1 ≤ n - 1) ω).surjective A
  exact TensorProduct.inductionOn t (fun α w => h α w v)
    (fun _ _ h₁ h₂ => by simp only [map_add, TensorProduct.add_tmul, h₁, h₂])

/-- Top weight space `weightSpace R (exteriorF R (Trivial V ⊗ L(1)) n) n ≃ₗ[R] V`. -/
noncomputable def exteriorF_weightSpaceTopEquiv (hn : 2 ≤ n) (ω : ↥(⋀[R]^(n - 1) V) ≃ₗ[R] R) :
    ↥(weightSpace R (exteriorF R W₂ n) (n : ℤ)) ≃ₗ[R] V := by
  have hAn := weightSpace_top_exteriorPower_eq_bot hn ω
  have hB₁ := DistSl2.exteriorPower.hasWeightBound (n := n - 1)
    (DistSl2.trivialTensorStd_hasWeightBound (R := R) (V := V) 1)
  exact (DistSl2.Submodule.weightSpace_homology_equiv_of_bot
      (DistSl2.exteriorPower.codiff_isHom n) (DistSl2.exteriorPower.wedgeRight_isHom n) hAn
      hAn).trans
    (((weightSpaceCongr (by omega : (n : ℤ) = ((n - 1 : ℕ) : ℤ) + (1 : ℕ))).trans
      (DistSl2.TensorProduct.topWeightSpaceEquiv (by simpa [mul_one] using hB₁)
        (DistSl2.trivialTensorStd_hasWeightBound (R := R) (V := V) 1))).trans
      ((TensorProduct.congr ((DistSl2.exteriorPower.weightSpaceTopEquiv (n - 1)).trans ω)
        (DistSl2.trivialTensorStdOne_topWeightEquiv R V)).trans (TensorProduct.lid R V)))

private theorem exteriorF_weightSpaceTopEquiv_symm_apply (hn : 2 ≤ n)
    (ω : ↥(⋀[R]^(n - 1) V) ≃ₗ[R] R) (v : V) :
    ∃ hker : exteriorPower.map (n - 1) (stdOneInl R V) (ω.symm 1) ⊗ₜ[R] stdOneInl R V v ∈
        LinearMap.ker (wedgeRight R W₂ n),
      ((exteriorF_weightSpaceTopEquiv hn ω).symm v : exteriorF R W₂ n) =
        Submodule.Quotient.mk ⟨_, hker⟩ := by
  have h1 := LinearMap.congr_fun (DistSl2.exteriorPower.weightSpaceTopEquiv_symm_coe (n - 1))
    (ω.symm 1)
  have heq : ((DistSl2.exteriorPower.weightSpaceTopEquiv (n - 1)).symm (ω.symm 1)).1 ⊗ₜ[R]
      ((DistSl2.trivialTensorStdOne_topWeightEquiv R V).symm v).1 =
      exteriorPower.map (n - 1) (stdOneInl R V) (ω.symm 1) ⊗ₜ[R] stdOneInl R V v :=
    congrArg₂ (· ⊗ₜ[R] ·) h1 (by simp [DistSl2.trivialTensorStdOne_topWeightEquiv, stdOneInl])
  have hmem := heq ▸ (show ((n - 1 : ℕ) : ℤ) + 1 = (n : ℤ) by omega) ▸
    DistSl2.TensorProduct.tmul_mem_weightSpace
      ((DistSl2.exteriorPower.weightSpaceTopEquiv (n - 1)).symm (ω.symm 1)).2
      ((DistSl2.trivialTensorStdOne_topWeightEquiv R V).symm v).2
  exact ⟨LinearMap.mem_ker.mpr <| (Submodule.mem_bot R).mp (weightSpace_top_exteriorPower_eq_bot
    hn ω ▸ (DistSl2.exteriorPower.wedgeRight_isHom n).mapsTo_weightSpace hmem),
    congrArg Submodule.Quotient.mk (Subtype.ext heq)⟩

/-- Naturality of `exteriorF_weightSpaceTopEquiv` for arbitrary `g : Module.End R V`. -/
theorem exteriorF_weightSpaceTopEquiv_natural (hn : 2 ≤ n) (ω : ↥(⋀[R]^(n - 1) V) ≃ₗ[R] R)
    (g : Module.End R V) :
    (exteriorF_weightSpaceTopEquiv hn ω).toLinearMap ∘ₗ
        (DistSl2.ExteriorAlgebra.exteriorFMap_isHom n
          (DistSl2.TensorProduct.map_isHom (Trivial.map_isHom g)
            (DistSl2.IsHom.id (M := StandardModule R 1)))).restrictWeight (n : ℤ) =
      (LinearMap.det g • g) ∘ₗ (exteriorF_weightSpaceTopEquiv hn ω).toLinearMap := by
  suffices h : ∀ v : V,
      exteriorFMap R (TensorProduct.map (Trivial.map R g)
          (LinearMap.id : Module.End R (StandardModule R 1))) n
        ((exteriorF_weightSpaceTopEquiv hn ω).symm v : exteriorF R W₂ n) =
      ((exteriorF_weightSpaceTopEquiv hn ω).symm ((LinearMap.det g • g) v) : exteriorF R W₂ n) from
    LinearMap.ext fun z => (exteriorF_weightSpaceTopEquiv hn ω).symm.injective <| Subtype.ext <| by
      simpa only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply,
        DistSl2.IsHom.restrictWeight_apply] using h (exteriorF_weightSpaceTopEquiv hn ω z)
  intro v
  refine (exteriorF_weightSpaceTopEquiv_symm_apply hn ω v).elim fun _ hv =>
    (exteriorF_weightSpaceTopEquiv_symm_apply hn ω (g v)).elim fun _ hv' => ?_
  refine ((congrArg _ hv).trans (Eq.trans ?_
    (congrArg (LinearMap.det g • ·) hv').symm)).trans
    (congrArg Subtype.val
      ((exteriorF_weightSpaceTopEquiv hn ω).symm.map_smul (LinearMap.det g) (g v))).symm
  have hstd : TensorProduct.map (Trivial.map R g) (LinearMap.id : Module.End R (StandardModule R 1))
      ∘ₗ stdOneInl R V = stdOneInl R V ∘ₗ g :=
    LinearMap.ext fun x => (congrArg _ (DistSl2.stdOneInl_eq_tmul x)).trans <|
      (TensorProduct.map_tmul _ _ _ _).trans (DistSl2.stdOneInl_eq_tmul (g x)).symm
  dsimp only [exteriorFMap, Submodule.subquotientMapOfKerRange]
  rw [Submodule.subquotientMap_mk, ← Submodule.Quotient.mk_smul]
  refine congrArg Submodule.Quotient.mk (Subtype.ext ?_)
  dsimp only [Submodule.coe_smul_of_tower]
  rw [TensorProduct.map_tmul, ← LinearMap.comp_apply, ← exteriorPower.map_comp, hstd,
    exteriorPower.map_comp, LinearMap.comp_apply,
    exteriorPower.map_eq_det_smul_of_equiv (by omega : 1 ≤ n - 1) ω g, LinearMap.smul_apply,
    LinearMap.id_apply, map_smul, ← LinearMap.comp_apply, hstd, LinearMap.comp_apply,
    TensorProduct.smul_tmul']

private noncomputable def subTwoBEquiv (hn : 3 ≤ n) (ω : ↥(⋀[R]^(n - 1) V) ≃ₗ[R] R) :
    ↥(weightSpace R (↥(⋀[R]^(n - 1) W₂) ⊗[R] W₂) ((n - 2 : ℕ) : ℤ)) ≃ₗ[R]
      (Module.End R V ⊗[R] V) × V :=
  (DistSl2.weightSpaceTensorTrivialStdOneEquiv ((n - 2 : ℕ) : ℤ)).trans
    (LinearEquiv.prodCongr
      (TensorProduct.congr
        ((weightSpaceCongr (by omega : ((n - 2 : ℕ) : ℤ) - 1 = (((n - 1) - 2 : ℕ) : ℤ))).trans
          ((DistSl2.exteriorPower.weightSpaceSubTwoEquiv (m := n - 1) (by omega)).trans
            (wedgeDualEndEquiv (by omega : 1 ≤ n - 1) ω))) (.refl R V))
      ((TensorProduct.congr
        ((weightSpaceCongr (by omega : ((n - 2 : ℕ) : ℤ) + 1 = ((n - 1 : ℕ) : ℤ))).trans
          ((DistSl2.exteriorPower.weightSpaceTopEquiv (n - 1)).trans ω))
        (.refl R V)).trans (TensorProduct.lid R V)))

private noncomputable def subTwoFstMap (hn : 3 ≤ n) (ω : ↥(⋀[R]^(n - 1) V) ≃ₗ[R] R) :
    Module.End R V ⊗[R] V →ₗ[R] ↥(⋀[R]^(n - 1) W₂) ⊗[R] W₂ :=
  TensorProduct.map
    (wedgeRight R W₂ (n - 1) ∘ₗ
      TensorProduct.map (exteriorPower.map (n - 1 - 1) (stdOneInl R V)) (stdOneInr R V) ∘ₗ
      (wedgeDualEndEquiv (by omega : 1 ≤ n - 1) ω).symm.toLinearMap) (stdOneInl R V)

private theorem subTwoBEquiv_symm_eq (hn : 3 ≤ n) (ω : ↥(⋀[R]^(n - 1) V) ≃ₗ[R] R)
    (z : Module.End R V ⊗[R] V) (u : V) :
    ((subTwoBEquiv hn ω).symm (z, u) : ↥(⋀[R]^(n - 1) W₂) ⊗[R] W₂) =
      subTwoFstMap hn ω z +
        exteriorPower.map (n - 1) (stdOneInl R V) (ω.symm 1) ⊗ₜ[R] stdOneInr R V u := by
  simp only [subTwoBEquiv, LinearEquiv.symm_trans_apply, LinearEquiv.prodCongr_symm,
    LinearEquiv.prodCongr_apply, DistSl2.weightSpaceTensorTrivialStdOneEquiv_symm_coe,
    TensorProduct.congr_symm, LinearEquiv.refl_symm]
  refine congrArg₂ (· + ·) ?_ ?_
  · exact LinearMap.congr_fun
      (endTensor_ext_wedgeDual (by omega) ω
        (f := TensorProduct.map (weightSpace R _ _).subtype (stdOneInl R V) ∘ₗ _)
        (g := subTwoFstMap hn ω) fun α w v => by
        simp only [LinearMap.comp_apply, TensorProduct.congr_tmul, LinearEquiv.refl_apply,
          TensorProduct.map_tmul, Submodule.coe_subtype, LinearEquiv.symm_trans_apply,
          LinearEquiv.symm_apply_apply, weightSpaceCongr, LinearEquiv.ofEq_symm,
          LinearEquiv.coe_ofEq_apply, subTwoFstMap, LinearEquiv.coe_toLinearMap]
        exact congrArg (· ⊗ₜ[R] stdOneInl R V v) <|
          LinearMap.congr_fun (DistSl2.exteriorPower.weightSpaceSubTwoEquiv_symm_tmul_coe
            (R := R) (V := V) (m := n - 1) (by omega) w) α) z
  · simp only [TensorProduct.lid_symm_apply, TensorProduct.congr_tmul, LinearEquiv.refl_apply,
      TensorProduct.map_tmul, Submodule.coe_subtype, LinearEquiv.symm_trans_apply,
      weightSpaceCongr, LinearEquiv.ofEq_symm, LinearEquiv.coe_ofEq_apply]
    exact congrArg (· ⊗ₜ[R] stdOneInr R V u) <|
      LinearMap.congr_fun (DistSl2.exteriorPower.weightSpaceTopEquiv_symm_coe (n - 1)) (ω.symm 1)

private theorem subTwoFstMap_endTensorSwap {k : ℕ} (hn : 3 ≤ k + 2)
    (ω : ↥(⋀[R]^(k + 2 - 1) V) ≃ₗ[R] R) (v : V) (t : ↥(⋀[R]^k V) ⊗[R] V) :
    TensorProduct.map ((TensorProduct.curry (wedgeRight R W₂ (k + 1))).flip (stdOneInr R V v))
        LinearMap.id
        (TensorProduct.map (exteriorPower.map k (stdOneInl R V)) (stdOneInl R V) t) =
      subTwoFstMap hn ω (endTensorSwap R V
        (wedgeDualEndEquiv (by omega : 1 ≤ k + 1) ω t ⊗ₜ[R] v)) := by
  refine TensorProduct.inductionOn t (fun α w => ?_)
    (fun _ _ h₁ h₂ => by simp only [map_add, TensorProduct.add_tmul] at h₁ h₂ ⊢; rw [h₁, h₂])
  have hsmul : ∀ u, wedgeDualEndEquiv (by omega : 1 ≤ k + 1) ω (α ⊗ₜ[R] u) =
      (ExteriorAlgebra.wedgeDualEquiv (by omega : 1 ≤ k + 1) ω α).smulRight u :=
    fun u => LinearMap.ext fun _ => by simp [ExteriorAlgebra.wedgeDualEquiv, wedgeDualEndEquiv]
  rw [hsmul w, endTensorSwap_smulRight, ← hsmul v]
  simp only [subTwoFstMap, TensorProduct.map_tmul, LinearMap.comp_apply,
    LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply, TensorProduct.curry_apply,
    LinearMap.flip_apply, LinearMap.id_apply]
  rfl

private theorem subTwo_wedgeRight_codiff (hn : 3 ≤ n) (ω : ↥(⋀[R]^(n - 1) V) ≃ₗ[R] R) :
    ∃ eA : ↥(weightSpace R ↥(⋀[R]^n W₂) ((n - 2 : ℕ) : ℤ)) ≃ₗ[R] V,
      (∀ z u, eA ((DistSl2.exteriorPower.wedgeRight_isHom n).restrictWeight ((n - 2 : ℕ) : ℤ)
          ((subTwoBEquiv hn ω).symm (z, u))) = u - endTensorEv R V z) ∧
      (∀ v, subTwoBEquiv hn ω ((DistSl2.exteriorPower.codiff_isHom n).restrictWeight
          ((n - 2 : ℕ) : ℤ) (eA.symm v)) = (-endTensorSwapId R V v, v)) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  let ωx := exteriorPower.map (k + 1) (stdOneInl R V) (ω.symm 1)
  let eA : ↥(weightSpace R ↥(⋀[R]^(k + 2) W₂) ((k + 2 - 2 : ℕ) : ℤ)) ≃ₗ[R] V :=
    (DistSl2.exteriorPower.weightSpaceSubTwoEquiv (m := k + 2) (by omega)).trans
      ((TensorProduct.congr ω (.refl R V)).trans (TensorProduct.lid R V))
  have hA : ∀ v, (eA.symm v : ↥(⋀[R]^(k + 2) W₂)) =
      wedgeRight R W₂ (k + 2) (ωx ⊗ₜ[R] stdOneInr R V v) := fun v => by
    simpa [eA, ωx] using LinearMap.congr_fun
      (DistSl2.exteriorPower.weightSpaceSubTwoEquiv_symm_tmul_coe (R := R) (V := V) (m := k + 2)
        (by omega) v) (ω.symm 1)
  refine ⟨eA, ?_, ?_⟩
  · intro z u
    refine eA.symm.injective <| Subtype.ext <|
      (congrArg Subtype.val (eA.symm_apply_apply _)).trans <|
        (congrArg (wedgeRight R W₂ (k + 2)) (subTwoBEquiv_symm_eq hn ω z u)).trans <|
          (map_add _ _ _).trans <| Eq.trans ?_ <|
            ((congrArg Subtype.val (eA.symm.map_sub u _)).trans (congrArg (· - _) (hA u))).symm
    rw [add_comm (wedgeRight R W₂ (k + 2) (subTwoFstMap hn ω z)), sub_eq_add_neg]
    congr 1
    have hmap : wedgeRight R W₂ (k + 2) ∘ₗ subTwoFstMap hn ω =
        -(weightSpace R ↥(⋀[R]^(k + 2) W₂) ((k + 2 - 2 : ℕ) : ℤ)).subtype ∘ₗ eA.symm.toLinearMap ∘ₗ
          endTensorEv R V :=
      endTensor_ext_wedgeDual (by omega) ω fun α w v => by
        simp only [LinearMap.comp_apply, subTwoFstMap, TensorProduct.map_tmul,
          LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply, LinearMap.neg_apply,
          Submodule.coe_subtype, endTensorEv_tmul, ExteriorAlgebra.wedgeDualEndEquiv_tmul_apply,
          map_smul, hA w]
        apply Subtype.ext
        have hswap := ExteriorAlgebra.ι_add_mul_swap (R := R) (stdOneInr R V w) (stdOneInl R V v)
        have hwr := congrArg Subtype.val (LinearMap.congr_fun
          (ExteriorAlgebra.wedgeRight_naturality R (stdOneInl R V) (k + 2 - 1)) (α ⊗ₜ[R] v)).symm
        simp only [LinearMap.comp_apply, TensorProduct.map_tmul] at hwr
        have hvol : wedgeRight R V (k + 2 - 1) (α ⊗ₜ[R] v) =
            ω (wedgeRight R V (k + 2 - 1) (α ⊗ₜ[R] v)) • ω.symm 1 := ω.injective (by simp)
        simp only [ExteriorAlgebra.coe_wedgeRight_tmul R W₂ (by omega : 0 < k + 2),
          ExteriorAlgebra.coe_wedgeRight_tmul R W₂ (by omega : 0 < k + 2 - 1),
          Submodule.coe_neg, Submodule.coe_smul_of_tower]
        rw [mul_assoc, eq_neg_of_add_eq_zero_left hswap, mul_neg, ← mul_assoc, ← neg_mul,
          ← ExteriorAlgebra.coe_wedgeRight_tmul R W₂ (by omega : 0 < k + 2 - 1), hwr, hvol,
          map_smul, Submodule.coe_smul_of_tower, map_smul, LinearEquiv.apply_symm_apply,
          smul_eq_mul, mul_one, neg_mul, smul_mul_assoc]
        rfl
    simpa [LinearMap.comp_apply] using LinearMap.congr_fun hmap z
  · intro v
    refine (subTwoBEquiv hn ω).symm.injective <| Subtype.ext <|
      (congrArg Subtype.val ((subTwoBEquiv hn ω).symm_apply_apply _)).trans <|
        (congrArg (codiff R W₂ (k + 2)) (hA v)).trans <| Eq.trans ?_ <|
          (subTwoBEquiv_symm_eq hn ω (-endTensorSwapId R V v) v).symm
    rw [ExteriorAlgebra.codiff_wedgeRight, map_neg,
      add_comm (-(subTwoFstMap hn ω (endTensorSwapId R V v))), ← sub_eq_add_neg]
    congr 1
    refine (congrArg _ (LinearMap.congr_fun
      (ExteriorAlgebra.codiff_naturality R (stdOneInl R V) (k + 1)) (ω.symm 1)).symm).trans ?_
    have hcod := ExteriorAlgebra.wedgeDualEndEquiv_codiff (by omega : 1 ≤ k + 1) ω (ω.symm 1)
    simp only [LinearEquiv.apply_symm_apply, one_smul] at hcod
    exact (subTwoFstMap_endTensorSwap hn ω v (codiff R V (k + 1) (ω.symm 1))).trans <|
      congrArg (subTwoFstMap hn ω ∘ endTensorSwap R V) (congrArg (· ⊗ₜ[R] v) hcod)

private theorem subTwo_E_F (hn : 3 ≤ n) (ω : ↥(⋀[R]^(n - 1) V) ≃ₗ[R] R) :
    (∀ z u, DistSl2.E R 1 ((subTwoBEquiv hn ω).symm (z, u)).1 =
      exteriorPower.map (n - 1) (stdOneInl R V) (ω.symm 1) ⊗ₜ[R]
        stdOneInl R V (u + endTensorTrId R V z)) ∧
    (∀ v, DistSl2.F R 1 (exteriorPower.map (n - 1) (stdOneInl R V) (ω.symm 1) ⊗ₜ[R]
        stdOneInl R V v) = ((subTwoBEquiv hn ω).symm (LinearMap.id ⊗ₜ[R] v, v)).1) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  let Φ := wedgeDualEndEquiv (by omega : 1 ≤ k + 1) ω
  let ωx := exteriorPower.map (k + 1) (stdOneInl R V) (ω.symm 1)
  constructor
  · intro z u
    rw [subTwoBEquiv_symm_eq, map_add, map_add, TensorProduct.tmul_add,
      add_comm (DistSl2.E R 1 (subTwoFstMap hn ω z))]
    refine congrArg₂ (· + ·) ?_ ?_
    · rw [DistSl2.TensorProduct.E_tmul, Finset.Nat.sum_antidiagonal_succ]
      have hE0 : DistSl2.E R 1 ωx = 0 := by
        let eT := DistSl2.exteriorPower.weightSpaceTopEquiv (R := R) (V := V) (k + 1)
        have hB : DistSl2.HasWeightBound R ↥(⋀[R]^(k + 1) W₂) (k + 1) := by
          simpa [mul_one] using DistSl2.exteriorPower.hasWeightBound (n := k + 1)
            (DistSl2.trivialTensorStd_hasWeightBound (R := R) (V := V) 1)
        have hcoe : (eT.symm (ω.symm 1) : _) = ωx :=
          LinearMap.congr_fun (DistSl2.exteriorPower.weightSpaceTopEquiv_symm_coe (k + 1)) _
        exact (Submodule.mem_bot R).mp
          (hB (((k + 1 : ℕ) : ℤ) + 2 * (1 : ℕ)) (by rw [abs_of_nonneg (by positivity)]; omega) ▸
            DistSl2.DistSl2Module.E_mapsTo 1 ((k + 1 : ℕ) : ℤ) ωx (hcoe ▸ (eT.symm (ω.symm 1)).2))
      simp [hE0, ωx]
    · have hmap : DistSl2.E R 1 ∘ₗ subTwoFstMap hn ω =
          TensorProduct.mk R _ W₂ ωx ∘ₗ stdOneInl R V ∘ₗ endTensorTrId R V :=
        endTensor_ext_wedgeDual (by omega) ω fun α w v => by
          simp only [LinearMap.comp_apply, subTwoFstMap, TensorProduct.map_tmul,
            LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply, TensorProduct.mk_apply,
            endTensorTrId_tmul]
          rw [DistSl2.TensorProduct.E_tmul, Finset.Nat.sum_antidiagonal_succ]
          simp only [Finset.Nat.antidiagonal_zero, Finset.sum_singleton,
            DistSl2.DistSl2Module.E_zero, DistSl2.E_one_stdOneInl,
            TensorProduct.tmul_zero, zero_add]
          have hE := LinearMap.congr_fun
            (DistSl2.exteriorPower.E_one_wedgeRight_stdOneInl_stdOneInr (R := R) k w) α
          have hvol : wedgeRight R V (k + 1) (α ⊗ₜ[R] w) =
              ω (wedgeRight R V (k + 1) (α ⊗ₜ[R] w)) • ω.symm 1 := ω.injective (by simp)
          have hE' : DistSl2.E R 1 (wedgeRight R W₂ (k + 1)
              (exteriorPower.map k (stdOneInl R V) α ⊗ₜ[R] stdOneInr R V w)) =
              LinearMap.trace R V (Φ (α ⊗ₜ[R] w)) • ωx := by
            simp only [LinearMap.comp_apply, LinearMap.flip_apply, TensorProduct.mk_apply] at hE
            rw [hE]
            change exteriorPower.map (k + 1) (stdOneInl R V)
              (wedgeRight R V (k + 1) (α ⊗ₜ[R] w)) = _
            rw [hvol, map_smul, ExteriorAlgebra.trace_wedgeDualEndEquiv]
          exact (congrArg (· ⊗ₜ[R] stdOneInl R V v) hE').trans
            (by rw [TensorProduct.smul_tmul, map_smul])
      simpa [LinearMap.comp_apply, ωx] using LinearMap.congr_fun hmap z
  · intro v
    rw [DistSl2.TensorProduct.F_tmul, Finset.Nat.sum_antidiagonal_succ, subTwoBEquiv_symm_eq,
      add_comm (subTwoFstMap hn ω (LinearMap.id ⊗ₜ[R] v))]
    simp only [Finset.Nat.antidiagonal_zero, Finset.sum_singleton, zero_add,
      DistSl2.DistSl2Module.F_zero, DistSl2.F_one_stdOneInl]
    congr 1
    have hcod : codiff R V (k + 1) (ω.symm 1) = Φ.symm LinearMap.id := by
      simpa [Φ] using congrArg Φ.symm
        (ExteriorAlgebra.wedgeDualEndEquiv_codiff (by omega : 1 ≤ k + 1) ω (ω.symm 1))
    exact congrArg (· ⊗ₜ[R] stdOneInl R V v) (by
      simpa [hcod] using LinearMap.congr_fun
        (DistSl2.exteriorPower.F_one_map_stdOneInl (R := R) (V := V) k) (ω.symm 1))

section SubOneRegularity

variable (hn : 3 ≤ n) (hn0 : (n : R) = 0) (ω : ↥(⋀[R]^(n - 1) V) ≃ₗ[R] R)

/-- Weight-`(n - 2)` space `weightSpace R (exteriorF R (Trivial V ⊗ L(1)) n) (n - 2) ≃ₗ[R] ker trId`
(`≃ sl(V) ⊗ V`) over an arbitrary `[CommRing R]` with `(n : R) = 0`. -/
noncomputable def exteriorF_weightSpaceSubTwoEquivKerTrId :
    ↥(weightSpace R (exteriorF R W₂ n) ((n - 2 : ℕ) : ℤ)) ≃ₗ[R]
      ↥(LinearMap.ker (endTensorTrId R V)) := by
  have htr1 : LinearMap.trace R V LinearMap.id = -1 := trace_id_eq_neg_one (by omega) hn0 ω
  let μ' := LinearMap.snd R (Module.End R V ⊗[R] V) V -
    endTensorEv R V ∘ₗ LinearMap.fst R (Module.End R V ⊗[R] V) V
  let δ' := (-endTensorSwapId R V).prod (LinearMap.id : Module.End R V)
  exact (DistSl2.Submodule.weightSpace_homology_equiv (DistSl2.exteriorPower.codiff_isHom n)
      (DistSl2.exteriorPower.wedgeRight_isHom n) ((n - 2 : ℕ) : ℤ)).trans
    ((Submodule.subquotientEquivOfKerRange (subTwoBEquiv hn ω) _ _ μ' δ'
      (by obtain ⟨eA, hwr, _⟩ := subTwo_wedgeRight_codiff hn ω
          exact Submodule.ker_eq_comap_ker_of_comp (ψ := eA.toLinearMap) (LinearMap.ext fun b => by
            simpa [μ', LinearMap.comp_apply] using
              (hwr (subTwoBEquiv hn ω b).1 (subTwoBEquiv hn ω b).2).symm) eA.injective)
      (by obtain ⟨eA, _, hcod⟩ := subTwo_wedgeRight_codiff hn ω
          exact Submodule.range_eq_comap_range_of_comp (ψ := eA.toLinearMap) (LinearMap.ext fun a =>
            by simpa [δ', LinearMap.comp_apply] using hcod (eA a)) (subTwoBEquiv hn ω).injective
            eA.surjective)).trans
      (endTensorProdHomologyEquivKerTrId R V htr1))

private theorem exteriorF_weightSpaceSubTwoEquivKerTrId_symm_apply
    (w : ↥(LinearMap.ker (endTensorTrId R V))) :
    ∃ hk : ((subTwoBEquiv hn ω).symm (w.1, endTensorEv R V w.1)).1 ∈
        LinearMap.ker (wedgeRight R W₂ n),
      ((exteriorF_weightSpaceSubTwoEquivKerTrId hn hn0 ω).symm w : exteriorF R W₂ n) =
        Submodule.Quotient.mk ⟨((subTwoBEquiv hn ω).symm (w.1, endTensorEv R V w.1)).1, hk⟩ := by
  refine ⟨?_, ?_⟩
  · obtain ⟨eA, hwr, _⟩ := subTwo_wedgeRight_codiff hn ω
    exact LinearMap.mem_ker.mpr <| congrArg Subtype.val <| eA.injective <| by
      simpa using hwr w.1 (endTensorEv R V w.1)
  · simp only [exteriorF_weightSpaceSubTwoEquivKerTrId, LinearEquiv.trans_symm,
      LinearEquiv.trans_apply, endTensorProdHomologyEquivKerTrId_symm,
      Submodule.subquotientEquivOfKerRange, Submodule.subquotientEquivOfComap,
      Submodule.subquotientEquiv, DistSl2.Submodule.weightSpace_homology_equiv]
    rfl

private theorem map_comp_subTwoFstMap (g : V ≃ₗ[R] V) {fW : Module.End R W₂}
    (hstdL : fW ∘ₗ stdOneInl R V = stdOneInl R V ∘ₗ g.toLinearMap)
    (hstdR : fW ∘ₗ stdOneInr R V = stdOneInr R V ∘ₗ g.toLinearMap) :
    TensorProduct.map (exteriorPower.map (n - 1) fW) fW ∘ₗ subTwoFstMap hn ω =
      LinearMap.det g.toLinearMap • (subTwoFstMap hn ω ∘ₗ endTensorConj g) :=
  endTensor_ext_wedgeDual (by omega) ω fun α w v => by
    have hwr := LinearMap.congr_fun (ExteriorAlgebra.wedgeRight_naturality R fW (n - 1))
      (exteriorPower.map (n - 1 - 1) (stdOneInl R V) α ⊗ₜ[R] stdOneInr R V w)
    have hconj := ExteriorAlgebra.wedgeDualEndEquiv_map_equiv (by omega : 1 ≤ n - 1) ω g
      (α ⊗ₜ[R] w)
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, subTwoFstMap, TensorProduct.map_tmul,
      LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply, endTensorConj] at hwr ⊢
    rw [hwr, ← LinearMap.comp_apply, ← exteriorPower.map_comp, hstdL, exteriorPower.map_comp,
      LinearMap.comp_apply, (show fW (stdOneInr R V w) = stdOneInr R V (g w) from
        LinearMap.congr_fun hstdR w), (show fW (stdOneInl R V v) = stdOneInl R V (g v) from
        LinearMap.congr_fun hstdL v), TensorProduct.smul_tmul', ← map_smul, ← map_smul, ← map_smul,
      ← hconj, LinearEquiv.symm_apply_apply, TensorProduct.map_tmul, TensorProduct.map_tmul]
    rfl

/-- Naturality of `exteriorF_weightSpaceSubTwoEquivKerTrId` for every `g : V ≃ₗ[R] V`. -/
theorem exteriorF_weightSpaceSubTwoEquivKerTrId_natural (g : V ≃ₗ[R] V) :
    (exteriorF_weightSpaceSubTwoEquivKerTrId hn hn0 ω).toLinearMap ∘ₗ
        (DistSl2.ExteriorAlgebra.exteriorFMap_isHom n
          (DistSl2.TensorProduct.map_isHom (Trivial.map_isHom g.toLinearMap)
            (DistSl2.IsHom.id (M := StandardModule R 1)))).restrictWeight ((n - 2 : ℕ) : ℤ) =
      (LinearMap.det g.toLinearMap • endTensorConjKerTrId R V g) ∘ₗ
        (exteriorF_weightSpaceSubTwoEquivKerTrId hn hn0 ω).toLinearMap := by
  let fW := TensorProduct.map (Trivial.map R g.toLinearMap)
    (LinearMap.id : Module.End R (StandardModule R 1))
  suffices h : ∀ z : ↥(LinearMap.ker (endTensorTrId R V)),
      exteriorFMap R fW n ((exteriorF_weightSpaceSubTwoEquivKerTrId hn hn0 ω).symm z :
        exteriorF R W₂ n) =
      ((exteriorF_weightSpaceSubTwoEquivKerTrId hn hn0 ω).symm
        ((LinearMap.det g.toLinearMap • endTensorConjKerTrId R V g) z) : exteriorF R W₂ n) from
    LinearMap.ext fun y =>
      (exteriorF_weightSpaceSubTwoEquivKerTrId hn hn0 ω).symm.injective <| Subtype.ext <| by
        simpa only [fW, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
          LinearEquiv.symm_apply_apply, DistSl2.IsHom.restrictWeight_apply] using
          h (exteriorF_weightSpaceSubTwoEquivKerTrId hn hn0 ω y)
  intro z
  have hstdL : fW ∘ₗ stdOneInl R V = stdOneInl R V ∘ₗ g.toLinearMap :=
    LinearMap.ext fun x => (congrArg fW (DistSl2.stdOneInl_eq_tmul x)).trans <|
      (TensorProduct.map_tmul _ _ _ _).trans (DistSl2.stdOneInl_eq_tmul (g x)).symm
  have hstdR : fW ∘ₗ stdOneInr R V = stdOneInr R V ∘ₗ g.toLinearMap :=
    LinearMap.ext fun x => (congrArg fW (DistSl2.stdOneInr_eq_tmul x)).trans <|
      (TensorProduct.map_tmul _ _ _ _).trans (DistSl2.stdOneInr_eq_tmul (g x)).symm
  refine (exteriorF_weightSpaceSubTwoEquivKerTrId_symm_apply hn hn0 ω z).elim fun _ h1 =>
    (exteriorF_weightSpaceSubTwoEquivKerTrId_symm_apply hn hn0 ω
      (endTensorConjKerTrId R V g z)).elim fun _ h2 => ?_
  refine ((congrArg (exteriorFMap R fW n) h1).trans (Eq.trans ?_
    (congrArg (LinearMap.det g.toLinearMap • ·) h2).symm)).trans
    ((congrArg (Subtype.val ∘ (exteriorF_weightSpaceSubTwoEquivKerTrId hn hn0 ω).symm)
      (LinearMap.smul_apply _ _ _)).trans <|
      congrArg Subtype.val ((exteriorF_weightSpaceSubTwoEquivKerTrId hn hn0 ω).symm.map_smul
        (LinearMap.det g.toLinearMap) (endTensorConjKerTrId R V g z))).symm
  dsimp only [exteriorFMap, Submodule.subquotientMapOfKerRange]
  rw [Submodule.subquotientMap_mk, ← Submodule.Quotient.mk_smul]
  let fB := TensorProduct.map (exteriorPower.map (n - 1) fW) fW
  refine congrArg Submodule.Quotient.mk (Subtype.ext <| (congrArg fB
    (subTwoBEquiv_symm_eq hn ω z.1 _)).trans <| (map_add fB _ _).trans <| Eq.trans ?_ <|
      (smul_add _ _ _).symm.trans (congrArg (LinearMap.det g.toLinearMap • ·)
        (subTwoBEquiv_symm_eq hn ω _ _).symm))
  refine congrArg₂ (· + ·) ?_ ?_
  · simpa [fB, LinearMap.comp_apply] using
      LinearMap.congr_fun (map_comp_subTwoFstMap hn ω g hstdL hstdR) z.1
  · have hev := LinearMap.congr_fun (endTensorEv_comp_conj R V g) z.1
    rw [TensorProduct.map_tmul, ← LinearMap.comp_apply, ← exteriorPower.map_comp, hstdL,
      exteriorPower.map_comp, LinearMap.comp_apply,
      exteriorPower.map_eq_det_smul_of_equiv (by omega : 1 ≤ n - 1) ω g.toLinearMap,
      LinearMap.smul_apply, LinearMap.id_apply, map_smul,
      (show fW (stdOneInr R V _) = stdOneInr R V (g _) from LinearMap.congr_fun hstdR _),
      ← TensorProduct.smul_tmul']
    simpa [LinearMap.comp_apply] using congrArg (LinearMap.det g.toLinearMap •
      (exteriorPower.map (n - 1) (stdOneInl R V) (ω.symm 1) ⊗ₜ[R] stdOneInr R V ·)) hev.symm

/-- Identification of `E_topSubTwo` as `endTensorEv|_kerTrId` and `F_top` as `endTensorSymId`. -/
theorem exteriorF_E_F_top_eq :
    ((exteriorF_weightSpaceTopEquiv (Nat.le_of_succ_le hn) ω).toLinearMap ∘ₗ
        DistSl2.E_topSubTwo R _ n (Nat.le_of_succ_le hn) ∘ₗ
        (exteriorF_weightSpaceSubTwoEquivKerTrId hn hn0 ω).symm.toLinearMap =
      (endTensorEv R V).comp (LinearMap.ker (endTensorTrId R V)).subtype) ∧
    ((exteriorF_weightSpaceSubTwoEquivKerTrId hn hn0 ω).toLinearMap ∘ₗ
        DistSl2.F_top R _ n (Nat.le_of_succ_le hn) ∘ₗ
        (exteriorF_weightSpaceTopEquiv (Nat.le_of_succ_le hn) ω).symm.toLinearMap =
      (endTensorSymId R V).codRestrict (LinearMap.ker (endTensorTrId R V)) fun v =>
        LinearMap.mem_ker.mpr <| by
          simp [endTensorSymId, trace_id_eq_neg_one (Nat.le_of_succ_le hn) hn0 ω]) := by
  have hEF := subTwo_E_F hn ω
  have htr1 := trace_id_eq_neg_one (Nat.le_of_succ_le hn) hn0 ω
  constructor
  · refine LinearMap.ext fun z =>
      (exteriorF_weightSpaceTopEquiv (Nat.le_of_succ_le hn) ω).symm.injective <| Subtype.ext <|
        (exteriorF_weightSpaceTopEquiv_symm_apply (Nat.le_of_succ_le hn) ω
          (endTensorEv R V z.1)).elim fun _ hv =>
        (exteriorF_weightSpaceSubTwoEquivKerTrId_symm_apply hn hn0 ω z).elim fun _ h1 =>
        (congrArg Subtype.val ((exteriorF_weightSpaceTopEquiv
            (Nat.le_of_succ_le hn) ω).symm_apply_apply _)).trans <|
          (congrArg (DistSl2.E R 1) h1).trans <| Eq.trans
            (congrArg Submodule.Quotient.mk (Subtype.ext <|
              (hEF.1 z.1 (endTensorEv R V z.1)).trans (by simp [LinearMap.mem_ker.mp z.2]))) hv.symm
  · refine LinearMap.ext fun v =>
      (exteriorF_weightSpaceSubTwoEquivKerTrId hn hn0 ω).symm.injective <| Subtype.ext <|
        (exteriorF_weightSpaceTopEquiv_symm_apply (Nat.le_of_succ_le hn) ω v).elim fun _ hv =>
        (exteriorF_weightSpaceSubTwoEquivKerTrId_symm_apply hn hn0 ω
          ⟨endTensorSymId R V v, LinearMap.mem_ker.mpr <| by simp [endTensorSymId, htr1]⟩).elim
            fun _ h2 =>
        (congrArg Subtype.val ((exteriorF_weightSpaceSubTwoEquivKerTrId hn hn0 ω).symm_apply_apply
          _)).trans <| (congrArg (DistSl2.F R 1) hv).trans <| Eq.trans ?_ h2.symm
    obtain ⟨eA, _, hcod⟩ := subTwo_wedgeRight_codiff hn ω
    refine (Submodule.Quotient.eq _).mpr ⟨(eA.symm v).1, ?_⟩
    have hcodv := congrArg (Subtype.val ∘ (subTwoBEquiv hn ω).symm) (hcod v)
    simp only [Function.comp_apply, LinearEquiv.symm_apply_apply,
      DistSl2.IsHom.restrictWeight_apply] at hcodv
    exact hcodv.trans <| (congrArg (Subtype.val ∘ (subTwoBEquiv hn ω).symm)
      (Prod.ext (by simp [endTensorSymId]) (by simp [endTensorSymId, htr1]))).trans <|
        (congrArg Subtype.val ((subTwoBEquiv hn ω).symm.map_sub _ _)).trans <|
          congrArg (· - _) (hEF.2 v).symm

end SubOneRegularity

end ExteriorSubOne

end DistSl2.ExteriorAlgebra
