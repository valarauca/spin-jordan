/-
Copyright (c) 2026 Spin-Jordan Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ForMathlib.RepresentationTheory.SL2.WeightSpaceExact

/-!
# Top-Layer Weight Equivalence and Weight-Bound Semisimplicity for `exteriorF`

1. `DistSl2.HasWeightBound.bottomLayerTopEquiv` (+ `_natural`) over `[Ring R]`, identifying
   `BottomLayer (unipNilp R) a` canonically with `weightSpace R M a` when `IsUnit (a! : R)`.
2. `DistSl2.hasPrincipalLayerFinranks_of_weightBound_sub_two` over an arbitrary `[Field K]`,
   requiring only `2 ≤ p` and `IsUnit (((p - 2).factorial : ℕ) : K)`.
3. `DistSl2.exteriorPower.weightSpaceEquivBidegree_natural` (via
   `bidegreeWeightSpaceEquiv_natural`).
4. `DistSl2.exteriorF_hasWeightBound_sub_two` and `DistSl2.exteriorF_weightSpaceSubTwoEquiv`
   (+ `_natural`) for all `2 ≤ n` under `[Subsingleton ↥(⋀[R]^(n - 1) V)]`.
-/

open LinearMap Module Module.End
open scoped DirectSum TensorProduct

namespace DistSl2

/-! ### Section 1: Top-Layer Weight Equivalence and Relaxed `HasPrincipalLayerFinranks` -/

section TopLayer

/-- Under `HasWeightBound R M a` with `IsUnit (a! : R)`, `BottomLayer (unipNilp R) a` identifies
canonically with `weightSpace R M a` over any `[Ring R]`. -/
noncomputable def HasWeightBound.bottomLayerTopEquiv {R M : Type*} [Ring R]
    [AddCommGroup M] [Module R M] [DistSl2Module R M] {a : ℕ}
    (hB : HasWeightBound R M a) (ha : IsUnit ((a.factorial : ℕ) : R)) :
    BottomLayer (unipNilp R (M := M)) a ≃ₗ[R] ↥(weightSpace R M (a : ℤ)) :=
  ((BottomLayer.equivRangeOfPowEqZero _ hB.unipNilp_pow_eq_factorial_smul_F.1).trans
    (LinearEquiv.ofEq _ _ (hB.range_unipNilp_pow ha))).trans hB.weightSpaceEquivNeg.symm

theorem HasWeightBound.bottomLayerTopEquiv_natural {R M N : Type*} [Ring R]
    [AddCommGroup M] [Module R M] [DistSl2Module R M]
    [AddCommGroup N] [Module R N] [DistSl2Module R N] {a : ℕ}
    (hM : HasWeightBound R M a) (hN : HasWeightBound R N a) (ha : IsUnit ((a.factorial : ℕ) : R))
    {f : M →ₗ[R] N} (hf : IsHom R f) :
    (hN.bottomLayerTopEquiv ha).toLinearMap ∘ₗ
        BottomLayer.map (hf.map_unipNilp hM hN) a =
      (f.restrict fun _ hv => hf.mapsTo_weightSpace hv) ∘ₗ
        (hM.bottomLayerTopEquiv ha).toLinearMap :=
  LinearMap.ext fun z => _root_.Submodule.Quotient.induction_on _ z fun x =>
    Subtype.ext (LinearMap.congr_fun (hf.map_E a).symm x.1)

/-- Relaxed `HasPrincipalLayerFinranks` under `HasWeightBound K M (p - 2)`: requires only
`[Field K]`, `2 ≤ p`, and `IsUnit (((p - 2).factorial : ℕ) : K)`. -/
theorem hasPrincipalLayerFinranks_of_weightBound_sub_two {K M : Type*} [Field K]
    [AddCommGroup M] [Module K M] [DistSl2Module K M] {p : ℕ} (hp : 2 ≤ p)
    (hfac : IsUnit (((p - 2).factorial : ℕ) : K)) (hB : HasWeightBound K M (p - 2)) :
    HasPrincipalLayerFinranks (M := M) p (unipNilp K (M := M)) := by
  have hwt_bot : weightSpace K M (p : ℤ) = ⊥ := hB (p : ℤ) (by rw [abs_of_nonneg (by omega)]; omega)
  have hwt_sub : Subsingleton ↥(weightSpace K M (p : ℤ)) := hwt_bot ▸ inferInstance
  have hpow : unipNilp K (M := M) ^ (p - 1) = 0 := by
    have h := hB.unipNilp_pow_eq_factorial_smul_F.1
    rwa [show p - 2 + 1 = p - 1 by omega] at h
  have hrange_sub : Subsingleton ↥(LinearMap.range (unipNilp K (M := M) ^ (p - 1))) := by
    rw [hpow, LinearMap.range_zero]
    infer_instance
  have hbot_sub : Subsingleton (BottomLayer (unipNilp K (M := M)) (p - 1)) :=
    (BottomLayer.equivRangeOfPowEqZero _ (by rw [pow_succ, hpow, zero_mul])).injective.subsingleton
  refine ⟨?_, ?_⟩
  · simp [Module.finrank_zero_of_subsingleton]
  · simp [(hB.bottomLayerTopEquiv hfac).finrank_eq, Module.finrank_zero_of_subsingleton]

end TopLayer

/-! ### Section 2: Ring-Level Weight Bound & Weight-Space Identification (`2 ≤ n`) -/

section SubTwoWeight

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]

/-- Naturality of `exteriorPower.weightSpaceEquivBidegree` in `g : V →ₗ[R] W`, via
`DistSl2.bidegreeWeightSpaceEquiv_natural`. -/
theorem exteriorPower.weightSpaceEquivBidegree_natural {W : Type*} [AddCommGroup W] [Module R W]
    (n : ℕ) (j : Fin (n + 1)) (g : V →ₗ[R] W) :
    (exteriorPower.weightSpaceEquivBidegree (R := R) (V := W) n j).toLinearMap ∘ₗ
        (_root_.exteriorPower.map n ((Trivial.map R g).rTensor (StandardModule R 1))).restrict
          (fun _ hv => (exteriorPower.map_isHom n (TensorProduct.map_isHom
            (Trivial.map_isHom g) (IsHom.id (M := StandardModule R 1)))).mapsTo_weightSpace hv) =
      TensorProduct.map (_root_.exteriorPower.map j.1 g) (_root_.exteriorPower.map (n - j.1) g) ∘ₗ
        (exteriorPower.weightSpaceEquivBidegree (R := R) (V := V) n j).toLinearMap := by
  have heq : (ExteriorAlgebra.prodHomogeneousEquiv R W W n).toLinearMap ∘ₗ
      (_root_.exteriorPower.mapEquiv n (trivialTensorStdOneEquiv R W)).toLinearMap ∘ₗ
        _root_.exteriorPower.map n ((Trivial.map R g).rTensor (StandardModule R 1)) =
      DirectSum.lmap (fun k : Fin (n + 1) =>
        TensorProduct.map (_root_.exteriorPower.map k.1 g)
          (_root_.exteriorPower.map (n - k.1) g)) ∘ₗ
        (ExteriorAlgebra.prodHomogeneousEquiv R V V n).toLinearMap ∘ₗ
          (_root_.exteriorPower.mapEquiv n (trivialTensorStdOneEquiv R V)).toLinearMap := by
    rw [_root_.exteriorPower.mapEquiv_toLinearMap, ← _root_.exteriorPower.map_comp,
      trivialTensorStdOneEquiv_rTensor g, _root_.exteriorPower.map_comp,
      ← _root_.exteriorPower.mapEquiv_toLinearMap, ← LinearMap.comp_assoc,
      ExteriorAlgebra.prodHomogeneousEquiv_naturality R V V g g n, LinearMap.comp_assoc]
  refine bidegreeWeightSpaceEquiv_natural (exteriorPower.bidegreePresentation R V n)
    (exteriorPower.bidegreePresentation R W n) j
    (f := _root_.exteriorPower.map n ((Trivial.map R g).rTensor (StandardModule R 1)))
    (exteriorPower.map_isHom n (TensorProduct.map_isHom (Trivial.map_isHom g) IsHom.id))
    fun z => (exteriorPower.bidegreePresentation R W n).eDS.injective ?_
  have hz := LinearMap.congr_fun heq
    ((exteriorPower.bidegreePresentation R V n).eDS.symm (DirectSum.lof R _ _ j z))
  simpa only [exteriorPower.bidegreePresentation, LinearMap.comp_apply,
    LinearEquiv.coe_toLinearMap, LinearEquiv.trans_symm, LinearEquiv.trans_apply,
    LinearEquiv.apply_symm_apply, DirectSum.lmap_lof] using hz

private theorem exteriorPower_weightSpace_eq_bot_of_subsingleton {k : ℕ} (j : Fin (k + 1))
    (hsub : Subsingleton ↥(⋀[R]^j.1 V) ∨ Subsingleton ↥(⋀[R]^(k - j.1) V)) :
    weightSpace R ↥(⋀[R]^k (Trivial V ⊗[R] StandardModule R 1)) (2 * (j.1 : ℤ) - (k : ℤ)) = ⊥ := by
  have hprod : Subsingleton ((⋀[R]^j.1 V) ⊗[R] (⋀[R]^(k - j.1) V)) := by
    rcases hsub with h | h <;> infer_instance
  have hws : Subsingleton ↥(weightSpace R ↥(⋀[R]^k (Trivial V ⊗[R] StandardModule R 1))
      (2 * (j.1 : ℤ) - (k : ℤ))) :=
    (exteriorPower.weightSpaceEquivBidegree (R := R) (V := V) k j).injective.subsingleton
  exact _root_.Submodule.eq_bot_of_subsingleton

private theorem exteriorPower_subOne_hasWeightBound_sub_three {n : ℕ} (hn : 3 ≤ n)
    [Subsingleton ↥(⋀[R]^(n - 1) V)] :
    HasWeightBound R ↥(⋀[R]^(n - 1) (Trivial V ⊗[R] StandardModule R 1)) (n - 3) := by
  intro μ hμ
  have hB : HasWeightBound R ↥(⋀[R]^(n - 1) (Trivial V ⊗[R] StandardModule R 1)) (n - 1) := by
    simpa [mul_one] using exteriorPower.hasWeightBound (trivialTensorStd_hasWeightBound (R := R)
      (V := V) 1) (n - 1)
  have hP : HasWeightParity R ↥(⋀[R]^(n - 1) (Trivial V ⊗[R] StandardModule R 1))
      ((n - 1 : ℕ) : ℤ) := by
    simpa [mul_one] using exteriorPower.hasWeightParity (trivialTensorStd_hasWeightParity (R := R)
      (V := V) 1) (n - 1)
  by_cases hgt : ((n - 1 : ℕ) : ℤ) < |μ|
  · exact hB μ hgt
  · by_cases htop : μ = ((n - 1 : ℕ) : ℤ)
    · rw [htop, show ((n - 1 : ℕ) : ℤ) = 2 * ((Fin.last (n - 1)).1 : ℤ) - ((n - 1 : ℕ) : ℤ) by
        simp only [Fin.val_last]
        omega]
      exact exteriorPower_weightSpace_eq_bot_of_subsingleton (Fin.last (n - 1))
        (Or.inl (by simpa))
    · by_cases hbot : μ = -((n - 1 : ℕ) : ℤ)
      · rw [hbot, show -((n - 1 : ℕ) : ℤ) = 2 * ((0 : Fin (n - 1 + 1)).1 : ℤ) - ((n - 1 : ℕ) : ℤ) by
          simp]
        exact exteriorPower_weightSpace_eq_bot_of_subsingleton 0 (Or.inr (by simpa))
      · exact hP μ (by
          have habs := abs_le.mp (not_lt.mp hgt)
          have hlt := lt_abs.mp hμ
          omega)

/-- Ring-level weight bound `HasWeightBound R (exteriorF R (Trivial V ⊗ L(1)) n) (n - 2)`
for all `2 ≤ n` under `[Subsingleton ↥(⋀[R]^(n - 1) V)]`. -/
theorem exteriorF_hasWeightBound_sub_two {n : ℕ} (hn : 2 ≤ n) [Subsingleton ↥(⋀[R]^(n - 1) V)] :
    HasWeightBound R (_root_.ExteriorAlgebra.exteriorF R
      (Trivial V ⊗[R] StandardModule R 1) n) (n - 2) := by
  by_cases hn3 : 3 ≤ n
  · exact (show n - 3 + 1 = n - 2 by omega) ▸ Submodule.subquotient_hasWeightBound
      (Submodule.ker (exteriorPower.wedgeRight_isHom n))
      (Submodule.range (exteriorPower.codiff_isHom n))
      (TensorProduct.hasWeightBound (exteriorPower_subOne_hasWeightBound_sub_three hn3)
        (trivialTensorStd_hasWeightBound 1))
  · obtain rfl : n = 2 := by omega
    have : Subsingleton V := (_root_.exteriorPower.oneEquiv R V).symm.injective.subsingleton
    have : Subsingleton (Trivial V ⊗[R] StandardModule R 1) :=
      (trivialTensorStdOneEquiv R V).injective.subsingleton
    exact fun μ _ => _root_.Submodule.eq_bot_of_subsingleton

/-- Canonical identification of the `(m - 2)`-weight space of `⋀[R]^m (Trivial V ⊗ L(1))` with
`⋀[R]^(m - 1) V ⊗ V` for all `2 ≤ m`. -/
noncomputable def exteriorPower.weightSpaceSubTwoEquiv {m : ℕ} (hm : 2 ≤ m) :
    ↥(weightSpace R ↥(⋀[R]^m (Trivial V ⊗[R] StandardModule R 1)) ((m - 2 : ℕ) : ℤ)) ≃ₗ[R]
      ↥(⋀[R]^(m - 1) V) ⊗[R] V :=
  ((LinearEquiv.ofEq _ _ (congrArg (weightSpace R ↥(⋀[R]^m (Trivial V ⊗[R] StandardModule R 1)))
      (show ((m - 2 : ℕ) : ℤ) = 2 * ((⟨m - 1, by omega⟩ : Fin (m + 1)).1 : ℤ) - (m : ℤ) by
        dsimp
        omega))).trans
    (exteriorPower.weightSpaceEquivBidegree m ⟨m - 1, by omega⟩)).trans
    (TensorProduct.congr (LinearEquiv.refl R _)
      ((LinearEquiv.ofEq (⋀[R]^(m - (m - 1)) V) (⋀[R]^1 V)
        (congrArg (fun k => ⋀[R]^k V) (show m - (m - 1) = 1 by omega))).trans
        (_root_.exteriorPower.oneEquiv R V)))

theorem exteriorPower.weightSpaceSubTwoEquiv_natural {W : Type*} [AddCommGroup W] [Module R W]
    {m : ℕ} (hm : 2 ≤ m) (g : V →ₗ[R] W) :
    (exteriorPower.weightSpaceSubTwoEquiv (R := R) (V := W) hm).toLinearMap ∘ₗ
        (_root_.exteriorPower.map m ((Trivial.map R g).rTensor (StandardModule R 1))).restrict
          (fun _ hv => (exteriorPower.map_isHom m (TensorProduct.map_isHom
            (Trivial.map_isHom g) (IsHom.id (M := StandardModule R 1)))).mapsTo_weightSpace hv) =
      TensorProduct.map (_root_.exteriorPower.map (m - 1) g) g ∘ₗ
        (exteriorPower.weightSpaceSubTwoEquiv (R := R) (V := V) hm).toLinearMap := by
  refine (LinearMap.cancel_right
    (exteriorPower.weightSpaceSubTwoEquiv (R := R) (V := V) hm).symm.surjective).mp ?_
  refine TensorProduct.ext' fun a v => ?_
  apply (exteriorPower.weightSpaceSubTwoEquiv (R := R) (V := W) hm).symm.injective
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply,
    LinearEquiv.apply_symm_apply, TensorProduct.map_tmul]
  refine Subtype.ext ?_
  simp only [exteriorPower.weightSpaceSubTwoEquiv,
    LinearEquiv.trans_symm, LinearEquiv.trans_apply, TensorProduct.congr_symm,
    TensorProduct.congr_tmul, LinearEquiv.refl_symm, LinearEquiv.refl_apply,
    LinearEquiv.ofEq_symm, LinearEquiv.coe_ofEq_apply]
  let bV := LinearEquiv.ofEq (⋀[R]^1 V) (⋀[R]^(m - (m - 1)) V)
    (congrArg (fun k => ⋀[R]^k V) (show 1 = m - (m - 1) by omega))
    ((_root_.exteriorPower.oneEquiv R V).symm v)
  let bW := LinearEquiv.ofEq (⋀[R]^1 W) (⋀[R]^(m - (m - 1)) W)
    (congrArg (fun k => ⋀[R]^k W) (show 1 = m - (m - 1) by omega))
    ((_root_.exteriorPower.oneEquiv R W).symm (g v))
  have h1 := LinearMap.congr_fun (_root_.exteriorPower.oneEquiv_naturality g)
    ((_root_.exteriorPower.oneEquiv R V).symm v)
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply] at h1
  have hb : _root_.exteriorPower.map (m - (m - 1)) g bV = bW := Subtype.ext <| by
    have h1' := congrArg (Subtype.val ∘ (_root_.exteriorPower.oneEquiv R W).symm) h1
    simpa only [bV, bW, Function.comp_apply, LinearEquiv.symm_apply_apply,
      _root_.exteriorPower.coe_map, LinearEquiv.coe_ofEq_apply] using h1'
  have hBid := LinearMap.congr_fun
    (exteriorPower.weightSpaceEquivBidegree_natural (R := R) m ⟨m - 1, by omega⟩ g)
    ((exteriorPower.weightSpaceEquivBidegree (R := R) (V := V) m ⟨m - 1, by omega⟩).symm
      (a ⊗ₜ[R] bV))
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply,
    TensorProduct.map_tmul, hb] at hBid
  have h2 := congrArg (Subtype.val ∘
    (exteriorPower.weightSpaceEquivBidegree (R := R) (V := W) m ⟨m - 1, by omega⟩).symm) hBid
  simp only [bV, bW, Function.comp_apply, LinearEquiv.symm_apply_apply] at h2
  have h2' : _root_.exteriorPower.map m ((Trivial.map R g).rTensor (StandardModule R 1))
      ((exteriorPower.weightSpaceEquivBidegree (R := R) (V := V) m ⟨m - 1, by omega⟩).symm
        (a ⊗ₜ[R] bV)).1 =
      ((exteriorPower.weightSpaceEquivBidegree (R := R) (V := W) m ⟨m - 1, by omega⟩).symm
        (_root_.exteriorPower.map (m - 1) g a ⊗ₜ[R] bW)).1 := h2
  change _root_.exteriorPower.map m ((Trivial.map R g).rTensor (StandardModule R 1)) _ = _
  rw [_root_.Submodule.coe_subtype, LinearEquiv.coe_ofEq_apply]
  exact h2'

private theorem exteriorPower_weightSpace_sub_two_eq_bot {n : ℕ} (hn : 2 ≤ n)
    [Subsingleton ↥(⋀[R]^(n - 1) V)] :
    weightSpace R ↥(⋀[R]^n (Trivial V ⊗[R] StandardModule R 1)) ((n - 2 : ℕ) : ℤ) = ⊥ :=
  have : Subsingleton ↥(weightSpace R ↥(⋀[R]^n (Trivial V ⊗[R] StandardModule R 1))
      ((n - 2 : ℕ) : ℤ)) :=
    (exteriorPower.weightSpaceSubTwoEquiv (R := R) (V := V) hn).injective.subsingleton
  _root_.Submodule.eq_bot_of_subsingleton

/-- Ring-level canonical identification of the `(n - 2)`-weight space of
`exteriorF R (Trivial V ⊗ L(1)) n` with `(⋀[R]^(n - 2) V ⊗ V) ⊗ V` for all `2 ≤ n` under
`[Subsingleton ↥(⋀[R]^(n - 1) V)]`. -/
noncomputable def exteriorF_weightSpaceSubTwoEquiv {n : ℕ} (hn : 2 ≤ n)
    [Subsingleton ↥(⋀[R]^(n - 1) V)] :
    ↥(weightSpace R (_root_.ExteriorAlgebra.exteriorF R (Trivial V ⊗[R] StandardModule R 1) n)
        ((n - 2 : ℕ) : ℤ)) ≃ₗ[R]
      (↥(⋀[R]^(n - 2) V) ⊗[R] V) ⊗[R] V := by
  by_cases hn3 : 3 ≤ n
  · let eSub := Submodule.weightSpace_homology_equiv_of_bot
      (exteriorPower.codiff_isHom (R := R) (M := Trivial V ⊗[R] StandardModule R 1) n)
      (exteriorPower.wedgeRight_isHom n) (exteriorPower_weightSpace_sub_two_eq_bot hn)
      (exteriorPower_weightSpace_sub_two_eq_bot hn)
    let eTop := (LinearEquiv.ofEq _ _
        (congrArg (weightSpace R (↥(⋀[R]^(n - 1) (Trivial V ⊗[R] StandardModule R 1)) ⊗[R]
            (Trivial V ⊗[R] StandardModule R 1)))
          (show ((n - 2 : ℕ) : ℤ) = (((n - 3) + 1 : ℕ) : ℤ) by omega))).trans
      (TensorProduct.topWeightSpaceEquiv (exteriorPower_subOne_hasWeightBound_sub_three hn3)
        (trivialTensorStd_hasWeightBound 1))
    exact (eSub.trans eTop).trans (TensorProduct.congr
      (exteriorPower.weightSpaceSubTwoEquiv (m := n - 1) (by omega))
      (trivialTensorStdOne_topWeightEquiv R V))
  · haveI : Subsingleton ↥(⋀[R]^1 V) :=
      (show n - 1 = 1 by omega) ▸ ‹Subsingleton ↥(⋀[R]^(n - 1) V)›
    haveI : Subsingleton V := (_root_.exteriorPower.oneEquiv R V).symm.injective.subsingleton
    haveI : Subsingleton (Trivial V ⊗[R] StandardModule R 1) :=
      (trivialTensorStdOneEquiv R V).injective.subsingleton
    exact LinearEquiv.ofBijective 0 ⟨fun _ _ _ => Subsingleton.elim _ _,
      fun y => ⟨0, Subsingleton.elim _ y⟩⟩

/-- Naturality of `exteriorF_weightSpaceSubTwoEquiv` in an arbitrary linear map `g : V →ₗ[R] W`. -/
theorem exteriorF_weightSpaceSubTwoEquiv_natural {W : Type*} [AddCommGroup W] [Module R W]
    {n : ℕ} (hn : 2 ≤ n) [Subsingleton ↥(⋀[R]^(n - 1) V)] [Subsingleton ↥(⋀[R]^(n - 1) W)]
    (g : V →ₗ[R] W) :
    (exteriorF_weightSpaceSubTwoEquiv (R := R) (V := W) hn).toLinearMap ∘ₗ
        (_root_.ExteriorAlgebra.exteriorFMap R
          ((Trivial.map R g).rTensor (StandardModule R 1)) n).restrict
          (p := weightSpace R (_root_.ExteriorAlgebra.exteriorF R
            (Trivial V ⊗[R] StandardModule R 1) n) ((n - 2 : ℕ) : ℤ))
          (q := weightSpace R (_root_.ExteriorAlgebra.exteriorF R
            (Trivial W ⊗[R] StandardModule R 1) n) ((n - 2 : ℕ) : ℤ))
          (fun _ hv => (ExteriorAlgebra.exteriorFMap_isHom
            (M := Trivial V ⊗[R] StandardModule R 1) (N := Trivial W ⊗[R] StandardModule R 1) n
            (TensorProduct.map_isHom (Trivial.map_isHom g)
              (IsHom.id (M := StandardModule R 1)))).mapsTo_weightSpace hv) =
      TensorProduct.map (TensorProduct.map (_root_.exteriorPower.map (n - 2) g) g) g ∘ₗ
        (exteriorF_weightSpaceSubTwoEquiv (R := R) (V := V) hn).toLinearMap := by
  by_cases hn3 : 3 ≤ n
  · have hgM : IsHom R ((Trivial.map R g).rTensor (StandardModule R 1)) :=
      TensorProduct.map_isHom (Trivial.map_isHom g) IsHom.id
    have hgExt : IsHom R (_root_.exteriorPower.map (n - 1)
        ((Trivial.map R g).rTensor (StandardModule R 1))) :=
      exteriorPower.map_isHom (n - 1) hgM
    let fTen := TensorProduct.map
      (_root_.exteriorPower.map (n - 1) ((Trivial.map R g).rTensor (StandardModule R 1)))
      ((Trivial.map R g).rTensor (StandardModule R 1))
    have hTen : IsHom R fTen := TensorProduct.map_isHom hgExt hgM
    have hSub := Submodule.weightSpace_homology_equiv_of_bot_natural
      (hδ₁ := exteriorPower.codiff_isHom (R := R) (M := Trivial V ⊗[R] StandardModule R 1) n)
      (hμ₁ := exteriorPower.wedgeRight_isHom n)
      (hδ₂ := exteriorPower.codiff_isHom (R := R) (M := Trivial W ⊗[R] StandardModule R 1) n)
      (hμ₂ := exteriorPower.wedgeRight_isHom n)
      (hA₁ := exteriorPower_weightSpace_sub_two_eq_bot hn)
      (hC₁ := exteriorPower_weightSpace_sub_two_eq_bot hn)
      (hA₂ := exteriorPower_weightSpace_sub_two_eq_bot hn)
      (hC₂ := exteriorPower_weightSpace_sub_two_eq_bot hn)
      hTen (_root_.ExteriorAlgebra.codiff_naturality R _ n)
      (_root_.ExteriorAlgebra.wedgeRight_naturality R _ n).symm
    have hTop := TensorProduct.topWeightSpaceEquiv_natural
      (exteriorPower_subOne_hasWeightBound_sub_three (V := V) hn3)
      (trivialTensorStd_hasWeightBound 1)
      (exteriorPower_subOne_hasWeightBound_sub_three (V := W) hn3)
      (trivialTensorStd_hasWeightBound 1) hgExt hgM
    have hCongr : (TensorProduct.congr
          (exteriorPower.weightSpaceSubTwoEquiv (R := R) (V := W) (m := n - 1) (by omega))
          (trivialTensorStdOne_topWeightEquiv R W)).toLinearMap ∘ₗ
        TensorProduct.map
          ((_root_.exteriorPower.map (n - 1)
            ((Trivial.map R g).rTensor (StandardModule R 1))).restrict
              (fun _ hv => hgExt.mapsTo_weightSpace hv))
          (((Trivial.map R g).rTensor (StandardModule R 1)).restrict
              (fun _ hv => hgM.mapsTo_weightSpace hv)) =
        TensorProduct.map (TensorProduct.map (_root_.exteriorPower.map (n - 2) g) g) g ∘ₗ
        (TensorProduct.congr
          (exteriorPower.weightSpaceSubTwoEquiv (R := R) (V := V) (m := n - 1) (by omega))
          (trivialTensorStdOne_topWeightEquiv R V)).toLinearMap := by
      change TensorProduct.map _ _ ∘ₗ TensorProduct.map _ _ =
        TensorProduct.map _ _ ∘ₗ TensorProduct.map _ _
      rw [← TensorProduct.map_comp, ← TensorProduct.map_comp,
        exteriorPower.weightSpaceSubTwoEquiv_natural (R := R) (m := n - 1) (by omega) g,
        trivialTensorStdOne_topWeightEquiv_natural g]
      rfl
    refine LinearMap.ext fun x => ?_
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      exteriorF_weightSpaceSubTwoEquiv, hn3, ↓reduceDIte, LinearEquiv.trans_apply]
    have h1 : Submodule.weightSpace_homology_equiv_of_bot
        (exteriorPower.codiff_isHom (R := R) (M := Trivial W ⊗[R] StandardModule R 1) n)
        (exteriorPower.wedgeRight_isHom n) (exteriorPower_weightSpace_sub_two_eq_bot hn)
        (exteriorPower_weightSpace_sub_two_eq_bot hn)
        ((_root_.ExteriorAlgebra.exteriorFMap R
          ((Trivial.map R g).rTensor (StandardModule R 1)) n).restrict
          (fun _ hv => (ExteriorAlgebra.exteriorFMap_isHom n hgM).mapsTo_weightSpace hv) x) =
        fTen.restrict (fun _ hv => hTen.mapsTo_weightSpace hv)
          (Submodule.weightSpace_homology_equiv_of_bot
            (exteriorPower.codiff_isHom (R := R) (M := Trivial V ⊗[R] StandardModule R 1) n)
            (exteriorPower.wedgeRight_isHom n) (exteriorPower_weightSpace_sub_two_eq_bot hn)
            (exteriorPower_weightSpace_sub_two_eq_bot hn) x) :=
      LinearMap.congr_fun hSub x
    have h2 : ∀ y,
        LinearEquiv.ofEq _ _ (congrArg _ (show ((n - 2 : ℕ) : ℤ) = (((n - 3) + 1 : ℕ) : ℤ) by
          omega)) (fTen.restrict (fun _ hv => hTen.mapsTo_weightSpace hv) y) =
        fTen.restrict (fun _ hv => hTen.mapsTo_weightSpace hv)
          (LinearEquiv.ofEq _ _ (congrArg _ (show ((n - 2 : ℕ) : ℤ) = (((n - 3) + 1 : ℕ) : ℤ) by
            omega)) y) :=
      fun _ => Subtype.ext rfl
    have h3 : ∀ z, _ = _ := fun z => by
      simpa only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] using
        LinearMap.congr_fun hTop z
    have h4 : ∀ w, _ = _ := fun w => by
      simpa only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] using
        LinearMap.congr_fun hCongr w
    exact (congrArg (TensorProduct.congr
        (exteriorPower.weightSpaceSubTwoEquiv (R := R) (V := W) (m := n - 1) (by omega))
        (trivialTensorStdOne_topWeightEquiv R W))
      ((congrArg (TensorProduct.topWeightSpaceEquiv
          (exteriorPower_subOne_hasWeightBound_sub_three (V := W) hn3)
          (trivialTensorStd_hasWeightBound 1))
        ((congrArg (LinearEquiv.ofEq _ _ (congrArg _ (by omega))) h1).trans (h2 _))).trans
        (h3 _))).trans (h4 _)
  · have : Subsingleton ↥(⋀[R]^1 W) :=
      (show n - 1 = 1 by omega) ▸ ‹Subsingleton ↥(⋀[R]^(n - 1) W)›
    have : Subsingleton W := (_root_.exteriorPower.oneEquiv R W).symm.injective.subsingleton
    exact LinearMap.ext fun _ => Subsingleton.elim _ _

/-- Underlying element of `(exteriorPower.weightSpaceEquivBidegree m j).symm z`. -/
@[simp] theorem exteriorPower.weightSpaceEquivBidegree_symm_coe
    {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V] (m : ℕ) (j : Fin (m + 1))
    (z : ↥(⋀[R]^j.1 V) ⊗[R] ↥(⋀[R]^(m - j.1) V)) :
    ((exteriorPower.weightSpaceEquivBidegree (R := R) (V := V) m j).symm z :
        ↥(⋀[R]^m (Trivial V ⊗[R] StandardModule R 1))) =
      (exteriorPower.bidegreePresentation R V m).eDS.symm
        (DirectSum.lof R (Fin (m + 1)) (fun k => ↥(⋀[R]^k.1 V) ⊗[R] ↥(⋀[R]^(m - k.1) V)) j z) := by
  simp [exteriorPower.weightSpaceEquivBidegree, bidegreeWeightSpaceEquiv,
    weightSpaceEquivOfDirectSumFiber]

/-- Canonical identification of the top weight space `weightSpace (⋀[R]^m (Trivial V ⊗ L(1))) m`
with `⋀[R]^m V`, valid over any `[CommRing R]` and arbitrary `m : ℕ`. -/
noncomputable def exteriorPower.weightSpaceTopEquiv
    {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V] (m : ℕ) :
    ↥(weightSpace R ↥(⋀[R]^m (Trivial V ⊗[R] StandardModule R 1)) (m : ℤ)) ≃ₗ[R] ↥(⋀[R]^m V) :=
  ((weightSpaceCongr (show (m : ℤ) = 2 * ((Fin.last m).1 : ℤ) - (m : ℤ) by
      simp only [Fin.val_last]; ring)).trans
    (exteriorPower.weightSpaceEquivBidegree m (Fin.last m))).trans
    ((TensorProduct.congr (.refl R _)
      ((LinearEquiv.ofEq (⋀[R]^(m - m) V) (⋀[R]^0 V) (by simp)).trans
        (_root_.exteriorPower.zeroEquiv R V))).trans (TensorProduct.rid R _))

theorem exteriorPower.weightSpaceTopEquiv_symm_coe
    {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V] (m : ℕ) :
    (weightSpace R _ _).subtype ∘ₗ
        (exteriorPower.weightSpaceTopEquiv (R := R) (V := V) m).symm.toLinearMap =
      _root_.exteriorPower.map m (stdOneInl R V) := by
  refine _root_.exteriorPower.linearMap_ext (AlternatingMap.ext fun x => ?_)
  let f0 : Fin (m - m) → V := fun i => Fin.elim0 (finCongr (Nat.sub_self m) i)
  let a0 := (LinearEquiv.ofEq (⋀[R]^0 V) (⋀[R]^(m - m) V) (by simp))
    ((_root_.exteriorPower.zeroEquiv R V).symm (1 : R))
  have h0 : a0 = _root_.exteriorPower.fromTensorPower R V (m - m) (PiTensorProduct.tprod R f0) :=
    Subtype.ext <| by
      simp [a0, _root_.exteriorPower.fromTensorPower_tprod,
        _root_.exteriorPower.zeroEquiv_symm_apply,
        _root_.exteriorPower.ιMulti_apply_coe, _root_.ExteriorAlgebra.ιMulti_apply]
  have hm := (exteriorPower.bidegreePresentation R V m).hmatch (Fin.last m) x f0
  simp only [LinearMap.compAlternatingMap_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    _root_.Submodule.coe_subtype, exteriorPower.weightSpaceTopEquiv, LinearEquiv.symm_trans_apply,
    weightSpaceCongr, LinearEquiv.ofEq_symm, LinearEquiv.coe_ofEq_apply,
    exteriorPower.weightSpaceEquivBidegree_symm_coe, TensorProduct.congr_symm,
    LinearEquiv.refl_symm]
  rw [show (TensorProduct.rid R ↥(⋀[R]^((Fin.last m).1) V)).symm
      (_root_.exteriorPower.ιMulti R m x) = _root_.exteriorPower.ιMulti R m x ⊗ₜ[R] (1 : R) from
      rfl,
    TensorProduct.congr_tmul, LinearEquiv.refl_apply, LinearEquiv.symm_trans_apply,
    LinearEquiv.ofEq_symm, ← _root_.exteriorPower.fromTensorPower_tprod]
  dsimp only [a0] at h0
  rw [h0]
  exact hm.trans <| by
    simp only [exteriorPower.bidegreePresentation, _root_.exteriorPower.fromTensorPower_tprod,
      _root_.exteriorPower.map_apply_ιMulti, stdOneInl]
    exact congrArg (_root_.exteriorPower.ιMulti R m) (funext fun i => by
      simp only [Fin.val_last, finCongr_apply, coe_comp, LinearEquiv.coe_coe, coe_inl,
        Function.comp_apply, EmbeddingLike.apply_eq_iff_eq, Fin.append, Fin.addCases,
        Fin.val_cast, i.is_lt, ↓reduceDIte]
      exact congrArg (fun j => (x j, (0 : V))) (Fin.ext rfl))

theorem exteriorPower.weightSpaceSubTwoEquiv_symm_tmul_coe
    {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V] {m : ℕ} (hm : 2 ≤ m) (v : V) :
    (weightSpace R _ _).subtype ∘ₗ
        (exteriorPower.weightSpaceSubTwoEquiv (R := R) (V := V) hm).symm.toLinearMap ∘ₗ
        (TensorProduct.mk R _ V).flip v =
      _root_.ExteriorAlgebra.wedgeRight R _ m ∘ₗ
        (TensorProduct.mk R _ _).flip (stdOneInr R V v) ∘ₗ
        _root_.exteriorPower.map (m - 1) (stdOneInl R V) := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  refine _root_.exteriorPower.linearMap_ext (AlternatingMap.ext fun x => ?_)
  let a1 := (LinearEquiv.ofEq (⋀[R]^1 V) (⋀[R]^(k + 1 - k) V) (by simp))
    ((_root_.exteriorPower.oneEquiv R V).symm v)
  have h1 : a1 = _root_.exteriorPower.fromTensorPower R V (k + 1 - k)
      (PiTensorProduct.tprod R fun _ => v) :=
    Subtype.ext <| by
      simp [a1, _root_.exteriorPower.fromTensorPower_tprod,
        _root_.exteriorPower.oneEquiv_symm_apply,
        _root_.exteriorPower.ιMulti_apply_coe, _root_.ExteriorAlgebra.ιMulti_apply]
  have hmatch := (exteriorPower.bidegreePresentation R V (k + 1)).hmatch ⟨k, by omega⟩ x
    (fun _ : Fin (k + 1 - k) => v)
  simp only [LinearMap.compAlternatingMap_apply, LinearMap.comp_apply, LinearMap.flip_apply,
    TensorProduct.mk_apply, LinearEquiv.coe_toLinearMap, _root_.Submodule.coe_subtype,
    exteriorPower.weightSpaceSubTwoEquiv, LinearEquiv.symm_trans_apply, LinearEquiv.coe_ofEq_apply,
    TensorProduct.congr_symm, TensorProduct.congr_tmul, LinearEquiv.refl_symm,
    LinearEquiv.refl_apply, LinearEquiv.ofEq_symm]
  rw [exteriorPower.weightSpaceEquivBidegree_symm_coe]
  change (exteriorPower.bidegreePresentation R V (k + 1)).eDS.symm
      (DirectSum.lof R _ _ ⟨k, by omega⟩ (_root_.exteriorPower.ιMulti R k x ⊗ₜ[R] a1)) = _
  rw [← _root_.exteriorPower.fromTensorPower_tprod, h1]
  exact hmatch.trans <| by
    simp only [exteriorPower.bidegreePresentation, _root_.exteriorPower.fromTensorPower_tprod,
      _root_.exteriorPower.map_apply_ιMulti]
    change _ = _root_.ExteriorAlgebra.wedgeRight R _ (k + 1)
      (_root_.exteriorPower.ιMulti R k (stdOneInl R V ∘ x) ⊗ₜ[R] stdOneInr R V v)
    rw [_root_.ExteriorAlgebra.wedgeRight_ιMulti R k]
    exact congrArg (_root_.exteriorPower.ιMulti R (k + 1)) <| funext <| Fin.lastCases
      (by simp [stdOneInr, Fin.append, Fin.addCases])
      fun j => by
        simp only [stdOneInl, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.inl_apply,
          finCongr_apply, Fin.snoc_castSucc, Function.comp_apply, Fin.append, Fin.addCases,
          Fin.val_cast, Fin.val_castSucc, j.is_lt, ↓reduceDIte]
        exact congrArg (fun a => (trivialTensorStdOneEquiv R V).symm (x a, (0 : V))) (Fin.ext rfl)

end SubTwoWeight

end DistSl2
