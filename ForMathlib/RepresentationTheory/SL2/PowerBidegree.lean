/-
Copyright (c) 2026 Spin-Jordan Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ForMathlib.LinearAlgebra.ExteriorAlgebra.ShearLayer
import ForMathlib.RepresentationTheory.SL2.CasimirBlock
import ForMathlib.RepresentationTheory.SL2.CasimirCoinvariant
import ForMathlib.RepresentationTheory.SL2.ExteriorPower

/-!
# Bidegree Weight-Space, `shearEnd`, and `c = 2` Layer-Finrank Identifications on `Trivial V ⊗ L(b)`

1. `DistSl2.bidegreeWeightSpaceEquiv` (bundled via `DistSl2.BidegreePresentation`, delegating to
   `DistSl2.weightSpaceEquivOfDirectSumFiber`).
2. Instantiations for `TruncatedSymmetricAlgebra` and `exteriorPower`, plus
   `trivialTensorJordanEquiv` and `trivialTensorStd_hasWeight*`.
3. `c = 2` layer-finrank and Casimir-block vanishing bridge:
   `finrank_c2_layers_of_regularComulShear`, `casimir_c2_blocks_subsingleton`
   (via `StandardModule.subsingleton_bottomLayer_tensor`), and
   `TruncatedSymmetricAlgebra.c2_coinvariants_quot`.
-/

open scoped DirectSum TensorProduct

namespace DistSl2

section BidegreeMatching

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]

theorem trivialTensorStdOneEquiv_symm_mem_weightSpace (v : V) (k : Fin 2) :
    (trivialTensorStdOneEquiv R V).symm (if k = 0 then (v, 0) else (0, v)) ∈
      weightSpace R (Trivial V ⊗[R] StandardModule R 1) (1 - 2 * (k.1 : ℤ)) := by
  have heq : (trivialTensorStdOneEquiv R V).symm (if k = 0 then (v, 0) else (0, v)) =
      Trivial.equiv R V v ⊗ₜ[R] StandardModule.single R 1 k 1 :=
    (trivialTensorStdOneEquiv R V).injective <| by
      rw [LinearEquiv.apply_symm_apply]
      fin_cases k <;>
        simp [trivialTensorStdOneEquiv, Module.End.tensorFinTwoEquivProd,
          StandardModule.equiv_single]
  rw [heq]
  have h0 : Trivial.equiv R V v ∈ weightSpace R (Trivial V) 0 := by
    change _ ∈ (if (0 : ℤ) = 0 then ⊤ else ⊥)
    simp
  simpa using TensorProduct.tmul_mem_weightSpace h0 (StandardModule.single_mem_weightSpace R 1 k 1)

/-- Canonical `V`-linear identification of the top weight space (`weight 1`) of
`Trivial V ⊗ L(1)` with `V`, valid over any `[CommRing R]`. -/
noncomputable def trivialTensorStdOne_topWeightEquiv (R V : Type*) [CommRing R]
    [AddCommGroup V] [Module R V] :
    ↥(weightSpace R (Trivial V ⊗[R] StandardModule R 1) 1) ≃ₗ[R] V where
  toFun x := (trivialTensorStdOneEquiv R V x.1).1
  map_add' _ _ := by simp
  map_smul' _ _ := by simp
  invFun v := ⟨(trivialTensorStdOneEquiv R V).symm (v, 0), by
    simpa using trivialTensorStdOneEquiv_symm_mem_weightSpace (R := R) v 0⟩
  left_inv x := Subtype.ext <| by
    let e := trivialTensorStdOneEquiv R V
    have hsplit : x.1 = e.symm ((e x.1).1, 0) + e.symm (0, (e x.1).2) := by
      rw [← map_add, Prod.mk_add_mk, add_zero, zero_add, LinearEquiv.symm_apply_apply]
    have h1 : e.symm ((e x.1).1, 0) ∈ weightSpace R _ 1 := by
      simpa [e] using trivialTensorStdOneEquiv_symm_mem_weightSpace (R := R) (e x.1).1 0
    have h2 : e.symm (0, (e x.1).2) ∈ weightSpace R _ (-1) := by
      simpa [e] using trivialTensorStdOneEquiv_symm_mem_weightSpace (R := R) (e x.1).2 1
    have hp := congrArg (weightProj R 1) hsplit
    rw [weightProj_apply_of_mem x.2, map_add, weightProj_apply_of_mem h1,
      weightProj_apply_of_ne (by decide : (1 : ℤ) ≠ -1) h2, add_zero] at hp
    exact hp.symm
  right_inv v := by simp

theorem trivialTensorStdOne_topWeightEquiv_natural {W : Type*} [AddCommGroup W] [Module R W]
    (g : V →ₗ[R] W) :
    (trivialTensorStdOne_topWeightEquiv R W).toLinearMap ∘ₗ
        ((Trivial.map R g).rTensor (StandardModule R 1)).restrict
          (fun _ hv => (TensorProduct.map_isHom (Trivial.map_isHom g) IsHom.id).mapsTo_weightSpace
            hv) =
      g ∘ₗ (trivialTensorStdOne_topWeightEquiv R V).toLinearMap :=
  LinearMap.ext fun x => congrArg Prod.fst <|
    LinearMap.congr_fun (trivialTensorStdOneEquiv_rTensor g) x.1

/-- Bundled bidegree direct-sum presentation of a degree-`n` graded-power `DistSl2Module` `W` on
`Trivial V ⊗ L(1)` with equivariant tensor-power surjections `q` and `qV`. -/
structure BidegreePresentation (R V W : Type*) [CommRing R] [AddCommGroup V] [Module R V]
    [AddCommGroup W] [Module R W] [DistSl2Module R W] (n : ℕ) (G : ℕ → Type*)
    [∀ m, AddCommGroup (G m)] [∀ m, Module R (G m)] where
  eDS : W ≃ₗ[R] ⨁ j : Fin (n + 1), G j.1 ⊗[R] G (n - j.1)
  q : (⨂[R] _ : Fin n, Trivial V ⊗[R] StandardModule R 1) →ₗ[R] W
  hq : IsHom R q
  qV : ∀ m, (⨂[R] _ : Fin m, V) →ₗ[R] G m
  hqV : ∀ m, Function.Surjective (qV m)
  hmatch : ∀ (k : Fin (n + 1)) (x : Fin k.1 → V) (y : Fin (n - k.1) → V),
    eDS.symm (DirectSum.lof R (Fin (n + 1)) (fun j => G j.1 ⊗[R] G (n - j.1)) k
        (qV k.1 (PiTensorProduct.tprod R x) ⊗ₜ[R] qV (n - k.1) (PiTensorProduct.tprod R y))) =
      q (PiTensorProduct.tprod R fun i : Fin n => (trivialTensorStdOneEquiv R V).symm
        (Fin.append (fun a => (x a, (0 : V))) (fun b => ((0 : V), y b))
          (finCongr (Nat.add_sub_of_le (Nat.lt_succ_iff.mp k.2)).symm i)))

/-- Unified bidegree weight-space equivalence for any degree-`n` graded-power functor `W` on
`Trivial V ⊗ L(1)` equipped with a `BidegreePresentation`. -/
noncomputable def bidegreeWeightSpaceEquiv {W : Type*} [AddCommGroup W] [Module R W]
    [DistSl2Module R W] {n : ℕ} {G : ℕ → Type*} [∀ m, AddCommGroup (G m)] [∀ m, Module R (G m)]
    (P : BidegreePresentation R V W n G) (j : Fin (n + 1)) :
    ↥(weightSpace R W (2 * (j.1 : ℤ) - (n : ℤ))) ≃ₗ[R] G j.1 ⊗[R] G (n - j.1) := by
  let wt : Fin (n + 1) → ℤ := fun k => 2 * (k.1 : ℤ) - (n : ℤ)
  have hmem : ∀ (k : Fin (n + 1)) (z : G k.1 ⊗[R] G (n - k.1)),
      P.eDS.symm (DirectSum.lof R _ _ k z) ∈ weightSpace R W (wt k) := fun k z => by
    refine TensorProduct.inductionOn z (fun a b => ?_) (fun _ _ ha hb => by
      rw [map_add, map_add]
      exact add_mem ha hb)
    obtain ⟨u, rfl⟩ := P.hqV k.1 a
    obtain ⟨w, rfl⟩ := P.hqV (n - k.1) b
    refine PiTensorProduct.induction_on u (fun r₁ x => ?_) (fun _ _ ha hb => by
      simp only [map_add, TensorProduct.add_tmul] at ha hb ⊢
      exact add_mem ha hb)
    refine PiTensorProduct.induction_on w (fun r₂ y => ?_) (fun _ _ ha hb => by
      simp only [map_add, TensorProduct.tmul_add] at ha hb ⊢
      exact add_mem ha hb)
    simp only [map_smul, TensorProduct.tmul_smul, ← TensorProduct.smul_tmul']
    refine (weightSpace R W _).smul_mem r₂ ((weightSpace R W _).smul_mem r₁ ?_)
    rw [P.hmatch k x y]
    refine P.hq.mapsTo_weightSpace ?_
    let eFin := finCongr (Nat.add_sub_of_le (Nat.lt_succ_iff.mp k.2)).symm
    let p : Fin n → ℤ := fun i => if (eFin i).1 < k.1 then 1 else -1
    have hsum : ∑ i : Fin n, p i = wt k := by
      rw [← Equiv.sum_comp eFin.symm p, Fin.sum_univ_add]
      have h1 : ∑ a : Fin k.1, p (eFin.symm (Fin.castAdd (n - k.1) a)) = (k.1 : ℤ) := by
        simp [p, eFin, Fin.is_lt]
      have h2 : ∑ b : Fin (n - k.1), p (eFin.symm (Fin.natAdd k.1 b)) = -((n - k.1 : ℕ) : ℤ) := by
        simp [p, eFin]
      rw [h1, h2, Nat.cast_sub (Nat.lt_succ_iff.mp k.2)]
      dsimp only [wt]
      ring
    rw [← hsum]
    refine PiTensorProduct.tprod_mem_weightSpace p _ fun i => ?_
    dsimp only [p]
    split_ifs with hi
    · rw [show eFin i = Fin.castAdd (n - k.1) ⟨(eFin i).1, hi⟩ from Fin.ext rfl, Fin.append_left]
      simpa using trivialTensorStdOneEquiv_symm_mem_weightSpace (R := R) (x ⟨(eFin i).1, hi⟩) 0
    · rw [show eFin i = Fin.natAdd k.1 ⟨(eFin i).1 - k.1, by omega⟩ from Fin.ext (by dsimp; omega),
        Fin.append_right]
      simpa using trivialTensorStdOneEquiv_symm_mem_weightSpace (R := R)
        (y ⟨(eFin i).1 - k.1, by omega⟩) 1
  have hsub : Subsingleton { k : Fin (n + 1) // wt k = wt j } :=
    ⟨fun a b => Subtype.ext <| Fin.ext (by have := a.2; have := b.2; dsimp only [wt] at *; omega)⟩
  let j₀ : { k : Fin (n + 1) // wt k = wt j } := ⟨j, rfl⟩
  let eFib : (⨁ d : { k : Fin (n + 1) // wt k = wt j }, G d.1.1 ⊗[R] G (n - d.1.1)) ≃ₗ[R]
      G j.1 ⊗[R] G (n - j.1) :=
    LinearEquiv.ofLinearMap (DirectSum.component R _ _ j₀)
      (DirectSum.lof R _ (fun d : { k : Fin (n + 1) // wt k = wt j } => G d.1.1 ⊗[R] G (n - d.1.1))
        j₀)
      (LinearMap.ext fun _ => by simp)
      (DirectSum.linearMap_ext R fun d => LinearMap.ext fun x => by
        obtain rfl : d = j₀ := Subsingleton.elim d j₀
        simp)
  exact (weightSpaceEquivOfDirectSumFiber P.eDS wt hmem (wt j)).trans eFib

/-- Naturality of `bidegreeWeightSpaceEquiv` across any `Dist(SL₂)`-homomorphism intertwining
two `BidegreePresentation`s on direct-sum summand `j`. -/
theorem bidegreeWeightSpaceEquiv_natural {V' W₁ W₂ : Type*}
    [AddCommGroup V'] [Module R V']
    [AddCommGroup W₁] [Module R W₁] [DistSl2Module R W₁]
    [AddCommGroup W₂] [Module R W₂] [DistSl2Module R W₂]
    {n : ℕ} {G₁ G₂ : ℕ → Type*}
    [∀ m, AddCommGroup (G₁ m)] [∀ m, Module R (G₁ m)]
    [∀ m, AddCommGroup (G₂ m)] [∀ m, Module R (G₂ m)]
    (P₁ : BidegreePresentation R V W₁ n G₁) (P₂ : BidegreePresentation R V' W₂ n G₂)
    (j : Fin (n + 1)) {f : W₁ →ₗ[R] W₂} (hf : IsHom R f)
    {h : G₁ j.1 ⊗[R] G₁ (n - j.1) →ₗ[R] G₂ j.1 ⊗[R] G₂ (n - j.1)}
    (he : ∀ z, f (P₁.eDS.symm (DirectSum.lof R _ _ j z)) =
      P₂.eDS.symm (DirectSum.lof R _ _ j (h z))) :
    (bidegreeWeightSpaceEquiv P₂ j).toLinearMap ∘ₗ
        f.restrict (p := weightSpace R W₁ _) (q := weightSpace R W₂ _)
          (fun _ hv => hf.mapsTo_weightSpace hv) =
      h ∘ₗ (bidegreeWeightSpaceEquiv P₁ j).toLinearMap := by
  refine LinearMap.ext fun x => ?_
  obtain ⟨z, rfl⟩ := (bidegreeWeightSpaceEquiv P₁ j).symm.surjective x
  have h1 : (f.restrict (p := weightSpace R W₁ _) (q := weightSpace R W₂ _)
      (fun _ hv => hf.mapsTo_weightSpace hv)) ((bidegreeWeightSpaceEquiv P₁ j).symm z) =
      (bidegreeWeightSpaceEquiv P₂ j).symm (h z) := Subtype.ext <| by
    simpa [bidegreeWeightSpaceEquiv, weightSpaceEquivOfDirectSumFiber] using he z
  simp [h1]

/-- Bidegree weight-space equivalence for `TruncSym^n(Trivial V ⊗ L(1))`. -/
noncomputable def TruncatedSymmetricAlgebra.weightSpaceEquivBidegree {n : ℕ} (hn : n ≠ 0)
    (hchoose : ∀ k, 0 < k → k < n → (n.choose k : R) = 0) (j : Fin (n + 1)) :
    letI := TruncatedSymmetricAlgebra.distSl2ModuleOfChooseEqZero
      (R := R) (M := Trivial V ⊗[R] StandardModule R 1) hn hchoose
    ↥(weightSpace R ↥(_root_.TruncatedSymmetricAlgebra.homogeneousSubmodule R n
        (Trivial V ⊗[R] StandardModule R 1) n) (2 * (j.1 : ℤ) - (n : ℤ))) ≃ₗ[R]
      _root_.TruncatedSymmetricAlgebra.homogeneousSubmodule R n V j.1 ⊗[R]
        _root_.TruncatedSymmetricAlgebra.homogeneousSubmodule R n V (n - j.1) := by
  let _ := TruncatedSymmetricAlgebra.distSl2ModuleOfChooseEqZero
    (R := R) (M := Trivial V ⊗[R] StandardModule R 1) hn hchoose
  have := _root_.TruncatedSymmetricAlgebra.isCoideal_truncIdeal_of_choose_eq_zero R n (V × V) hn
    hchoose
  let eM := trivialTensorStdOneEquiv R V
  refine bidegreeWeightSpaceEquiv
    { eDS := (_root_.TruncatedSymmetricAlgebra.mapDegEquiv n eM n).trans
        (_root_.TruncatedSymmetricAlgebra.prodHomogeneousEquiv R n V V n)
      q := _root_.TruncatedSymmetricAlgebra.mkDeg R n _ n ∘ₗ
        _root_.SymmetricAlgebra.fromTensorPower R _ n
      hq := (TruncatedSymmetricAlgebra.mkDeg_isHom (R := R)
          (M := Trivial V ⊗[R] StandardModule R 1) hn hchoose).comp
        (SymmetricAlgebra.fromTensorPower_isHom n)
      qV := fun m => _root_.TruncatedSymmetricAlgebra.mkDeg R n V m ∘ₗ
        _root_.SymmetricAlgebra.fromTensorPower R V m
      hqV := fun m => (_root_.TruncatedSymmetricAlgebra.mkDeg_surjective R n V m).comp
        (_root_.SymmetricAlgebra.fromTensorPower_surjective R V m)
      hmatch := fun k x y => Subtype.ext <| by
        change _root_.TruncatedSymmetricAlgebra.map R n eM.symm.toLinearMap
            (((_root_.TruncatedSymmetricAlgebra.prodHomogeneousEquiv R n V V n).symm
              (DirectSum.lof R _ _ k _)).1) = _
        rw [_root_.TruncatedSymmetricAlgebra.prodHomogeneousEquiv,
          GradedAlgebra.GradedProdSplitting.homogeneousEquiv,
          GradedAlgebra.coe_gradedTensorEquiv_symm_lof_tmul]
        simp only [_root_.TruncatedSymmetricAlgebra.prodSplitting, ← AlgEquiv.toLinearEquiv_symm,
          AlgEquiv.coe_toLinearEquiv, _root_.TruncatedSymmetricAlgebra.prodEquiv_symm_tmul,
          map_mul, LinearMap.comp_apply, _root_.TruncatedSymmetricAlgebra.coe_mkDeg_apply,
          _root_.SymmetricAlgebra.coe_fromTensorPower_tprod, map_prod,
          _root_.TruncatedSymmetricAlgebra.mk_ι, _root_.TruncatedSymmetricAlgebra.map_ι]
        conv_rhs =>
          rw [← Equiv.prod_comp (finCongr (Nat.add_sub_of_le (Nat.lt_succ_iff.mp k.2)).symm).symm,
            Fin.prod_univ_add]
        congr 1 <;>
          exact Finset.prod_congr rfl fun _ _ => by simp [eM, Fin.append_left, Fin.append_right] }
    j

/-- Bidegree direct-sum presentation of `⋀^n(Trivial V ⊗ L(1))`. -/
noncomputable def exteriorPower.bidegreePresentation (R V : Type*) [CommRing R]
    [AddCommGroup V] [Module R V] (n : ℕ) :
    BidegreePresentation R V ↥(⋀[R]^n (Trivial V ⊗[R] StandardModule R 1)) n
      (fun m => ↥(⋀[R]^m V)) := by
  let eM := trivialTensorStdOneEquiv R V
  exact
    { eDS := (_root_.exteriorPower.mapEquiv n eM).trans
        (ExteriorAlgebra.prodHomogeneousEquiv R V V n)
      q := _root_.exteriorPower.fromTensorPower R _ n
      hq := exteriorPower.fromTensorPower_isHom n
      qV := fun m => _root_.exteriorPower.fromTensorPower R V m
      hqV := fun m => _root_.exteriorPower.fromTensorPower_surjective m
      hmatch := fun k x y => Subtype.ext <| by
        change ExteriorAlgebra.map eM.symm.toLinearMap
            ((ExteriorAlgebra.prodHomogeneousEquiv R V V n).symm (DirectSum.lof R _ _ k _)).1 = _
        rw [ExteriorAlgebra.prodHomogeneousEquiv,
          GradedAlgebra.GradedProdSplitting.homogeneousEquiv,
          GradedAlgebra.coe_gradedTensorEquiv_symm_lof_tmul]
        simp only [ExteriorAlgebra.prodSplitting, ExteriorAlgebra.prodLinearEquiv_symm_tmul,
          _root_.exteriorPower.fromTensorPower_tprod, _root_.exteriorPower.ιMulti_apply_coe,
          ExteriorAlgebra.ιMulti_apply, map_mul, ← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map,
          map_list_prod, List.map_ofFn, Function.comp_def]
        rw [← List.prod_append, ← List.ofFn_fin_append]
        congr 1
        refine List.ext_getElem (by simpa using Nat.add_sub_of_le (Nat.lt_succ_iff.mp k.2))
          fun idx h1 h2 => ?_
        simp only [List.length_ofFn] at h1 h2
        simp only [List.getElem_ofFn]
        by_cases hlt : idx < k.1
        · simp [eM, Fin.append, Fin.addCases, hlt]
        · have hidx : k.1 + (idx - k.1) = idx := Nat.add_sub_of_le (not_lt.mp hlt)
          have hL : (⟨idx, h1⟩ : Fin (k.1 + (n - k.1))) =
              Fin.natAdd k.1 ⟨idx - k.1, by omega⟩ := Fin.ext hidx.symm
          have hR : finCongr (Nat.add_sub_of_le (Nat.lt_succ_iff.mp k.2)).symm ⟨idx, h2⟩ =
              Fin.natAdd k.1 ⟨idx - k.1, by omega⟩ := Fin.ext hidx.symm
          rw [hL, hR, Fin.append_right, Fin.append_right]
          simp [eM] }

/-- Bidegree weight-space equivalence for `⋀^n(Trivial V ⊗ L(1))`. -/
noncomputable def exteriorPower.weightSpaceEquivBidegree (n : ℕ) (j : Fin (n + 1)) :
    ↥(weightSpace R ↥(⋀[R]^n (Trivial V ⊗[R] StandardModule R 1))
        (2 * (j.1 : ℤ) - (n : ℤ))) ≃ₗ[R]
      (⋀[R]^j.1 V) ⊗[R] (⋀[R]^(n - j.1) V) :=
  bidegreeWeightSpaceEquiv (exteriorPower.bidegreePresentation R V n) j

/-- Canonical equivalence `Trivial V ⊗ L(b) ≃ₗ[R] V ⊗ (Fin (b + 1) → R)` intertwining
`1 + unipNilp` with `(JordanBlock.unip R (b + 1)).lTensor V` and `Trivial.map f ⊗ id` with
`f ⊗ id`, valid over any `[CommRing R]` in which `b!` is a unit. -/
noncomputable def trivialTensorJordanEquiv (R V : Type*) [CommRing R]
    [AddCommGroup V] [Module R V] {b : ℕ} (hb : IsUnit ((b.factorial : ℕ) : R)) :
    (Trivial V ⊗[R] StandardModule R b) ≃ₗ[R] (V ⊗[R] (Fin (b + 1) → R)) :=
  TensorProduct.congr (Trivial.equiv R V).symm (StandardModule.jordanEquiv hb).symm

theorem trivialTensorJordanEquiv_one_add_unipNilp {b : ℕ}
    (hb : IsUnit ((b.factorial : ℕ) : R)) :
    (trivialTensorJordanEquiv R V hb).toLinearMap ∘ₗ
        (1 + unipNilp R (M := Trivial V ⊗[R] StandardModule R b)) =
      (JordanBlock.unip R (b + 1)).lTensor V ∘ₗ (trivialTensorJordanEquiv R V hb).toLinearMap :=
  TensorProduct.ext' fun u x => by
    have hu := LinearMap.congr_fun
      (Module.End.symm_comp_eq_comp_symm (StandardModule.jordanEquiv_intertwine_unip hb)).symm x
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearMap.add_apply,
      Module.End.one_apply] at hu
    simp only [trivialTensorJordanEquiv, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      LinearMap.add_apply, Module.End.one_apply,
      unipNilp_trivial_tensor (StandardModule.hasWeightBound R b), LinearMap.lTensor_tmul,
      ← TensorProduct.tmul_add, TensorProduct.congr_tmul, hu]

theorem trivialTensorJordanEquiv_rTensor {W : Type*} [AddCommGroup W] [Module R W]
    {b : ℕ} (hb : IsUnit ((b.factorial : ℕ) : R)) (f : V →ₗ[R] W) :
    (trivialTensorJordanEquiv R W hb).toLinearMap ∘ₗ
        (Trivial.map R f).rTensor (StandardModule R b) =
      f.rTensor (Fin (b + 1) → R) ∘ₗ (trivialTensorJordanEquiv R V hb).toLinearMap :=
  TensorProduct.ext' fun _ _ => by simp [trivialTensorJordanEquiv, Trivial.map]

theorem trivialTensorStd_hasWeightBound (b : ℕ) :
    HasWeightBound R (Trivial V ⊗[R] StandardModule R b) b := by
  simpa using TensorProduct.hasWeightBound (R := R) (M₁ := Trivial V) Trivial.hasWeightBound
    (StandardModule.hasWeightBound R b)

theorem trivialTensorStd_hasWeightParity (b : ℕ) :
    HasWeightParity R (Trivial V ⊗[R] StandardModule R b) b := by
  simpa using TensorProduct.hasWeightParity (R := R) (M₁ := Trivial V) Trivial.hasWeightParity
    (StandardModule.hasWeightParity R b)

end BidegreeMatching

section C2FunctorBridge

/-- Transfers `GradedAlgebra.IsRegularComulShear` top-two-layer finrank identities to
`HasPrincipalLayerFinranks` via bidegree weight-space equivalences. -/
theorem finrank_c2_layers_of_regularComulShear {K : Type*} {A QProd : Type v} {Q : Type*} [Field K]
    [Ring A] [Algebra K A] {𝒜 : ℕ → _root_.Submodule K A} [GradedAlgebra 𝒜]
    {Δ : A →ₗ[K] A ⊗[K] A} {p : ℕ}
    [AddCommGroup Q] [Module K Q] [DistSl2Module K Q]
    [AddCommGroup QProd] [Module K QProd] [Module.Finite K (𝒜 p)]
    [Module.Finite K (𝒜 (p - 1))] [Module.Finite K (𝒜 1)]
    {eDS : QProd ≃ₗ[K] ⨁ k : Fin (p + 1), GradedAlgebra.antidiagPiece 𝒜 p k}
    {shear : Module.End K QProd} {ε : K}
    (hReg : GradedAlgebra.IsRegularComulShear 𝒜 Δ eDS shear ε)
    {eProd : Q ≃ₗ[K] QProd}
    (heProd : eProd.toLinearMap ∘ₗ unipNilp K (M := Q) = shear ∘ₗ eProd.toLinearMap)
    (eBideg : ∀ j : Fin (p + 1),
      ↥(weightSpace K Q (2 * (j.1 : ℤ) - (p : ℤ))) ≃ₗ[K] 𝒜 j.1 ⊗[K] 𝒜 (p - j.1)) :
    HasPrincipalLayerFinranks (M := Q) p (unipNilp K (M := Q)) := by
  have hp : 2 ≤ p := hReg.shearExp.two_le
  have hwt_p : Module.finrank K (weightSpace K Q (p : ℤ)) = Module.finrank K (𝒜 p) :=
    (((LinearEquiv.ofEq _ _ (congrArg (weightSpace K Q)
        (show (p : ℤ) = 2 * ((Fin.last p).1 : ℤ) - (p : ℤ) by
          simp only [Fin.val_last]
          ring))).trans
      (eBideg (Fin.last p))).trans
      (GradedAlgebra.antidiagLastEquiv 𝒜 hReg.primGen.zero_eq_one p)).finrank_eq
  have hwt_sub2 : Module.finrank K (weightSpace K Q ((p - 2 : ℕ) : ℤ)) =
      Module.finrank K (𝒜 (p - 1) ⊗[K] 𝒜 1) :=
    (((LinearEquiv.ofEq _ _ (congrArg (weightSpace K Q)
        (show ((p - 2 : ℕ) : ℤ) = 2 * ((⟨p - 1, by omega⟩ : Fin (p + 1)).1 : ℤ) - (p : ℤ) by
          dsimp
          omega))).trans
      (eBideg ⟨p - 1, by omega⟩)).trans (GradedAlgebra.antidiagSubOneEquiv 𝒜 hp)).finrank_eq
  refine ⟨?_, ?_⟩
  · rw [(Module.End.BottomLayer.equiv eProd heProd (p - 1)).finrank_eq,
      hReg.finrank_bottomLayer_sub_one (Module.rank_lt_aleph0 K _), hwt_p, two_mul]
  · rw [(Module.End.BottomLayer.equiv eProd heProd (p - 2)).finrank_eq, hwt_p, hwt_sub2, two_mul,
      ← add_assoc]
    exact hReg.finrank_bottomLayer_sub_two_add (GradedAlgebra.SubOnePresentation.self 𝒜 Δ p)
      (Module.rank_lt_aleph0 K _)

/-- Casimir-block bottom-layer vanishing for any finite-dimensional `DistSl2Module K M` on
`[-p, p]` with odd parity and `HasPrincipalLayerFinranks`, using `[CommRing R]`
`StandardModule.subsingleton_bottomLayer_tensor`. -/
theorem casimir_c2_blocks_subsingleton {K M : Type*} [Field K] [AddCommGroup M] [Module K M]
    [Module.Finite K M] [DistSl2Module K M] {p : ℕ} [Fact p.Prime] [CharP K p] (hp : p ≠ 2)
    (hB : HasWeightBound K M p) (hpar : HasWeightParity K M p)
    (hfin : HasPrincipalLayerFinranks (M := M) p (unipNilp K (M := M))) :
    (∀ k : Finset.Icc 1 ((p - 1) / 2), 2 ≤ k.1 → ∀ j ≠ p - 2 * k.1,
      Subsingleton (Module.End.BottomLayer (unipNilp K (M := casimirBlock K M k.1)) j)) ∧
    (∀ k : Finset.Icc 1 ((p - 1) / 2), k.1 = 1 → ∀ j ∉ ({p - 2, p - 1} : Finset ℕ),
      Subsingleton (Module.End.BottomLayer (unipNilp K (M := casimirBlock K M k.1)) j)) ∧
    (∀ j < p - 1, Even j → Subsingleton (Module.End.BottomLayer (unipNilp K (M := M)) j)) := by
  classical
  obtain ⟨hp3, hpodd⟩ := odd_prime_bounds hp
  let L (k : ℕ) (j : ℕ) := Module.End.BottomLayer (unipNilp K (M := casimirBlock K M k)) j
  have hBk_sub : ∀ k : Finset.Icc 1 ((p - 1) / 2), 2 ≤ k.1 → ∀ j ≠ p - 2 * k.1,
      Subsingleton (L k.1 j) := by
    intro k hk2 j hj
    obtain ⟨ek⟩ := casimir_block_isotypic (R := K) (M := M) hp hB hpar hk2 (Finset.mem_Icc.mp k.2).2
    have := StandardModule.subsingleton_bottomLayer_tensor (R := K)
      (V := ↥(weightSpace K (casimirBlock K M k.1) ((p - 2 * k.1 : ℕ) : ℤ)))
      (Ring.isUnit_factorial_of_lt (R := K) (show p - 2 * k.1 < p by omega)) hj
    exact (ek.bottomLayerEquiv (StandardModule.hasWeightBound K _) j).injective.subsingleton
  let ePi := casimirBlockPiEquiv hp hB hpar
  have heU := casimirBlockPiEquiv_unipNilp hp hB hpar
  have : ∀ k : Finset.Icc 1 ((p - 1) / 2), Module.Finite K (casimirBlock K M k.1) := fun k =>
    (inferInstance : Module.Finite K ↥(casimirBlock K M k.1).toSubmodule)
  let k1 : Finset.Icc 1 ((p - 1) / 2) := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
  have hfin_k1 : ∀ j, j = p - 1 ∨ j = p - 2 →
      Module.finrank K (L 1 j) =
        Module.finrank K (Module.End.BottomLayer (unipNilp K (M := M)) j) :=
    fun j hj => by
      have : ∀ k : Finset.Icc 1 ((p - 1) / 2), Module.Finite K (L k.1 j) :=
        fun _ => Module.Finite.quotient K _
      rw [((Module.End.BottomLayer.equiv ePi heU j).trans
          (Module.End.BottomLayer.piEquiv _ j)).finrank_eq,
        Module.finrank_pi_fintype, Finset.sum_eq_single k1]
      · intro k _ hk
        have hk2 : 2 ≤ k.1 := by
          have := (Finset.mem_Icc.mp k.2).1
          have hne : k.1 ≠ 1 := fun h => hk (Subtype.ext h)
          omega
        have := hBk_sub k hk2 j (by omega)
        exact Module.finrank_zero_of_subsingleton
      · intro hnot
        exact absurd (Finset.mem_univ k1) hnot
  let eB1 : casimirBlock K M 1 ≃ₗ[K] ↥((casimir K (M := M)).maxGenEigenspace (1 : K)) :=
    LinearEquiv.ofEq _ _ (by simp [casimirBlock, Submodule.maxGenEigenspace])
  let NB1 : Module.End K ↥((casimir K (M := M)).maxGenEigenspace (1 : K)) :=
    eB1.toLinearMap ∘ₗ unipNilp K (M := casimirBlock K M 1) ∘ₗ eB1.symm.toLinearMap
  have heB1 : eB1.toLinearMap ∘ₗ unipNilp K (M := casimirBlock K M 1) = NB1 ∘ₗ eB1.toLinearMap :=
    LinearMap.ext fun x => by simp [NB1]
  have hB1_fin : HasPrincipalLayerFinranks (M := M) p NB1 :=
    ⟨by rw [← (Module.End.BottomLayer.equiv eB1 heB1 (p - 1)).finrank_eq,
        hfin_k1 (p - 1) (Or.inl rfl), hfin.1],
     by rw [← (Module.End.BottomLayer.equiv eB1 heB1 (p - 2)).finrank_eq,
        hfin_k1 (p - 2) (Or.inr rfl), hfin.2]⟩
  have hB1_sub : ∀ j ∉ ({p - 2, p - 1} : Finset ℕ), Subsingleton (L 1 j) := fun j hj => by
    have := (casimir_principalBlock_subsingleton_bottomLayer hp hB hpar NB1 hB1_fin).1 j hj
    exact (Module.End.BottomLayer.equiv eB1 heB1 j).injective.subsingleton
  refine ⟨hBk_sub, fun k hk1 j hj => by rw [hk1]; exact hB1_sub j hj, fun j hj hje => ?_⟩
  obtain ⟨m, rfl⟩ := hje
  have : ∀ k : Finset.Icc 1 ((p - 1) / 2), Subsingleton (L k.1 (m + m)) := fun k => by
    have hk_mem := Finset.mem_Icc.mp k.2
    by_cases hk1 : k.1 = 1
    · rw [hk1]
      refine hB1_sub (m + m) ?_
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      omega
    · exact hBk_sub k (by omega) (m + m) (by omega)
  exact ((Module.End.BottomLayer.equiv ePi heU (m + m)).trans
    (Module.End.BottomLayer.piEquiv _ (m + m))).injective.subsingleton

/-- Ring-level `c = 2` coinvariant quotient presentation of `TruncSym^p(Trivial V ⊗ L(1))` whose
kernel lies in the principal Casimir block `maxGenEigenspace 1`. -/
theorem TruncatedSymmetricAlgebra.c2_coinvariants_quot {R V : Type*} [CommRing R]
    [AddCommGroup V] [Module R V] {p : ℕ} [Fact p.Prime] [CharP R p] (hp : p ≠ 2) :
    let M := Trivial V ⊗[R] StandardModule R 1
    let ρU := (Representation.trivial R (Equiv.Perm (Fin p)) R).charTwist
      (1 : Equiv.Perm (Fin p) →* Rˣ)
    let ρ := (PiTensorProduct.reindexRepresentation R M (Fin p)).tprod ρU
    ∃ q : Representation.Coinvariants ρ →ₗ[R]
        ↥(_root_.TruncatedSymmetricAlgebra.homogeneousSubmodule R p M p),
      (Function.Surjective q ∧ IsHom R q ∧
        LinearMap.ker q ≤ (casimir R).maxGenEigenspace (1 : R)) ∧
      ∀ g : Module.End R V,
        q ∘ₗ Representation.Coinvariants.map _ _
            ((trivialMapTensorIntertwining g).rTensor ρU) =
          _root_.TruncatedSymmetricAlgebra.mapDeg R p ((Trivial.map R g).rTensor _) p ∘ₗ q := by
  intro M ρU ρ
  have hS : GradedAlgebra.IsShearExponent R p := .of_prime R p
  let ρM := PiTensorProduct.reindexRepresentation R M (Fin p)
  let e2 := Representation.Coinvariants.tprodCharTwistEquiv ρM (1 : Equiv.Perm (Fin p) →* Rˣ)
  let e3 : Representation.Coinvariants (ρM.charTwist 1) ≃ₗ[R] Representation.Coinvariants ρM :=
    Representation.Coinvariants.congr
      (Representation.Equiv.mk (LinearEquiv.refl R _) fun σ => LinearMap.ext fun z => by simp)
  let e3Sym := e3.trans (_root_.SymmetricAlgebra.coinvariantsEquivHomogeneous R M p)
  let eSym := e2.trans e3Sym
  have he3Sym_hom : IsHom R e3Sym.toLinearMap :=
    IsHom.of_surjective_comp (q := Representation.Coinvariants.mk (ρM.charTwist 1))
      (q' := _root_.SymmetricAlgebra.fromTensorPower R M p)
      (Representation.Coinvariants.mk_surjective _) (coinvariants_mk_isHom (ρM.charTwist 1) _)
      (SymmetricAlgebra.fromTensorPower_isHom p) IsHom.id (LinearMap.ext fun _ => rfl)
  have heSym_hom : IsHom R eSym.toLinearMap :=
    he3Sym_hom.comp (coinvariantsTprodCharTwistEquiv_isHom ρM
      (fun σ => PiTensorProduct.reindex_isHom σ) 1)
  let mkP := _root_.TruncatedSymmetricAlgebra.mkDeg R p M p
  have hmkP_hom : IsHom R mkP :=
    TruncatedSymmetricAlgebra.mkDeg_isHom (R := R) (M := M) hS.ne_zero (fun _ => hS.choose_eq_zero)
  refine ⟨mkP ∘ₗ eSym.toLinearMap, ⟨(_root_.TruncatedSymmetricAlgebra.mkDeg_surjective R p M p).comp
      eSym.surjective, hmkP_hom.comp heSym_hom, fun x hx => ?_⟩, fun g => ?_⟩
  · have hle := TruncatedSymmetricAlgebra.frobTwistSubmodule_le_principalBlock (R := R) (M := M)
      hS.ne_zero (Nat.odd_iff.mpr (DistSl2.odd_prime_bounds hp).2) (CharP.cast_eq_zero R p)
      (fun _ => hS.choose_eq_zero) (trivialTensorStd_hasWeightBound 1)
      (trivialTensorStd_hasWeightParity 1) (LinearMap.mem_ker.mp hx)
    simpa using (Module.End.maxGenEigenspaceEquivOfSurjective eSym.symm.surjective
      (Module.End.symm_comp_eq_comp_symm heSym_hom.map_casimir) (c₂ := 0) (by simp)
      (by rw [LinearEquiv.ker]; exact bot_le) ⟨eSym x, hle⟩).2
  · have heSym_mk : ∀ (t : ⨂[R] _ : Fin p, M) (r : R),
        eSym (Representation.Coinvariants.mk ρ (t ⊗ₜ[R] r)) =
          r • _root_.SymmetricAlgebra.fromTensorPower R M p t := fun t r => by
      simp [eSym, e2, e3Sym, e3, ρ, ρM, ρU, Representation.Coinvariants.tprodCharTwistEquiv,
        Representation.Coinvariants.congr, _root_.SymmetricAlgebra.coinvariantsEquivHomogeneous]
    refine Representation.Coinvariants.hom_ext <| TensorProduct.ext' fun t r => ?_
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      Representation.Coinvariants.map_mk]
    have htr : ((trivialMapTensorIntertwining g).rTensor ρU) (t ⊗ₜ[R] r) =
        PiTensorProduct.map (fun _ => (Trivial.map R g).rTensor _) t ⊗ₜ[R] r := rfl
    rw [htr, heSym_mk, heSym_mk, map_smul, map_smul, map_smul]
    congr 1
    rw [← LinearMap.comp_apply (f := _root_.SymmetricAlgebra.fromTensorPower R M p),
      ← _root_.SymmetricAlgebra.mapDeg_comp_fromTensorPower, LinearMap.comp_apply,
      ← LinearMap.comp_apply (f := mkP), ← _root_.TruncatedSymmetricAlgebra.mapDeg_comp_mkDeg,
      LinearMap.comp_apply]

end C2FunctorBridge

end DistSl2
