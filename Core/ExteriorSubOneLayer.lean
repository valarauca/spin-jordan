/-
Copyright (c) 2026 Spin-Jordan Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Core.ExteriorLayerParity
import ForMathlib.LinearAlgebra.End.DualLayer
import ForMathlib.RepresentationTheory.SL2.ExteriorVolumeWeight

/-!
# Theorem 8 Step 5a: `dim V = p - 1` Layer-Parity Reduction to `Core.exteriorHSl`

1. `Core.exteriorHSl R V` and `Core.exteriorHSlMap R g` over arbitrary `[CommRing R]` and finite
   free `V`: canonical `sl(V) ⊗ V` subquotient `(ker trId ⊓ ker ev) ⧸ im(f)`, ready for
   `endTensorSwap`-splitting into symmetric and alternating parts.
2. `Core.exteriorF_isTopWeightRegular` and `Core.exteriorF_bottomLayerSubTwoEquivHSl` (+ `_natural`
   with explicit `LinearMap.det g.toLinearMap • exteriorHSlMap R g` for all `g : V ≃ₗ[R] V`) over
   arbitrary `[CommRing R]` with `3 ≤ n`, `(n : R) = 0`, `IsUnit ((n - 1)! : R)`, and a volume form
   `ω : ↥(⋀[R]^(n - 1) V) ≃ₗ[R] R`.
3. `Core.hasLayerParity_exteriorF_tensor_two_of_finrank_sub_one_iff`: Step 5a headline criterion
   reducing `c = 2` layer parity of `exteriorF K (V ⊗ J_2) p` when `dim V = p - 1` (`p ≠ 2`) to
   `HasParity p (Core.exteriorHSlMap K g - 1) δ`.
-/

open LinearMap Module Module.End
open DistSl2 (Trivial StandardModule)
open ExteriorAlgebra (exteriorF exteriorFMap)
open scoped TensorProduct

namespace Core

/-- Canonical `sl(V) ⊗ V` subquotient `(ker trId ⊓ ker ev) ⧸ im(endTensorSymId)` over an arbitrary
`[CommRing R]`, invariant under `endTensorSwap` for `+1`/`-1` splitting. -/
abbrev exteriorHSl (R V : Type*) [CommRing R] [AddCommGroup V] [Module R V]
    [Module.Free R V] [Module.Finite R V] : Type _ :=
  ↥(LinearMap.ker (endTensorTrId R V) ⊓ LinearMap.ker (endTensorEv R V)) ⧸
    (LinearMap.range (endTensorSymId R V)).submoduleOf
      (LinearMap.ker (endTensorTrId R V) ⊓ LinearMap.ker (endTensorEv R V))

variable {V : Type*} [AddCommGroup V]

/-- Functorial endomorphism of `Core.exteriorHSl R V` induced by `g : V ≃ₗ[R] V`. -/
noncomputable def exteriorHSlMap (R : Type*) [CommRing R] [Module R V]
    [Module.Free R V] [Module.Finite R V] (g : V ≃ₗ[R] V) : Module.End R (exteriorHSl R V) :=
  Submodule.subquotientMap (endTensorConj g)
    (fun z ⟨hz1, hz2⟩ => ⟨LinearMap.mem_ker.mpr <| by
        rw [← LinearMap.comp_apply, endTensorTrId_comp_conj, LinearMap.comp_apply,
          LinearMap.mem_ker.mp hz1, map_zero],
      LinearMap.mem_ker.mpr <| by
        rw [← LinearMap.comp_apply, endTensorEv_comp_conj, LinearMap.comp_apply,
          LinearMap.mem_ker.mp hz2, map_zero]⟩)
    (fun _ ⟨_, v, hv⟩ => ⟨g v, by
      rw [← hv, ← LinearMap.comp_apply, endTensorConj_comp_symId]; rfl⟩)

section HSlFunctoriality

variable {R W : Type*} [CommRing R] [Module R V] [Module.Free R V] [Module.Finite R V]
  [AddCommGroup W] [Module R W] [Module.Free R W] [Module.Finite R W]

/-- Functorial equivalence `exteriorHSl R V ≃ₗ[R] exteriorHSl R W` induced by `e : V ≃ₗ[R] W`. -/
noncomputable def exteriorHSlEquiv (e : V ≃ₗ[R] W) : exteriorHSl R V ≃ₗ[R] exteriorHSl R W := by
  let E : Module.End R V ⊗[R] V ≃ₗ[R] Module.End R W ⊗[R] W := TensorProduct.congr e.conj e
  have htr : endTensorTrId R W ∘ₗ E.toLinearMap = e.toLinearMap ∘ₗ endTensorTrId R V :=
    TensorProduct.ext' fun A v => by simp [E, LinearMap.trace_conj']
  have hev : endTensorEv R W ∘ₗ E.toLinearMap = e.toLinearMap ∘ₗ endTensorEv R V :=
    TensorProduct.ext' fun A v => by simp [E, LinearEquiv.conj_apply]
  have hsym : E.toLinearMap ∘ₗ endTensorSymId R V = endTensorSymId R W ∘ₗ e.toLinearMap :=
    LinearMap.ext fun v => (endTensorEquivHom R W).injective <| LinearMap.ext fun u => by
      have hE : ∀ z, endTensorEquivHom R W (E z) =
          TensorProduct.map e.toLinearMap e.toLinearMap ∘ₗ
            endTensorEquivHom R V z ∘ₗ e.symm.toLinearMap := fun z =>
        TensorProduct.inductionOn z
          (fun A w => LinearMap.ext fun x => by simp [E, LinearEquiv.conj_apply])
          (fun _ _ h₁ h₂ => by simp only [map_add, LinearMap.add_comp, LinearMap.comp_add, h₁, h₂])
      simp [hE]
  let eKer : ↥(LinearMap.ker (endTensorTrId R V) ⊓ LinearMap.ker (endTensorEv R V)) ≃ₗ[R]
      ↥(LinearMap.ker (endTensorTrId R W) ⊓ LinearMap.ker (endTensorEv R W)) :=
    submoduleEquivOfMapsTo E
      (fun z ⟨h1, h2⟩ => ⟨LinearMap.mem_ker.mpr <| by
          rw [← LinearMap.comp_apply, htr, LinearMap.comp_apply, LinearMap.mem_ker.mp h1, map_zero],
        LinearMap.mem_ker.mpr <| by
          rw [← LinearMap.comp_apply, hev, LinearMap.comp_apply, LinearMap.mem_ker.mp h2,
            map_zero]⟩)
      (fun w ⟨h1, h2⟩ => ⟨LinearMap.mem_ker.mpr <| e.injective <| by
          have h := LinearMap.congr_fun htr (E.symm w)
          simpa [LinearMap.mem_ker.mp h1] using h.symm,
        LinearMap.mem_ker.mpr <| e.injective <| by
          have h := LinearMap.congr_fun hev (E.symm w)
          simpa [LinearMap.mem_ker.mp h2] using h.symm⟩)
  refine Submodule.Quotient.equiv _ _ eKer ?_
  ext ⟨w, hw⟩
  simp only [Submodule.submoduleOf, Submodule.mem_map, Submodule.mem_comap, Submodule.coe_subtype,
    LinearMap.mem_range, LinearEquiv.coe_toLinearMap]
  constructor
  · rintro ⟨⟨z, _⟩, ⟨v, hv⟩, hzw⟩
    refine ⟨e v, ?_⟩
    have hv' : endTensorSymId R V v = z := hv
    have hEq : E z = w := congrArg Subtype.val hzw
    rw [← hEq, ← hv']
    exact (LinearMap.congr_fun hsym v).symm
  · rintro ⟨u, hu⟩
    refine ⟨⟨E.symm w, (eKer.symm ⟨w, hw⟩).2⟩, ⟨e.symm u, E.injective ?_⟩,
      Subtype.ext (E.apply_symm_apply w)⟩
    rw [E.apply_symm_apply, ← hu]
    simpa [LinearMap.comp_apply] using LinearMap.congr_fun hsym (e.symm u)

theorem exteriorHSlEquiv_natural (e : V ≃ₗ[R] W) (g : V ≃ₗ[R] V) (h : W ≃ₗ[R] W)
    (he : e.toLinearMap ∘ₗ g.toLinearMap = h.toLinearMap ∘ₗ e.toLinearMap) :
    (exteriorHSlEquiv e).toLinearMap ∘ₗ exteriorHSlMap R g =
      exteriorHSlMap R h ∘ₗ (exteriorHSlEquiv e).toLinearMap := by
  have hconj : (TensorProduct.congr e.conj e).toLinearMap ∘ₗ endTensorConj g =
      endTensorConj h ∘ₗ (TensorProduct.congr e.conj e).toLinearMap :=
    TensorProduct.ext' fun A v => by
      have hhe : ∀ x, e (g x) = h (e x) := fun x => LinearMap.congr_fun he x
      have hhe' : ∀ y, g.symm (e.symm y) = e.symm (h.symm y) := fun y =>
        e.injective <| h.injective <| by
          rw [← hhe, g.apply_symm_apply, e.apply_symm_apply, e.apply_symm_apply, h.apply_symm_apply]
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, endTensorConj,
        TensorProduct.map_tmul, TensorProduct.congr_tmul, hhe]
      congr 1
      ext y
      simp [LinearEquiv.conj_apply, hhe, hhe']
  refine LinearMap.ext fun q => Submodule.Quotient.induction_on _ q fun z => ?_
  exact congrArg Submodule.Quotient.mk (Subtype.ext (LinearMap.congr_fun hconj z.1))

end HSlFunctoriality

/-- Symmetric (`+1`) part of `Core.exteriorHSl R V`. -/
abbrev exteriorHSlSym (R V : Type*) [CommRing R] [AddCommGroup V] [Module R V]
    [Module.Free R V] [Module.Finite R V] : Type _ :=
  ↥(LinearMap.ker (endTensorEvSwapKer R V 1)) ⧸
    ((LinearMap.range (endTensorSymId R V)).submoduleOf (endTensorSwapKer R V 1)).submoduleOf
      (LinearMap.ker (endTensorEvSwapKer R V 1))

/-- Conjugation endomorphism on `Core.exteriorHSlSym R V` induced by `g : V ≃ₗ[R] V`. -/
noncomputable def exteriorHSlSymMap (R : Type*) [CommRing R] [Module R V]
    [Module.Free R V] [Module.Finite R V] (g : V ≃ₗ[R] V) : Module.End R (exteriorHSlSym R V) :=
  Submodule.mapQ _ _ (endTensorConjKerEvSwapKer R V 1 g) fun z ⟨v, hv⟩ =>
    ⟨g v, by
      have hv' : endTensorSymId R V v = z.1.1 := hv
      change endTensorSymId R V (g v) = endTensorConj g z.1.1
      rw [← hv', ← LinearMap.comp_apply, endTensorConj_comp_symId]; rfl⟩

/-- Canonical `+1`/`-1` splitting `exteriorHSl R V ≃ₗ[R] exteriorHSlSym R V × ker (ev|_{E_-})`
over any `[CommRing R]` with `IsUnit (2 : R)` (no `trace id = -1` hypothesis required). -/
noncomputable def exteriorHSlSplitEquiv (R V : Type*) [CommRing R] [AddCommGroup V] [Module R V]
    [Module.Free R V] [Module.Finite R V] (h2 : IsUnit (2 : R)) :
    exteriorHSl R V ≃ₗ[R]
      exteriorHSlSym R V × ↥(LinearMap.ker (endTensorEvSwapKer R V (-1))) := by
  let eInv := involutionSplitEquiv (endTensorSwap R V).toLinearMap (endTensorSwap_swap R V) h2
  have h2inv : (↑h2.unit⁻¹ : R) * (2 : R) = 1 :=
    (congrArg ((↑h2.unit⁻¹ : R) * ·) h2.unit_spec).symm.trans h2.unit.inv_mul
  have hev_split : ∀ z ∈ LinearMap.ker (endTensorTrId R V) ⊓ LinearMap.ker (endTensorEv R V),
      endTensorEv R V (eInv z).1.1 = 0 ∧ endTensorEv R V (eInv z).2.1 = 0 := fun z ⟨h1, h2z⟩ => by
    have hsum : (eInv z).1.1 + (eInv z).2.1 = z := eInv.symm_apply_apply z
    have hp : endTensorSwap R V (eInv z).1.1 = (eInv z).1.1 :=
      sub_eq_zero.mp (LinearMap.mem_ker.mp (eInv z).1.2)
    have hm : endTensorSwap R V (eInv z).2.1 = -(eInv z).2.1 :=
      eq_neg_of_add_eq_zero_left (LinearMap.mem_ker.mp (eInv z).2.2)
    have ha : endTensorEv R V (eInv z).1.1 + endTensorEv R V (eInv z).2.1 = 0 := by
      rw [← map_add, hsum, LinearMap.mem_ker.mp h2z]
    have hb : endTensorEv R V (eInv z).1.1 - endTensorEv R V (eInv z).2.1 = 0 := by
      have htr := LinearMap.congr_fun (endTensorEv_comp_swap R V) z
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearMap.mem_ker.mp h1] at htr
      rwa [← hsum, map_add, hp, hm, map_add, map_neg, ← sub_eq_add_neg] at htr
    have h10 : endTensorEv R V (eInv z).1.1 = 0 := by
      have h20 : (2 : R) • endTensorEv R V (eInv z).1.1 = 0 := by
        rw [two_smul, ← add_add_sub_cancel (endTensorEv R V (eInv z).1.1)
          (endTensorEv R V (eInv z).1.1) (endTensorEv R V (eInv z).2.1), ha, hb, add_zero]
      simpa [smul_smul, h2inv] using congrArg ((↑h2.unit⁻¹ : R) • ·) h20
    exact ⟨h10, by simpa [h10] using ha⟩
  let toProd : ↥(LinearMap.ker (endTensorTrId R V) ⊓ LinearMap.ker (endTensorEv R V)) →ₗ[R]
      exteriorHSlSym R V × ↥(LinearMap.ker (endTensorEvSwapKer R V (-1))) :=
    { toFun := fun z =>
        (Submodule.Quotient.mk ⟨⟨(eInv z.1).1.1, LinearMap.mem_ker.mpr <| by
            rw [one_smul]; exact LinearMap.mem_ker.mp (eInv z.1).1.2⟩,
            LinearMap.mem_ker.mpr (hev_split z.1 z.2).1⟩,
         ⟨⟨(eInv z.1).2.1, LinearMap.mem_ker.mpr <| by
            rw [neg_one_smul, sub_neg_eq_add]; exact LinearMap.mem_ker.mp (eInv z.1).2.2⟩,
            LinearMap.mem_ker.mpr (hev_split z.1 z.2).2⟩)
      map_add' := fun _ _ => Prod.ext ((congrArg _ (Subtype.ext <| Subtype.ext <| by simp)).trans
        (Submodule.Quotient.mk_add _)) (Subtype.ext <| Subtype.ext <| by simp)
      map_smul' := fun _ _ => Prod.ext ((congrArg _ (Subtype.ext <| Subtype.ext <| by simp)).trans
        (Submodule.Quotient.mk_smul _ _ _)) (Subtype.ext <| Subtype.ext <| by simp) }
  have heInv_sym : ∀ w (hw : endTensorSwap R V w = w),
      (eInv w).1.1 = w ∧ (eInv w).2.1 = 0 := fun w hw => by
    have hEq : eInv w = (⟨w, LinearMap.mem_ker.mpr (sub_eq_zero.mpr hw)⟩, 0) :=
      eInv.symm.injective (by simp [eInv])
    exact ⟨congrArg (fun p => p.1.1) hEq, congrArg (fun p => p.2.1) hEq⟩
  have heInv_alt : ∀ w (hw : endTensorSwap R V w = -w),
      (eInv w).1.1 = 0 ∧ (eInv w).2.1 = w := fun w hw => by
    have hEq : eInv w = (0, ⟨w, LinearMap.mem_ker.mpr (by
        change endTensorSwap R V w + w = 0; rw [hw, neg_add_cancel])⟩) :=
      eInv.symm.injective (by simp [eInv])
    exact ⟨congrArg (fun p => p.1.1) hEq, congrArg (fun p => p.2.1) hEq⟩
  let fwd : exteriorHSl R V →ₗ[R]
      exteriorHSlSym R V × ↥(LinearMap.ker (endTensorEvSwapKer R V (-1))) :=
    Submodule.liftQ _ toProd fun z ⟨v, hv⟩ => LinearMap.mem_ker.mpr <| by
      have hv' : endTensorSymId R V v = z.1 := hv
      have hsw : endTensorSwap R V z.1 = z.1 := by
        rw [← hv']; exact (endTensorEquivHom R V).injective <| LinearMap.ext fun u => by
          simp [endTensorEquivHom_swap, add_comm]
      have hsp := heInv_sym z.1 hsw
      refine Prod.ext ?_ (Subtype.ext <| Subtype.ext hsp.2)
      exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨v, hv'.trans hsp.1.symm⟩
  have hsw_pos : ∀ x : ↥(endTensorSwapKer R V 1), endTensorSwap R V x.1 = x.1 := fun x =>
    sub_eq_zero.mp (by
      have h : endTensorSwap R V x.1 - (1 : R) • x.1 = 0 := LinearMap.mem_ker.mp x.2
      rwa [one_smul] at h)
  have hsw_neg : ∀ x : ↥(endTensorSwapKer R V (-1)), endTensorSwap R V x.1 = -x.1 := fun x =>
    eq_neg_of_add_eq_zero_left (by
      have h : endTensorSwap R V x.1 - (-1 : R) • x.1 = 0 := LinearMap.mem_ker.mp x.2
      rwa [neg_one_smul, sub_neg_eq_add] at h)
  let invL : exteriorHSlSym R V →ₗ[R] exteriorHSl R V :=
    Submodule.liftQ _
      { toFun := fun x => Submodule.Quotient.mk ⟨x.1.1,
          LinearMap.mem_ker.mpr <| by
            rw [← endTensorEv_comp_swap, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
              hsw_pos x.1]
            exact LinearMap.mem_ker.mp x.2,
          LinearMap.mem_ker.mpr (LinearMap.mem_ker.mp x.2)⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
      fun x ⟨v, hv⟩ => LinearMap.mem_ker.mpr <| (Submodule.Quotient.mk_eq_zero _).mpr ⟨v, hv⟩
  let invR : ↥(LinearMap.ker (endTensorEvSwapKer R V (-1))) →ₗ[R] exteriorHSl R V :=
    { toFun := fun x => Submodule.Quotient.mk ⟨x.1.1,
        LinearMap.mem_ker.mpr <| by
          rw [← endTensorEv_comp_swap, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
            hsw_neg x.1, map_neg, show endTensorEv R V x.1.1 = 0 from LinearMap.mem_ker.mp x.2,
            neg_zero],
        LinearMap.mem_ker.mpr (LinearMap.mem_ker.mp x.2)⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine LinearEquiv.ofLinearMap fwd (invL.coprod invR)
    (LinearMap.ext fun ⟨q, y⟩ => Submodule.Quotient.induction_on _ q fun x => ?_)
    (LinearMap.ext fun q => Submodule.Quotient.induction_on _ q fun z => ?_)
  · have hsp : (eInv (x.1.1 + y.1.1)).1.1 = x.1.1 ∧ (eInv (x.1.1 + y.1.1)).2.1 = y.1.1 := by
      rw [map_add]
      exact ⟨by simp [(heInv_sym _ (hsw_pos x.1)).1, (heInv_alt _ (hsw_neg y.1)).1],
        by simp [(heInv_sym _ (hsw_pos x.1)).2, (heInv_alt _ (hsw_neg y.1)).2]⟩
    refine Prod.ext ?_ (Subtype.ext <| Subtype.ext hsp.2)
    exact congrArg Submodule.Quotient.mk (Subtype.ext <| Subtype.ext hsp.1)
  · simp only [LinearMap.comp_apply, LinearMap.id_apply, LinearMap.coprod_apply, fwd, invL, invR,
      Submodule.liftQ_apply, toProd, LinearMap.coe_mk, AddHom.coe_mk]
    exact congrArg Submodule.Quotient.mk (Subtype.ext (eInv.symm_apply_apply z.1))

theorem exteriorHSlSplitEquiv_intertwine (R : Type*) [CommRing R] [Module R V]
    [Module.Free R V] [Module.Finite R V] (h2 : IsUnit (2 : R)) (g : V ≃ₗ[R] V) :
    (exteriorHSlSplitEquiv R V h2).toLinearMap ∘ₗ exteriorHSlMap R g =
      ((exteriorHSlSymMap R g).prodMap (endTensorConjKerEvSwapKer R V (-1) g)) ∘ₗ
        (exteriorHSlSplitEquiv R V h2).toLinearMap := by
  have hnat := involutionSplitEquiv_natural
    (τM := (endTensorSwap R V).toLinearMap) (endTensorSwap_swap R V)
    (τN := (endTensorSwap R V).toLinearMap) (endTensorSwap_swap R V) h2
    (f := endTensorConj g) (LinearMap.ext (endTensorConj_swap R V g))
  refine LinearMap.ext fun q => Submodule.Quotient.induction_on _ q fun z => ?_
  have hz := LinearMap.congr_fun hnat z.1
  exact Prod.ext
    (congrArg Submodule.Quotient.mk (Subtype.ext <| Subtype.ext (congrArg (fun p => p.1.1) hz)))
    (Subtype.ext <| Subtype.ext (congrArg (fun p => p.2.1) hz))

/-- Ring-level short exact sequence `0 → ker(ev_+) → E_+ → V → 0` for `g - 1`. -/
noncomputable def endTensorEvSymShortExact (R V : Type*) [CommRing R] [AddCommGroup V] [Module R V]
    [Module.Free R V] [Module.Finite R V] (g : V ≃ₗ[R] V) :
    ShortExact (endTensorConjKerEvSwapKer R V 1 g - 1) (endTensorConjSwapKer R V 1 g - 1)
      (g.toLinearMap - 1) where
  i := (LinearMap.ker (endTensorEvSwapKer R V 1)).subtype
  q := endTensorEvSwapKer R V 1
  injective_i := Subtype.val_injective
  surjective_q := endTensorEvSym_surjective R V
  exact := LinearMap.exact_iff.mpr (Submodule.range_subtype _).symm
  intertwine_i := LinearMap.ext fun _ => rfl
  intertwine_q := LinearMap.ext fun z => by
    change endTensorEv R V (endTensorConj g z.1 - z.1) =
      g (endTensorEv R V z.1) - endTensorEv R V z.1
    rw [map_sub, ← LinearMap.comp_apply, endTensorEv_comp_conj, LinearMap.comp_apply]
    rfl

/-- Ring-level short exact sequence `0 → V → ker(ev_+) → Core.exteriorHSlSym R V → 0` for `g - 1`
under `2 ≤ Module.finrank R V` and `LinearMap.trace R V LinearMap.id = -1`. -/
noncomputable def exteriorHSlSymShortExact (R V : Type*) [CommRing R] [AddCommGroup V] [Module R V]
    [Module.Free R V] [Module.Finite R V] (hdim : 2 ≤ Module.finrank R V)
    (htr : LinearMap.trace R V LinearMap.id = -1) (g : V ≃ₗ[R] V) :
    ShortExact (g.toLinearMap - 1) (endTensorConjKerEvSwapKer R V 1 g - 1)
      (exteriorHSlSymMap R g - 1) where
  i :=
    { toFun := fun v => ⟨⟨endTensorSymId R V v, LinearMap.mem_ker.mpr <|
          (endTensorEquivHom R V).injective <| LinearMap.ext fun u => by
            simp [endTensorEquivHom_swap, add_comm]⟩,
        LinearMap.mem_ker.mpr <| by
          change endTensorEv R V (LinearMap.id ⊗ₜ[R] v + endTensorSwapId R V v) = 0
          rw [map_add, endTensorEv_tmul, LinearMap.id_apply, endTensorEv_swapId, htr,
            neg_one_smul, add_neg_cancel]⟩
      map_add' := fun _ _ => Subtype.ext <| Subtype.ext (map_add _ _ _)
      map_smul' := fun _ _ => Subtype.ext <| Subtype.ext (map_smul _ _ _) }
  q := Submodule.mkQ _
  injective_i := fun _ _ h => endTensorSymId_injective R V hdim (congrArg (fun a => a.1.1) h)
  surjective_q := Submodule.mkQ_surjective _
  exact := LinearMap.exact_iff.mpr <| (Submodule.ker_mkQ _).trans <|
    Submodule.ext fun x => ⟨fun ⟨v, hv⟩ => ⟨v, Subtype.ext <| Subtype.ext hv⟩,
      fun ⟨v, hv⟩ => ⟨v, congrArg (fun a : ↥(LinearMap.ker (endTensorEvSwapKer R V 1)) =>
        a.1.1) hv⟩⟩
  intertwine_i := LinearMap.ext fun v => Subtype.ext <| Subtype.ext <|
    (map_sub (endTensorSymId R V) (g v) v).trans <| congrArg (· - endTensorSymId R V v)
      (LinearMap.congr_fun (endTensorConj_comp_symId R V g) v).symm
  intertwine_q := LinearMap.ext fun _ => rfl

section ExteriorSubOne

variable {R : Type*} [CommRing R] [Module R V] [Module.Free R V] [Module.Finite R V] {n : ℕ}
  (hn : 3 ≤ n) (hn0 : (n : R) = 0)
  (hfac : IsUnit (((n - 1).factorial : ℕ) : R)) (ω : ↥(⋀[R]^(n - 1) V) ≃ₗ[R] R)

private noncomputable def exteriorFTopWeightModel :
    DistSl2.TopWeightModel R (exteriorF R (Trivial V ⊗[R] StandardModule R 1) n) n
      (Nat.le_of_succ_le hn) ↥(LinearMap.ker (endTensorTrId R V)) V where
  eTop := DistSl2.ExteriorAlgebra.exteriorF_weightSpaceTopEquiv (Nat.le_of_succ_le hn) ω
  eSub := DistSl2.ExteriorAlgebra.exteriorF_weightSpaceSubTwoEquivKerTrId hn hn0 ω
  μ := (endTensorEv R V).comp (LinearMap.ker (endTensorTrId R V)).subtype
  δ := (endTensorSymId R V).codRestrict (LinearMap.ker (endTensorTrId R V)) fun v => by
    have hv : (DistSl2.ExteriorAlgebra.exteriorF_weightSpaceSubTwoEquivKerTrId hn hn0 ω
        (DistSl2.F_top R _ n (Nat.le_of_succ_le hn)
          ((DistSl2.ExteriorAlgebra.exteriorF_weightSpaceTopEquiv
            (Nat.le_of_succ_le hn) ω).symm v))).1 = endTensorSymId R V v :=
      congrArg Subtype.val (LinearMap.congr_fun
        (DistSl2.ExteriorAlgebra.exteriorF_E_F_top_eq hn hn0 ω).2 v)
    exact hv ▸ (DistSl2.ExteriorAlgebra.exteriorF_weightSpaceSubTwoEquivKerTrId hn hn0 ω _).2
  hE := (DistSl2.ExteriorAlgebra.exteriorF_E_F_top_eq hn hn0 ω).1
  hF := (DistSl2.ExteriorAlgebra.exteriorF_E_F_top_eq hn hn0 ω).2

private noncomputable def kerEvSubquotientEquivHSl :
    (↥(LinearMap.ker (exteriorFTopWeightModel hn hn0 ω).μ) ⧸
      (LinearMap.range (exteriorFTopWeightModel hn hn0 ω).δ).submoduleOf
        (LinearMap.ker (exteriorFTopWeightModel hn hn0 ω).μ)) ≃ₗ[R] exteriorHSl R V := by
  let eKer : ↥(LinearMap.ker (exteriorFTopWeightModel hn hn0 ω).μ)
      ≃ₗ[R] ↥(LinearMap.ker (endTensorTrId R V) ⊓ LinearMap.ker (endTensorEv R V)) :=
    LinearEquiv.ofLinearMap
      { toFun := fun x => ⟨x.1.1, x.1.2, LinearMap.mem_ker.mpr (LinearMap.mem_ker.mp x.2)⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
      { toFun := fun z => ⟨⟨z.1, z.2.1⟩, LinearMap.mem_ker.mpr (LinearMap.mem_ker.mp z.2.2)⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
      (LinearMap.ext fun _ => rfl) (LinearMap.ext fun _ => rfl)
  refine Submodule.Quotient.equiv _ _ eKer ?_
  ext ⟨z, hz⟩
  simp only [Submodule.submoduleOf, Submodule.mem_map, Submodule.mem_comap, Submodule.coe_subtype,
    LinearMap.mem_range, LinearEquiv.coe_toLinearMap]
  constructor
  · rintro ⟨⟨⟨w, hw⟩, _⟩, ⟨v, hv⟩, hzw⟩
    exact ⟨v, (congrArg Subtype.val hv).trans (congrArg Subtype.val hzw)⟩
  · rintro ⟨v, hv⟩
    exact ⟨⟨⟨z, hz.1⟩, LinearMap.mem_ker.mpr (LinearMap.mem_ker.mp hz.2)⟩,
      ⟨v, Subtype.ext hv⟩, rfl⟩

include hn hn0 hfac ω

/-- Ring-level `DistSl2.IsTopWeightRegular` for `exteriorF R (Trivial V ⊗ L(1)) n` under a volume
form `ω : ↥(⋀[R]^(n - 1) V) ≃ₗ[R] R` with `3 ≤ n`, `(n : R) = 0`, and `IsUnit ((n - 1)! : R)`. -/
theorem exteriorF_isTopWeightRegular :
    DistSl2.IsTopWeightRegular R (exteriorF R (Trivial V ⊗[R] StandardModule R 1) n) n := by
  have hB : DistSl2.HasWeightBound R (exteriorF R (Trivial V ⊗[R] StandardModule R 1) n) n := by
    simpa [mul_one] using DistSl2.ExteriorAlgebra.exteriorF_hasWeightBound
      (DistSl2.trivialTensorStd_hasWeightBound (R := R) (V := V) 1) (by omega : 1 ≤ n)
  have hP : DistSl2.HasWeightParity R (exteriorF R (Trivial V ⊗[R] StandardModule R 1) n) n := by
    simpa [mul_one] using DistSl2.ExteriorAlgebra.exteriorF_hasWeightParity
      (DistSl2.trivialTensorStd_hasWeightParity (R := R) (V := V) 1) (by omega : 1 ≤ n)
  refine (exteriorFTopWeightModel hn hn0 ω).isTopWeightRegular hn0 hfac hB hP ?_ ?_
  · rcases subsingleton_or_nontrivial R with _ | _
    · have := Module.subsingleton R V
      exact fun _ => ⟨0, Subsingleton.elim _ _⟩
    · have hdim : 2 ≤ Module.finrank R V := by
        rw [exteriorPower.finrank_eq_of_equiv (by omega : 1 ≤ n - 1) ω]; omega
      exact endTensorEv_kerTrId_surjective R V hdim
  · rcases subsingleton_or_nontrivial R with _ | _
    · have := Module.subsingleton R V
      exact fun _ _ _ => Subsingleton.elim _ _
    · have hdim : 2 ≤ Module.finrank R V := by
        rw [exteriorPower.finrank_eq_of_equiv (by omega : 1 ≤ n - 1) ω]; omega
      exact fun _ _ h => endTensorSymId_injective R V hdim (congrArg Subtype.val h)

/-- Canonical ring-level identification `BottomLayer (unipNilp R) (n - 2) ≃ₗ[R] exteriorHSl R V`
for `exteriorF R (Trivial V ⊗ L(1)) n` under a volume form `ω : ↥(⋀[R]^(n - 1) V) ≃ₗ[R] R`. -/
noncomputable def exteriorF_bottomLayerSubTwoEquivHSl :
    Module.End.BottomLayer
        (DistSl2.unipNilp R (M := exteriorF R (Trivial V ⊗[R] StandardModule R 1) n))
        (n - 2) ≃ₗ[R] exteriorHSl R V :=
  ((exteriorFTopWeightModel hn hn0 ω).bottomLayerSubTwoEquiv
      (exteriorF_isTopWeightRegular hn hn0 hfac ω)).trans
    (kerEvSubquotientEquivHSl hn hn0 ω)

/-- Naturality of `exteriorF_bottomLayerSubTwoEquivHSl` for every `g : V ≃ₗ[R] V`, carrying the
explicit determinant factor `LinearMap.det g.toLinearMap • exteriorHSlMap R g`. -/
theorem exteriorF_bottomLayerSubTwoEquivHSl_natural (g : V ≃ₗ[R] V) :
    (exteriorF_bottomLayerSubTwoEquivHSl hn hn0 hfac ω).toLinearMap ∘ₗ
        BottomLayer.map
          ((exteriorFMap_rTensor_isHom (R := R) (V := V) g.toLinearMap 1 n).map_unipNilp
            (exteriorF_isTopWeightRegular hn hn0 hfac ω).hasWeightBound
            (exteriorF_isTopWeightRegular hn hn0 hfac ω).hasWeightBound) (n - 2) =
      (LinearMap.det g.toLinearMap • exteriorHSlMap R g) ∘ₗ
        (exteriorF_bottomLayerSubTwoEquivHSl hn hn0 hfac ω).toLinearMap := by
  have hker : ∀ z ∈ LinearMap.ker (exteriorFTopWeightModel hn hn0 ω).μ,
      (LinearMap.det g.toLinearMap • endTensorConjKerTrId R V g) z ∈
        LinearMap.ker (exteriorFTopWeightModel hn hn0 ω).μ :=
    fun z hz => LinearMap.mem_ker.mpr <| by
      change endTensorEv R V (LinearMap.det g.toLinearMap • endTensorConj g z.1) = 0
      rw [map_smul, ← LinearMap.comp_apply, endTensorEv_comp_conj, LinearMap.comp_apply,
        show endTensorEv R V z.1 = 0 from LinearMap.mem_ker.mp hz, map_zero, smul_zero]
  have hrange : ∀ z ∈ LinearMap.ker (exteriorFTopWeightModel hn hn0 ω).μ ⊓
        LinearMap.range (exteriorFTopWeightModel hn hn0 ω).δ,
      (LinearMap.det g.toLinearMap • endTensorConjKerTrId R V g) z ∈
        LinearMap.range (exteriorFTopWeightModel hn hn0 ω).δ :=
    fun _ ⟨_, v, hv⟩ => ⟨LinearMap.det g.toLinearMap • g v, Subtype.ext <| by
      change endTensorSymId R V (LinearMap.det g.toLinearMap • g v) =
        LinearMap.det g.toLinearMap • endTensorConj g _
      rw [map_smul, Submodule.coe_subtype, ← congrArg Subtype.val hv]
      change LinearMap.det g.toLinearMap • endTensorSymId R V (g v) =
        LinearMap.det g.toLinearMap • endTensorConj g (endTensorSymId R V v)
      rw [← LinearMap.comp_apply, endTensorConj_comp_symId]
      rfl⟩
  have hnat := (exteriorFTopWeightModel hn hn0 ω).bottomLayerSubTwoEquiv_natural
    (exteriorFTopWeightModel hn hn0 ω)
    (exteriorF_isTopWeightRegular hn hn0 hfac ω) (exteriorF_isTopWeightRegular hn hn0 hfac ω)
    (exteriorFMap_rTensor_isHom (R := R) (V := V) g.toLinearMap 1 n)
    (DistSl2.ExteriorAlgebra.exteriorF_weightSpaceSubTwoEquivKerTrId_natural hn hn0 ω g)
    hker hrange
  have hker_nat : (kerEvSubquotientEquivHSl hn hn0 ω).toLinearMap ∘ₗ
      Submodule.subquotientMap (LinearMap.det g.toLinearMap • endTensorConjKerTrId R V g)
        hker hrange =
      (LinearMap.det g.toLinearMap • exteriorHSlMap R g) ∘ₗ
        (kerEvSubquotientEquivHSl hn hn0 ω).toLinearMap :=
    LinearMap.ext fun q => Submodule.Quotient.induction_on _ q fun _ => by
      dsimp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearMap.smul_apply,
        kerEvSubquotientEquivHSl, Submodule.Quotient.equiv, Submodule.subquotientMap,
        Submodule.mapQ_apply, exteriorHSlMap]
      refine Eq.trans (congrArg Submodule.Quotient.mk ?_)
        (Submodule.Quotient.mk_smul
          ((LinearMap.range (endTensorSymId R V)).submoduleOf
            (LinearMap.ker (endTensorTrId R V) ⊓ LinearMap.ker (endTensorEv R V)))
          (LinearMap.det g.toLinearMap) _)
      exact Subtype.ext rfl
  exact trans_intertwine hnat hker_nat

end ExteriorSubOne

/-- **Theorem 8 Step 5a Criterion:** for `dim V = p - 1`, odd prime `p ≠ 2`, nilpotent `D` with
`HasParity p D δ`, and `g : V ≃ₗ[K] V` representing `1 + D`, `c = 2` layer parity of
`exteriorF K (V ⊗ J_2) p` reduces to `HasParity p (Core.exteriorHSlMap K g - 1) δ`. -/
theorem hasLayerParity_exteriorF_tensor_two_of_finrank_sub_one_iff
    {K : Type*} [Field K] [Module K V] [Module.Finite K V]
    {p δ : ℕ} [Fact p.Prime] [CharP K p] (hp : p ≠ 2) (hdim : Module.finrank K V = p - 1)
    {D : Module.End K V} (hD : IsNilpotent D) (hpar : HasParity p D δ)
    (g : V ≃ₗ[K] V) (hg : g.toLinearMap = 1 + D) :
    ExteriorFJordanLayerParity p 2 p (1 + D) (δ + 1) ↔
      HasParity p (exteriorHSlMap K g - 1) δ := by
  have hp3 : 3 ≤ p := (DistSl2.odd_prime_bounds hp).1
  have hfac : IsUnit (((p - 1).factorial : ℕ) : K) :=
    Ring.isUnit_factorial_of_lt (R := K) (by omega : p - 1 < p)
  let ω : ↥(⋀[K]^(p - 1) V) ≃ₗ[K] K :=
    exteriorPower.topBasisEquiv (Module.finBasis K V) (by simpa using hdim)
  have hreg := exteriorF_isTopWeightRegular (R := K) (V := V) hp3 (CharP.cast_eq_zero K p) hfac ω
  have hdet : LinearMap.det g.toLinearMap = 1 :=
    sub_eq_zero.mp (isNilpotent_det_sub_one_of_sub_one (by simpa [hg] using hD)).eq_zero
  have hnat :=
    (exteriorF_bottomLayerSubTwoEquivHSl_natural hp3 (CharP.cast_eq_zero K p) hfac ω g).trans
      (congrArg (· ∘ₗ (exteriorF_bottomLayerSubTwoEquivHSl hp3 (CharP.cast_eq_zero K p)
        hfac ω).toLinearMap) (by rw [hdet, one_smul] :
          LinearMap.det g.toLinearMap • exteriorHSlMap K g = exteriorHSlMap K g))
  have hparEquiv : ∀ {M Target : Type _} [AddCommGroup M] [Module K M]
      [AddCommGroup Target] [Module K Target] {N T₁ T₂ : Module.End K M}
      {h1 : T₁ ∘ₗ N = N ∘ₗ T₁} {h2 : T₂ ∘ₗ N = N ∘ₗ T₂} (hT : T₁ = T₂) {k : ℕ}
      (e : BottomLayer N k ≃ₗ[K] Target) {fTarget : Module.End K Target},
      e.toLinearMap ∘ₗ BottomLayer.map h2 k = fTarget ∘ₗ e.toLinearMap →
      (HasParity p (BottomLayer.map (intertwine_sub_one h1) k) δ ↔
        HasParity p (fTarget - 1) δ) := by
    rintro M Target _ _ _ _ N T₁ _ h1 h2 rfl k e fTarget he
    have hsub : BottomLayer.map (intertwine_sub_one h1) k = BottomLayer.map h2 k - 1 :=
      LinearMap.ext fun z => Submodule.Quotient.induction_on _ z fun ⟨_, _⟩ => rfl
    exact hsub ▸ hasParity_iff_of_equiv e (intertwine_sub_one_iff.mpr he)
  refine (hasLayerParity_exteriorF_c2_iff_of_principalFinranks hp hD hpar
    hreg.hasPrincipalLayerFinranks).trans ?_
  have hT : exteriorFMap K ((Trivial.map K (1 + D)).rTensor (StandardModule K 1)) p =
      exteriorFMap K ((Trivial.map K g.toLinearMap).rTensor (StandardModule K 1)) p :=
    congrArg (fun f : Module.End K V =>
      exteriorFMap K ((Trivial.map K f).rTensor (StandardModule K 1)) p) hg.symm
  exact hparEquiv
    (h1 := (exteriorFMap_rTensor_isHom (R := K) (V := V) (1 + D) 1 p).map_unipNilp
      hreg.hasWeightBound hreg.hasWeightBound)
    hT (exteriorF_bottomLayerSubTwoEquivHSl hp3 (CharP.cast_eq_zero K p) hfac ω) hnat

end Core
