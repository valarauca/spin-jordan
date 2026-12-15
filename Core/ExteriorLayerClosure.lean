/-
Copyright (c) 2026 Spin-Jordan Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Core.ExpAlgInstances
import Core.ExpAlgParity
import Core.ParityClosure
import ForMathlib.LinearAlgebra.CyclicModule.TensorRegularSymmetric
import ForMathlib.LinearAlgebra.KoszulComplex.SymmetricExterior
import ForMathlib.LinearAlgebra.TruncatedSymmetricAlgebra.Comul

/-!
# Bivariate Layer-Parity Closure and Ring-Level `c = p - 1` Exterior Layer Identification

1. **Bivariate `HasLayerParity` closure (all primes `p`):**
   * `Core.GradedExpAlg.hasLayerParity_of_choose_not_dvd` and `hasLayerParity_of_prime_pow`.
   * `Core.hasLayerParity_symm_iff` (arbitrary `[Ring R]`), `Core.hasLayerParity_dualMap_iff`
     (arbitrary `[Field K]`, no `[Module.Finite]`), and basis-free bivariate Poincaré duality
     `Core.hasLayerParity_exteriorPower_poincareDual_iff`.
   * `Core.hasLayerParity_exteriorPower_all` and
     `Core.hasLayerParity_exteriorPower_of_finrank_lt_two_sq`.
   * Boundary note at `p = 2`: `HasLayerParity 2` constrains only layer `j = 0` (`c = 1`), and
     `HasParity 2 _ ε` is non-vacuous specifically when `ε` is even (asserting `2`-freeness on
     layer `0`) and tautological when `ε` is odd; for odd primes `p ≠ 2`, all non-`p`-divisible
     layers and block parities are constrained.
2. **Ring-level `c = p - 1` degree-`p` exterior layer identification (all primes `p`, including
   `p = 2`, over `[CommRing R] [Module.Free R V]` and independent universes):**
   `Core.exteriorDegP_tensor_sub_one_subsingleton_bottomLayer`,
   `Core.exteriorDegP_tensor_sub_one_bottomLayerEquiv`, `_natural` (for any `f : V₁ →ₗ[R] V₂`),
   and `Core.hasLayerParity_exteriorDegP_tensor_sub_one_iff` (non-vacuous at `p = 2`, even `ε`).
-/

open LinearMap Module Module.End
open scoped TensorProduct

namespace Core

universe u v v₁ v₂ w₁ w₂

section BivariateClosure

/-- Ring-level `HasLayerParity` invariance under `(g₁⁻¹, g₂⁻¹)` over an arbitrary `[Ring R]`
and arbitrary `p : ℕ` (requiring no `[Field]` or `[Module.Finite]`). -/
theorem hasLayerParity_symm_iff {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    {p ε : ℕ} (g₁ g₂ : M ≃ₗ[R] M) :
    HasLayerParity p (g₁.symm.toLinearMap - 1) g₂.symm.toLinearMap ε ↔
      HasLayerParity p (g₁.toLinearMap - 1) g₂.toLinearMap ε := by
  suffices hdir : ∀ (a₁ a₂ : M ≃ₗ[R] M),
      HasLayerParity p (a₁.toLinearMap - 1) a₂.toLinearMap ε →
        HasLayerParity p (a₁.symm.toLinearMap - 1) a₂.symm.toLinearMap ε from
    ⟨fun h => by simpa using hdir g₁.symm g₂.symm h, hdir g₁ g₂⟩
  intro a₁ a₂ h
  have h12 : a₂.toLinearMap ∘ₗ a₁.toLinearMap = a₁.toLinearMap ∘ₗ a₂.toLinearMap :=
    intertwine_sub_one_iff.mp h.comm
  have h21s : a₂.symm.toLinearMap ∘ₗ a₁.toLinearMap = a₁.toLinearMap ∘ₗ a₂.symm.toLinearMap :=
    symm_comp_eq_comp_symm h12
  have hcomm_s : a₂.symm.toLinearMap ∘ₗ (a₁.symm.toLinearMap - 1) =
      (a₁.symm.toLinearMap - 1) ∘ₗ a₂.symm.toLinearMap :=
    (intertwine_sub_one (symm_comp_eq_comp_symm h21s.symm)).symm
  have h21s_sub : a₂.symm.toLinearMap ∘ₗ (a₁.toLinearMap - 1) =
      (a₁.toLinearMap - 1) ∘ₗ a₂.symm.toLinearMap :=
    (intertwine_sub_one h21s.symm).symm
  refine ⟨hcomm_s, fun c hc1 hcp => ?_⟩
  let k := c - 1
  let e₁ := BottomLayer.symmSubOneEquiv a₁ k
  have hsub : ∀ {N T : Module.End R M} (hT : T ∘ₗ N = N ∘ₗ T),
      BottomLayer.map (intertwine_sub_one hT) k = BottomLayer.map hT k - 1 := fun _ =>
    LinearMap.ext fun z => Submodule.Quotient.induction_on _ z fun ⟨_, _⟩ => rfl
  have he₁ : e₁.toLinearMap ∘ₗ BottomLayer.map (intertwine_sub_one hcomm_s) k =
      BottomLayer.map (intertwine_sub_one h21s_sub) k ∘ₗ e₁.toLinearMap := by
    rw [hsub hcomm_s, hsub h21s_sub]
    exact intertwine_sub_one_iff.mpr (BottomLayer.symmSubOneEquiv_natural a₁ a₁ h21s k)
  let e₂ : BottomLayer (a₁.toLinearMap - 1) k ≃ₗ[R] BottomLayer (a₁.toLinearMap - 1) k :=
    BottomLayer.equiv a₂ h.comm k
  have hsym : e₂.symm.toLinearMap - 1 =
      BottomLayer.map (intertwine_sub_one h21s_sub) k :=
    LinearMap.ext fun z => Submodule.Quotient.induction_on _ z fun ⟨_, _⟩ => rfl
  have hfwd : e₂.toLinearMap - 1 = BottomLayer.map (intertwine_sub_one h.comm) k :=
    LinearMap.ext fun z => Submodule.Quotient.induction_on _ z fun ⟨_, _⟩ => rfl
  rw [hasParity_iff_of_equiv e₁ he₁, ← hsym]
  have hpar := h.layer_parity c hc1 hcp
  rw [← hfwd] at hpar
  refine fun r hr hpr hne => hpar r hr hpr ?_
  have hbc : blockCount (e₂.symm.toLinearMap - 1) r = blockCount (e₂.toLinearMap - 1) r := by
    rcases r with _ | r'
    · simp [blockCount]
    · simp only [blockCount, Nat.succ_ne_zero, ↓reduceIte]
      exact (BottomLayer.symmSubOneEquiv e₂ r').finrank_eq
  rwa [← hbc]

section FieldDualAndPoincare

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- Field-level `HasLayerParity` invariance under `LinearMap.dualMap` over an arbitrary `[Field K]`
and arbitrary `p : ℕ` (requiring no `[Module.Finite K V]`). -/
theorem hasLayerParity_dualMap_iff {p ε : ℕ} {N x : Module.End K V} :
    HasLayerParity p N.dualMap x.dualMap ε ↔ HasLayerParity p N x ε := by
  have hcomm_iff : x.dualMap ∘ₗ N.dualMap = N.dualMap ∘ₗ x.dualMap ↔ x ∘ₗ N = N ∘ₗ x := by
    rw [LinearMap.dualMap_comp_dualMap, LinearMap.dualMap_comp_dualMap]
    refine ⟨fun h => LinearMap.ext fun v => ?_, fun h => congrArg LinearMap.dualMap h.symm⟩
    by_contra hne
    let b := Module.Free.chooseBasis K V
    obtain ⟨i, hi⟩ : ∃ i, b.repr ((x ∘ₗ N) v - (N ∘ₗ x) v) i ≠ 0 := by
      by_contra hall
      push Not at hall
      exact sub_ne_zero.mpr hne (b.repr.injective (Finsupp.ext fun i => (hall i).trans (by simp)))
    exact hi <| by
      change (b.coord i) ((x ∘ₗ N) v - (N ∘ₗ x) v) = 0
      rw [map_sub, sub_eq_zero]
      exact (LinearMap.congr_fun (LinearMap.congr_fun h (b.coord i)) v).symm
  have hdual_sub : (x - 1).dualMap = x.dualMap - 1 :=
    LinearMap.ext fun φ => LinearMap.ext fun v => by simp
  have hlayer : ∀ (hcomm : x ∘ₗ N = N ∘ₗ x) (c : ℕ),
      HasParity p (BottomLayer.map (intertwine_sub_one (hcomm_iff.mpr hcomm)) (c - 1)) (ε + c - 1) ↔
        HasParity p (BottomLayer.map (intertwine_sub_one hcomm) (c - 1)) (ε + c - 1) := by
    intro hcomm c
    let k := c - 1
    have hnat : (BottomLayer.dualEquiv N k).toLinearMap ∘ₗ
          BottomLayer.map (intertwine_sub_one (hcomm_iff.mpr hcomm)) k =
        (BottomLayer.map (intertwine_sub_one hcomm) k).dualMap ∘ₗ
          (BottomLayer.dualEquiv N k).toLinearMap := by
      have hcomm_sub : (x - 1).dualMap ∘ₗ N.dualMap = N.dualMap ∘ₗ (x - 1).dualMap := by
        rw [hdual_sub]
        exact intertwine_sub_one (hcomm_iff.mpr hcomm)
      rw [show BottomLayer.map (intertwine_sub_one (hcomm_iff.mpr hcomm)) k =
            BottomLayer.map hcomm_sub k from
          LinearMap.ext fun z => Submodule.Quotient.induction_on _ z fun ⟨φ, _⟩ =>
            congrArg Submodule.Quotient.mk (Subtype.ext (LinearMap.congr_fun hdual_sub.symm φ))]
      exact BottomLayer.dualEquiv_natural (intertwine_sub_one hcomm) k
    rw [hasParity_iff_of_equiv (BottomLayer.dualEquiv N k) hnat]
    have hbc : ∀ r, blockCount (BottomLayer.map (intertwine_sub_one hcomm) k).dualMap r =
        blockCount (BottomLayer.map (intertwine_sub_one hcomm) k) r := fun r => by
      cases r with
      | zero => simp [blockCount]
      | succ r' => simpa [blockCount] using finrank_bottomLayer_dualMap _ r'
    exact ⟨fun h r hr hpr hne => h r hr hpr (hbc r ▸ hne),
      fun h r hr hpr hne => h r hr hpr ((hbc r).symm ▸ hne)⟩
  exact ⟨fun h => ⟨hcomm_iff.mp h.comm, fun c hc1 hcp =>
      (hlayer (hcomm_iff.mp h.comm) c).mp (h.layer_parity c hc1 hcp)⟩,
    fun h => ⟨hcomm_iff.mpr h.comm, fun c hc1 hcp =>
      (hlayer h.comm c).mpr (h.layer_parity c hc1 hcp)⟩⟩

/-- Basis-free bivariate Poincaré duality for `HasLayerParity` over an arbitrary `[Field K]` and
arbitrary `p : ℕ` whenever `det g₁ = det g₂ = 1`. -/
theorem hasLayerParity_exteriorPower_poincareDual_iff [Module.Finite K V]
    {p k l ε : ℕ} (hkl : k + l = Module.finrank K V) (g₁ g₂ : V ≃ₗ[K] V)
    (hdet₁ : LinearMap.det g₁.toLinearMap = 1) (hdet₂ : LinearMap.det g₂.toLinearMap = 1) :
    HasLayerParity p (exteriorPower.map k g₁.toLinearMap - 1)
        (exteriorPower.map k g₂.toLinearMap) ε ↔
      HasLayerParity p (exteriorPower.map l g₁.toLinearMap - 1)
        (exteriorPower.map l g₂.toLinearMap) ε := by
  let vol : ↥(⋀[K]^(Module.finrank K V) V) ≃ₗ[K] K :=
    exteriorPower.topBasisEquiv (Module.finBasis K V) (Fintype.card_fin _)
  let e := exteriorPower.poincareDualEquiv vol hkl
  have hdual_sub : (exteriorPower.map l g₁.symm.toLinearMap - 1).dualMap =
      (exteriorPower.map l g₁.symm.toLinearMap).dualMap - 1 :=
    LinearMap.ext fun φ => LinearMap.ext fun v => by simp
  have hg₁ : e.toLinearMap ∘ₗ (exteriorPower.map k g₁.toLinearMap - 1) =
      (exteriorPower.map l g₁.symm.toLinearMap - 1).dualMap ∘ₗ e.toLinearMap := by
    have hnat := exteriorPower.poincareDualEquiv_natural vol hkl g₁
    rw [hdet₁, one_smul] at hnat
    rw [hdual_sub]
    exact intertwine_sub_one_iff.mpr hnat
  have hg₂ : e.toLinearMap ∘ₗ exteriorPower.map k g₂.toLinearMap =
      (exteriorPower.map l g₂.symm.toLinearMap).dualMap ∘ₗ e.toLinearMap := by
    simpa [hdet₂] using exteriorPower.poincareDualEquiv_natural vol hkl g₂
  rw [hasLayerParity_iff_of_equiv e hg₁ hg₂, hasLayerParity_dualMap_iff]
  have heq : ∀ g : V ≃ₗ[K] V, (exteriorPower.mapEquiv l g).symm.toLinearMap =
      exteriorPower.map l g.symm.toLinearMap := fun g =>
    LinearMap.ext fun y => (exteriorPower.mapEquiv l g).injective <| by
      rw [LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply,
        ← LinearEquiv.coe_toLinearMap, exteriorPower.mapEquiv_toLinearMap, ← comp_apply,
        ← exteriorPower.map_comp, LinearEquiv.comp_coe, LinearEquiv.symm_trans_self,
        LinearEquiv.refl_toLinearMap, exteriorPower.map_id, id_apply]
  simpa only [exteriorPower.mapEquiv_toLinearMap, heq] using
    hasLayerParity_symm_iff (p := p) (ε := ε)
      (exteriorPower.mapEquiv l g₁) (exteriorPower.mapEquiv l g₂)

end FieldDualAndPoincare

section CharPClosure

variable {K : Type u} [Field K] {p : ℕ} [Fact p.Prime] [CharP K p]
variable {V : Type u} [AddCommGroup V] [Module K V] [Module.Finite K V]
variable {D x : Module.End K V}

section ExteriorAll

variable {δ : ℕ} (hD : D ^ p = 0) (hx : IsNilpotent (x - 1))
  (heven : Even (Module.finrank K V * (δ + 1)))
include hD hx heven

/-- Basis-free all-degree bivariate exterior layer-parity closure for any `[Module.Finite K V]`
and all primes `p`. At `p = 2`, non-vacuous specifically when `m * (δ + 1) + 1` is even. -/
theorem hasLayerParity_exteriorPower_all
    (hpow : ∀ j, 2 * p ^ j ≤ Module.finrank K V →
      HasLayerParity p (exteriorPower.map (p ^ j) (1 + D) - 1) (exteriorPower.map (p ^ j) x)
        (p ^ j * (δ + 1) + 1)) :
    ∀ m, HasLayerParity p (exteriorPower.map m (1 + D) - 1) (exteriorPower.map m x)
      (m * (δ + 1) + 1) := by
  intro m
  have hlow : ∀ r, 2 * r ≤ Module.finrank K V →
      HasLayerParity p (exteriorPower.map r (1 + D) - 1) (exteriorPower.map r x)
        (r * (δ + 1) + 1) := fun r hr => by
    have h := (exteriorExpAlg K).hasLayerParity_of_prime_pow (δ := δ) (m := r) hD hx fun j hj => by
      rw [exteriorExpAlg_map, exteriorExpAlg_map]
      exact hpow j (by omega)
    rwa [exteriorExpAlg_map, exteriorExpAlg_map] at h
  by_cases hgt : Module.finrank K V < m
  · have := exteriorPower.subsingleton_of_finrank_lt (R := K) hgt
    exact ⟨LinearMap.ext fun _ => Subsingleton.elim _ _, fun _ _ _ => HasParity.of_subsingleton _⟩
  · by_cases hhalf : 2 * m ≤ Module.finrank K V
    · exact hlow m hhalf
    · have hmd : m ≤ Module.finrank K V := not_lt.mp hgt
      have mkAut : ∀ (y : Module.End K V), IsNilpotent (y - 1) →
          ∃ g : V ≃ₗ[K] V, g.toLinearMap = y ∧ LinearMap.det g.toLinearMap = 1 := fun y hy => by
        obtain ⟨u, hu⟩ := hy.isUnit_one_add
        have hyu : (u : Module.End K V) = y := by simpa [add_sub_cancel] using hu
        refine ⟨LinearEquiv.ofLinearMap y (↑u⁻¹ : Module.End K V)
          (hyu ▸ u.mul_inv) (hyu ▸ u.inv_mul), rfl,
          sub_eq_zero.mp (isNilpotent_det_sub_one_of_sub_one hy).eq_zero⟩
      obtain ⟨g₁, hg₁, hdet₁⟩ := mkAut (1 + D) ⟨p, by simpa using hD⟩
      obtain ⟨g₂, hg₂, hdet₂⟩ := mkAut x hx
      have hl := hlow (Module.finrank K V - m) (by omega)
      rw [← hg₁, ← hg₂] at hl ⊢
      refine ((hasLayerParity_exteriorPower_poincareDual_iff (p := p)
        (k := m) (l := Module.finrank K V - m) (by omega) g₁ g₂ hdet₁ hdet₂).mpr hl).congr_mod ?_
      obtain ⟨t, ht⟩ := heven
      have : (Module.finrank K V - m) * (δ + 1) + m * (δ + 1) = 2 * t := by
        rw [← add_mul, Nat.sub_add_cancel hmd, ht, two_mul]
      omega

/-- Sub-`2 * p ^ 2` basis-free bivariate exterior layer-parity closure from degree `1` and (when
`2 * p ≤ finrank K V`) degree `p` alone, for all primes `p`. At `p = 2`, non-vacuous specifically
when `m * (δ + 1) + 1` is even. -/
theorem hasLayerParity_exteriorPower_of_finrank_lt_two_sq
    (hfin : Module.finrank K V < 2 * p ^ 2) (h1 : HasLayerParity p D x δ)
    (hdegP : 2 * p ≤ Module.finrank K V →
      HasLayerParity p (exteriorPower.map p (1 + D) - 1) (exteriorPower.map p x)
        (p * (δ + 1) + 1)) (m : ℕ) :
    HasLayerParity p (exteriorPower.map m (1 + D) - 1) (exteriorPower.map m x)
      (m * (δ + 1) + 1) :=
  hasLayerParity_exteriorPower_all hD hx heven (fun j hj => by
    rcases j with _ | _ | j'
    · rw [pow_zero]
      exact ((hasLayerParity_iff_of_equiv (exteriorPower.oneEquiv K V)
        (by have h := intertwine_sub_one_iff.mpr (exteriorPower.oneEquiv_naturality (1 + D))
            rwa [add_sub_cancel_left] at h)
        (exteriorPower.oneEquiv_naturality x)).mpr h1).congr_mod (by omega)
    · rw [pow_one] at hj ⊢
      exact hdegP hj
    · have hp2 : p ^ 2 ≤ p ^ (j' + 1 + 1) :=
        Nat.pow_le_pow_right (Fact.out : p.Prime).pos (by omega)
      omega) m

end ExteriorAll

end CharPClosure

end BivariateClosure

section ExteriorDegPSubOne

variable {R : Type u} [CommRing R]

private noncomputable abbrev extDegPSubOneEnd (R : Type u) [CommRing R] (V : Type v)
    [AddCommGroup V] [Module R V] (m : ℕ) :
    Module.End R ↥(⋀[R]^(m + 1) (V ⊗[R] (Fin m → R))) :=
  exteriorPower.map (m + 1) (1 + (JordanBlock.shift R m).lTensor V) - 1

private theorem exteriorPower_map_rTensor_intertwine {V₁ : Type v₁} {V₂ : Type v₂}
    [AddCommGroup V₁] [Module R V₁] [AddCommGroup V₂] [Module R V₂]
    {U : Type*} [AddCommGroup U] [Module R U] (a : ℕ) (f : V₁ →ₗ[R] V₂) (D : Module.End R U) :
    exteriorPower.map a (f.rTensor U) ∘ₗ (exteriorPower.map a (1 + D.lTensor V₁) - 1) =
      (exteriorPower.map a (1 + D.lTensor V₂) - 1) ∘ₗ exteriorPower.map a (f.rTensor U) :=
  intertwine_sub_one_iff.mpr <| by
    rw [← exteriorPower.map_comp, ← exteriorPower.map_comp]
    exact congrArg (exteriorPower.map a) (TensorProduct.ext' fun _ _ => by simp)

private theorem parity_sub_one_eq {m k : ℕ} (hm : (m + 1).Prime) (hk : k < m) :
    (if Even m then k else m + 1 - 2 - k) = k := by
  rcases hm.eq_two_or_odd' with h2 | ⟨t, ht⟩
  · have : m = 1 := by omega
    subst this
    simp
    omega
  · simp [show m = 2 * t by omega]

section SingleFreeModule

variable {V : Type v} [AddCommGroup V] [Module R V] [Module.Free R V]

private theorem koszulTerm_free_aux {m r : ℕ} (hm : (m + 1).Prime) (hm0 : ((m + 1 : ℕ) : R) = 0)
    (hr1 : 1 ≤ r) (hrm : r ≤ m) :
    IsFreeNilpotent
      (KoszulComplex.koszulEnd R (1 + (JordanBlock.shift R m).lTensor V)
        (1 + (JordanBlock.shift R (m + 1)).lTensor V) r (m + 1 - r) - 1) (m + 1) := by
  have hch := fun k => choose_prime_eq_zero_of_natCast_eq_zero hm hm0 (k := k)
  have hgK_pow : (exteriorPower.map r (1 + (JordanBlock.shift R m).lTensor V)) ^ (m + 1) = 1 := by
    have hunip : JordanBlock.unip R m ^ (m + 1) = 1 := sub_eq_zero.mp <|
      (JordanBlock.unip_pow_sub_one_of_choose_eq_zero R hm.pos hch).trans
        (JordanBlock.shift_pow_eq_zero_of_le R (Nat.le_succ m))
    have hlt : (1 + (JordanBlock.shift R m).lTensor V) ^ (m + 1) = 1 := by
      have heq : (1 : Module.End R (V ⊗[R] (Fin m → R))) + (JordanBlock.shift R m).lTensor V =
          (JordanBlock.unip R m).lTensor V :=
        TensorProduct.ext' fun _ _ => by simp [JordanBlock.unip]
      rw [heq, LinearMap.lTensor, tensorMap_pow, ← Module.End.one_eq_id, one_pow, hunip]
      exact TensorProduct.ext' fun _ _ => rfl
    rw [exteriorPower.map_pow, hlt, Module.End.one_eq_id, exteriorPower.map_id]
    rfl
  exact isFreeNilpotent_tensorMap_symmetricAlgebra_lTensor_shift hm hm0 hgK_pow
    (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))

private noncomputable def extDegPResAux {m : ℕ} (hm : (m + 1).Prime) (hm0 : ((m + 1 : ℕ) : R) = 0) :
    FreeResolution (m + 1) m (extDegPSubOneEnd R V m)
      (symDegP_lTensor_kerSplitData (V := V) hm hm0).kerEnd :=
  (KoszulComplex.koszulKerFreeResolution
    (tensorUnipShortExact (R := R) (V := V) (Nat.succ_pos m))
    ((JordanBlock.«section» R (Nat.succ_pos m)).lTensor V)
    (by
      change (JordanBlock.proj R (Nat.succ_pos m)).lTensor V ∘ₗ _ = _
      rw [← LinearMap.lTensor_comp, JordanBlock.proj_comp_section, LinearMap.lTensor_id])
    (m + 1) m fun r h1 h2 => koszulTerm_free_aux hm hm0 h1 h2).mapRight
      (LinearEquiv.ofEq _ _ <| by
        ext x
        change SymmetricAlgebra.mapDeg R ((JordanBlock.proj R (Nat.succ_pos m)).lTensor V)
            (m + 1) x = 0 ↔
          SymmetricAlgebra.mapDeg R ((tensorFinOneEquiv R V).toLinearMap ∘ₗ
            (JordanBlock.proj R (Nat.succ_pos m)).lTensor V) (m + 1) x = 0
        rw [SymmetricAlgebra.mapDeg_comp, comp_apply]
        exact (map_eq_zero_iff (SymmetricAlgebra.mapDegEquiv R (tensorFinOneEquiv R V) (m + 1))
          (LinearEquiv.injective _)).symm)
      (LinearMap.ext fun _ => Subtype.ext rfl)

private noncomputable def extDegPBottomLayerEquivAux {m : ℕ} (hm : (m + 1).Prime)
    (hm0 : ((m + 1 : ℕ) : R) = 0) :
    BottomLayer (extDegPSubOneEnd R V m) (m - 1) ≃ₗ[R]
      ↥(TruncatedSymmetricAlgebra.homogeneousSubmodule R (m + 1) V (m + 1)) :=
  (((extDegPResAux (V := V) hm hm0).bottomLayerEquiv (k := m - 1)
      (by have := hm.two_le; omega)).trans
    (Submodule.subquotientEquivOfEq
      (by rw [parity_sub_one_eq hm (by have := hm.two_le; omega)])
      (by rw [parity_sub_one_eq hm (by have := hm.two_le; omega)]) :
      BottomLayer (extDegPSubOneEnd R V m) _ ≃ₗ[R]
        BottomLayer (extDegPSubOneEnd R V m) (m - 1))).symm.trans
      (symDegP_lTensor_kerBottomLayerEquiv (V := V) hm hm0)

/-- Ring-level lower-layer vanishing (`j < p - 2`) of
`⋀^p(1 + shift_{p-1}.lTensor V) - 1` over `[CommRing R] [Module.Free R V]` and independent
universes (no `[Module.Finite R V]`, no `[Field]`). -/
theorem exteriorDegP_tensor_sub_one_subsingleton_bottomLayer {p j : ℕ} (hp : p.Prime)
    (hp0 : (p : R) = 0) (hj : j < p - 2) :
    Subsingleton
      (BottomLayer (exteriorPower.map p (1 + (JordanBlock.shift R (p - 1)).lTensor V) - 1) j) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne_zero
  have hj' : j < m := by omega
  have hpar := parity_sub_one_eq hp hj'
  have hsub := (symDegP_lTensor_kerSplitData (V := V) hp hp0).subsingleton_bottomLayer hj
  exact (((extDegPResAux (V := V) hp hp0).bottomLayerEquiv hj').trans
    (Submodule.subquotientEquivOfEq (by rw [hpar]; rfl)
      (by rw [hpar]; rfl))).toEquiv.subsingleton_congr.mp hsub

/-- Ring-level canonical equivalence
`BottomLayer (⋀^p(1 + shift_{p-1}.lTensor V) - 1) (p - 2) ≃ₗ[R] S̄^p(V)` over
`[CommRing R] [Module.Free R V]` and independent universes, uniform for ALL primes `p`
(including `p = 2`). -/
noncomputable def exteriorDegP_tensor_sub_one_bottomLayerEquiv {p : ℕ} (hp : p.Prime)
    (hp0 : (p : R) = 0) :
    BottomLayer (exteriorPower.map p (1 + (JordanBlock.shift R (p - 1)).lTensor V) - 1)
        (p - 2) ≃ₗ[R]
      ↥(TruncatedSymmetricAlgebra.homogeneousSubmodule R p V p) :=
  match p, hp, hp0 with
  | 0, hp, _ => absurd hp (by decide)
  | _ + 1, hm, hm0 => extDegPBottomLayerEquivAux hm hm0

end SingleFreeModule

section TwoFreeModules

private theorem freeRes_trans_natural
    {A₁ B₁ : Type w₁} {A₂ B₂ : Type w₂} {T₁ T₂ : Type*}
    [AddCommGroup A₁] [Module R A₁] [AddCommGroup B₁] [Module R B₁]
    [AddCommGroup A₂] [Module R A₂] [AddCommGroup B₂] [Module R B₂]
    [AddCommGroup T₁] [Module R T₁] [AddCommGroup T₂] [Module R T₂]
    {m k : ℕ} {N_A₁ : Module.End R A₁} {N_A₂ : Module.End R A₂}
    {N_B₁ : Module.End R B₁} {N_B₂ : Module.End R B₂}
    {res₁ : FreeResolution (m + 1) m N_A₁ N_B₁} {res₂ : FreeResolution (m + 1) m N_A₂ N_B₂}
    {eB₁ : BottomLayer N_B₁ k ≃ₗ[R] T₁} {eB₂ : BottomLayer N_B₂ k ≃ₗ[R] T₂}
    {hk : k < m} (hpar : (if Even m then k else m + 1 - 2 - k) = k)
    {f_A : A₁ →ₗ[R] A₂} {f_B : B₁ →ₗ[R] B₂} {f_T : T₁ →ₗ[R] T₂}
    {hfA : f_A ∘ₗ N_A₁ = N_A₂ ∘ₗ f_A} {hfB : f_B ∘ₗ N_B₁ = N_B₂ ∘ₗ f_B}
    (hhom : FreeResolution.Hom f_A res₁ res₂ f_B)
    (heB : eB₂.toLinearMap ∘ₗ BottomLayer.map hfB k = f_T ∘ₗ eB₁.toLinearMap) :
    (((res₂.bottomLayerEquiv hk).trans
        (Submodule.subquotientEquivOfEq (by rw [hpar]) (by rw [hpar]))).symm.trans
        eB₂).toLinearMap ∘ₗ BottomLayer.map hfA k =
      f_T ∘ₗ
        (((res₁.bottomLayerEquiv hk).trans
          (Submodule.subquotientEquivOfEq (by rw [hpar]) (by rw [hpar]))).symm.trans
          eB₁).toLinearMap := by
  have hres_nat := FreeResolution.Hom.bottomLayerEquiv_natural hfA hfB hhom hk
  refine LinearMap.ext fun z => ?_
  have h1 : ((res₂.bottomLayerEquiv hk).trans
        (Submodule.subquotientEquivOfEq (by rw [hpar]) (by rw [hpar]) :
          BottomLayer N_A₂ _ ≃ₗ[R] BottomLayer N_A₂ k)).symm (BottomLayer.map hfA k z) =
      BottomLayer.map hfB k (((res₁.bottomLayerEquiv hk).trans
        (Submodule.subquotientEquivOfEq (by rw [hpar]) (by rw [hpar]) :
          BottomLayer N_A₁ _ ≃ₗ[R] BottomLayer N_A₁ k)).symm z) :=
    (res₂.bottomLayerEquiv hk).injective <| by
      have hz := LinearMap.congr_fun hres_nat ((res₁.bottomLayerEquiv hk).symm
        ((Submodule.subquotientEquivOfEq (by rw [hpar]) (by rw [hpar]) :
          BottomLayer N_A₁ _ ≃ₗ[R] BottomLayer N_A₁ k).symm z))
      simp only [comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_trans_apply,
        LinearEquiv.apply_symm_apply] at hz ⊢
      rw [hz]
      exact Submodule.Quotient.induction_on _ z fun ⟨_, _⟩ => rfl
  simp only [comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.trans_apply, h1]
  exact LinearMap.congr_fun heB _

variable {V₁ : Type v₁} {V₂ : Type v₂} [AddCommGroup V₁] [Module R V₁] [Module.Free R V₁]
  [AddCommGroup V₂] [Module R V₂] [Module.Free R V₂]

private theorem extDegPBottomLayerEquivAux_natural
    {m : ℕ} (hm : (m + 1).Prime) (hm0 : ((m + 1 : ℕ) : R) = 0) (f : V₁ →ₗ[R] V₂) :
    (extDegPBottomLayerEquivAux (V := V₂) hm hm0).toLinearMap ∘ₗ
        BottomLayer.map (exteriorPower_map_rTensor_intertwine (m + 1) f (JordanBlock.shift R m))
          (m - 1) =
      TruncatedSymmetricAlgebra.mapDeg R (m + 1) f (m + 1) ∘ₗ
        (extDegPBottomLayerEquivAux (V := V₁) hm hm0).toLinearMap := by
  have hm1 : m - 1 < m := by have := hm.two_le; omega
  let D₁ := symDegP_lTensor_kerSplitData (V := V₁) hm hm0
  let D₂ := symDegP_lTensor_kerSplitData (V := V₂) hm hm0
  let fE := SymmetricAlgebra.mapDeg R (f.rTensor (Fin (m + 1) → R)) (m + 1)
  have hmaps : ∀ x ∈ ker D₁.π, fE x ∈ ker D₂.π := fun x hx =>
    mem_ker.mpr <| by
      rw [← comp_apply, symDegP_lTensor_kerSplitData_π_intertwine hm hm0 f, comp_apply,
        mem_ker.mp hx, map_zero]
  have hint : fE.restrict hmaps ∘ₗ D₁.kerEnd = D₂.kerEnd ∘ₗ fE.restrict hmaps :=
    LinearMap.ext fun x => Subtype.ext (LinearMap.congr_fun (symDegP_lTensor_intertwine f) x.1)
  have hhom : FreeResolution.Hom (exteriorPower.map (m + 1) (f.rTensor (Fin m → R)))
      (extDegPResAux (V := V₁) hm hm0) (extDegPResAux (V := V₂) hm hm0) (fE.restrict hmaps) := by
    let φ : ShortExact.Hom (tensorUnipShortExact (R := R) (V := V₁) (Nat.succ_pos m))
        (tensorUnipShortExact (R := R) (V := V₂) (Nat.succ_pos m)) :=
      { f_A := f.rTensor _, f_E := f.rTensor _, f_B := f.rTensor _
        intertwine_A := TensorProduct.ext' fun _ _ => by simp
        intertwine_E := TensorProduct.ext' fun _ _ => by simp
        intertwine_B := TensorProduct.ext' fun _ _ => by simp
        comm_i := TensorProduct.ext' fun _ _ => rfl
        comm_q := TensorProduct.ext' fun _ _ => rfl }
    have h0 := KoszulComplex.koszulKerFreeResolution_hom φ
      (by rw [show (tensorUnipShortExact (R := R) (V := V₁) (Nat.succ_pos m)).q =
            (JordanBlock.proj R (Nat.succ_pos m)).lTensor V₁ from rfl,
          ← LinearMap.lTensor_comp, JordanBlock.proj_comp_section, LinearMap.lTensor_id])
      (by rw [show (tensorUnipShortExact (R := R) (V := V₂) (Nat.succ_pos m)).q =
            (JordanBlock.proj R (Nat.succ_pos m)).lTensor V₂ from rfl,
          ← LinearMap.lTensor_comp, JordanBlock.proj_comp_section, LinearMap.lTensor_id])
      (fun r h1 h2 => koszulTerm_free_aux hm hm0 h1 h2)
      (fun r h1 h2 => koszulTerm_free_aux hm hm0 h1 h2)
    dsimp only [extDegPResAux]
    exact FreeResolution.Hom.mapRight h0 (LinearMap.ext fun _ => Subtype.ext rfl) hint
  exact freeRes_trans_natural (hk := hm1) (parity_sub_one_eq hm hm1) hhom
    (symDegP_lTensor_kerBottomLayerEquiv_natural hm hm0 f hint)

/-- Two-object naturality of `exteriorDegP_tensor_sub_one_bottomLayerEquiv` for an arbitrary linear
map `f : V₁ →ₗ[R] V₂` between free `R`-modules in independent universes over `[CommRing R]`,
powered by `FreeResolution.Hom.bottomLayerEquiv_natural` and
`KerSplitData.bottomLayerEquiv_natural`. -/
theorem exteriorDegP_tensor_sub_one_bottomLayerEquiv_natural
    {p : ℕ} (hp : p.Prime) (hp0 : (p : R) = 0) (f : V₁ →ₗ[R] V₂) :
    (exteriorDegP_tensor_sub_one_bottomLayerEquiv (V := V₂) hp hp0).toLinearMap ∘ₗ
        BottomLayer.map (exteriorPower_map_rTensor_intertwine p f (JordanBlock.shift R (p - 1)))
          (p - 2) =
      TruncatedSymmetricAlgebra.mapDeg R p f p ∘ₗ
        (exteriorDegP_tensor_sub_one_bottomLayerEquiv (V := V₁) hp hp0).toLinearMap :=
  match p, hp, hp0 with
  | 0, hp, _ => absurd hp (by decide)
  | _ + 1, hm, hm0 => extDegPBottomLayerEquivAux_natural hm hm0 f

end TwoFreeModules

/-- Ring-level `c = p - 1` degree-`p` exterior `HasLayerParity` characterization over arbitrary
`[CommRing R] [Nontrivial R] [Module.Free R V]` and independent universes (uniform for ALL primes
`p`; at `p = 2`, non-vacuous specifically when `ε` is even). -/
theorem hasLayerParity_exteriorDegP_tensor_sub_one_iff {V : Type v} [Nontrivial R]
    [AddCommGroup V] [Module R V] [Module.Free R V]
    {p : ℕ} (hp : p.Prime) (hp0 : (p : R) = 0) {g : Module.End R V} {ε : ℕ} :
    HasLayerParity p
        (exteriorPower.map p (1 + (JordanBlock.shift R (p - 1)).lTensor V) - 1)
        (exteriorPower.map p (g.rTensor (Fin (p - 1) → R))) ε ↔
      HasParity p (TruncatedSymmetricAlgebra.mapDeg R p g p - 1) (ε + (p - 2)) :=
  hasLayerParity_iff_of_single_layer (j₀ := p - 2) (by have := hp.two_le; omega)
    (exteriorPower_map_rTensor_intertwine p g (JordanBlock.shift R (p - 1)))
    (fun j hj1 hjp hne => exteriorDegP_tensor_sub_one_subsingleton_bottomLayer hp hp0 (by omega))
    (exteriorDegP_tensor_sub_one_bottomLayerEquiv (V := V) hp hp0)
    (exteriorDegP_tensor_sub_one_bottomLayerEquiv_natural hp hp0 g)

end ExteriorDegPSubOne

end Core
