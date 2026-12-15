/-
Copyright (c) 2026 Spin-Jordan Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ForMathlib.LinearAlgebra.BilinearForm.AdjointOrthogonal
import ForMathlib.LinearAlgebra.CyclicModule.TensorInd
import ForMathlib.LinearAlgebra.End.JordanNormalForm
import ForMathlib.LinearAlgebra.End.NonFreeCount
import ForMathlib.LinearAlgebra.ExteriorAlgebra.WedgeDuality
import Mathlib.LinearAlgebra.Dual.Lemmas
import TauCeti.LinearAlgebra.Pi

/-!
# Dual-Map Bottom-Layer Invariance, Unit Multipliers, and Unipotent Determinant

Establishes general `ForMathlib`-level endomorphism layer and determinant lemmas without
characteristic assumptions:
* `LinearMap.dualMap_pow`: `(N.dualMap) ^ k = (N ^ k).dualMap` over `[CommSemiring R]`.
* `Module.End.BottomLayer.mulUnitEquiv`, `Module.End.BottomLayer.mulUnitEquiv_natural`,
  `Module.End.symm_sub_one_mul_comm`, `Module.End.symm_sub_one_pow_eq_zero`,
  `Module.End.BottomLayer.symmSubOneEquiv`, `Module.End.BottomLayer.symmSubOneEquiv_natural`, and
  `Module.End.isNilpotent_sub_one_of_apply_smul` over arbitrary `[Ring R]`.
* `IsNilpotent.exteriorPower_map_sub_one`, `Module.End.isNilpotent_smul_sub_one_iff`, and
  `Module.End.isNilpotent_det_sub_one_of_sub_one`: ring-level exterior-power unipotency, scalar
  unipotency equivalence, and determinant nilpotency over arbitrary `[CommRing R]`.
* `Module.End.BottomLayer.dualEquiv`, `Module.End.BottomLayer.dualEquiv_natural` (over arbitrary
  `[Field K]` with no finiteness hypothesis), `Module.End.finrank_bottomLayer_dualMap`, and
  `Module.End.finrank_bottomLayer_of_nondegenerate`.
* `Module.End.exists_intertwine_lift_of_subsingleton_bottomLayer`: equivariant lifting along a
  surjection over `[DivisionRing K]` when all Jordan blocks of the source have size `≥ q`.
* `Module.End.exists_equiv_of_finrank_bottomLayer_eq` and `Module.End.exists_equiv_mul_unit`:
  nilpotent Jordan-normal-form conjugacy and commuting-unit nilpotent conjugacy over arbitrary
  `[DivisionRing K]`.
* `LinearMap.kerProdEquivOfLift` and `LinearMap.kerProdEquivOfLift_intertwine`: ring-level
  equivariant kernel product splitting from an explicit lift.
-/

open LinearMap

theorem LinearMap.dualMap_pow {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
    (N : Module.End R M) : ∀ k : ℕ, N.dualMap ^ k = (N ^ k).dualMap
  | 0 => by simp [Module.End.one_eq_id]
  | k + 1 => by
    rw [pow_succ, dualMap_pow N k, Module.End.mul_eq_comp, LinearMap.dualMap_comp_dualMap,
      ← Module.End.mul_eq_comp, ← pow_succ']

section KerProdLift

variable {R Y F B T : Type*} [Ring R]
  [AddCommGroup Y] [Module R Y] [AddCommGroup F] [Module R F]
  [AddCommGroup B] [Module R B] [AddCommGroup T] [Module R T]
  (f : Y × F →ₗ[R] B) (q : B →ₗ[R] T)
  (hq : q ∘ₗ f ∘ₗ LinearMap.inl R Y F = 0)
  (h : ↥(LinearMap.ker (q ∘ₗ f ∘ₗ LinearMap.inr R Y F)) →ₗ[R] Y)
  (hh : f ∘ₗ LinearMap.inl R Y F ∘ₗ h =
    f ∘ₗ LinearMap.inr R Y F ∘ₗ (LinearMap.ker (q ∘ₗ f ∘ₗ LinearMap.inr R Y F)).subtype)

/-- Ring-level kernel product splitting `ker f ≃ₗ[R] ker (f ∘ₗ inl) × ker (q ∘ₗ f ∘ₗ inr)` induced
by a lift `h : ker (q ∘ₗ f ∘ₗ inr) →ₗ[R] Y` with `f ∘ₗ inl ∘ₗ h = f ∘ₗ inr ∘ₗ subtype`. -/
def LinearMap.kerProdEquivOfLift :
    ↥(LinearMap.ker f) ≃ₗ[R]
      ↥(LinearMap.ker (f ∘ₗ LinearMap.inl R Y F)) ×
        ↥(LinearMap.ker (q ∘ₗ f ∘ₗ LinearMap.inr R Y F)) :=
  have hfs : ∀ (a : Y) (z : F), f (a, z) = f (a, 0) + f (0, z) := fun a z => by
    rw [← map_add, Prod.mk_add_mk, add_zero, zero_add]
  have hz_mem : ∀ x : ↥(LinearMap.ker f), x.1.2 ∈ LinearMap.ker (q ∘ₗ f ∘ₗ LinearMap.inr R Y F) :=
    fun ⟨⟨a, z⟩, hx⟩ => LinearMap.mem_ker.mpr <| by
      have h0 : q (f (a, z)) = 0 := by rw [LinearMap.mem_ker.mp hx, _root_.map_zero]
      have ha : q (f (a, 0)) = 0 := LinearMap.congr_fun hq a
      rw [hfs, map_add, ha, zero_add] at h0
      exact h0
  { toFun := fun x =>
      let z' : ↥(LinearMap.ker (q ∘ₗ f ∘ₗ LinearMap.inr R Y F)) := ⟨x.1.2, hz_mem x⟩
      (⟨x.1.1 + h z', LinearMap.mem_ker.mpr <| by
        have hlift : f (h z', 0) = f (0, z'.1) := LinearMap.congr_fun hh z'
        rw [comp_apply, inl_apply, show (x.1.1 + h z', (0 : F)) = (x.1.1, 0) + (h z', 0) by simp,
          map_add, hlift, ← hfs, LinearMap.mem_ker.mp x.2]⟩, z')
    invFun := fun ⟨y, z⟩ =>
      ⟨(y.1 - h z, z.1), LinearMap.mem_ker.mpr <| by
        have hlift : f (h z, 0) = f (0, z.1) := LinearMap.congr_fun hh z
        have hy0 : f (y.1, 0) = 0 := LinearMap.mem_ker.mp y.2
        rw [hfs, show (y.1 - h z, (0 : F)) = (y.1, 0) - (h z, 0) by simp, map_sub,
          hy0, hlift, zero_sub, neg_add_cancel]⟩
    map_add' := fun x₁ x₂ => Prod.ext (Subtype.ext <| by
      change x₁.1.1 + x₂.1.1 + h (⟨x₁.1.2, hz_mem x₁⟩ + ⟨x₂.1.2, hz_mem x₂⟩) =
        (x₁.1.1 + h _) + (x₂.1.1 + h _)
      rw [map_add]; abel) rfl
    map_smul' := fun r x => Prod.ext (Subtype.ext <| by
      change r • x.1.1 + h (r • ⟨x.1.2, hz_mem x⟩) = r • (x.1.1 + h _)
      rw [map_smul, smul_add]) rfl
    left_inv := fun ⟨⟨a, _⟩, _⟩ => Subtype.ext (Prod.ext (add_sub_cancel_right a _) rfl)
    right_inv := fun ⟨⟨y, _⟩, ⟨_, _⟩⟩ => Prod.ext (Subtype.ext (sub_add_cancel y _)) rfl }

/-- Equivariance of `LinearMap.kerProdEquivOfLift` under any product endomorphism `N_Y.prodMap N_F`
for which the lift `h` intertwines `N_F` with `N_Y`. -/
theorem LinearMap.kerProdEquivOfLift_intertwine
    {N_Y : Module.End R Y} {N_F : Module.End R F}
    (hf_inv : ∀ x ∈ LinearMap.ker f, N_Y.prodMap N_F x ∈ LinearMap.ker f)
    (hY_inv : ∀ y ∈ LinearMap.ker (f ∘ₗ LinearMap.inl R Y F),
      N_Y y ∈ LinearMap.ker (f ∘ₗ LinearMap.inl R Y F))
    (hF_inv : ∀ z ∈ LinearMap.ker (q ∘ₗ f ∘ₗ LinearMap.inr R Y F),
      N_F z ∈ LinearMap.ker (q ∘ₗ f ∘ₗ LinearMap.inr R Y F))
    (hh_int : h ∘ₗ N_F.restrict hF_inv = N_Y ∘ₗ h) :
    (LinearMap.kerProdEquivOfLift f q hq h hh).toLinearMap ∘ₗ
        (N_Y.prodMap N_F).restrict hf_inv =
      ((N_Y.restrict hY_inv).prodMap (N_F.restrict hF_inv)) ∘ₗ
        (LinearMap.kerProdEquivOfLift f q hq h hh).toLinearMap :=
  LinearMap.ext fun x => Prod.ext (Subtype.ext <| by
    let z := (LinearMap.kerProdEquivOfLift f q hq h hh x).2
    have hhz := LinearMap.congr_fun hh_int z
    change N_Y x.1.1 + h (N_F.restrict hF_inv z) = N_Y (x.1.1 + h z)
    rw [map_add]
    exact congrArg (N_Y x.1.1 + ·) hhz) rfl

end KerProdLift

namespace Module.End

section RingUnit

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]

/-- Multiplying `N` by any commuting unit `u : (Module.End R M)ˣ` preserves every `BottomLayer`. -/
def BottomLayer.mulUnitEquiv {u : (Module.End R M)ˣ} {N : Module.End R M}
    (hu : Commute (u : Module.End R M) N) (k : ℕ) :
    BottomLayer ((u : Module.End R M) * N) k ≃ₗ[R] BottomLayer N k :=
  have hker : ker ((u : Module.End R M) * N) = ker N := by
    simpa only [pow_one] using ker_mul_unit_pow (u := u) hu.eq 1
  Submodule.subquotientEquivOfEq
    (by rw [hker, range_mul_unit_pow (u := u) hu.eq k])
    (by rw [hker, range_mul_unit_pow (u := u) hu.eq k, range_mul_unit_pow (u := u) hu.eq (k + 1)])

/-- Naturality of `BottomLayer.mulUnitEquiv` under any intertwining linear map. -/
theorem BottomLayer.mulUnitEquiv_natural {M' : Type*} [AddCommGroup M'] [Module R M']
    {u : (Module.End R M)ˣ} {u' : (Module.End R M')ˣ}
    {N : Module.End R M} {N' : Module.End R M'} {T : M →ₗ[R] M'}
    (hu : Commute (u : Module.End R M) N) (hu' : Commute (u' : Module.End R M') N')
    (hTu : T ∘ₗ (u : Module.End R M) = (u' : Module.End R M') ∘ₗ T)
    (hTN : T ∘ₗ N = N' ∘ₗ T) (k : ℕ) :
    (BottomLayer.mulUnitEquiv hu' k).toLinearMap ∘ₗ
        BottomLayer.map (by
          rw [mul_eq_comp, mul_eq_comp, ← comp_assoc, hTu, comp_assoc, hTN, ← comp_assoc] :
          T ∘ₗ ((u : Module.End R M) * N) = ((u' : Module.End R M') * N') ∘ₗ T) k =
      BottomLayer.map hTN k ∘ₗ (BottomLayer.mulUnitEquiv hu k).toLinearMap :=
  LinearMap.ext fun z => Submodule.Quotient.induction_on _ z fun ⟨_, _⟩ => rfl

/-- For any automorphism `g : M ≃ₗ[R] M` over `[Ring R]`, `g.symm - 1 = (-g.symm) * (g - 1)`
with `-g.symm` commuting with `g - 1`. -/
theorem symm_sub_one_mul_comm (g : M ≃ₗ[R] M) :
    g.symm.toLinearMap - 1 = (-g.symm.toLinearMap) * (g.toLinearMap - 1) ∧
      Commute (-g.symm.toLinearMap) (g.toLinearMap - 1) := by
  have hl : g.symm.toLinearMap * g.toLinearMap = 1 := LinearMap.ext g.symm_apply_apply
  have hr : g.toLinearMap * g.symm.toLinearMap = 1 := LinearMap.ext g.apply_symm_apply
  exact ⟨by rw [neg_mul, mul_sub, hl, mul_one, neg_sub],
    by change (-g.symm.toLinearMap) * (g.toLinearMap - 1) =
        (g.toLinearMap - 1) * (-g.symm.toLinearMap)
       rw [neg_mul, mul_neg, mul_sub, sub_mul, hl, hr, mul_one, one_mul]⟩

/-- For any automorphism `g : M ≃ₗ[R] M` over `[Ring R]`, `(g.symm - 1) ^ n = 0` whenever
`(g - 1) ^ n = 0`. -/
theorem symm_sub_one_pow_eq_zero (g : M ≃ₗ[R] M) {n : ℕ} (h : (g.toLinearMap - 1) ^ n = 0) :
    (g.symm.toLinearMap - 1) ^ n = 0 := by
  obtain ⟨heq, hcomm⟩ := symm_sub_one_mul_comm g
  rw [heq, hcomm.mul_pow n, h, mul_zero]

/-- Canonical ring-level bottom-layer equivalence
`BottomLayer (g.symm - 1) k ≃ₗ[R] BottomLayer (g - 1) k` for any automorphism `g : M ≃ₗ[R] M`. -/
def BottomLayer.symmSubOneEquiv (g : M ≃ₗ[R] M) (k : ℕ) :
    BottomLayer (g.symm.toLinearMap - 1) k ≃ₗ[R] BottomLayer (g.toLinearMap - 1) k :=
  let u : (Module.End R M)ˣ :=
    { val := -g.symm.toLinearMap
      inv := -g.toLinearMap
      val_inv := by rw [neg_mul_neg]; exact LinearMap.ext g.symm_apply_apply
      inv_val := by rw [neg_mul_neg]; exact LinearMap.ext g.apply_symm_apply }
  have h := symm_sub_one_mul_comm g
  (Submodule.subquotientEquivOfEq (by rw [h.1]) (by rw [h.1])).trans
    (BottomLayer.mulUnitEquiv (u := u) h.2 k)

/-- Naturality of `BottomLayer.symmSubOneEquiv` under any linear map intertwining `g` and `g'`. -/
theorem BottomLayer.symmSubOneEquiv_natural {M' : Type*} [AddCommGroup M'] [Module R M']
    (g : M ≃ₗ[R] M) (g' : M' ≃ₗ[R] M') {T : M →ₗ[R] M'}
    (hTg : T ∘ₗ g.toLinearMap = g'.toLinearMap ∘ₗ T) (k : ℕ) :
    (BottomLayer.symmSubOneEquiv g' k).toLinearMap ∘ₗ
        BottomLayer.map (intertwine_sub_one_iff.mpr (symm_comp_eq_comp_symm hTg.symm).symm) k =
      BottomLayer.map (intertwine_sub_one_iff.mpr hTg) k ∘ₗ
        (BottomLayer.symmSubOneEquiv g k).toLinearMap :=
  LinearMap.ext fun z => Submodule.Quotient.induction_on _ z fun ⟨_, _⟩ => rfl

/-- If `T - 1` is nilpotent and `T v = c • v` for a torsion-free vector `v`, then `c - 1` is
nilpotent over an arbitrary `[Ring R]`. -/
theorem isNilpotent_sub_one_of_apply_smul {T : Module.End R M} {c : R} {v : M}
    (hT : IsNilpotent (T - 1)) (hv : T v = c • v)
    (hv_tf : ∀ r : R, r • v = 0 → r = 0) :
    IsNilpotent (c - 1) := by
  have hpow : ∀ k : ℕ, ((T - 1) ^ k) v = (c - 1) ^ k • v := fun k => by
    induction k with
    | zero => simp [Module.End.one_eq_id]
    | succ k ih =>
      rw [pow_succ', Module.End.mul_apply, ih, LinearMap.sub_apply, Module.End.one_apply,
        map_smul, hv, ← mul_smul, ← sub_smul, pow_succ, mul_sub, mul_one]
  obtain ⟨k, hk⟩ := hT
  refine ⟨k, hv_tf _ ?_⟩
  rw [← hpow k, hk, LinearMap.zero_apply]

end RingUnit

section CommRingUnip

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- Characteristic-free `[CommRing R]` nilpotency closure of `exteriorPower.map a g - 1` for
arbitrary `M : Type*` and `a : ℕ`. -/
theorem _root_.IsNilpotent.exteriorPower_map_sub_one {g : Module.End R M}
    (hg : IsNilpotent (g - 1)) (a : ℕ) :
    IsNilpotent (exteriorPower.map a g - 1) := by
  have h1 : PiTensorProduct.map (fun _ : Fin a => 1 + (g - 1)) - 1 =
      PiTensorProduct.map (fun _ : Fin a => g) - 1 := by simp [add_sub_cancel]
  obtain ⟨m, hm⟩ := h1 ▸ IsNilpotent.piTensorProduct_one_add_sub_one (fun _ : Fin a => hg)
  exact ⟨m, pow_eq_zero_of_surjective
    (intertwine_sub_one_iff.mpr (exteriorPower.map_comp_fromTensorPower a g).symm)
    (exteriorPower.fromTensorPower_surjective a) hm⟩

/-- Over an arbitrary `[CommRing R]`, if `T - 1` is nilpotent and `T` fixes a torsion-free
vector `v`, then `c • T - 1` is nilpotent iff `c - 1` is nilpotent. -/
theorem isNilpotent_smul_sub_one_iff {T : Module.End R M} {c : R} {v : M}
    (hT : IsNilpotent (T - 1)) (hv : T v = v)
    (hv_tf : ∀ r : R, r • v = 0 → r = 0) :
    IsNilpotent (c • T - 1) ↔ IsNilpotent (c - 1) := by
  refine ⟨fun hcT => isNilpotent_sub_one_of_apply_smul hcT (by simp [hv]) hv_tf, fun hc => ?_⟩
  have hsplit : c • T - 1 = (c - 1) • T + (T - 1) := by
    rw [sub_smul, one_smul, sub_add_sub_cancel]
  have hcomm : Commute ((c - 1) • T) (T - 1) := by
    change ((c - 1) • T) * (T - 1) = (T - 1) * ((c - 1) • T)
    rw [smul_mul_assoc, mul_smul_comm, mul_sub, sub_mul, mul_one, one_mul]
  have hnilp : IsNilpotent ((c - 1) • T) := by
    obtain ⟨k, hk⟩ := hc
    exact ⟨k, by rw [smul_pow, hk, zero_smul]⟩
  rw [hsplit]
  exact hcomm.isNilpotent_add hnilp hT

/-- Over an arbitrary `[CommRing R]`, if `g - 1` is nilpotent on a finite free module `M`, then
`LinearMap.det g - 1` is nilpotent (hence `LinearMap.det g = 1` whenever `[IsReduced R]`). -/
theorem isNilpotent_det_sub_one_of_sub_one [Module.Free R M] [Module.Finite R M]
    {g : Module.End R M} (hg : IsNilpotent (g - 1)) :
    IsNilpotent (LinearMap.det g - 1) := by
  rcases subsingleton_or_nontrivial R with _ | _
  · exact ⟨1, Subsingleton.elim _ _⟩
  · have : StrongRankCondition R := commRing_strongRankCondition R
    let vol : ↥(⋀[R]^(Module.finrank R M) M) ≃ₗ[R] R :=
      exteriorPower.topBasisEquiv (Module.finBasis R M) (Fintype.card_fin _)
    refine isNilpotent_sub_one_of_apply_smul (hg.exteriorPower_map_sub_one (Module.finrank R M))
      (v := vol.symm 1) ?_ fun r hr => by simpa using congrArg vol hr
    rw [exteriorPower.map_top_eq_det_smul, LinearMap.smul_apply, LinearMap.id_apply]

end CommRingUnip

/-- Equivariant lifting along a surjection `α : Y ↠ W` over an arbitrary `[DivisionRing K]` when
`N_Y ^ q = 0` and every Jordan block of the finite-dimensional nilpotent `(M, N_M)` has size `≥ q`
(no finiteness required on `Y` or `W`). -/
theorem exists_intertwine_lift_of_subsingleton_bottomLayer {K M Y W : Type*} [DivisionRing K]
    [AddCommGroup M] [Module K M] [Module.Finite K M]
    [AddCommGroup Y] [Module K Y] [AddCommGroup W] [Module K W]
    {N_M : Module.End K M} {N_Y : Module.End K Y} {N_W : Module.End K W} {q : ℕ}
    (hN_M : IsNilpotent N_M) (hsub : ∀ j < q - 1, Subsingleton (BottomLayer N_M j))
    (hN_Y : N_Y ^ q = 0)
    {α : Y →ₗ[K] W} (hα_surj : Function.Surjective α) (hα_int : α ∘ₗ N_Y = N_W ∘ₗ α)
    {g : M →ₗ[K] W} (hg_int : g ∘ₗ N_M = N_W ∘ₗ g) :
    ∃ h : M →ₗ[K] Y, h ∘ₗ N_M = N_Y ∘ₗ h ∧ α ∘ₗ h = g := by
  classical
  obtain ⟨n, hn⟩ := hN_M
  obtain ⟨m, d, hd, e, he⟩ := JordanBlock.exists_jordanDecomposition hn
  let S : Module.End K (∀ i : Fin m, Fin (d i) → K) :=
    LinearMap.piMap fun i => JordanBlock.shift K (d i)
  have hq_le : ∀ i : Fin m, q ≤ d i := fun i => by
    by_contra hlt
    have h1 := (hd i).1
    have : Subsingleton (BottomLayer N_M (d i - 1)) := hsub (d i - 1) (by omega)
    have : Subsingleton (∀ k : Fin m, BottomLayer (JordanBlock.shift K (d k)) (d i - 1)) :=
      ((BottomLayer.equiv e he (d i - 1)).trans (BottomLayer.piEquiv _ (d i - 1))).symm.subsingleton
    have : Subsingleton (BottomLayer (JordanBlock.shift K (d i)) (d i - 1)) :=
      (Pi.single_injective (M := fun k =>
        BottomLayer (JordanBlock.shift K (d k)) (d i - 1)) i).subsingleton
    have : Subsingleton K := (JordanBlock.bottomLayerEquiv K h1).symm.injective.subsingleton
    exact false_of_nontrivial_of_subsingleton K
  let gen : ∀ i : Fin m, M := fun i => e.symm (Pi.single i (Pi.single ⟨0, (hd i).1⟩ 1))
  let y : ∀ i : Fin m, Y := fun i => (hα_surj (g (gen i))).choose
  have hy_α : ∀ i : Fin m, α (y i) = g (gen i) := fun i => (hα_surj (g (gen i))).choose_spec
  have hy_ker : ∀ i : Fin m, (N_Y ^ d i) (y i) = 0 := fun i =>
    LinearMap.congr_fun (pow_eq_zero_of_le (hq_le i) hN_Y) (y i)
  let h_i : ∀ i : Fin m, (Fin (d i) → K) →ₗ[K] Y := fun i => JordanBlock.ofKerPow (y i) (hy_ker i)
  let h : M →ₗ[K] Y := (∑ i : Fin m, h_i i ∘ₗ LinearMap.proj i) ∘ₗ e.toLinearMap
  have h_int : h ∘ₗ N_M = N_Y ∘ₗ h := LinearMap.ext fun v => by
    have hev := LinearMap.congr_fun he v
    simp only [h, comp_apply, LinearEquiv.coe_toLinearMap, LinearMap.sum_apply,
      LinearMap.proj_apply, _root_.map_sum] at hev ⊢
    rw [hev]
    exact Finset.sum_congr rfl fun i _ =>
      LinearMap.congr_fun (JordanBlock.ofKerPow_intertwine (y i) (hy_ker i)) (e v i)
  refine ⟨h, h_int, ?_⟩
  have hb : (α ∘ₗ h) ∘ₗ e.symm.toLinearMap = g ∘ₗ e.symm.toLinearMap :=
    (Pi.basis fun i : Fin m => Pi.basisFun K (Fin (d i))).ext fun ⟨i, k⟩ => by
      simp only [comp_apply, LinearEquiv.coe_toLinearMap, Pi.basis_apply, Pi.basisFun_apply]
      have hsingle : Pi.single (M := fun j => Fin (d j) → K) i (Pi.single k (1 : K)) =
          (S ^ k.1) (Pi.single i (Pi.single ⟨0, (hd i).1⟩ 1)) := by
        rw [piMap_pow]
        funext j
        rcases eq_or_ne j i with rfl | hji
        · simp [Pi.single_eq_same, JordanBlock.shift_pow_single_zero K (hd j).1 k 1]
        · simp [Pi.single_eq_of_ne hji]
      have he_pow : e.symm (Pi.single i (Pi.single k (1 : K))) = (N_M ^ k.1) (gen i) :=
        hsingle ▸ LinearMap.congr_fun (comp_pow_eq_pow_comp (symm_comp_eq_comp_symm he) k.1) _
      have hh_eval : h (e.symm (Pi.single i (Pi.single k (1 : K)))) = (N_Y ^ k.1) (y i) := by
        simp only [h, comp_apply, LinearEquiv.coe_toLinearMap, e.apply_symm_apply,
          LinearMap.sum_apply, LinearMap.proj_apply]
        rw [Finset.sum_eq_single i (fun j _ hji => by simp [Pi.single_eq_of_ne hji])
          (fun hi => absurd (Finset.mem_univ i) hi)]
        simp [h_i, Pi.single_eq_same]
      rw [hh_eval, he_pow, ← comp_apply (f := α), comp_pow_eq_pow_comp hα_int k.1, comp_apply,
        hy_α, ← comp_apply (f := g), comp_pow_eq_pow_comp hg_int k.1, comp_apply]
  exact LinearMap.ext fun v => by simpa using LinearMap.congr_fun hb (e v)

/-- Nilpotent Jordan-normal-form conjugacy over an arbitrary `[DivisionRing K]` and independent
module universes: two finite-dimensional nilpotent endomorphisms with equal `BottomLayer` finranks
are linearly conjugate. -/
theorem exists_equiv_of_finrank_bottomLayer_eq {K : Type*} [DivisionRing K]
    {V : Type*} [AddCommGroup V] [Module K V] [Module.Finite K V]
    {W : Type*} [AddCommGroup W] [Module K W] [Module.Finite K W]
    {N₁ : Module.End K V} {N₂ : Module.End K W}
    (hN₁ : IsNilpotent N₁) (hN₂ : IsNilpotent N₂)
    (hfr : ∀ k : ℕ, Module.finrank K (BottomLayer N₁ k) = Module.finrank K (BottomLayer N₂ k)) :
    ∃ e : V ≃ₗ[K] W, e.toLinearMap ∘ₗ N₁ = N₂ ∘ₗ e.toLinearMap := by
  classical
  obtain ⟨n₁, hn₁⟩ := hN₁
  obtain ⟨n₂, hn₂⟩ := hN₂
  obtain ⟨m₁, d₁, hd₁, e₁, he₁⟩ := JordanBlock.exists_jordanDecomposition hn₁
  obtain ⟨m₂, d₂, hd₂, e₂, he₂⟩ := JordanBlock.exists_jordanDecomposition hn₂
  have hfiber : ∀ s : ℕ,
      Fintype.card {i : Fin m₁ // d₁ i = s} = Fintype.card {j : Fin m₂ // d₂ j = s} := fun s => by
    cases s with
    | zero =>
      simp only [Fintype.card_subtype]
      rw [Finset.filter_eq_empty_iff.mpr (fun i _ => by have := (hd₁ i).1; omega),
        Finset.filter_eq_empty_iff.mpr (fun j _ => by have := (hd₂ j).1; omega)]
      simp
    | succ k =>
      rw [← Module.finrank_fintype_fun_eq_card K, ← Module.finrank_fintype_fun_eq_card K,
        ← (JordanBlock.piShiftBottomLayerEquiv K d₁ k).finrank_eq,
        ← (JordanBlock.piShiftBottomLayerEquiv K d₂ k).finrank_eq,
        ← (BottomLayer.equiv e₁ he₁ k).finrank_eq, ← (BottomLayer.equiv e₂ he₂ k).finrank_eq, hfr k]
  let φ : ∀ s : ℕ, {i : Fin m₁ // d₁ i = s} ≃ {j : Fin m₂ // d₂ j = s} :=
    fun s => Fintype.equivOfCardEq (hfiber s)
  let σ : Fin m₁ ≃ Fin m₂ :=
    (Equiv.sigmaFiberEquiv d₁).symm.trans
      ((Equiv.sigmaCongrRight φ).trans (Equiv.sigmaFiberEquiv d₂))
  have hσ : ∀ i : Fin m₁, d₂ (σ i) = d₁ i := fun i => (φ (d₁ i) ⟨i, rfl⟩).2
  let eσ : (∀ i : Fin m₁, Fin (d₁ i) → K) ≃ₗ[K] (∀ j : Fin m₂, Fin (d₂ j) → K) :=
    (LinearEquiv.piCongrRight fun i => LinearEquiv.funCongrLeft K K (finCongr (hσ i))).trans
      (LinearEquiv.piCongrLeft K (fun j => Fin (d₂ j) → K) σ)
  have heσ : eσ.toLinearMap ∘ₗ LinearMap.piMap (fun i => JordanBlock.shift K (d₁ i)) =
      LinearMap.piMap (fun j => JordanBlock.shift K (d₂ j)) ∘ₗ eσ.toLinearMap :=
    (symm_comp_eq_comp_symm (e₁ := eσ.symm) (e₂ := eσ.symm) <|
      LinearMap.ext fun g => funext fun i => funext fun a => by
        simp [eσ, LinearEquiv.piCongrLeft, LinearMap.piMap, JordanBlock.shift_apply])
  exact ⟨e₁.trans (eσ.trans e₂.symm),
    trans_intertwine he₁ (trans_intertwine heσ (symm_comp_eq_comp_symm he₂))⟩

/-- Multiplying a finite-dimensional nilpotent endomorphism `N` over `[DivisionRing K]` by any
commuting unit `u : (Module.End K V)ˣ` produces a linearly conjugate endomorphism (subsuming
Cayley transforms, inverse unipotents, and scalar rescalings). -/
theorem exists_equiv_mul_unit {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]
    [Module.Finite K V] {u : (Module.End K V)ˣ} {N : Module.End K V}
    (hu : Commute (u : Module.End K V) N) (hN : IsNilpotent N) :
    ∃ e : V ≃ₗ[K] V, e.toLinearMap ∘ₗ N = ((u : Module.End K V) * N) ∘ₗ e.toLinearMap :=
  exists_equiv_of_finrank_bottomLayer_eq hN
    (let ⟨n, hn⟩ := hN; ⟨n, by rw [hu.mul_pow, hn, mul_zero]⟩)
    fun k => (BottomLayer.mulUnitEquiv hu k).symm.finrank_eq

section FieldDual

variable {K : Type*} [Field K] {V : Type u} [AddCommGroup V] [Module K V]

/-- Canonical field-level duality `BottomLayer N.dualMap k ≃ₗ[K] Module.Dual K (BottomLayer N k)`
for an arbitrary `[Field K]` and arbitrary vector space `V` (no `[Module.Finite K V]`). -/
noncomputable def BottomLayer.dualEquiv (N : Module.End K V) (k : ℕ) :
    BottomLayer N.dualMap k ≃ₗ[K] Module.Dual K (BottomLayer N k) := by
  have hfact : ∀ {U W : Type u} [AddCommGroup U] [Module K U] [AddCommGroup W] [Module K W]
      (f : U →ₗ[K] W) (g : U →ₗ[K] K), ker f ≤ ker g → ∃ η : W →ₗ[K] K, η ∘ₗ f = g :=
    fun f g h =>
      let ⟨η, hη⟩ :=
        ((Submodule.liftQ (ker f) g h).comp f.quotKerEquivRange.symm.toLinearMap).exists_extend
      ⟨η, LinearMap.ext fun u => by
        have h2 : f.quotKerEquivRange.symm ⟨f u, ⟨u, rfl⟩⟩ = Submodule.Quotient.mk u :=
          f.quotKerEquivRange.injective (by rw [LinearEquiv.apply_symm_apply]; rfl)
        simpa [h2] using LinearMap.congr_fun hη ⟨f u, ⟨u, rfl⟩⟩⟩
  let pair : ↥(ker N.dualMap ⊓ range (N.dualMap ^ k)) →ₗ[K] Module.Dual K (TopLayer N k) :=
    { toFun := fun φ => Submodule.liftQ _ (φ.1.comp (ker (N ^ (k + 1))).subtype) fun ⟨v, _⟩ hv => by
        rcases Submodule.mem_sup.mp hv with ⟨u, hu, _, ⟨⟨y, rfl⟩, _⟩, rfl⟩
        obtain ⟨η, hη⟩ := φ.2.2
        have h1 : φ.1 u = 0 := by
          rw [← hη, LinearMap.dualMap_pow, dualMap_apply, mem_ker.mp hu, _root_.map_zero]
        have h2 : φ.1 (N y) = 0 := LinearMap.congr_fun (mem_ker.mp φ.2.1) y
        simp [h1, h2]
      map_add' := fun _ _ => LinearMap.ext fun z => Submodule.Quotient.induction_on _ z fun _ => rfl
      map_smul' := fun _ _ => LinearMap.ext fun z => Submodule.Quotient.induction_on _ z fun _ => rfl }
  let Φ : BottomLayer N.dualMap k →ₗ[K] Module.Dual K (TopLayer N k) :=
    Submodule.liftQ _ pair fun ⟨φ, _⟩ ⟨_, η, hη⟩ => LinearMap.ext fun z =>
      Submodule.Quotient.induction_on _ z fun ⟨v, hv⟩ => by
        have hφ : (N.dualMap ^ (k + 1)) η = φ := hη
        change φ v = 0
        rw [← hφ, LinearMap.dualMap_pow, dualMap_apply, mem_ker.mp hv, _root_.map_zero]
  refine (LinearEquiv.ofBijective Φ ⟨(injective_iff_map_eq_zero Φ).mpr fun z hz => ?_, fun β => ?_⟩).trans
    (BottomLayer.shiftEquiv N k).symm.dualMap
  · refine Submodule.Quotient.induction_on _ z (fun ⟨φ, hφ⟩ hz => ?_) hz
    obtain ⟨η, hη⟩ := hfact (N ^ (k + 1)) φ fun v hv =>
      mem_ker.mpr (LinearMap.congr_fun hz (Submodule.Quotient.mk ⟨v, hv⟩))
    exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨hφ.1, η, by rw [LinearMap.dualMap_pow]; exact hη⟩
  · let q' := (range N).mkQ.comp (ker (N ^ (k + 1))).subtype
    let β' : ↥(ker (N ^ (k + 1))) →ₗ[K] K := β.comp (Submodule.mkQ _)
    obtain ⟨ψ, hψ⟩ := hfact q' β' fun ⟨v, hv⟩ hvr => by
      have hrv : v ∈ range N := (Submodule.Quotient.mk_eq_zero (range N)).mp (mem_ker.mp hvr)
      have hz : (Submodule.Quotient.mk ⟨v, hv⟩ : TopLayer N k) = 0 :=
        (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.mem_sup_right ⟨hrv, hv⟩)
      exact mem_ker.mpr (by change β (Submodule.Quotient.mk ⟨v, hv⟩) = 0; rw [hz, _root_.map_zero])
    let φ : Module.Dual K V := ψ.comp (range N).mkQ
    have hφ_ker : ∀ v (hv : v ∈ ker (N ^ (k + 1))), φ v = β (Submodule.Quotient.mk ⟨v, hv⟩) :=
      fun v hv => LinearMap.congr_fun hψ ⟨v, hv⟩
    have hφ_rg : φ ∈ ker N.dualMap := mem_ker.mpr <| LinearMap.ext fun v => by
      change ψ ((range N).mkQ (N v)) = 0
      rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero (range N)).mpr ⟨v, rfl⟩,
        _root_.map_zero]
    obtain ⟨η, hη⟩ := hfact (N ^ k) φ fun v hv => by
      have hz : (Submodule.Quotient.mk ⟨v, (iterateKer N).mono k.le_succ hv⟩ : TopLayer N k) = 0 :=
        (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.mem_sup_left hv)
      rw [mem_ker, hφ_ker v ((iterateKer N).mono k.le_succ hv), hz, _root_.map_zero]
    exact ⟨Submodule.Quotient.mk ⟨φ, hφ_rg, η, by rw [LinearMap.dualMap_pow]; exact hη⟩,
      LinearMap.ext fun z => Submodule.Quotient.induction_on _ z fun ⟨v, hv⟩ => hφ_ker v hv⟩

/-- Naturality of `BottomLayer.dualEquiv` under any intertwining linear map `T : V →ₗ[K] W`
(with no `[Module.Finite]` hypothesis). -/
theorem BottomLayer.dualEquiv_natural {W : Type*} [AddCommGroup W] [Module K W]
    {N₁ : Module.End K V} {N₂ : Module.End K W} {T : V →ₗ[K] W} (hT : T ∘ₗ N₁ = N₂ ∘ₗ T) (k : ℕ) :
    (BottomLayer.dualEquiv N₁ k).toLinearMap ∘ₗ
        BottomLayer.map (show T.dualMap ∘ₗ N₂.dualMap = N₁.dualMap ∘ₗ T.dualMap by
          rw [LinearMap.dualMap_comp_dualMap, LinearMap.dualMap_comp_dualMap, hT]) k =
      (BottomLayer.map hT k).dualMap ∘ₗ (BottomLayer.dualEquiv N₂ k).toLinearMap := by
  refine LinearMap.ext fun z => Submodule.Quotient.induction_on _ z fun ⟨φ, _⟩ =>
    LinearMap.ext fun w => ?_
  obtain ⟨u, rfl⟩ := (BottomLayer.shiftEquiv N₁ k).surjective w
  refine Submodule.Quotient.induction_on _ u fun ⟨v, hv⟩ => ?_
  have hsh : BottomLayer.map hT k (BottomLayer.shiftEquiv N₁ k (Submodule.Quotient.mk ⟨v, hv⟩)) =
      BottomLayer.shiftEquiv N₂ k (Submodule.Quotient.mk ⟨T v, mapsTo_ker_pow hT (k + 1) hv⟩) :=
    congrArg Submodule.Quotient.mk (Subtype.ext (LinearMap.congr_fun (comp_pow_eq_pow_comp hT k) v))
  simp only [comp_apply, LinearEquiv.coe_toLinearMap, dualMap_apply, hsh, BottomLayer.map_mk,
    BottomLayer.dualEquiv, LinearEquiv.trans_apply, LinearEquiv.dualMap_apply,
    LinearEquiv.symm_apply_apply]
  rfl

/-- Dualizing an endomorphism on a vector space preserves every `BottomLayer` finrank over an
arbitrary `[Field K]` (no `[Module.Finite K V]` required). -/
theorem finrank_bottomLayer_dualMap (N : Module.End K V) (k : ℕ) :
    Module.finrank K (BottomLayer N.dualMap k) = Module.finrank K (BottomLayer N k) :=
  (BottomLayer.dualEquiv N k).finrank_eq.trans Subspace.dual_finrank_eq

variable [Module.Finite K V]

/-- Any nondegenerate rectangular pairing `B : V →ₗ[K] W →ₗ[K] K` intertwining `N₁` and `N₂`
preserves every `BottomLayer` dimension over an arbitrary `[Field K]` (assuming only
`[Module.Finite K V]`). -/
theorem finrank_bottomLayer_of_nondegenerate {W : Type*} [AddCommGroup W] [Module K W]
    {B : V →ₗ[K] W →ₗ[K] K} (hB : B.Nondegenerate)
    {N₁ : Module.End K V} {N₂ : Module.End K W}
    (hadj : ∀ v w, B (N₁ v) w = B v (N₂ w)) (k : ℕ) :
    Module.finrank K (BottomLayer N₁ k) = Module.finrank K (BottomLayer N₂ k) := by
  have : Module.Finite K W := hB.2.finite_right
  have he : hB.equivDual.toLinearMap ∘ₗ N₁ = N₂.dualMap ∘ₗ hB.equivDual.toLinearMap :=
    LinearMap.ext fun v => LinearMap.ext fun w => hadj v w
  exact (BottomLayer.equiv hB.equivDual he k).finrank_eq.trans (finrank_bottomLayer_dualMap N₂ k)

/-- Any nondegenerate rectangular pairing `B : V →ₗ[K] W →ₗ[K] K` invariant under automorphisms
`e₁ : V ≃ₗ[K] V` and `e₂ : W ≃ₗ[K] W` (`B (e₁ v) (e₂ w) = B v w`) preserves every
`BottomLayer (e - 1)` dimension over an arbitrary `[Field K]` (assuming only
`[Module.Finite K V]`). -/
theorem finrank_bottomLayer_of_invariant_pairing {W : Type*} [AddCommGroup W] [Module K W]
    {B : V →ₗ[K] W →ₗ[K] K} (hB : B.Nondegenerate)
    (e₁ : V ≃ₗ[K] V) (e₂ : W ≃ₗ[K] W)
    (hinv : ∀ v w, B (e₁ v) (e₂ w) = B v w) (k : ℕ) :
    Module.finrank K (BottomLayer (e₁.toLinearMap - 1) k) =
      Module.finrank K (BottomLayer (e₂.toLinearMap - 1) k) := by
  have hadj : ∀ v w, B ((e₁.toLinearMap - 1) v) w = B v ((e₂.symm.toLinearMap - 1) w) :=
    fun v w => by
      have h := hinv v (e₂.symm w)
      rw [e₂.apply_symm_apply] at h
      simp [h]
  exact (finrank_bottomLayer_of_nondegenerate hB hadj k).trans
    (BottomLayer.symmSubOneEquiv e₂ k).finrank_eq

end FieldDual

end Module.End
