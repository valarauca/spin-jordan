/-
Copyright (c) 2026 Spin-Jordan Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ForMathlib.LinearAlgebra.BilinearForm.AdjointOrthogonal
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
* `Module.End.BottomLayer.mulUnitEquiv`, `Module.End.symm_sub_one_mul_comm`,
  `Module.End.symm_sub_one_pow_eq_zero`, and `Module.End.BottomLayer.symmSubOneEquiv` over
  arbitrary `[Ring R]`.
* `Module.End.finrank_bottomLayer_dualMap` and `Module.End.finrank_bottomLayer_of_nondegenerate`
  over arbitrary `[Field K] [Module.Finite K V]`.
* `Module.End.det_one_add_of_isNilpotent`: `LinearMap.det (1 + D) = 1` for every nilpotent
  endomorphism `D` over `[Field K] [Module.Finite K V]`.
* `Module.End.exists_intertwine_lift_of_subsingleton_bottomLayer`: equivariant lifting along a
  surjection over `[DivisionRing K]` when all Jordan blocks of the source have size `≥ q`.
* `Module.End.exists_equiv_of_finrank_bottomLayer_eq`: nilpotent Jordan-normal-form conjugacy
  over arbitrary `[DivisionRing K]` and independent universes from equal `BottomLayer` finranks.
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
      have h0 : q (f (a, z)) = 0 := by rw [LinearMap.mem_ker.mp hx, map_zero]
      have ha : q (f (a, 0)) = 0 := LinearMap.congr_fun hq a
      rw [hfs, map_add, ha, zero_add] at h0
      exact h0
  { toFun := fun x =>
      let z' : ↥(LinearMap.ker (q ∘ₗ f ∘ₗ LinearMap.inr R Y F)) := ⟨x.1.2, hz_mem x⟩
      (⟨x.1.1 + h z', LinearMap.mem_ker.mpr <| by
        have hlift := LinearMap.congr_fun hh z'
        simp only [comp_apply, inl_apply, inr_apply, Submodule.coe_subtype] at hlift ⊢
        rw [show (x.1.1 + h z', (0 : F)) = (x.1.1, 0) + (h z', 0) by simp, map_add, hlift,
          ← hfs, LinearMap.mem_ker.mp x.2]⟩, z')
    invFun := fun ⟨y, z⟩ =>
      ⟨(y.1 - h z, z.1), LinearMap.mem_ker.mpr <| by
        have hlift := LinearMap.congr_fun hh z
        have hy0 : f (y.1, 0) = 0 := LinearMap.mem_ker.mp y.2
        simp only [comp_apply, inl_apply, inr_apply, Submodule.coe_subtype] at hlift
        rw [hfs, show (y.1 - h z, (0 : F)) = (y.1, 0) - (h z, 0) by simp, map_sub,
          hy0, hlift, zero_sub, neg_add_cancel]⟩
    map_add' := fun x₁ x₂ => Prod.ext
      (Subtype.ext <| by
        change x₁.1.1 + x₂.1.1 + h ⟨(x₁ + x₂).1.2, _⟩ = (x₁.1.1 + h _) + (x₂.1.1 + h _)
        rw [show (⟨(x₁ + x₂).1.2, hz_mem (x₁ + x₂)⟩ : ↥(LinearMap.ker _)) =
          ⟨x₁.1.2, hz_mem x₁⟩ + ⟨x₂.1.2, hz_mem x₂⟩ from rfl, map_add]
        abel)
      rfl
    map_smul' := fun r x => Prod.ext
      (Subtype.ext <| by
        change r • x.1.1 + h ⟨(r • x).1.2, _⟩ = r • (x.1.1 + h _)
        rw [show (⟨(r • x).1.2, hz_mem (r • x)⟩ : ↥(LinearMap.ker _)) =
          r • ⟨x.1.2, hz_mem x⟩ from rfl, map_smul, smul_add])
      rfl
    left_inv := fun ⟨⟨a, z⟩, _⟩ => Subtype.ext (Prod.ext (add_sub_cancel_right a _) rfl)
    right_inv := fun ⟨⟨y, _⟩, ⟨z, _⟩⟩ => Prod.ext (Subtype.ext (sub_add_cancel y _)) rfl }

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

end RingUnit

/-- Second-difference `finrank` identity relating `BottomLayer N k` to three consecutive
`range (N ^ ·)` dimensions over an arbitrary `[DivisionRing K] [Module.Finite K V]`. -/
theorem finrank_bottomLayer_add_two_mul_range_pow {K V : Type*} [DivisionRing K] [AddCommGroup V]
    [Module K V] [Module.Finite K V] (N : Module.End K V) (k : ℕ) :
    Module.finrank K (BottomLayer N k) + 2 * Module.finrank K ↥(range (N ^ (k + 1))) =
      Module.finrank K ↥(range (N ^ k)) + Module.finrank K ↥(range (N ^ (k + 2))) := by
  have hrank := (Module.AdditiveInvariant.rank K).bottomLayer_add_two_nsmul_range_pow N k
  simp only [Module.AdditiveInvariant.rank_eval] at hrank
  have hlt_ran : ∀ m, Module.rank K ↥(range (N ^ m)) < Cardinal.aleph0 := fun m =>
    lt_of_le_of_lt (Submodule.rank_le _) (Module.rank_lt_aleph0 K V)
  have hlt_rhs : Module.rank K ↥(range (N ^ k)) + Module.rank K ↥(range (N ^ (k + 2))) <
      Cardinal.aleph0 := Cardinal.add_lt_aleph0 (hlt_ran k) (hlt_ran (k + 2))
  have hlt_lhs : Module.rank K (BottomLayer N k) + 2 • Module.rank K ↥(range (N ^ (k + 1))) <
      Cardinal.aleph0 := hrank.symm ▸ hlt_rhs
  have hnat := congrArg Cardinal.toNat hrank
  rw [Cardinal.toNat_add (lt_of_le_of_lt le_self_add hlt_lhs)
      (lt_of_le_of_lt le_add_self hlt_lhs),
    Cardinal.toNat_add (hlt_ran k) (hlt_ran (k + 2)), Cardinal.toNat_nsmul] at hnat
  exact hnat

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
  have hy_ker : ∀ i : Fin m, (N_Y ^ d i) (y i) = 0 := fun i => by
    rw [show d i = q + (d i - q) by have := hq_le i; omega, pow_add, Module.End.mul_apply,
      show (N_Y ^ (d i - q)) (y i) = _ from rfl]
    rw [← Module.End.mul_apply, ← pow_add, show q + (d i - q) = (d i - q) + q by omega, pow_add,
      Module.End.mul_apply, hN_Y, LinearMap.zero_apply, map_zero]
  let h_i : ∀ i : Fin m, (Fin (d i) → K) →ₗ[K] Y := fun i => JordanBlock.ofKerPow (y i) (hy_ker i)
  let h : M →ₗ[K] Y := (∑ i : Fin m, h_i i ∘ₗ LinearMap.proj i) ∘ₗ e.toLinearMap
  have hS_pow : ∀ (k : ℕ) (i : Fin m) (v : Fin (d i) → K),
      (S ^ k) (Pi.single i v) = Pi.single i ((JordanBlock.shift K (d i) ^ k) v) := fun k i v => by
    induction k with
    | zero => simp [Module.End.one_eq_id]
    | succ k ih =>
      rw [pow_succ', Module.End.mul_apply, ih, pow_succ', Module.End.mul_apply]
      funext j
      rcases eq_or_ne j i with rfl | hji
      · simp [S, Pi.single_eq_same]
      · simp [S, Pi.single_eq_of_ne hji]
  have h_int : h ∘ₗ N_M = N_Y ∘ₗ h := LinearMap.ext fun v => by
    have hev := LinearMap.congr_fun he v
    simp only [comp_apply, LinearEquiv.coe_toLinearMap] at hev
    simp only [h, comp_apply, LinearEquiv.coe_toLinearMap, LinearMap.sum_apply,
      LinearMap.proj_apply, map_sum, hev]
    exact Finset.sum_congr rfl fun i _ =>
      LinearMap.congr_fun (JordanBlock.ofKerPow_intertwine (y i) (hy_ker i)) (e v i)
  refine ⟨h, h_int, ?_⟩
  have he_symm_int := symm_comp_eq_comp_symm he
  have hb : (α ∘ₗ h) ∘ₗ e.symm.toLinearMap = g ∘ₗ e.symm.toLinearMap :=
    (Pi.basis fun i : Fin m => Pi.basisFun K (Fin (d i))).ext fun ⟨i, k⟩ => by
      simp only [comp_apply, LinearEquiv.coe_toLinearMap, Pi.basis_apply, Pi.basisFun_apply]
      have hsingle : Pi.single (M := fun j => Fin (d j) → K) i (Pi.single k (1 : K)) =
          (S ^ k.1) (Pi.single i (Pi.single ⟨0, (hd i).1⟩ 1)) := by
        rw [hS_pow, JordanBlock.shift_pow_single_zero K (hd i).1 k 1]
      have he_pow : e.symm (Pi.single i (Pi.single k (1 : K))) = (N_M ^ k.1) (gen i) := by
        rw [hsingle]
        exact LinearMap.congr_fun (Module.End.comp_pow_eq_pow_comp he_symm_int k.1)
          (Pi.single i (Pi.single ⟨0, (hd i).1⟩ 1))
      have hh_eval : h (e.symm (Pi.single i (Pi.single k (1 : K)))) = (N_Y ^ k.1) (y i) := by
        simp only [h, comp_apply, LinearEquiv.coe_toLinearMap, e.apply_symm_apply,
          LinearMap.sum_apply, LinearMap.proj_apply]
        rw [Finset.sum_eq_single i (fun j _ hji => by simp [Pi.single_eq_of_ne hji])
          (fun hi => absurd (Finset.mem_univ i) hi)]
        simp [h_i, Pi.single_eq_same]
      rw [hh_eval, he_pow, ← comp_apply (f := α),
        Module.End.comp_pow_eq_pow_comp hα_int k.1, comp_apply, hy_α,
        ← comp_apply (f := g), Module.End.comp_pow_eq_pow_comp hg_int k.1, comp_apply]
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
  have hcard : ∀ (m : ℕ) (d : Fin m → ℕ) (_ : ∀ i, 1 ≤ d i) (k : ℕ),
      Module.finrank K (BottomLayer (LinearMap.piMap fun i => JordanBlock.shift K (d i)) k) =
        (Finset.univ.filter fun i : Fin m => d i = k + 1).card := fun m d hd k => by
    rw [(BottomLayer.piEquiv (fun i => JordanBlock.shift K (d i)) k).finrank_eq,
      Module.finrank_pi_fintype, Finset.card_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hdi : d i = k + 1
    · rw [ite_eq_left hdi, show k = d i - 1 by omega,
        (JordanBlock.bottomLayerEquiv K (hd i)).finrank_eq, Module.finrank_self]
    · rw [ite_eq_right hdi]
      have := JordanBlock.subsingleton_bottomLayer K (d := d i) (k := k) (by omega)
      exact Module.finrank_zero_of_subsingleton
  have hfiber : ∀ s : ℕ,
      Fintype.card {i : Fin m₁ // d₁ i = s} = Fintype.card {j : Fin m₂ // d₂ j = s} := fun s => by
    simp only [Fintype.card_subtype]
    cases s with
    | zero =>
      rw [Finset.filter_eq_empty_iff.mpr (fun i _ => by have := (hd₁ i).1; omega),
        Finset.filter_eq_empty_iff.mpr (fun j _ => by have := (hd₂ j).1; omega)]
      simp
    | succ k =>
      rw [← hcard m₁ d₁ (fun i => (hd₁ i).1) k, ← hcard m₂ d₂ (fun j => (hd₂ j).1) k,
        ← (BottomLayer.equiv e₁ he₁ k).finrank_eq, ← (BottomLayer.equiv e₂ he₂ k).finrank_eq, hfr k]
  let φ : ∀ s : ℕ, {i : Fin m₁ // d₁ i = s} ≃ {j : Fin m₂ // d₂ j = s} :=
    fun s => Fintype.equivOfCardEq (hfiber s)
  let σ : Fin m₁ ≃ Fin m₂ :=
    (Equiv.sigmaFiberEquiv d₁).symm.trans
      ((Equiv.sigmaCongrRight φ).trans (Equiv.sigmaFiberEquiv d₂))
  have hσ : ∀ i : Fin m₁, d₂ (σ i) = d₁ i := fun i => (φ (d₁ i) ⟨i, rfl⟩).2
  let eσ : (∀ i : Fin m₁, Fin (d₁ i) → K) ≃ₗ[K] (∀ j : Fin m₂, Fin (d₂ j) → K) :=
    { toFun := fun f j a => f (σ.symm j) ⟨a.1, by
        have := hσ (σ.symm j); rw [σ.apply_symm_apply] at this; omega⟩
      invFun := fun g i a => g (σ i) ⟨a.1, by have := hσ i; omega⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun f => funext fun i => funext fun a => by
        have h : ∀ (i₁ i₂ : Fin m₁) (_ : i₁ = i₂) (b : Fin (d₁ i₂)) (hb : b.1 < d₁ i₁),
            f i₁ ⟨b.1, hb⟩ = f i₂ b := by rintro _ _ rfl _ _; rfl
        exact h (σ.symm (σ i)) i (σ.symm_apply_apply i) a _
      right_inv := fun g => funext fun j => funext fun a => by
        have h : ∀ (j₁ j₂ : Fin m₂) (_ : j₁ = j₂) (b : Fin (d₂ j₂)) (hb : b.1 < d₂ j₁),
            g j₁ ⟨b.1, hb⟩ = g j₂ b := by rintro _ _ rfl _ _; rfl
        exact h (σ (σ.symm j)) j (σ.apply_symm_apply j) a _ }
  have heσ : eσ.toLinearMap ∘ₗ LinearMap.piMap (fun i => JordanBlock.shift K (d₁ i)) =
      LinearMap.piMap (fun j => JordanBlock.shift K (d₂ j)) ∘ₗ eσ.toLinearMap :=
    LinearMap.ext fun f => funext fun j => funext fun a => by
      simp only [comp_apply, LinearMap.piMap, LinearMap.pi_apply, LinearMap.proj_apply,
        eσ, LinearMap.coe_mk, AddHom.coe_mk, JordanBlock.shift_apply]
  refine ⟨e₁.trans (eσ.trans e₂.symm), ?_⟩
  have he₂_symm := symm_comp_eq_comp_symm he₂
  calc (e₁.trans (eσ.trans e₂.symm)).toLinearMap ∘ₗ N₁
      = e₂.symm.toLinearMap ∘ₗ eσ.toLinearMap ∘ₗ (e₁.toLinearMap ∘ₗ N₁) := rfl
    _ = e₂.symm.toLinearMap ∘ₗ (eσ.toLinearMap ∘ₗ
          LinearMap.piMap (fun i => JordanBlock.shift K (d₁ i))) ∘ₗ e₁.toLinearMap := by
        rw [he₁]; rfl
    _ = (e₂.symm.toLinearMap ∘ₗ LinearMap.piMap (fun j => JordanBlock.shift K (d₂ j))) ∘ₗ
          eσ.toLinearMap ∘ₗ e₁.toLinearMap := by
        rw [heσ]; rfl
    _ = N₂ ∘ₗ (e₁.trans (eσ.trans e₂.symm)).toLinearMap := by
        rw [he₂_symm]; rfl

section FieldDual

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [Module.Finite K V]

/-- Dualizing an endomorphism on a finite-dimensional vector space preserves every `BottomLayer`
dimension over an arbitrary `[Field K]`. -/
theorem finrank_bottomLayer_dualMap (N : Module.End K V) (k : ℕ) :
    Module.finrank K (BottomLayer N.dualMap k) = Module.finrank K (BottomLayer N k) := by
  have hN := finrank_bottomLayer_add_two_mul_range_pow N k
  have hNd := finrank_bottomLayer_add_two_mul_range_pow N.dualMap k
  have hrg : ∀ m, Module.finrank K ↥(range (N.dualMap ^ m)) =
      Module.finrank K ↥(range (N ^ m)) := fun m => by
    rw [LinearMap.dualMap_pow, LinearMap.finrank_range_dualMap_eq_finrank_range]
  rw [hrg k, hrg (k + 1), hrg (k + 2)] at hNd
  omega

/-- Any nondegenerate rectangular pairing `B : V →ₗ[K] W →ₗ[K] K` intertwining `N₁` and `N₂`
preserves every `BottomLayer` dimension over an arbitrary `[Field K]` (assuming only
`[Module.Finite K V]`). -/
theorem finrank_bottomLayer_of_nondegenerate {W : Type*} [AddCommGroup W] [Module K W]
    {B : V →ₗ[K] W →ₗ[K] K} (hB : B.Nondegenerate)
    {N₁ : Module.End K V} {N₂ : Module.End K W}
    (hadj : ∀ v w, B (N₁ v) w = B v (N₂ w)) (k : ℕ) :
    Module.finrank K (BottomLayer N₁ k) = Module.finrank K (BottomLayer N₂ k) := by
  have : Module.Finite K W := hB.2.finite_right
  have hinj : Function.Injective B := ker_eq_bot.mp (separatingLeft_iff_ker_eq_bot.mp hB.1)
  have hsurj : Function.Surjective B :=
    (injective_iff_surjective_of_finrank_eq_finrank
      (by rw [hB.finrank_eq, Subspace.dual_finrank_eq])).mp hinj
  let e : V ≃ₗ[K] Module.Dual K W := LinearEquiv.ofBijective B ⟨hinj, hsurj⟩
  have he : e.toLinearMap ∘ₗ N₁ = N₂.dualMap ∘ₗ e.toLinearMap :=
    LinearMap.ext fun v => LinearMap.ext fun w => hadj v w
  exact (BottomLayer.equiv e he k).finrank_eq.trans (finrank_bottomLayer_dualMap N₂ k)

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

/-- Every unipotent endomorphism `1 + D` (`IsNilpotent D`) on a finite-dimensional vector space
over an arbitrary `[Field K]` has determinant `1`. -/
theorem det_one_add_of_isNilpotent {D : Module.End K V} (hD : IsNilpotent D) :
    LinearMap.det (1 + D) = 1 := by
  obtain ⟨n, hn⟩ := hD
  obtain ⟨m, sz, _, e, he⟩ := JordanBlock.exists_jordanDecomposition hn
  have hconj : e.toLinearMap ∘ₗ (1 + D) ∘ₗ e.symm.toLinearMap =
      LinearMap.piMap (fun i => JordanBlock.unip K (sz i)) :=
    LinearMap.ext fun v => by
      have h1 : e (D (e.symm v)) = LinearMap.piMap (fun i => JordanBlock.shift K (sz i)) v := by
        simpa [LinearMap.comp_apply] using LinearMap.congr_fun he (e.symm v)
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearMap.add_apply,
        Module.End.one_apply, map_add, e.apply_symm_apply, h1]
      rfl
  rw [← LinearMap.det_conj (1 + D) e, hconj, LinearMap.det_piMap]
  exact Finset.prod_eq_one fun i _ => JordanBlock.det_unip K (sz i)

end FieldDual

end Module.End
