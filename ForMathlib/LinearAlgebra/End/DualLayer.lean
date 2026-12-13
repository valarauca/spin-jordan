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
-/

open LinearMap

theorem LinearMap.dualMap_pow {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
    (N : Module.End R M) : ∀ k : ℕ, N.dualMap ^ k = (N ^ k).dualMap
  | 0 => by simp [Module.End.one_eq_id]
  | k + 1 => by
    rw [pow_succ, dualMap_pow N k, Module.End.mul_eq_comp, LinearMap.dualMap_comp_dualMap,
      ← Module.End.mul_eq_comp, ← pow_succ']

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
