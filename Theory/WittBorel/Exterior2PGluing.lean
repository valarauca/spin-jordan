/-
Copyright (c) 2026 Spin-Jordan Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Core.JordanBlock
import ForMathlib.LinearAlgebra.BilinearForm.GradedExteriorPairing
import ForMathlib.LinearAlgebra.ExteriorAlgebra.JordanBlockShift

/-!
# Witt–Borel Gluing on `⋀^p(J_{2p})` (Theorem 2) and Graded Reversal-Pairing Witnesses (Theorem 3)

Thin client of `ForMathlib.LinearAlgebra.ExteriorAlgebra.JordanBlockShift`,
`ForMathlib.LinearAlgebra.BilinearForm.GradedExteriorPairing`, and `Core.JordanBlock`:
1. **Theorem 2 (Witt–Borel gluing & Lie parity obstruction):** proved over arbitrary `[CommRing R]`
   (+ `[Nontrivial R]` only for `finrank`/`blockCount`/obstructions) with `hp : p.Prime` and
   `hp0 : (p : R) = 0`, uniformly for all primes `p ≥ 2` except the exact `p ≠ 2` boundary for
   `(e₁ + e_p) ^ (p ^ 2 - p) = e₁ ^ (p ^ 2 - p)` and `Odd p` for `¬ HasParity`.
2. **Theorem 3 (arbitrary `[Field K]`):** `BottomLayer e₁ 0` radical-quotient identification and
   all-`k` graded `e_a`-chain linear-independence witness on `⋀[K]^a (Fin d → K)`.
-/

open LinearMap Module.End
open scoped DirectSum TensorProduct

namespace Theory.WittBorel

noncomputable abbrev extShiftDeriv (R : Type*) [CommRing R] (a d : ℕ) :
    Module.End R ↥(⋀[R]^a (Fin d → R)) :=
  exteriorPower.deriv a (JordanBlock.shift R d)

noncomputable abbrev extShiftMap (R : Type*) [CommRing R] (a d : ℕ) :
    Module.End R ↥(⋀[R]^a (Fin d → R)) :=
  exteriorPower.map a (JordanBlock.shift R d)

noncomputable abbrev extWeightGrade (R : Type*) [CommRing R] (a d : ℕ) :
    ℕ → Submodule R ↥(⋀[R]^a (Fin d → R)) :=
  (TensorPower.PermSplitting.exteriorPower R (Fin d → R) a).grade
    (JordanBlock.shiftedGrade R d 0 1)

noncomputable abbrev extBottomLayerGrade (R : Type*) [CommRing R] (a d k : ℕ) :
    ℕ → Submodule R (Module.End.BottomLayer (extShiftDeriv R a d) k) :=
  Module.End.bottomLayerGrade (extWeightGrade R a d) (extShiftDeriv R a d) k

noncomputable abbrev extLowBasis (R : Type*) [CommRing R] (a : ℕ) :
    ↥(⋀[R]^a (Fin (2 * a) → R)) :=
  JordanBlock.extLowBasis R a

noncomputable abbrev extTopBasis (R : Type*) [CommRing R] (a : ℕ) :
    ↥(⋀[R]^a (Fin (2 * a) → R)) :=
  JordanBlock.extTopBasis R a

/-! ### Section 1: Theorem 2 — Witt–Borel Gluing on `⋀^p(J_{2p})` over `[CommRing R]` -/

section Theorem2

variable {R : Type*} [CommRing R] {p : ℕ} (hp : p.Prime) (hp0 : (p : R) = 0)
include hp hp0

theorem extShiftDeriv_pow_sub_eq_deriv_pow :
    extShiftDeriv R p (2 * p) ^ (p ^ 2 - p) =
      exteriorPower.deriv p (JordanBlock.shift R (2 * p) ^ p) ^ (p - 1) := by
  have hp_pow : extShiftDeriv R p (2 * p) ^ p =
      exteriorPower.deriv p (JordanBlock.shift R (2 * p) ^ p) :=
    exteriorPower.deriv_pow_of_choose_eq_zero p hp.ne_zero (fun k h1 h2 => by
      obtain ⟨m, hm⟩ := hp.dvd_choose_self (Nat.ne_of_gt h1) h2
      rw [hm, Nat.cast_mul, hp0, zero_mul]) _
  rw [show p ^ 2 - p = p * (p - 1) by rw [Nat.mul_sub_left_distrib, sq, mul_one], pow_mul, hp_pow]

theorem extShiftDeriv_pow_succ_eq_zero :
    extShiftDeriv R p (2 * p) ^ (p ^ 2 - p + 1) = 0 := by
  rw [pow_succ', extShiftDeriv_pow_sub_eq_deriv_pow hp hp0, Module.End.mul_eq_comp]
  exact JordanBlock.extShiftDeriv_comp_pow_sub_one hp.two_le

theorem extShiftMap_extShiftDeriv_pow_lowBasis :
    extShiftMap R p (2 * p) ((extShiftDeriv R p (2 * p) ^ (p ^ 2 - p)) (extLowBasis R p)) =
      -extTopBasis R p := by
  have hsign : ((Equiv.Perm.sign (finRotate p) : ℤ) : R) = 1 := by
    rw [sign_finRotate, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one, Int.cast_pow,
      Int.cast_neg, Int.cast_one]
    exact neg_one_pow_sub_one_eq_one hp.one_le fun k h1 h2 => by
      obtain ⟨m, hm⟩ := hp.dvd_choose_self (Nat.ne_of_gt h1) h2
      rw [hm, Nat.cast_mul, hp0, zero_mul]
  rw [extShiftDeriv_pow_sub_eq_deriv_pow hp hp0,
    JordanBlock.extShiftPowDeriv_pow_sub_one_lowBasis hp.one_le,
    natCast_factorial_sub_one_eq_neg_one hp hp0, neg_one_smul, map_neg,
    JordanBlock.extShiftMap_extGluingVec hp.one_le]
  change -(((Equiv.Perm.sign (finRotate p) : ℤ) : R) • extTopBasis R p) = _
  rw [hsign, one_smul]

theorem extShiftDeriv_pow_extShiftMap_lowBasis :
    (extShiftDeriv R p (2 * p) ^ (p ^ 2 - p)) (extShiftMap R p (2 * p) (extLowBasis R p)) =
      -extTopBasis R p := by
  have hcomm := LinearMap.congr_fun
    (Module.End.comp_pow_eq_pow_comp
      (exteriorPower.map_comp_deriv p (f := JordanBlock.shift R (2 * p)) rfl)
      (p ^ 2 - p)) (extLowBasis R p)
  simpa [LinearMap.comp_apply] using
    hcomm.symm.trans (extShiftMap_extShiftDeriv_pow_lowBasis hp hp0)

theorem extTopBasis_mem_range_extShiftDeriv_pow :
    extTopBasis R p ∈ LinearMap.range (extShiftDeriv R p (2 * p) ^ (p ^ 2 - p)) :=
  ⟨-extShiftMap R p (2 * p) (extLowBasis R p), by
    rw [map_neg, extShiftDeriv_pow_extShiftMap_lowBasis hp hp0, neg_neg]⟩

theorem range_extShiftDeriv_pow :
    LinearMap.range (extShiftDeriv R p (2 * p) ^ (p ^ 2 - p)) =
      Submodule.span R
        {(extShiftDeriv R p (2 * p) ^ (p ^ 2 - p)) (extLowBasis R p), extTopBasis R p} := by
  refine le_antisymm ?_ (Submodule.span_le.mpr ?_)
  · rw [← Submodule.map_top, ← ((Pi.basisFun R (Fin (2 * p))).exteriorPower p).span_eq,
      Submodule.map_span, Submodule.span_le]
    rintro _ ⟨_, ⟨s, rfl⟩, rfl⟩
    by_cases hs : s = JordanBlock.extIntervalSet p (2 * p) 0 (by omega)
    · subst hs
      rw [JordanBlock.basis_extIntervalSet]
      exact Submodule.subset_span (Set.mem_insert _ _)
    · rw [extShiftDeriv_pow_sub_eq_deriv_pow hp hp0]
      obtain ⟨c, hc⟩ :=
        JordanBlock.extShiftPowDeriv_pow_sub_one_basis_ne_lowSet (R := R) hp.one_le hs
      rw [hc]
      exact Submodule.smul_mem _ c (Submodule.subset_span (Set.mem_insert_of_mem _ rfl))
  · rintro x (rfl | rfl)
    · exact ⟨extLowBasis R p, rfl⟩
    · exact extTopBasis_mem_range_extShiftDeriv_pow hp hp0

/-- Ring-level rank-2 identification `range (e₁ ^ (p ^ 2 - p)) ≃ₗ[R] (Fin 2 → R)`. -/
noncomputable def rangeExtShiftDerivPowEquiv :
    ↥(LinearMap.range (extShiftDeriv R p (2 * p) ^ (p ^ 2 - p))) ≃ₗ[R] (Fin 2 → R) := by
  let v : Fin 2 → ↥(⋀[R]^p (Fin (2 * p) → R)) :=
    ![(extShiftDeriv R p (2 * p) ^ (p ^ 2 - p)) (extLowBasis R p), extTopBasis R p]
  have hli : LinearIndependent R v := Fintype.linearIndependent_iff.mpr fun g hg => by
    rw [Fin.sum_univ_two] at hg
    have hmap := congrArg (extShiftMap R p (2 * p)) hg
    simp only [v, Matrix.cons_val_zero, Matrix.cons_val_one, map_add, map_smul,
      map_zero, extShiftMap_extShiftDeriv_pow_lowBasis hp hp0,
      JordanBlock.extShiftMap_extTopBasis hp.one_le, smul_zero, add_zero, smul_neg,
      ← neg_smul] at hmap
    have h0 : g 0 = 0 := neg_eq_zero.mp (JordanBlock.eq_zero_of_smul_extTopBasis hmap)
    rw [h0, zero_smul, zero_add] at hg
    exact Fin.cases h0
      (Fin.cases (JordanBlock.eq_zero_of_smul_extTopBasis hg) fun i => i.elim0)
  have hrng : LinearMap.range (extShiftDeriv R p (2 * p) ^ (p ^ 2 - p)) =
      Submodule.span R (Set.range v) := by
    rw [range_extShiftDeriv_pow hp hp0]
    exact congrArg (Submodule.span R) (Set.ext fun x => by simp [v, or_comm])
  exact (LinearEquiv.ofEq _ _ hrng).trans (Module.Basis.span hli).equivFun

theorem finrank_range_extShiftDeriv_pow [Nontrivial R] :
    Module.finrank R ↥(LinearMap.range (extShiftDeriv R p (2 * p) ^ (p ^ 2 - p))) = 2 := by
  rw [(rangeExtShiftDerivPowEquiv hp hp0).finrank_eq, Module.finrank_fin_fun]

theorem blockCount_extShiftDeriv_top [Nontrivial R] :
    Module.End.blockCount (extShiftDeriv R p (2 * p)) (p ^ 2 - p + 1) = 2 ∧
      ∀ t, p ^ 2 - p + 1 < t → Module.End.blockCount (extShiftDeriv R p (2 * p)) t = 0 := by
  refine ⟨?_, fun t ht => Module.End.blockCount_eq_zero_of_pow_eq_zero
    (extShiftDeriv_pow_succ_eq_zero hp hp0) ht⟩
  simp only [Module.End.blockCount, Nat.add_one_ne_zero, ↓reduceIte]
  rw [Nat.add_sub_cancel, (Module.End.BottomLayer.equivRangeOfPowEqZero _
    (extShiftDeriv_pow_succ_eq_zero hp hp0)).finrank_eq, finrank_range_extShiftDeriv_pow hp hp0]

theorem bottomLayerGrade_extShiftDeriv_top_eq :
    let e₁ := extShiftDeriv R p (2 * p)
    let k := p ^ 2 - p
    let q₁ : Module.End.BottomLayer e₁ k :=
      Submodule.Quotient.mk ⟨(e₁ ^ k) (extLowBasis R p),
        ⟨show e₁ ((e₁ ^ k) (extLowBasis R p)) = 0 by
          rw [← Module.End.mul_apply, ← pow_succ', extShiftDeriv_pow_succ_eq_zero hp hp0]
          rfl, ⟨extLowBasis R p, rfl⟩⟩⟩
    let q₂ : Module.End.BottomLayer e₁ k :=
      Submodule.Quotient.mk ⟨extTopBasis R p,
        ⟨JordanBlock.extShiftDeriv_extTopBasis p,
          extTopBasis_mem_range_extShiftDeriv_pow hp hp0⟩⟩
    extBottomLayerGrade R p (2 * p) k (p * (p - 1) / 2 + k) = Submodule.span R {q₁} ∧
      extBottomLayerGrade R p (2 * p) k (p * (p - 1) / 2 + p ^ 2) = Submodule.span R {q₂} ∧
      ∀ d, d ≠ p * (p - 1) / 2 + k → d ≠ p * (p - 1) / 2 + p ^ 2 →
        extBottomLayerGrade R p (2 * p) k d = ⊥ := by
  intro e₁ k q₁ q₂
  have hv₁ : (e₁ ^ k) (extLowBasis R p) ∈ extWeightGrade R p (2 * p) (p * (p - 1) / 2 + k) := by
    simpa [k, smul_eq_mul, mul_one] using
      (JordanBlock.isGradedShift_extShiftDeriv R p (2 * p)).map_pow_le k (p * (p - 1) / 2)
        ⟨_, by simpa [extLowBasis, JordanBlock.extLowBasis] using
          JordanBlock.extIntervalSet_basis_mem_grade R p (2 * p) 0 (by omega), rfl⟩
  have hv₂ : extTopBasis R p ∈ extWeightGrade R p (2 * p) (p * (p - 1) / 2 + p ^ 2) := by
    simpa [extTopBasis, JordanBlock.extTopBasis, sq] using
      JordanBlock.extIntervalSet_basis_mem_grade R p (2 * p) p (by omega)
  have hne_d : p * (p - 1) / 2 + k ≠ p * (p - 1) / 2 + p ^ 2 := by
    nlinarith [hp.two_le, Nat.sub_add_cancel (show p ≤ p ^ 2 by nlinarith [hp.two_le])]
  have hrng : LinearMap.range (e₁ ^ k) =
      Submodule.span R (Set.range ![(e₁ ^ k) (extLowBasis R p), extTopBasis R p]) := by
    rw [range_extShiftDeriv_pow hp hp0]
    exact congrArg (Submodule.span R) (Set.ext fun x => by simp [e₁, k, or_comm])
  obtain ⟨hsp, hbot⟩ := Module.End.bottomLayerGrade_of_range_pow_eq_span
    (JordanBlock.isGradedShift_extShiftDeriv R p (2 * p)) (extShiftDeriv_pow_succ_eq_zero hp hp0)
    (v := ![(e₁ ^ k) (extLowBasis R p), extTopBasis R p])
    (d := ![p * (p - 1) / 2 + k, p * (p - 1) / 2 + p ^ 2])
    (fun i j hij => by
      fin_cases i <;> fin_cases j <;>
        first | rfl | exact absurd hij hne_d | exact absurd hij hne_d.symm)
    (Fin.cases hv₁ (Fin.cases hv₂ fun i => i.elim0)) hrng
  exact ⟨hsp 0, hsp 1, fun d hd1 hd2 => hbot d (Fin.cases hd1 (Fin.cases hd2 fun i => i.elim0))⟩

/-- Exact Witt–Borel gluing isomorphism between the `-p`-offset and `+p`-offset graded components
of `BottomLayer e₁ (p ^ 2 - p)`, induced by `BottomLayer.map`. -/
noncomputable def extShiftMap_bottomLayer_gradeEquiv :
    ↥(extBottomLayerGrade R p (2 * p) (p ^ 2 - p) (p * (p - 1) / 2 + (p ^ 2 - p))) ≃ₗ[R]
      ↥(extBottomLayerGrade R p (2 * p) (p ^ 2 - p) (p * (p - 1) / 2 + p ^ 2)) := by
  have hdeg : p * (p - 1) / 2 + (p ^ 2 - p) + p • 1 = p * (p - 1) / 2 + p ^ 2 := by
    rw [smul_eq_mul, mul_one, add_assoc, Nat.sub_add_cancel (by nlinarith [hp.one_le])]
  have hmaps : ∀ x ∈ extBottomLayerGrade R p (2 * p) (p ^ 2 - p) (p * (p - 1) / 2 + (p ^ 2 - p)),
      Module.End.BottomLayer.map
        (exteriorPower.map_comp_deriv p (f := JordanBlock.shift R (2 * p)) rfl) (p ^ 2 - p) x ∈
      extBottomLayerGrade R p (2 * p) (p ^ 2 - p) (p * (p - 1) / 2 + p ^ 2) := fun x hx => by
    rw [← hdeg]
    exact Module.End.map_bottomLayerGrade_le (G := extWeightGrade R p (2 * p))
      (e := extShiftDeriv R p (2 * p)) (f := extShiftMap R p (2 * p)) (σ := fun d => d + p • 1)
      (exteriorPower.map_grade_le p (JordanBlock.shift_mapsTo_shiftedGrade R (2 * p) (0 : ℕ) 1))
      (exteriorPower.map_comp_deriv p (f := JordanBlock.shift R (2 * p)) rfl)
      (p ^ 2 - p) (p * (p - 1) / 2 + (p ^ 2 - p)) ⟨x, hx, rfl⟩
  have h1 := (bottomLayerGrade_extShiftDeriv_top_eq hp hp0).1
  have h2 := (bottomLayerGrade_extShiftDeriv_top_eq hp hp0).2.1
  exact Submodule.linearEquivOfSpanSingleton (u := (-1 : Rˣ))
    (f := Module.End.BottomLayer.map
      (exteriorPower.map_comp_deriv p (f := JordanBlock.shift R (2 * p)) rfl) (p ^ 2 - p))
    h1 h2 hmaps
    (Module.End.BottomLayer.map_mk_eq_smul_mk
      (exteriorPower.map_comp_deriv p (f := JordanBlock.shift R (2 * p)) rfl) (p ^ 2 - p) _ _ (by
        rw [Units.val_neg, Units.val_one, neg_one_smul]
        exact extShiftMap_extShiftDeriv_pow_lowBasis hp hp0))
    (fun _ hc => JordanBlock.eq_zero_of_smul_extTopBasis
      ((Module.End.BottomLayer.smul_mk_eq_zero_iff (extShiftDeriv R p (2 * p))
        (extShiftDeriv_pow_succ_eq_zero hp hp0) _).mp hc))

theorem extShiftMap_bottomLayer_gradeEquiv_apply
    (x : ↥(extBottomLayerGrade R p (2 * p) (p ^ 2 - p) (p * (p - 1) / 2 + (p ^ 2 - p)))) :
    (extShiftMap_bottomLayer_gradeEquiv (R := R) hp hp0 x :
        Module.End.BottomLayer (extShiftDeriv R p (2 * p)) (p ^ 2 - p)) =
      Module.End.BottomLayer.map
        (exteriorPower.map_comp_deriv p (f := JordanBlock.shift R (2 * p)) rfl) (p ^ 2 - p) x.1 :=
  rfl

theorem bottomLayerGrade_extShiftDeriv_top [Nontrivial R] :
    Module.finrank R
        ↥(extBottomLayerGrade R p (2 * p) (p ^ 2 - p) (p * (p - 1) / 2 + (p ^ 2 - p))) = 1 ∧
      Module.finrank R
        ↥(extBottomLayerGrade R p (2 * p) (p ^ 2 - p) (p * (p - 1) / 2 + p ^ 2)) = 1 ∧
      ∀ d, d ≠ p * (p - 1) / 2 + (p ^ 2 - p) → d ≠ p * (p - 1) / 2 + p ^ 2 →
        extBottomLayerGrade R p (2 * p) (p ^ 2 - p) d = ⊥ := by
  obtain ⟨_, h2, h3⟩ := bottomLayerGrade_extShiftDeriv_top_eq hp hp0
  have hfin2 : Module.finrank R
      ↥(extBottomLayerGrade R p (2 * p) (p ^ 2 - p) (p * (p - 1) / 2 + p ^ 2)) = 1 := by
    rw [(LinearEquiv.ofEq _ _ h2).finrank_eq]
    exact Submodule.finrank_span_singleton_of_injective_smul fun _ hc =>
      JordanBlock.eq_zero_of_smul_extTopBasis
        ((Module.End.BottomLayer.smul_mk_eq_zero_iff (extShiftDeriv R p (2 * p))
          (extShiftDeriv_pow_succ_eq_zero hp hp0) _).mp hc)
  exact ⟨(extShiftMap_bottomLayer_gradeEquiv (R := R) hp hp0).finrank_eq.trans hfin2, hfin2, h3⟩

theorem not_isCenteredBottomLayer_extShiftDeriv_top [Nontrivial R] :
    ¬ Module.End.IsCenteredBottomLayer (extWeightGrade R p (2 * p))
        (extShiftDeriv R p (2 * p)) 1 (p * (2 * p - 1)) (p ^ 2 - p) := fun hc => by
  have heven : 2 * (p * (p - 1) / 2) = p * (p - 1) :=
    Nat.mul_div_cancel' (Nat.even_mul_pred_self p).two_dvd
  have hne : 2 • (p * (p - 1) / 2 + p ^ 2) ≠ p * (2 * p - 1) + (p ^ 2 - p) • 1 := by
    have hp2 := hp.two_le
    simp only [smul_eq_mul, mul_one, mul_add, heven]
    zify [hp.one_le, show 1 ≤ 2 * p by omega, show p ≤ p ^ 2 by nlinarith]
    nlinarith
  have hfin := (bottomLayerGrade_extShiftDeriv_top hp hp0).2.1
  rw [(LinearEquiv.ofEq _ _ (hc (p * (p - 1) / 2 + p ^ 2) hne)).finrank_eq, finrank_bot] at hfin
  exact absurd hfin (by norm_num)

/-- All-odd-`p` Lie parity obstruction on `⋀^p(J_{2p})` over `[CommRing R] [Nontrivial R]`. -/
theorem not_hasParity_extShiftDeriv_two_mul_prime [Nontrivial R] (hpOdd : Odd p) :
    ¬ Module.End.HasParity p (extShiftDeriv R p (2 * p)) (p * (2 * p - 1) + 1) := fun hpar => by
  have hndvd : ¬ p ∣ (p ^ 2 - p + 1) := fun hdvd => by
    rw [show p ^ 2 - p = p * (p - 1) by rw [Nat.mul_sub_left_distrib, sq, mul_one]] at hdvd
    exact hp.not_dvd_one ((Nat.dvd_add_right (dvd_mul_right p (p - 1))).mp hdvd)
  have hmod := hpar (p ^ 2 - p + 1) (Nat.succ_pos _) hndvd (by
    rw [(blockCount_extShiftDeriv_top hp hp0).1]
    norm_num)
  obtain ⟨m, rfl⟩ := hpOdd
  have hsq : (2 * m + 1) ^ 2 = 4 * m ^ 2 + 4 * m + 1 := by ring
  have hprod : (2 * m + 1) * (2 * (2 * m + 1) - 1) = 8 * m ^ 2 + 6 * m + 1 := by
    rw [show 2 * (2 * m + 1) - 1 = 4 * m + 1 by omega]
    ring
  rw [hsq, hprod] at hmod
  omega

theorem extShiftDeriv_add_map_pow_mul {m : ℕ} (hm : m ≠ 0) :
    (extShiftDeriv R p (2 * p) + extShiftMap R p (2 * p)) ^ (p * m) =
      extShiftDeriv R p (2 * p) ^ (p * m) + (extShiftMap R p (2 * p) ^ p) ^ m := by
  have hcomm : Commute (extShiftDeriv R p (2 * p)) (extShiftMap R p (2 * p)) :=
    (exteriorPower.map_comp_deriv p (f := JordanBlock.shift R (2 * p)) rfl).symm
  have hp_pow : (extShiftDeriv R p (2 * p) + extShiftMap R p (2 * p)) ^ p =
      extShiftDeriv R p (2 * p) ^ p + extShiftMap R p (2 * p) ^ p :=
    hcomm.add_pow_eq_add_pow_of_choose_eq_zero hp.ne_zero fun k h1 h2 =>
      natCast_end_eq_zero_of_natCast_eq_zero (R := R) (by
        obtain ⟨q, hq⟩ := hp.dvd_choose_self (Nat.ne_of_gt h1) h2
        rw [hq, Nat.cast_mul, hp0, zero_mul])
  have hab : extShiftDeriv R p (2 * p) ^ p * extShiftMap R p (2 * p) ^ p = 0 :=
    JordanBlock.pow_comp_extShiftMap_pow_eq_zero hp.one_le hp.one_le
      (JordanBlock.extShiftDeriv_extTopBasis p)
  have hba : extShiftMap R p (2 * p) ^ p * extShiftDeriv R p (2 * p) ^ p = 0 :=
    ((hcomm.pow_pow p p).eq).symm.trans hab
  rw [pow_mul, hp_pow, add_pow_eq_add_pow_of_mul_eq_zero hab hba hm, ← pow_mul]

theorem extShiftDeriv_add_map_pow_eq (hp2 : p ≠ 2) :
    (extShiftDeriv R p (2 * p) + extShiftMap R p (2 * p)) ^ (p ^ 2 - p) =
      extShiftDeriv R p (2 * p) ^ (p ^ 2 - p) := by
  have hep_sq : (extShiftMap R p (2 * p) ^ p) ^ 2 = 0 := by
    rw [sq]
    exact JordanBlock.pow_comp_extShiftMap_pow_eq_zero hp.one_le hp.one_le
      (JordanBlock.extShiftMap_extTopBasis hp.one_le)
  have hge2 : 2 ≤ p - 1 := by
    have := hp.two_le
    omega
  rw [show p ^ 2 - p = p * (p - 1) by rw [Nat.mul_sub_left_distrib, sq, mul_one],
    extShiftDeriv_add_map_pow_mul hp hp0 (by omega), ← Nat.add_sub_cancel' hge2, pow_add, hep_sq,
    zero_mul, add_zero]

theorem extShiftDeriv_add_map_pow_succ_eq_comp :
    (extShiftDeriv R p (2 * p) + extShiftMap R p (2 * p)) ^ (p ^ 2 - p + 1) =
      extShiftMap R p (2 * p) ∘ₗ extShiftDeriv R p (2 * p) ^ (p ^ 2 - p) := by
  have hkill : (extShiftDeriv R p (2 * p) + extShiftMap R p (2 * p)) *
      extShiftMap R p (2 * p) ^ p = 0 := by
    simpa using JordanBlock.pow_comp_extShiftMap_pow_eq_zero (n := 1) hp.one_le le_rfl (by
      rw [LinearMap.add_apply, JordanBlock.extShiftDeriv_extTopBasis,
        JordanBlock.extShiftMap_extTopBasis hp.one_le, add_zero])
  have hmul : p ^ 2 - p = p * (p - 1) := by rw [Nat.mul_sub_left_distrib, sq, mul_one]
  have hpow : (extShiftMap R p (2 * p) ^ p) ^ (p - 1) =
      extShiftMap R p (2 * p) ^ p * (extShiftMap R p (2 * p) ^ p) ^ (p - 2) := by
    rw [← pow_succ', show p - 2 + 1 = p - 1 by have := hp.two_le; omega]
  rw [pow_succ', hmul, extShiftDeriv_add_map_pow_mul hp hp0 (Nat.sub_ne_zero_of_lt hp.one_lt),
    mul_add, hpow, ← mul_assoc, hkill, zero_mul, add_zero, add_mul, ← hmul, ← pow_succ',
    extShiftDeriv_pow_succ_eq_zero hp hp0, zero_add]
  rfl

theorem extShiftDeriv_add_map_pow_succ_lowBasis :
    ((extShiftDeriv R p (2 * p) + extShiftMap R p (2 * p)) ^ (p ^ 2 - p + 1)) (extLowBasis R p) =
      -extTopBasis R p := by
  rw [extShiftDeriv_add_map_pow_succ_eq_comp hp hp0, LinearMap.comp_apply,
    extShiftMap_extShiftDeriv_pow_lowBasis hp hp0]

theorem range_extShiftDeriv_add_map_pow_succ :
    LinearMap.range ((extShiftDeriv R p (2 * p) + extShiftMap R p (2 * p)) ^ (p ^ 2 - p + 1)) =
      Submodule.span R {extTopBasis R p} := by
  rw [extShiftDeriv_add_map_pow_succ_eq_comp hp hp0, LinearMap.range_comp,
    range_extShiftDeriv_pow hp hp0, Submodule.map_span]
  refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
  · rintro _ ⟨_, (rfl | rfl), rfl⟩
    · rw [extShiftMap_extShiftDeriv_pow_lowBasis hp hp0]
      exact neg_mem (Submodule.subset_span rfl)
    · rw [JordanBlock.extShiftMap_extTopBasis hp.one_le]
      exact Submodule.zero_mem _
  · rintro _ rfl
    exact neg_neg (extTopBasis R p) ▸ neg_mem (Submodule.subset_span
      ⟨_, Set.mem_insert _ _, extShiftMap_extShiftDeriv_pow_lowBasis hp hp0⟩)

theorem finrank_range_extShiftDeriv_add_map_pow_succ [Nontrivial R] :
    Module.finrank R ↥(LinearMap.range
      ((extShiftDeriv R p (2 * p) + extShiftMap R p (2 * p)) ^ (p ^ 2 - p + 1))) = 1 := by
  rw [range_extShiftDeriv_add_map_pow_succ hp hp0]
  exact Submodule.finrank_span_singleton_of_injective_smul fun _ =>
    JordanBlock.eq_zero_of_smul_extTopBasis

theorem extShiftDeriv_add_map_pow_add_two_eq_zero :
    (extShiftDeriv R p (2 * p) + extShiftMap R p (2 * p)) ^ (p ^ 2 - p + 2) = 0 :=
  LinearMap.ext fun x => by
    rw [show p ^ 2 - p + 2 = (p ^ 2 - p + 1) + 1 by omega, pow_succ', Module.End.mul_apply,
      LinearMap.zero_apply]
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp
      (range_extShiftDeriv_add_map_pow_succ hp hp0 ▸ LinearMap.mem_range_self _ x)
    rw [← hc, map_smul, LinearMap.add_apply, JordanBlock.extShiftDeriv_extTopBasis,
      JordanBlock.extShiftMap_extTopBasis hp.one_le, add_zero, smul_zero]

theorem subsingleton_bottomLayer_extShiftDeriv_add_map :
    Subsingleton (Module.End.BottomLayer
      (extShiftDeriv R p (2 * p) + extShiftMap R p (2 * p)) (p ^ 2 - p)) := by
  rw [Module.End.BottomLayer.subsingleton_iff, range_extShiftDeriv_add_map_pow_succ hp hp0]
  rintro x ⟨hxker, ⟨y, rfl⟩⟩
  let S := Submodule.span R {(extShiftDeriv R p (2 * p) ^ (p ^ 2 - p)) (extLowBasis R p),
    extTopBasis R p}
  have hrng : ((extShiftDeriv R p (2 * p) + extShiftMap R p (2 * p)) ^ (p ^ 2 - p)) y ∈ S := by
    have hmul : p ^ 2 - p = p * (p - 1) := by rw [Nat.mul_sub_left_distrib, sq, mul_one]
    have h1 : (extShiftDeriv R p (2 * p) ^ (p ^ 2 - p)) y ∈ S := by
      rw [show S = LinearMap.range (extShiftDeriv R p (2 * p) ^ (p ^ 2 - p)) from
        (range_extShiftDeriv_pow hp hp0).symm]
      exact ⟨y, rfl⟩
    have h2 : ((extShiftMap R p (2 * p) ^ p) ^ (p - 1)) y ∈ S := by
      have hm : ((extShiftMap R p (2 * p) ^ p) ^ (p - 1)) y ∈ Submodule.span R {extTopBasis R p} :=
        JordanBlock.range_extShiftMap_pow_le hp.one_le (by have := hp.two_le; omega) ⟨y, rfl⟩
      exact Submodule.span_mono (fun _ h => Set.mem_insert_of_mem _ h) hm
    rw [hmul, extShiftDeriv_add_map_pow_mul hp hp0 (Nat.sub_ne_zero_of_lt hp.one_lt), ← hmul,
      LinearMap.add_apply]
    exact add_mem h1 h2
  obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.mp hrng
  have hv1_ker : extShiftDeriv R p (2 * p)
      ((extShiftDeriv R p (2 * p) ^ (p ^ 2 - p)) (extLowBasis R p)) = 0 := by
    rw [← Module.End.mul_apply, ← pow_succ', extShiftDeriv_pow_succ_eq_zero hp hp0,
      LinearMap.zero_apply]
  rw [SetLike.mem_coe, LinearMap.mem_ker, ← hab, map_add, map_smul, map_smul, LinearMap.add_apply,
    LinearMap.add_apply, JordanBlock.extShiftDeriv_extTopBasis,
    JordanBlock.extShiftMap_extTopBasis hp.one_le, add_zero, smul_zero, add_zero,
    extShiftMap_extShiftDeriv_pow_lowBasis hp hp0, hv1_ker, zero_add, smul_neg,
    ← neg_smul] at hxker
  rw [← hab, neg_eq_zero.mp (JordanBlock.eq_zero_of_smul_extTopBasis hxker), zero_smul, zero_add]
  exact Submodule.smul_mem _ b (Submodule.subset_span rfl)

theorem blockCount_extShiftDeriv_add_map_top [Nontrivial R] :
    Module.End.blockCount (extShiftDeriv R p (2 * p) + extShiftMap R p (2 * p))
        (p ^ 2 - p + 2) = 1 ∧
      Module.End.blockCount (extShiftDeriv R p (2 * p) + extShiftMap R p (2 * p))
        (p ^ 2 - p + 1) = 0 ∧
      ∀ t, p ^ 2 - p + 2 < t →
        Module.End.blockCount (extShiftDeriv R p (2 * p) + extShiftMap R p (2 * p)) t = 0 := by
  have := subsingleton_bottomLayer_extShiftDeriv_add_map hp hp0
  refine ⟨?_, ?_, fun t ht => Module.End.blockCount_eq_zero_of_pow_eq_zero
    (extShiftDeriv_add_map_pow_add_two_eq_zero hp hp0) ht⟩
  · simp only [Module.End.blockCount, show p ^ 2 - p + 2 ≠ 0 by omega, ↓reduceIte]
    rw [show p ^ 2 - p + 2 - 1 = p ^ 2 - p + 1 by omega,
      (Module.End.BottomLayer.equivRangeOfPowEqZero _
        (extShiftDeriv_add_map_pow_add_two_eq_zero hp hp0)).finrank_eq,
      finrank_range_extShiftDeriv_add_map_pow_succ hp hp0]
  · simp only [Module.End.blockCount, Nat.add_one_ne_zero, ↓reduceIte]
    rw [Nat.add_sub_cancel]
    exact Module.finrank_zero_of_subsingleton

end Theorem2

/-! ### Section 2: Theorem 3 — Radical Quotient and All-`k` Graded Chain Witness -/

section Theorem3

variable {K : Type*} [Field K]

/-- Theorem 3(1) on `⋀[K]^a (Fin d → K)` over arbitrary `[Field K]` and all `a, d : ℕ`. -/
noncomputable def extShiftDeriv_bottomLayerZeroEquiv (a d : ℕ) :
    Module.End.BottomLayer (extShiftDeriv K a d) 0 ≃ₗ[K]
      ↥(LinearMap.ker (extShiftDeriv K a d)) ⧸
        LinearMap.ker ((exteriorPower.reversalBilinForm K a d).domRestrict₁₂
          (LinearMap.ker (extShiftDeriv K a d)) (LinearMap.ker (extShiftDeriv K a d))) :=
  LinearMap.BilinForm.bottomLayerZeroEquivQuotKerRestrict
    (exteriorPower.reversalBilinForm_nondegenerate K a d)
    (exteriorPower.reversalBilinForm_isSelfAdjoint_deriv K a d)

section ChainWitness

variable {a d μ k r : ℕ} {x : ↥(⋀[K]^a (Fin d → K))}
  (hxK : x ∈ LinearMap.ker (extShiftDeriv K a d) ⊓ LinearMap.range (extShiftDeriv K a d ^ k))
  (hxG : x ∈ extWeightGrade K a d μ)
include hxK hxG

/-- Theorem 3(2) on `⋀[K]^a (Fin d → K)` for ALL `k : ℕ`: single-pairing `e_a`-chain witness
producing `r` linearly independent classes in `BottomLayer e₁ k`. -/
theorem linearIndependent_pow_extShiftMap_bottomLayer (ha : 1 ≤ a)
    {y : ↥(⋀[K]^a (Fin d → K))} (hy : y ∈ LinearMap.ker (extShiftDeriv K a d ^ (k + 1)))
    (hBxy : exteriorPower.reversalBilinForm K a d ((extShiftMap K a d ^ (r - 1)) x) y ≠ 0) :
    LinearIndependent K fun j : Fin r =>
      (Module.End.BottomLayer.map
        (exteriorPower.map_comp_deriv a (f := JordanBlock.shift K d) rfl) k ^ j.1)
        (Submodule.Quotient.mk ⟨x, hxK⟩) :=
  LinearMap.linearIndependent_pow_bottomLayerMap_of_adjoint
    (JordanBlock.isGradedShift_extShiftDeriv K a d)
    (exteriorPower.map_grade_le a (JordanBlock.shift_mapsTo_shiftedGrade K d 0 1))
    ⟨exteriorPower.reversalBilinForm_isSelfAdjoint_deriv K a d,
      exteriorPower.reversalBilinForm_isSelfAdjoint_map K a d,
      exteriorPower.map_comp_deriv a (f := JordanBlock.shift K d) rfl,
      exteriorPower.map_comp_deriv a (f := JordanBlock.shift K d) rfl⟩
    ⟨hxG, hxK⟩ hy (fun i j hij => Fin.ext (by
      simp only [smul_eq_mul, mul_one, add_right_inj] at hij
      exact Nat.eq_of_mul_eq_mul_right ha hij)) hBxy

theorem pow_extShiftMap_bottomLayer_mem_grade_and_offset
    (hcent : 2 * μ + (r - 1) * a = a * (d - 1) + k) (j : Fin r) :
    (Module.End.BottomLayer.map
        (exteriorPower.map_comp_deriv a (f := JordanBlock.shift K d) rfl) k ^ j.1)
        (Submodule.Quotient.mk ⟨x, hxK⟩) ∈
      extBottomLayerGrade K a d k (μ + j.1 * a) ∧
    2 * ((μ + j.1 * a : ℕ) : ℤ) - ((a * (d - 1) + k : ℕ) : ℤ) =
      (2 * (j.1 : ℤ) - ((r - 1 : ℕ) : ℤ)) * (a : ℤ) := by
  refine ⟨by
    simpa [smul_eq_mul, mul_one] using Module.End.pow_bottomLayerMap_mk_mem_grade
      (exteriorPower.map_grade_le a (JordanBlock.shift_mapsTo_shiftedGrade K d 0 1))
      (exteriorPower.map_comp_deriv a (f := JordanBlock.shift K d) rfl) hxK hxG j.1, ?_⟩
  rw [← hcent]
  push_cast
  ring

end ChainWitness

end Theorem3

end Theory.WittBorel
