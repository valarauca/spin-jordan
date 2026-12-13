/-
Copyright (c) 2026 Spin-Jordan Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ForMathlib.LinearAlgebra.End.JordanNormalForm
import ForMathlib.LinearAlgebra.ExteriorAlgebra.DerivPower
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.LinearAlgebra.ExteriorPower.Basis

/-!
# Char-Free Exterior-Power Calculus for `JordanBlock.shift` on `⋀[R]^a (Fin (2 * a) → R)`

Ring-level (`[CommRing R]`, arbitrary `a : ℕ`, zero prime/characteristic/field hypotheses)
identities for `exteriorPower.deriv a (JordanBlock.shift R (2 * a))`,
`exteriorPower.map a (JordanBlock.shift R (2 * a))`, and the `a`-th shift derivation
`P := exteriorPower.deriv a (JordanBlock.shift R (2 * a) ^ a)`:
- contiguous interval basis tuples `extIntervalSet`, `extLowBasis`, `extTopBasis`, `extGluingVec`;
- telescoping vanishing `e₁ (extGluingVec R a) = 0` (`2 ≤ a`);
- rotation identity `e_a (extGluingVec R a) = sign (finRotate a) • extTopBasis R a` (`1 ≤ a`);
- support off `extLowSet` landing in `R ∙ extTopBasis R a`, hence `e₁ ∘ₗ P ^ (a - 1) = 0` (`2 ≤ a`);
- basis evaluation and range/composition annihilation for `e_a ^ a` (`1 ≤ a`).
-/

open LinearMap Module.End
open scoped DirectSum TensorProduct

namespace JordanBlock

/-- Value of `finRotate a i` in `ℕ`: `i + 1` below `a - 1`, and `0` at the last index. -/
theorem finRotate_val_eq {a : ℕ} (i : Fin a) :
    (finRotate a i).1 = if i.1 + 1 < a then i.1 + 1 else 0 := by
  cases a with
  | zero => exact Fin.elim0 i
  | succ n =>
    rw [finRotate_apply, Fin.val_add_one]
    by_cases h : i = Fin.last n
    · rw [ite_eq_left h, ite_eq_right (by rw [h, Fin.val_last]; omega)]
    · rw [ite_eq_right h, ite_eq_left (by
        have hne : i.1 ≠ n := fun heq => h (Fin.ext (by simpa [Fin.val_last] using heq))
        omega)]

/-- Contiguous `a`-element interval `{off, ..., off + a - 1} ⊆ Fin d`. -/
def extIntervalSet (a d off : ℕ) (h : a + off ≤ d) : Set.powersetCard (Fin d) a :=
  ⟨Finset.univ.image fun i : Fin a => ⟨i.1 + off, by omega⟩, by
    change (Finset.univ.image fun i : Fin a => (⟨i.1 + off, by omega⟩ : Fin d)).card = a
    rw [Finset.card_image_of_injective _ fun _ _ heq =>
      Fin.ext (by simpa [Fin.ext_iff] using heq), Finset.card_univ, Fintype.card_fin]⟩

section RingCore

variable (R : Type*) [CommRing R]

/-- Lowest contiguous basis wedge `e_0 ∧ ... ∧ e_{a-1}` in `⋀[R]^a (Fin (2 * a) → R)`. -/
noncomputable def extLowBasis (a : ℕ) : ↥(⋀[R]^a (Fin (2 * a) → R)) :=
  exteriorPower.ιMulti R a fun i : Fin a => Pi.single ⟨i.1, by omega⟩ 1

/-- Highest contiguous basis wedge `e_a ∧ ... ∧ e_{2a-1}` in `⋀[R]^a (Fin (2 * a) → R)`. -/
noncomputable def extTopBasis (a : ℕ) : ↥(⋀[R]^a (Fin (2 * a) → R)) :=
  exteriorPower.ιMulti R a fun i : Fin a => Pi.single ⟨i.1 + a, by omega⟩ 1

/-- Canonical gluing vector `∑ r, e_a ∧ ... ∧ e_r ∧ ... ∧ e_{2a-1}` in `⋀[R]^a (Fin (2*a) → R)`. -/
noncomputable def extGluingVec (a : ℕ) : ↥(⋀[R]^a (Fin (2 * a) → R)) :=
  ∑ r : Fin a, exteriorPower.ιMulti R a
    (Function.update (fun i : Fin a => Pi.single ⟨i.1 + a, by omega⟩ 1) r
      (Pi.single ⟨r.1, by omega⟩ 1))

theorem basis_extIntervalSet (a d off : ℕ) (h : a + off ≤ d) :
    (Pi.basisFun R (Fin d)).exteriorPower a (extIntervalSet a d off h) =
      exteriorPower.ιMulti R a fun i : Fin a => Pi.single ⟨i.1 + off, by omega⟩ 1 := by
  rw [exteriorPower.basis_apply, exteriorPower.ιMulti_family]
  refine congrArg (exteriorPower.ιMulti R a) (funext fun i => ?_)
  have huniq := Finset.orderEmbOfFin_unique (extIntervalSet a d off h).2
    (f := fun k : Fin a => (⟨k.1 + off, by omega⟩ : Fin d))
    (fun k => Finset.mem_image_of_mem _ (Finset.mem_univ k))
    (fun _ _ hk => Nat.add_lt_add_right hk off)
  change Pi.basisFun R (Fin d) ((extIntervalSet a d off h).1.orderEmbOfFin _ i) = _
  rw [← congrFun huniq i, Pi.basisFun_apply]

theorem extIntervalSet_basis_mem_grade (a d off : ℕ) (h : a + off ≤ d) :
    exteriorPower.ιMulti R a (fun i : Fin a => Pi.single (⟨i.1 + off, by omega⟩ : Fin d) 1) ∈
      (TensorPower.PermSplitting.exteriorPower R (Fin d → R) a).grade
        (JordanBlock.shiftedGrade R d 0 1) (a * (a - 1) / 2 + a * off) := by
  have hsum : ∑ i : Fin a, (i.1 + off) = a * (a - 1) / 2 + a * off := by
    rw [Finset.sum_add_distrib, Fin.sum_univ_eq_sum_range (fun n => n), Finset.sum_range_id,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  rw [← hsum]
  exact exteriorPower.ιMulti_mem_grade a (fun i : Fin a => i.1 + off) _ fun i j hj =>
    Pi.single_eq_of_ne (fun heq => hj (by simp [heq])) _

theorem isGradedShift_extShiftDeriv (a d : ℕ) :
    Module.End.IsGradedShift
      ((TensorPower.PermSplitting.exteriorPower R (Fin d → R) a).grade
        (JordanBlock.shiftedGrade R d 0 1))
      (exteriorPower.deriv a (JordanBlock.shift R d)) 1 :=
  ⟨exteriorPower.isInternal_grade a (JordanBlock.isInternal_shiftedGrade R d 0 1),
    (TensorPower.PermSplitting.exteriorPower R (Fin d → R) a).map_grade_le
      (JordanBlock.shift_mapsTo_shiftedGrade R d 0 1)
      (exteriorPower.fromTensorPower_comp_deriv a (JordanBlock.shift R d))⟩

variable {R}

theorem eq_zero_of_smul_extTopBasis {a : ℕ} {c : R} (h : c • extTopBasis R a = 0) : c = 0 := by
  have htop : (Pi.basisFun R (Fin (2 * a))).exteriorPower a
      (extIntervalSet a (2 * a) a (by omega)) = extTopBasis R a :=
    basis_extIntervalSet R a (2 * a) a (by omega)
  have hr := congrArg (fun x => ((Pi.basisFun R (Fin (2 * a))).exteriorPower a).repr x
    (extIntervalSet a (2 * a) a (by omega))) h
  simpa [← htop] using hr

theorem exists_ge_of_ne_extLowSet {a : ℕ} {s : Set.powersetCard (Fin (2 * a)) a}
    (hs : s ≠ extIntervalSet a (2 * a) 0 (by omega)) :
    ∃ k : Fin a, a ≤ (s.1.orderEmbOfFin s.2 k).1 := by
  by_contra hall
  push Not at hall
  apply hs
  refine Subtype.ext (Finset.eq_of_subset_of_card_le (fun x hx => ?_)
    (by rw [s.2, (extIntervalSet a (2 * a) 0 (by omega)).2]))
  have hx' : x ∈ Set.range (s.1.orderEmbOfFin s.2) := by
    rw [show Set.range (s.1.orderEmbOfFin s.2) = (s.1 : Set (Fin (2 * a))) from
      Finset.range_orderEmbOfFin s.1 s.2]
    exact hx
  obtain ⟨k, rfl⟩ := hx'
  exact Finset.mem_image.mpr
    ⟨⟨(s.1.orderEmbOfFin s.2 k).1, hall k⟩, Finset.mem_univ _, Fin.ext (by simp)⟩

theorem extShiftDeriv_extTopBasis (a : ℕ) :
    exteriorPower.deriv a (JordanBlock.shift R (2 * a)) (extTopBasis R a) = 0 := by
  rw [extTopBasis, exteriorPower.deriv_ιMulti]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [JordanBlock.shift_single]
  split_ifs with hk
  · dsimp only at hk
    exact (exteriorPower.ιMulti R a).map_eq_zero_of_eq _ (i := k) (j := ⟨k.1 + 1, by omega⟩)
      (by simp [Fin.ext_iff, show k.1 + a + 1 = k.1 + 1 + a by omega])
      (by simp [Fin.ext_iff])
  · exact (exteriorPower.ιMulti R a).map_coord_zero k (by simp)

theorem extShiftMap_extTopBasis {a : ℕ} (ha : 1 ≤ a) :
    exteriorPower.map a (JordanBlock.shift R (2 * a)) (extTopBasis R a) = 0 := by
  rw [extTopBasis, exteriorPower.map_apply_ιMulti]
  refine (exteriorPower.ιMulti R a).map_coord_zero ⟨a - 1, by omega⟩ ?_
  simp only [Function.comp_apply, JordanBlock.shift_single]
  exact dite_eq_right (by omega)

theorem extShiftPowDeriv_pow_sub_one_lowBasis {a : ℕ} (ha : 1 ≤ a) :
    (exteriorPower.deriv a (JordanBlock.shift R (2 * a) ^ a) ^ (a - 1)) (extLowBasis R a) =
      ((a - 1).factorial : R) • extGluingVec R a := by
  have : Nonempty (Fin a) := ⟨⟨0, ha⟩⟩
  have hsq : (JordanBlock.shift R (2 * a) ^ a) ^ 2 = 0 := by
    rw [← pow_mul]
    exact JordanBlock.shift_pow_eq_zero_of_le R (by omega)
  rw [extLowBasis, exteriorPower.deriv_pow_ιMulti_of_sq_eq_zero hsq (a - 1),
    show a - 1 = Fintype.card (Fin a) - 1 by simp, Fintype.sum_powersetCard_card_sub_one]
  congr 1
  refine Finset.sum_congr rfl fun r _ => congrArg (exteriorPower.ιMulti R a) (funext fun i => ?_)
  by_cases hi : i = r
  · subst hi
    simp
  · simp only [Finset.mem_erase, Finset.mem_univ, and_true, ne_eq, hi, not_false_eq_true,
      ↓reduceIte, Function.update_of_ne hi, JordanBlock.shift_pow_single,
      show i.1 + a < 2 * a by omega, ↓reduceDIte]

/-- Single-summand telescoping identity for `e₁` applied to the `r`-th term of
`extGluingVec R a`. -/
theorem extShiftDeriv_extGluingTerm {a : ℕ} (ha : 2 ≤ a) (r : Fin a) :
    exteriorPower.deriv a (JordanBlock.shift R (2 * a))
        (exteriorPower.ιMulti R a
          (Function.update (fun i : Fin a => Pi.single ⟨i.1 + a, by omega⟩ 1) r
            (Pi.single ⟨r.1, by omega⟩ 1))) =
      (if h : r.1 + 1 < a then
          exteriorPower.ιMulti R a
            (Function.update (fun i : Fin a => Pi.single ⟨i.1 + a, by omega⟩ 1)
              ⟨r.1, by omega⟩ (Pi.single ⟨r.1 + 1, by omega⟩ 1))
        else 0) -
      (if h : 0 < r.1 then
          exteriorPower.ιMulti R a
            (Function.update (fun i : Fin a => Pi.single ⟨i.1 + a, by omega⟩ 1)
              ⟨r.1 - 1, by omega⟩ (Pi.single ⟨r.1, by omega⟩ 1))
        else 0) := by
  let W : Fin a → Fin (2 * a) → R :=
    Function.update (fun i : Fin a => Pi.single ⟨i.1 + a, by omega⟩ 1) r
      (Pi.single ⟨r.1, by omega⟩ 1)
  have hzero : ∀ k : Fin a, k ≠ r → k.1 + 1 ≠ r.1 →
      exteriorPower.ιMulti R a (Function.update W k (JordanBlock.shift R (2 * a) (W k))) = 0 :=
    fun k hkr hk1 => by
      simp only [W, Function.update_of_ne hkr, JordanBlock.shift_single]
      split_ifs with hlt
      · refine (exteriorPower.ιMulti R a).map_eq_zero_of_eq _ (i := k) (j := ⟨k.1 + 1, by omega⟩) ?_
          (by simp [Fin.ext_iff])
        have hne1 : (⟨k.1 + 1, by omega⟩ : Fin a) ≠ k := by simp [Fin.ext_iff]
        have hne2 : (⟨k.1 + 1, by omega⟩ : Fin a) ≠ r := by simp [Fin.ext_iff, hk1]
        simp [hne1, hne2, show k.1 + a + 1 = k.1 + 1 + a by omega]
      · exact (exteriorPower.ιMulti R a).map_coord_zero k (by simp)
  rw [exteriorPower.deriv_ιMulti, ← Finset.add_sum_erase _ _ (Finset.mem_univ r), sub_eq_add_neg]
  congr 1
  · simp only [Function.update_self, Function.update_idem, JordanBlock.shift_single,
      show r.1 + 1 < 2 * a by omega, ↓reduceDIte]
    split_ifs with hr
    · rfl
    · refine (exteriorPower.ιMulti R a).map_eq_zero_of_eq _ (i := r) (j := ⟨0, by omega⟩) ?_
        (by simp [Fin.ext_iff]; omega)
      have h0r : (⟨0, by omega⟩ : Fin a) ≠ r := by
        simp only [ne_eq, Fin.ext_iff]
        omega
      simp [h0r, show r.1 + 1 = a by omega]
  · split_ifs with hr0
    · let k₀ : Fin a := ⟨r.1 - 1, by omega⟩
      have hk₀r : k₀ ≠ r := by
        simp only [k₀, ne_eq, Fin.ext_iff]
        omega
      rw [Finset.sum_eq_single k₀
        (fun k hk hne => hzero k (Finset.mem_erase.mp hk).1
          (fun h => hne (Fin.ext (by dsimp [k₀]; omega))))
        (fun h => absurd (Finset.mem_erase.mpr ⟨hk₀r, Finset.mem_univ _⟩) h)]
      have hswap := (exteriorPower.ιMulti R a).map_swap
        (Function.update
          (fun i : Fin a => (Pi.single ⟨i.1 + a, by omega⟩ 1 : Fin (2 * a) → R))
          k₀ (Pi.single ⟨r.1, by omega⟩ 1 : Fin (2 * a) → R)) hk₀r
      rw [← hswap]
      refine congrArg (exteriorPower.ιMulti R a) (funext fun i => ?_)
      by_cases hik : i = k₀
      · subst hik
        simp [W, k₀, hk₀r, JordanBlock.shift_single, show r.1 - 1 + a + 1 = r.1 + a by omega,
          show r.1 + a < 2 * a by omega, show r ≠ ⟨r.1 - 1, by omega⟩ from hk₀r.symm]
      · by_cases hir : i = r
        · subst hir
          simp [W, k₀, hk₀r.symm]
        · simp [W, k₀, hik, hir, Equiv.swap_apply_of_ne_of_ne hik hir]
    · rw [neg_zero]
      exact Finset.sum_eq_zero fun k hk => hzero k (Finset.mem_erase.mp hk).1 (by omega)

/-- Telescoping vanishing `e₁ (extGluingVec R a) = 0` over arbitrary `[CommRing R]`, `2 ≤ a`. -/
theorem extShiftDeriv_extGluingVec {a : ℕ} (ha : 2 ≤ a) :
    exteriorPower.deriv a (JordanBlock.shift R (2 * a)) (extGluingVec R a) = 0 := by
  rw [extGluingVec, map_sum, Finset.sum_congr rfl fun r _ => extShiftDeriv_extGluingTerm ha r,
    Finset.sum_sub_distrib, sub_eq_zero]
  refine Fintype.sum_equiv (finRotate a) _ _ fun r => ?_
  have hrot := finRotate_val_eq r
  by_cases hr : r.1 + 1 < a
  · rw [ite_eq_left hr] at hrot
    rw [dite_eq_left hr, dite_eq_left (by omega)]
    refine congrArg (exteriorPower.ιMulti R a) ?_
    have hidx : (⟨r.1, by omega⟩ : Fin a) = ⟨(finRotate a r).1 - 1, by omega⟩ :=
      Fin.ext (by dsimp only; omega)
    have hval : (⟨r.1 + 1, by omega⟩ : Fin (2 * a)) = ⟨(finRotate a r).1, by omega⟩ :=
      Fin.ext (by dsimp only; omega)
    rw [hidx, hval]
  · rw [ite_eq_right hr] at hrot
    rw [dite_eq_right hr, dite_eq_right (by omega)]

theorem extShiftMap_extGluingVec {a : ℕ} (ha : 1 ≤ a) :
    exteriorPower.map a (JordanBlock.shift R (2 * a)) (extGluingVec R a) =
      (Equiv.Perm.sign (finRotate a) : R) • extTopBasis R a := by
  let last : Fin a := ⟨a - 1, by omega⟩
  rw [extGluingVec, map_sum, Finset.sum_eq_single last]
  · rw [exteriorPower.map_apply_ιMulti, extTopBasis]
    have hcomp : JordanBlock.shift R (2 * a) ∘
        Function.update (fun i : Fin a => Pi.single ⟨i.1 + a, by omega⟩ 1) last
          (Pi.single ⟨last.1, by omega⟩ 1) =
        (fun j : Fin a => Pi.single ⟨j.1 + a, by omega⟩ 1) ∘ finRotate a := funext fun i => by
      simp only [Function.comp_apply]
      have hrot := finRotate_val_eq i
      by_cases hi : i = last
      · subst hi
        rw [ite_eq_right (by dsimp [last]; omega)] at hrot
        rw [Function.update_self, JordanBlock.shift_single,
          dite_eq_left (show last.1 + 1 < 2 * a by dsimp [last]; omega)]
        exact congrArg (Pi.single · 1) (Fin.ext (by dsimp only [last] at hrot ⊢; omega))
      · have hlt : i.1 + 1 < a := by
          have hne : i.1 ≠ a - 1 := fun h => hi (Fin.ext h)
          omega
        rw [ite_eq_left hlt] at hrot
        rw [Function.update_of_ne hi, JordanBlock.shift_single,
          dite_eq_left (show i.1 + a + 1 < 2 * a by omega)]
        exact congrArg (Pi.single · 1) (Fin.ext (by dsimp only; omega))
    rw [hcomp, AlternatingMap.map_perm, Units.smul_def, ← Int.cast_smul_eq_zsmul R]
  · intro r _ hne
    rw [exteriorPower.map_apply_ιMulti]
    refine (exteriorPower.ιMulti R a).map_coord_zero last ?_
    simp only [Function.comp_apply, Function.update_of_ne hne.symm, JordanBlock.shift_single]
    exact dite_eq_right (by dsimp [last]; omega)
  · exact fun h => absurd (Finset.mem_univ _) h

theorem extShiftPowDeriv_pow_sub_one_basis_ne_lowSet {a : ℕ} (ha : 1 ≤ a)
    {s : Set.powersetCard (Fin (2 * a)) a} (hs : s ≠ extIntervalSet a (2 * a) 0 (by omega)) :
    ∃ c : R, (exteriorPower.deriv a (JordanBlock.shift R (2 * a) ^ a) ^ (a - 1))
        ((Pi.basisFun R (Fin (2 * a))).exteriorPower a s) = c • extTopBasis R a := by
  have : Nonempty (Fin a) := ⟨⟨0, ha⟩⟩
  let f := s.1.orderEmbOfFin s.2
  let k₀ : Fin a := ⟨a - 1, by omega⟩
  obtain ⟨k, hk⟩ := exists_ge_of_ne_extLowSet hs
  have hk₀ : a ≤ (f k₀).1 := le_trans hk (f.monotone (show k ≤ k₀ by
    simp only [k₀, Fin.le_def]
    omega))
  have hsq : (JordanBlock.shift R (2 * a) ^ a) ^ 2 = 0 := by
    rw [← pow_mul]
    exact JordanBlock.shift_pow_eq_zero_of_le R (by omega)
  rw [exteriorPower.basis_apply, exteriorPower.ιMulti_family,
    exteriorPower.deriv_pow_ιMulti_of_sq_eq_zero hsq (a - 1),
    show a - 1 = Fintype.card (Fin a) - 1 by simp, Fintype.sum_powersetCard_card_sub_one]
  simp only [Function.comp_apply, Pi.basisFun_apply]
  have hcollapse : ∑ r : Fin a, exteriorPower.ιMulti R a (fun i =>
        if i ∈ Finset.univ.erase r then (JordanBlock.shift R (2 * a) ^ a) (Pi.single (f i) 1)
        else Pi.single (f i) 1) =
      exteriorPower.ιMulti R a (fun i =>
        if i = k₀ then Pi.single (f i) 1
        else (JordanBlock.shift R (2 * a) ^ a) (Pi.single (f i) 1)) := by
    rw [Finset.sum_eq_single k₀]
    · exact congrArg (exteriorPower.ιMulti R a) (funext fun i => by
        by_cases h : i = k₀
        · simp [h]
        · simp [h])
    · intro r _ hr
      refine (exteriorPower.ιMulti R a).map_coord_zero k₀ ?_
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, ne_eq, hr.symm, not_false_eq_true,
        ↓reduceIte, JordanBlock.shift_pow_single]
      exact dite_eq_right (by omega)
    · exact fun h => absurd (Finset.mem_univ _) h
  rw [Fintype.card_fin]
  change ∃ c : R, ((a - 1).factorial : R) •
      (∑ r : Fin a, exteriorPower.ιMulti R a fun i =>
        if i ∈ Finset.univ.erase r then (JordanBlock.shift R (2 * a) ^ a) (Pi.single (f i) 1)
        else Pi.single (f i) 1) =
    c • extTopBasis R a
  rw [hcollapse]
  by_cases hlt : ∀ i : Fin a, i ≠ k₀ → (f i).1 < a
  · let φ : Fin a → Fin a := fun i =>
      if h : i = k₀ then ⟨(f k₀).1 - a, by omega⟩ else ⟨(f i).1, hlt i h⟩
    have hg : (fun i : Fin a => if i = k₀ then Pi.single (f i) 1
          else (JordanBlock.shift R (2 * a) ^ a) (Pi.single (f i) 1)) =
        (fun j : Fin a => Pi.single ⟨j.1 + a, by omega⟩ 1) ∘ φ := funext fun i => by
      by_cases hi : i = k₀
      · subst hi
        simp only [↓reduceIte, Function.comp_apply, φ, ↓reduceDIte]
        exact congrArg (Pi.single · 1) (Fin.ext (by dsimp; omega))
      · simp only [hi, ↓reduceIte, Function.comp_apply, φ, ↓reduceDIte,
          JordanBlock.shift_pow_single, show (f i).1 + a < 2 * a by have := hlt i hi; omega]
    by_cases hinj : Function.Injective φ
    · let e : Equiv.Perm (Fin a) := Equiv.ofBijective φ (Finite.injective_iff_bijective.mp hinj)
      refine ⟨((a - 1).factorial : R) * (Equiv.Perm.sign e : R), ?_⟩
      rw [hg, show φ = e from rfl, AlternatingMap.map_perm, Units.smul_def,
        ← Int.cast_smul_eq_zsmul R, smul_smul, extTopBasis]
    · rw [Function.Injective] at hinj
      push Not at hinj
      obtain ⟨i, j, hij, hne⟩ := hinj
      refine ⟨0, ?_⟩
      rw [hg, (exteriorPower.ιMulti R a).map_eq_zero_of_eq _ (by simp [hij]) hne, smul_zero,
        zero_smul]
  · push Not at hlt
    obtain ⟨i, hik, hge⟩ := hlt
    refine ⟨0, ?_⟩
    rw [(exteriorPower.ιMulti R a).map_coord_zero i (by
      simp only [hik, ↓reduceIte, JordanBlock.shift_pow_single]
      exact dite_eq_right (by omega)), smul_zero, zero_smul]

theorem extShiftDeriv_comp_pow_sub_one {a : ℕ} (ha : 2 ≤ a) :
    exteriorPower.deriv a (JordanBlock.shift R (2 * a)) ∘ₗ
      exteriorPower.deriv a (JordanBlock.shift R (2 * a) ^ a) ^ (a - 1) = 0 :=
  ((Pi.basisFun R (Fin (2 * a))).exteriorPower a).ext fun s => by
    rw [LinearMap.comp_apply, LinearMap.zero_apply]
    by_cases hs : s = extIntervalSet a (2 * a) 0 (by omega)
    · subst hs
      have hlow : (Pi.basisFun R (Fin (2 * a))).exteriorPower a
          (extIntervalSet a (2 * a) 0 (by omega)) = extLowBasis R a := by
        rw [basis_extIntervalSet]
        rfl
      rw [hlow, extShiftPowDeriv_pow_sub_one_lowBasis (by omega), map_smul,
        extShiftDeriv_extGluingVec ha, smul_zero]
    · obtain ⟨c, hc⟩ := extShiftPowDeriv_pow_sub_one_basis_ne_lowSet (R := R) (by omega) hs
      rw [hc, map_smul, extShiftDeriv_extTopBasis, smul_zero]

theorem extShiftMap_pow_basis {a : ℕ} (ha : 1 ≤ a) (s : Set.powersetCard (Fin (2 * a)) a) :
    (exteriorPower.map a (JordanBlock.shift R (2 * a)) ^ a)
        ((Pi.basisFun R (Fin (2 * a))).exteriorPower a s) =
      if s = extIntervalSet a (2 * a) 0 (by omega) then extTopBasis R a else 0 := by
  rw [exteriorPower.map_pow]
  split_ifs with hs
  · subst hs
    rw [basis_extIntervalSet, exteriorPower.map_apply_ιMulti, extTopBasis]
    refine congrArg (exteriorPower.ιMulti R a) (funext fun i => ?_)
    simp [JordanBlock.shift_pow_single, show i.1 + a < 2 * a by omega]
  · obtain ⟨k, hk⟩ := exists_ge_of_ne_extLowSet hs
    rw [exteriorPower.basis_apply, exteriorPower.ιMulti_family, exteriorPower.map_apply_ιMulti]
    refine (exteriorPower.ιMulti R a).map_coord_zero k ?_
    simp only [Function.comp_apply, Pi.basisFun_apply]
    change (JordanBlock.shift R (2 * a) ^ a) (Pi.single (s.1.orderEmbOfFin s.2 k) 1) = 0
    rw [JordanBlock.shift_pow_single]
    exact dite_eq_right (by omega)

theorem range_extShiftMap_pow_le {a m : ℕ} (ha : 1 ≤ a) (hm : 1 ≤ m) :
    LinearMap.range ((exteriorPower.map a (JordanBlock.shift R (2 * a)) ^ a) ^ m) ≤
      Submodule.span R {extTopBasis R a} := by
  have h1 : LinearMap.range (exteriorPower.map a (JordanBlock.shift R (2 * a)) ^ a) ≤
      Submodule.span R {extTopBasis R a} := by
    have hsp : LinearMap.range (exteriorPower.map a (JordanBlock.shift R (2 * a)) ^ a) =
        Submodule.span R (Set.range fun s =>
          (exteriorPower.map a (JordanBlock.shift R (2 * a)) ^ a)
            ((Pi.basisFun R (Fin (2 * a))).exteriorPower a s)) := by
      rw [← Submodule.map_top, ← ((Pi.basisFun R (Fin (2 * a))).exteriorPower a).span_eq,
        Submodule.map_span, ← Set.range_comp]
      rfl
    rw [hsp, Submodule.span_le]
    rintro _ ⟨s, rfl⟩
    dsimp only
    rw [extShiftMap_pow_basis ha]
    split_ifs
    · exact Submodule.subset_span rfl
    · exact Submodule.zero_mem _
  rw [← Nat.sub_add_cancel hm, pow_succ', Module.End.mul_eq_comp]
  exact le_trans (LinearMap.range_comp_le_range _ _) h1

theorem pow_comp_extShiftMap_pow_eq_zero {a n : ℕ} (ha : 1 ≤ a) (hn : 1 ≤ n)
    {T : Module.End R ↥(⋀[R]^a (Fin (2 * a) → R))} (hT : T (extTopBasis R a) = 0) :
    T ^ n * exteriorPower.map a (JordanBlock.shift R (2 * a)) ^ a = 0 := by
  have h1 : T * exteriorPower.map a (JordanBlock.shift R (2 * a)) ^ a = 0 :=
    ((Pi.basisFun R (Fin (2 * a))).exteriorPower a).ext fun s => by
      rw [Module.End.mul_apply, extShiftMap_pow_basis ha, LinearMap.zero_apply]
      split_ifs
      · exact hT
      · exact map_zero _
  rw [← Nat.sub_add_cancel hn, pow_succ, mul_assoc, h1, mul_zero]

end RingCore

end JordanBlock
