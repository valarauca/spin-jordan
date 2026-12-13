/-
Copyright (c) 2026 Spin-Jordan Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ForMathlib.LinearAlgebra.ExteriorAlgebra.ShearLayer
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.LinearAlgebra.PiTensorProduct.Basic

/-!
# Decomposable Formulas for Exterior `wedgeRight` / `codiff` and Tensor Slot Extraction

Over an arbitrary `[CommRing R]`:
1. `ExteriorAlgebra.wedgeRight_ιMulti`, the graded right Leibniz rule
   `ExteriorAlgebra.codiff_wedgeRight`, and the alternating-sum formula
   `ExteriorAlgebra.codiff_ιMulti` on decomposable exterior tensors.
2. Insertion and last-fixing permutations (`exteriorPower.insertLastPerm`, `embedLastPerm`)
   together with `PiTensorProduct.extractSlot` splitting an `(m + 1)`-fold tensor product into
   `(⨂^m M) ⊗ M`.
-/

open scoped TensorProduct

namespace ExteriorAlgebra

section Decomposable

variable (R : Type*) [CommRing R] {M : Type*} [AddCommGroup M] [Module R M]

/-- Right exterior multiplication on decomposable tensors appends via `Fin.snoc`. -/
theorem wedgeRight_ιMulti (m : ℕ) (x : Fin m → M) (v : M) :
    wedgeRight R M (m + 1) (exteriorPower.ιMulti R m x ⊗ₜ[R] v) =
      exteriorPower.ιMulti R (m + 1) (Fin.snoc x v) := by
  apply Subtype.ext
  have hfn : (fun i : Fin (m + 1) => ι R ((Fin.snoc x v : Fin (m + 1) → M) i)) =
      Fin.snoc (α := fun _ => ExteriorAlgebra R M) (fun i => ι R (x i)) (ι R v) :=
    funext <| Fin.lastCases (by simp) fun _ => by simp
  rw [coe_wedgeRight_tmul R M (Nat.succ_pos m), exteriorPower.ιMulti_apply_coe,
    exteriorPower.ιMulti_apply_coe, ιMulti_apply, ιMulti_apply, hfn, List.ofFn_succ',
    List.prod_concat]
  simp

/-- Graded right Leibniz rule for `ExteriorAlgebra.codiff` on `wedgeRight`. -/
theorem codiff_wedgeRight (m : ℕ) (u : ⋀[R]^(m + 1) M) (v : M) :
    codiff R M (m + 2) (wedgeRight R M (m + 2) (u ⊗ₜ[R] v)) =
      u ⊗ₜ[R] v - TensorProduct.map
        ((TensorProduct.curry (wedgeRight R M (m + 1))).flip v) LinearMap.id
        (codiff R M (m + 1) u) := by
  let z : ⋀[R]^1 M := (exteriorPower.oneEquiv R M).symm v
  let uz : ⋀[R]^(m + 1 + 1) M :=
    ⟨u.1 * z.1, SetLike.mul_mem_graded (A := fun i => ⋀[R]^i M) (i := m + 1) (j := 1) u.2 z.2⟩
  have hwr : wedgeRight R M (m + 2) (u ⊗ₜ[R] v) = uz :=
    Subtype.ext <| by simp [coe_wedgeRight_tmul R M (Nat.succ_pos (m + 1)), z, uz]
  have hshift : GradedAlgebra.mulRightShift (fun i => ⋀[R]^i M) z.2 (m + 1) =
      (TensorProduct.curry (wedgeRight R M (m + 1))).flip v :=
    LinearMap.ext fun α => Subtype.ext <| by
      simp [GradedAlgebra.mulRightShift, GradedAlgebra.mapDegShiftOne, z,
        coe_wedgeRight_tmul R M (Nat.succ_pos m)]
  rw [codiff, LinearMap.comp_apply, hwr]
  change TensorProduct.map LinearMap.id (exteriorPower.oneEquiv R M).toLinearMap
      (GradedAlgebra.comulProjOf (fun i => ⋀[R]^i M) (comul R M) (m + 1 + 1) (m + 1) 1 uz) = _
  rw [(isSignedPrimitivelyGenerated R M).comulProjOf_mul_right_deg_one (m + 1) u z,
    map_add, map_smul, neg_one_smul, ← sub_eq_add_neg, TensorProduct.map_tmul, LinearMap.id_apply,
    LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply, hshift]
  congr 1
  simp only [codiff, ← LinearMap.comp_apply, ← LinearMap.comp_assoc, ← TensorProduct.map_comp,
    LinearMap.id_comp, LinearMap.comp_id]

/-- Explicit alternating-sum formula for `ExteriorAlgebra.codiff` on decomposable tensors. -/
theorem codiff_ιMulti : ∀ (m : ℕ) (x : Fin (m + 1) → M),
    codiff R M (m + 1) (exteriorPower.ιMulti R (m + 1) x) =
      ∑ i : Fin (m + 1), (-1 : R) ^ (m - i.1) •
        (exteriorPower.ιMulti R m (x ∘ i.succAbove) ⊗ₜ[R] x i)
  | 0, x => by
    rw [Fin.sum_univ_one]
    simp only [Fin.val_zero, Nat.sub_zero, pow_zero, one_smul]
    rw [codiff, LinearMap.comp_apply,
      show exteriorPower.ιMulti R 1 x = (exteriorPower.oneEquiv R M).symm (x 0) from
        Subtype.ext <| by simp [exteriorPower.ιMulti_apply_coe, ιMulti_apply],
      (isSignedPrimitivelyGenerated R M).toIsSignedComulRec.comulProjOf_zero_self 1,
      TensorProduct.map_tmul, LinearMap.id_apply, LinearEquiv.coe_toLinearMap,
      LinearEquiv.apply_symm_apply]
    exact congrArg (· ⊗ₜ[R] x 0)
      (Subtype.ext <| by simp [exteriorPower.ιMulti_apply_coe, ιMulti_apply])
  | m + 1, x => by
    conv_lhs => rw [← Fin.snoc_init_self x, ← wedgeRight_ιMulti R (m + 1)]
    rw [codiff_wedgeRight, codiff_ιMulti m (Fin.init x), map_sum,
      sub_eq_add_neg, add_comm (G := (⋀[R]^(m + 1) M) ⊗[R] M), ← Finset.sum_neg_distrib]
    conv_rhs => rw [Fin.sum_univ_castSucc]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun j _ => ?_) ?_
    · rw [map_smul, TensorProduct.map_tmul, LinearMap.flip_apply, TensorProduct.curry_apply,
        LinearMap.id_apply, wedgeRight_ιMulti, ← neg_smul,
        show -((-1 : R) ^ (m - j.1)) = (-1 : R) ^ (m + 1 - j.1) by
          rw [← neg_one_mul, ← pow_succ', show m - j.1 + 1 = m + 1 - j.1 by omega]]
      refine congrArg (_ • ·) (congrArg (· ⊗ₜ[R] x j.castSucc) <|
        congrArg (exteriorPower.ιMulti R (m + 1)) <| funext <|
          Fin.lastCases (by simp) fun _ => by
            simp [Fin.snoc_castSucc, Fin.castSucc_succAbove_castSucc, Fin.init])
    · simp only [Fin.val_last, Nat.sub_self, pow_zero, one_smul]
      exact congrArg (· ⊗ₜ[R] x (Fin.last (m + 1))) <|
        congrArg (exteriorPower.ιMulti R (m + 1)) (funext fun _ => by
          simp [Fin.succAbove_last, Fin.init])

end Decomposable

end ExteriorAlgebra

namespace exteriorPower

section PermHelpers

/-- Equivalence `Fin m ≃ {x : Fin (m + 1) // x ≠ Fin.last m}` via `Fin.castSucc`. -/
def finNeLastEquiv (m : ℕ) : Fin m ≃ { x : Fin (m + 1) // x ≠ Fin.last m } where
  toFun j := ⟨j.castSucc, Fin.castSucc_ne_last j⟩
  invFun x := x.1.castPred x.2
  left_inv _ := Fin.castPred_castSucc
  right_inv x := Subtype.ext (Fin.castSucc_castPred x.1 x.2)

/-- Equivalence `Fin (m + 1) ≃ Fin m ⊕ Unit` sending `Fin.last m` to `Sum.inr ()`. -/
def finSuccEquivSumUnit (m : ℕ) : Fin (m + 1) ≃ Fin m ⊕ Unit where
  toFun := Fin.lastCases (Sum.inr ()) Sum.inl
  invFun := Sum.elim Fin.castSucc (fun _ => Fin.last m)
  left_inv := Fin.lastCases (by simp) (fun _ => by simp)
  right_inv := Sum.rec (fun _ => by simp) (fun () => by simp)

/-- Embed `Equiv.Perm (Fin m)` into `Equiv.Perm (Fin (m + 1))` fixing `Fin.last m`. -/
def embedLastPerm {m : ℕ} (τ : Equiv.Perm (Fin m)) : Equiv.Perm (Fin (m + 1)) :=
  τ.extendDomain (finNeLastEquiv m)

@[simp] theorem embedLastPerm_last {m : ℕ} (τ : Equiv.Perm (Fin m)) :
    embedLastPerm τ (Fin.last m) = Fin.last m :=
  Equiv.Perm.extendDomain_apply_not_subtype τ (finNeLastEquiv m) (not_not.mpr rfl)

@[simp] theorem embedLastPerm_castSucc {m : ℕ} (τ : Equiv.Perm (Fin m)) (j : Fin m) :
    embedLastPerm τ j.castSucc = (τ j).castSucc := by
  simpa [embedLastPerm, finNeLastEquiv] using
    Equiv.Perm.extendDomain_apply_image τ (finNeLastEquiv m) j

theorem sign_embedLastPerm {m : ℕ} (τ : Equiv.Perm (Fin m)) :
    Equiv.Perm.sign (embedLastPerm τ) = Equiv.Perm.sign τ :=
  Equiv.Perm.sign_extendDomain τ (finNeLastEquiv m)

/-- Insertion permutation mapping `Fin.last m ↦ i` and `j.castSucc ↦ i.succAbove j`. -/
def insertLastPerm {m : ℕ} (i : Fin (m + 1)) : Equiv.Perm (Fin (m + 1)) :=
  i.cycleRange⁻¹ * (Fin.last m).cycleRange

@[simp] theorem insertLastPerm_last {m : ℕ} (i : Fin (m + 1)) :
    insertLastPerm i (Fin.last m) = i := by
  simp [insertLastPerm]

@[simp] theorem insertLastPerm_castSucc {m : ℕ} (i : Fin (m + 1)) (j : Fin m) :
    insertLastPerm i j.castSucc = i.succAbove j := by
  simp only [insertLastPerm, Equiv.Perm.coe_mul, Function.comp_apply,
    Fin.cycleRange_of_lt (Fin.castSucc_lt_last j)]
  rw [Equiv.Perm.inv_def, Equiv.symm_apply_eq]
  have hsucc : j.castSucc + 1 = j.succ := Fin.ext (by
    rw [Fin.val_add_one_of_lt (Fin.castSucc_lt_last j), Fin.val_castSucc, Fin.val_succ])
  rcases lt_or_ge j.castSucc i with h | h
  · rw [Fin.succAbove_of_castSucc_lt _ _ h, Fin.cycleRange_of_lt h]
  · rw [Fin.succAbove_of_le_castSucc _ _ h, hsucc,
      Fin.cycleRange_of_gt (lt_of_le_of_lt h Fin.castSucc_lt_succ)]

theorem sign_insertLastPerm {m : ℕ} (i : Fin (m + 1)) :
    Equiv.Perm.sign (insertLastPerm i) = (-1 : ℤˣ) ^ (m - i.1) := by
  rw [insertLastPerm, map_mul, Equiv.Perm.sign_inv, Fin.sign_cycleRange, Fin.sign_cycleRange,
    Fin.val_last]
  have hi : i.1 ≤ m := Nat.le_of_lt_succ i.2
  generalize i.1 = k at hi
  rw [show m = k + (m - k) by omega, pow_add, ← mul_assoc, ← mul_pow]
  simp

theorem coe_sign_insertLastPerm (R : Type*) [CommRing R] {m : ℕ} (i : Fin (m + 1)) :
    ((Equiv.Perm.sign (insertLastPerm i) : ℤ) : R) = (-1 : R) ^ (m - i.1) := by
  rw [sign_insertLastPerm]
  simp

/-- Any permutation fixing `Fin.last m` restricts to `Equiv.Perm (Fin m)`. -/
theorem exists_embedLastPerm_of_fix_last {m : ℕ} (π : Equiv.Perm (Fin (m + 1)))
    (hfix : π (Fin.last m) = Fin.last m) :
    ∃ τ : Equiv.Perm (Fin m), embedLastPerm τ = π := by
  have hne : ∀ j : Fin m, π j.castSucc ≠ Fin.last m := fun j h =>
    Fin.castSucc_ne_last j (π.injective (h.trans hfix.symm))
  have hne_inv : ∀ j : Fin m, π.symm j.castSucc ≠ Fin.last m := fun j h =>
    Fin.castSucc_ne_last j (π.symm.injective (h.trans (π.symm_apply_eq.mpr hfix.symm).symm))
  exact ⟨⟨fun j => (π j.castSucc).castPred (hne j),
      fun j => (π.symm j.castSucc).castPred (hne_inv j), fun _ => by simp, fun _ => by simp⟩,
    Equiv.ext <| Fin.lastCases (by simp [hfix]) fun _ => by simp⟩

end PermHelpers

/-- Extract the `i`-th slot of an `(m + 1)`-fold tensor product into `(⨂^m M) ⊗ M`. -/
noncomputable def _root_.PiTensorProduct.extractSlot (R M : Type*) [CommRing R] [AddCommGroup M]
    [Module R M] {m : ℕ} (i : Fin (m + 1)) :
    (⨂[R] _ : Fin (m + 1), M) ≃ₗ[R] (⨂[R] _ : Fin m, M) ⊗[R] M :=
  (PiTensorProduct.reindex R (fun _ => M)
      ((insertLastPerm i).symm.trans (finSuccEquivSumUnit m))).trans <|
    (PiTensorProduct.tmulEquiv R M).symm.trans <|
      TensorProduct.congr (LinearEquiv.refl R _) (PiTensorProduct.subsingletonEquiv (0 : Unit))

@[simp] theorem _root_.PiTensorProduct.extractSlot_tprod {R M : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] {m : ℕ} (i : Fin (m + 1)) (x : Fin (m + 1) → M) :
    PiTensorProduct.extractSlot R M i (PiTensorProduct.tprod R x) =
      PiTensorProduct.tprod R (x ∘ i.succAbove) ⊗ₜ[R] x i := by
  simp [PiTensorProduct.extractSlot, PiTensorProduct.reindex_tprod, finSuccEquivSumUnit,
    Function.comp_def]

@[simp] theorem _root_.PiTensorProduct.extractSlot_symm_last_tprod {R M : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] {m : ℕ} (y : Fin m → M) (w : M) :
    (PiTensorProduct.extractSlot R M (Fin.last m)).symm (PiTensorProduct.tprod R y ⊗ₜ[R] w) =
      PiTensorProduct.tprod R (Fin.snoc y w) := by
  have h1 : insertLastPerm (Fin.last m) = 1 :=
    Equiv.ext <| Fin.lastCases (by simp) fun _ => by simp [Fin.succAbove_last]
  simp only [PiTensorProduct.extractSlot, h1, LinearEquiv.trans_symm, LinearEquiv.trans_apply,
    TensorProduct.congr_symm, TensorProduct.congr_tmul, LinearEquiv.refl_symm,
    LinearEquiv.refl_apply, LinearEquiv.symm_symm, PiTensorProduct.subsingletonEquiv_symm_apply,
    PiTensorProduct.tmulEquiv_apply, PiTensorProduct.reindex_symm, PiTensorProduct.reindex_tprod]
  refine congrArg (PiTensorProduct.tprod R) <| funext <| Fin.lastCases ?_ fun j => ?_
  · simp only [Equiv.symm_symm, Equiv.Perm.one_def, Equiv.refl_symm, Equiv.refl_trans,
      finSuccEquivSumUnit, Equiv.coe_fn_mk, Fin.lastCases_last, Sum.elim_inr, Fin.snoc_last]
    exact Function.update_self (0 : Unit) w (0 : Unit → M)
  · simp only [Equiv.symm_symm, Equiv.Perm.one_def, Equiv.refl_symm, Equiv.refl_trans,
      finSuccEquivSumUnit, Equiv.coe_fn_mk, Fin.lastCases_castSucc, Sum.elim_inl, Fin.snoc_castSucc]

end exteriorPower
