/-
Copyright (c) 2026 Spin-Jordan Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ForMathlib.LinearAlgebra.End.JordanBlock
import Mathlib.LinearAlgebra.TensorProduct.Pi

/-!
# Tensor Products of Jordan Blocks and the `J_2 ⊗ J_b` Clebsch–Gordan Decomposition

Over an arbitrary `[CommRing R]`:
1. Tensor intertwining helpers (`Module.End.assoc_comp_groupTensor`,
   `tensorTensorTensorComm_comp_groupTensor`, `tensorTensorTensorComm_comp_map`,
   `tensorPiRightEquiv`).
2. `Module.End.groupTensorShiftEquivLie` and `groupTensorShiftEquivLie_intertwine`:
   transports `AdjoinRoot.scaleLeftLinearEquiv` across `JordanBlock.adjoinRootEquiv`.
3. `Module.End.finTwoTensorEquivProd`, `Module.End.shiftTwoProdEnd`, and `shiftTwoProdEnd_pow`:
   identifies `(Fin 2 → R) ⊗[R] M` with `M × M` via `TensorProduct.piScalarRight` and computes
   powers of `lieTensor (shift R 2) D` for any `R`-module endomorphism `D`.
4. `Module.End.lieTensorShiftTwoEquiv`, `lieTensorShiftTwoEquiv_intertwine`,
   `groupTensorShiftTwoEquiv`, and `groupTensorShiftTwoEquiv_intertwine`:
   explicit `ofKerPow`/`toOfCompPow` Clebsch–Gordan isomorphisms
   `((Fin 2 → R) ⊗[R] (Fin b → R)) ≃ₗ[R] ShiftTwoSplitSpace R b`
   for `1 ≤ b` and `IsUnit (b : R)`.
-/

open LinearMap Module.End
open scoped TensorProduct

namespace JordanBlock

theorem shift_pow_single_apply {R : Type*} [Semiring R] {d : ℕ} (t : ℕ) (a m : Fin d) :
    (shift R d ^ t) (Pi.single a (1 : R)) m = if a.1 + t = m.1 then 1 else 0 := by
  rw [shift_pow_apply]
  by_cases h : t ≤ m.1
  · simp only [h, ↓reduceDIte, Pi.single_apply]
    refine if_congr ?_ rfl rfl
    rw [Fin.ext_iff]
    dsimp
    omega
  · simp only [h, ↓reduceDIte]
    exact (ite_eq_right_iff.mpr fun heq => absurd heq (by omega)).symm

end JordanBlock

namespace Module.End

section TensorIntertwine

variable {R M₁ M₂ M₃ W W' : Type*} [CommRing R]
  [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂]
  [AddCommGroup M₃] [Module R M₃] [AddCommGroup W] [Module R W]
  [AddCommGroup W'] [Module R W']

theorem assoc_comp_groupTensor (D₁ : Module.End R M₁) (D₂ : Module.End R M₂)
    (D₃ : Module.End R M₃) :
    (TensorProduct.assoc R M₁ M₂ M₃).toLinearMap ∘ₗ groupTensor (groupTensor D₁ D₂) D₃ =
      groupTensor D₁ (groupTensor D₂ D₃) ∘ₗ (TensorProduct.assoc R M₁ M₂ M₃).toLinearMap := by
  ext m₁ m₂ m₃
  simp [groupTensor, lieTensor, TensorProduct.tmul_add, TensorProduct.add_tmul]
  abel

theorem tensorTensorTensorComm_comp_groupTensor (D₁ : Module.End R M₁) (D₂ : Module.End R M₂) :
    (TensorProduct.tensorTensorTensorComm R W M₁ W' M₂).toLinearMap ∘ₗ
        groupTensor (D₁.lTensor W) (D₂.lTensor W') =
      (groupTensor D₁ D₂).lTensor (W ⊗[R] W') ∘ₗ
        (TensorProduct.tensorTensorTensorComm R W M₁ W' M₂).toLinearMap := by
  ext w₁ m₁ w₂ m₂
  simp [groupTensor, lieTensor]

theorem tensorTensorTensorComm_comp_map (x₁ : Module.End R W) (x₂ : Module.End R W') :
    (TensorProduct.tensorTensorTensorComm R W M₁ W' M₂).toLinearMap ∘ₗ
        TensorProduct.map (x₁.rTensor M₁) (x₂.rTensor M₂) =
      (TensorProduct.map x₁ x₂).rTensor (M₁ ⊗[R] M₂) ∘ₗ
        (TensorProduct.tensorTensorTensorComm R W M₁ W' M₂).toLinearMap := by
  ext w₁ m₁ w₂ m₂
  simp

/-- Canonical isomorphism `W ⊗[R] (∀ i, F i) ≃ₗ[R] ∀ i, W ⊗[R] F i` for finite index sets. -/
noncomputable def tensorPiRightEquiv {ι : Type*} [Fintype ι] {F : ι → Type*}
    [∀ i, AddCommGroup (F i)] [∀ i, Module R (F i)] :
    W ⊗[R] (∀ i, F i) ≃ₗ[R] ∀ i, W ⊗[R] F i := by
  classical
  refine LinearEquiv.ofLinearMap (LinearMap.pi fun i => (LinearMap.proj i).lTensor W)
    (∑ i : ι, (LinearMap.single R F i).lTensor W ∘ₗ LinearMap.proj i) ?_ ?_
  · refine LinearMap.pi_ext' fun j => TensorProduct.ext' fun w x => funext fun i => ?_
    simp only [comp_apply, id_apply, pi_apply, coe_sum, Finset.sum_apply, proj_apply,
      single_apply, map_sum]
    rw [Fintype.sum_eq_single j fun k hkj => by simp [Pi.single_eq_of_ne hkj]]
    rcases eq_or_ne i j with rfl | hij
    · simp
    · simp [Pi.single_eq_of_ne hij]
  · refine TensorProduct.ext' fun w f => ?_
    simp only [comp_apply, id_apply, coe_sum, Finset.sum_apply, pi_apply, proj_apply,
      lTensor_tmul, single_apply, ← TensorProduct.tmul_sum, Finset.univ_sum_single]

end TensorIntertwine

section TensorShiftEquivs

variable {R : Type*} [CommRing R]

/-- Linear automorphism of `(Fin a → R) ⊗[R] M` conjugating `groupTensor (shift R a) D`
to `lieTensor (shift R a) D` for any `D` with `IsUnit (1 + D)`. -/
noncomputable def groupTensorShiftEquivLie {M : Type*} [AddCommGroup M] [Module R M]
    (a : ℕ) {D : Module.End R M} (hD : IsUnit (1 + D)) :
    ((Fin a → R) ⊗[R] M) ≃ₗ[R] ((Fin a → R) ⊗[R] M) :=
  let e := TensorProduct.congr (JordanBlock.adjoinRootEquiv R a) (LinearEquiv.refl R M)
  e.trans ((AdjoinRoot.scaleLeftLinearEquiv a hD.unit⁻¹).trans e.symm)

theorem groupTensorShiftEquivLie_intertwine {M : Type*} [AddCommGroup M] [Module R M]
    (a : ℕ) {D : Module.End R M} (hD : IsUnit (1 + D)) :
    (groupTensorShiftEquivLie a hD).toLinearMap ∘ₗ groupTensor (JordanBlock.shift R a) D =
      lieTensor (JordanBlock.shift R a) D ∘ₗ (groupTensorShiftEquivLie a hD).toLinearMap := by
  let e := TensorProduct.congr (JordanBlock.adjoinRootEquiv R a) (LinearEquiv.refl R M)
  have hint := JordanBlock.adjoinRootEquiv_intertwine R a
  have hlie : e.toLinearMap ∘ₗ lieTensor (JordanBlock.shift R a) D =
      AdjoinRoot.tensorLieShift a D ∘ₗ e.toLinearMap := TensorProduct.ext' fun v w => by
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, lieTensor, LinearMap.add_apply,
      LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, map_add, TensorProduct.congr_tmul,
      LinearEquiv.refl_apply, AdjoinRoot.tensorLieShift, e]
    exact congrArg (· + _) (congrArg (· ⊗ₜ[R] w) (LinearMap.congr_fun hint v))
  have hgrp : e.toLinearMap ∘ₗ groupTensor (JordanBlock.shift R a) D =
      AdjoinRoot.tensorGroupShift a D ∘ₗ e.toLinearMap := TensorProduct.ext' fun v w => by
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, groupTensor, LinearMap.add_apply,
      map_add, TensorProduct.map_tmul, TensorProduct.congr_tmul, LinearEquiv.refl_apply,
      AdjoinRoot.tensorGroupShift, e]
    exact congrArg₂ (· + ·) (LinearMap.congr_fun hlie (v ⊗ₜ[R] w))
      (congrArg (· ⊗ₜ[R] D w) (LinearMap.congr_fun hint v))
  refine LinearMap.ext fun z => e.injective ?_
  calc e (groupTensorShiftEquivLie a hD (groupTensor (JordanBlock.shift R a) D z))
      = AdjoinRoot.scaleLeftLinearEquiv a hD.unit⁻¹ (AdjoinRoot.tensorGroupShift a D (e z)) :=
        (e.apply_symm_apply _).trans (congrArg (AdjoinRoot.scaleLeftLinearEquiv a hD.unit⁻¹)
          (LinearMap.congr_fun hgrp z))
    _ = AdjoinRoot.tensorLieShift a D (AdjoinRoot.scaleLeftLinearEquiv a hD.unit⁻¹ (e z)) :=
        LinearMap.congr_fun (AdjoinRoot.scaleLeftLinearEquiv_intertwine_group_lie a hD) (e z)
    _ = e (lieTensor (JordanBlock.shift R a) D (groupTensorShiftEquivLie a hD z)) :=
        (congrArg (AdjoinRoot.tensorLieShift a D) (e.apply_symm_apply _).symm).trans
          (LinearMap.congr_fun hlie (groupTensorShiftEquivLie a hD z)).symm

/-- Canonical isomorphism `M ⊗[R] (Fin 2 → R) ≃ₗ[R] M × M` sending `m ⊗ₜ v ↦ (v 0 • m, v 1 • m)`. -/
noncomputable def tensorFinTwoEquivProd (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M] :
    (M ⊗[R] (Fin 2 → R)) ≃ₗ[R] M × M :=
  (TensorProduct.piScalarRight R R M (Fin 2)).trans (LinearEquiv.finTwoArrow R M)

/-- Canonical isomorphism `(Fin 2 → R) ⊗[R] M ≃ₗ[R] M × M` sending `v ⊗ₜ m ↦ (v 0 • m, v 1 • m)`. -/
noncomputable def finTwoTensorEquivProd (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M] :
    ((Fin 2 → R) ⊗[R] M) ≃ₗ[R] M × M :=
  (TensorProduct.comm R (Fin 2 → R) M).trans (tensorFinTwoEquivProd R M)

/-- Endomorphism `(a, b) ↦ (D a, a + D b)` on `M × M`, isomorphic to `lieTensor (shift R 2) D`. -/
def shiftTwoProdEnd {M : Type*} [AddCommGroup M] [Module R M] (D : Module.End R M) :
    Module.End R (M × M) :=
  { toFun := fun p => (D p.1, p.1 + D p.2)
    map_add' := fun _ _ => Prod.ext (map_add D _ _) (by
      simp only [Prod.fst_add, Prod.snd_add, map_add]
      abel)
    map_smul' := fun _ _ => Prod.ext (map_smul D _ _) (by simp [map_smul, smul_add]) }

/-- Target module `(Fin (b + 1) → R) × (Fin (b - 1) → R)` of the `J_2 ⊗ J_b` splitting. -/
abbrev ShiftTwoSplitSpace (R : Type*) (b : ℕ) : Type _ :=
  (Fin (b + 1) → R) × (Fin (b - 1) → R)

/-- Split Clebsch–Gordan target `(shift R (b + 1)).prodMap (shift R (b - 1))`. -/
abbrev shiftTwoSplitEnd (R : Type*) [Semiring R] (b : ℕ) :
    Module.End R (ShiftTwoSplitSpace R b) :=
  (JordanBlock.shift R (b + 1)).prodMap (JordanBlock.shift R (b - 1))

theorem finTwoTensorEquivProd_intertwine {M : Type*} [AddCommGroup M] [Module R M]
    (D : Module.End R M) :
    (finTwoTensorEquivProd R M).toLinearMap ∘ₗ lieTensor (JordanBlock.shift R 2) D =
      shiftTwoProdEnd D ∘ₗ (finTwoTensorEquivProd R M).toLinearMap :=
  TensorProduct.ext' fun v m => Prod.ext
    (by simp [finTwoTensorEquivProd, tensorFinTwoEquivProd, lieTensor, shiftTwoProdEnd,
      JordanBlock.shift_apply])
    (by
      simp [finTwoTensorEquivProd, tensorFinTwoEquivProd, lieTensor, shiftTwoProdEnd,
        JordanBlock.shift_apply, add_comm])

theorem shiftTwoProdEnd_pow {M : Type*} [AddCommGroup M] [Module R M]
    (D : Module.End R M) (k : ℕ) (p : M × M) :
    (shiftTwoProdEnd D ^ k) p =
      ((D ^ k) p.1, (D ^ k) p.2 + (k : R) • (D ^ (k - 1)) p.1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply, ih]
    refine Prod.ext (by simp [shiftTwoProdEnd, pow_succ', Module.End.mul_apply]) ?_
    cases k with
    | zero => simp [shiftTwoProdEnd, add_comm]
    | succ k =>
      simp only [shiftTwoProdEnd, LinearMap.coe_mk, AddHom.coe_mk, Nat.add_sub_cancel,
        map_add, map_smul, ← Module.End.mul_apply, ← pow_succ']
      rw [show ((k + 1 + 1 : ℕ) : R) = ((k + 1 : ℕ) : R) + 1 by push_cast; ring,
        add_smul, one_smul]
      abel

theorem shiftTwoProdGen_rel {b : ℕ} (hb : 1 ≤ b) (h2 : 1 < b) :
    ((Pi.single ⟨1, h2⟩ (1 : R), -((b - 1 : ℕ) : R) • Pi.single ⟨0, hb⟩ (1 : R)) :
        (Fin b → R) × (Fin b → R)) =
      shiftTwoProdEnd (JordanBlock.shift R b) (Pi.single ⟨0, hb⟩ 1, 0) -
        (b : R) • (0, Pi.single ⟨0, hb⟩ 1) := by
  refine Prod.ext ?_ ?_
  · simp [shiftTwoProdEnd, JordanBlock.shift_single, h2]
  · simp only [shiftTwoProdEnd, LinearMap.coe_mk, AddHom.coe_mk, map_zero, add_zero,
      Prod.snd_sub, Prod.smul_snd]
    rw [show (b : R) = ((b - 1 : ℕ) : R) + 1 by
        rw [← Nat.cast_one (R := R), ← Nat.cast_add, Nat.sub_add_cancel hb],
      add_smul, one_smul, neg_smul]
    abel

/-- `ofKerPow` map `ShiftTwoSplitSpace R b →ₗ[R] (Fin b → R) × (Fin b → R)`
intertwining `shiftTwoSplitEnd R b` with `shiftTwoProdEnd (shift R b)`. -/
def shiftTwoProdInv {b : ℕ} (hb : 1 ≤ b) :
    ShiftTwoSplitSpace R b →ₗ[R] (Fin b → R) × (Fin b → R) :=
  let L := shiftTwoProdEnd (JordanBlock.shift R b)
  let y₁ : (Fin b → R) × (Fin b → R) := (Pi.single ⟨0, hb⟩ 1, 0)
  let y₂ : (Fin b → R) × (Fin b → R) :=
    if h2 : 1 < b then (Pi.single ⟨1, h2⟩ 1, -((b - 1 : ℕ) : R) • Pi.single ⟨0, hb⟩ 1) else 0
  have hy₁ : (L ^ (b + 1)) y₁ = 0 := by
    rw [shiftTwoProdEnd_pow, Nat.add_sub_cancel, pow_succ, JordanBlock.shift_pow_self, zero_mul]
    simp
  have hy₂ : (L ^ (b - 1)) y₂ = 0 := by
    by_cases h2 : 1 < b
    · rw [show y₂ = L y₁ - (b : R) • (0, Pi.single ⟨0, hb⟩ 1) by
          simpa [y₂, h2, L, y₁] using shiftTwoProdGen_rel (R := R) hb h2,
        map_sub, map_smul, ← Module.End.mul_apply, ← pow_succ, Nat.sub_add_cancel hb,
        shiftTwoProdEnd_pow, shiftTwoProdEnd_pow, JordanBlock.shift_pow_self]
      simp [y₁]
    · simp [y₂, h2]
  (JordanBlock.ofKerPow (N := L) (d := b + 1) y₁ hy₁).coprod
    (JordanBlock.ofKerPow (N := L) (d := b - 1) y₂ hy₂)

theorem shiftTwoProdInv_intertwine {b : ℕ} (hb : 1 ≤ b) :
    shiftTwoProdInv (R := R) hb ∘ₗ shiftTwoSplitEnd R b =
      shiftTwoProdEnd (JordanBlock.shift R b) ∘ₗ shiftTwoProdInv (R := R) hb :=
  LinearMap.ext fun ⟨x, y⟩ => by
    simp only [shiftTwoProdInv, shiftTwoSplitEnd, LinearMap.comp_apply, LinearMap.coprod_apply,
      LinearMap.prodMap_apply, map_add]
    exact congrArg₂ (· + ·)
      (LinearMap.congr_fun (JordanBlock.ofKerPow_intertwine _ _) x)
      (LinearMap.congr_fun (JordanBlock.ofKerPow_intertwine _ _) y)

/-- `toOfCompPow` left-inverse of `shiftTwoProdInv` under `IsUnit (b : R)`. -/
noncomputable def shiftTwoProdFwd {b : ℕ} (hb : 1 ≤ b) (hu : IsUnit (b : R)) :
    (Fin b → R) × (Fin b → R) →ₗ[R] ShiftTwoSplitSpace R b :=
  let L := shiftTwoProdEnd (JordanBlock.shift R b)
  let u : R := (hu.unit⁻¹ : Rˣ)
  let φ₁ : ((Fin b → R) × (Fin b → R)) →ₗ[R] R :=
    { toFun := fun p => u * p.2 ⟨b - 1, by omega⟩
      map_add' := fun _ _ => by simp [mul_add]
      map_smul' := fun _ _ => by simp [smul_eq_mul, mul_left_comm] }
  have hφ₁ : φ₁ ∘ₗ L ^ (b + 1) = 0 := LinearMap.ext fun p => by
    rw [LinearMap.comp_apply, LinearMap.zero_apply, shiftTwoProdEnd_pow, Nat.add_sub_cancel,
      pow_succ, JordanBlock.shift_pow_self, zero_mul]
    simp [φ₁]
  let π₁ := JordanBlock.toOfCompPow (N := L) (d := b + 1) φ₁ hφ₁
  let π₂ : ((Fin b → R) × (Fin b → R)) →ₗ[R] (Fin (b - 1) → R) :=
    if h2 : 1 < b then
      let φ₂ : ((Fin b → R) × (Fin b → R)) →ₗ[R] R :=
        { toFun := fun p =>
            u * (((b - 1 : ℕ) : R) * p.1 ⟨b - 1, by omega⟩ - p.2 ⟨b - 2, by omega⟩)
          map_add' := fun _ _ => by
            dsimp
            ring
          map_smul' := fun _ _ => by
            dsimp
            ring }
      JordanBlock.toOfCompPow (N := L) (d := b - 1) φ₂ (LinearMap.ext fun p => by
        simp only [LinearMap.comp_apply, LinearMap.zero_apply, shiftTwoProdEnd_pow, φ₂, L,
          LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          JordanBlock.shift_pow_apply, le_refl, show ¬(b - 1 ≤ b - 2) by omega,
          show b - 1 - 1 ≤ b - 2 by omega, ↓reduceDIte]
        have h0 : (⟨b - 1 - (b - 1), by omega⟩ : Fin b) = ⟨0, hb⟩ := Fin.ext (by dsimp; omega)
        have h1 : (⟨b - 2 - (b - 1 - 1), by omega⟩ : Fin b) = ⟨0, hb⟩ := Fin.ext (by dsimp; omega)
        rw [h0, h1]
        ring)
    else 0
  π₁.prod π₂

theorem shiftTwoProdFwd_intertwine {b : ℕ} (hb : 1 ≤ b) (hu : IsUnit (b : R)) :
    shiftTwoProdFwd hb hu ∘ₗ shiftTwoProdEnd (JordanBlock.shift R b) =
      shiftTwoSplitEnd R b ∘ₗ shiftTwoProdFwd hb hu := by
  refine LinearMap.ext fun p => Prod.ext ?_ ?_
  · simpa [shiftTwoProdFwd, shiftTwoSplitEnd] using
      LinearMap.congr_fun (JordanBlock.toOfCompPow_intertwine _ _) p
  · by_cases h2 : 1 < b
    · simpa [shiftTwoProdFwd, shiftTwoSplitEnd, h2] using
        LinearMap.congr_fun (JordanBlock.toOfCompPow_intertwine _ _) p
    · exact funext fun i => Fin.elim0 (cast (congrArg Fin (by omega)) i)

theorem shiftTwoProdFwd_gen₁ {b : ℕ} (hb : 1 ≤ b) (hu : IsUnit (b : R)) :
    shiftTwoProdFwd hb hu (Pi.single ⟨0, hb⟩ 1, 0) = (Pi.single ⟨0, Nat.succ_pos b⟩ 1, 0) := by
  refine Prod.ext (funext fun k => ?_) (funext fun j => ?_)
  · simp only [shiftTwoProdFwd, LinearMap.prod_apply, Function.prod_apply,
      JordanBlock.toOfCompPow, LinearMap.coe_mk, AddHom.coe_mk, shiftTwoProdEnd_pow,
      map_zero, Pi.add_apply, Pi.zero_apply, zero_add, Pi.smul_apply, smul_eq_mul,
      JordanBlock.shift_pow_single_apply, Pi.single_apply, Nat.add_sub_cancel]
    by_cases hk : k = ⟨0, Nat.succ_pos b⟩
    · subst hk
      simp [hu.val_inv_mul]
    · simp only [hk, ↓reduceIte]
      by_cases hkb : b - k.1 = 0
      · simp [hkb]
      · have hk0 : k.1 ≠ 0 := fun h0 => hk (Fin.ext h0)
        rw [ite_eq_right_iff.mpr fun h => absurd h (by omega)]
        simp
  · have hjlt := j.isLt
    have h2 : 1 < b := by omega
    simp only [shiftTwoProdFwd, LinearMap.prod_apply, Function.prod_apply, h2, ↓reduceDIte,
      JordanBlock.toOfCompPow, LinearMap.coe_mk, AddHom.coe_mk, shiftTwoProdEnd_pow,
      map_zero, Pi.add_apply, Pi.zero_apply, zero_add, Pi.smul_apply, smul_eq_mul,
      JordanBlock.shift_pow_single_apply, show b - 1 - 1 - j.1 = b - 2 - j.1 by omega]
    rw [ite_eq_right_iff.mpr fun h => absurd h (by omega)]
    by_cases hj : b - 2 - j.1 = 0
    · simp [hj]
    · rw [ite_eq_right_iff.mpr fun h => absurd h (by omega)]
      simp

theorem shiftTwoProdFwd_gen₂ {b : ℕ} (hb : 1 ≤ b) (hu : IsUnit (b : R)) (h2 : 1 < b) :
    (b : R) • shiftTwoProdFwd hb hu (0, Pi.single ⟨0, hb⟩ 1) =
      (Pi.single ⟨1, by omega⟩ 1, -Pi.single ⟨0, by omega⟩ 1) := by
  refine Prod.ext (funext fun k => ?_) (funext fun j => ?_)
  · simp only [Prod.smul_fst, Pi.smul_apply, smul_eq_mul, shiftTwoProdFwd, LinearMap.prod_apply,
      Function.prod_apply, JordanBlock.toOfCompPow, LinearMap.coe_mk, AddHom.coe_mk,
      shiftTwoProdEnd_pow, map_zero, smul_zero, add_zero, JordanBlock.shift_pow_single_apply,
      Pi.single_apply, Nat.add_sub_cancel]
    have hiff : 0 + (b - k.1) = b - 1 ↔ k = ⟨1, by omega⟩ := by
      rw [Fin.ext_iff]
      dsimp
      omega
    rw [if_congr hiff rfl rfl, ← mul_assoc, hu.mul_val_inv, one_mul]
  · simp only [Prod.smul_snd, Pi.smul_apply, smul_eq_mul, shiftTwoProdFwd, LinearMap.prod_apply,
      Function.prod_apply, h2, ↓reduceDIte, JordanBlock.toOfCompPow, LinearMap.coe_mk,
      AddHom.coe_mk, shiftTwoProdEnd_pow, map_zero, smul_zero, add_zero, Pi.zero_apply,
      mul_zero, zero_sub, JordanBlock.shift_pow_single_apply, Pi.neg_apply, Pi.single_apply,
      show b - 1 - 1 - j.1 = b - 2 - j.1 by omega]
    have hiff : 0 + (b - 2 - j.1) = b - 2 ↔ j = ⟨0, by omega⟩ := by
      rw [Fin.ext_iff]
      dsimp
      omega
    rw [if_congr hiff rfl rfl, mul_neg, mul_neg, ← mul_assoc, hu.mul_val_inv, one_mul]

theorem shiftTwoProdFwd_comp_inv {b : ℕ} (hb : 1 ≤ b) (hu : IsUnit (b : R)) :
    shiftTwoProdFwd hb hu ∘ₗ shiftTwoProdInv (R := R) hb = LinearMap.id := by
  let S := shiftTwoSplitEnd R b
  let F := shiftTwoProdFwd hb hu ∘ₗ shiftTwoProdInv (R := R) hb
  let y₁ : (Fin b → R) × (Fin b → R) := (Pi.single ⟨0, hb⟩ 1, 0)
  let v₂ : (Fin b → R) × (Fin b → R) := (0, Pi.single ⟨0, hb⟩ 1)
  have hF : F ∘ₗ S = S ∘ₗ F := by
    rw [LinearMap.comp_assoc, shiftTwoProdInv_intertwine, ← LinearMap.comp_assoc,
      shiftTwoProdFwd_intertwine, LinearMap.comp_assoc]
  have hSpow : ∀ (n : ℕ) (p : ShiftTwoSplitSpace R b),
      (S ^ n) p = ((JordanBlock.shift R (b + 1) ^ n) p.1,
        (JordanBlock.shift R (b - 1) ^ n) p.2) := fun n p =>
    Nat.rec rfl (fun _ ih => by simp [pow_succ', Module.End.mul_apply, ih, S]) n
  have h1 : F (Pi.single ⟨0, Nat.succ_pos b⟩ 1, 0) = (Pi.single ⟨0, Nat.succ_pos b⟩ 1, 0) := by
    simpa [F, shiftTwoProdInv, JordanBlock.ofKerPow_single] using shiftTwoProdFwd_gen₁ hb hu
  have h2_gen : ∀ h2 : 1 < b,
      F (0, Pi.single ⟨0, by omega⟩ 1) = (0, Pi.single ⟨0, by omega⟩ 1) := fun h2 => by
    have hinv2 : shiftTwoProdInv (R := R) hb (0, Pi.single ⟨0, by omega⟩ 1) =
        shiftTwoProdEnd (JordanBlock.shift R b) y₁ - (b : R) • v₂ := by
      simpa [shiftTwoProdInv, h2, JordanBlock.ofKerPow_single, y₁, v₂] using
        shiftTwoProdGen_rel (R := R) hb h2
    have hLy₁ : shiftTwoProdFwd hb hu (shiftTwoProdEnd (JordanBlock.shift R b) y₁) =
        (Pi.single ⟨1, by omega⟩ 1, 0) := by
      have := LinearMap.congr_fun (shiftTwoProdFwd_intertwine hb hu) y₁
      simpa [y₁, shiftTwoProdFwd_gen₁ hb hu, JordanBlock.shift_single, show 0 < b by omega] using
        this
    rw [LinearMap.comp_apply, hinv2, map_sub, map_smul, hLy₁, shiftTwoProdFwd_gen₂ hb hu h2]
    exact Prod.ext (sub_self _) (by simp)
  have hF_inl : F ∘ₗ LinearMap.inl R (Fin (b + 1) → R) (Fin (b - 1) → R) = LinearMap.inl R _ _ :=
    (Pi.basisFun R (Fin (b + 1))).ext fun k => by
      have hsk : (Pi.single k (1 : R), (0 : Fin (b - 1) → R)) =
          (S ^ k.1) (Pi.single ⟨0, Nat.succ_pos b⟩ 1, 0) := by
        rw [hSpow]
        exact Prod.ext (JordanBlock.shift_pow_single_zero R (Nat.succ_pos b) k 1).symm
          (map_zero _).symm
      rw [LinearMap.comp_apply, LinearMap.inl_apply, Pi.basisFun_apply, hsk,
        ← LinearMap.comp_apply, Module.End.comp_pow_eq_pow_comp hF, LinearMap.comp_apply, h1]
  have hF_inr : F ∘ₗ LinearMap.inr R (Fin (b + 1) → R) (Fin (b - 1) → R) = LinearMap.inr R _ _ :=
    (Pi.basisFun R (Fin (b - 1))).ext fun j => by
      have hjlt := j.isLt
      have h2 : 1 < b := by omega
      have hsj : ((0 : Fin (b + 1) → R), Pi.single j (1 : R)) =
          (S ^ j.1) (0, Pi.single ⟨0, by omega⟩ 1) := by
        rw [hSpow]
        exact Prod.ext (map_zero _).symm
          (JordanBlock.shift_pow_single_zero R (by omega) j 1).symm
      rw [LinearMap.comp_apply, LinearMap.inr_apply, Pi.basisFun_apply, hsj,
        ← LinearMap.comp_apply, Module.End.comp_pow_eq_pow_comp hF, LinearMap.comp_apply, h2_gen h2]
  exact LinearMap.ext fun ⟨x, y⟩ => by
    rw [show (x, y) = LinearMap.inl R _ _ x + LinearMap.inr R _ _ y from
        Prod.ext (by simp) (by simp),
      map_add, ← LinearMap.comp_apply, hF_inl, ← LinearMap.comp_apply, hF_inr]
    rfl

theorem shiftTwoProdInv_surjective {b : ℕ} (hb : 1 ≤ b) (hu : IsUnit (b : R)) :
    Function.Surjective (shiftTwoProdInv (R := R) hb) := by
  let L := shiftTwoProdEnd (JordanBlock.shift R b)
  let M := LinearMap.range (shiftTwoProdInv (R := R) hb)
  have hL : ∀ p ∈ M, L p ∈ M := fun p ⟨q, hq⟩ =>
    ⟨_, (LinearMap.congr_fun (shiftTwoProdInv_intertwine hb) q).trans (hq ▸ rfl)⟩
  have hv₁ : (Pi.single ⟨0, hb⟩ (1 : R), (0 : Fin b → R)) ∈ M :=
    ⟨(Pi.single ⟨0, Nat.succ_pos b⟩ 1, 0), by simp [shiftTwoProdInv, JordanBlock.ofKerPow_single]⟩
  have hv₂ : ((0 : Fin b → R), Pi.single ⟨0, hb⟩ (1 : R)) ∈ M := by
    by_cases h2 : 1 < b
    · have hy₂ : (Pi.single ⟨1, h2⟩ (1 : R), -((b - 1 : ℕ) : R) • Pi.single ⟨0, hb⟩ (1 : R)) ∈ M :=
        ⟨(0, Pi.single ⟨0, by omega⟩ 1), by simp [shiftTwoProdInv, h2, JordanBlock.ofKerPow_single]⟩
      have hbm := sub_mem (hL _ hv₁) hy₂
      rw [shiftTwoProdGen_rel (R := R) hb h2, sub_sub_cancel] at hbm
      have hsc := Submodule.smul_mem M (hu.unit⁻¹ : Rˣ) hbm
      rwa [smul_smul, hu.val_inv_mul, one_smul] at hsc
    · have hLy₁ : L (Pi.single ⟨0, hb⟩ 1, 0) = (0, Pi.single ⟨0, hb⟩ 1) :=
        Prod.ext (by simp [L, shiftTwoProdEnd, JordanBlock.shift_single, h2])
          (by simp [L, shiftTwoProdEnd])
      exact hLy₁ ▸ hL _ hv₁
  have h0m : ∀ (k : ℕ) (hk : k < b), ((0 : Fin b → R), Pi.single ⟨k, hk⟩ (1 : R)) ∈ M := fun k =>
    Nat.rec (fun _ => hv₂) (fun k ih hk => by
      have hstep : L (0, Pi.single ⟨k, by omega⟩ 1) = (0, Pi.single ⟨k + 1, hk⟩ 1) :=
        Prod.ext (by simp [L, shiftTwoProdEnd])
          (by simp [L, shiftTwoProdEnd, JordanBlock.shift_single, hk])
      exact hstep ▸ hL _ (ih (by omega))) k
  have hm0 : ∀ (k : ℕ) (hk : k < b), (Pi.single ⟨k, hk⟩ (1 : R), (0 : Fin b → R)) ∈ M := fun k =>
    Nat.rec (fun _ => hv₁) (fun k ih hk => by
      have hstep : L (Pi.single ⟨k, by omega⟩ 1, 0) - (0, Pi.single ⟨k, by omega⟩ 1) =
          (Pi.single ⟨k + 1, hk⟩ 1, 0) :=
        Prod.ext (by simp [L, shiftTwoProdEnd, JordanBlock.shift_single, hk])
          (by simp [L, shiftTwoProdEnd])
      exact hstep ▸ sub_mem (hL _ (ih (by omega))) (h0m k (by omega))) k
  rw [← LinearMap.range_eq_top, eq_top_iff]
  rintro ⟨A, B⟩ _
  rw [show (A, B) = ∑ m : Fin b, A m • (Pi.single m 1, (0 : Fin b → R)) +
      ∑ m : Fin b, B m • ((0 : Fin b → R), Pi.single m 1) by
    refine Prod.ext ?_ ?_
    · conv_lhs => rw [← (Pi.basisFun R (Fin b)).sum_repr A]
      simp [Prod.fst_sum]
    · conv_lhs => rw [← (Pi.basisFun R (Fin b)).sum_repr B]
      simp [Prod.snd_sum]]
  exact add_mem (Submodule.sum_mem M fun m _ => Submodule.smul_mem M _ (hm0 m.1 m.2))
    (Submodule.sum_mem M fun m _ => Submodule.smul_mem M _ (h0m m.1 m.2))

section ShiftTwo

variable {b : ℕ} (hb : 1 ≤ b) (hu : IsUnit (b : R))

/-- Canonical Clebsch–Gordan decomposition
`(Fin 2 → R) ⊗ (Fin b → R) ≃ ShiftTwoSplitSpace R b` intertwining
`lieTensor (shift R 2) (shift R b)` with `shiftTwoSplitEnd R b`. -/
noncomputable def lieTensorShiftTwoEquiv :
    ((Fin 2 → R) ⊗[R] (Fin b → R)) ≃ₗ[R] ShiftTwoSplitSpace R b :=
  let eProd : ((Fin b → R) × (Fin b → R)) ≃ₗ[R] ShiftTwoSplitSpace R b :=
    LinearEquiv.ofLinearMap (shiftTwoProdFwd hb hu) (shiftTwoProdInv (R := R) hb)
      (shiftTwoProdFwd_comp_inv hb hu) (LinearMap.ext fun p => by
        obtain ⟨q, rfl⟩ := shiftTwoProdInv_surjective hb hu p
        exact congrArg (shiftTwoProdInv (R := R) hb)
          (LinearMap.congr_fun (shiftTwoProdFwd_comp_inv hb hu) q))
  (finTwoTensorEquivProd R (Fin b → R)).trans eProd

theorem lieTensorShiftTwoEquiv_intertwine :
    (lieTensorShiftTwoEquiv hb hu).toLinearMap ∘ₗ
        lieTensor (JordanBlock.shift R 2) (JordanBlock.shift R b) =
      shiftTwoSplitEnd R b ∘ₗ (lieTensorShiftTwoEquiv hb hu).toLinearMap :=
  trans_intertwine (finTwoTensorEquivProd_intertwine _) (shiftTwoProdFwd_intertwine hb hu)

/-- Group-tensor Clebsch–Gordan decomposition
`(Fin 2 → R) ⊗ (Fin b → R) ≃ ShiftTwoSplitSpace R b` intertwining
`groupTensor (shift R 2) (shift R b)` with `shiftTwoSplitEnd R b`. -/
noncomputable def groupTensorShiftTwoEquiv :
    ((Fin 2 → R) ⊗[R] (Fin b → R)) ≃ₗ[R] ShiftTwoSplitSpace R b :=
  (groupTensorShiftEquivLie 2
    (IsNilpotent.isUnit_one_add ⟨b, JordanBlock.shift_pow_self R b⟩)).trans
    (lieTensorShiftTwoEquiv hb hu)

theorem groupTensorShiftTwoEquiv_intertwine :
    (groupTensorShiftTwoEquiv hb hu).toLinearMap ∘ₗ
        groupTensor (JordanBlock.shift R 2) (JordanBlock.shift R b) =
      shiftTwoSplitEnd R b ∘ₗ (groupTensorShiftTwoEquiv hb hu).toLinearMap :=
  trans_intertwine (groupTensorShiftEquivLie_intertwine 2 _)
    (lieTensorShiftTwoEquiv_intertwine hb hu)

end ShiftTwo

end TensorShiftEquivs

end Module.End
