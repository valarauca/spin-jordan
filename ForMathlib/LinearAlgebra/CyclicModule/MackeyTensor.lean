/-
Copyright (c) 2026 Spin-Jordan Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ForMathlib.LinearAlgebra.CyclicModule.RegularSymmetric
import ForMathlib.LinearAlgebra.Derivation.CartierSplitting
import ForMathlib.LinearAlgebra.End.JordanBlockSplit
import Mathlib.LinearAlgebra.DirectSum.TensorProduct

/-!
# Mackey Tensor-Freeness, Regular-Shift Conjugation, and Pure-Power Projection

General characteristic-free ring-level infrastructure:
* `Module.End.isFreeNilpotent_of_homotopy` and `Module.End.isFreeNilpotent_lTensor_shift` via the
  split upper-shift homotopy (no coordinate chasing, no flatness on `M₁`).
* `Module.End.regularShiftEquivJordanBlock` over non-commutative `[Ring R]` under vanishing middle
  binomials, computable `Module.End.funPushforward`, `SymmetricAlgebra.mapDeg_funPushforward`, and
  divisibility compatibility `regularShiftEquivJordanBlock_comp_of_intertwine`.
* `Module.End.mackeyTwistEquiv` and ring-level Mackey tensor-freeness
  `isFreeNilpotent_tensorMap_regularShift_sub_one` / `isFreeNilpotent_tensorMap_permEnd_sub_one`.
* `Module.End.purePowProj`: `R`-linear pure-power projection `Sym^n M →ₗ[R] frobTwist R M n` under
  `n ≠ 0` and vanishing middle binomials.
-/

open LinearMap Module Module.End
open scoped DirectSum TensorProduct

namespace Module.End

section HomotopyFree

theorem pow_mod_eq_pow_of_pow_eq_one {M : Type*} [Monoid M] {g : M} {q : ℕ}
    (hg : g ^ q = 1) (n : ℕ) : g ^ (n % q) = g ^ n := by
  conv_rhs => rw [← Nat.div_add_mod n q, pow_add, pow_mul, hg, one_pow, one_mul]

/-- Ring-level homotopy criterion for `q`-free nilpotency: if `N ^ q = 0` and
`N ^ (q - 1) * V + U * N = 1`, then `N` is `q`-free. -/
theorem isFreeNilpotent_of_homotopy {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    {N U V : Module.End R M} {q : ℕ} (hpow : N ^ q = 0)
    (h : N ^ (q - 1) * V + U * N = 1) : IsFreeNilpotent N q :=
  (isFreeNilpotent_iff_pow_and_ker_le_range N q).mpr ⟨hpow, fun x hx => ⟨V x, by
    have h1 := LinearMap.congr_fun h x
    simp only [LinearMap.add_apply, Module.End.mul_apply, Module.End.one_eq_id, LinearMap.id_apply,
      LinearMap.mem_ker.mp hx, map_zero, add_zero] at h1
    exact h1⟩⟩

/-- Coordinate reindexing endomorphism `v ↦ (i ↦ if h : P i then v (f i h) else 0)`. -/
def finCondEnd (R : Type*) [Semiring R] {q : ℕ} (P : Fin q → Prop) [DecidablePred P]
    (f : ∀ i, P i → Fin q) : Module.End R (Fin q → R) where
  toFun v i := if h : P i then v (f i h) else 0
  map_add' _ _ := funext fun i => by dsimp only [Pi.add_apply]; split_ifs <;> simp
  map_smul' _ _ := funext fun i => by
    dsimp only [Pi.smul_apply, RingHom.id_apply]; split_ifs <;> simp

/-- `(JordanBlock.shift R q).lTensor M₁` is `q`-free over any `[CommRing R]` and any module `M₁`. -/
theorem isFreeNilpotent_lTensor_shift (R M₁ : Type*) [CommRing R] [AddCommGroup M₁] [Module R M₁]
    (q : ℕ) : IsFreeNilpotent ((JordanBlock.shift R q).lTensor M₁) q := by
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · have : Subsingleton (M₁ ⊗[R] (Fin 0 → R)) :=
      ⟨fun x y => by
        have hz : ∀ z : M₁ ⊗[R] (Fin 0 → R), z = 0 := fun z =>
          TensorProduct.inductionOn z
            (fun _ v => by rw [Subsingleton.elim v 0, TensorProduct.tmul_zero])
            (fun _ _ h₁ h₂ => by rw [h₁, h₂, add_zero])
        rw [hz x, hz y]⟩
    exact IsFreeNilpotent.of_subsingleton _ 0
  · let U := finCondEnd R (fun i : Fin q => i.1 + 1 < q) fun i h => ⟨i.1 + 1, h⟩
    let V := finCondEnd R (fun i : Fin q => i.1 = 0) fun _ _ => ⟨q - 1, by omega⟩
    have hhom : (JordanBlock.shift R q ^ (q - 1)) ∘ₗ V + U ∘ₗ JordanBlock.shift R q =
        LinearMap.id :=
      LinearMap.ext fun v => funext fun i => by
        change (JordanBlock.shift R q ^ (q - 1)) (V v) i + U (JordanBlock.shift R q v) i = v i
        rw [JordanBlock.shift_pow_apply]
        dsimp only [U, V, finCondEnd, LinearMap.coe_mk, AddHom.coe_mk, JordanBlock.shift_apply]
        by_cases hi : i.1 + 1 < q
        · simp only [show ¬ (q - 1 ≤ i.1) by omega, hi, Nat.succ_pos, ↓reduceDIte, zero_add]
          exact congrArg v (Fin.ext (Nat.add_sub_cancel i.1 1))
        · simp only [show q - 1 ≤ i.1 by omega, show i.1 - (q - 1) = 0 by omega, hi,
            ↓reduceDIte, add_zero]
          exact congrArg v (Fin.ext (by dsimp; omega))
    have hlpow : ∀ k : ℕ, ((JordanBlock.shift R q).lTensor M₁) ^ k =
        (JordanBlock.shift R q ^ k).lTensor M₁ := fun k => by
      induction k with
      | zero => simp [Module.End.one_eq_id]
      | succ k ih =>
        rw [pow_succ, pow_succ, ih, Module.End.mul_eq_comp, Module.End.mul_eq_comp,
          LinearMap.lTensor_comp]
    refine isFreeNilpotent_of_homotopy (U := U.lTensor M₁) (V := V.lTensor M₁)
      (by rw [hlpow, JordanBlock.shift_pow_self, LinearMap.lTensor_zero]) ?_
    rw [hlpow, Module.End.mul_eq_comp, Module.End.mul_eq_comp, ← LinearMap.lTensor_comp,
      ← LinearMap.lTensor_comp, ← LinearMap.lTensor_add, hhom, LinearMap.lTensor_id,
      Module.End.one_eq_id]

end HomotopyFree

section FunPushforward

/-- Computable pushforward `(α → R) →ₗ[R] (β → R)` along `φ : α → β`, sending `e_a ↦ e_{φ a}`. -/
def funPushforward (R : Type*) [Semiring R] {α β : Type*} [Fintype α] [DecidableEq β]
    (φ : α → β) : (α → R) →ₗ[R] (β → R) :=
  funLinearComb R fun a : α => Pi.single (φ a) (1 : R)

@[simp] theorem funPushforward_single (R : Type*) [Semiring R] {α β : Type*} [Fintype α]
    [DecidableEq α] [DecidableEq β] (φ : α → β) (a : α) :
    funPushforward R φ (Pi.single a 1) = Pi.single (φ a) 1 := by
  rw [funPushforward, funLinearComb_single, one_smul]

end FunPushforward

section RegularShiftEquiv

theorem regularShift_single {R : Type*} [Semiring R] {q : ℕ} [NeZero q] (a : ZMod q) :
    regularShift R q (Pi.single a (1 : R)) = Pi.single (a + 1) 1 :=
  funext fun x => by
    rw [regularShift_apply]
    simp [Pi.single_apply, sub_eq_iff_eq_add]

theorem regularShift_pow_single_zero {R : Type*} [Semiring R] {q : ℕ} [NeZero q] (k : ℕ) :
    (regularShift R q ^ k) (Pi.single (0 : ZMod q) (1 : R)) = Pi.single (k : ZMod q) 1 :=
  funext fun x => by
    rw [regularShift_pow_apply]
    simp [Pi.single_apply, sub_eq_zero]

section RegularShiftRingEquiv

variable (R : Type*) [Ring R] (q : ℕ) [NeZero q]
  (hchoose : ∀ k, 0 < k → k < q → (q.choose k : R) = 0)

/-- Forward cyclic map `(Fin q → R) →ₗ[R] (ZMod q → R)` sending `e_k ↦ (regularShift - 1)^k δ_0`. -/
noncomputable def jordanBlockToRegularShift : (Fin q → R) →ₗ[R] (ZMod q → R) :=
  JordanBlock.ofKerPow (N := regularShift R q - 1) (Pi.single (0 : ZMod q) (1 : R))
    (by rw [regularShift_sub_one_pow_self hchoose]; rfl)

/-- Inverse linear map `(ZMod q → R) →ₗ[R] (Fin q → R)` sending `δ_a ↦ unip^a.val e_0`. -/
def regularShiftToJordanBlock : (ZMod q → R) →ₗ[R] (Fin q → R) :=
  funLinearComb R fun a : ZMod q => (JordanBlock.unip R q ^ a.val) (Pi.single ⟨0, NeZero.pos q⟩ 1)

theorem regularShiftToJordanBlock_single (a : ZMod q) :
    regularShiftToJordanBlock R q (Pi.single a 1) =
      (JordanBlock.unip R q ^ a.val) (Pi.single ⟨0, NeZero.pos q⟩ 1) := by
  rw [regularShiftToJordanBlock, funLinearComb_single, one_smul]

theorem jordanBlockToRegularShift_intertwine_shift :
    jordanBlockToRegularShift R q hchoose ∘ₗ JordanBlock.shift R q =
      (regularShift R q - 1) ∘ₗ jordanBlockToRegularShift R q hchoose := by
  unfold jordanBlockToRegularShift
  exact JordanBlock.ofKerPow_intertwine (N := regularShift R q - 1) (Pi.single (0 : ZMod q) (1 : R))
    (by rw [regularShift_sub_one_pow_self hchoose]; rfl)

theorem jordanBlockToRegularShift_intertwine_unip :
    jordanBlockToRegularShift R q hchoose ∘ₗ JordanBlock.unip R q =
      regularShift R q ∘ₗ jordanBlockToRegularShift R q hchoose :=
  LinearMap.ext fun v => by
    have hv := LinearMap.congr_fun (jordanBlockToRegularShift_intertwine_shift R q hchoose) v
    simp only [comp_apply, LinearMap.sub_apply, Module.End.one_eq_id] at hv ⊢
    simp [JordanBlock.unip, hv]

/-- Canonical equivalence `(Fin q → R) ≃ₗ[R] (ZMod q → R)` over any `[Ring R]` intertwining
`JordanBlock.shift R q` with `regularShift R q - 1` (and `unip` with `regularShift`). -/
noncomputable def regularShiftEquivJordanBlock : (Fin q → R) ≃ₗ[R] (ZMod q → R) :=
  LinearEquiv.ofLinearMap (jordanBlockToRegularShift R q hchoose) (regularShiftToJordanBlock R q)
    ((Pi.basisFun R (ZMod q)).ext fun a => by
      simp only [comp_apply, id_apply, Pi.basisFun_apply, regularShiftToJordanBlock_single]
      rw [← LinearMap.comp_apply,
        comp_pow_eq_pow_comp (jordanBlockToRegularShift_intertwine_unip R q hchoose) a.val,
        LinearMap.comp_apply,
        show jordanBlockToRegularShift R q hchoose (Pi.single ⟨0, NeZero.pos q⟩ 1) =
            Pi.single (0 : ZMod q) 1 by simp [jordanBlockToRegularShift],
        regularShift_pow_single_zero, ZMod.natCast_zmod_val])
    ((Pi.basisFun R (Fin q)).ext fun k => by
      have hunip : JordanBlock.unip R q ^ q = 1 :=
        sub_eq_zero.mp ((JordanBlock.unip_pow_sub_one_of_choose_eq_zero R (NeZero.pos q)
          hchoose).trans (JordanBlock.shift_pow_self R q))
      have hinv_reg : regularShiftToJordanBlock R q ∘ₗ regularShift R q =
          JordanBlock.unip R q ∘ₗ regularShiftToJordanBlock R q :=
        (Pi.basisFun R (ZMod q)).ext fun a => by
          simp only [comp_apply, Pi.basisFun_apply, regularShift_single,
            regularShiftToJordanBlock_single, ← Module.End.mul_apply, ← pow_succ']
          rw [show (a + 1).val = (a.val + 1) % q by
              rw [← ZMod.val_natCast, Nat.cast_add, ZMod.natCast_zmod_val, Nat.cast_one],
            pow_mod_eq_pow_of_pow_eq_one hunip]
      have hinv_shift : regularShiftToJordanBlock R q ∘ₗ (regularShift R q - 1) =
          JordanBlock.shift R q ∘ₗ regularShiftToJordanBlock R q :=
        LinearMap.ext fun v => by
          have hv := LinearMap.congr_fun hinv_reg v
          simp only [comp_apply] at hv
          simp [JordanBlock.unip, hv]
      simp only [comp_apply, id_apply, Pi.basisFun_apply, jordanBlockToRegularShift,
        JordanBlock.ofKerPow_single, one_smul]
      rw [← LinearMap.comp_apply, comp_pow_eq_pow_comp hinv_shift k.1, LinearMap.comp_apply,
        regularShiftToJordanBlock_single, ZMod.val_zero, pow_zero, Module.End.one_eq_id,
        LinearMap.id_apply, JordanBlock.shift_pow_single_zero R (NeZero.pos q)])

theorem regularShiftEquivJordanBlock_single_zero :
    regularShiftEquivJordanBlock R q hchoose (Pi.single ⟨0, NeZero.pos q⟩ 1) =
      Pi.single (0 : ZMod q) 1 := by
  simp [regularShiftEquivJordanBlock, jordanBlockToRegularShift]

theorem regularShiftEquivJordanBlock_intertwine_shift :
    (regularShiftEquivJordanBlock R q hchoose).toLinearMap ∘ₗ JordanBlock.shift R q =
      (regularShift R q - 1) ∘ₗ (regularShiftEquivJordanBlock R q hchoose).toLinearMap :=
  LinearMap.ext fun v =>
    LinearMap.congr_fun (jordanBlockToRegularShift_intertwine_shift R q hchoose) v

theorem regularShiftEquivJordanBlock_intertwine_unip :
    (regularShiftEquivJordanBlock R q hchoose).toLinearMap ∘ₗ JordanBlock.unip R q =
      regularShift R q ∘ₗ (regularShiftEquivJordanBlock R q hchoose).toLinearMap :=
  LinearMap.ext fun v =>
    LinearMap.congr_fun (jordanBlockToRegularShift_intertwine_unip R q hchoose) v

theorem regularShiftEquivJordanBlock_symm_single (a : ZMod q) :
    (regularShiftEquivJordanBlock R q hchoose).symm (Pi.single a 1) =
      (JordanBlock.unip R q ^ a.val) (Pi.single ⟨0, NeZero.pos q⟩ 1) :=
  regularShiftToJordanBlock_single R q a

end RegularShiftRingEquiv

/-- Divisibility compatibility: any `unip`-intertwining map `J_q → J_{q'}` preserving `e_0`
conjugates under `regularShiftEquivJordanBlock` to `funPushforward R (ZMod.castHom hdvd)`. -/
theorem regularShiftEquivJordanBlock_comp_of_intertwine {R : Type*} [Ring R] {q q' : ℕ}
    [NeZero q] [NeZero q'] (hdvd : q' ∣ q)
    (hch : ∀ k, 0 < k → k < q → (q.choose k : R) = 0)
    (hch' : ∀ k, 0 < k → k < q' → (q'.choose k : R) = 0)
    (f : (Fin q → R) →ₗ[R] (Fin q' → R))
    (hf : f ∘ₗ JordanBlock.unip R q = JordanBlock.unip R q' ∘ₗ f)
    (h0 : f (Pi.single ⟨0, NeZero.pos q⟩ 1) = Pi.single ⟨0, NeZero.pos q'⟩ 1) :
    (regularShiftEquivJordanBlock R q' hch').toLinearMap ∘ₗ f ∘ₗ
        (regularShiftEquivJordanBlock R q hch).symm.toLinearMap =
      funPushforward R (ZMod.castHom hdvd (ZMod q')) :=
  (Pi.basisFun R (ZMod q)).ext fun a => by
    simp only [comp_apply, LinearEquiv.coe_toLinearMap, Pi.basisFun_apply, funPushforward_single,
      regularShiftEquivJordanBlock_symm_single]
    rw [← LinearMap.comp_apply, comp_pow_eq_pow_comp hf a.val, LinearMap.comp_apply, h0,
      ← LinearEquiv.coe_toLinearMap, ← LinearMap.comp_apply,
      comp_pow_eq_pow_comp (regularShiftEquivJordanBlock_intertwine_unip R q' hch') a.val,
      LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, regularShiftEquivJordanBlock_single_zero,
      regularShift_pow_single_zero]
    rw [show (a.val : ZMod q') = ZMod.castHom hdvd (ZMod q') a by
      rw [← map_natCast (ZMod.castHom hdvd (ZMod q')) a.val, ZMod.natCast_zmod_val]]

end RegularShiftEquiv

section MackeyTwist

variable {R M₁ : Type*} [CommRing R] [AddCommGroup M₁] [Module R M₁]
  {q : ℕ} [NeZero q] {g₁ : Module.End R M₁}

/-- Diagonal power-twist endomorphism `m ⊗ e_a ↦ (g₁ ^ e a) m ⊗ e_a` on `M₁ ⊗ (ZMod q → R)`. -/
noncomputable def mackeyTwistMap (g₁ : Module.End R M₁) (e : ZMod q → ℕ) :
    Module.End R (M₁ ⊗[R] (ZMod q → R)) :=
  TensorProduct.lift
    { toFun := fun m => funLinearComb R fun a : ZMod q => (g₁ ^ e a) m ⊗ₜ[R] Pi.single a (1 : R)
      map_add' := fun _ _ => LinearMap.ext fun _ => by
        simp [funLinearComb, TensorProduct.add_tmul, Finset.sum_add_distrib]
      map_smul' := fun r m => LinearMap.ext fun f => by
        simp only [LinearMap.smul_apply, funLinearComb, coe_mk, AddHom.coe_mk, RingHom.id_apply,
          map_smul, TensorProduct.smul_tmul', Finset.smul_sum]
        exact Finset.sum_congr rfl fun a _ => congrArg (· ⊗ₜ[R] _) (smul_comm (f a) r _) }

@[simp] theorem mackeyTwistMap_tmul_single (e : ZMod q → ℕ) (m : M₁) (b : ZMod q) :
    mackeyTwistMap g₁ e (m ⊗ₜ[R] Pi.single b 1) = (g₁ ^ e b) m ⊗ₜ[R] Pi.single b 1 := by
  simp [mackeyTwistMap]

/-- Ring-level Mackey twist `M₁ ⊗ (ZMod q → R) ≃ₗ[R] M₁ ⊗ (ZMod q → R)` intertwining
`(regularShift R q).lTensor M₁` with `TensorProduct.map g₁ (regularShift R q)` when `g₁ ^ q = 1`. -/
noncomputable def mackeyTwistEquiv (hg₁ : g₁ ^ q = 1) :
    (M₁ ⊗[R] (ZMod q → R)) ≃ₗ[R] (M₁ ⊗[R] (ZMod q → R)) :=
  have hcomp : ∀ (e₁ e₂ : ZMod q → ℕ), (∀ a, q ∣ e₁ a + e₂ a) →
      mackeyTwistMap g₁ e₁ ∘ₗ mackeyTwistMap g₁ e₂ = LinearMap.id := fun e₁ e₂ hdvd => by
    refine TensorProduct.ext (LinearMap.ext fun m => (Pi.basisFun R (ZMod q)).ext fun b => ?_)
    rw [Pi.basisFun_apply]
    change mackeyTwistMap g₁ e₁ (mackeyTwistMap g₁ e₂ (m ⊗ₜ[R] Pi.single b 1)) =
      m ⊗ₜ[R] Pi.single b 1
    rw [mackeyTwistMap_tmul_single, mackeyTwistMap_tmul_single, ← Module.End.mul_apply, ← pow_add]
    obtain ⟨k, hk⟩ := hdvd b
    rw [hk, pow_mul, hg₁, one_pow, Module.End.one_eq_id, LinearMap.id_apply]
  LinearEquiv.ofLinearMap (mackeyTwistMap g₁ fun a => a.val) (mackeyTwistMap g₁ fun a => (-a).val)
    (hcomp _ _ fun a => (ZMod.natCast_eq_zero_iff _ _).mp (by simp))
    (hcomp _ _ fun a => (ZMod.natCast_eq_zero_iff _ _).mp (by simp))

theorem mackeyTwistEquiv_intertwine (hg₁ : g₁ ^ q = 1) :
    (mackeyTwistEquiv hg₁).toLinearMap ∘ₗ (regularShift R q).lTensor M₁ =
      TensorProduct.map g₁ (regularShift R q) ∘ₗ (mackeyTwistEquiv hg₁).toLinearMap := by
  refine TensorProduct.ext (LinearMap.ext fun m => (Pi.basisFun R (ZMod q)).ext fun b => ?_)
  rw [Pi.basisFun_apply]
  change mackeyTwistMap g₁ (fun a => a.val) (m ⊗ₜ[R] regularShift R q (Pi.single b 1)) =
    TensorProduct.map g₁ (regularShift R q)
      (mackeyTwistMap g₁ (fun a => a.val) (m ⊗ₜ[R] Pi.single b 1))
  rw [regularShift_single, mackeyTwistMap_tmul_single, mackeyTwistMap_tmul_single,
    TensorProduct.map_tmul, regularShift_single, ← Module.End.mul_apply, ← pow_succ',
    show (b + 1).val = (b.val + 1) % q by
      rw [← ZMod.val_natCast, Nat.cast_add, ZMod.natCast_zmod_val, Nat.cast_one],
    pow_mod_eq_pow_of_pow_eq_one hg₁]

theorem isFreeNilpotent_tensorMap_regularShift_sub_one
    (hchoose : ∀ k, 0 < k → k < q → (q.choose k : R) = 0) (hg₁ : g₁ ^ q = 1) :
    IsFreeNilpotent (TensorProduct.map g₁ (regularShift R q) - 1) q := by
  let e₁ := TensorProduct.congr (LinearEquiv.refl R M₁) (regularShiftEquivJordanBlock R q hchoose)
  let e := e₁.trans (mackeyTwistEquiv hg₁)
  have he₁ : e₁.toLinearMap ∘ₗ (JordanBlock.shift R q).lTensor M₁ =
      ((regularShift R q).lTensor M₁ - 1) ∘ₗ e₁.toLinearMap := by
    refine TensorProduct.ext' fun m v => ?_
    simp only [comp_apply, LinearEquiv.coe_toLinearMap, e₁, TensorProduct.congr_tmul,
      LinearEquiv.refl_apply, LinearMap.lTensor_tmul, LinearMap.sub_apply, Module.End.one_eq_id,
      LinearMap.id_apply, ← TensorProduct.tmul_sub]
    exact congrArg (m ⊗ₜ[R] ·)
      (LinearMap.congr_fun (regularShiftEquivJordanBlock_intertwine_shift R q hchoose) v)
  have he₂ : (mackeyTwistEquiv hg₁).toLinearMap ∘ₗ ((regularShift R q).lTensor M₁ - 1) =
      (TensorProduct.map g₁ (regularShift R q) - 1) ∘ₗ (mackeyTwistEquiv hg₁).toLinearMap := by
    simp only [comp_sub, sub_comp, Module.End.one_eq_id, comp_id, id_comp,
      mackeyTwistEquiv_intertwine hg₁]
  have he : e.toLinearMap ∘ₗ (JordanBlock.shift R q).lTensor M₁ =
      (TensorProduct.map g₁ (regularShift R q) - 1) ∘ₗ e.toLinearMap := by
    change ((mackeyTwistEquiv hg₁).toLinearMap ∘ₗ e₁.toLinearMap) ∘ₗ _ = _
    rw [comp_assoc, he₁, ← comp_assoc, he₂, comp_assoc]
    rfl
  exact (isFreeNilpotent_iff_of_equiv e he).mp (isFreeNilpotent_lTensor_shift R M₁ q)

/-- Ring-level Mackey tensor-freeness for any `q`-periodic permutation module `b.permEnd σ`. -/
theorem isFreeNilpotent_tensorMap_permEnd_sub_one {M₂ ι : Type*} [AddCommGroup M₂] [Module R M₂]
    (hchoose : ∀ k, 0 < k → k < q → (q.choose k : R) = 0) (hg₁ : g₁ ^ q = 1)
    (b : Module.Basis ι R M₂) {σ : Equiv.Perm ι}
    (hper : ∀ i, Function.minimalPeriod σ i = q) :
    IsFreeNilpotent (TensorProduct.map g₁ (b.permEnd σ) - 1) q := by
  classical
  have hpos : ∀ i, 0 < Function.minimalPeriod σ i := fun i => hper i ▸ NeZero.pos q
  have : ∀ c, NeZero (orbitSize σ c) := fun c => ⟨Nat.ne_of_gt (hpos (Quotient.out c))⟩
  let e_orb := b.repr.trans (finsuppEquivDirectSumOrbits R hpos)
  let e_ds := TensorProduct.directSumRight R R M₁ (fun c => ZMod (orbitSize σ c) → R)
  let e := (TensorProduct.congr (LinearEquiv.refl R M₁) e_orb).trans e_ds
  let N_sum : Module.End R (⨁ c, M₁ ⊗[R] (ZMod (orbitSize σ c) → R)) :=
    DirectSum.lmap fun c => TensorProduct.map g₁ (regularShift R (orbitSize σ c)) - 1
  have he_orb : e_orb.toLinearMap ∘ₗ b.permEnd σ =
      DirectSum.lmap (fun c => regularShift R (orbitSize σ c)) ∘ₗ e_orb.toLinearMap := by
    rw [LinearEquiv.coe_trans, comp_assoc, b.permEnd_repr, ← comp_assoc,
      finsuppEquivDirectSumOrbits_intertwine, comp_assoc]
  have he_ds : TensorProduct.map g₁ (DirectSum.lmap fun c => regularShift R (orbitSize σ c)) ∘ₗ
        e_ds.symm.toLinearMap =
      e_ds.symm.toLinearMap ∘ₗ DirectSum.lmap fun c =>
        TensorProduct.map g₁ (regularShift R (orbitSize σ c)) :=
    DirectSum.linearMap_ext R fun c => TensorProduct.ext' fun m f => by
      simp [e_ds, TensorProduct.directSumRight_symm_lof_tmul]
  have he_map : e.toLinearMap ∘ₗ TensorProduct.map g₁ (b.permEnd σ) =
      DirectSum.lmap (fun c => TensorProduct.map g₁ (regularShift R (orbitSize σ c))) ∘ₗ
        e.toLinearMap := by
    have h1 : (TensorProduct.congr (LinearEquiv.refl R M₁) e_orb).toLinearMap ∘ₗ
          TensorProduct.map g₁ (b.permEnd σ) =
        TensorProduct.map g₁ (DirectSum.lmap fun c => regularShift R (orbitSize σ c)) ∘ₗ
          (TensorProduct.congr (LinearEquiv.refl R M₁) e_orb).toLinearMap := by
      refine TensorProduct.ext' fun m x => ?_
      simp only [comp_apply, LinearEquiv.coe_toLinearMap, TensorProduct.map_tmul,
        TensorProduct.congr_tmul, LinearEquiv.refl_apply]
      exact congrArg (g₁ m ⊗ₜ[R] ·) (LinearMap.congr_fun he_orb x)
    have h2 : e_ds.toLinearMap ∘ₗ
          TensorProduct.map g₁ (DirectSum.lmap fun c => regularShift R (orbitSize σ c)) =
        DirectSum.lmap (fun c => TensorProduct.map g₁ (regularShift R (orbitSize σ c))) ∘ₗ
          e_ds.toLinearMap :=
      LinearMap.ext fun z => e_ds.symm.injective (by
        simpa using LinearMap.congr_fun he_ds (e_ds z))
    change (e_ds.toLinearMap ∘ₗ (TensorProduct.congr (LinearEquiv.refl R M₁) e_orb).toLinearMap) ∘ₗ
      _ = _
    rw [comp_assoc, h1, ← comp_assoc, h2, comp_assoc]
    rfl
  have he : e.toLinearMap ∘ₗ (TensorProduct.map g₁ (b.permEnd σ) - 1) =
      N_sum ∘ₗ e.toLinearMap := by
    have hsub : N_sum =
        DirectSum.lmap (fun c => TensorProduct.map g₁ (regularShift R (orbitSize σ c))) - 1 :=
      DirectSum.linearMap_ext R fun c => LinearMap.ext fun z => by simp [N_sum]
    rw [hsub, comp_sub, sub_comp, he_map]
    simp [Module.End.one_eq_id]
  rw [isFreeNilpotent_iff_of_equiv e he, isFreeNilpotent_directSum_iff]
  have hfree : ∀ (d : ℕ) [NeZero d], d = q →
      IsFreeNilpotent (TensorProduct.map g₁ (regularShift R d) - 1) q := fun d _ hd => by
    subst hd
    exact isFreeNilpotent_tensorMap_regularShift_sub_one hchoose hg₁
  exact fun c => hfree (orbitSize σ c) (hper (Quotient.out c))

end MackeyTwist

section PurePowProj

variable {R M κ : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  {n : ℕ} (hn : n ≠ 0) (hchoose : ∀ k, 0 < k → k < n → (n.choose k : R) = 0)
  (b : Module.Basis κ R M)

/-- `R`-linear projection `Sym^n M →ₗ[R] frobTwist R M n` extracting pure `n`-th power monomials
in a basis `b` under `n ≠ 0` and vanishing middle binomials. -/
noncomputable def purePowProj :
    ↥(TauCeti.SymmetricAlgebra.homogeneousSubmodule R M n) →ₗ[R]
      TruncatedSymmetricAlgebra.frobTwist R M n := by
  classical
  exact (SymmetricAlgebra.monomialBasis R b n).constr R fun d =>
    if h : ∃ i, d.1 = Finsupp.single i n then
      TruncatedSymmetricAlgebra.powBasis R hn hchoose b h.choose
    else 0

theorem purePowProj_monomialBasis_single (i : κ)
    (hd : (Finsupp.single i n).degree = n := Finsupp.degree_single i n) :
    purePowProj hn hchoose b (SymmetricAlgebra.monomialBasis R b n ⟨Finsupp.single i n, hd⟩) =
      TruncatedSymmetricAlgebra.frobTwistPow R M n (b i) := by
  classical
  have hex : ∃ j, Finsupp.single i n = Finsupp.single j n := ⟨i, rfl⟩
  simp only [purePowProj, Basis.constr_basis, dite_eq_left hex,
    TruncatedSymmetricAlgebra.powBasis_apply]
  exact congrArg (TruncatedSymmetricAlgebra.frobTwistPow R M n ∘ b)
    (Finsupp.single_left_injective hn hex.choose_spec.symm)

theorem purePowProj_comp_subtype :
    purePowProj hn hchoose b ∘ₗ (TruncatedSymmetricAlgebra.frobTwist R M n).subtype =
      LinearMap.id :=
  (TruncatedSymmetricAlgebra.powBasis R hn hchoose b).ext fun i => by
    simp only [comp_apply, id_apply, TruncatedSymmetricAlgebra.powBasis_apply,
      Submodule.coe_subtype]
    have heq : (TruncatedSymmetricAlgebra.frobTwistPow R M n (b i)).1 =
        SymmetricAlgebra.monomialBasis R b n
          ⟨Finsupp.single i n, Finsupp.degree_single i n⟩ :=
      Subtype.ext (by
        rw [SymmetricAlgebra.coe_monomialBasis]
        dsimp only
        rw [Finsupp.prod_single_index (h := fun j e => (SymmetricAlgebra.ι R M (b j)) ^ e)
          (pow_zero _)]
        rfl)
    rw [heq, purePowProj_monomialBasis_single hn hchoose b i]

theorem purePowProj_intertwine_permEnd (σ : Equiv.Perm κ) :
    purePowProj hn hchoose b ∘ₗ SymmetricAlgebra.mapDeg R (b.permEnd σ) n =
      TruncatedSymmetricAlgebra.frobTwistMap R n (b.permEnd σ) ∘ₗ purePowProj hn hchoose b := by
  classical
  refine (SymmetricAlgebra.monomialBasis R b n).ext fun d => ?_
  simp only [comp_apply, SymmetricAlgebra.mapDeg_permEnd, Basis.permEnd_apply]
  by_cases h : ∃ i, d.1 = Finsupp.single i n
  · obtain ⟨i, hi⟩ := h
    have hd : d = ⟨Finsupp.single i n, Finsupp.degree_single i n⟩ := Subtype.ext hi
    subst hd
    have hmap : permFinsuppSubtype σ (fun d : κ →₀ ℕ => d.degree = n)
        (degree_invariant_mapDomain σ n) ⟨Finsupp.single i n, Finsupp.degree_single i n⟩ =
        ⟨Finsupp.single (σ i) n, Finsupp.degree_single (σ i) n⟩ :=
      Subtype.ext Finsupp.mapDomain_single
    rw [hmap, purePowProj_monomialBasis_single hn hchoose b (σ i),
      purePowProj_monomialBasis_single hn hchoose b i,
      TruncatedSymmetricAlgebra.frobTwistMap_pow, Basis.permEnd_apply]
  · have h' : ¬ ∃ j, (permFinsuppSubtype σ (fun d : κ →₀ ℕ => d.degree = n)
        (degree_invariant_mapDomain σ n) d).1 = Finsupp.single j n := fun ⟨j, hj⟩ =>
      h ⟨σ.symm j, by
        have h1 := congrArg (Finsupp.mapDomain σ.symm) hj
        dsimp only [permFinsuppSubtype, Equiv.coe_fn_mk] at h1
        rw [← Finsupp.mapDomain_comp] at h1
        simpa [Finsupp.mapDomain_single] using h1⟩
    simp [purePowProj, h, h']

end PurePowProj

end Module.End

namespace SymmetricAlgebra

/-- Degree-`m` functoriality of `funPushforward` on the standard monomial basis. -/
theorem mapDeg_funPushforward (R : Type*) [CommSemiring R] {α β : Type*} [Fintype α] [Finite β]
    [DecidableEq β] (φ : α → β) (m : ℕ) (d : {d : α →₀ ℕ // d.degree = m}) :
    mapDeg R (Module.End.funPushforward R φ) m (monomialBasis R (Pi.basisFun R α) m d) =
      monomialBasis R (Pi.basisFun R β) m ⟨Finsupp.mapDomain φ d.1, by
        change (Finsupp.mapDomain φ d.1).sum (fun _ v => v) = m
        rw [Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl)]
        exact d.2⟩ := by
  classical
  refine Subtype.ext ?_
  change map R (Module.End.funPushforward R φ) (monomialBasis R (Pi.basisFun R α) m d).1 = _
  rw [coe_monomialBasis, coe_monomialBasis, map_finsuppProd,
    Finsupp.prod_mapDomain_index (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
  exact Finsupp.prod_congr fun i _ => by
    simp [map_pow, map_apply_ι, Pi.basisFun_apply]

end SymmetricAlgebra
