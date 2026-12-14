/-
Copyright (c) 2026 Spin-Jordan Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ForMathlib.LinearAlgebra.CyclicModule.TwistedPerm
import ForMathlib.RepresentationTheory.PiTensorDistrib
import Mathlib.LinearAlgebra.PiTensorProduct.DirectSum

/-!
# Tensor Induction, Nilpotency Closure, and Prime-Power Bottom-Layer Splittings

Basis-free tensor induction `Module.End.tenOp n g` on `⨂[R] (_ : Fin n), M`:
* `[CommSemiring R]` power law, functoriality, tensor-product distributivity, and
  `IsNilpotent.groupTensor`.
* `[CommRing R]` exact binomial-vanishing power laws `tenOp_sub_one_pow_self` and
  `tenOp_sub_one_pow_mul`, plus unconditional `IsNilpotent.piTensorProduct_one_add_sub_one` and
  `IsNilpotent.tenOp_sub_one`.
* Unified twisted-permutation lifting `tenOp_twistedPerm_intertwine` over
  `PiTensorProduct.ofDirectSumEquiv`, yielding prime-power finite-product additivity
  `tenOp_piMap_bottomLayerEquiv`, binary additivity `tenOp_prodMap_bottomLayerEquiv`, and vanishing
  `tenOp_cyclicInd_subsingleton_bottomLayer` for all primes `p` (including `p = 2`) over arbitrary
  `[CommRing R]` with `(p : R) = 0`.
-/

open LinearMap
open scoped DirectSum TensorProduct

namespace Module.End

section TenOpSemiring

variable {R M M₁ M₂ : Type*} [CommSemiring R]
  [AddCommMonoid M] [Module R M] [AddCommMonoid M₁] [Module R M₁]
  [AddCommMonoid M₂] [Module R M₂]

/-- Basis-free tensor induction on `⨂[R] (_ : Fin n), M`, sending
`tprod R v ↦ tprod R (cyclicInd n g v)`. -/
noncomputable def tenOp (n : ℕ) (g : Module.End R M) :
    Module.End R (⨂[R] (_ : Fin n), M) :=
  (PiTensorProduct.reindex R (fun _ : Fin n => M) (finRotate n)).toLinearMap ∘ₗ
    PiTensorProduct.map (fun i : Fin n => if i.1 + 1 = n then g else LinearMap.id)

@[simp]
theorem tenOp_tprod (n : ℕ) (g : Module.End R M) (v : Fin n → M) :
    tenOp n g (PiTensorProduct.tprod R v) = PiTensorProduct.tprod R (cyclicInd n g v) := by
  simp only [tenOp, comp_apply, PiTensorProduct.map_tprod, LinearEquiv.coe_toLinearMap,
    PiTensorProduct.reindex_tprod]
  refine congrArg (PiTensorProduct.tprod R) (funext fun i => ?_)
  simp only [cyclicInd_apply, finRotate_symm_val_add_one_iff i]
  split_ifs <;> rfl

theorem tenOp_pow_tprod (n k : ℕ) (g : Module.End R M) (v : Fin n → M) :
    (tenOp n g ^ k) (PiTensorProduct.tprod R v) =
      PiTensorProduct.tprod R ((cyclicInd n g ^ k) v) := by
  induction k with
  | zero => simp [Module.End.one_eq_id]
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply, ih, tenOp_tprod, pow_succ', Module.End.mul_apply]

theorem tenOp_pow_self (n : ℕ) (g : Module.End R M) :
    tenOp n g ^ n = PiTensorProduct.map (fun _ : Fin n => g) :=
  PiTensorProduct.ext <| MultilinearMap.ext fun v => by
    simp [tenOp_pow_tprod, cyclicInd_pow_self]
    rfl

theorem piTensorMap_comp_tenOp (n : ℕ) {g₁ : Module.End R M₁} {g₂ : Module.End R M₂}
    {f : M₁ →ₗ[R] M₂} (hf : f ∘ₗ g₁ = g₂ ∘ₗ f) :
    PiTensorProduct.map (fun _ : Fin n => f) ∘ₗ tenOp n g₁ =
      tenOp n g₂ ∘ₗ PiTensorProduct.map (fun _ : Fin n => f) :=
  PiTensorProduct.ext <| MultilinearMap.ext fun v => by
    simp only [LinearMap.compMultilinearMap_apply, comp_apply, tenOp_tprod,
      PiTensorProduct.map_tprod]
    exact congrArg (PiTensorProduct.tprod R) (LinearMap.congr_fun (piMap_comp_cyclicInd n hf) v)

theorem tensorDistrib_comp_tenOp (n : ℕ) (g₁ : Module.End R M₁) (g₂ : Module.End R M₂) :
    (PiTensorProduct.tensorDistrib R (fun _ : Fin n => M₁) (fun _ : Fin n => M₂)).toLinearMap ∘ₗ
        tenOp n (TensorProduct.map g₁ g₂) =
      TensorProduct.map (tenOp n g₁) (tenOp n g₂) ∘ₗ
        (PiTensorProduct.tensorDistrib R (fun _ : Fin n => M₁)
          (fun _ : Fin n => M₂)).toLinearMap :=
  PiTensorProduct.tensorDistrib_ext R fun x y => by
    simp only [comp_apply, LinearEquiv.coe_toLinearMap, tenOp_tprod,
      PiTensorProduct.tensorDistrib_tprod, TensorProduct.map_tmul]
    rw [show cyclicInd n (TensorProduct.map g₁ g₂) (fun i => x i ⊗ₜ[R] y i) =
        fun i => cyclicInd n g₁ x i ⊗ₜ[R] cyclicInd n g₂ y i from funext fun i => by
          rw [cyclicInd_apply, cyclicInd_apply, cyclicInd_apply]
          split_ifs <;> rfl,
      PiTensorProduct.tensorDistrib_tprod]

/-- Nilpotency closure of `groupTensor` over arbitrary `[CommSemiring R]`. -/
theorem _root_.IsNilpotent.groupTensor {A : Module.End R M₁} {B : Module.End R M₂}
    (hA : IsNilpotent A) (hB : IsNilpotent B) : IsNilpotent (groupTensor A B) := by
  have hcomm : Commute (lieTensor A B) (TensorProduct.map A B) :=
    TensorProduct.ext' fun _ _ => by
      simp [lieTensor, map_add]
  have hmap : IsNilpotent (TensorProduct.map A B) := by
    obtain ⟨m, hm⟩ := hA
    exact ⟨m, by
      rw [tensorMap_pow, hm]
      exact TensorProduct.ext' fun _ _ => by simp⟩
  exact hcomm.isNilpotent_add (IsNilpotent.lieTensor hA hB) hmap

end TenOpSemiring

section TenOpTwistedLift

variable {R ι : Type*} [CommSemiring R] {F : ι → Type*}
  [∀ i, AddCommMonoid (F i)] [∀ i, Module R (F i)]

/-- Twisted cyclic permutation of `Fin n → ι` induced by `σ₀ : Equiv.Perm ι`:
`(tenPerm n σ₀ s) 0 = σ₀ (s (n - 1))` and `(tenPerm n σ₀ s) (j + 1) = s j`. -/
def tenPerm (n : ℕ) (σ₀ : Equiv.Perm ι) : Equiv.Perm (Fin n → ι) where
  toFun := cyclicShiftFun n σ₀
  invFun s j :=
    if (finRotate n j).1 = 0 then σ₀⁻¹ (s (finRotate n j)) else s (finRotate n j)
  left_inv _ := funext fun _ => by
    dsimp only [cyclicShiftFun]
    split_ifs <;> simp only [Equiv.Perm.inv_def, Equiv.symm_apply_apply]
  right_inv _ := funext fun _ => by
    dsimp only [cyclicShiftFun]
    simp only [Equiv.apply_symm_apply]
    split_ifs <;> simp only [Equiv.Perm.inv_def, Equiv.apply_symm_apply]

theorem tenPerm_pow_apply (n : ℕ) (σ₀ : Equiv.Perm ι) {k : ℕ} (hk : k ≤ n)
    (s : Fin n → ι) (j : Fin n) :
    ((tenPerm n σ₀ ^ k) s) j =
      if h : k ≤ j.1 then s ⟨j.1 - k, by omega⟩
      else σ₀ (s ⟨j.1 + n - k, by omega⟩) := by
  rw [Equiv.Perm.coe_pow]
  exact cyclicShiftFun_iterate_apply hk σ₀ s j

theorem tenPerm_pow_self (n : ℕ) (σ₀ : Equiv.Perm ι) (s : Fin n → ι) (j : Fin n) :
    ((tenPerm n σ₀ ^ n) s) j = σ₀ (s j) := by
  rw [tenPerm_pow_apply n σ₀ le_rfl, dite_eq_right (not_le.mpr j.2)]
  exact congrArg σ₀ (congrArg s (Fin.ext (by dsimp; omega)))

theorem tenPerm_pow_mul (n : ℕ) (σ₀ : Equiv.Perm ι) (m : ℕ) (s : Fin n → ι) (j : Fin n) :
    ((tenPerm n σ₀ ^ (n * m)) s) j = (σ₀ ^ m) (s j) := by
  induction m generalizing s with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ, pow_add, Equiv.Perm.mul_apply, ih, tenPerm_pow_self, pow_succ,
      Equiv.Perm.mul_apply]

/-- Fiberwise linear map on `⨂[R] j : Fin n, F (s j)` lifted from `(σ₀, φ₀)`. -/
noncomputable def tenFiberMap (n : ℕ) (σ₀ : Equiv.Perm ι) (φ₀ : ∀ i : ι, F i →ₗ[R] F (σ₀ i))
    (s : Fin n → ι) :
    (⨂[R] j : Fin n, F (s j)) →ₗ[R] ⨂[R] j : Fin n, F (tenPerm n σ₀ s j) :=
  let G (j : Fin n) : Type _ := F (if j.1 + 1 = n then σ₀ (s j) else s j)
  have hEq (j : Fin n) :
      (if ((finRotate n).symm j).1 + 1 = n then σ₀ (s ((finRotate n).symm j))
        else s ((finRotate n).symm j)) = tenPerm n σ₀ s j := by
    change _ = if j.1 = 0 then σ₀ (s ((finRotate n).symm j)) else s ((finRotate n).symm j)
    simp only [finRotate_symm_val_add_one_iff j]
  (PiTensorProduct.congr fun j => castLinearEquiv (R := R) (G := F) (hEq j)).toLinearMap ∘ₗ
    (PiTensorProduct.reindex R G (finRotate n)).toLinearMap ∘ₗ
    PiTensorProduct.map (fun j : Fin n =>
      if h : j.1 + 1 = n then
        (castLinearEquiv (R := R) (G := F) (by simp [h])).toLinearMap ∘ₗ φ₀ (s j)
      else
        (castLinearEquiv (R := R) (G := F) (by simp [h])).toLinearMap)

theorem tenFiberMap_tprod (n : ℕ) (σ₀ : Equiv.Perm ι) (φ₀ : ∀ i : ι, F i →ₗ[R] F (σ₀ i))
    (s : Fin n → ι) (x : ∀ j : Fin n, F (s j)) :
    tenFiberMap (R := R) n σ₀ φ₀ s (PiTensorProduct.tprod R x) =
      PiTensorProduct.tprod R fun j : Fin n =>
        if h : j.1 = 0 then
          castLinearEquiv (R := R) (G := F) (by change _ = if j.1 = 0 then _ else _; simp [h])
            (φ₀ (s ((finRotate n).symm j)) (x ((finRotate n).symm j)))
        else
          castLinearEquiv (R := R) (G := F) (by change _ = if j.1 = 0 then _ else _; simp [h])
            (x ((finRotate n).symm j)) := by
  simp only [tenFiberMap, comp_apply, PiTensorProduct.map_tprod, LinearEquiv.coe_toLinearMap,
    PiTensorProduct.reindex_tprod, PiTensorProduct.congr_tprod]
  refine congrArg (PiTensorProduct.tprod R) (funext fun j => ?_)
  by_cases h1 : ((finRotate n).symm j).1 + 1 = n
  · simp only [h1, (finRotate_symm_val_add_one_iff j).mp h1, ↓reduceDIte, comp_apply,
      LinearEquiv.coe_toLinearMap]
    rw [← LinearEquiv.trans_apply, castLinearEquiv_trans]
  · simp only [h1, mt (finRotate_symm_val_add_one_iff j).mpr h1, ↓reduceDIte,
      LinearEquiv.coe_toLinearMap]
    rw [← LinearEquiv.trans_apply, castLinearEquiv_trans]

theorem tenFiberMap_bijective (n : ℕ) (σ₀ : Equiv.Perm ι) (φ₀ : ∀ i : ι, F i →ₗ[R] F (σ₀ i))
    (hbij : ∀ i, Function.Bijective (φ₀ i)) (s : Fin n → ι) :
    Function.Bijective (tenFiberMap (R := R) n σ₀ φ₀ s) :=
  (PiTensorProduct.congr _).bijective.comp <|
    (PiTensorProduct.reindex _ _ _).bijective.comp <|
      PiTensorProduct.map_bijective fun j => by
        split_ifs with h
        · exact (castLinearEquiv (R := R) (G := F) (by simp [h])).bijective.comp (hbij (s j))
        · exact (castLinearEquiv (R := R) (G := F) (by simp [h])).bijective

/-- Equivalence splitting `⨂[R] (_ : Fin n), ∀ i : ι, F i` into
`⨁ s : Fin n → ι, ⨂[R] j : Fin n, F (s j)`. -/
noncomputable def tenDirectSumEquiv [Fintype ι] [DecidableEq ι] (n : ℕ) :
    (⨂[R] (_ : Fin n), ∀ i : ι, F i) ≃ₗ[R]
      ⨁ s : Fin n → ι, ⨂[R] j : Fin n, F (s j) :=
  (PiTensorProduct.congr fun _ : Fin n =>
    (DirectSum.linearEquivFunOnFintype R ι F).symm).trans PiTensorProduct.ofDirectSumEquiv

/-- Unified twisted-permutation lifting for `tenOp`: any `T : Module.End R (∀ i, F i)` acting on
single coordinates by `T (Pi.single i v) = Pi.single (σ₀ i) (φ₀ i v)` lifts under
`tenDirectSumEquiv` to `twistedPerm (tenPerm n σ₀) (tenFiberMap n σ₀ φ₀)`. -/
theorem tenOp_twistedPerm_intertwine [Fintype ι] [DecidableEq ι] (n : ℕ)
    (σ₀ : Equiv.Perm ι) (φ₀ : ∀ i : ι, F i →ₗ[R] F (σ₀ i))
    {T : Module.End R (∀ i : ι, F i)}
    (hT : ∀ i v, T (Pi.single i v) = Pi.single (σ₀ i) (φ₀ i v)) :
    (tenDirectSumEquiv (R := R) (F := F) n).toLinearMap ∘ₗ tenOp n T =
      twistedPerm (tenPerm n σ₀) (tenFiberMap n σ₀ φ₀) ∘ₗ
        (tenDirectSumEquiv (R := R) (F := F) n).toLinearMap := by
  classical
  suffices hsymm :
      (tenDirectSumEquiv (R := R) (F := F) n).symm.toLinearMap ∘ₗ
          twistedPerm (tenPerm n σ₀) (tenFiberMap n σ₀ φ₀) =
        tenOp n T ∘ₗ (tenDirectSumEquiv (R := R) (F := F) n).symm.toLinearMap from
    symm_comp_eq_comp_symm hsymm
  have hsymm_lof : ∀ (s : Fin n → ι) (x : ∀ j : Fin n, F (s j)),
      (tenDirectSumEquiv (R := R) (F := F) n).symm
          (DirectSum.lof R _ _ s (PiTensorProduct.tprod R x)) =
        PiTensorProduct.tprod R fun j : Fin n => Pi.single (s j) (x j) := fun s x => by
    apply (PiTensorProduct.congr fun _ : Fin n =>
      (DirectSum.linearEquivFunOnFintype R ι F).symm).injective
    simp only [tenDirectSumEquiv, LinearEquiv.trans_symm, LinearEquiv.trans_apply,
      LinearEquiv.apply_symm_apply, PiTensorProduct.ofDirectSumEquiv_symm_lof_tprod,
      PiTensorProduct.congr_tprod]
    exact congrArg (PiTensorProduct.tprod R) (funext fun j =>
      (DirectSum.linearEquivFunOnFintype R ι F).injective <| funext fun i => by
        simp only [LinearEquiv.apply_symm_apply]
        change DirectSum.of F (s j) (x j) i = Pi.single (s j) (x j) i
        by_cases hi : i = s j
        · subst hi; simp [DirectSum.of_eq_same]
        · rw [DirectSum.of_eq_of_ne (β := F) (s j) i (x j) hi, Pi.single_eq_of_ne hi])
  refine DirectSum.linearMap_ext R fun s => PiTensorProduct.ext <| MultilinearMap.ext fun x => ?_
  simp only [LinearMap.compMultilinearMap_apply, comp_apply, LinearEquiv.coe_toLinearMap,
    twistedPerm_lof, tenFiberMap_tprod, hsymm_lof, tenOp_tprod]
  refine congrArg (PiTensorProduct.tprod R) (funext fun j => ?_)
  have hsingle_cast : ∀ {a b : ι} (h : a = b) (v : F a),
      Pi.single b (castLinearEquiv (R := R) (G := F) h v) = Pi.single a v := by
    rintro a _ rfl v
    rfl
  rw [cyclicInd_apply]
  split_ifs
  · rw [hsingle_cast, hT]
  · rw [hsingle_cast]

theorem castLinearEquiv_tprod {κ : Type*} {s t : κ → ι} (h : s = t) (y : ∀ j, F (s j)) :
    castLinearEquiv (R := R) (G := fun u : κ → ι => ⨂[R] j, F (u j)) h
        (PiTensorProduct.tprod R y) =
      PiTensorProduct.tprod R fun j => castLinearEquiv (R := R) (G := F) (congrFun h j) (y j) := by
  cases h
  rfl

end TenOpTwistedLift

section TenOpRing

universe u v

variable {R M M₁ M₂ : Type*} [CommRing R]
  [AddCommGroup M] [Module R M] [AddCommGroup M₁] [Module R M₁]
  [AddCommGroup M₂] [Module R M₂]

theorem tenOp_sub_one_pow_self {n : ℕ} (hn : 1 ≤ n)
    (hchoose : ∀ k, 0 < k → k < n → (n.choose k : R) = 0) (g : Module.End R M) :
    (tenOp n g - 1) ^ n = PiTensorProduct.map (fun _ : Fin n => g) - 1 := by
  rw [sub_one_pow_eq_pow_sub_one_of_choose_eq_zero (tenOp n g) hn
      (fun k h1 h2 => natCast_end_eq_zero_of_natCast_eq_zero (hchoose k h1 h2)),
    tenOp_pow_self]

section BinomialMul

variable {n q : ℕ} (hn : 1 ≤ n) (hchoose_n : ∀ k, 0 < k → k < n → (n.choose k : R) = 0)
  (hq : 1 ≤ q) (hchoose_q : ∀ k, 0 < k → k < q → (q.choose k : R) = 0)
include hn hchoose_n hq hchoose_q

/-- Exact binomial-vanishing power formula for `tenOp n g - 1` when both `n` and `q` have vanishing
middle binomial coefficients in `R`. -/
theorem tenOp_sub_one_pow_mul (g : Module.End R M) :
    (tenOp n g - 1) ^ (n * q) = PiTensorProduct.map (fun _ : Fin n => g ^ q) - 1 := by
  rw [pow_mul, tenOp_sub_one_pow_self hn hchoose_n,
    sub_one_pow_eq_pow_sub_one_of_choose_eq_zero _ hq
      (fun k h1 h2 => natCast_end_eq_zero_of_natCast_eq_zero (hchoose_q k h1 h2)),
    ← PiTensorProduct.map_pow]
  rfl

theorem tenOp_sub_one_pow_mul_eq_zero {g : Module.End R M} (hg : (g - 1) ^ q = 0) :
    (tenOp n g - 1) ^ (n * q) = 0 := by
  have hgq : g ^ q = 1 := sub_eq_zero.mp <| by
    rw [← sub_one_pow_eq_pow_sub_one_of_choose_eq_zero g hq
      (fun k h1 h2 => natCast_end_eq_zero_of_natCast_eq_zero (hchoose_q k h1 h2)), hg]
  rw [tenOp_sub_one_pow_mul hn hchoose_n hq hchoose_q, hgq]
  exact sub_eq_zero.mpr <| PiTensorProduct.ext <| MultilinearMap.ext fun _ => by simp

end BinomialMul

theorem _root_.IsNilpotent.piTensorProduct_one_add_sub_one {ι : Type u} [Finite ι]
    {F : ι → Type v} [∀ i, AddCommGroup (F i)] [∀ i, Module R (F i)]
    {D : ∀ i, Module.End R (F i)} (hD : ∀ i, IsNilpotent (D i)) :
    IsNilpotent (PiTensorProduct.map (fun i => 1 + D i) - 1) := by
  have : Fintype ι := Fintype.ofFinite ι
  refine Fintype.induction_empty_option
    (P := fun (α : Type u) (_ : Fintype α) =>
      ∀ (F : α → Type v) [∀ i, AddCommGroup (F i)] [∀ i, Module R (F i)]
        (D : ∀ i, Module.End R (F i)), (∀ i, IsNilpotent (D i)) →
        IsNilpotent (PiTensorProduct.map (fun i => 1 + D i) - 1)) ?_ ?_ ?_ ι F D hD
  · intro α β _ e ih F _ _ D hD
    refine (isNilpotent_iff_of_equiv (PiTensorProduct.reindex R F e.symm)
      (intertwine_sub_one_iff.mpr <| PiTensorProduct.ext <|
        MultilinearMap.ext fun x => by simp)).mpr
      (ih _ _ (fun a => hD (e a)))
  · intro F _ _ D _
    refine ⟨1, ?_⟩
    rw [pow_one]
    exact sub_eq_zero.mpr <| PiTensorProduct.ext <| MultilinearMap.ext fun x => by
      simp only [LinearMap.compMultilinearMap_apply, PiTensorProduct.map_tprod,
        Module.End.one_apply]
      exact congrArg (PiTensorProduct.tprod R) (funext fun i => PEmpty.elim i)
  · intro α _ ih F _ _ D hD
    let A := PiTensorProduct.map (fun i : α => 1 + D (some i)) - 1
    refine (isNilpotent_iff_of_equiv (PiTensorProduct.optionEquiv R F) ?_).mpr
      (IsNilpotent.groupTensor (ih _ _ fun i => hD (some i)) (hD none))
    rw [show groupTensor A (D none) = TensorProduct.map (1 + A) (1 + D none) - 1 from
        eq_sub_of_add_eq' (one_add_groupTensor A (D none)),
      show 1 + A = PiTensorProduct.map (fun i : α => 1 + D (some i)) from add_sub_cancel 1 _]
    exact intertwine_sub_one_iff.mpr (PiTensorProduct.optionEquiv_map R F fun o => 1 + D o)

theorem _root_.IsNilpotent.tenOp_sub_one {n : ℕ} (hn : 1 ≤ n)
    (hchoose : ∀ k, 0 < k → k < n → (n.choose k : R) = 0)
    {g : Module.End R M} (hg : IsNilpotent (g - 1)) :
    IsNilpotent (tenOp n g - 1) := by
  have h1 : PiTensorProduct.map (fun _ : Fin n => 1 + (g - 1)) - 1 = (tenOp n g - 1) ^ n := by
    rw [tenOp_sub_one_pow_self hn hchoose]
    simp [add_sub_cancel]
  obtain ⟨m, hm⟩ := h1 ▸ IsNilpotent.piTensorProduct_one_add_sub_one (fun _ : Fin n => hg)
  exact ⟨n * m, by rwa [pow_mul]⟩

/-- Fixed points of `tenPerm n 1` on `Fin n → ι` are constant functions `fun _ => i` (`0 < n`). -/
def tenPermOneFixEquiv {ι : Type*} {n : ℕ} (hn : 0 < n) :
    ι ≃ { s : Fin n → ι // tenPerm n (1 : Equiv.Perm ι) s = s } where
  toFun i := ⟨fun _ => i, funext fun j => by
    change (if j.1 = 0 then i else i) = i
    split_ifs <;> rfl⟩
  invFun s := s.1 ⟨0, hn⟩
  left_inv _ := rfl
  right_inv s := Subtype.ext <| (eq_const_of_comp_finRotate_symm hn fun j => by
    have h := congrFun s.2 j
    change (if j.1 = 0 then s.1 ((finRotate n).symm j)
      else s.1 ((finRotate n).symm j)) = s.1 j at h
    split_ifs at h <;> exact h).symm

/-- Ring-level prime-power finite-product additivity of `tenOp (p ^ r)` on `BottomLayer _ k`
for `¬ p ∣ (k + 1)` over arbitrary `[CommRing R]` with `(p : R) = 0`. -/
noncomputable def tenOp_piMap_bottomLayerEquiv {p r : ℕ} (hp : p.Prime) (hp0 : (p : R) = 0)
    {ι : Type*} [Fintype ι] {F : ι → Type*} [∀ i, AddCommGroup (F i)] [∀ i, Module R (F i)]
    (g : ∀ i, Module.End R (F i)) (hg : ∀ i, IsUnit (g i))
    {k : ℕ} (hk : ¬ p ∣ (k + 1)) :
    BottomLayer (tenOp (p ^ r) (LinearMap.piMap g) - 1) k ≃ₗ[R]
      ∀ i : ι, BottomLayer (tenOp (p ^ r) (g i) - 1) k := by
  classical
  have hpos : 0 < p ^ r := Nat.pow_pos hp.pos
  have hint : (tenDirectSumEquiv (R := R) (F := F) (p ^ r)).toLinearMap ∘ₗ
        (tenOp (p ^ r) (LinearMap.piMap g) - 1) =
      (twistedPerm (tenPerm (p ^ r) (1 : Equiv.Perm ι)) (tenFiberMap (p ^ r) 1 g) - 1) ∘ₗ
        (tenDirectSumEquiv (R := R) (F := F) (p ^ r)).toLinearMap :=
    intertwine_sub_one_iff.mpr <| tenOp_twistedPerm_intertwine _ 1 g fun i v => funext fun j => by
      by_cases hji : j = i
      · subst hji; simp; rfl
      · simp [hji]
  have hpow : ∀ s, (tenPerm (p ^ r) (1 : Equiv.Perm ι) ^ (p ^ r)) s = s := fun s =>
    funext fun j => by simp [tenPerm_pow_self]
  let eFix := tenPermOneFixEquiv (ι := ι) hpos
  have hfib : ∀ i : ι,
      BottomLayer (tenOp (p ^ r) (g i) - 1) k ≃ₗ[R]
        BottomLayer (castEnd (R := R) (G := fun t : Fin (p ^ r) → ι => ⨂[R] j, F (t j))
          (eFix i).2 (tenFiberMap (R := R) (p ^ r) 1 g (eFix i).1) - 1) k :=
    fun i => BottomLayer.equiv (LinearEquiv.refl R _) (intertwine_sub_one_iff.mpr <|
      PiTensorProduct.ext <| MultilinearMap.ext fun x => by
        simp only [LinearMap.compMultilinearMap_apply, comp_apply, LinearEquiv.coe_toLinearMap,
          LinearEquiv.refl_toLinearMap, LinearMap.id_apply, castEnd, tenOp_tprod, eFix,
          tenPermOneFixEquiv, Equiv.coe_fn_mk]
        rw [tenFiberMap_tprod (σ₀ := (1 : Equiv.Perm ι)) (φ₀ := g)]
        refine (congrArg (PiTensorProduct.tprod R) (funext fun j => by
          rw [cyclicInd_apply]
          split_ifs <;> exact (castLinearEquiv_comp_self (R := R) (G := F) _ _ _).symm)).trans
          (castLinearEquiv_tprod (R := R) (F := F) (eFix i).2 _).symm) k
  exact ((BottomLayer.equiv (tenDirectSumEquiv (R := R) (F := F) (p ^ r)) hint k).trans
      (twistedPerm_sub_one_bottomLayerEquiv (tenPerm (p ^ r) 1) (tenFiberMap (p ^ r) 1 g)
        (IsRegularPeriodic.of_pow_prime_pow hp hp0 fun s => ⟨r, hpow s⟩)
        (fun s _ => tenFiberMap_bijective (p ^ r) 1 g (fun i => bijective_of_isUnit (hg i)) s)
        (fun s hne => not_minimalPeriod_dvd_of_pow_prime_pow hp (hpow s) hne hk))).trans
    ((DirectSum.equivCongr eFix hfib).symm.trans (DirectSum.linearEquivFunOnFintype R ι _))

/-- Transport `BottomLayer (tenOp n g₁ - 1) k` across an intertwining linear equivalence. -/
noncomputable def tenOp_sub_one_bottomLayerEquiv_of_equiv {n : ℕ} {g₁ : Module.End R M₁}
    {g₂ : Module.End R M₂} (e : M₁ ≃ₗ[R] M₂) (he : e.toLinearMap ∘ₗ g₁ = g₂ ∘ₗ e.toLinearMap)
    (k : ℕ) : BottomLayer (tenOp n g₁ - 1) k ≃ₗ[R] BottomLayer (tenOp n g₂ - 1) k :=
  BottomLayer.equiv (PiTensorProduct.congr fun _ : Fin n => e) (intertwine_sub_one_iff.mpr <| by
    have hmap : (PiTensorProduct.congr fun _ : Fin n => e).toLinearMap =
        PiTensorProduct.map (fun _ : Fin n => e.toLinearMap) :=
      PiTensorProduct.ext <| MultilinearMap.ext fun _ => rfl
    rw [hmap, piTensorMap_comp_tenOp n he]) k

/-- Binary direct-sum specialization of `tenOp_piMap_bottomLayerEquiv` for prime powers `p ^ r`. -/
noncomputable def tenOp_prodMap_bottomLayerEquiv {M₁ : Type u} {M₂ : Type v}
    [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂] {p r : ℕ} (hp : p.Prime)
    (hp0 : (p : R) = 0) {g₁ : Module.End R M₁} {g₂ : Module.End R M₂} (hg₁ : IsUnit g₁)
    (hg₂ : IsUnit g₂) {k : ℕ} (hk : ¬ p ∣ (k + 1)) :
    BottomLayer (tenOp (p ^ r) (g₁.prodMap g₂) - 1) k ≃ₗ[R]
      BottomLayer (tenOp (p ^ r) g₁ - 1) k × BottomLayer (tenOp (p ^ r) g₂ - 1) k := by
  let F : Bool → Type (max u v) := fun | false => ULift.{v} M₁ | true => ULift.{u} M₂
  letI : ∀ b : Bool, AddCommGroup (F b) := fun | false => inferInstance | true => inferInstance
  letI : ∀ b : Bool, Module R (F b) := fun | false => inferInstance | true => inferInstance
  let eB : (M₁ × M₂) ≃ₗ[R] ∀ b : Bool, F b :=
    { toFun := fun p b => match b with | false => ⟨p.1⟩ | true => ⟨p.2⟩
      invFun := fun f => ((f false).down, (f true).down)
      map_add' := fun _ _ => funext fun b => by cases b <;> rfl
      map_smul' := fun _ _ => funext fun b => by cases b <;> rfl
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun f => funext fun b => by cases b <;> rfl }
  let u₁ : Module.End R (ULift.{v} M₁) :=
    ULift.moduleEquiv.symm.toLinearMap ∘ₗ g₁ ∘ₗ ULift.moduleEquiv.toLinearMap
  let u₂ : Module.End R (ULift.{u} M₂) :=
    ULift.moduleEquiv.symm.toLinearMap ∘ₗ g₂ ∘ₗ ULift.moduleEquiv.toLinearMap
  let g : ∀ b : Bool, Module.End R (F b) := fun b => match b with | false => u₁ | true => u₂
  let h1 := tenOp_sub_one_bottomLayerEquiv_of_equiv (n := p ^ r) (g₁ := u₁) (g₂ := g₁)
    (ULift.moduleEquiv (R := R)) (LinearMap.ext fun _ => rfl) k
  let h2 := tenOp_sub_one_bottomLayerEquiv_of_equiv (n := p ^ r) (g₁ := u₂) (g₂ := g₂)
    (ULift.moduleEquiv (R := R)) (LinearMap.ext fun _ => rfl) k
  exact ((tenOp_sub_one_bottomLayerEquiv_of_equiv (n := p ^ r) eB
      (LinearMap.ext fun ⟨_, _⟩ => funext fun b => by cases b <;> rfl) k).trans
    (tenOp_piMap_bottomLayerEquiv hp hp0 (F := F) g
      (fun b => match b with | false => isUnit_conj _ hg₁ | true => isUnit_conj _ hg₂) hk)).trans
    { toFun := fun f => (h1 (f false), h2 (f true))
      invFun := fun p b => match b with | false => h1.symm p.1 | true => h2.symm p.2
      map_add' := fun _ _ => Prod.ext (by simp) (by simp)
      map_smul' := fun _ _ => Prod.ext (by simp) (by simp)
      left_inv := fun f => funext fun b => by cases b <;> simp
      right_inv := fun ⟨_, _⟩ => Prod.ext (h1.apply_symm_apply _) (h2.apply_symm_apply _) }

/-- Ring-level prime-power vanishing of `tenOp (p ^ r) (cyclicInd (p ^ s) g) - 1` on
`BottomLayer _ k` for `1 ≤ s` and `¬ p ∣ (k + 1)` over arbitrary `[CommRing R]` with `(p : R) = 0`.
(Requires `1 ≤ s`: false at `s = 0`.) -/
theorem tenOp_cyclicInd_subsingleton_bottomLayer {p r s : ℕ} (hp : p.Prime) (hp0 : (p : R) = 0)
    (hs : 1 ≤ s) {g : Module.End R M} (hg : IsUnit g) {k : ℕ} (hk : ¬ p ∣ (k + 1)) :
    Subsingleton (BottomLayer (tenOp (p ^ r) (cyclicInd (p ^ s) g) - 1) k) := by
  classical
  have hps2 : 2 ≤ p ^ s := le_trans hp.two_le (Nat.le_self_pow (by omega) p)
  let φ₀ : ∀ j : Fin (p ^ s), M →ₗ[R] M := fun j => if j.1 + 1 = p ^ s then g else LinearMap.id
  have hT : ∀ j m, cyclicInd (p ^ s) g (Pi.single j m) =
      Pi.single (finRotate (p ^ s) j) (φ₀ j m) := fun j m => funext fun i => by
    rw [cyclicInd_apply, Pi.single_apply, Pi.single_apply]
    by_cases hi : i = finRotate (p ^ s) j
    · subst hi
      rw [Equiv.symm_apply_apply]
      dsimp only [φ₀]
      simp only [↓reduceIte, ← finRotate_symm_val_add_one_iff (finRotate (p ^ s) j),
        Equiv.symm_apply_apply]
      split_ifs <;> rfl
    · have hne : (finRotate (p ^ s)).symm i ≠ j := fun h => hi ((Equiv.symm_apply_eq _).mp h)
      simp only [hne, hi, ↓reduceIte, map_zero, ite_self]
  let σ := tenPerm (p ^ r) (finRotate (p ^ s))
  let φ := tenFiberMap (R := R) (F := fun _ : Fin (p ^ s) => M) (p ^ r) (finRotate (p ^ s)) φ₀
  have hint : (tenDirectSumEquiv (R := R) (F := fun _ : Fin (p ^ s) => M) (p ^ r)).toLinearMap ∘ₗ
        (tenOp (p ^ r) (cyclicInd (p ^ s) g) - 1) =
      (twistedPerm σ φ - 1) ∘ₗ
        (tenDirectSumEquiv (R := R) (F := fun _ : Fin (p ^ s) => M) (p ^ r)).toLinearMap :=
    intertwine_sub_one_iff.mpr (tenOp_twistedPerm_intertwine (p ^ r) (finRotate (p ^ s)) φ₀ hT)
  have hpow : ∀ f, (σ ^ (p ^ (r + s))) f = f := fun f => funext fun j => by
    rw [pow_add, tenPerm_pow_mul, finRotate_pow_self, Equiv.Perm.one_apply]
  have hfree : ∀ f, σ f ≠ f := fun f hfix => by
    have hpr : (σ ^ (p ^ r)) f = f := by
      simpa [Equiv.Perm.coe_pow] using
        (Function.IsFixedPt.iterate (f := (σ : (Fin (p ^ r) → Fin (p ^ s)) → _)) hfix (p ^ r)).eq
    exact finRotate_ne_self hps2 (f ⟨0, Nat.pow_pos hp.pos⟩)
      ((tenPerm_pow_self (p ^ r) (finRotate (p ^ s)) f ⟨0, Nat.pow_pos hp.pos⟩).symm.trans
        (congrFun hpr ⟨0, Nat.pow_pos hp.pos⟩))
  exact (BottomLayer.equiv (tenDirectSumEquiv (R := R) (F := fun _ : Fin (p ^ s) => M) (p ^ r))
      hint k).toEquiv.subsingleton_congr.mpr
    (twistedPerm_sub_one_subsingleton_bottomLayer σ φ
      (IsRegularPeriodic.of_pow_prime_pow hp hp0 fun f => ⟨r + s, hpow f⟩) hfree
      (fun f => tenFiberMap_bijective (p ^ r) (finRotate (p ^ s)) φ₀
        (fun j => by
          dsimp only [φ₀]
          split_ifs
          · exact bijective_of_isUnit hg
          · exact Function.bijective_id) f)
      (fun f => not_minimalPeriod_dvd_of_pow_prime_pow hp (hpow f) (hfree f) hk))

end TenOpRing

end Module.End
