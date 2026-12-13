/-
Copyright (c) 2026 Spin-Jordan Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ForMathlib.LinearAlgebra.End.BottomLayer
import ForMathlib.RepresentationTheory.SL2.FrobTwist
import Mathlib.LinearAlgebra.TensorProduct.Pi

/-!
# Standard `Dist(SL₂)`-Modules, `IsotypicEquiv`, and Unipotent Bottom Layers

Constructs `StandardModule R a` (`L(a)`) over any `[Ring R]`, bundled `IsotypicEquiv R M V N`,
`StandardModule.tensor_single_ext`, and the unipotent bottom-layer characterization of
`V ⊗[R] StandardModule R a` via `Module.End.GradedLowering.StrictlyLowersGrade`.
-/

open scoped DirectSum TensorProduct

namespace DistSl2

/-- Standard highest-weight Weyl/simple `Dist(SL₂)`-module `L(a)` over any `[Ring R]`,
carried by `Fin (a + 1) → R` with basis `single R a k 1` of weight `a - 2k`. -/
def StandardModule (R : Type*) (a : ℕ) : Type _ := Fin (a + 1) → R

namespace StandardModule

section RingBase

variable (R : Type*) [Ring R] (a : ℕ)

instance : AddCommGroup (StandardModule R a) := inferInstanceAs (AddCommGroup (Fin (a + 1) → R))

instance : Module R (StandardModule R a) := inferInstanceAs (Module R (Fin (a + 1) → R))

/-- Underlying coordinate equivalence `StandardModule R a ≃ₗ[R] (Fin (a + 1) → R)`. -/
def equiv : StandardModule R a ≃ₗ[R] (Fin (a + 1) → R) := LinearEquiv.refl R (Fin (a + 1) → R)

/-- Standard `k`-th basis embedding `R →ₗ[R] StandardModule R a` (weight `a - 2k`). -/
def single (k : Fin (a + 1)) : R →ₗ[R] StandardModule R a :=
  (equiv R a).symm.toLinearMap ∘ₗ LinearMap.single R (fun _ : Fin (a + 1) => R) k

/-- Index-reversal involution `StandardModule R a ≃ₗ[R] StandardModule R a` swapping `E ↔ F`. -/
def revEquiv : StandardModule R a ≃ₗ[R] StandardModule R a :=
  (equiv R a).trans ((LinearEquiv.funCongrLeft R R Fin.revPerm).trans (equiv R a).symm)

theorem equiv_single (k : Fin (a + 1)) (c : R) : equiv R a (single R a k c) = Pi.single k c := rfl

theorem sum_single (x : StandardModule R a) :
    ∑ k : Fin (a + 1), single R a k (equiv R a x k) = x :=
  (equiv R a).injective (by simp [map_sum, equiv_single, Finset.univ_sum_single])

private theorem funCongrLeft_revPerm_single {W : Type*} [AddCommMonoid W] [Module R W]
    (k : Fin (a + 1)) (w : W) :
    LinearEquiv.funCongrLeft R W Fin.revPerm (Pi.single k w) = Pi.single k.rev w := by
  ext i
  change (Pi.single k w : Fin (a + 1) → W) i.rev = (Pi.single k.rev w : Fin (a + 1) → W) i
  simp only [Pi.single_apply, show (i.rev = k) ↔ (i = k.rev) from
    ⟨fun h => by rw [← Fin.rev_rev i, h], fun h => by rw [h, Fin.rev_rev]⟩]

theorem revEquiv_single (k : Fin (a + 1)) (c : R) :
    revEquiv R a (single R a k c) = single R a k.rev c :=
  (equiv R a).injective (funCongrLeft_revPerm_single R a k c)

private def stdFFun (r : ℕ) : Module.End R (Fin (a + 1) → R) where
  toFun x j := if h : r ≤ j.1 then j.1.choose r • x ⟨j.1 - r, by omega⟩ else 0
  map_add' x y := funext fun j => by by_cases h : r ≤ j.1 <;> simp [h, smul_add]
  map_smul' c x := funext fun j =>
    if h : r ≤ j.1 then (by simp only [h, ↓reduceDIte, Pi.smul_apply]; exact smul_comm _ _ _)
    else by simp [h]

private def stdEFun (r : ℕ) : Module.End R (Fin (a + 1) → R) :=
  (LinearEquiv.funCongrLeft R R Fin.revPerm).toLinearMap ∘ₗ stdFFun R a r ∘ₗ
    (LinearEquiv.funCongrLeft R R Fin.revPerm).symm.toLinearMap

private theorem stdEFun_apply (r : ℕ) (x : Fin (a + 1) → R) (j : Fin (a + 1)) :
    stdEFun R a r x j =
      if h : j.1 + r ≤ a then (a - j.1).choose r • x ⟨j.1 + r, by omega⟩ else 0 := by
  change stdFFun R a r (x ∘ Fin.rev) j.rev = _
  simp only [stdFFun, LinearMap.coe_mk, AddHom.coe_mk, Fin.val_rev, Function.comp_apply,
    Nat.succ_sub_succ]
  by_cases h : j.1 + r ≤ a
  · simp only [h, show r ≤ a - j.1 by omega, ↓reduceDIte]
    exact congrArg ((a - j.1).choose r • x ·) (Fin.ext (by simp only [Fin.val_rev]; omega))
  · simp only [h, show ¬ r ≤ a - j.1 by omega, ↓reduceDIte]

private theorem stdFFun_single_apply (r : ℕ) (k i : Fin (a + 1)) (c : R) :
    stdFFun R a r (Pi.single k c) i = if k.1 + r = i.1 then i.1.choose r • c else 0 := by
  simp only [stdFFun, LinearMap.coe_mk, AddHom.coe_mk, Pi.single_apply, Fin.ext_iff]
  split_ifs <;> first | rfl | omega | exact smul_zero _

private theorem stdEFun_single_apply (r : ℕ) (k i : Fin (a + 1)) (c : R) :
    stdEFun R a r (Pi.single k c) i = if i.1 + r = k.1 then (a - i.1).choose r • c else 0 := by
  change stdFFun R a r (LinearEquiv.funCongrLeft R R Fin.revPerm (Pi.single k c)) i.rev = _
  rw [funCongrLeft_revPerm_single, stdFFun_single_apply, Fin.val_rev, Fin.val_rev,
    Nat.succ_sub_succ, Nat.succ_sub_succ]
  exact if_congr (by omega) rfl rfl

private theorem stdFFun_mul (p q : ℕ) :
    stdFFun R a p * stdFFun R a q = ((p + q).choose p) • stdFFun R a (p + q) :=
  LinearMap.ext fun x => funext fun j => by
    change stdFFun R a p (stdFFun R a q x) j = _
    simp only [stdFFun, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, Pi.smul_apply]
    by_cases h : p + q ≤ j.1
    · simp only [h, show p ≤ j.1 by omega, show q ≤ j.1 - p by omega, ↓reduceDIte, smul_smul]
      rw [mul_comm ((p + q).choose p), show j.1.choose (p + q) * (p + q).choose p =
        j.1.choose p * (j.1 - p).choose q from by
        simpa [Nat.add_sub_cancel_left] using Nat.choose_mul (n := j.1) (Nat.le_add_right p q)]
      exact congrArg (fun idx => _ • x idx) (Fin.ext (Nat.sub_sub j.1 p q))
    · by_cases h1 : p ≤ j.1
      · simp [h, h1, show ¬ q ≤ j.1 - p by omega]
      · simp [h, h1]

private theorem stdEFun_F_comm_single (p q : ℕ) (k : Fin (a + 1)) (c : R) :
    stdEFun R a p (stdFFun R a q (Pi.single k c)) =
      ∑ j ∈ Finset.range (min p q + 1),
        Ring.choose ((a : ℤ) - 2 * (k.1 : ℤ) + (p : ℤ) - (q : ℤ)) j •
          stdFFun R a (q - j) (stdEFun R a (p - j) (Pi.single k c)) := by
  ext i
  rw [Finset.sum_apply]
  by_cases hik : i.1 + p = k.1 + q
  · have hL : stdEFun R a p (stdFFun R a q (Pi.single k c)) i =
        ((a - i.1).choose p * (i.1 + p).choose q) • c := by
      rw [stdEFun_apply]
      split_ifs
      · simp [stdFFun_single_apply, ← hik, mul_assoc]
      · rw [Nat.choose_eq_zero_of_lt (by omega : a - i.1 < p), zero_mul, zero_smul]
    have hR (j : ℕ) (hjm : j ≤ min p q) :
        stdFFun R a (q - j) (stdEFun R a (p - j) (Pi.single k c)) i =
          (i.1.choose (q - j) * (a - i.1 + q - j).choose (p - j)) • c := by
      change (if h1 : q - j ≤ i.1 then _ else 0) = _
      split_ifs
      · simp [stdEFun_single_apply, show i.1 - (q - j) + (p - j) = k.1 by omega,
          show a - (i.1 - (q - j)) = a - i.1 + q - j by omega, mul_assoc]
      · rw [Nat.choose_eq_zero_of_lt (by omega : i.1 < q - j), zero_mul, zero_smul]
    have hcomm := Ring.choose_comm_int ((a - i.1 : ℕ) : ℤ) i.1 k.1 p q hik
    rw [Ring.choose_natCast] at hcomm
    rw [hL, ← natCast_zsmul, Nat.cast_mul, hcomm, Finset.sum_smul]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjm : j ≤ min p q := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [Pi.smul_apply, hR j hjm, ← natCast_zsmul, smul_smul,
      show (a : ℤ) - 2 * (k.1 : ℤ) + (p : ℤ) - (q : ℤ) = ((a - i.1 : ℕ) : ℤ) - (k.1 : ℤ) by omega,
      show ((a - i.1 : ℕ) : ℤ) + (q : ℤ) - (j : ℤ) = ((a - i.1 + q - j : ℕ) : ℤ) by omega,
      Ring.choose_natCast, Nat.cast_mul]
  · have hL : stdEFun R a p (stdFFun R a q (Pi.single k c)) i = 0 := by
      rw [stdEFun_apply]
      split_ifs <;> simp [stdFFun_single_apply, Ne.symm hik]
    rw [hL]
    refine (Finset.sum_eq_zero fun j hj => ?_).symm
    have hjm : j ≤ min p q := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [Pi.smul_apply]
    change Ring.choose _ j • (if h1 : q - j ≤ i.1 then _ else 0) = 0
    split_ifs
    · simp [stdEFun_single_apply, show i.1 - (q - j) + (p - j) ≠ k.1 by omega]
    · simp

private theorem isInternal_single :
    DirectSum.IsInternal (fun k : Fin (a + 1) =>
      LinearMap.range (LinearMap.single R (fun _ : Fin (a + 1) => R) k)) := by
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
  refine ⟨iSupIndep_def.mpr fun k => _root_.Submodule.disjoint_def.mpr fun x ⟨r, hr⟩ hx => ?_,
    eq_top_iff.mpr fun x _ => (Finset.univ_sum_single x).symm ▸
      _root_.Submodule.sum_mem _ fun k _ => _root_.Submodule.mem_iSup_of_mem k ⟨x k, rfl⟩⟩
  have hxk : x k = 0 := LinearMap.mem_ker.mp ((iSup₂_le fun j hj => by
    rintro _ ⟨s, rfl⟩
    simp [LinearMap.mem_ker, Pi.single_eq_of_ne (Ne.symm hj)] :
    (⨆ (j : Fin (a + 1)) (_ : j ≠ k), LinearMap.range (LinearMap.single R _ j)) ≤
      LinearMap.ker (LinearMap.proj (R := R) k)) hx)
  simp [← hr, show r = 0 by simpa [← hr] using hxk]

/-- Weight `μ` subspace of `StandardModule R a`. -/
def stdWeight (μ : ℤ) : _root_.Submodule R (StandardModule R a) :=
  ⨆ (k : Fin (a + 1)) (_ : (a : ℤ) - 2 * (k.1 : ℤ) = μ),
    (LinearMap.range (LinearMap.single R (fun _ : Fin (a + 1) => R) k)).map
      (equiv R a).symm.toLinearMap

private theorem stdOp_mapsTo {T : Module.End R (Fin (a + 1) → R)} {μ ν : ℤ}
    {v : StandardModule R a} (hv : v ∈ stdWeight R a μ)
    (hT : ∀ (k : Fin (a + 1)) (c : R), (a : ℤ) - 2 * (k.1 : ℤ) = μ →
      ∀ j : Fin (a + 1), (a : ℤ) - 2 * (j.1 : ℤ) ≠ ν → T (Pi.single k c) j = 0) :
    (equiv R a).symm (T (equiv R a v)) ∈ stdWeight R a ν :=
  iSup_eq_induction (fun x => (equiv R a).symm (T (equiv R a x)) ∈ stdWeight R a ν) hv (by simp)
    (fun _ _ hx hy => by simpa only [map_add] using add_mem hx hy) fun k hk _ => by
      rintro ⟨_, ⟨c, rfl⟩, rfl⟩
      simp only [LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply, LinearMap.single_apply]
      rw [← Finset.univ_sum_single (T (Pi.single k c)), map_sum]
      refine _root_.Submodule.sum_mem _ fun j _ => ?_
      by_cases h : (a : ℤ) - 2 * (j.1 : ℤ) = ν
      · exact _root_.Submodule.mem_iSup_of_mem j
          (_root_.Submodule.mem_iSup_of_mem h ⟨_, ⟨_, rfl⟩, rfl⟩)
      · rw [hT k c hk j h, Pi.single_zero, map_zero]
        exact zero_mem _

instance : DistSl2Module R (StandardModule R a) where
  weightSpace := stdWeight R a
  weightSpace_isInternal :=
    isInternal_extendByBot (f := fun k : Fin (a + 1) => (a : ℤ) - 2 * (k.1 : ℤ))
      (fun _ _ h => Fin.ext (by dsimp only at h; omega)) (equiv R a).symm (isInternal_single R a)
  E r := (equiv R a).symm.toLinearMap ∘ₗ stdEFun R a r ∘ₗ (equiv R a).toLinearMap
  F r := (equiv R a).symm.toLinearMap ∘ₗ stdFFun R a r ∘ₗ (equiv R a).toLinearMap
  E_zero := LinearMap.ext fun _ => (equiv R a).injective <| funext fun _ => by
    have h0 : stdFFun R a 0 = 1 := LinearMap.ext fun _ => funext fun _ => by simp [stdFFun]
    simp [stdEFun, h0]
  F_zero := LinearMap.ext fun _ => (equiv R a).injective <| funext fun _ => by simp [stdFFun]
  E_mul p q := LinearMap.ext fun x => (equiv R a).injective <| by
    have h := congrArg (LinearEquiv.funCongrLeft R R Fin.revPerm)
      (LinearMap.congr_fun (stdFFun_mul R a p q)
        ((LinearEquiv.funCongrLeft R R Fin.revPerm).symm (equiv R a x)))
    simpa only [stdEFun, Module.End.mul_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      LinearEquiv.apply_symm_apply, LinearEquiv.symm_apply_apply, LinearMap.smul_apply,
      map_nsmul] using h
  F_mul p q := LinearMap.ext fun x => (equiv R a).injective <| by
    simpa [Module.End.mul_apply] using LinearMap.congr_fun (stdFFun_mul R a p q) (equiv R a x)
  E_mapsTo r _ _ hv := stdOp_mapsTo R a (T := stdEFun R a r) hv fun k _ hk i hj => by
    simp only [stdEFun_single_apply, show i.1 + r ≠ k.1 by omega, ↓reduceIte]
  F_mapsTo r _ _ hv := stdOp_mapsTo R a (T := stdFFun R a r) hv fun k _ hk i hj => by
    simp only [stdFFun_single_apply, show k.1 + r ≠ i.1 by omega, ↓reduceIte]
  E_F_comm p q μ _ hv := iSup_eq_induction
    (fun x => (equiv R a).symm (stdEFun R a p (stdFFun R a q (equiv R a x))) =
      ∑ j ∈ Finset.range (min p q + 1), Ring.choose (μ + (p : ℤ) - (q : ℤ)) j •
        (equiv R a).symm (stdFFun R a (q - j) (stdEFun R a (p - j) (equiv R a x))))
    hv (by simp) (fun _ _ hx hy => by simp [map_add, hx, hy, Finset.sum_add_distrib])
    fun k hk _ => by
      rintro ⟨_, ⟨c, rfl⟩, rfl⟩
      subst hk
      apply (equiv R a).injective
      simpa [map_sum] using stdEFun_F_comm_single R a p q k c

theorem single_mem_weightSpace (k : Fin (a + 1)) (c : R) :
    single R a k c ∈ weightSpace R (StandardModule R a) ((a : ℤ) - 2 * (k.1 : ℤ)) :=
  _root_.Submodule.mem_iSup_of_mem k (_root_.Submodule.mem_iSup_of_mem rfl ⟨_, ⟨c, rfl⟩, rfl⟩)

theorem equiv_F_apply (r : ℕ) (x : StandardModule R a) (i : Fin (a + 1)) :
    equiv R a (F R r x) i =
      if h : r ≤ i.1 then i.1.choose r • equiv R a x ⟨i.1 - r, by omega⟩ else 0 := rfl

theorem F_single (r : ℕ) (k : Fin (a + 1)) (c : R) :
    F R r (single R a k c) =
      if h : k.1 + r ≤ a then (k.1 + r).choose r • single R a ⟨k.1 + r, by omega⟩ c else 0 := by
  apply (equiv R a).injective
  ext i
  change stdFFun R a r (Pi.single k c) i = _
  rw [stdFFun_single_apply]
  by_cases h : k.1 + r ≤ a
  · simp only [h, ↓reduceDIte, map_nsmul, equiv_single, Pi.smul_apply, Pi.single_apply, Fin.ext_iff]
    by_cases hi : k.1 + r = i.1
    · simp only [hi, ↓reduceIte]
    · simp only [hi, Ne.symm hi, ↓reduceIte, smul_zero]
  · simp only [h, ↓reduceDIte, map_zero, Pi.zero_apply, show k.1 + r ≠ i.1 by omega, ↓reduceIte]

/-- Derived from `F_single` via the index-reversal involution `revEquiv`. -/
theorem E_single (r : ℕ) (k : Fin (a + 1)) (c : R) :
    E R r (single R a k c) =
      if h : r ≤ k.1 then (a - (k.1 - r)).choose r • single R a ⟨k.1 - r, by omega⟩ c else 0 := by
  change revEquiv R a (F R r (revEquiv R a (single R a k c))) = _
  rw [revEquiv_single, F_single]
  have hk : k.rev.1 = a - k.1 := by simp [Fin.val_rev]
  by_cases h : r ≤ k.1
  · simp only [h, show k.rev.1 + r ≤ a by omega, ↓reduceDIte, map_nsmul, revEquiv_single]
    rw [show (k.rev.1 + r).choose r = (a - (k.1 - r)).choose r from
      congrArg (Nat.choose · r) (by omega)]
    refine congrArg ((a - (k.1 - r)).choose r • single R a · c) (Fin.ext ?_)
    simp only [Fin.val_rev, Nat.succ_sub_succ]
    omega
  · simp only [h, show ¬ k.rev.1 + r ≤ a by omega, ↓reduceDIte, map_zero]

theorem hasWeightBound : HasWeightBound R (StandardModule R a) a := fun _ hμ =>
  eq_bot_iff.mpr <| iSup₂_le fun _ _ => (by have := lt_abs.mp hμ; omega : False).elim

theorem hasWeightParity : HasWeightParity R (StandardModule R a) a := fun _ _ =>
  eq_bot_iff.mpr <| iSup₂_le fun _ _ => (by omega : False).elim

theorem casimir_eq :
    casimir R (M := StandardModule R a) = (((a + 1) ^ 2 : ℤ) • LinearMap.id) :=
  linearMap_ext_of_weightSpace fun _ _ hv => iSup_eq_induction
    (fun x => casimir R x = (((a + 1) ^ 2 : ℤ) • LinearMap.id) x) hv (by simp)
    (fun _ _ hx hy => by simp [map_add, hx, hy]) fun k hk _ => by
      rintro ⟨_, ⟨c, rfl⟩, rfl⟩
      subst hk
      change casimir R (single R a k c) = (((a + 1) ^ 2 : ℤ) • LinearMap.id) (single R a k c)
      rw [casimir_apply_of_mem (single_mem_weightSpace R a k c), E_single]
      split_ifs with hk1
      · rw [map_nsmul, F_single]
        simp only [show k.1 - 1 + 1 ≤ a by omega, ↓reduceDIte]
        rw [show (⟨k.1 - 1 + 1, by omega⟩ : Fin (a + 1)) = k from Fin.ext (by dsimp; omega),
          Nat.sub_add_cancel hk1, Nat.choose_one_right, Nat.choose_one_right, smul_smul,
          ← natCast_zsmul, smul_smul, ← add_smul, LinearMap.smul_apply, LinearMap.id_apply]
        congr 1
        zify [show k.1 - 1 ≤ a by omega, hk1]
        ring
      · rw [show k.1 = 0 by omega]
        simp only [Nat.cast_zero, mul_zero, sub_zero, map_zero, smul_zero, zero_add,
          LinearMap.smul_apply, LinearMap.id_apply]

end RingBase

/-- Two linear maps out of `V ⊗[R] StandardModule R a` agree iff they agree on `v ⊗ₜ single k 1`. -/
theorem tensor_single_ext {R V W : Type*} [CommRing R]
    [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W] {a : ℕ}
    {f g : V ⊗[R] StandardModule R a →ₗ[R] W}
    (h : ∀ v (k : Fin (a + 1)), f (v ⊗ₜ[R] single R a k 1) = g (v ⊗ₜ[R] single R a k 1)) :
    f = g :=
  TensorProduct.ext' fun v x => by
    rw [← sum_single R a x, TensorProduct.tmul_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [show single R a k (equiv R a x k) = equiv R a x k • single R a k 1 by
      rw [← map_smul, smul_eq_mul, mul_one], TensorProduct.tmul_smul, map_smul, map_smul, h v k]

end StandardModule

section Isotypic

variable (R M V N : Type*) [CommRing R]
  [AddCommGroup M] [Module R M] [DistSl2Module R M]
  [AddCommGroup V] [Module R V]
  [AddCommGroup N] [Module R N] [DistSl2Module R N]

/-- Bundled `Dist(SL₂)`-isotypic equivalence `M ≃ₗ[R] V ⊗[R] N`. -/
structure IsotypicEquiv where
  toLinearEquiv : M ≃ₗ[R] V ⊗[R] N
  map_weightProj : ∀ μ, toLinearEquiv.toLinearMap ∘ₗ weightProj R μ =
    LinearMap.lTensor V (weightProj R μ) ∘ₗ toLinearEquiv.toLinearMap
  map_E : ∀ r, toLinearEquiv.toLinearMap ∘ₗ E R r =
    LinearMap.lTensor V (E R r) ∘ₗ toLinearEquiv.toLinearMap
  map_F : ∀ r, toLinearEquiv.toLinearMap ∘ₗ F R r =
    LinearMap.lTensor V (F R r) ∘ₗ toLinearEquiv.toLinearMap

namespace IsotypicEquiv

variable {R M V N}

theorem hasWeightBound (e : IsotypicEquiv R M V N) {B : ℕ} (hB : HasWeightBound R N B) :
    HasWeightBound R M B := fun μ hμ => eq_bot_iff.mpr fun v hv => e.toLinearEquiv.injective <| by
  have hN : weightProj R (M := N) μ = 0 :=
    LinearMap.ext fun y => hB.eq_zero_of_mem (weightProj_mem μ y) hμ
  simpa [weightProj_apply_of_mem hv, hN] using LinearMap.congr_fun (e.map_weightProj μ) v

theorem map_unipNilp (e : IsotypicEquiv R M V N) {B : ℕ} (hB : HasWeightBound R N B) :
    e.toLinearEquiv.toLinearMap ∘ₗ unipNilp R (M := M) =
      LinearMap.lTensor V (unipNilp R (M := N)) ∘ₗ e.toLinearEquiv.toLinearMap := by
  have hl : LinearMap.lTensor V (∑ r ∈ Finset.range B, F R (M := N) r.succ) =
      ∑ r ∈ Finset.range B, LinearMap.lTensor V (F R (M := N) r.succ) :=
    TensorProduct.ext' fun _ _ => by simp [LinearMap.sum_apply, TensorProduct.tmul_sum]
  rw [(e.hasWeightBound hB).unipNilp_eq_sum, hB.unipNilp_eq_sum, hl]
  ext x
  simp only [LinearMap.comp_apply, LinearMap.sum_apply, LinearEquiv.coe_toLinearMap, map_sum]
  exact Finset.sum_congr rfl fun r _ => by
    simpa [LinearMap.comp_apply] using LinearMap.congr_fun (e.map_F r.succ) x

noncomputable def bottomLayerEquiv (e : IsotypicEquiv R M V N) {B : ℕ} (hB : HasWeightBound R N B)
    (k : ℕ) :
    Module.End.BottomLayer (unipNilp R (M := M)) k ≃ₗ[R]
      Module.End.BottomLayer (LinearMap.lTensor V (unipNilp R (M := N))) k :=
  Module.End.BottomLayer.equiv e.toLinearEquiv (e.map_unipNilp hB) k

theorem map_casimir (e : IsotypicEquiv R M V N) :
    e.toLinearEquiv.toLinearMap ∘ₗ casimir R (M := M) =
      LinearMap.lTensor V (casimir R (M := N)) ∘ₗ e.toLinearEquiv.toLinearMap :=
  linearMap_ext_of_weightSpace fun μ v hv => by
    have hμ : casimir R (M := N) ∘ₗ weightProj R μ =
        ((((4 : ℤ) : R) • (F R 1 ∘ₗ E R 1)) + ((((μ + 1) ^ 2 : ℤ) : R) • LinearMap.id)) ∘ₗ
          weightProj R μ := linearMap_ext_of_weightSpace fun ν w hw => by
      simp only [LinearMap.comp_apply]
      rcases eq_or_ne μ ν with rfl | hne
      · rw [weightProj_apply_of_mem hw, casimir_apply_of_mem hw]
        simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.comp_apply,
          LinearMap.id_apply, Int.cast_smul_eq_zsmul]
      · rw [weightProj_apply_of_ne hne hw, map_zero, map_zero]
    have hev : LinearMap.lTensor V (weightProj R μ) (e.toLinearEquiv v) = e.toLinearEquiv v := by
      simpa [weightProj_apply_of_mem hv] using (LinearMap.congr_fun (e.map_weightProj μ) v).symm
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
    rw [casimir_apply_of_mem hv, map_add, map_zsmul, map_zsmul]
    conv_rhs =>
      rw [← hev, ← LinearMap.comp_apply, ← LinearMap.lTensor_comp, hμ, LinearMap.lTensor_comp,
        LinearMap.comp_apply, hev]
    have hE1 : e.toLinearEquiv (E R 1 v) = LinearMap.lTensor V (E R 1) (e.toLinearEquiv v) :=
      LinearMap.congr_fun (e.map_E 1) v
    rw [show e.toLinearEquiv (F R 1 (E R 1 v)) =
        LinearMap.lTensor V (F R 1) (LinearMap.lTensor V (E R 1) (e.toLinearEquiv v)) from
        (LinearMap.congr_fun (e.map_F 1) (E R 1 v)).trans (congrArg _ hE1),
      LinearMap.lTensor_add, LinearMap.lTensor_smul, LinearMap.lTensor_smul,
      LinearMap.lTensor_comp, LinearMap.lTensor_id]
    simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.comp_apply,
      LinearMap.id_apply, Int.cast_smul_eq_zsmul]

end IsotypicEquiv

end Isotypic

namespace StandardModule

section BottomLayerTensor

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]

/-- Reverse-weight grading equivalence `V ⊗[R] StandardModule R a ≃ₗ[R] ⨁ _ : Fin (a + 1), V`. -/
noncomputable def tensorGradedEquiv (a : ℕ) :
    (V ⊗[R] StandardModule R a) ≃ₗ[R] ⨁ _ : Fin (a + 1), V :=
  (LinearEquiv.lTensor V (equiv R a)).trans <|
    (TensorProduct.piScalarRight R R V (Fin (a + 1))).trans <|
      (LinearEquiv.funCongrLeft R V Fin.revPerm).trans
        (DirectSum.linearEquivFunOnFintype R (Fin (a + 1)) (fun _ => V)).symm

private theorem tensorGraded_proj_unipNilp_incl (a : ℕ) (i j : Fin (a + 1)) (v : V) :
    Module.End.GradedLowering.proj (tensorGradedEquiv (R := R) (V := V) a) i
      (LinearMap.lTensor V (unipNilp R (M := StandardModule R a))
        (Module.End.GradedLowering.incl (tensorGradedEquiv a) j v)) =
      (if i.1 < j.1 then ((a - i.1).choose (j.1 - i.1) : ℕ) • v else 0) := by
  have hincl : Module.End.GradedLowering.incl (tensorGradedEquiv (R := R) (V := V) a) j v =
      v ⊗ₜ[R] single R a j.rev (1 : R) := by
    have h1 : DirectSum.linearEquivFunOnFintype R (Fin (a + 1)) (fun _ => V)
        (DirectSum.lof R _ _ j v) = Pi.single j v := funext fun _ => by
      simp [DirectSum.lof_eq_of, DirectSum.of_apply, Pi.single_apply, eq_comm]
    have h2 : (LinearEquiv.funCongrLeft R V Fin.revPerm).symm (Pi.single j v) =
        Pi.single j.rev v := funCongrLeft_revPerm_single R a j v
    simp only [Module.End.GradedLowering.incl, tensorGradedEquiv, LinearMap.comp_apply,
      LinearEquiv.coe_toLinearMap, LinearEquiv.symm_trans_apply, LinearEquiv.symm_symm, h1, h2,
      TensorProduct.piScalarRight_symm_single, LinearEquiv.symm_lTensor, LinearEquiv.lTensor_tmul]
    rfl
  rw [hincl, LinearMap.lTensor_tmul, (hasWeightBound R a).unipNilp_eq_sum]
  simp only [Module.End.GradedLowering.proj, tensorGradedEquiv, LinearMap.comp_apply,
    LinearEquiv.coe_toLinearMap, LinearEquiv.trans_apply, LinearEquiv.lTensor_tmul,
    LinearMap.sum_apply, map_sum]
  change (DirectSum.linearEquivFunOnFintype R (Fin (a + 1)) (fun _ => V)).symm _ i = _
  rw [DirectSum.linearEquivFunOnFintype_symm_coe]
  simp only [LinearEquiv.funCongrLeft_apply, TensorProduct.piScalarRight_apply,
    TensorProduct.piScalarRightHom_tmul, Finset.sum_apply]
  change (∑ r ∈ Finset.range a, stdFFun R a (r + 1) (Pi.single j.rev 1) i.rev) • v = _
  simp_rw [stdFFun_single_apply, Fin.val_rev, Nat.succ_sub_succ]
  split_ifs with hij
  · rw [Finset.sum_eq_single (j.1 - i.1 - 1)
      (fun r _ hne => by simp only [show a - j.1 + (r + 1) ≠ a - i.1 by omega, ↓reduceIte])
      (fun h => (h (Finset.mem_range.mpr (by omega))).elim),
      show j.1 - i.1 - 1 + 1 = j.1 - i.1 by omega, show a - j.1 + (j.1 - i.1) = a - i.1 by omega]
    simp only [↓reduceIte, nsmul_eq_mul, mul_one, Nat.cast_smul_eq_nsmul]
  · rw [Finset.sum_eq_zero (fun r _ => by
      simp only [show a - j.1 + (r + 1) ≠ a - i.1 by omega, ↓reduceIte]), zero_smul]

theorem strictlyLowersGrade_unipNilp (a : ℕ) :
    Module.End.GradedLowering.StrictlyLowersGrade
      (tensorGradedEquiv (R := R) (V := V) a)
      (LinearMap.lTensor V (unipNilp R (M := StandardModule R a))) := fun i j hij =>
  LinearMap.ext fun v => by
    simp [LinearMap.comp_apply, tensorGraded_proj_unipNilp_incl, not_lt.mpr hij]

private theorem bijective_step_unipNilp {a : ℕ} (ha : IsUnit ((a.factorial : ℕ) : R)) (j : Fin a) :
    Function.Bijective
      (Module.End.GradedLowering.proj (tensorGradedEquiv (R := R) (V := V) a) j.castSucc ∘ₗ
        LinearMap.lTensor V (unipNilp R (M := StandardModule R a)) ∘ₗ
        Module.End.GradedLowering.incl (tensorGradedEquiv a) j.succ) := by
  have hu : IsUnit (((a - j.1 : ℕ) : R)) :=
    isUnit_of_dvd_unit (Nat.cast_dvd_cast (Nat.dvd_factorial (by omega) (by omega))) ha
  have hfun : (Module.End.GradedLowering.proj (tensorGradedEquiv (R := R) (V := V) a) j.castSucc ∘ₗ
        LinearMap.lTensor V (unipNilp R (M := StandardModule R a)) ∘ₗ
        Module.End.GradedLowering.incl (tensorGradedEquiv a) j.succ : V → V) =
      fun v => hu.unit • v := funext fun v => by
    simp only [LinearMap.comp_apply, tensorGraded_proj_unipNilp_incl, Fin.val_castSucc,
      Fin.val_succ, Nat.lt_succ_self, ↓reduceIte, Nat.add_sub_cancel_left, Nat.choose_one_right,
      ← Nat.cast_smul_eq_nsmul R, Units.smul_def, IsUnit.unit_spec]
  exact hfun ▸ (DistribMulAction.toLinearEquiv R V hu.unit).bijective

/-- Unipotent bottom layer of `V ⊗[R] StandardModule R a` at index `a` when `a!` is a unit. -/
noncomputable def bottomLayerTensorEquiv {a : ℕ} (ha : IsUnit ((a.factorial : ℕ) : R)) :
    Module.End.BottomLayer (LinearMap.lTensor V (unipNilp R (M := StandardModule R a))) a ≃ₗ[R]
      V :=
  (strictlyLowersGrade_unipNilp a).bottomLayerEquivZero (tensorGradedEquiv a)
    (bijective_step_unipNilp ha)

/-- All bottom layers `k ≠ a` of `V ⊗[R] StandardModule R a` vanish when `a!` is a unit. -/
theorem subsingleton_bottomLayer_tensor {a k : ℕ} (ha : IsUnit ((a.factorial : ℕ) : R))
    (hka : k ≠ a) :
    Subsingleton
      (Module.End.BottomLayer (LinearMap.lTensor V (unipNilp R (M := StandardModule R a))) k) :=
  (strictlyLowersGrade_unipNilp a).subsingleton_bottomLayer_of_ne (tensorGradedEquiv a)
    (bijective_step_unipNilp ha) hka

end BottomLayerTensor

instance instModuleFinite {R : Type*} [Ring R] (a : ℕ) : Module.Finite R (StandardModule R a) :=
  Module.Finite.equiv (StandardModule.equiv R a).symm

end StandardModule

end DistSl2
