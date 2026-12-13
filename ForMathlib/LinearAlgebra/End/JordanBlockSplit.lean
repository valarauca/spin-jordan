/-
Copyright (c) 2026 Spin-Jordan Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ForMathlib.LinearAlgebra.End.NegligibleIdeal
import Mathlib.LinearAlgebra.TensorProduct.Pi

/-!
# Ring-Level `q`-Block Coordinate Splitting of Jordan Blocks

Over an arbitrary `[CommRing R]` and arbitrary `k q r : ℕ` with `0 < q` and `r ≤ q` (uniform at
`k = 0` and `r = q`), this file develops the coordinate-reindex splitting of `Fin (k * q + r) → R`:

* `JordanBlock.funTensorEquiv`: canonical `(α → R) ⊗[R] (β → R) ≃ₗ[R] (α × β → R)` via
  `TensorProduct.piScalarRight`.
* `JordanBlock.pSplitIndexEquiv` and `JordanBlock.pSplitEquiv`: splits `Fin (k * q + r) → R` into
  `PSplitSpace R k q r`.
* `JordanBlock.pSplitD`, `pSplitU`, `isUnit_pSplitU`, `pSplitRho`: conjugates `shift ^ q` to
  `pSplitD`, factors `conj (unip)` as `pSplitU ∘ₗ (1 + pSplitRho)`, identifies
  `conj (unip ^ q - 1) = pSplitD` under vanishing middle binomials, and proves
  `pSplitRho_vanishesBelow n` for every `n : ℕ`.
-/

open LinearMap Module.End
open scoped TensorProduct

namespace JordanBlock

section PSplit

variable (R : Type*) [CommRing R]

/-- Canonical isomorphism `(α → R) ⊗[R] (β → R) ≃ₗ[R] (α × β → R)` for finite types via
`TensorProduct.piScalarRight`. -/
noncomputable def funTensorEquiv (α β : Type*) [Fintype α] [Fintype β] :
    (α → R) ⊗[R] (β → R) ≃ₗ[R] (α × β → R) := by
  classical
  exact ((TensorProduct.comm R (α → R) (β → R)).trans
    (TensorProduct.piScalarRight R R (β → R) α)).trans
    { toFun := fun f p => f p.1 p.2
      invFun := fun g a b => g (a, b)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- Coordinate reindexing `Fin (k * q + r) ≃ (Fin (q - r) × Fin k) ⊕ (Fin r × Fin (k + 1))`
via Euclidean division by `q`. -/
def pSplitIndexEquiv {k q r : ℕ} (hq : 0 < q) (hr : r ≤ q) :
    Fin (k * q + r) ≃ (Fin (q - r) × Fin k) ⊕ (Fin r × Fin (k + 1)) where
  toFun j :=
    if h : j.1 % q < r then
      Sum.inr (⟨j.1 % q, h⟩, ⟨j.1 / q, Nat.div_lt_of_lt_mul (by nlinarith [j.2])⟩)
    else
      Sum.inl (⟨j.1 % q - r, by have := Nat.mod_lt j.1 hq; omega⟩,
        ⟨j.1 / q, Nat.lt_of_mul_lt_mul_left (a := q) (by
          have := Nat.div_add_mod j.1 q
          have := j.2
          nlinarith)⟩)
  invFun
    | Sum.inl (s', t) => ⟨t.1 * q + (r + s'.1), by
        have ht : (t.1 + 1) * q ≤ k * q := Nat.mul_le_mul_right q t.2
        have hs : r + s'.1 < q := by have := s'.2; omega
        nlinarith⟩
    | Sum.inr (s, t) => ⟨t.1 * q + s.1, by
        have ht : t.1 ≤ k := Nat.lt_succ_iff.mp t.2
        nlinarith [s.2]⟩
  left_inv j := by
    dsimp only
    split_ifs with h
    · exact Fin.ext (by
        dsimp only
        linarith [Nat.div_add_mod j.1 q])
    · exact Fin.ext (by
        dsimp only
        have := Nat.div_add_mod j.1 q
        have := mul_comm (j.1 / q) q
        omega)
  right_inv x := by
    cases x with
    | inl p =>
      rcases p with ⟨s', t⟩
      have hmod : (t.1 * q + (r + s'.1)) % q = r + s'.1 := by
        rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]
      have hdiv : (t.1 * q + (r + s'.1)) / q = t.1 := by
        rw [mul_comm t.1 q, Nat.mul_add_div hq, Nat.div_eq_of_lt (by omega), add_zero]
      simp [hmod, hdiv, show ¬ (r + s'.1 < r) by omega]
    | inr p =>
      rcases p with ⟨s, t⟩
      have hmod : (t.1 * q + s.1) % q = s.1 := by
        rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]
      have hdiv : (t.1 * q + s.1) / q = t.1 := by
        rw [mul_comm t.1 q, Nat.mul_add_div hq, Nat.div_eq_of_lt (by omega), add_zero]
      simp [hmod, hdiv, s.2]

/-- Target space of the `q`-block coordinate splitting of `Fin (k * q + r) → R`. -/
abbrev PSplitSpace (k q r : ℕ) : Type _ :=
  ((Fin (q - r) → R) ⊗[R] (Fin k → R)) × ((Fin r → R) ⊗[R] (Fin (k + 1) → R))

theorem pSplitSpace_ext {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M]
    {k q r : ℕ} {f g : PSplitSpace R k q r →ₗ[R] M}
    (h : ∀ a₁ b₁ a₂ b₂, f (a₁ ⊗ₜ[R] b₁, a₂ ⊗ₜ[R] b₂) = g (a₁ ⊗ₜ[R] b₁, a₂ ⊗ₜ[R] b₂)) :
    f = g :=
  LinearMap.ext fun ⟨x, y⟩ => by
    have h1 : f ∘ₗ LinearMap.inl R _ _ = g ∘ₗ LinearMap.inl R _ _ :=
      TensorProduct.ext' fun a₁ b₁ => by simpa using h a₁ b₁ 0 0
    have h2 : f ∘ₗ LinearMap.inr R _ _ = g ∘ₗ LinearMap.inr R _ _ :=
      TensorProduct.ext' fun a₂ b₂ => by simpa using h 0 0 a₂ b₂
    rw [show (x, y) = (x, 0) + (0, y) by simp, map_add, map_add]
    exact congrArg₂ (· + ·) (LinearMap.congr_fun h1 x) (LinearMap.congr_fun h2 y)

/-- Canonical `q`-block splitting equivalence for `Fin (k * q + r) → R`. -/
noncomputable def pSplitEquiv {k q r : ℕ} (hq : 0 < q) (hr : r ≤ q) :
    (Fin (k * q + r) → R) ≃ₗ[R] PSplitSpace R k q r :=
  ((LinearEquiv.funCongrLeft R R (pSplitIndexEquiv hq hr).symm).trans
    (LinearEquiv.sumArrowLequivProdArrow (Fin (q - r) × Fin k) (Fin r × Fin (k + 1)) R R)).trans
    ((funTensorEquiv R (Fin (q - r)) (Fin k)).symm.prodCongr
      (funTensorEquiv R (Fin r) (Fin (k + 1))).symm)

/-- The conjugated `q`-th power `shift R (k * q + r) ^ q` in `pSplit` coordinates. -/
noncomputable abbrev pSplitD (k q r : ℕ) : Module.End R (PSplitSpace R k q r) :=
  ((shift R k).lTensor (Fin (q - r) → R)).prodMap ((shift R (k + 1)).lTensor (Fin r → R))

/-- The nilpotent part of `pSplitU`: `pSplitU = 1 + pSplitN`. -/
noncomputable abbrev pSplitN (k q r : ℕ) : Module.End R (PSplitSpace R k q r) :=
  ((shift R (q - r)).rTensor (Fin k → R)).prodMap ((shift R r).rTensor (Fin (k + 1) → R))

/-- The leading unipotent factor in `pSplit` coordinates. -/
noncomputable abbrev pSplitU (k q r : ℕ) : Module.End R (PSplitSpace R k q r) :=
  ((unip R (q - r)).rTensor (Fin k → R)).prodMap ((unip R r).rTensor (Fin (k + 1) → R))

theorem pSplitU_eq_one_add (k q r : ℕ) : pSplitU R k q r = 1 + pSplitN R k q r :=
  pSplitSpace_ext fun _ _ _ _ => Prod.ext (by simp [unip]) (by simp [unip])

theorem commute_pSplitU_pSplitD (k q r : ℕ) : Commute (pSplitU R k q r) (pSplitD R k q r) :=
  pSplitSpace_ext fun _ _ _ _ => rfl

theorem isUnit_pSplitU (k q r : ℕ) : IsUnit (pSplitU R k q r) := by
  have hpow : ∀ n, pSplitN R k q r ^ n =
      ((shift R (q - r) ^ n).rTensor _).prodMap ((shift R r ^ n).rTensor _) :=
    fun n => Nat.rec (LinearMap.ext fun ⟨_, _⟩ => by simp [Module.End.one_eq_id, rTensor_id])
      (fun n ih => pSplitSpace_ext fun _ _ _ _ => by
        rw [pow_succ', Module.End.mul_apply, ih]
        simp [pow_succ']) n
  have hnil : pSplitN R k q r ^ (q - r + r) = 0 := by
    rw [hpow, shift_pow_eq_zero_of_le R (Nat.le_add_right _ _),
      shift_pow_eq_zero_of_le R (Nat.le_add_left _ _)]
    exact LinearMap.ext fun ⟨_, _⟩ => by simp
  rw [pSplitU_eq_one_add]
  exact IsNilpotent.isUnit_one_add ⟨q - r + r, hnil⟩

/-- Remainder endomorphism `ρ = pSplitU⁻¹ ∘ conj(unip) - 1` in `pSplit` coordinates. -/
noncomputable def pSplitRho {k q r : ℕ} (hq : 0 < q) (hr : r ≤ q) :
    Module.End R (PSplitSpace R k q r) :=
  ((isUnit_pSplitU R k q r).unit⁻¹ : (Module.End R _)ˣ) ∘ₗ
    (pSplitEquiv R hq hr).conj (unip R (k * q + r)) - 1

theorem pSplitEquiv_symm_tmul {R : Type*} [CommRing R] {k q r : ℕ} (hq : 0 < q) (hr : r ≤ q)
    (a₁ : Fin (q - r) → R) (b₁ : Fin k → R) (a₂ : Fin r → R) (b₂ : Fin (k + 1) → R)
    (i : Fin (k * q + r)) :
    (pSplitEquiv R hq hr).symm (a₁ ⊗ₜ[R] b₁, a₂ ⊗ₜ[R] b₂) i =
      if h : i.1 % q < r then
        a₂ ⟨i.1 % q, h⟩ * b₂ ⟨i.1 / q, Nat.div_lt_of_lt_mul (by nlinarith [i.2])⟩
      else
        a₁ ⟨i.1 % q - r, by have := Nat.mod_lt i.1 hq; omega⟩ *
          b₁ ⟨i.1 / q, Nat.lt_of_mul_lt_mul_left (a := q) (by
            have := Nat.div_add_mod i.1 q
            have := i.2
            nlinarith)⟩ := by
  dsimp only [pSplitEquiv, pSplitIndexEquiv, funTensorEquiv, LinearEquiv.trans_symm,
    LinearEquiv.trans_apply, LinearEquiv.prodCongr_symm, LinearEquiv.prodCongr_apply,
    LinearEquiv.symm_symm, LinearEquiv.funCongrLeft_apply]
  by_cases h : i.1 % q < r
  · simp [h, LinearEquiv.sumArrowLequivProdArrow, Equiv.sumArrowEquivProdArrow,
      TensorProduct.piScalarRight_apply, TensorProduct.piScalarRightHom_tmul]
  · simp [h, LinearEquiv.sumArrowLequivProdArrow, Equiv.sumArrowEquivProdArrow,
      TensorProduct.piScalarRight_apply, TensorProduct.piScalarRightHom_tmul]

theorem pSplitEquiv_conj_shift_pow {k q r : ℕ} (hq : 0 < q) (hr : r ≤ q) :
    (pSplitEquiv R hq hr).conj (shift R (k * q + r) ^ q) = pSplitD R k q r := by
  let e := pSplitEquiv R (k := k) hq hr
  refine pSplitSpace_ext fun a₁ b₁ a₂ b₂ => e.symm.injective (funext fun j => ?_)
  simp only [LinearEquiv.conj_apply, comp_apply, LinearEquiv.coe_toLinearMap, e,
    LinearEquiv.symm_apply_apply]
  rw [shift_pow_apply, pSplitD, prodMap_apply, lTensor_tmul, lTensor_tmul, pSplitEquiv_symm_tmul]
  by_cases hqj : q ≤ j.1
  · have hmod : (j.1 - q) % q = j.1 % q := by
      conv_rhs => rw [← Nat.sub_add_cancel hqj]
      rw [Nat.add_mod_right]
    have hdiv : (j.1 - q) / q = j.1 / q - 1 := by
      conv_rhs => rw [← Nat.sub_add_cancel hqj, Nat.add_div_right _ hq, Nat.add_sub_cancel]
    simp only [hqj, ↓reduceDIte, pSplitEquiv_symm_tmul, shift_apply, hmod, hdiv,
      Nat.div_pos hqj hq]
  · have hnotpos : ¬ (0 < j.1 / q) := fun h => by
      have := (Nat.le_div_iff_mul_le hq).mp h
      linarith
    simp [hqj, shift_apply, hnotpos]

theorem pSplitEquiv_conj_unip_pow_sub_one {k q r : ℕ} (hq : 0 < q) (hr : r ≤ q)
    (hchoose : ∀ j, 0 < j → j < q → (q.choose j : R) = 0) :
    (pSplitEquiv R hq hr).conj (unip R (k * q + r) ^ q - 1) = pSplitD R k q r := by
  rw [unip_pow_sub_one_of_choose_eq_zero R hq hchoose, pSplitEquiv_conj_shift_pow]

theorem pSplitEquiv_conj_unip {k q r : ℕ} (hq : 0 < q) (hr : r ≤ q) :
    (pSplitEquiv R hq hr).conj (unip R (k * q + r)) =
      pSplitU R k q r ∘ₗ (1 + pSplitRho R hq hr) := by
  rw [pSplitRho, add_sub_cancel, ← comp_assoc]
  change (pSplitEquiv R hq hr).conj (unip R (k * q + r)) =
    ((isUnit_pSplitU R k q r).unit * (isUnit_pSplitU R k q r).unit⁻¹ : Module.End R _) ∘ₗ _
  simp [Module.End.one_eq_id]

theorem pSplitRho_comm {k q r : ℕ} (hq : 0 < q) (hr : r ≤ q) :
    pSplitRho R hq hr ∘ₗ pSplitD R k q r = pSplitD R k q r ∘ₗ pSplitRho R hq hr := by
  have hinvD : (((isUnit_pSplitU R k q r).unit⁻¹ : (Module.End R _)ˣ) : Module.End R _) ∘ₗ
      pSplitD R k q r =
      pSplitD R k q r ∘ₗ ((isUnit_pSplitU R k q r).unit⁻¹ : (Module.End R _)ˣ) :=
    (Commute.units_inv_left ((isUnit_pSplitU R k q r).unit_spec.symm ▸
      commute_pSplitU_pSplitD R k q r)).eq
  have hconjD : (pSplitEquiv R hq hr).conj (unip R (k * q + r)) ∘ₗ pSplitD R k q r =
      pSplitD R k q r ∘ₗ (pSplitEquiv R hq hr).conj (unip R (k * q + r)) := by
    rw [← pSplitEquiv_conj_shift_pow R hq hr, ← LinearEquiv.conj_comp, ← LinearEquiv.conj_comp]
    congr 1
    exact ((Commute.one_left _).add_left (Commute.refl _)).pow_right q
  rw [pSplitRho, sub_comp, comp_sub, comp_assoc, hconjD, ← comp_assoc, hinvD, comp_assoc]
  simp [Module.End.one_eq_id]

theorem pSplitEquiv_symm_pSplitN {R : Type*} [CommRing R] {k q r : ℕ} (hq : 0 < q) (hr : r ≤ q)
    (v : PSplitSpace R k q r) (j : Fin (k * q + r)) :
    (pSplitEquiv R hq hr).symm (pSplitN R k q r v) j =
      if j.1 % q ≠ 0 ∧ j.1 % q ≠ r then
        (pSplitEquiv R hq hr).symm v ⟨j.1 - 1, by omega⟩
      else 0 := by
  have hsub : 0 < j.1 % q → (j.1 - 1) % q = j.1 % q - 1 ∧ (j.1 - 1) / q = j.1 / q := fun hp => by
    have hdm := Nat.div_add_mod j.1 q
    have hlt := Nat.mod_lt j.1 hq
    have heq : j.1 - 1 = q * (j.1 / q) + (j.1 % q - 1) := by omega
    refine ⟨by rw [heq, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)], ?_⟩
    rw [heq, Nat.mul_add_div hq (j.1 / q) (j.1 % q - 1),
      Nat.div_eq_of_lt (show j.1 % q - 1 < q by omega), add_zero]
  let lhs : PSplitSpace R k q r →ₗ[R] R :=
    LinearMap.proj j ∘ₗ (pSplitEquiv R hq hr).symm.toLinearMap ∘ₗ pSplitN R k q r
  let rhs : PSplitSpace R k q r →ₗ[R] R :=
    if j.1 % q ≠ 0 ∧ j.1 % q ≠ r then
      LinearMap.proj ⟨j.1 - 1, by omega⟩ ∘ₗ (pSplitEquiv R hq hr).symm.toLinearMap
    else 0
  have heq : lhs = rhs := pSplitSpace_ext fun a₁ b₁ a₂ b₂ => by
    simp only [lhs, comp_apply, LinearMap.proj_apply, LinearEquiv.coe_toLinearMap,
      pSplitN, prodMap_apply, rTensor_tmul, pSplitEquiv_symm_tmul, shift_apply]
    by_cases hne : j.1 % q ≠ 0 ∧ j.1 % q ≠ r
    · obtain ⟨h1, h2⟩ := hsub (Nat.pos_of_ne_zero hne.1)
      have hrhs : rhs =
          LinearMap.proj ⟨j.1 - 1, by omega⟩ ∘ₗ (pSplitEquiv R hq hr).symm.toLinearMap := by
        simp [rhs, hne]
      rw [hrhs]
      simp only [comp_apply, LinearMap.proj_apply, LinearEquiv.coe_toLinearMap,
        pSplitEquiv_symm_tmul, h1]
      by_cases hlt : j.1 % q < r
      · simp only [hlt, ↓reduceDIte, show j.1 % q - 1 < r by omega, Nat.pos_of_ne_zero hne.1]
        exact congrArg₂ (· * ·) (congrArg a₂ (Fin.ext rfl)) (congrArg b₂ (Fin.ext h2.symm))
      · simp only [hlt, ↓reduceDIte, show ¬ (j.1 % q - 1 < r) by omega,
          show 0 < j.1 % q - r by omega]
        exact congrArg₂ (· * ·) (congrArg a₁ (Fin.ext (by
            dsimp only
            omega)))
          (congrArg b₁ (Fin.ext h2.symm))
    · have hrhs : rhs = 0 := by simp [rhs, hne]
      rw [hrhs, LinearMap.zero_apply]
      by_cases hlt : j.1 % q < r
      · simp [hlt, show ¬ (0 < j.1 % q) by omega]
      · simp [hlt, show ¬ (0 < j.1 % q - r) by omega]
  simpa only [lhs, rhs, comp_apply, LinearMap.proj_apply, LinearEquiv.coe_toLinearMap,
    apply_ite (fun f : PSplitSpace R k q r →ₗ[R] R => f v), LinearMap.zero_apply] using
    LinearMap.congr_fun heq v

theorem pSplitRho_vanishesBelow {k q r : ℕ} (hq : 0 < q) (hr : r ≤ q) (n : ℕ) :
    VanishesBelow n (pSplitD R k q r) (pSplitD R k q r) (pSplitRho R hq hr) := by
  refine ⟨pSplitRho_comm R hq hr, fun c _ => ?_⟩
  apply Submodule.subquotientMap_eq_zero_of_le
  intro z ⟨hzker, hzrng⟩
  let e := pSplitEquiv R (k := k) hq hr
  let N := shift R (k * q + r)
  have hrho : pSplitRho R hq hr =
      ((isUnit_pSplitU R k q r).unit⁻¹ : (Module.End R _)ˣ) ∘ₗ (e.conj N - pSplitN R k q r) := by
    rw [pSplitRho]
    have h1 : (((isUnit_pSplitU R k q r).unit⁻¹ : (Module.End R _)ˣ) : Module.End R _) ∘ₗ
        e.conj (unip R (k * q + r)) - 1 =
        ((isUnit_pSplitU R k q r).unit⁻¹ : (Module.End R _)ˣ) ∘ₗ
          (e.conj (unip R (k * q + r)) - pSplitU R k q r) := by
      rw [comp_sub]
      congr 1
      exact (Units.inv_mul (isUnit_pSplitU R k q r).unit).symm
    have he1 : e.conj (1 : Module.End R _) = 1 := LinearMap.ext fun v => by
      simp [LinearEquiv.conj_apply]
    rw [h1]
    congr 1
    rw [pSplitU_eq_one_add, unip, map_add, he1, add_sub_add_left_eq_sub]
  have hconj_pow : ∀ m, e.conj (N ^ (q * m)) = pSplitD R k q r ^ m := fun m => by
    induction m with
    | zero => exact LinearMap.ext fun v => by simp [LinearEquiv.conj_apply]
    | succ m ih =>
      rw [Nat.mul_succ, pow_add, pow_succ, Module.End.mul_eq_comp, LinearEquiv.conj_comp, ih,
        pSplitEquiv_conj_shift_pow, Module.End.mul_eq_comp]
  have hw_ker : ∀ i : Fin (k * q + r), i.1 + q < k * q + r → e.symm z i = 0 :=
    (mem_ker_shift_pow R (e.symm z)).mp <| by
      rw [LinearMap.mem_ker]
      apply e.injective
      rw [map_zero, ← LinearEquiv.conj_apply_apply, pSplitEquiv_conj_shift_pow]
      exact LinearMap.mem_ker.mp hzker
  have hw_rng : ∀ i : Fin (k * q + r), i.1 < q * c → e.symm z i = 0 :=
    (mem_range_shift_pow R (e.symm z)).mp <| by
      obtain ⟨u, hu⟩ := hzrng
      refine ⟨e.symm u, e.injective ?_⟩
      rw [← LinearEquiv.conj_apply_apply, hconj_pow c, hu, e.apply_symm_apply]
  have hΔ_rng : (e.conj N - pSplitN R k q r) z ∈ LinearMap.range (pSplitD R k q r ^ (c + 1)) := by
    have hmem : e.symm ((e.conj N - pSplitN R k q r) z) ∈ LinearMap.range (N ^ (q * (c + 1))) :=
      (mem_range_shift_pow R _).mpr fun j hj => by
        rw [LinearMap.sub_apply, map_sub, Pi.sub_apply, LinearEquiv.conj_apply_apply,
          e.symm_apply_apply, shift_apply, pSplitEquiv_symm_pSplitN]
        by_cases h0 : 0 < j.1
        · by_cases hne : j.1 % q ≠ 0 ∧ j.1 % q ≠ r
          · simp [e, h0, hne]
          · simp only [h0, ↓reduceDIte, hne, ↓reduceIte, sub_zero]
            by_cases hltc : j.1 - 1 < q * c
            · exact hw_rng ⟨j.1 - 1, by omega⟩ hltc
            · have hj1 : q * c + 1 ≤ j.1 := by omega
              have hdm := Nat.div_add_mod j.1 q
              have hdiv_lt : j.1 / q < c + 1 := Nat.div_lt_of_lt_mul hj
              have hdiv_ge : c ≤ j.1 / q := (Nat.le_div_iff_mul_le hq).mpr (by linarith)
              have hdiv : j.1 / q = c := by omega
              rw [hdiv] at hdm
              have hmod_pos : 0 < j.1 % q := by omega
              have hmod_r : j.1 % q = r := by omega
              have hj_eq : j.1 = q * c + r := by omega
              have hck : c < k := Nat.lt_of_mul_lt_mul_left (a := q) (by nlinarith [j.2])
              have hckq : (c + 1) * q ≤ k * q := Nat.mul_le_mul_right q hck
              exact hw_ker ⟨j.1 - 1, by omega⟩ (by
                dsimp only
                have : j.1 - 1 + 1 = j.1 := Nat.sub_add_cancel h0
                nlinarith)
        · have hj0 : j.1 = 0 := by omega
          simp [hj0]
    obtain ⟨u, hu⟩ := hmem
    refine ⟨e u, ?_⟩
    rw [← hconj_pow (c + 1), LinearEquiv.conj_apply, comp_apply, comp_apply,
      LinearEquiv.coe_toLinearMap, LinearEquiv.coe_toLinearMap, e.symm_apply_apply, hu,
      e.apply_symm_apply]
  refine ⟨?_, ?_⟩
  · change pSplitRho R hq hr z ∈ LinearMap.ker (pSplitD R k q r)
    rw [LinearMap.mem_ker, ← comp_apply, ← pSplitRho_comm, comp_apply,
      LinearMap.mem_ker.mp hzker, map_zero]
  · obtain ⟨u, hu⟩ := hΔ_rng
    have hinvD := (Commute.units_inv_left ((isUnit_pSplitU R k q r).unit_spec.symm ▸
      commute_pSplitU_pSplitD R k q r)).pow_right (c + 1)
    refine ⟨(((isUnit_pSplitU R k q r).unit⁻¹ : (Module.End R _)ˣ) : Module.End R _) u, ?_⟩
    rw [hrho, comp_apply, ← hu]
    exact (LinearMap.congr_fun hinvD.eq u).symm

theorem rTensor_unip_eq_one_add {W : Type*} [AddCommGroup W] [Module R W] (a : ℕ) :
    (unip R a).rTensor W = 1 + (shift R a).rTensor W :=
  TensorProduct.ext' fun _ _ => by simp [unip]

theorem rTensor_shift_pow_eq_zero {W : Type*} [AddCommGroup W] [Module R W] {a q : ℕ}
    (ha : a ≤ q) : (shift R a).rTensor W ^ q = 0 := by
  rw [LinearMap.rTensor, tensorMap_pow, shift_pow_eq_zero_of_le R ha]
  exact TensorProduct.ext' fun _ _ => by simp

theorem lTensor_shift_pow_eq_zero {W : Type*} [AddCommGroup W] [Module R W] {b q : ℕ}
    (hb : b ≤ q) : (shift R b).lTensor W ^ q = 0 := by
  rw [LinearMap.lTensor, tensorMap_pow, shift_pow_eq_zero_of_le R hb]
  exact TensorProduct.ext' fun _ _ => by simp

theorem pSplitD_pow_eq_zero {k q r p : ℕ} (hkp : k + 1 ≤ p ∨ (r = 0 ∧ k ≤ p)) :
    ((shift R k).lTensor (Fin (q - r) → R)) ^ p = 0 ∧
      ((shift R (k + 1)).lTensor (Fin r → R)) ^ p = 0 ∧
      pSplitD R k q r ^ p = 0 := by
  have h1 : ((shift R k).lTensor (Fin (q - r) → R)) ^ p = 0 :=
    lTensor_shift_pow_eq_zero R (hkp.elim (fun h => by omega) (fun h => h.2))
  have h2 : ((shift R (k + 1)).lTensor (Fin r → R)) ^ p = 0 := by
    rcases hkp with hk | ⟨hr0, _⟩
    · exact lTensor_shift_pow_eq_zero R hk
    · have : Subsingleton (Fin r → R) := by rw [hr0]; infer_instance
      exact LinearMap.ext fun _ => Subsingleton.elim _ _
  have hpow : ∀ t, pSplitD R k q r ^ t =
      (((shift R k).lTensor (Fin (q - r) → R)) ^ t).prodMap
        (((shift R (k + 1)).lTensor (Fin r → R)) ^ t) := fun t => by
    induction t with
    | zero => exact LinearMap.ext fun ⟨_, _⟩ => rfl
    | succ t ih =>
      rw [pow_succ, pow_succ, pow_succ, ih]
      exact LinearMap.ext fun ⟨_, _⟩ => rfl
  refine ⟨h1, h2, ?_⟩
  rw [hpow, h1, h2]
  exact LinearMap.ext fun ⟨_, _⟩ => rfl

end PSplit

theorem pSplit_le_mul {k q r p : ℕ} (hr : r ≤ q) (hkp : k + 1 ≤ p ∨ (r = 0 ∧ k ≤ p)) :
    k * q + r ≤ p * q :=
  hkp.elim
    (fun h => le_trans (Nat.add_le_add_left hr _) (Nat.succ_mul k q ▸ Nat.mul_le_mul_right q h))
    (fun ⟨hr0, hk⟩ => by simpa [hr0] using Nat.mul_le_mul_right q hk)

section SplitSES

variable (R : Type*) [Semiring R]

/-- Canonical tail inclusion `(Fin (q - w) → R) →ₗ[R] (Fin q → R)` for `w ≤ q`. -/
def incl {w q : ℕ} (hw : w ≤ q) : (Fin (q - w) → R) →ₗ[R] (Fin q → R) where
  toFun v i := if h : w ≤ i.1 then v ⟨i.1 - w, by omega⟩ else 0
  map_add' _ _ := funext fun i => by by_cases h : w ≤ i.1 <;> simp [h]
  map_smul' _ _ := funext fun i => by by_cases h : w ≤ i.1 <;> simp [h]

/-- Canonical initial-coordinate projection `(Fin q → R) →ₗ[R] (Fin w → R)` for `w ≤ q`. -/
def proj {w q : ℕ} (hw : w ≤ q) : (Fin q → R) →ₗ[R] (Fin w → R) where
  toFun v i := v ⟨i.1, by omega⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Canonical zero-padded section `(Fin w → R) →ₗ[R] (Fin q → R)` of `JordanBlock.proj`. -/
def «section» {w q : ℕ} (hw : w ≤ q) : (Fin w → R) →ₗ[R] (Fin q → R) where
  toFun v i := if h : i.1 < w then v ⟨i.1, h⟩ else 0
  map_add' _ _ := funext fun i => by by_cases h : i.1 < w <;> simp [h]
  map_smul' _ _ := funext fun i => by by_cases h : i.1 < w <;> simp [h]

@[simp] theorem proj_apply {w q : ℕ} (hw : w ≤ q) (v : Fin q → R) (i : Fin w) :
    proj R hw v i = v ⟨i.1, by omega⟩ := rfl

theorem proj_comp {w₁ w₂ q : ℕ} (hw₁ : w₁ ≤ w₂) (hw₂ : w₂ ≤ q) :
    proj R hw₁ ∘ₗ proj R hw₂ = proj R (hw₁.trans hw₂) := rfl

theorem proj_single_zero {w q : ℕ} (hw : w ≤ q) (hw0 : 0 < w) :
    proj R hw (Pi.single ⟨0, by omega⟩ (1 : R)) = Pi.single ⟨0, hw0⟩ 1 :=
  funext fun i => by
    simp only [proj_apply, Pi.single_apply, Fin.ext_iff]

theorem proj_comp_section {w q : ℕ} (hw : w ≤ q) :
    proj R hw ∘ₗ «section» R hw = LinearMap.id :=
  LinearMap.ext fun _ => funext fun i => by simp [proj, «section», i.2]

theorem incl_injective {w q : ℕ} (hw : w ≤ q) : Function.Injective (incl R hw) := fun u v h =>
  funext fun j => by
    have hi := congrFun h ⟨w + j.1, by omega⟩
    simpa [incl, show w ≤ w + j.1 by omega, Nat.add_sub_cancel_left] using hi

theorem exact_incl_proj {w q : ℕ} (hw : w ≤ q) : Function.Exact (incl R hw) (proj R hw) :=
  LinearMap.exact_iff.mpr <| Submodule.ext fun v => by
    simp only [LinearMap.mem_ker, LinearMap.mem_range, funext_iff, Pi.zero_apply, proj_apply]
    refine ⟨fun hv => ⟨fun j => v ⟨w + j.1, by omega⟩, fun i => ?_⟩, ?_⟩
    · dsimp only [incl, LinearMap.coe_mk, AddHom.coe_mk]
      split_ifs with h
      · exact congrArg v (Fin.ext (by dsimp; omega))
      · exact (hv ⟨i.1, by omega⟩).symm
    · rintro ⟨u, hu⟩ i
      rw [← hu ⟨i.1, by omega⟩]
      simp [incl, show ¬ w ≤ i.1 by omega]

theorem incl_intertwine_shift {w q : ℕ} (hw : w ≤ q) :
    incl R hw ∘ₗ shift R (q - w) = shift R q ∘ₗ incl R hw :=
  LinearMap.ext fun v => funext fun i => by
    simp only [comp_apply, incl, coe_mk, AddHom.coe_mk, shift_apply]
    split_ifs <;> first | rfl | omega | exact congrArg v (Fin.ext (by dsimp; omega))

theorem proj_intertwine_shift {w q : ℕ} (hw : w ≤ q) :
    proj R hw ∘ₗ shift R q = shift R w ∘ₗ proj R hw :=
  LinearMap.ext fun _ => funext fun _ => rfl

end SplitSES

section SplitSESRing

/-- Canonical short exact sequence `0 → J_{q - w} → J_q → J_w → 0` for `shift`. -/
def shiftShortExact (R : Type*) [Ring R] {w q : ℕ} (hw : w ≤ q) :
    Module.End.ShortExact (shift R (q - w)) (shift R q) (shift R w) where
  i := incl R hw
  q := proj R hw
  injective_i := incl_injective R hw
  surjective_q v := ⟨«section» R hw v, LinearMap.congr_fun (proj_comp_section R hw) v⟩
  exact := exact_incl_proj R hw
  intertwine_i := incl_intertwine_shift R hw
  intertwine_q := proj_intertwine_shift R hw

/-- Canonical short exact sequence `0 → J_{q - w} → J_q → J_w → 0` for `unip`. -/
def unipShortExact (R : Type*) [Ring R] {w q : ℕ} (hw : w ≤ q) :
    Module.End.ShortExact (unip R (q - w)) (unip R q) (unip R w) where
  i := incl R hw
  q := proj R hw
  injective_i := incl_injective R hw
  surjective_q v := ⟨«section» R hw v, LinearMap.congr_fun (proj_comp_section R hw) v⟩
  exact := exact_incl_proj R hw
  intertwine_i := by
    simp [unip, comp_add, add_comp, Module.End.one_eq_id, incl_intertwine_shift R hw]
  intertwine_q := by
    simp [unip, comp_add, add_comp, Module.End.one_eq_id, proj_intertwine_shift R hw]

end SplitSESRing

end JordanBlock
