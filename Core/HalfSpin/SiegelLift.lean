/-
Copyright (c) 2026 Spin-Jordan Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Core.HalfSpin.GradingBridge
import Mathlib.Tactic.NoncommRing
import TauCeti.LinearAlgebra.CliffordAlgebra.Spin.Basic
import TauCeti.LinearAlgebra.CliffordAlgebra.Vectors

/-!
# Siegel Transvections, Partition Spin Lifts, and Arbitrary-Nilpotent Half-Spin Separation

Constructs Siegel transvections and arbitrary unipotent/nilpotent lifts inside `spinGroup Q` for
any `[CommRing R] [Invertible (2 : R)]`, any `Q : QuadraticForm R V`, and any polarization
`P : TauCeti.SpinPolarizationData Q` (with zero hardcoded split-even form dependencies):
* `Core.HalfSpin.siegelTransvection_mem_spinGroup`, `Core.HalfSpin.siegelTransvection_vec`:
  polarization-free, basis-free Siegel transvection membership and vector action.
* `Core.HalfSpin.siegelTransvection_W`, `Core.HalfSpin.siegelTransvection_spin1`:
  basis-free stabilization of `P.W` and vacuum preservation `spinRep u 1 = 1`.
* `Core.HalfSpin.siegelTransvectionElem`, `Core.HalfSpin.sigmaBasisEquiv`,
  `Core.HalfSpin.partitionBlockElem`, `Core.HalfSpin.partitionSpinElem`:
  basis-indexed elementary transvections and forward-order partition unipotent lifts matching
  the repo's lower-shift `JordanBlock.unip R (d i)`.
* `Core.HalfSpin.blockCount_exteriorPower_partitionSpinElem` (over `[CommRing R]`) and
  `Core.HalfSpin.blockCount_subrep_partitionSpinElem`: unified `ε : ZMod 2`, polarization-general
  block-count identity for `partitionSpinElem P b`.
* `Core.HalfSpin.exists_spinGroup_unip_lift`,
  `Core.HalfSpin.not_nonempty_equiv_halfSpin_of_nilpotent`, and
  `Core.HalfSpin.not_nonempty_equiv_halfSpin_of_partition`:
  universal nilpotent lift into `spinGroup Q` and polarization-general half-spin separation.
-/

open LinearMap Module Module.End
open CliffordAlgebra (ι spinVectorAction)
open QuadraticMap (polar)

namespace Core.HalfSpin

section SigmaBasis

/-- Coordinate equivalence `W ≃ₗ[R] ∀ i : ι, Fin (d i) → R` induced by a sigma-indexed basis over
an arbitrary `[Fintype ι]`. -/
noncomputable def sigmaBasisEquiv {R W ι : Type*} [CommRing R] [AddCommGroup W] [Module R W]
    [Fintype ι] {d : ι → ℕ} (b : Module.Basis (Σ i : ι, Fin (d i)) R W) :
    W ≃ₗ[R] ∀ i : ι, Fin (d i) → R where
  toFun x i s := b.equivFun x ⟨i, s⟩
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp
  invFun f := b.equivFun.symm (fun p => f p.1 p.2)
  left_inv x := b.equivFun.symm_apply_apply x
  right_inv f := funext fun i => funext fun s => by
    change b.equivFun (b.equivFun.symm (fun p => f p.1 p.2)) ⟨i, s⟩ = f i s
    rw [b.equivFun.apply_symm_apply]

@[simp]
theorem sigmaBasisEquiv_basis {R W ι : Type*} [CommRing R] [AddCommGroup W] [Module R W]
    [Fintype ι] [DecidableEq ι] {d : ι → ℕ} (b : Module.Basis (Σ i : ι, Fin (d i)) R W)
    (i : ι) (s : Fin (d i)) :
    sigmaBasisEquiv b (b ⟨i, s⟩) = Pi.single i (Pi.single s (1 : R)) := by
  ext j t
  change b.equivFun (b ⟨i, s⟩) ⟨j, t⟩ = _
  rw [Module.Basis.equivFun_self]
  by_cases hij : j = i
  · subst hij
    simp [Pi.single_apply, eq_comm]
  · simp [hij, Ne.symm hij]

end SigmaBasis

section RingSiegel

variable {R V : Type*} [CommRing R] [Invertible (2 : R)] [AddCommGroup V] [Module R V]

omit [Invertible (2 : R)] in
/-- Orthogonal vectors anticommute in `CliffordAlgebra Q`. -/
theorem ι_mul_swap_of_polar_zero {Q : QuadraticForm R V} {a b : V} (h : polar Q a b = 0) :
    ι Q b * ι Q a = -(ι Q a * ι Q b) :=
  eq_neg_of_add_eq_zero_right (by simpa [h] using CliffordAlgebra.ι_mul_ι_add_swap (Q := Q) a b)

/-- Polarization-free, basis-free Siegel transvection membership: whenever `e, f, y : V` are
isotropic with `polar Q e f = 1` and `polar Q e y = polar Q f y = 0`,
`1 + ι Q e * ι Q y ∈ spinGroup Q`. -/
theorem siegelTransvection_mem_spinGroup (Q : QuadraticForm R V) (e f y : V)
    (he : Q e = 0) (hf : Q f = 0) (hy : Q y = 0)
    (hef : polar Q e f = 1) (hey : polar Q e y = 0) (hfy : polar Q f y = 0) :
    1 + ι Q e * ι Q y ∈ spinGroup Q := by
  let u₁ : V := e + f
  let v₁ : V := u₁ + ⅟(2 : R) • y
  let u₂ : V := e - f
  let v₂ : V := -u₂ + ⅟(2 : R) • y
  have hQu₁ : Q u₁ = 1 := by simp [u₁, QuadraticMap.map_add, he, hf, hef]
  have hQu₂ : Q u₂ = -1 := by
    rw [show u₂ = e + (-f) from sub_eq_add_neg e f, QuadraticMap.map_add Q, he,
      QuadraticMap.map_neg, hf, QuadraticMap.polar_neg_right, hef]
    ring
  have hQv₁ : Q v₁ = 1 := by
    simp [v₁, u₁, QuadraticMap.map_add, QuadraticMap.map_smul, QuadraticMap.polar_add_left,
      QuadraticMap.polar_smul_right, he, hf, hy, hef, hey, hfy]
  have hQv₂ : Q v₂ = -1 := by
    have hp : polar Q u₂ y = 0 := by
      simp [u₂, sub_eq_add_neg, QuadraticMap.polar_add_left, QuadraticMap.polar_neg_left, hey, hfy]
    simp [v₂, QuadraticMap.map_add, QuadraticMap.map_neg, QuadraticMap.map_smul,
      QuadraticMap.polar_neg_left, QuadraticMap.polar_smul_right, hQu₂, hy, hp]
  have hfac₁ : ι Q u₁ * ι Q v₁ = 1 + ⅟(2 : R) • (ι Q u₁ * ι Q y) := by
    rw [show v₁ = u₁ + ⅟(2 : R) • y from rfl, map_add (ι Q) u₁, map_smul, mul_add,
      CliffordAlgebra.ι_sq_scalar, hQu₁, map_one, mul_smul_comm]
  have hfac₂ : ι Q u₂ * ι Q v₂ = 1 + ⅟(2 : R) • (ι Q u₂ * ι Q y) := by
    rw [show v₂ = -u₂ + ⅟(2 : R) • y from rfl, map_add, map_neg, map_smul, mul_add, mul_neg,
      CliffordAlgebra.ι_sq_scalar, hQu₂, map_neg, map_one, neg_neg, mul_smul_comm]
  have hcross : (ι Q u₁ * ι Q y) * (ι Q u₂ * ι Q y) = 0 := by
    have hyu₂ : ι Q y * ι Q u₂ = -(ι Q u₂ * ι Q y) := by
      simp only [u₂, map_sub, mul_sub, sub_mul, ι_mul_swap_of_polar_zero hey,
        ι_mul_swap_of_polar_zero hfy]
      abel
    calc (ι Q u₁ * ι Q y) * (ι Q u₂ * ι Q y)
        = ι Q u₁ * (ι Q y * ι Q u₂) * ι Q y := by noncomm_ring
      _ = -(ι Q u₁ * ι Q u₂ * (ι Q y * ι Q y)) := by rw [hyu₂]; noncomm_ring
      _ = 0 := by rw [CliffordAlgebra.ι_sq_scalar, hy, map_zero, mul_zero, neg_zero]
  have hprod : (ι Q u₁ * ι Q v₁) * (ι Q u₂ * ι Q v₂) = 1 + ι Q e * ι Q y := by
    have hsum : ι Q u₁ + ι Q u₂ = (2 : R) • ι Q e := by
      simp only [u₁, u₂, map_add, map_sub, two_smul]
      abel
    rw [hfac₁, hfac₂]
    calc (1 + ⅟(2 : R) • (ι Q u₁ * ι Q y)) * (1 + ⅟(2 : R) • (ι Q u₂ * ι Q y))
        = 1 + ⅟(2 : R) • ((ι Q u₁ + ι Q u₂) * ι Q y) +
          (⅟(2 : R) * ⅟(2 : R)) • ((ι Q u₁ * ι Q y) * (ι Q u₂ * ι Q y)) := by
          simp only [add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, smul_smul,
            smul_add]
          abel
      _ = 1 + ι Q e * ι Q y := by
          rw [hcross, smul_zero, add_zero, hsum, smul_mul_assoc, smul_smul, invOf_mul_self,
            one_smul]
  exact hprod ▸ Submonoid.mul_mem _
    (CliffordAlgebra.ι_mul_ι_mem_spinGroup_of_norm_mul_norm_eq_one u₁ v₁
      (by rw [hQu₁, hQv₁, mul_one]))
    (CliffordAlgebra.ι_mul_ι_mem_spinGroup_of_norm_mul_norm_eq_one u₂ v₂
      (by rw [hQu₂, hQv₂, neg_mul_neg, mul_one]))

/-- Polarization-free, basis-free vector action of any Siegel transvection
`u = 1 + ι Q e * ι Q y ∈ spinGroup Q` for orthogonal isotropic `e, y : V`. -/
theorem siegelTransvection_vec {Q : QuadraticForm R V} {e y : V}
    (he : Q e = 0) (hy : Q y = 0) (hey : polar Q e y = 0)
    (u : spinGroup Q) (hu : (u : CliffordAlgebra Q) = 1 + ι Q e * ι Q y) (v : V) :
    spinVectorAction Q u v = v + polar Q y v • e - polar Q e v • y := by
  apply CliffordAlgebra.ι_injective Q
  rw [CliffordAlgebra.ι_spinVectorAction_apply, hu]
  have hye := ι_mul_swap_of_polar_zero hey
  have hstar : star (1 + ι Q e * ι Q y) = 1 - ι Q e * ι Q y := by
    rw [star_add, star_one, star_mul, CliffordAlgebra.star_ι, CliffordAlgebra.star_ι,
      neg_mul_neg, hye, sub_eq_add_neg]
  have hyv : ι Q y * ι Q v = polar Q y v • (1 : CliffordAlgebra Q) - ι Q v * ι Q y :=
    eq_sub_of_add_eq (by
      simpa [Algebra.algebraMap_eq_smul_one] using CliffordAlgebra.ι_mul_ι_add_swap (Q := Q) y v)
  have hve : ι Q v * ι Q e = polar Q e v • (1 : CliffordAlgebra Q) - ι Q e * ι Q v :=
    eq_sub_of_add_eq (by
      simpa [QuadraticMap.polar_comm, Algebra.algebraMap_eq_smul_one] using
        CliffordAlgebra.ι_mul_ι_add_swap (Q := Q) v e)
  have hquart : ι Q e * ι Q y * ι Q v * ι Q e * ι Q y = 0 := by
    calc ι Q e * ι Q y * ι Q v * ι Q e * ι Q y
        = ι Q e * (ι Q y * ι Q v) * ι Q e * ι Q y := by noncomm_ring
      _ = polar Q y v • ((ι Q e * ι Q e) * ι Q y) -
          ι Q e * ι Q v * (ι Q y * ι Q e) * ι Q y := by
          rw [hyv]
          simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_one]
          noncomm_ring
      _ = ι Q e * ι Q v * ι Q e * (ι Q y * ι Q y) := by
          rw [CliffordAlgebra.ι_sq_scalar, he, map_zero, zero_mul, smul_zero, zero_sub, hye]
          noncomm_ring
      _ = 0 := by rw [CliffordAlgebra.ι_sq_scalar, hy, map_zero, mul_zero]
  rw [hstar]
  calc (1 + ι Q e * ι Q y) * ι Q v * (1 - ι Q e * ι Q y)
      = ι Q v + ι Q e * (ι Q y * ι Q v) - (ι Q v * ι Q e) * ι Q y -
          ι Q e * ι Q y * ι Q v * ι Q e * ι Q y := by noncomm_ring
    _ = ι Q v + polar Q y v • ι Q e - polar Q e v • ι Q y := by
        rw [hquart, sub_zero, hyv, hve]
        simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_one, one_mul]
        noncomm_ring
    _ = ι Q (v + polar Q y v • e - polar Q e v • y) := by simp [map_sub, map_add, map_smul]

section Polarized

variable {Q : QuadraticForm R V} (P : TauCeti.SpinPolarizationData Q)

/-- Basis-free stabilization of `P.W` by any Siegel transvection `1 + ι Q e * ι Q y` with
`e ∈ P.W`, `y ∈ P.W'`, and `polar Q e y = 0`. -/
theorem siegelTransvection_W {e y : V} (heW : e ∈ P.W) (hyW' : y ∈ P.W') (hey : polar Q e y = 0)
    (u : spinGroup Q) (hu : (u : CliffordAlgebra Q) = 1 + ι Q e * ι Q y) :
    P.W.map (spinVectorAction Q u).toLinearMap ≤ P.W := by
  rintro _ ⟨x, hxW, rfl⟩
  have hpol : polar Q e x = 0 := by
    rw [QuadraticMap.polar, P.isotropic_W ⟨e + x, P.W.add_mem heW hxW⟩,
      P.isotropic_W ⟨e, heW⟩, P.isotropic_W ⟨x, hxW⟩, sub_self, sub_zero]
  change spinVectorAction Q u x ∈ P.W
  rw [siegelTransvection_vec (P.isotropic_W ⟨e, heW⟩) (P.isotropic_W' ⟨y, hyW'⟩) hey u hu x,
    hpol, zero_smul, sub_zero]
  exact P.W.add_mem hxW (P.W.smul_mem _ heW)

omit [Invertible (2 : R)] in
/-- Basis-free vacuum preservation `spinRep Q P u 1 = 1` for any Siegel transvection
`1 + ι Q e * ι Q y` with `e ∈ P.W` and `y ∈ P.W'`. -/
theorem siegelTransvection_spin1 {e y : V} (heW : e ∈ P.W) (hyW' : y ∈ P.W')
    (u : spinGroup Q) (hu : (u : CliffordAlgebra Q) = 1 + ι Q e * ι Q y) :
    TauCeti.spinRep Q P u (1 : ExteriorAlgebra R P.W) = 1 := by
  rw [TauCeti.spinRep_apply, hu, map_add, LinearMap.add_apply, map_one (TauCeti.spinAction Q P),
    Module.End.one_apply, map_mul, Module.End.mul_apply,
    TauCeti.spinAction_ι_contract P ⟨y, hyW'⟩ 1, CliffordAlgebra.contractLeft_one,
    TauCeti.spinAction_ι_wedge P ⟨e, heW⟩ 0, mul_zero, add_zero]

/-- Products of elements stabilizing `P.W` and fixing `1` inherit both properties. -/
theorem list_prod_W_and_spin1 (l : List (spinGroup Q))
    (hl : ∀ u ∈ l, P.W.map (spinVectorAction Q u).toLinearMap ≤ P.W ∧
      TauCeti.spinRep Q P u (1 : ExteriorAlgebra R P.W) = 1) :
    P.W.map (spinVectorAction Q l.prod).toLinearMap ≤ P.W ∧
      TauCeti.spinRep Q P l.prod (1 : ExteriorAlgebra R P.W) = 1 := by
  induction l with
  | nil => simp [CliffordAlgebra.spinVectorAction_one]
  | cons u l ih =>
    obtain ⟨hWu, h1u⟩ := hl u List.mem_cons_self
    obtain ⟨hWl, h1l⟩ := ih fun v hv => hl v (List.mem_cons_of_mem u hv)
    refine ⟨?_, by rw [List.prod_cons, map_mul, Module.End.mul_apply, h1l, h1u]⟩
    rw [List.prod_cons, CliffordAlgebra.spinVectorAction_mul]
    rintro _ ⟨x, hx, rfl⟩
    exact hWu ⟨_, hWl ⟨x, hx, rfl⟩, rfl⟩

section BasisSiegel

variable {κ : Type*} [Finite κ] [DecidableEq κ] (b : Module.Basis κ R P.W)

/-- Basis-indexed Siegel transvection `1 + ι Q (b i) * ι Q (P.dualBasis b j) ∈ spinGroup Q`. -/
noncomputable def siegelTransvectionElem (i j : κ) (hij : i ≠ j) : spinGroup Q :=
  ⟨1 + ι Q (b i : V) * ι Q (P.dualBasis b j : V),
    siegelTransvection_mem_spinGroup Q (b i : V) (P.dualBasis b i : V) (P.dualBasis b j : V)
      (P.isotropic_W (b i)) (P.isotropic_W' (P.dualBasis b i)) (P.isotropic_W' (P.dualBasis b j))
      (by simp) (by simp [hij])
      (by
        rw [QuadraticMap.polar, ← Submodule.coe_add,
          P.isotropic_W' (P.dualBasis b i + P.dualBasis b j),
          P.isotropic_W' (P.dualBasis b i), P.isotropic_W' (P.dualBasis b j), sub_self, sub_zero])⟩

theorem siegelTransvectionElem_W (i j : κ) (hij : i ≠ j) :
    P.W.map (spinVectorAction Q (siegelTransvectionElem P b i j hij)).toLinearMap ≤ P.W :=
  siegelTransvection_W P (b i).2 (P.dualBasis b j).2 (by simp [hij]) _ rfl

theorem siegelTransvectionElem_spin1 (i j : κ) (hij : i ≠ j) :
    TauCeti.spinRep Q P (siegelTransvectionElem P b i j hij) (1 : ExteriorAlgebra R P.W) = 1 :=
  siegelTransvection_spin1 P (b i).2 (P.dualBasis b j).2 _ rfl

theorem siegelTransvectionElem_on_basis (i j t : κ) (hij : i ≠ j) :
    spinVectorAction Q (siegelTransvectionElem P b i j hij) (b t : V) =
      (b t : V) + if t = j then (b i : V) else 0 := by
  have hit : polar Q (b i : V) (b t : V) = 0 := by
    rw [QuadraticMap.polar, ← Submodule.coe_add, P.isotropic_W (b i + b t),
      P.isotropic_W (b i), P.isotropic_W (b t), sub_self, sub_zero]
  rw [siegelTransvection_vec (P.isotropic_W (b i)) (P.isotropic_W' (P.dualBasis b j))
      (by simp [hij]) _ rfl (b t : V),
    hit, zero_smul, sub_zero, QuadraticMap.polar_comm]
  by_cases htj : t = j
  · subst htj
    simp
  · simp [htj]

end BasisSiegel

section PartitionLift

variable {k : ℕ} {d : Fin k → ℕ} (b : Module.Basis (Σ i : Fin k, Fin (d i)) R P.W)

/-- Single-block lower-shift unipotent element in `spinGroup Q` as a forward-order product
`T_0 * ⋯ * T_{d i - 2}`. -/
noncomputable def partitionBlockElem (i : Fin k) : spinGroup Q :=
  ((List.finRange (d i - 1)).map fun r =>
    siegelTransvectionElem P b ⟨i, ⟨r.1 + 1, by omega⟩⟩ ⟨i, ⟨r.1, by omega⟩⟩ (by simp)).prod

/-- Full partition unipotent spin lift realizing
`LinearMap.piMap (fun i => JordanBlock.unip R (d i))` on `P.W` with respect to `b`. -/
noncomputable def partitionSpinElem : spinGroup Q :=
  ((List.finRange k).map (partitionBlockElem P b)).prod

theorem partitionBlockElem_act (i j : Fin k) (s : Fin (d j)) :
    spinVectorAction Q (partitionBlockElem P b i) (b ⟨j, s⟩ : V) =
      (b ⟨j, s⟩ : V) +
        if h : j = i ∧ s.1 + 1 < d j then (b ⟨j, ⟨s.1 + 1, h.2⟩⟩ : V) else 0 := by
  suffices ∀ (r : ℕ) (hr : r ≤ d i - 1) (j : Fin k) (s : Fin (d j)),
      spinVectorAction Q
          (((List.finRange r).map fun t =>
            siegelTransvectionElem P b ⟨i, ⟨t.1 + 1, by omega⟩⟩ ⟨i, ⟨t.1, by omega⟩⟩
              (by simp)).prod) (b ⟨j, s⟩ : V) =
        (b ⟨j, s⟩ : V) +
          if h : j = i ∧ s.1 < r then
            (b ⟨j, ⟨s.1 + 1, by have := congrArg d h.1; omega⟩⟩ : V)
          else 0 by
    have h := this (d i - 1) le_rfl j s
    rw [partitionBlockElem, h]
    by_cases hc : j = i ∧ s.1 + 1 < d j
    · rw [dite_eq_left ⟨hc.1, by have := congrArg d hc.1; omega⟩, dite_eq_left hc]
    · rw [dite_eq_right (fun h' => hc ⟨h'.1, by have := congrArg d h'.1; omega⟩), dite_eq_right hc]
  intro r
  induction r with
  | zero => intros; simp [CliffordAlgebra.spinVectorAction_one]
  | succ r ih =>
    intro hr j s
    rw [List.finRange_succ_last, List.map_append, List.prod_append, List.map_singleton,
      List.prod_singleton, CliffordAlgebra.spinVectorAction_mul, LinearEquiv.mul_apply,
      siegelTransvectionElem_on_basis]
    simp only [List.map_map, Function.comp_def, Fin.val_castSucc, Fin.val_last]
    have hpref := ih (Nat.le_of_succ_le hr)
    by_cases hjs : (⟨j, s⟩ : Σ l : Fin k, Fin (d l)) = ⟨i, ⟨r, by omega⟩⟩
    · cases hjs
      rw [ite_eq_left rfl, map_add, hpref i ⟨r, by omega⟩, hpref i ⟨r + 1, by omega⟩]
      simp [show ¬ r + 1 < r by omega]
    · rw [ite_eq_right hjs, add_zero, hpref j s]
      by_cases hcond : j = i ∧ s.1 < r
      · rw [dite_eq_left hcond, dite_eq_left ⟨hcond.1, Nat.lt_succ_of_lt hcond.2⟩]
      · have hcond' : ¬ (j = i ∧ s.1 < r + 1) := by
          rintro ⟨rfl, hslt⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hslt with hlt | heq
          · exact hcond ⟨rfl, hlt⟩
          · exact hjs (Sigma.ext rfl (heq_of_eq (Fin.ext heq)))
        rw [dite_eq_right hcond, dite_eq_right hcond']

theorem partitionSpinElem_W_and_spin1 :
    P.W.map (spinVectorAction Q (partitionSpinElem P b)).toLinearMap ≤ P.W ∧
      TauCeti.spinRep Q P (partitionSpinElem P b) (1 : ExteriorAlgebra R P.W) = 1 :=
  list_prod_W_and_spin1 P _ fun _ hu => by
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hu
    exact list_prod_W_and_spin1 P _ fun _ hv => by
      obtain ⟨r, _, rfl⟩ := List.mem_map.mp hv
      exact ⟨siegelTransvectionElem_W P b _ _ _, siegelTransvectionElem_spin1 P b _ _ _⟩

theorem partitionSpinElem_W :
    P.W.map (spinVectorAction Q (partitionSpinElem P b)).toLinearMap ≤ P.W :=
  (partitionSpinElem_W_and_spin1 P b).1

theorem partitionSpinElem_spin1 :
    TauCeti.spinRep Q P (partitionSpinElem P b) (1 : ExteriorAlgebra R P.W) = 1 :=
  (partitionSpinElem_W_and_spin1 P b).2

theorem partitionSpinElem_intertwine :
    (sigmaBasisEquiv b).toLinearMap ∘ₗ
        spinVectorActionW P (partitionSpinElem P b) (partitionSpinElem_W P b) =
      (LinearMap.piMap fun i => JordanBlock.unip R (d i)) ∘ₗ (sigmaBasisEquiv b).toLinearMap := by
  have hlist : ∀ (l : List (Fin k)) (j : Fin k) (s : Fin (d j)), l.Nodup →
      spinVectorAction Q ((l.map (partitionBlockElem P b)).prod) (b ⟨j, s⟩ : V) =
        (b ⟨j, s⟩ : V) +
          if h : j ∈ l ∧ s.1 + 1 < d j then (b ⟨j, ⟨s.1 + 1, h.2⟩⟩ : V) else 0 := by
    intro l
    induction l with
    | nil => intros; simp [CliffordAlgebra.spinVectorAction_one]
    | cons a l ih =>
      intro j s hnd
      obtain ⟨ha, hndl⟩ := List.nodup_cons.mp hnd
      rw [List.map_cons, List.prod_cons, CliffordAlgebra.spinVectorAction_mul,
        LinearEquiv.mul_apply, ih j s hndl]
      by_cases hjl : j ∈ l
      · have hja : j ≠ a := fun h => ha (h ▸ hjl)
        by_cases hs : s.1 + 1 < d j
        · rw [dite_eq_left ⟨hjl, hs⟩, map_add, partitionBlockElem_act, partitionBlockElem_act]
          simp [hja, hs, List.mem_cons_of_mem a hjl]
        · rw [dite_eq_right (by simp [hs]), add_zero, partitionBlockElem_act]
          simp [hja, hs]
      · rw [dite_eq_right (by simp [hjl]), add_zero, partitionBlockElem_act]
        by_cases hja : j = a
        · subst hja
          by_cases hs : s.1 + 1 < d j <;> simp [hs]
        · simp [hja, hjl]
  refine b.ext fun ⟨i, s⟩ => ?_
  have hres : spinVectorActionW P (partitionSpinElem P b) (partitionSpinElem_W P b) (b ⟨i, s⟩) =
      b ⟨i, s⟩ + if h : s.1 + 1 < d i then b ⟨i, ⟨s.1 + 1, h⟩⟩ else 0 := Subtype.ext <| by
    change spinVectorAction Q (partitionSpinElem P b) (b ⟨i, s⟩ : V) = _
    rw [partitionSpinElem, hlist (List.finRange k) i s (List.nodup_finRange k)]
    by_cases hs : s.1 + 1 < d i <;> simp [hs]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
  rw [hres, map_add, sigmaBasisEquiv_basis]
  ext j t
  change Pi.single (M := fun l => Fin (d l) → R) i (Pi.single s (1 : R)) j t +
      (sigmaBasisEquiv b (if h : s.1 + 1 < d i then b ⟨i, ⟨s.1 + 1, h⟩⟩ else 0)) j t =
    (JordanBlock.unip R (d j) (Pi.single (M := fun l => Fin (d l) → R) i (Pi.single s (1 : R)) j)) t
  by_cases hji : j = i
  · subst hji
    simp only [Pi.single_eq_same, JordanBlock.unip, LinearMap.add_apply, Module.End.one_apply,
      JordanBlock.shift_single]
    split_ifs <;> simp [sigmaBasisEquiv_basis]
  · simp only [Pi.single_eq_of_ne hji, map_zero, Pi.zero_apply, zero_add]
    split_ifs <;> simp [sigmaBasisEquiv_basis, Pi.single_eq_of_ne hji]

/-- Ring-level degree-`a` exterior-power block count for `partitionSpinElem P b` matches
`piMap unip`. -/
theorem blockCount_exteriorPower_partitionSpinElem (a c : ℕ) :
    blockCount
        (exteriorPower.map a
          (spinVectorActionW P (partitionSpinElem P b) (partitionSpinElem_W P b)) - 1) c =
      blockCount
        (exteriorPower.map a (LinearMap.piMap fun i => JordanBlock.unip R (d i)) - 1) c :=
  blockCount_eq_of_equiv (exteriorPower.mapEquiv a (sigmaBasisEquiv b))
    (intertwine_sub_one_iff.mpr <| by
      rw [exteriorPower.mapEquiv_toLinearMap, ← exteriorPower.map_comp, ← exteriorPower.map_comp,
        partitionSpinElem_intertwine P b]) c

end PartitionLift

end Polarized

end RingSiegel

section FieldSeparation

variable {K V : Type*} [Field K] [Invertible (2 : K)] [AddCommGroup V] [Module K V]

/-- Unified `ε : ZMod 2`, polarization-general block count of `partitionSpinElem P b` on any
parity subrepresentation `S.toSubmodule = CliffordAlgebra.evenOdd 0 ε`. -/
theorem blockCount_subrep_partitionSpinElem {Q : QuadraticForm K V}
    (P : TauCeti.SpinPolarizationData Q) {k : ℕ} {d : Fin k → ℕ}
    (b : Module.Basis (Σ i : Fin k, Fin (d i)) K P.W)
    (S : Subrepresentation (TauCeti.spinRep Q P)) (ε : ZMod 2)
    (hS : S.toSubmodule = CliffordAlgebra.evenOdd 0 ε) (c : ℕ) :
    blockCount (S.toRepresentation (partitionSpinElem P b) - 1) c =
      ∑ a : { a : Fin ((∑ i, d i) + 1) // (a.1 : ZMod 2) = ε },
        blockCount
          (exteriorPower.map a.1.1 (LinearMap.piMap fun i => JordanBlock.unip K (d i)) - 1) c := by
  have : Module.Finite K P.W := Module.Finite.of_basis b
  have hfin : Module.finrank K P.W = ∑ i, d i := by
    rw [Module.finrank_eq_card_basis b, Fintype.card_sigma]
    simp
  rw [blockCount_subrep_sub_one P (partitionSpinElem P b) (partitionSpinElem_W P b)
    (partitionSpinElem_spin1 P b) S ε hS c]
  exact Fintype.sum_equiv (Equiv.subtypeEquiv (finCongr (by rw [hfin])) fun _ => by simp) _ _
    fun a => blockCount_exteriorPower_partitionSpinElem P b a.1.1 c

/-- Universal nilpotent Spin lift: for any `[Field K] [Invertible (2 : K)]`, any polarized space
`(Q, P)` with `[Module.Finite K P.W]`, and any nilpotent `D : Module.End K P.W`, there exists
`u : spinGroup Q` stabilizing `P.W`, fixing `1`, and restricting on `P.W` literally to `1 + D`. -/
theorem exists_spinGroup_unip_lift {Q : QuadraticForm K V}
    (P : TauCeti.SpinPolarizationData Q) [Module.Finite K P.W]
    {D : Module.End K P.W} (hD : IsNilpotent D) :
    ∃ u : spinGroup Q,
      ∃ (hW : P.W.map (spinVectorAction Q u).toLinearMap ≤ P.W),
        TauCeti.spinRep Q P u (1 : ExteriorAlgebra K P.W) = 1 ∧
        spinVectorActionW P u hW = 1 + D := by
  obtain ⟨k, d, _, e, he⟩ := JordanBlock.exists_jordanDecomposition hD.choose_spec
  let stdEquiv : (∀ i : Fin k, Fin (d i) → K) ≃ₗ[K] ((Σ i : Fin k, Fin (d i)) → K) :=
    { toFun := fun f p => f p.1 p.2
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun g i s => g ⟨i, s⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let b : Module.Basis (Σ i : Fin k, Fin (d i)) K P.W :=
    (Pi.basisFun K (Σ i : Fin k, Fin (d i))).map (stdEquiv.symm.trans e.symm)
  have hsig : (sigmaBasisEquiv b).toLinearMap = e.toLinearMap :=
    LinearMap.ext fun x => funext fun i => funext fun s => by
      simp [sigmaBasisEquiv, b, stdEquiv]
  refine ⟨partitionSpinElem P b, partitionSpinElem_W P b, partitionSpinElem_spin1 P b, ?_⟩
  have hint := partitionSpinElem_intertwine P b
  rw [hsig] at hint
  have hunip : (LinearMap.piMap fun i => JordanBlock.unip K (d i)) ∘ₗ e.toLinearMap =
      e.toLinearMap ∘ₗ (1 + D) := by
    have hpi : (LinearMap.piMap fun i => JordanBlock.unip K (d i)) =
        1 + LinearMap.piMap fun i => JordanBlock.shift K (d i) :=
      LinearMap.ext fun _ => funext fun _ => rfl
    rw [hpi, LinearMap.add_comp, LinearMap.comp_add, Module.End.one_eq_id, LinearMap.id_comp,
      Module.End.one_eq_id, LinearMap.comp_id, he]
  exact LinearMap.ext fun x => e.injective <| by
    simpa using LinearMap.congr_fun (hint.trans hunip) x

/-- Polarization-general half-spin separation criterion from an arbitrary nilpotent endomorphism
`D : Module.End K P.W` whose odd exterior powers `⋀^a (1 + D) - 1` have no `1`-blocks. -/
theorem not_nonempty_equiv_halfSpin_of_nilpotent {Q : QuadraticForm K V}
    (P : TauCeti.SpinPolarizationData Q) (hline : P.line = ⊥) [Module.Finite K P.W]
    {D : Module.End K P.W} (hD : IsNilpotent D)
    (hodd : ∀ a : ℕ, Odd a → blockCount (exteriorPower.map a (1 + D) - 1) 1 = 0) :
    ¬ Nonempty (Representation.Equiv
      (TauCeti.spinPlusSubrep P hline).toRepresentation
      (TauCeti.spinMinusSubrep P hline).toRepresentation) := by
  obtain ⟨u, hW, h1, hgW⟩ := exists_spinGroup_unip_lift P hD
  exact not_nonempty_equiv_halfSpin_of_stabilizer P hline u hW h1 (by simpa [hgW] using hodd)

/-- Polarization-general half-spin separation from any partition `d : Fin k → ℕ` summing to
`Module.finrank K P.W`. -/
theorem not_nonempty_equiv_halfSpin_of_partition {Q : QuadraticForm K V}
    (P : TauCeti.SpinPolarizationData Q) (hline : P.line = ⊥) [Module.Finite K P.W]
    {k : ℕ} (d : Fin k → ℕ) (hcard : ∑ i, d i = Module.finrank K P.W)
    (hodd : ∀ a : ℕ, Odd a →
      blockCount
        (exteriorPower.map a (LinearMap.piMap fun i => JordanBlock.unip K (d i)) - 1) 1 = 0) :
    ¬ Nonempty (Representation.Equiv
      (TauCeti.spinPlusSubrep P hline).toRepresentation
      (TauCeti.spinMinusSubrep P hline).toRepresentation) := by
  have hσ : Fintype.card (Σ i : Fin k, Fin (d i)) = Module.finrank K P.W := by
    simpa [Fintype.card_sigma] using hcard
  let b : Module.Basis (Σ i : Fin k, Fin (d i)) K P.W :=
    (Module.finBasis K P.W).reindex (Fintype.equivFinOfCardEq hσ).symm
  exact not_nonempty_equiv_halfSpin_of_stabilizer P hline (partitionSpinElem P b)
    (partitionSpinElem_W P b) (partitionSpinElem_spin1 P b) fun a ha =>
    (blockCount_exteriorPower_partitionSpinElem P b a 1).trans (hodd a ha)

end FieldSeparation

end Core.HalfSpin
