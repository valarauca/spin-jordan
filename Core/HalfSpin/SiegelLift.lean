/-
Copyright (c) 2026 Spin-Jordan Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Core.HalfSpin.SpinRepScalar
import Mathlib.Tactic.NoncommRing
import TauCeti.LinearAlgebra.CliffordAlgebra.Spin.Basic
import TauCeti.LinearAlgebra.CliffordAlgebra.Vectors

/-!
# Siegel Transvections, Partition Spin Lifts, and Arbitrary-Nilpotent Half-Spin Separation

Constructs Siegel transvections and unipotent/nilpotent lifts in `spinGroup Q` over arbitrary
`[CommRing R] [Invertible (2 : R)]`, `Q : QuadraticForm R V`, and even or odd polarization `P`:
* `siegelTransvection_mem_spinGroup`, `siegelTransvection_vec`, `siegelTransvection_W`,
  `siegelTransvection_line`, `siegelTransvection_spin1`: basis-free membership, vector action,
  `P.W`/`P.W'` stabilization, pointwise `P.line` fixing, and vacuum preservation.
* `sigmaBasisEquiv`, `siegelTransvectionElem`, `partitionBlockElem`, `partitionSpinElem`,
  `isNilpotent_spinVectorAction_partitionSpinElem_sub_one`, `blockCount_subrep_partitionSpinElem`.
* `exists_spinGroup_unip_lift`, `exists_unipotent_halfSpinNotConjugateAt_of_nilpotent`, and
  `exists_unipotent_halfSpinNotConjugateAt_of_partition`.
-/

open LinearMap Module Module.End
open CliffordAlgebra (ι spinVectorAction)
open QuadraticMap (polar)

namespace Core.HalfSpin

section SigmaBasis

variable {R W ι : Type*} [Semiring R] [AddCommMonoid W] [Module R W] [Fintype ι] {d : ι → ℕ}
  (b : Module.Basis (Σ i : ι, Fin (d i)) R W)

/-- Coordinate equivalence `W ≃ₗ[R] ∀ i : ι, Fin (d i) → R` induced by a sigma-indexed basis over
an arbitrary `[Semiring R]` and `[Fintype ι]`. -/
noncomputable def sigmaBasisEquiv : W ≃ₗ[R] ∀ i : ι, Fin (d i) → R :=
  b.equiv (Pi.basis fun i => Pi.basisFun R (Fin (d i))) (Equiv.refl _)

@[simp]
theorem sigmaBasisEquiv_basis [DecidableEq ι] (i : ι) (s : Fin (d i)) :
    sigmaBasisEquiv b (b ⟨i, s⟩) = Pi.single i (Pi.single s (1 : R)) := by
  simp [sigmaBasisEquiv, Pi.basis_apply, Pi.basisFun_apply]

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
    simp [u₂, sub_eq_add_neg, QuadraticMap.map_add, he, hf, hef]
  have hQv₁ : Q v₁ = 1 := by
    simp [v₁, u₁, QuadraticMap.map_add, QuadraticMap.map_smul, QuadraticMap.polar_add_left,
      he, hf, hy, hef, hey, hfy]
  have hQv₂ : Q v₂ = -1 := by
    have hp : polar Q u₂ y = 0 := by
      simp [u₂, sub_eq_add_neg, QuadraticMap.polar_add_left, hey, hfy]
    simp [v₂, QuadraticMap.map_add, QuadraticMap.map_smul, hQu₂, hy, hp]
  have hfac₁ : ι Q u₁ * ι Q v₁ = 1 + ⅟(2 : R) • (ι Q u₁ * ι Q y) := by
    simp [v₁, mul_add, CliffordAlgebra.ι_sq_scalar, hQu₁]
  have hfac₂ : ι Q u₂ * ι Q v₂ = 1 + ⅟(2 : R) • (ι Q u₂ * ι Q y) := by
    simp [v₂, mul_add, CliffordAlgebra.ι_sq_scalar, hQu₂]
  have hcross : (ι Q u₁ * ι Q y) * (ι Q u₂ * ι Q y) = 0 := by
    have hyu₂ : ι Q y * ι Q u₂ = -(ι Q u₂ * ι Q y) := by
      simp only [u₂, map_sub, mul_sub, sub_mul, ι_mul_swap_of_polar_zero hey,
        ι_mul_swap_of_polar_zero hfy]
      abel
    calc (ι Q u₁ * ι Q y) * (ι Q u₂ * ι Q y)
        = -(ι Q u₁ * ι Q u₂ * (ι Q y * ι Q y)) := by
            rw [mul_assoc, ← mul_assoc (ι Q y), hyu₂]
            noncomm_ring
      _ = 0 := by rw [CliffordAlgebra.ι_sq_scalar, hy, map_zero, mul_zero, neg_zero]
  have hprod : (ι Q u₁ * ι Q v₁) * (ι Q u₂ * ι Q v₂) = 1 + ι Q e * ι Q y := by
    have hsum : ι Q u₁ + ι Q u₂ = (2 : R) • ι Q e := by
      simp only [u₁, u₂, map_add, map_sub, two_smul]
      abel
    rw [hfac₁, hfac₂]
    calc (1 + ⅟(2 : R) • (ι Q u₁ * ι Q y)) * (1 + ⅟(2 : R) • (ι Q u₂ * ι Q y))
        = 1 + ⅟(2 : R) • ((ι Q u₁ + ι Q u₂) * ι Q y) +
          (⅟(2 : R) * ⅟(2 : R)) • ((ι Q u₁ * ι Q y) * (ι Q u₂ * ι Q y)) := by
            simp only [add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm,
              smul_smul, smul_add]
            abel
      _ = 1 + ι Q e * ι Q y := by
            rw [hcross, smul_zero, add_zero, hsum, smul_mul_assoc, smul_smul, invOf_mul_self,
              one_smul]
  exact hprod ▸ Submonoid.mul_mem _
    (CliffordAlgebra.ι_mul_ι_mem_spinGroup_of_norm_mul_norm_eq_one u₁ v₁ (by simp [hQu₁, hQv₁]))
    (CliffordAlgebra.ι_mul_ι_mem_spinGroup_of_norm_mul_norm_eq_one u₂ v₂ (by simp [hQu₂, hQv₂]))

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
    simp [CliffordAlgebra.star_ι, hye, sub_eq_add_neg]
  have hswap : ∀ a b : V, ι Q a * ι Q b = polar Q a b • (1 : CliffordAlgebra Q) - ι Q b * ι Q a :=
    fun a b => eq_sub_of_add_eq (by
      simpa [Algebra.algebraMap_eq_smul_one] using CliffordAlgebra.ι_mul_ι_add_swap (Q := Q) a b)
  have hquart : ι Q e * ι Q y * ι Q v * ι Q e * ι Q y = 0 := by
    calc ι Q e * ι Q y * ι Q v * ι Q e * ι Q y
        = polar Q y v • ((ι Q e * ι Q e) * ι Q y) -
            ι Q e * ι Q v * (ι Q y * ι Q e) * ι Q y := by
            rw [mul_assoc (ι Q e), mul_assoc (ι Q e), hswap y v]
            simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc]
            noncomm_ring
      _ = ι Q e * ι Q v * ι Q e * (ι Q y * ι Q y) := by
            rw [CliffordAlgebra.ι_sq_scalar, he, map_zero, zero_mul, smul_zero, zero_sub, hye]
            noncomm_ring
      _ = 0 := by rw [CliffordAlgebra.ι_sq_scalar, hy, map_zero, mul_zero]
  rw [hstar]
  calc (1 + ι Q e * ι Q y) * ι Q v * (1 - ι Q e * ι Q y)
      = ι Q v + ι Q e * (ι Q y * ι Q v) - (ι Q v * ι Q e) * ι Q y -
          ι Q e * ι Q y * ι Q v * ι Q e * ι Q y := by noncomm_ring
    _ = ι Q (v + polar Q y v • e - polar Q e v • y) := by
          rw [hquart, sub_zero, hswap y v, hswap v e, QuadraticMap.polar_comm Q v e]
          simp only [map_sub, map_add, map_smul, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc,
            mul_one, one_mul]
          noncomm_ring

section Polarized

variable {Q : QuadraticForm R V} (P : TauCeti.SpinPolarizationData Q)

section TransvectionProps

variable {e y : V} (heW : e ∈ P.W) (hyW' : y ∈ P.W') (hey : polar Q e y = 0)
  (u : spinGroup Q) (hu : (u : CliffordAlgebra Q) = 1 + ι Q e * ι Q y)
include heW hyW' hey hu

/-- Basis-free stabilization of `P.W` and `P.W'` by any Siegel transvection `1 + ι Q e * ι Q y`
with `e ∈ P.W`, `y ∈ P.W'`, and `polar Q e y = 0`. -/
theorem siegelTransvection_W :
    P.W.map (spinVectorAction Q u).toLinearMap ≤ P.W ∧
      P.W'.map (spinVectorAction Q u).toLinearMap ≤ P.W' := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨x, hxW, rfl⟩
    change spinVectorAction Q u x ∈ P.W
    rw [siegelTransvection_vec (P.isotropic_W ⟨e, heW⟩) (P.isotropic_W' ⟨y, hyW'⟩) hey u hu x,
      P.polar_W_eq_zero ⟨e, heW⟩ ⟨x, hxW⟩, zero_smul, sub_zero]
    exact P.W.add_mem hxW (P.W.smul_mem _ heW)
  · rintro _ ⟨x, hxW', rfl⟩
    change spinVectorAction Q u x ∈ P.W'
    rw [siegelTransvection_vec (P.isotropic_W ⟨e, heW⟩) (P.isotropic_W' ⟨y, hyW'⟩) hey u hu x,
      P.polar_W'_eq_zero ⟨y, hyW'⟩ ⟨x, hxW'⟩, zero_smul, add_zero]
    exact P.W'.sub_mem hxW' (P.W'.smul_mem _ hyW')

/-- Basis-free pointwise fixing of `P.line` by any Siegel transvection `1 + ι Q e * ι Q y` with
`e ∈ P.W`, `y ∈ P.W'`, and `polar Q e y = 0`. -/
theorem siegelTransvection_line (z : P.line) :
    spinVectorAction Q u (z : V) = z := by
  rw [siegelTransvection_vec (P.isotropic_W ⟨e, heW⟩) (P.isotropic_W' ⟨y, hyW'⟩) hey u hu z,
    QuadraticMap.polar_comm Q y z, P.line_orthogonal_W' z ⟨y, hyW'⟩,
    QuadraticMap.polar_comm Q e z, P.line_orthogonal_W z ⟨e, heW⟩]
  simp

end TransvectionProps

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

/-- Products of elements stabilizing `P.W` and `P.W'`, fixing `P.line` pointwise, and fixing `1`
inherit all four properties. -/
theorem list_prod_W_line_spin1 (l : List (spinGroup Q))
    (hl : ∀ u ∈ l, P.W.map (spinVectorAction Q u).toLinearMap ≤ P.W ∧
      P.W'.map (spinVectorAction Q u).toLinearMap ≤ P.W' ∧
      (∀ z : P.line, spinVectorAction Q u (z : V) = z) ∧
      TauCeti.spinRep Q P u (1 : ExteriorAlgebra R P.W) = 1) :
    P.W.map (spinVectorAction Q l.prod).toLinearMap ≤ P.W ∧
      P.W'.map (spinVectorAction Q l.prod).toLinearMap ≤ P.W' ∧
      (∀ z : P.line, spinVectorAction Q l.prod (z : V) = z) ∧
      TauCeti.spinRep Q P l.prod (1 : ExteriorAlgebra R P.W) = 1 := by
  induction l with
  | nil => simp [CliffordAlgebra.spinVectorAction_one]
  | cons u l ih =>
    obtain ⟨hWu, hW'u, hlu, h1u⟩ := hl u List.mem_cons_self
    obtain ⟨hWl, hW'l, hll, h1l⟩ := ih fun v hv => hl v (List.mem_cons_of_mem u hv)
    rw [List.prod_cons, CliffordAlgebra.spinVectorAction_mul, map_mul]
    exact ⟨fun _ ⟨x, hx, hy⟩ => hy ▸ hWu ⟨_, hWl ⟨x, hx, rfl⟩, rfl⟩,
      fun _ ⟨x, hx, hy⟩ => hy ▸ hW'u ⟨_, hW'l ⟨x, hx, rfl⟩, rfl⟩,
      fun z => by rw [LinearEquiv.mul_apply, hll, hlu],
      by rw [Module.End.mul_apply, h1l, h1u]⟩

section BasisSiegel

variable {κ : Type*} [Finite κ] [DecidableEq κ] (b : Module.Basis κ R P.W)

/-- Basis-indexed Siegel transvection `1 + ι Q (b i) * ι Q (P.dualBasis b j) ∈ spinGroup Q`. -/
noncomputable def siegelTransvectionElem (i j : κ) (hij : i ≠ j) : spinGroup Q :=
  ⟨1 + ι Q (b i : V) * ι Q (P.dualBasis b j : V),
    siegelTransvection_mem_spinGroup Q (b i : V) (P.dualBasis b i : V) (P.dualBasis b j : V)
      (P.isotropic_W (b i)) (P.isotropic_W' (P.dualBasis b i)) (P.isotropic_W' (P.dualBasis b j))
      (by simp) (by simp [hij]) (P.polar_W'_eq_zero (P.dualBasis b i) (P.dualBasis b j))⟩

theorem siegelTransvectionElem_on_basis (i j t : κ) (hij : i ≠ j) :
    spinVectorAction Q (siegelTransvectionElem P b i j hij) (b t : V) =
      (b t : V) + if t = j then (b i : V) else 0 := by
  rw [siegelTransvection_vec (P.isotropic_W (b i)) (P.isotropic_W' (P.dualBasis b j))
      (by simp [hij]) _ rfl (b t : V),
    P.polar_W_eq_zero (b i) (b t), zero_smul, sub_zero, QuadraticMap.polar_comm]
  rcases eq_or_ne t j with rfl | htj
  · simp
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
    rw [partitionBlockElem, this (d i - 1) le_rfl j s]
    exact congrArg _ (dite_congr
      (propext ⟨fun ⟨rfl, h⟩ => ⟨rfl, by omega⟩, fun ⟨rfl, h⟩ => ⟨rfl, by omega⟩⟩)
      (fun _ => rfl) (fun _ => rfl))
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
      refine congrArg _ (dite_congr (propext ?_) (fun _ => rfl) (fun _ => rfl))
      refine ⟨fun h => ⟨h.1, Nat.lt_succ_of_lt h.2⟩, fun ⟨hji, hslt⟩ => ⟨hji, ?_⟩⟩
      subst hji
      exact lt_of_le_of_ne (Nat.lt_succ_iff.mp hslt) fun heq =>
        hjs (Sigma.ext rfl (heq_of_eq (Fin.ext heq)))

theorem partitionSpinElem_W_line_spin1 :
    P.W.map (spinVectorAction Q (partitionSpinElem P b)).toLinearMap ≤ P.W ∧
      P.W'.map (spinVectorAction Q (partitionSpinElem P b)).toLinearMap ≤ P.W' ∧
      (∀ z : P.line, spinVectorAction Q (partitionSpinElem P b) (z : V) = z) ∧
      TauCeti.spinRep Q P (partitionSpinElem P b) (1 : ExteriorAlgebra R P.W) = 1 :=
  list_prod_W_line_spin1 P _ fun _ hu => by
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hu
    exact list_prod_W_line_spin1 P _ fun _ hv => by
      obtain ⟨r, _, rfl⟩ := List.mem_map.mp hv
      exact ⟨(siegelTransvection_W P (b _).2 (P.dualBasis b _).2 (by simp) _ rfl).1,
        (siegelTransvection_W P (b _).2 (P.dualBasis b _).2 (by simp) _ rfl).2,
        siegelTransvection_line P (b _).2 (P.dualBasis b _).2 (by simp) _ rfl,
        siegelTransvection_spin1 P (b _).2 (P.dualBasis b _).2 _ rfl⟩

theorem partitionSpinElem_W :
    P.W.map (spinVectorAction Q (partitionSpinElem P b)).toLinearMap ≤ P.W :=
  (partitionSpinElem_W_line_spin1 P b).1

/-- Action of a duplicate-free list product of block unipotents on any basis vector `b ⟨j, s⟩`. -/
theorem partitionBlockElem_list_prod_act (l : List (Fin k)) (hnd : l.Nodup) (j : Fin k)
    (s : Fin (d j)) :
    spinVectorAction Q ((l.map (partitionBlockElem P b)).prod) (b ⟨j, s⟩ : V) =
      (b ⟨j, s⟩ : V) +
        if h : j ∈ l ∧ s.1 + 1 < d j then (b ⟨j, ⟨s.1 + 1, h.2⟩⟩ : V) else 0 := by
  induction l with
  | nil => simp [CliffordAlgebra.spinVectorAction_one]
  | cons a l ih =>
    obtain ⟨ha, hndl⟩ := List.nodup_cons.mp hnd
    rw [List.map_cons, List.prod_cons, CliffordAlgebra.spinVectorAction_mul,
      LinearEquiv.mul_apply, ih hndl]
    by_cases hja : j = a
    · subst hja
      rw [dite_eq_right (fun h => ha h.1), add_zero, partitionBlockElem_act]
      simp
    · simp only [map_add, apply_dite (spinVectorAction Q (partitionBlockElem P b a)),
        partitionBlockElem_act, hja, false_and, ↓reduceDIte, add_zero, map_zero,
        List.mem_cons, false_or]

theorem partitionSpinElem_intertwine :
    (sigmaBasisEquiv b).toLinearMap ∘ₗ
        spinVectorActionW P (partitionSpinElem P b) (partitionSpinElem_W P b) =
      (LinearMap.piMap fun i => JordanBlock.unip R (d i)) ∘ₗ (sigmaBasisEquiv b).toLinearMap := by
  refine b.ext fun ⟨i, s⟩ => ?_
  have hres : spinVectorActionW P (partitionSpinElem P b) (partitionSpinElem_W P b) (b ⟨i, s⟩) =
      b ⟨i, s⟩ + if h : s.1 + 1 < d i then b ⟨i, ⟨s.1 + 1, h⟩⟩ else 0 := Subtype.ext <| by
    simpa [spinVectorActionW, partitionSpinElem, apply_dite Subtype.val] using
      partitionBlockElem_list_prod_act P b (List.finRange k) (List.nodup_finRange k) i s
  have hpi : ∀ v : Fin (d i) → R, (LinearMap.piMap fun j => JordanBlock.unip R (d j))
      (Pi.single (M := fun l => Fin (d l) → R) i v) =
      Pi.single (M := fun l => Fin (d l) → R) i (JordanBlock.unip R (d i) v) := fun v =>
    funext fun j => by rcases eq_or_ne j i with rfl | hji <;> simp [*]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, hres, map_add,
    sigmaBasisEquiv_basis, apply_dite (sigmaBasisEquiv b), map_zero]
  rw [hpi]
  simp only [JordanBlock.unip, LinearMap.add_apply, Module.End.one_apply,
    JordanBlock.shift_single, apply_dite (Pi.single (M := fun l => Fin (d l) → R) i),
    Pi.single_zero, Pi.single_add]

/-- Full-space vector unipotency of `partitionSpinElem P b` over any `[CommRing R]
[Invertible (2 : R)]` and any (even or odd) polarization `P`. -/
theorem isNilpotent_spinVectorAction_partitionSpinElem_sub_one :
    IsNilpotent ((spinVectorAction Q (partitionSpinElem P b)).toLinearMap - 1) := by
  refine isNilpotent_sub_one_of_stabilizes P
    (spinVectorAction Q (partitionSpinElem P b)).toLinearMap
    (fun a b' => by
      simp only [QuadraticMap.polar, LinearEquiv.coe_toLinearMap, ← map_add,
        CliffordAlgebra.spinVectorAction_map_app])
    (partitionSpinElem_W P b)
    (fun z => by
      rw [LinearEquiv.coe_toLinearMap, (partitionSpinElem_W_line_spin1 P b).2.2.1 z, sub_self]
      exact P.W.zero_mem) ?_
  refine (isNilpotent_iff_of_equiv (sigmaBasisEquiv b)
      (intertwine_sub_one_iff.mpr (partitionSpinElem_intertwine P b))).mpr ?_
  rw [show LinearMap.piMap (fun i => JordanBlock.unip R (d i)) - 1 =
      LinearMap.piMap (fun i => JordanBlock.shift R (d i)) from
      LinearMap.ext fun _ => funext fun _ => by simp [JordanBlock.unip, add_sub_cancel_left]]
  exact ⟨∑ i, d i, Core.piMap_shift_pow_eq_zero fun i =>
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)⟩

/-- Ring-level degree-`a` exterior-power block count for `partitionSpinElem P b` matches
`piMap unip`. -/
theorem blockCount_exteriorPower_partitionSpinElem (a c : ℕ) :
    blockCount (exteriorPower.map a
        (spinVectorActionW P (partitionSpinElem P b) (partitionSpinElem_W P b)) - 1) c =
      blockCount (exteriorPower.map a (LinearMap.piMap fun i => JordanBlock.unip R (d i)) - 1) c :=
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
    simpa [Fintype.card_sigma] using Module.finrank_eq_card_basis b
  rw [blockCount_subrep_sub_one P (partitionSpinElem P b) (partitionSpinElem_W P b)
    (partitionSpinElem_W_line_spin1 P b).2.2.2 S ε hS c]
  exact Fintype.sum_equiv (Equiv.subtypeEquiv (finCongr (by rw [hfin])) fun _ => by simp) _ _
    fun a => blockCount_exteriorPower_partitionSpinElem P b a.1.1 c

/-- Universal nilpotent Spin lift: for any `[Field K] [Invertible (2 : K)]`, any polarized space
`(Q, P)` (even or odd) with `[Module.Finite K P.W]`, and any nilpotent `D : Module.End K P.W`,
there exists a full-space unipotent `u : spinGroup Q` stabilizing `P.W` and `P.W'`, fixing
`P.line` pointwise and `1 : ExteriorAlgebra K P.W`, restricting on `P.W` to `1 + D`, and having
full-space block counts `2 * blockCount D c + if c = 1 then finrank K P.line else 0`. -/
theorem exists_spinGroup_unip_lift {Q : QuadraticForm K V}
    (P : TauCeti.SpinPolarizationData Q) [Module.Finite K P.W]
    {D : Module.End K P.W} (hD : IsNilpotent D) :
    ∃ u : spinGroup Q,
      IsNilpotent ((spinVectorAction Q u).toLinearMap - 1) ∧
      ∃ (hW : P.W.map (spinVectorAction Q u).toLinearMap ≤ P.W),
        P.W'.map (spinVectorAction Q u).toLinearMap ≤ P.W' ∧
        (∀ z : P.line, spinVectorAction Q u (z : V) = z) ∧
        TauCeti.spinRep Q P u (1 : ExteriorAlgebra K P.W) = 1 ∧
        spinVectorActionW P u hW = 1 + D ∧
        ∀ c, blockCount ((spinVectorAction Q u).toLinearMap - 1) c =
          2 * blockCount D c + if c = 1 then Module.finrank K P.line else 0 := by
  obtain ⟨k, d, _, e, he⟩ := JordanBlock.exists_jordanDecomposition hD.choose_spec
  let b : Module.Basis (Σ i : Fin k, Fin (d i)) K P.W :=
    (Pi.basis fun i : Fin k => Pi.basisFun K (Fin (d i))).map e.symm
  have hsig : (sigmaBasisEquiv b).toLinearMap = e.toLinearMap :=
    b.ext fun ⟨i, s⟩ => by
      simp only [LinearEquiv.coe_toLinearMap, sigmaBasisEquiv_basis]
      simp [b, Pi.basis_apply, Pi.basisFun_apply]
  have hgW : spinVectorActionW P (partitionSpinElem P b) (partitionSpinElem_W P b) = 1 + D :=
    LinearMap.ext fun x => e.injective <| by
      have h1 := LinearMap.congr_fun (hsig ▸ partitionSpinElem_intertwine P b) x
      have h2 := LinearMap.congr_fun he x
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at h1 h2
      rw [h1, LinearMap.add_apply, Module.End.one_apply, map_add, h2]
      rfl
  obtain ⟨hW, hW', hL, h1⟩ := partitionSpinElem_W_line_spin1 P b
  refine ⟨partitionSpinElem P b, isNilpotent_spinVectorAction_partitionSpinElem_sub_one P b,
    hW, hW', hL, h1, hgW, fun c => ?_⟩
  have hpolar : ∀ a b' : V,
      polar Q ((spinVectorAction Q (partitionSpinElem P b)).toLinearMap a)
        ((spinVectorAction Q (partitionSpinElem P b)).toLinearMap b') = polar Q a b' :=
    fun a b' => by simp [polar, ← map_add, CliffordAlgebra.spinVectorAction_map_app]
  rw [blockCount_of_stabilizes_both P _ hpolar hW hW' c]
  have hL_eq : (spinVectorAction Q (partitionSpinElem P b)).toLinearMap.restrict
      (fun _ hz => line_map_le_of_stabilizes P _ hpolar hW hW' ⟨_, hz, rfl⟩) - 1 = 0 :=
    LinearMap.ext fun z => Subtype.ext <| by
      change spinVectorAction Q (partitionSpinElem P b) (z : V) - (z : V) = 0
      rw [hL z, sub_self]
  change 2 * blockCount (spinVectorActionW P (partitionSpinElem P b) hW - 1) c + _ = _
  rw [hgW, add_sub_cancel_left, hL_eq, blockCount_zero]

/-- Polarization-general single-element `⟨u⟩`-separation from an arbitrary nilpotent endomorphism
`D : Module.End K P.W` whose odd exterior powers `⋀^a (1 + D) - 1` have no `1`-blocks, exposing
the full-space unipotent witness `u : spinGroup Q`. -/
theorem exists_unipotent_halfSpinNotConjugateAt_of_nilpotent {Q : QuadraticForm K V}
    (P : TauCeti.SpinPolarizationData Q) (hline : P.line = ⊥) [Module.Finite K P.W]
    {D : Module.End K P.W} (hD : IsNilpotent D)
    (hodd : ∀ a : ℕ, Odd a → blockCount (exteriorPower.map a (1 + D) - 1) 1 = 0) :
    ∃ u : spinGroup Q,
      IsNilpotent ((spinVectorAction Q u).toLinearMap - 1) ∧
      (∃ (hW : P.W.map (spinVectorAction Q u).toLinearMap ≤ P.W),
        TauCeti.spinRep Q P u (1 : ExteriorAlgebra K P.W) = 1 ∧
        spinVectorActionW P u hW = 1 + D) ∧
      HalfSpinNotConjugateAt P hline u := by
  obtain ⟨u, hunip, hW, _, _, h1, hgW, _⟩ := exists_spinGroup_unip_lift P hD
  exact ⟨u, hunip, ⟨hW, h1, hgW⟩,
    halfSpinNotConjugateAt_of_stabilizer P hline u hW h1 (by simpa [hgW] using hodd)⟩

/-- Polarization-general single-element `⟨u⟩`-separation from any partition `d : Fin k → ℕ` summing
to `Module.finrank K P.W`, returning `ExistsUnipHalfSpinSeparatedOn P hline d`. -/
theorem exists_unipotent_halfSpinNotConjugateAt_of_partition {Q : QuadraticForm K V}
    (P : TauCeti.SpinPolarizationData Q) (hline : P.line = ⊥) [Module.Finite K P.W]
    {k : ℕ} (d : Fin k → ℕ) (hcard : ∑ i, d i = Module.finrank K P.W)
    (hodd : ∀ a : ℕ, Odd a →
      blockCount
        (exteriorPower.map a (LinearMap.piMap fun i => JordanBlock.unip K (d i)) - 1) 1 = 0) :
    ExistsUnipHalfSpinSeparatedOn P hline d := by
  let b : Module.Basis (Σ i : Fin k, Fin (d i)) K P.W :=
    (Module.finBasis K P.W).reindex
      (Fintype.equivFinOfCardEq (by simpa [Fintype.card_sigma] using hcard)).symm
  exact ⟨partitionSpinElem P b, isNilpotent_spinVectorAction_partitionSpinElem_sub_one P b,
    ⟨partitionSpinElem_W P b, sigmaBasisEquiv b, partitionSpinElem_intertwine P b⟩,
    halfSpinNotConjugateAt_of_stabilizer P hline (partitionSpinElem P b)
      (partitionSpinElem_W P b) (partitionSpinElem_W_line_spin1 P b).2.2.2 fun a ha =>
        (blockCount_exteriorPower_partitionSpinElem P b a 1).trans (hodd a ha)⟩

end FieldSeparation

end Core.HalfSpin
