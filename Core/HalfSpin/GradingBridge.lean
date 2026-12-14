/-
Copyright (c) 2026 Spin-Jordan Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Core.ParityClosure
import ForMathlib.LinearAlgebra.ExteriorAlgebra.WedgeDuality
import ForMathlib.RingTheory.GradedAlgebra.Coarsening
import ForMathlib.RingTheory.GradedAlgebra.PiSplitting
import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.RepresentationTheory.Intertwining
import TauCeti.LinearAlgebra.CliffordAlgebra.Grading
import TauCeti.LinearAlgebra.CliffordAlgebra.Spin.Action
import TauCeti.RepresentationTheory.Spin.HalfSpin.Basic
import TauCeti.RepresentationTheory.Subrepresentation

/-!
# Exterior-Parity Grading Bridge and Spin-Action Intertwining

Connects the `ZMod 2` grading `CliffordAlgebra.evenOdd (0 : QuadraticForm R V) ε` of an exterior
algebra with its `ℕ`-grading `⋀[R]^n V` and bridges the TauCeti spin representation to
`ExteriorAlgebra.map` and `Module.End.blockCount`:
* `Core.HalfSpin.exteriorAlgebra_map_mem_evenOdd`, `Core.HalfSpin.evenOddZeroMap`,
  `Core.HalfSpin.evenOddZeroEquivExtParitySum`, `Core.HalfSpin.evenOddZeroEquivExtParitySum_map`:
  over an arbitrary `[CommRing R]` and arbitrary module `V`, instantiated directly from
  `GradedAlgebra.coarsePieceEquiv`.
* `Core.HalfSpin.blockCount_exteriorPower_zero_sub_one`: all-`c` degree-`0` block count over any
  `[CommRing R] [StrongRankCondition R]`.
* `Core.HalfSpin.blockCount_evenOdd_exteriorAlgebra_map_sub_one`: spin-free, polarization-free
  block-count sum for `evenOddZeroMap ε f - 1`.
* `Core.HalfSpin.spinRep_mul_of_stabilizes`, `Core.HalfSpin.spinRep_eq_exteriorAlgebra_map`, and
  `Core.HalfSpin.blockCount_subrep_sub_one`: multiplicative intertwining of `TauCeti.spinRep` for
  elements stabilizing `P.W`, and the resulting half-spin subrepresentation block-count formula.
-/

open LinearMap Module Module.End
open scoped DirectSum

namespace Core.HalfSpin

section ExteriorParityGrading

variable {R V W : Type*} [CommRing R]
  [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]

/-- Direct sum of the exterior powers `⋀[R]^a V` of parity `ε : ZMod 2`. -/
abbrev ExtParitySum (ε : ZMod 2) (R : Type*) [CommRing R] (V : Type*)
    [AddCommGroup V] [Module R V] : Type _ :=
  ⨁ a : { a : ℕ // (a : ZMod 2) = ε }, ↥(⋀[R]^a.1 V)

/-- Fiberwise exterior-power map on `ExtParitySum ε R V`. -/
noncomputable def extParitySumMap (ε : ZMod 2) (f : V →ₗ[R] W) :
    ExtParitySum ε R V →ₗ[R] ExtParitySum ε R W :=
  DirectSum.lmap fun a => exteriorPower.map a.1 f

/-- `ExteriorAlgebra.map f` preserves the `ZMod 2` grading `CliffordAlgebra.evenOdd 0 ε` over an
arbitrary `[CommRing R]`, instantiated from `GradedAlgebra.map_mem_coarse_of_map_mem`. -/
theorem exteriorAlgebra_map_mem_evenOdd (f : V →ₗ[R] W) {ε : ZMod 2}
    {s : ExteriorAlgebra R V} (hs : s ∈ CliffordAlgebra.evenOdd (0 : QuadraticForm R V) ε) :
    ExteriorAlgebra.map f s ∈ CliffordAlgebra.evenOdd (0 : QuadraticForm R W) ε :=
  GradedAlgebra.map_mem_coarse_of_map_mem
    (ℳ := fun n : ℕ => ⋀[R]^n V) (𝒩 := CliffordAlgebra.evenOdd (0 : QuadraticForm R V))
    (ℳ' := fun n : ℕ => ⋀[R]^n W) (𝒩' := CliffordAlgebra.evenOdd (0 : QuadraticForm R W))
    (π := (Nat.cast : ℕ → ZMod 2))
    (fun n => CliffordAlgebra.ι_range_pow_le_evenOdd n)
    (fun n => CliffordAlgebra.ι_range_pow_le_evenOdd n)
    (ExteriorAlgebra.map f).toLinearMap
    (fun n x hx => exteriorPower.coe_map f ⟨x, hx⟩ ▸ (exteriorPower.map n f ⟨x, hx⟩).2) hs

/-- Restriction of `ExteriorAlgebra.map f` to
`CliffordAlgebra.evenOdd (0 : QuadraticForm R V) ε`. -/
noncomputable def evenOddZeroMap (ε : ZMod 2) (f : V →ₗ[R] W) :
    ↥(CliffordAlgebra.evenOdd (0 : QuadraticForm R V) ε) →ₗ[R]
      ↥(CliffordAlgebra.evenOdd (0 : QuadraticForm R W) ε) :=
  (ExteriorAlgebra.map f).toLinearMap.restrict (fun _ hx => exteriorAlgebra_map_mem_evenOdd f hx)

/-- Natural linear equivalence `CliffordAlgebra.evenOdd (0 : QuadraticForm R V) ε ≃ₗ[R]
ExtParitySum ε R V` over an arbitrary `[CommRing R]` and module `V`. -/
noncomputable def evenOddZeroEquivExtParitySum (ε : ZMod 2) :
    ↥(CliffordAlgebra.evenOdd (0 : QuadraticForm R V) ε) ≃ₗ[R] ExtParitySum ε R V :=
  GradedAlgebra.coarsePieceEquiv
    (ℳ := fun n : ℕ => ⋀[R]^n V) (𝒩 := CliffordAlgebra.evenOdd (0 : QuadraticForm R V))
    (π := (Nat.cast : ℕ → ZMod 2))
    (fun n => CliffordAlgebra.ι_range_pow_le_evenOdd n) ε

/-- Naturality of `evenOddZeroEquivExtParitySum` with respect to `evenOddZeroMap`. -/
theorem evenOddZeroEquivExtParitySum_map (ε : ZMod 2) (f : V →ₗ[R] W) :
    (evenOddZeroEquivExtParitySum (R := R) (V := W) ε).toLinearMap ∘ₗ evenOddZeroMap ε f =
      extParitySumMap ε f ∘ₗ (evenOddZeroEquivExtParitySum (R := R) (V := V) ε).toLinearMap :=
  GradedAlgebra.coarsePieceEquiv_naturality
    (ℳ := fun n : ℕ => ⋀[R]^n V) (𝒩 := CliffordAlgebra.evenOdd (0 : QuadraticForm R V))
    (ℳ' := fun n : ℕ => ⋀[R]^n W) (𝒩' := CliffordAlgebra.evenOdd (0 : QuadraticForm R W))
    (π := (Nat.cast : ℕ → ZMod 2))
    (fun n => CliffordAlgebra.ι_range_pow_le_evenOdd n)
    (fun n => CliffordAlgebra.ι_range_pow_le_evenOdd n)
    (ExteriorAlgebra.map f).toLinearMap (fun n => exteriorPower.map n f)
    (fun _ v => exteriorPower.coe_map f v) ε

/-- On `⋀[R]^0 V`, `exteriorPower.map 0 f - 1` is zero and has `blockCount _ c = 1` iff `c = 1`. -/
theorem blockCount_exteriorPower_zero_sub_one [StrongRankCondition R]
    (f : Module.End R V) (c : ℕ) :
    blockCount (exteriorPower.map 0 f - 1) c = if c = 1 then 1 else 0 := by
  have hmap : exteriorPower.map 0 f = 1 := LinearMap.ext fun x =>
    (exteriorPower.zeroEquiv R V).injective <| by
      simpa using LinearMap.congr_fun (exteriorPower.zeroEquiv_naturality f) x
  rw [hmap, sub_self, blockCount_zero, (exteriorPower.zeroEquiv R V).finrank_eq,
    Module.finrank_self]

/-- Spin-free, polarization-free Jordan block count of `evenOddZeroMap ε f - 1` over any
`[Field K] [Module.Finite K V]`. -/
theorem blockCount_evenOdd_exteriorAlgebra_map_sub_one {K V : Type*} [Field K]
    [AddCommGroup V] [Module K V] [Module.Finite K V]
    (ε : ZMod 2) (f : Module.End K V) (c : ℕ) :
    blockCount (evenOddZeroMap ε f - 1) c =
      ∑ a : { a : Fin (Module.finrank K V + 1) // (a.1 : ZMod 2) = ε },
        blockCount (exteriorPower.map a.1.1 f - 1) c := by
  let α := { a : Fin (Module.finrank K V + 1) // (a.1 : ZMod 2) = ε }
  let j : α → { a : ℕ // (a : ZMod 2) = ε } := fun a => ⟨a.1.1, a.2⟩
  have hj : Function.Injective j := fun _ _ h => Subtype.ext (Fin.ext (congrArg Subtype.val h))
  have hsub : ∀ i : { a : ℕ // (a : ZMod 2) = ε },
      (∀ a, i ≠ j a) → Subsingleton ↥(⋀[K]^i.1 V) := fun i hi => by
    refine exteriorPower.subsingleton_of_finrank_lt (not_le.mp fun hle => ?_)
    exact hi ⟨⟨i.1, Nat.lt_succ_of_le hle⟩, i.2⟩ rfl
  let e := (evenOddZeroEquivExtParitySum (R := K) (V := V) ε).trans
    (DirectSum.equivPiOfSubsingleton (R := K) j hj hsub)
  let F : ∀ a : α, Module.End K ↥(⋀[K]^a.1.1 V) := fun a => exteriorPower.map a.1.1 f
  have hnat : e.toLinearMap ∘ₗ evenOddZeroMap ε f = LinearMap.piMap F ∘ₗ e.toLinearMap := by
    change ((DirectSum.equivPiOfSubsingleton (R := K) j hj hsub).toLinearMap ∘ₗ
        (evenOddZeroEquivExtParitySum (R := K) (V := V) ε).toLinearMap) ∘ₗ _ = _
    rw [LinearMap.comp_assoc, evenOddZeroEquivExtParitySum_map, ← LinearMap.comp_assoc]
    dsimp only [extParitySumMap]
    rw [DirectSum.equivPiOfSubsingleton_naturality, LinearMap.comp_assoc]
    rfl
  have he : e.toLinearMap ∘ₗ (evenOddZeroMap ε f - 1) =
      LinearMap.piMap (fun a => F a - 1) ∘ₗ e.toLinearMap := by
    rw [show LinearMap.piMap (fun a => F a - 1) = LinearMap.piMap F - 1 from
      LinearMap.ext fun _ => funext fun _ => rfl]
    exact intertwine_sub_one_iff.mpr hnat
  exact (blockCount_eq_of_equiv e he c).trans (blockCount_piMap _ c)

end ExteriorParityGrading

section SpinActionBridge

section RingSpin

variable {R V : Type*} [CommRing R] [Invertible (2 : R)] [AddCommGroup V] [Module R V]
  {Q : QuadraticForm R V} (P : TauCeti.SpinPolarizationData Q) (u : spinGroup Q)

/-- Restriction of `CliffordAlgebra.spinVectorAction Q u` to a stabilized Lagrangian `P.W`. -/
noncomputable def spinVectorActionW
    (hW : P.W.map (CliffordAlgebra.spinVectorAction Q u).toLinearMap ≤ P.W) : Module.End R P.W :=
  (CliffordAlgebra.spinVectorAction Q u).toLinearMap.restrict fun x hx => hW ⟨x, hx, rfl⟩

/-- Multiplicative intertwining law for `TauCeti.spinRep`: any `u : spinGroup Q` whose vector
action stabilizes `P.W` satisfies `spinRep u (a * b) = map (g|_{P.W}) a * spinRep u b` with no
vacuum-fixing assumption `spinRep u 1 = 1`. -/
theorem spinRep_mul_of_stabilizes
    (hW : P.W.map (CliffordAlgebra.spinVectorAction Q u).toLinearMap ≤ P.W)
    (a b : ExteriorAlgebra R P.W) :
    TauCeti.spinRep Q P u (a * b) =
      ExteriorAlgebra.map (spinVectorActionW P u hW) a * TauCeti.spinRep Q P u b := by
  let gW : Module.End R P.W := spinVectorActionW P u hW
  induction a using ExteriorAlgebra.induction generalizing b with
  | algebraMap r =>
    rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, map_smul,
      smul_mul_assoc, one_mul]
  | ι x =>
    have hmul : (u : CliffordAlgebra Q) * CliffordAlgebra.ι Q (x : V) =
        CliffordAlgebra.ι Q (gW x : V) * (u : CliffordAlgebra Q) := by
      have hvec := CliffordAlgebra.ι_spinVectorAction_apply Q u (x : V)
      calc (u : CliffordAlgebra Q) * CliffordAlgebra.ι Q (x : V)
          = (u : CliffordAlgebra Q) * CliffordAlgebra.ι Q (x : V) *
              (star (u : CliffordAlgebra Q) * (u : CliffordAlgebra Q)) := by
            rw [spinGroup.star_mul_self_of_mem u.2, mul_one]
        _ = ((u : CliffordAlgebra Q) * CliffordAlgebra.ι Q (x : V) *
              star (u : CliffordAlgebra Q)) * (u : CliffordAlgebra Q) := by
            simp [mul_assoc]
        _ = CliffordAlgebra.ι Q (gW x : V) * (u : CliffordAlgebra Q) := by
            rw [← hvec]; rfl
    rw [TauCeti.spinRep_apply, ← TauCeti.spinAction_ι_wedge P x b,
      ← Module.End.mul_apply, ← map_mul, hmul, map_mul, Module.End.mul_apply,
      TauCeti.spinAction_ι_wedge P (gW x), ← TauCeti.spinRep_apply]
    simp [ExteriorAlgebra.map, gW]
    rfl
  | mul x y ihx ihy =>
    rw [mul_assoc, ihx, ihy, map_mul, mul_assoc]
  | add x y ihx ihy =>
    rw [add_mul, map_add, map_add, add_mul, ihx, ihy]

/-- If `u : spinGroup Q` stabilizes `P.W` and fixes `1 : ExteriorAlgebra R P.W`, then
`TauCeti.spinRep Q P u` acts on `ExteriorAlgebra R P.W` as `ExteriorAlgebra.map (g|_{P.W})`. -/
theorem spinRep_eq_exteriorAlgebra_map
    (hW : P.W.map (CliffordAlgebra.spinVectorAction Q u).toLinearMap ≤ P.W)
    (h1 : TauCeti.spinRep Q P u (1 : ExteriorAlgebra R P.W) = 1) :
    TauCeti.spinRep Q P u = (ExteriorAlgebra.map (spinVectorActionW P u hW)).toLinearMap :=
  LinearMap.ext fun a => by
    have h := spinRep_mul_of_stabilizes P u hW a 1
    rw [mul_one, h1, mul_one] at h
    exact h

end RingSpin

section FieldSpin

variable {K V : Type*} [Field K] [Invertible (2 : K)] [AddCommGroup V] [Module K V]
  {Q : QuadraticForm K V} (P : TauCeti.SpinPolarizationData Q) [Module.Finite K P.W]

/-- Jordan block count of `S.toRepresentation u - 1` on any parity subrepresentation
`S.toSubmodule = CliffordAlgebra.evenOdd 0 ε` for a spin element stabilizing `P.W` and fixing
`1`. -/
theorem blockCount_subrep_sub_one (u : spinGroup Q)
    (hW : P.W.map (CliffordAlgebra.spinVectorAction Q u).toLinearMap ≤ P.W)
    (h1 : TauCeti.spinRep Q P u (1 : ExteriorAlgebra K P.W) = 1)
    (S : Subrepresentation (TauCeti.spinRep Q P)) (ε : ZMod 2)
    (hS : S.toSubmodule = CliffordAlgebra.evenOdd (0 : QuadraticForm K P.W) ε) (c : ℕ) :
    blockCount (S.toRepresentation u - 1) c =
      ∑ a : { a : Fin (Module.finrank K P.W + 1) // (a.1 : ZMod 2) = ε },
        blockCount (exteriorPower.map a.1.1 (spinVectorActionW P u hW) - 1) c := by
  have hact := spinRep_eq_exteriorAlgebra_map P u hW h1
  have he : (LinearEquiv.ofEq _ _ hS).toLinearMap ∘ₗ (S.toRepresentation u - 1) =
      (evenOddZeroMap ε (spinVectorActionW P u hW) - 1) ∘ₗ
        (LinearEquiv.ofEq _ _ hS).toLinearMap :=
    intertwine_sub_one_iff.mpr <| LinearMap.ext fun x => Subtype.ext <| by
      change TauCeti.spinRep Q P u x.1 = ExteriorAlgebra.map (spinVectorActionW P u hW) x.1
      exact LinearMap.congr_fun hact x.1
  exact (blockCount_eq_of_equiv (LinearEquiv.ofEq _ _ hS) he c).trans
    (blockCount_evenOdd_exteriorAlgebra_map_sub_one ε (spinVectorActionW P u hW) c)

/-- Polarization-general half-spin separation from any `u : spinGroup Q` stabilizing `P.W`,
fixing `1`, and having no `1`-blocks in odd exterior powers of `spinVectorActionW P u hW`. -/
theorem not_nonempty_equiv_halfSpin_of_stabilizer (hline : P.line = ⊥) (u : spinGroup Q)
    (hW : P.W.map (CliffordAlgebra.spinVectorAction Q u).toLinearMap ≤ P.W)
    (h1 : TauCeti.spinRep Q P u (1 : ExteriorAlgebra K P.W) = 1)
    (hodd : ∀ a : ℕ, Odd a →
      blockCount (exteriorPower.map a (spinVectorActionW P u hW) - 1) 1 = 0) :
    ¬ Nonempty (Representation.Equiv
      (TauCeti.spinPlusSubrep P hline).toRepresentation
      (TauCeti.spinMinusSubrep P hline).toRepresentation) := by
  rintro ⟨Φ⟩
  have hEq := blockCount_eq_of_equiv Φ.toLinearEquiv
    (intertwine_sub_one_iff.mpr (Φ.isIntertwining' u)) 1
  have hplus : 1 ≤ blockCount ((TauCeti.spinPlusSubrep P hline).toRepresentation u - 1) 1 := by
    rw [blockCount_subrep_sub_one P u hW h1 (TauCeti.spinPlusSubrep P hline) 0 rfl 1]
    have hle := Finset.single_le_sum
      (f := fun a : { a : Fin (Module.finrank K P.W + 1) // (a.1 : ZMod 2) = 0 } =>
        blockCount (exteriorPower.map a.1.1 (spinVectorActionW P u hW) - 1) 1)
      (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ (⟨⟨0, Nat.succ_pos _⟩, rfl⟩ :
        { a : Fin (Module.finrank K P.W + 1) // (a.1 : ZMod 2) = 0 }))
    simpa [blockCount_exteriorPower_zero_sub_one] using hle
  have hminus : blockCount ((TauCeti.spinMinusSubrep P hline).toRepresentation u - 1) 1 = 0 := by
    rw [blockCount_subrep_sub_one P u hW h1 (TauCeti.spinMinusSubrep P hline) 1 rfl 1]
    exact Finset.sum_eq_zero fun a _ => hodd a.1.1 (ZMod.natCast_eq_one_iff_odd.mp a.2)
  omega

end FieldSpin

end SpinActionBridge

end Core.HalfSpin
