/-
Copyright (c) 2026 Spin-Jordan Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Core.ParityClosure
import ForMathlib.LinearAlgebra.End.DualLayer
import ForMathlib.LinearAlgebra.ExteriorAlgebra.WedgeDuality
import ForMathlib.RingTheory.GradedAlgebra.Coarsening
import ForMathlib.RingTheory.GradedAlgebra.PiSplitting
import Mathlib.LinearAlgebra.ExteriorPower.Basis
import TauCeti.LinearAlgebra.CliffordAlgebra.Grading
import TauCeti.LinearAlgebra.CliffordAlgebra.Spin.Action
import TauCeti.RepresentationTheory.Spin.HalfSpin.Basic
import TauCeti.RepresentationTheory.Subrepresentation

/-!
# Exterior-Parity Grading Bridge and Spin-Action Intertwining

Connects the `ZMod 2` grading `CliffordAlgebra.evenOdd (0 : QuadraticForm R V) ε` of an exterior
algebra with its `ℕ`-grading `⋀[R]^n V` and bridges the TauCeti spin representation to
`ExteriorAlgebra.map` and `Module.End.blockCount`:
* `evenOddZeroMap`, `evenOddZeroEquiv`, `evenOddZeroEquivExtParitySum`, `evenOddZeroEquivPi`,
  `finrank_evenOdd_zero`, `blockCount_exteriorPower_zero_sub_one`,
  `blockCount_evenOdd_exteriorAlgebra_map_sub_one`, `blockCount_evenOdd_zero_ne_one`, and
  `extParitySumMap_not_conjugate_of_blockCount_ne`.
* `HalfSpinNotConjugateAt`, `halfSpinNotConjugateAt_of_blockCount_ne`,
  `halfSpinNotConjugateAt_one_iff`, and `isNilpotent_sub_one_of_stabilizes`.
* `spinGroup_mul_ι`, `spinRep_mul_of_stabilizes`, `spinRep_eq_exteriorAlgebra_map`,
  `ExistsUnipHalfSpinSeparatedOn`, `blockCount_subrep_sub_one`, and
  `halfSpinNotConjugateAt_of_stabilizer`.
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

/-- Functoriality of `evenOddZeroMap` with respect to composition of linear maps. -/
theorem evenOddZeroMap_comp {U : Type*} [AddCommGroup U] [Module R U]
    (ε : ZMod 2) (g : W →ₗ[R] U) (f : V →ₗ[R] W) :
    evenOddZeroMap ε g ∘ₗ evenOddZeroMap ε f = evenOddZeroMap ε (g ∘ₗ f) :=
  LinearMap.ext fun x => Subtype.ext <| by
    change ExteriorAlgebra.map g (ExteriorAlgebra.map f x.1) = ExteriorAlgebra.map (g ∘ₗ f) x.1
    rw [← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map]

/-- Linear equivalence on `CliffordAlgebra.evenOdd (0 : QuadraticForm R V) ε` induced by
`e : V ≃ₗ[R] W` over an arbitrary `[CommRing R]`. -/
noncomputable def evenOddZeroEquiv (ε : ZMod 2) (e : V ≃ₗ[R] W) :
    ↥(CliffordAlgebra.evenOdd (0 : QuadraticForm R V) ε) ≃ₗ[R]
      ↥(CliffordAlgebra.evenOdd (0 : QuadraticForm R W) ε) :=
  LinearEquiv.ofLinearMap (evenOddZeroMap ε e.toLinearMap) (evenOddZeroMap ε e.symm.toLinearMap)
    (by
      rw [evenOddZeroMap_comp, LinearEquiv.comp_coe, LinearEquiv.symm_trans_self]
      exact LinearMap.ext fun x => Subtype.ext <| by
        change ExteriorAlgebra.map LinearMap.id x.1 = x.1; simp)
    (by
      rw [evenOddZeroMap_comp, LinearEquiv.comp_coe, LinearEquiv.self_trans_symm]
      exact LinearMap.ext fun x => Subtype.ext <| by
        change ExteriorAlgebra.map LinearMap.id x.1 = x.1; simp)

/-- Naturality of `evenOddZeroEquiv` with respect to intertwined endomorphisms. -/
theorem evenOddZeroEquiv_map (ε : ZMod 2) (e : V ≃ₗ[R] W)
    {f : Module.End R V} {g : Module.End R W}
    (he : e.toLinearMap ∘ₗ f = g ∘ₗ e.toLinearMap) :
    (evenOddZeroEquiv ε e).toLinearMap ∘ₗ evenOddZeroMap ε f =
      evenOddZeroMap ε g ∘ₗ (evenOddZeroEquiv ε e).toLinearMap := by
  change evenOddZeroMap ε e.toLinearMap ∘ₗ evenOddZeroMap ε f =
    evenOddZeroMap ε g ∘ₗ evenOddZeroMap ε e.toLinearMap
  rw [evenOddZeroMap_comp, he, ← evenOddZeroMap_comp]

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
    (ℳ := fun n : ℕ => ⋀[R]^n V) (ℳ' := fun n : ℕ => ⋀[R]^n W)
    (fun n => CliffordAlgebra.ι_range_pow_le_evenOdd n)
    (fun n => CliffordAlgebra.ι_range_pow_le_evenOdd n)
    (ExteriorAlgebra.map f).toLinearMap (fun n => exteriorPower.map n f)
    (fun _ v => exteriorPower.coe_map f v) ε

/-- Spin-free exterior-parity non-conjugacy from any `blockCount` disparity between
`evenOddZeroMap 0 f - 1` and `evenOddZeroMap 1 f - 1`, over an arbitrary `[CommRing R]` and
arbitrary `[Module R V]`. -/
theorem extParitySumMap_not_conjugate_of_blockCount_ne {f : Module.End R V} {c : ℕ}
    (hne : blockCount (evenOddZeroMap 0 f - 1) c ≠ blockCount (evenOddZeroMap 1 f - 1) c) :
    ¬ ∃ e : ExtParitySum 0 R V ≃ₗ[R] ExtParitySum 1 R V,
        e.toLinearMap ∘ₗ extParitySumMap 0 f = extParitySumMap 1 f ∘ₗ e.toLinearMap := by
  rintro ⟨e, he⟩
  let e' := (evenOddZeroEquivExtParitySum (R := R) (V := V) 0).trans
    (e.trans (evenOddZeroEquivExtParitySum (R := R) (V := V) 1).symm)
  have he' : e'.toLinearMap ∘ₗ evenOddZeroMap 0 f = evenOddZeroMap 1 f ∘ₗ e'.toLinearMap :=
    trans_intertwine (evenOddZeroEquivExtParitySum_map 0 f)
      (trans_intertwine he (symm_comp_eq_comp_symm (evenOddZeroEquivExtParitySum_map 1 f)))
  exact hne (blockCount_eq_of_equiv e' (intertwine_sub_one_iff.mpr he') c)

/-- On `⋀[R]^0 V`, `exteriorPower.map 0 f - 1` is zero and has `blockCount _ c = 1` iff `c = 1`. -/
theorem blockCount_exteriorPower_zero_sub_one [StrongRankCondition R]
    (f : Module.End R V) (c : ℕ) :
    blockCount (exteriorPower.map 0 f - 1) c = if c = 1 then 1 else 0 := by
  have hmap : exteriorPower.map 0 f = 1 := LinearMap.ext fun x =>
    (exteriorPower.zeroEquiv R V).injective <| by
      simpa using LinearMap.congr_fun (exteriorPower.zeroEquiv_naturality f) x
  rw [show exteriorPower.map 0 f - 1 = 0 from LinearMap.ext fun x => by simp [hmap],
    blockCount_zero, (exteriorPower.zeroEquiv R V).finrank_eq, Module.finrank_self]

/-- Natural linear equivalence `CliffordAlgebra.evenOdd (0 : QuadraticForm R V) ε ≃ₗ[R]
∀ a, ⋀[R]^a V` over any `[CommRing R]` and finite free module `V`. -/
noncomputable def evenOddZeroEquivPi [Module.Free R V] [Module.Finite R V] (ε : ZMod 2) :
    ↥(CliffordAlgebra.evenOdd (0 : QuadraticForm R V) ε) ≃ₗ[R]
      ∀ a : { a : Fin (Module.finrank R V + 1) // (a.1 : ZMod 2) = ε }, ↥(⋀[R]^a.1.1 V) :=
  let j : { a : Fin (Module.finrank R V + 1) // (a.1 : ZMod 2) = ε } →
      { a : ℕ // (a : ZMod 2) = ε } := fun a => ⟨a.1.1, a.2⟩
  (evenOddZeroEquivExtParitySum (R := R) (V := V) ε).trans <|
    DirectSum.equivPiOfSubsingleton (R := R) j
      (show Function.Injective j from fun _ _ h => Subtype.ext (Fin.ext (congrArg Subtype.val h)))
      fun i hi => exteriorPower.subsingleton_of_finrank_lt (not_le.mp fun hle =>
        hi ⟨⟨i.1, Nat.lt_succ_of_le hle⟩, i.2⟩ rfl)

/-- Exact rank of the even/odd half-spin model `CliffordAlgebra.evenOdd (0 : QuadraticForm R V) ε`
over any `[CommRing R] [Nontrivial R]` and finite free `V`: `1`/`0` when `finrank R V = 0`, and
`2 ^ (finrank R V - 1)` for both parities `ε : ZMod 2` whenever `finrank R V ≥ 1`. -/
theorem finrank_evenOdd_zero [Nontrivial R] [Module.Free R V] [Module.Finite R V] (ε : ZMod 2) :
    Module.finrank R ↥(CliffordAlgebra.evenOdd (0 : QuadraticForm R V) ε) =
      if Module.finrank R V = 0 then (if ε = 0 then 1 else 0)
      else 2 ^ (Module.finrank R V - 1) := by
  have : StrongRankCondition R := commRing_strongRankCondition R
  let b := (Pi.basis fun a : { a : Fin (Module.finrank R V + 1) // (a.1 : ZMod 2) = ε } =>
      (Module.finBasis R V).exteriorPower a.1.1).map (evenOddZeroEquivPi (R := R) (V := V) ε).symm
  let eIdx : (Σ a : { a : Fin (Module.finrank R V + 1) // (a.1 : ZMod 2) = ε },
        Set.powersetCard (Fin (Module.finrank R V)) a.1.1) ≃
      { s : Finset (Fin (Module.finrank R V)) // (s.card : ZMod 2) = ε } :=
    { toFun := fun ⟨a, s⟩ => ⟨s.1, by rw [Set.powersetCard.mem_iff.mp s.2]; exact a.2⟩
      invFun := fun ⟨s, hs⟩ => ⟨⟨⟨s.card, Nat.lt_succ_of_le (by simpa using s.card_le_univ)⟩, hs⟩,
        ⟨s, Set.powersetCard.mem_iff.mpr rfl⟩⟩
      left_inv := fun ⟨⟨⟨_, _⟩, _⟩, ⟨_, hs⟩⟩ => by cases Set.powersetCard.mem_iff.mp hs; rfl
      right_inv := fun ⟨_, _⟩ => rfl }
  rw [Module.finrank_eq_card_basis b, Fintype.card_congr eIdx]
  generalize Module.finrank R V = n
  rcases n with _ | m
  · simp only [↓reduceIte]
    fin_cases ε <;> decide
  · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
    let tog (s : Finset (Fin (m + 1))) := if 0 ∈ s then s.erase 0 else insert 0 s
    have hinv (s) : tog (tog s) = s := by
      by_cases h : 0 ∈ s <;> simp [tog, h]
    have hpar (s) : ((tog s).card : ZMod 2) = (s.card : ZMod 2) + 1 := by
      by_cases h : 0 ∈ s
      · rw [show tog s = s.erase 0 from ite_eq_left h, ← Finset.card_erase_add_one h,
          Nat.cast_add, Nat.cast_one, add_assoc]
        simp [show (1 : ZMod 2) + 1 = 0 by decide]
      · rw [show tog s = insert 0 s from ite_eq_right h, Finset.card_insert_of_notMem h,
          Nat.cast_add, Nat.cast_one]
    have hbij : Fintype.card { s : Finset (Fin (m + 1)) // (s.card : ZMod 2) = ε } =
        Fintype.card { s : Finset (Fin (m + 1)) // ¬ (s.card : ZMod 2) = ε } :=
      Fintype.card_congr
        { toFun := fun ⟨s, hs⟩ =>
            ⟨tog s, by rw [hpar, hs]; exact (by decide : ∀ x : ZMod 2, x + 1 ≠ x) ε⟩
          invFun := fun ⟨s, hs⟩ =>
            ⟨tog s, by rw [hpar]; exact (by decide : ∀ x y : ZMod 2, x ≠ y → x + 1 = y) _ _ hs⟩
          left_inv := fun ⟨s, _⟩ => Subtype.ext (hinv s)
          right_inv := fun ⟨s, _⟩ => Subtype.ext (hinv s) }
    have hsum := Fintype.card_subtype_compl (fun s : Finset (Fin (m + 1)) => (s.card : ZMod 2) = ε)
    rw [Fintype.card_finset, Fintype.card_fin, pow_succ'] at hsum
    omega

/-- Spin-free, polarization-free Jordan block count of `evenOddZeroMap ε f - 1` over any
`[Field K] [Module.Finite K V]`. -/
theorem blockCount_evenOdd_exteriorAlgebra_map_sub_one {K V : Type*} [Field K]
    [AddCommGroup V] [Module K V] [Module.Finite K V]
    (ε : ZMod 2) (f : Module.End K V) (c : ℕ) :
    blockCount (evenOddZeroMap ε f - 1) c =
      ∑ a : { a : Fin (Module.finrank K V + 1) // (a.1 : ZMod 2) = ε },
        blockCount (exteriorPower.map a.1.1 f - 1) c := by
  let e := evenOddZeroEquivPi (R := K) (V := V) ε
  let F : ∀ a : { a : Fin (Module.finrank K V + 1) // (a.1 : ZMod 2) = ε },
      Module.End K ↥(⋀[K]^a.1.1 V) := fun a => exteriorPower.map a.1.1 f
  have hnat : e.toLinearMap ∘ₗ evenOddZeroMap ε f = LinearMap.piMap F ∘ₗ e.toLinearMap := by
    dsimp only [e, evenOddZeroEquivPi]
    rw [← LinearEquiv.comp_coe, LinearMap.comp_assoc, evenOddZeroEquivExtParitySum_map,
      ← LinearMap.comp_assoc]
    dsimp only [extParitySumMap]
    rw [DirectSum.equivPiOfSubsingleton_naturality, LinearMap.comp_assoc]
  have he : e.toLinearMap ∘ₗ (evenOddZeroMap ε f - 1) =
      LinearMap.piMap (fun a => F a - 1) ∘ₗ e.toLinearMap := by
    rw [show LinearMap.piMap (fun a => F a - 1) = LinearMap.piMap F - 1 from
      LinearMap.ext fun _ => funext fun _ => rfl]
    exact intertwine_sub_one_iff.mpr hnat
  exact (blockCount_eq_of_equiv e he c).trans (blockCount_piMap _ c)

/-- Spin-free `1`-block count disparity between even and odd exterior powers when all odd exterior
powers of `f` have no `1`-blocks. -/
theorem blockCount_evenOdd_zero_ne_one {K V : Type*} [Field K]
    [AddCommGroup V] [Module K V] [Module.Finite K V] {f : Module.End K V}
    (hodd : ∀ a : ℕ, Odd a → blockCount (exteriorPower.map a f - 1) 1 = 0) :
    blockCount (evenOddZeroMap 0 f - 1) 1 ≠ blockCount (evenOddZeroMap 1 f - 1) 1 := by
  have hplus : 1 ≤ blockCount (evenOddZeroMap 0 f - 1) 1 := by
    rw [blockCount_evenOdd_exteriorAlgebra_map_sub_one 0 f 1]
    have hle := Finset.single_le_sum
      (f := fun a : { a : Fin (Module.finrank K V + 1) // (a.1 : ZMod 2) = 0 } =>
        blockCount (exteriorPower.map a.1.1 f - 1) 1)
      (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ (⟨⟨0, Nat.succ_pos _⟩, rfl⟩ :
        { a : Fin (Module.finrank K V + 1) // (a.1 : ZMod 2) = 0 }))
    simpa [blockCount_exteriorPower_zero_sub_one] using hle
  have hminus : blockCount (evenOddZeroMap 1 f - 1) 1 = 0 := by
    rw [blockCount_evenOdd_exteriorAlgebra_map_sub_one 1 f 1]
    exact Finset.sum_eq_zero fun a _ => hodd a.1.1 (ZMod.natCast_eq_one_iff_odd.mp a.2)
  omega

end ExteriorParityGrading

section SpinActionBridge

section RingPolarized

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
  {Q : QuadraticForm R V} (P : TauCeti.SpinPolarizationData Q)

/-- Single-element `⟨u⟩`-separation of the half-spin subrepresentations `S⁺` and `S⁻` of
`TauCeti.spinRep Q P`: there is no `R`-linear equivalence `S⁺ ≃ₗ[R] S⁻` intertwining the action of
`u : spinGroup Q`. Over an even polarization with `finrank P.W = 0`, `dim S⁺ = 1 ≠ 0 = dim S⁻` so
separation holds by dimension; for `finrank P.W ≥ 1`, `dim S⁺ = dim S⁻ = 2 ^ (finrank P.W - 1)` is
equidimensional and `HalfSpinNotConjugateAt P hline 1` is false. -/
def HalfSpinNotConjugateAt (hline : P.line = ⊥) (u : spinGroup Q) : Prop :=
  ¬ ∃ e : ↥(TauCeti.spinPlusSubrep P hline).toSubmodule ≃ₗ[R]
        ↥(TauCeti.spinMinusSubrep P hline).toSubmodule,
      ∀ s, e ((TauCeti.spinPlusSubrep P hline).toRepresentation u s) =
        (TauCeti.spinMinusSubrep P hline).toRepresentation u (e s)

/-- Ring-level Jordan block-count mismatch criterion for single-element half-spin separation: if
`S⁺(u) - 1` and `S⁻(u) - 1` have different `blockCount _ c`, no `R`-linear equivalence intertwines
`u` on `S⁺` and `S⁻`. -/
theorem halfSpinNotConjugateAt_of_blockCount_ne (hline : P.line = ⊥) (u : spinGroup Q) {c : ℕ}
    (hne : blockCount ((TauCeti.spinPlusSubrep P hline).toRepresentation u - 1) c ≠
      blockCount ((TauCeti.spinMinusSubrep P hline).toRepresentation u - 1) c) :
    HalfSpinNotConjugateAt P hline u := fun ⟨e, he⟩ =>
  hne (blockCount_eq_of_equiv e (intertwine_sub_one_iff.mpr (LinearMap.ext he)) c)

/-- Exact characteristic-free boundary characterization of `u = 1` half-spin separation over any
`[CommRing R] [Nontrivial R]` and finite free even polarization `P` (`P.line = ⊥`, no
`[Invertible (2 : R)]`): `u = 1` separates `S⁺` from `S⁻` iff `Module.finrank R P.W = 0`
(`dim S⁺ = 1 ≠ 0 = dim S⁻`); for `Module.finrank R P.W ≥ 1`, `dim S⁺ = dim S⁻ = 2 ^ (n - 1)` and
`u = 1` does not separate. -/
theorem halfSpinNotConjugateAt_one_iff [Nontrivial R] [Module.Free R P.W] [Module.Finite R P.W]
    (hline : P.line = ⊥) :
    HalfSpinNotConjugateAt P hline 1 ↔ Module.finrank R P.W = 0 := by
  have : StrongRankCondition R := commRing_strongRankCondition R
  refine ⟨fun hnc => by_contra fun hne => hnc ?_, fun h0 ⟨e, _⟩ => ?_⟩
  · let b (ε : ZMod 2) := (Pi.basis fun a :
        { a : Fin (Module.finrank R P.W + 1) // (a.1 : ZMod 2) = ε } =>
        (Module.finBasis R P.W).exteriorPower a.1.1).map (evenOddZeroEquivPi ε).symm
    have hcard := (Module.finrank_eq_card_basis (b 0)).symm.trans <|
      (show Module.finrank R ↥(CliffordAlgebra.evenOdd (0 : QuadraticForm R P.W) 0) =
          Module.finrank R ↥(CliffordAlgebra.evenOdd (0 : QuadraticForm R P.W) 1) by
        simp [finrank_evenOdd_zero, hne]).trans (Module.finrank_eq_card_basis (b 1))
    exact ⟨(b 0).equiv (b 1) (Fintype.equivOfCardEq hcard), fun s => by simp⟩
  · have h := e.finrank_eq
    change Module.finrank R ↥(CliffordAlgebra.evenOdd (0 : QuadraticForm R P.W) 0) =
      Module.finrank R ↥(CliffordAlgebra.evenOdd (0 : QuadraticForm R P.W) 1) at h
    rw [finrank_evenOdd_zero 0, finrank_evenOdd_zero 1, ite_eq_left h0, ite_eq_left h0] at h
    norm_num at h

/-- Full-space unipotency over an arbitrary `[CommRing R]` and arbitrary (even or odd) polarization
`P`: any endomorphism `g : Module.End R V` preserving `QuadraticMap.polar Q`, stabilizing `P.W`
with unipotent restriction, and satisfying `g z - z ∈ P.W` for all `z : P.line` is unipotent on
all of `V` (with nilpotency index at most `2 * m + 1` when `(g|_{P.W} - 1) ^ m = 0`). -/
theorem isNilpotent_sub_one_of_stabilizes (g : Module.End R V)
    (hpolar : ∀ a b, QuadraticMap.polar Q (g a) (g b) = QuadraticMap.polar Q a b)
    (hW : P.W.map g ≤ P.W)
    (hline : ∀ z : P.line, g z - z ∈ P.W)
    (hN : IsNilpotent (g.restrict (fun x hx => hW ⟨x, hx, rfl⟩) - 1)) :
    IsNilpotent (g - 1) := by
  let gW : Module.End R P.W := g.restrict (fun x hx => hW ⟨x, hx, rfl⟩)
  obtain ⟨m, hm⟩ := hN
  have hunit : IsUnit gW :=
    (show 1 + (gW - 1) = gW by abel) ▸ IsNilpotent.isUnit_one_add ⟨m, hm⟩
  let uW := hunit.unit
  let gW_equiv : P.W ≃ₗ[R] P.W :=
    LinearEquiv.ofLinearMap (uW : Module.End R P.W) (↑uW⁻¹ : Module.End R P.W) uW.mul_inv uW.inv_mul
  have hgW_eq : gW_equiv.toLinearMap = gW := hunit.unit_spec
  have hgW_inv : ∀ x : P.W, g (gW_equiv.symm x : V) = (x : V) := fun x => by
    change ((gW (gW_equiv.symm x) : P.W) : V) = (x : V)
    rw [← hgW_eq]
    exact congrArg Subtype.val (gW_equiv.apply_symm_apply x)
  let φ : V →ₗ[R] Module.Dual R P.W :=
    LinearMap.lcomp R R P.W.subtype ∘ₗ (QuadraticMap.polarBilin Q).flip
  have hφ : φ ∘ₗ (g - 1) = (gW_equiv.symm.toLinearMap - 1).dualMap ∘ₗ φ :=
    LinearMap.ext fun v => LinearMap.ext fun x => by
      change QuadraticMap.polar Q (x : V) (g v - v) =
        QuadraticMap.polar Q (gW_equiv.symm x - x : V) v
      rw [QuadraticMap.polar_sub_right, QuadraticMap.polar_sub_left, ← hgW_inv x, hpolar]
  have hφm : φ ∘ₗ (g - 1) ^ m = 0 := by
    rw [comp_pow_eq_pow_comp hφ m, LinearMap.dualMap_pow,
      symm_sub_one_pow_eq_zero gW_equiv (by rwa [hgW_eq])]
    exact LinearMap.ext fun _ => LinearMap.ext fun _ => by simp [LinearMap.dualMap_apply]
  have hsub : P.W.subtype ∘ₗ (gW - 1) = (g - 1) ∘ₗ P.W.subtype :=
    LinearMap.ext fun _ => rfl
  refine ⟨m + 1 + m, LinearMap.ext fun v => ?_⟩
  let v₁ : V := ((g - 1) ^ m) v
  have hv₁φ : φ v₁ = 0 := LinearMap.congr_fun hφm v
  obtain ⟨⟨⟨w, w'⟩, z⟩, hv₁_eq⟩ := P.decompositionEquiv.surjective v₁
  rw [P.decompositionEquiv_apply] at hv₁_eq
  have hw' : w' = 0 := P.pairingEquiv.injective <| LinearMap.ext fun x => by
    have hx := LinearMap.congr_fun hv₁φ x
    change QuadraticMap.polar Q (x : V) v₁ = 0 at hx
    rw [← hv₁_eq, QuadraticMap.polar_add_right, QuadraticMap.polar_add_right,
      P.polar_W_eq_zero x w, QuadraticMap.polar_comm Q x z, P.line_orthogonal_W z x,
      zero_add, add_zero, ← P.pairingEquiv_apply w' x] at hx
    simpa using hx
  have hv₂_mem : (g - 1) v₁ ∈ P.W := by
    rw [← hv₁_eq, hw', Submodule.coe_zero, add_zero, map_add]
    exact P.W.add_mem (P.W.sub_mem (hW ⟨w, w.2, rfl⟩) w.2) (hline z)
  rw [pow_add, pow_add, pow_one, mul_assoc]
  have hk := LinearMap.congr_fun (comp_pow_eq_pow_comp hsub m) ⟨(g - 1) v₁, hv₂_mem⟩
  simpa [gW, hm, v₁] using hk.symm

end RingPolarized

section RingSpin

variable {R V : Type*} [CommRing R] [Invertible (2 : R)] [AddCommGroup V] [Module R V]
  {Q : QuadraticForm R V}

/-- Vector-conjugation identity in `CliffordAlgebra Q`:
`(u : CliffordAlgebra Q) * ι Q v = ι Q (spinVectorAction Q u v) * u`. -/
theorem spinGroup_mul_ι (u : spinGroup Q) (v : V) :
    (u : CliffordAlgebra Q) * CliffordAlgebra.ι Q v =
      CliffordAlgebra.ι Q (CliffordAlgebra.spinVectorAction Q u v) * (u : CliffordAlgebra Q) := by
  calc (u : CliffordAlgebra Q) * CliffordAlgebra.ι Q v
      = (u : CliffordAlgebra Q) * CliffordAlgebra.ι Q v *
          (star (u : CliffordAlgebra Q) * (u : CliffordAlgebra Q)) := by
        rw [spinGroup.star_mul_self_of_mem u.2, mul_one]
    _ = ((u : CliffordAlgebra Q) * CliffordAlgebra.ι Q v *
          star (u : CliffordAlgebra Q)) * (u : CliffordAlgebra Q) := by
        simp [mul_assoc]
    _ = CliffordAlgebra.ι Q (CliffordAlgebra.spinVectorAction Q u v) * (u : CliffordAlgebra Q) := by
        rw [CliffordAlgebra.ι_spinVectorAction_apply]

variable (P : TauCeti.SpinPolarizationData Q)

section WithElem

variable (u : spinGroup Q)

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
        CliffordAlgebra.ι Q (gW x : V) * (u : CliffordAlgebra Q) := spinGroup_mul_ι u (x : V)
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

end WithElem

/-- Existence of a full-space unipotent element `u : spinGroup Q` that stabilizes `P.W` with Jordan
block partition `d : Fin k → ℕ` and separates the half-spin representations `S⁺` and `S⁻` at `u`
itself (`HalfSpinNotConjugateAt P hline u`). At `∑ i, d i = 0` (`finrank P.W = 0`),
`dim S⁺ = 1 ≠ 0 = dim S⁻` (dimension-separated); for `∑ i, d i ≥ 1` (in particular all positive
even `∑ i, d i ≥ 2`), `dim S⁺ = dim S⁻ = 2 ^ (∑ i, d i - 1)` is equidimensional and `u = 1` does
not separate. -/
def ExistsUnipHalfSpinSeparatedOn (hline : P.line = ⊥) {k : ℕ} (d : Fin k → ℕ) : Prop :=
  ∃ u : spinGroup Q,
    IsNilpotent ((CliffordAlgebra.spinVectorAction Q u).toLinearMap - 1) ∧
    (∃ (hW : P.W.map (CliffordAlgebra.spinVectorAction Q u).toLinearMap ≤ P.W)
      (e : P.W ≃ₗ[R] ∀ i : Fin k, Fin (d i) → R),
      e.toLinearMap ∘ₗ spinVectorActionW P u hW =
        (LinearMap.piMap fun i => JordanBlock.unip R (d i)) ∘ₗ e.toLinearMap) ∧
    HalfSpinNotConjugateAt P hline u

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

/-- Polarization-general single-element `⟨u⟩`-separation from any `u : spinGroup Q` stabilizing
`P.W`, fixing `1`, and having no `1`-blocks in odd exterior powers of `spinVectorActionW P u hW`.
At `finrank K P.W = 0`, `dim S⁺ = 1 ≠ 0 = dim S⁻`; for `finrank K P.W ≥ 1`,
`dim S⁺ = dim S⁻ = 2 ^ (finrank K P.W - 1)`. -/
theorem halfSpinNotConjugateAt_of_stabilizer (hline : P.line = ⊥) (u : spinGroup Q)
    (hW : P.W.map (CliffordAlgebra.spinVectorAction Q u).toLinearMap ≤ P.W)
    (h1 : TauCeti.spinRep Q P u (1 : ExteriorAlgebra K P.W) = 1)
    (hodd : ∀ a : ℕ, Odd a →
      blockCount (exteriorPower.map a (spinVectorActionW P u hW) - 1) 1 = 0) :
    HalfSpinNotConjugateAt P hline u := by
  refine halfSpinNotConjugateAt_of_blockCount_ne P hline u (c := 1) ?_
  rw [blockCount_subrep_sub_one P u hW h1 (TauCeti.spinPlusSubrep P hline) 0 rfl 1,
    blockCount_subrep_sub_one P u hW h1 (TauCeti.spinMinusSubrep P hline) 1 rfl 1,
    ← blockCount_evenOdd_exteriorAlgebra_map_sub_one 0,
    ← blockCount_evenOdd_exteriorAlgebra_map_sub_one 1]
  exact blockCount_evenOdd_zero_ne_one hodd

end FieldSpin

end SpinActionBridge

end Core.HalfSpin
