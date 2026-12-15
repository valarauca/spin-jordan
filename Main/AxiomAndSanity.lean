/-
Copyright (c) 2026 Spin-Jordan Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Main.HalfSpinSeparation
import Theory.WittBorel.Exterior2PFullModIp

/-!
# End-to-End Non-Vacuity Witnesses and Compile-Time Standard-Axiom Gate

Instantiates concrete positive-dimension, equidimensional witnesses for every headline theorem over
`ℚ`, `ZMod 3`, `ZMod 5`, and `ZMod 7` (including explicit non-vanishing `blockCount` values,
`¬ HalfSpinNotConjugateAt P hline 1`, and concrete `IsEvenUnipotent` lifts for the universal `∀ u`
theorems), and runs a silent compile-time `Lean.collectAxioms` allowlist check against
`{propext, Classical.choice, Quot.sound}`.
-/

open LinearMap Module Module.End

namespace Main.AxiomAndSanity

/-- Characteristic-`0` (`ℚ`) exterior-power parity with explicit non-vanishing `blockCount _ 4 = 1`
and existential split-even half-spin separation. -/
example :
    (∀ m, blockCount (exteriorPower.map 1 (1 + JordanBlock.shift ℚ 4) - 1) m ≠ 0 → m % 2 = 0) ∧
    blockCount (exteriorPower.map 1 (1 + JordanBlock.shift ℚ 4) - 1) 4 = 1 ∧
    (∀ m, blockCount (exteriorPower.map 2 (JordanBlock.unip ℚ 4) - 1) m ≠ 0 → m % 2 = 1) ∧
    Main.ExistsUnipHalfSpinSeparated ℚ ![2] := by
  have h1 := exteriorPower.oneEquiv_naturality (1 + JordanBlock.shift ℚ 4)
  have hbc : blockCount (exteriorPower.map 1 (1 + JordanBlock.shift ℚ 4) - 1) 4 = 1 := by
    rw [blockCount_eq_of_equiv (exteriorPower.oneEquiv ℚ (Fin 4 → ℚ))
      (intertwine_sub_one_iff.mpr h1) 4, add_sub_cancel_left, blockCount_shift]
    simp
  refine ⟨fun m hm => Main.charZero_exteriorPower_parity (ε := 0)
      ⟨4, JordanBlock.shift_pow_self ℚ 4⟩
      (fun c hc => by rw [blockCount_shift] at hc; split_ifs at hc <;> omega) 1 m hm,
    hbc,
    fun m hm => Main.charZero_exteriorPower_jordanBlock_parity 4 2 m hm,
    Main.exists_unip_halfSpin_separated_charZero ![2] fun i => by fin_cases i; exact ⟨1, rfl⟩⟩

/-- Concrete characteristic-`3` (`ZMod 3`) exterior, truncated-symmetric, and existential half-spin
witnesses. -/
example :
    letI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    letI : Invertible (2 : ZMod 3) := ⟨2, rfl, rfl⟩
    Main.ExteriorParity (ZMod 3) 3 4 ∧ Main.ExteriorParity (ZMod 3) 3 10 ∧
    HasParity 3
      (TruncatedSymmetricAlgebra.mapDeg (ZMod 3) 3 (JordanBlock.unip (ZMod 3) 4) 3 - 1) 10 ∧
    Main.ExistsUnipHalfSpinSeparated (ZMod 3) ![2] := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let : Invertible (2 : ZMod 3) := ⟨2, rfl, rfl⟩
  exact ⟨Main.exteriorParity_char3 4, Main.exteriorParity_char3 10,
    Main.truncSymParity_char3 4 3,
    Main.exists_unip_halfSpin_separated_charThree ![2] fun i => by fin_cases i; exact ⟨1, rfl⟩⟩

/-- Concrete characteristic-`5` (`ZMod 5`) and characteristic-`7` (`ZMod 7`) parity families,
Level-3 landmarks, existential half-spin separation at `d = 118`, and full Theorem 2 mod `I_5` with
explicit non-divisibility `¬ 5 ∣ 22` and `blockCount _ 22 = 1` for both operators. -/
example :
    letI : Fact (Nat.Prime 5) := ⟨by decide⟩
    letI : Invertible (2 : ZMod 5) := ⟨3, rfl, rfl⟩
    letI : Fact (Nat.Prime 7) := ⟨by decide⟩
    Main.ExteriorParity (ZMod 5) 5 12 ∧ Main.ExteriorParity (ZMod 5) 5 35 ∧
    Main.ExteriorParity (ZMod 5) 5 36 ∧ Main.ExteriorParity (ZMod 5) 5 118 ∧
    Main.ExteriorParity (ZMod 5) 5 122 ∧ Main.ExteriorParity (ZMod 5) 5 128 ∧
    Main.ExistsUnipHalfSpinSeparated (ZMod 5) ![118] ∧
    Main.ExteriorParity (ZMod 7) 7 334 ∧ Main.ExteriorParity (ZMod 7) 7 338 ∧
    Main.ExteriorParity (ZMod 7) 7 346 ∧
    SameModIp 5 (tenOp 5 (JordanBlock.unip (ZMod 5) 2) - 1) (JordanBlock.shift (ZMod 5) 22) ∧
    SameModIp 5
      (exteriorPower.map 5 (JordanBlock.unip (ZMod 5) 10) - 1) (JordanBlock.shift (ZMod 5) 22) ∧
    ¬ 5 ∣ 22 ∧
    blockCount (tenOp 5 (JordanBlock.unip (ZMod 5) 2) - 1) 22 = 1 ∧
    blockCount (exteriorPower.map 5 (JordanBlock.unip (ZMod 5) 10) - 1) 22 = 1 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  let : Invertible (2 : ZMod 5) := ⟨3, rfl, rfl⟩
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  have h1 := Theory.WittBorel.sameModIp_tenOp_unip_two (K := ZMod 5) (p := 5) (by decide)
  have h2 := Theory.WittBorel.sameModIp_exterior_unip_two_mul_prime (K := ZMod 5) (p := 5)
    (by decide)
  have hndvd : ¬ 5 ∣ 22 := by decide
  refine ⟨Main.exteriorParity_char5_le_36 (by decide) (by decide),
    Main.exteriorParity_char5_le_36 (by decide) (by decide),
    Main.exteriorParity_char5_le_36 (by decide) (by decide),
    Main.exteriorParity_char5_level3_landmarks (Or.inl rfl),
    Main.exteriorParity_char5_level3_landmarks (Or.inr (Or.inl rfl)),
    Main.exteriorParity_char5_level3_landmarks (Or.inr (Or.inr rfl)),
    Main.exists_unip_halfSpin_separated_towerSettled (p := 5) ![118]
      (fun i => by fin_cases i; exact ⟨59, rfl⟩)
      (fun i => by fin_cases i; exact Main.TowerSettled.primePowSub 3 7 (by decide) (by decide)),
    Main.exteriorParity_char7_level3_landmarks (Or.inl rfl),
    Main.exteriorParity_char7_level3_landmarks (Or.inr (Or.inl rfl)),
    Main.exteriorParity_char7_level3_landmarks (Or.inr (Or.inr rfl)),
    h1, h2, hndvd, ?_, ?_⟩
  · simpa [blockCount_shift] using h1 22 hndvd
  · simpa [blockCount_shift] using h2 22 hndvd

/-- Equidimensional positive-dimension witnesses for the universal `∀ u` half-spin theorems over
`ℚ` (dim `4`, `dim S⁺ = dim S⁻ = 2`), `ZMod 3` (dim `4`, `dim S⁺ = dim S⁻ = 2`), and `ZMod 5`
(dim `236`, `dim S⁺ = dim S⁻ = 2 ^ 117`), certifying `¬ HalfSpinNotConjugateAt P hline 1` and
exhibiting concrete `IsEvenUnipotent` elements via `Core.HalfSpin.exists_spinGroup_unip_lift`. -/
example :
    letI : Invertible (2 : ZMod 3) := ⟨2, rfl, rfl⟩
    letI : Invertible (2 : ZMod 5) := ⟨3, rfl, rfl⟩
    let EquidimWitness (K : Type) [CommRing K] [Invertible (2 : K)] (l : ℕ) : Prop :=
      let P := TauCeti.splitEvenPolarization K l
      let h := TauCeti.splitEvenPolarization_line K l
      Module.finrank K ↥(TauCeti.spinPlusSubrep P h).toSubmodule = 2 ^ (l - 1) ∧
      Module.finrank K ↥(TauCeti.spinMinusSubrep P h).toSubmodule = 2 ^ (l - 1) ∧
      ¬ Core.HalfSpin.HalfSpinNotConjugateAt P h 1 ∧
      ∃ u : spinGroup (TauCeti.splitEvenForm K l),
        IsEvenUnipotent (CliffordAlgebra.spinVectorAction _ u).toLinearMap ∧
        Core.HalfSpin.HalfSpinNotConjugateAt P h u
    EquidimWitness ℚ 2 ∧ EquidimWitness (ZMod 3) 2 ∧ EquidimWitness (ZMod 5) 118 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let : Invertible (2 : ZMod 3) := ⟨2, rfl, rfl⟩
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  let : Invertible (2 : ZMod 5) := ⟨3, rfl, rfl⟩
  have hlift : ∀ (K : Type) [Field K] [Invertible (2 : K)] (l : ℕ), Even l → 0 < l →
      let P := TauCeti.splitEvenPolarization K l
      let hline := TauCeti.splitEvenPolarization_line K l
      Module.finrank K ↥(TauCeti.spinPlusSubrep P hline).toSubmodule = 2 ^ (l - 1) ∧
      Module.finrank K ↥(TauCeti.spinMinusSubrep P hline).toSubmodule = 2 ^ (l - 1) ∧
      ¬ Core.HalfSpin.HalfSpinNotConjugateAt P hline 1 ∧
      ∃ u : spinGroup (TauCeti.splitEvenForm K l),
        IsEvenUnipotent (CliffordAlgebra.spinVectorAction _ u).toLinearMap ∧
        ∀ c, blockCount ((CliffordAlgebra.spinVectorAction _ u).toLinearMap - 1) c =
          2 * blockCount (JordanBlock.shift K l) c := by
    intro K _ _ l hlev hlpos P hline
    have : Module.Finite K P.W := Module.Finite.of_basis (TauCeti.splitEvenBasis K l)
    have hfin : Module.finrank K P.W = l := by
      rw [Module.finrank_eq_card_basis (TauCeti.splitEvenBasis K l), Fintype.card_fin]
    have hlne : l ≠ 0 := Nat.ne_of_gt hlpos
    let e : P.W ≃ₗ[K] (Fin l → K) := (TauCeti.splitEvenBasis K l).equivFun
    let D : Module.End K P.W := e.symm.conj (JordanBlock.shift K l)
    have heD : e.toLinearMap ∘ₗ D = JordanBlock.shift K l ∘ₗ e.toLinearMap :=
      LinearMap.ext fun x => by simp [D, LinearEquiv.conj_apply]
    have hD : IsNilpotent D :=
      (isNilpotent_iff_of_equiv e heD).mpr ⟨l, JordanBlock.shift_pow_self K l⟩
    obtain ⟨u, hunip, _, _, _, _, _, hbc⟩ := Core.HalfSpin.exists_spinGroup_unip_lift P hD
    have hbc' : ∀ c, blockCount ((CliffordAlgebra.spinVectorAction _ u).toLinearMap - 1) c =
        2 * blockCount (JordanBlock.shift K l) c := fun c => by
      rw [hbc c, blockCount_eq_of_equiv e heD c, hline, finrank_bot, ite_self, add_zero]
    refine ⟨?_, ?_, ?_, u, ⟨hunip, fun m hm => ?_⟩, hbc'⟩
    · change Module.finrank K ↥(CliffordAlgebra.evenOdd (0 : QuadraticForm K P.W) 0) = _
      rw [Core.HalfSpin.finrank_evenOdd_zero, hfin, ite_eq_right hlne]
    · change Module.finrank K ↥(CliffordAlgebra.evenOdd (0 : QuadraticForm K P.W) 1) = _
      rw [Core.HalfSpin.finrank_evenOdd_zero, hfin, ite_eq_right hlne]
    · rw [Core.HalfSpin.halfSpinNotConjugateAt_one_iff P hline, hfin]
      exact hlne
    · rw [hbc' m, blockCount_shift]
      rcases hlev with ⟨t, rfl⟩
      rcases hm with ⟨s, rfl⟩
      simp [show ¬ (2 * s + 1 = t + t) by omega]
  obtain ⟨h0p, h0m, h01, u0, hu0, _⟩ := hlift ℚ 2 ⟨1, rfl⟩ (by decide)
  obtain ⟨h3p, h3m, h31, u3, hu3, _⟩ := hlift (ZMod 3) 2 ⟨1, rfl⟩ (by decide)
  obtain ⟨h5p, h5m, h51, u5, hu5, h5bc⟩ := hlift (ZMod 5) 118 ⟨59, rfl⟩ (by decide)
  refine ⟨⟨h0p, h0m, h01, u0, hu0, Main.halfSpin_not_conjugate_charZero _ _ u0 hu0⟩,
    ⟨h3p, h3m, h31, u3, hu3, Main.halfSpin_not_conjugate_charThree _ _ u3 hu3⟩,
    ⟨h5p, h5m, h51, u5, hu5, Main.halfSpin_not_conjugate_towerSettled (p := 5) _ _ u5 hu5
      fun m hm => ?_⟩⟩
  rw [h5bc m, blockCount_shift] at hm
  split_ifs at hm with h
  · exact h.2 ▸ Main.TowerSettled.primePowSub 3 7 (by decide) (by decide)
  · simp at hm

open Lean Elab Command in
run_cmd do
  let allowed : Array Name := #[``propext, ``Classical.choice, ``Quot.sound]
  let decls : Array Name := #[
    ``Main.charZero_exteriorPower_parity, ``Main.charZero_exteriorPower_jordanBlock_parity,
    ``Main.exteriorParity_char3, ``Main.truncSymParity_char3,
    ``Main.exteriorPower_parity_char3, ``Main.truncSym_parity_char3,
    ``Main.exteriorParity_corollary9, ``Main.exteriorParity_char5_le_36,
    ``Main.exteriorParity_of_towerSettled, ``Main.exteriorParity_char5_level3_landmarks,
    ``Main.exteriorParity_char7_level3_landmarks,
    ``Core.HalfSpin.lagrangian_normalForm_of_orthogonal_even,
    ``Core.HalfSpin.spinRep_eq_smul_exteriorAlgebra_map_of_isNilpotent,
    ``Core.HalfSpin.spinGroup_halfSpin_model, ``Core.HalfSpin.finrank_evenOdd_zero,
    ``Core.HalfSpin.halfSpinNotConjugateAt_one_iff, ``Core.HalfSpin.blockCount_of_stabilizes_both,
    ``Core.HalfSpin.exists_spinGroup_unip_lift,
    ``Main.exists_unip_halfSpin_separated_charZero, ``Main.exists_unip_halfSpin_separated_charThree,
    ``Main.exists_unip_halfSpin_separated_charFive_even_le_36,
    ``Main.exists_unip_halfSpin_separated_corollary9,
    ``Main.exists_unip_halfSpin_separated_towerSettled,
    ``Main.halfSpin_not_conjugate_charZero, ``Main.halfSpin_not_conjugate_charThree,
    ``Main.halfSpin_not_conjugate_charFive_even_le_36, ``Main.halfSpin_not_conjugate_corollary9,
    ``Main.halfSpin_not_conjugate_towerSettled,
    ``Theory.WittBorel.blockCount_exterior_unip_two_mul_prime_top,
    ``Theory.WittBorel.sameModIp_tenOp_unip_two,
    ``Theory.WittBorel.sameModIp_exterior_unip_two_mul_prime
  ]
  for d in decls do
    let _ ← getConstInfo d
    let axioms ← Lean.collectAxioms d
    for ax in axioms do
      unless allowed.contains ax do
        throwError "non-standard axiom {ax} used in {d}"

end Main.AxiomAndSanity
