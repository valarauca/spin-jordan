/-
Copyright (c) 2026 Spin-Jordan Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Core.HalfSpin.CayleyNormalForm
import Core.HalfSpin.GradingBridge
import Core.HalfSpin.SpinRepScalar
import ForMathlib.LinearAlgebra.End.ProdEndAlgEquiv
import TauCeti.RepresentationTheory.Spin.Structure

/-!
# Polarization Independence of Half-Spin Representations and Proposition 2.2

Transfers half-spin representations between arbitrary even polarizations
`P₁, P₂ : TauCeti.SpinPolarizationData Q` (`P₁.line = ⊥`, `P₂.line = ⊥`) via the product
Skolem–Noether classification `AlgEquiv.prodEnd_eq_conjAlgEquiv_or_swap`, and establishes
Proposition 2.2 together with the sign-independent (`c = ±1`) half-spin separation bridge:

* `Core.HalfSpin.spinHalfSpin_equiv_of_polarizations`: any two even polarizations of `(V, Q)` yield
  the same unordered pair of half-spin representations of `CliffordAlgebra.even Q` (valid without
  `2 ≤ Module.finrank K V` and without an explicit `Q.Nondegenerate` hypothesis).
* `Core.HalfSpin.spinAction_even_equiv_of_polarizations`: a single `K`-linear equivalence
  `ExteriorAlgebra K P₁.W ≃ₗ[K] ExteriorAlgebra K P₂.W` intertwining `TauCeti.spinAction Q P₁ x`
  and `TauCeti.spinAction Q P₂ x` simultaneously for all `x : CliffordAlgebra.even Q`.
* `Core.HalfSpin.halfSpinNotConjugateAt_iff_of_polarizations`: single-element separation
  `HalfSpinNotConjugateAt` is independent of the choice of even polarization.
* `Core.HalfSpin.spinGroup_halfSpin_model`: Proposition 2.2 for arbitrary even polarizations,
  including `IsNilpotent (TauCeti.spinRep Q P u - 1) ↔ c = 1` and the `Module.finrank K V = 0`
  boundary.
* `Core.HalfSpin.halfSpinNotConjugateAt_of_veryEven_of_not_conjugate`: sign-independent (`c = ±1`)
  separation bridge from non-conjugacy of `extParitySumMap 0 f` and `extParitySumMap 1 f`.
-/

open LinearMap Module Module.End

namespace Core.HalfSpin

universe u v

section PolarizationEquiv

variable {K : Type u} {V : Type v} [Field K] [Invertible (2 : K)] [AddCommGroup V] [Module K V]
  [Module.Finite K V] {Q : QuadraticForm K V}

/-- **Polarization Independence of Half-Spin Representations**: over any `[Field K]` with
`[Invertible (2 : K)]` and `[Module.Finite K V]`, any two even polarizations
`P₁, P₂ : TauCeti.SpinPolarizationData Q` (`P₁.line = ⊥`, `P₂.line = ⊥`) yield the same unordered
pair of half-spin representations of `CliffordAlgebra.even Q` (including the boundary
`Module.finrank K V = 0`, where `dim S⁺ = 1` and `dim S⁻ = 0`). -/
theorem spinHalfSpin_equiv_of_polarizations
    (P₁ P₂ : TauCeti.SpinPolarizationData Q) (hline₁ : P₁.line = ⊥) (hline₂ : P₂.line = ⊥) :
    (∃ (eP : TauCeti.spinPlus Q P₁ ≃ₗ[K] TauCeti.spinPlus Q P₂)
       (eM : TauCeti.spinMinus Q P₁ ≃ₗ[K] TauCeti.spinMinus Q P₂),
      ∀ x : CliffordAlgebra.even Q,
        eP.toLinearMap ∘ₗ TauCeti.spinPlusAction Q P₁ hline₁ x =
          TauCeti.spinPlusAction Q P₂ hline₂ x ∘ₗ eP.toLinearMap ∧
        eM.toLinearMap ∘ₗ TauCeti.spinMinusAction Q P₁ hline₁ x =
          TauCeti.spinMinusAction Q P₂ hline₂ x ∘ₗ eM.toLinearMap) ∨
    (∃ (eP : TauCeti.spinPlus Q P₁ ≃ₗ[K] TauCeti.spinMinus Q P₂)
       (eM : TauCeti.spinMinus Q P₁ ≃ₗ[K] TauCeti.spinPlus Q P₂),
      ∀ x : CliffordAlgebra.even Q,
        eP.toLinearMap ∘ₗ TauCeti.spinPlusAction Q P₁ hline₁ x =
          TauCeti.spinMinusAction Q P₂ hline₂ x ∘ₗ eP.toLinearMap ∧
        eM.toLinearMap ∘ₗ TauCeti.spinMinusAction Q P₁ hline₁ x =
          TauCeti.spinPlusAction Q P₂ hline₂ x ∘ₗ eM.toLinearMap) := by
  let Ψ := (P₁.evenCliffordEquivProdEnd hline₁).symm.trans (P₂.evenCliffordEquivProdEnd hline₂)
  have hΨx : ∀ x : CliffordAlgebra.even Q,
      Ψ (TauCeti.spinPlusAction Q P₁ hline₁ x, TauCeti.spinMinusAction Q P₁ hline₁ x) =
        (TauCeti.spinPlusAction Q P₂ hline₂ x, TauCeti.spinMinusAction Q P₂ hline₂ x) := fun x => by
    change (P₂.evenCliffordEquivProdEnd hline₂)
        ((P₁.evenCliffordEquivProdEnd hline₁).symm (TauCeti.evenSpinActionProd Q P₁ hline₁ x)) = _
    rw [← P₁.evenCliffordEquivProdEnd_apply hline₁ x, AlgEquiv.symm_apply_apply,
      P₂.evenCliffordEquivProdEnd_apply hline₂ x, TauCeti.evenSpinActionProd_apply]
  rcases AlgEquiv.prodEnd_eq_conjAlgEquiv_or_swap Ψ with ⟨eP, eM, hΨ⟩ | ⟨eP, eM, hΨ⟩
  · refine Or.inl ⟨eP, eM, fun x => ?_⟩
    have hx := hΨx x
    rw [hΨ] at hx
    exact ⟨intertwine_of_conj_eq (congrArg Prod.fst hx),
      intertwine_of_conj_eq (congrArg Prod.snd hx)⟩
  · refine Or.inr ⟨eP, eM, fun x => ?_⟩
    have hx := hΨx x
    rw [hΨ] at hx
    exact ⟨intertwine_of_conj_eq (congrArg Prod.snd hx),
      intertwine_of_conj_eq (congrArg Prod.fst hx)⟩

/-- **Full Even-Clifford Equivalence Across Polarizations**: any two even polarizations
`P₁, P₂ : TauCeti.SpinPolarizationData Q` admit a single `K`-linear equivalence
`ExteriorAlgebra K P₁.W ≃ₗ[K] ExteriorAlgebra K P₂.W` intertwining `TauCeti.spinAction Q P₁ x`
and `TauCeti.spinAction Q P₂ x` simultaneously for all `x : CliffordAlgebra.even Q`. -/
theorem spinAction_even_equiv_of_polarizations
    (P₁ P₂ : TauCeti.SpinPolarizationData Q) (hline₁ : P₁.line = ⊥) (hline₂ : P₂.line = ⊥) :
    ∃ e : ExteriorAlgebra K P₁.W ≃ₗ[K] ExteriorAlgebra K P₂.W,
      ∀ x : CliffordAlgebra.even Q,
        e.toLinearMap ∘ₗ TauCeti.spinAction Q P₁ (x : CliffordAlgebra Q) =
          TauCeti.spinAction Q P₂ (x : CliffordAlgebra Q) ∘ₗ e.toLinearMap := by
  let d₁ := Submodule.prodEquivOfIsCompl _ _ (TauCeti.isCompl_spinPlus_spinMinus P₁)
  let d₂ := Submodule.prodEquivOfIsCompl _ _ (TauCeti.isCompl_spinPlus_spinMinus P₂)
  have hd_act : ∀ (P : TauCeti.SpinPolarizationData Q) (hline : P.line = ⊥)
      (x : CliffordAlgebra.even Q) (p : TauCeti.spinPlus Q P × TauCeti.spinMinus Q P),
      TauCeti.spinAction Q P (x : CliffordAlgebra Q)
          (Submodule.prodEquivOfIsCompl _ _ (TauCeti.isCompl_spinPlus_spinMinus P) p) =
        Submodule.prodEquivOfIsCompl _ _ (TauCeti.isCompl_spinPlus_spinMinus P)
          (TauCeti.spinPlusAction Q P hline x p.1, TauCeti.spinMinusAction Q P hline x p.2) := by
    intro P hline x ⟨s, t⟩
    change TauCeti.spinAction Q P (x : CliffordAlgebra Q) (s.1 + t.1) =
      (TauCeti.spinPlusAction Q P hline x s : ExteriorAlgebra K P.W) +
        (TauCeti.spinMinusAction Q P hline x t : ExteriorAlgebra K P.W)
    rw [map_add, TauCeti.coe_spinPlusAction_apply, TauCeti.coe_spinMinusAction_apply]
  obtain ⟨eProd, heProd⟩ : ∃ eProd : (TauCeti.spinPlus Q P₁ × TauCeti.spinMinus Q P₁) ≃ₗ[K]
      (TauCeti.spinPlus Q P₂ × TauCeti.spinMinus Q P₂),
      ∀ (x : CliffordAlgebra.even Q) (s : TauCeti.spinPlus Q P₁) (t : TauCeti.spinMinus Q P₁),
        eProd (TauCeti.spinPlusAction Q P₁ hline₁ x s, TauCeti.spinMinusAction Q P₁ hline₁ x t) =
          (TauCeti.spinPlusAction Q P₂ hline₂ x (eProd (s, t)).1,
           TauCeti.spinMinusAction Q P₂ hline₂ x (eProd (s, t)).2) := by
    rcases spinHalfSpin_equiv_of_polarizations P₁ P₂ hline₁ hline₂ with
      ⟨eP, eM, h⟩ | ⟨eP, eM, h⟩
    · exact ⟨eP.prodCongr eM, fun x s t =>
        Prod.ext (LinearMap.congr_fun (h x).1 s) (LinearMap.congr_fun (h x).2 t)⟩
    · exact ⟨(eP.prodCongr eM).trans (LinearEquiv.prodComm K _ _), fun x s t =>
        Prod.ext (LinearMap.congr_fun (h x).2 t) (LinearMap.congr_fun (h x).1 s)⟩
  refine ⟨d₁.symm.trans (eProd.trans d₂), fun x => LinearMap.ext fun v => ?_⟩
  obtain ⟨⟨s, t⟩, rfl⟩ := d₁.surjective v
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
  dsimp only [d₁, d₂]
  rw [hd_act P₁ hline₁ x (s, t)]
  simp only [LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply, heProd x s t]
  exact (hd_act P₂ hline₂ x (eProd (s, t))).symm

/-- Single-element half-spin separation `HalfSpinNotConjugateAt` is independent of the choice of
even polarization. -/
theorem halfSpinNotConjugateAt_iff_of_polarizations
    (P₁ P₂ : TauCeti.SpinPolarizationData Q) (hline₁ : P₁.line = ⊥) (hline₂ : P₂.line = ⊥)
    (u : spinGroup Q) :
    HalfSpinNotConjugateAt P₁ hline₁ u ↔ HalfSpinNotConjugateAt P₂ hline₂ u := by
  have hrepP : ∀ (P : TauCeti.SpinPolarizationData Q) (hP : P.line = ⊥),
      (TauCeti.spinPlusSubrep P hP).toRepresentation u =
        TauCeti.spinPlusAction Q P hP (TauCeti.spinGroupToEven Q u) := fun P hP =>
    LinearMap.ext fun s => Subtype.ext (TauCeti.coe_spinPlusAction_spinGroup_apply P hP u s).symm
  have hrepM : ∀ (P : TauCeti.SpinPolarizationData Q) (hP : P.line = ⊥),
      (TauCeti.spinMinusSubrep P hP).toRepresentation u =
        TauCeti.spinMinusAction Q P hP (TauCeti.spinGroupToEven Q u) := fun P hP =>
    LinearMap.ext fun s => Subtype.ext (TauCeti.coe_spinMinusAction_spinGroup_apply P hP u s).symm
  have hmp : ∀ (A B : TauCeti.SpinPolarizationData Q) (hA : A.line = ⊥) (hB : B.line = ⊥),
      HalfSpinNotConjugateAt A hA u → HalfSpinNotConjugateAt B hB u := by
    intro A B hA hB hnc ⟨e, he⟩
    have he' : e.toLinearMap ∘ₗ TauCeti.spinPlusAction Q B hB (TauCeti.spinGroupToEven Q u) =
        TauCeti.spinMinusAction Q B hB (TauCeti.spinGroupToEven Q u) ∘ₗ e.toLinearMap := by
      rw [← hrepP B hB, ← hrepM B hB]
      exact LinearMap.ext he
    apply hnc
    rcases spinHalfSpin_equiv_of_polarizations A B hA hB with ⟨eP, eM, h⟩ | ⟨eP, eM, h⟩
    · refine ⟨eP.trans (e.trans eM.symm), fun s => ?_⟩
      rw [hrepP A hA, hrepM A hA]
      exact LinearMap.congr_fun
        (trans_intertwine (h (TauCeti.spinGroupToEven Q u)).1
          (trans_intertwine he' (symm_comp_eq_comp_symm (h (TauCeti.spinGroupToEven Q u)).2))) s
    · refine ⟨eP.trans (e.symm.trans eM.symm), fun s => ?_⟩
      rw [hrepP A hA, hrepM A hA]
      exact LinearMap.congr_fun
        (trans_intertwine (h (TauCeti.spinGroupToEven Q u)).1
          (trans_intertwine (symm_comp_eq_comp_symm he')
            (symm_comp_eq_comp_symm (h (TauCeti.spinGroupToEven Q u)).2))) s
  exact ⟨hmp P₁ P₂ hline₁ hline₂, hmp P₂ P₁ hline₂ hline₁⟩

section VeryEvenModel

variable (P : TauCeti.SpinPolarizationData Q) (hline : P.line = ⊥) (u : spinGroup Q)
  (hu : IsEvenUnipotent (CliffordAlgebra.spinVectorAction Q u).toLinearMap)
include hline hu

/-- **Proposition 2.2 (Spin Group Half-Spin Model for Arbitrary Even Polarizations)**:
over any `[Field K]` with `[Invertible (2 : K)]`, any finite-dimensional `(V, Q)`, any even
polarization `P` (`P.line = ⊥`, which automatically makes `Q` nondegenerate), and any
`u : spinGroup Q` whose vector action `g = (CliffordAlgebra.spinVectorAction Q u).toLinearMap` is
unipotent with all odd Jordan block counts zero, there exist `k`, positive even `d : Fin k → ℕ`
(`2 * ∑ i, d i = Module.finrank K V`, exact doubled `blockCount`), and `c : K` (`c = 1 ∨ c = -1`,
with `IsNilpotent (TauCeti.spinRep Q P u - 1) ↔ c = 1`) such that the half-spin pair
`((spinPlusSubrep P hline).toRepresentation u, (spinMinusSubrep P hline).toRepresentation u)` is
conjugate (up to swapping the two half-spin summands) to
`(c • extParitySumMap 0 f, c • extParitySumMap 1 f)` for
`f = LinearMap.piMap fun i => JordanBlock.unip K (d i)`.

Boundary behavior: at `Module.finrank K V = 0`, `k = 0`, `dim S⁺ = 1 ≠ 0 = dim S⁻`
(dimension-separated), and `spinGroup Q = {±1}` still non-trivially realizes both signs `c = 1`
and `c = -1`, distinguished by `IsNilpotent (TauCeti.spinRep Q P u - 1) ↔ c = 1` since
`[Invertible (2 : K)]`. For even `Module.finrank K V = 2 * l ≥ 2`,
`dim S⁺ = dim S⁻ = 2 ^ (l - 1)` is equidimensional. -/
theorem spinGroup_halfSpin_model :
    ∃ (k : ℕ) (d : Fin k → ℕ) (c : K),
      (∀ i, Even (d i) ∧ 0 < d i) ∧
      2 * (∑ i : Fin k, d i) = Module.finrank K V ∧
      (∀ m, blockCount ((CliffordAlgebra.spinVectorAction Q u).toLinearMap - 1) m =
        2 * ∑ i : Fin k, if m = d i then 1 else 0) ∧
      (c = 1 ∨ c = -1) ∧
      (IsNilpotent (TauCeti.spinRep Q P u - 1) ↔ c = 1) ∧
      let f : Module.End K (∀ i : Fin k, Fin (d i) → K) :=
        LinearMap.piMap fun i => JordanBlock.unip K (d i)
      ((∃ (eP : ↥(TauCeti.spinPlusSubrep P hline).toSubmodule ≃ₗ[K]
                ExtParitySum 0 K (∀ i : Fin k, Fin (d i) → K))
          (eM : ↥(TauCeti.spinMinusSubrep P hline).toSubmodule ≃ₗ[K]
                ExtParitySum 1 K (∀ i : Fin k, Fin (d i) → K)),
          eP.toLinearMap ∘ₗ (TauCeti.spinPlusSubrep P hline).toRepresentation u =
            (c • extParitySumMap 0 f) ∘ₗ eP.toLinearMap ∧
          eM.toLinearMap ∘ₗ (TauCeti.spinMinusSubrep P hline).toRepresentation u =
            (c • extParitySumMap 1 f) ∘ₗ eM.toLinearMap) ∨
       (∃ (eP : ↥(TauCeti.spinPlusSubrep P hline).toSubmodule ≃ₗ[K]
                ExtParitySum 1 K (∀ i : Fin k, Fin (d i) → K))
          (eM : ↥(TauCeti.spinMinusSubrep P hline).toSubmodule ≃ₗ[K]
                ExtParitySum 0 K (∀ i : Fin k, Fin (d i) → K)),
          eP.toLinearMap ∘ₗ (TauCeti.spinPlusSubrep P hline).toRepresentation u =
            (c • extParitySumMap 1 f) ∘ₗ eP.toLinearMap ∧
          eM.toLinearMap ∘ₗ (TauCeti.spinMinusSubrep P hline).toRepresentation u =
            (c • extParitySumMap 0 f) ∘ₗ eM.toLinearMap)) := by
  obtain ⟨P₀, hW₀, hW₀', k, d, hline₀, hd_ev, hfinV, hbc, ⟨eL, heL⟩, _⟩ :=
    lagrangian_normalForm_of_orthogonal_even (isUnit_of_invertible (2 : K)) Q
      (P.nondegenerate_of_line_eq_bot hline) (CliffordAlgebra.spinVectorAction_map_app Q u)
      hu.isNilpotent hu.odd_blockCount_eq_zero
  have hgW₀_unip : IsNilpotent (spinVectorActionW P₀ u hW₀ - 1) := by
    obtain ⟨n, hn⟩ := hu.isNilpotent
    have hsub : P₀.W.subtype ∘ₗ (spinVectorActionW P₀ u hW₀ - 1) =
        ((CliffordAlgebra.spinVectorAction Q u).toLinearMap - 1) ∘ₗ P₀.W.subtype :=
      LinearMap.ext fun _ => rfl
    refine ⟨n, LinearMap.ext fun x => Subtype.ext ?_⟩
    simpa [hn] using LinearMap.congr_fun (comp_pow_eq_pow_comp hsub n) x
  obtain ⟨c, hT₀, hc_pm, hc_iff₀⟩ :=
    spinRep_eq_smul_exteriorAlgebra_map_of_isNilpotent P₀ u hW₀ hW₀' hgW₀_unip
  obtain ⟨eFull, heFull⟩ := spinAction_even_equiv_of_polarizations P P₀ hline hline₀
  have hc_iff : IsNilpotent (TauCeti.spinRep Q P u - 1) ↔ c = 1 :=
    (isNilpotent_iff_of_equiv eFull
      (intertwine_sub_one_iff.mpr (heFull (TauCeti.spinGroupToEven Q u)))).trans hc_iff₀
  let f : Module.End K (∀ i : Fin k, Fin (d i) → K) :=
    LinearMap.piMap fun i => JordanBlock.unip K (d i)
  let eExt (ε : ZMod 2) :
      ↥(CliffordAlgebra.evenOdd (0 : QuadraticForm K P₀.W) ε) ≃ₗ[K]
        ExtParitySum ε K (∀ i : Fin k, Fin (d i) → K) :=
    (evenOddZeroEquiv ε eL).trans (evenOddZeroEquivExtParitySum ε)
  have heExt (ε : ZMod 2) :
      (eExt ε).toLinearMap ∘ₗ (c • evenOddZeroMap ε (spinVectorActionW P₀ u hW₀)) =
        (c • extParitySumMap ε f) ∘ₗ (eExt ε).toLinearMap := by
    rw [LinearMap.comp_smul, LinearMap.smul_comp]
    congr 1
    exact trans_intertwine (evenOddZeroEquiv_map ε eL heL)
      (evenOddZeroEquivExtParitySum_map ε f)
  have hP₀_eq : TauCeti.spinPlusAction Q P₀ hline₀ (TauCeti.spinGroupToEven Q u) =
      c • evenOddZeroMap 0 (spinVectorActionW P₀ u hW₀) :=
    LinearMap.ext fun s => Subtype.ext <| by
      rw [TauCeti.coe_spinPlusAction_apply]
      exact LinearMap.congr_fun hT₀ s.1
  have hM₀_eq : TauCeti.spinMinusAction Q P₀ hline₀ (TauCeti.spinGroupToEven Q u) =
      c • evenOddZeroMap 1 (spinVectorActionW P₀ u hW₀) :=
    LinearMap.ext fun s => Subtype.ext <| by
      rw [TauCeti.coe_spinMinusAction_apply]
      exact LinearMap.congr_fun hT₀ s.1
  have hrepP : (TauCeti.spinPlusSubrep P hline).toRepresentation u =
      TauCeti.spinPlusAction Q P hline (TauCeti.spinGroupToEven Q u) :=
    LinearMap.ext fun s => Subtype.ext (TauCeti.coe_spinPlusAction_spinGroup_apply P hline u s).symm
  have hrepM : (TauCeti.spinMinusSubrep P hline).toRepresentation u =
      TauCeti.spinMinusAction Q P hline (TauCeti.spinGroupToEven Q u) :=
    LinearMap.ext fun s => Subtype.ext
      (TauCeti.coe_spinMinusAction_spinGroup_apply P hline u s).symm
  refine ⟨k, d, c, hd_ev, hfinV, hbc, hc_pm, hc_iff, ?_⟩
  rcases spinHalfSpin_equiv_of_polarizations P P₀ hline hline₀ with ⟨eP, eM, h⟩ | ⟨eP, eM, h⟩
  · refine Or.inl ⟨eP.trans (eExt 0), eM.trans (eExt 1), ?_, ?_⟩
    · rw [hrepP]
      exact trans_intertwine (hP₀_eq ▸ (h (TauCeti.spinGroupToEven Q u)).1) (heExt 0)
    · rw [hrepM]
      exact trans_intertwine (hM₀_eq ▸ (h (TauCeti.spinGroupToEven Q u)).2) (heExt 1)
  · refine Or.inr ⟨eP.trans (eExt 1), eM.trans (eExt 0), ?_, ?_⟩
    · rw [hrepP]
      exact trans_intertwine (hM₀_eq ▸ (h (TauCeti.spinGroupToEven Q u)).1) (heExt 1)
    · rw [hrepM]
      exact trans_intertwine (hP₀_eq ▸ (h (TauCeti.spinGroupToEven Q u)).2) (heExt 0)

/-- **Sign-independent separation bridge (valid for both `c = ±1`)**: for any even polarization `P`
and any `u : spinGroup Q` whose vector action is very-even unipotent (with NO unipotency assumption
on `TauCeti.spinRep Q P u`), if `extParitySumMap 0 f` and `extParitySumMap 1 f` are not conjugate
for every positive even half-partition `d` realizing `2 * ∑ i, d i = Module.finrank K V` and
`blockCount (g - 1)`, then `HalfSpinNotConjugateAt P hline u`.

Boundary behavior: at `Module.finrank K V = 0`, `k = 0`, `dim S⁺ = 1 ≠ 0 = dim S⁻`
(dimension-separated), while `u = ±1` still realizes both `c = ±1`. For even
`Module.finrank K V = 2 * l ≥ 2`, `dim S⁺ = dim S⁻ = 2 ^ (l - 1)` is equidimensional. -/
theorem halfSpinNotConjugateAt_of_veryEven_of_not_conjugate
    (hnc : ∀ (k : ℕ) (d : Fin k → ℕ),
      (∀ i, Even (d i) ∧ 0 < d i) →
      2 * (∑ i : Fin k, d i) = Module.finrank K V →
      (∀ m, blockCount ((CliffordAlgebra.spinVectorAction Q u).toLinearMap - 1) m =
        2 * ∑ i : Fin k, if m = d i then 1 else 0) →
      ¬ ∃ e : ExtParitySum 0 K (∀ i : Fin k, Fin (d i) → K) ≃ₗ[K]
              ExtParitySum 1 K (∀ i : Fin k, Fin (d i) → K),
          e.toLinearMap ∘ₗ extParitySumMap 0 (LinearMap.piMap fun i => JordanBlock.unip K (d i)) =
            extParitySumMap 1 (LinearMap.piMap fun i => JordanBlock.unip K (d i)) ∘ₗ
              e.toLinearMap) :
    HalfSpinNotConjugateAt P hline u := by
  obtain ⟨k, d, c, hd_ev, hfinV, hbc, hc_pm, _, hmodel⟩ :=
    spinGroup_halfSpin_model P hline u hu
  have hc_unit : IsUnit c := hc_pm.elim (fun h => h ▸ isUnit_one) (fun h => h ▸ isUnit_one.neg)
  intro ⟨e, he⟩
  have he' : e.toLinearMap ∘ₗ (TauCeti.spinPlusSubrep P hline).toRepresentation u =
      (TauCeti.spinMinusSubrep P hline).toRepresentation u ∘ₗ e.toLinearMap := LinearMap.ext he
  apply hnc k d hd_ev hfinV hbc
  rcases hmodel with ⟨eP, eM, hP, hM⟩ | ⟨eP, eM, hP, hM⟩
  · refine ⟨eP.symm.trans (e.trans eM), ?_⟩
    exact (LinearMap.comp_smul_eq_smul_comp_iff hc_unit _ _ _ _).mp <|
      trans_intertwine (symm_comp_eq_comp_symm hP) (trans_intertwine he' hM)
  · refine ⟨eM.symm.trans (e.symm.trans eP), ?_⟩
    exact (LinearMap.comp_smul_eq_smul_comp_iff hc_unit _ _ _ _).mp <|
      trans_intertwine (symm_comp_eq_comp_symm hM)
        (trans_intertwine (symm_comp_eq_comp_symm he') hP)

/-- Coordinate-free odd-exterior `1`-block separation criterion (covering both lifts `c = ±1`
without assuming unipotency of `TauCeti.spinRep Q P u` or `Q.Nondegenerate`): if every nilpotent
half-model `(W, D)` (`2 * finrank K W = finrank K V`, exact halved multiplicities
`blockCount (g - 1) c = 2 * blockCount D c`) has vanishing `1`-block count in all odd exterior
powers `⋀^a (1 + D) - 1`, then `HalfSpinNotConjugateAt P hline u`. Valid both at `finrank K V = 0`
(dimension-separated) and for positive even `finrank K V = 2 * l ≥ 2` (equidimensional). -/
theorem halfSpinNotConjugateAt_of_veryEven_of_nilpotent_odd_zero
    (hodd : ∀ {W : Type u} [AddCommGroup W] [Module K W] [Module.Finite K W]
      (D : Module.End K W),
      IsNilpotent D →
      2 * Module.finrank K W = Module.finrank K V →
      (∀ c, blockCount ((CliffordAlgebra.spinVectorAction Q u).toLinearMap - 1) c =
        2 * blockCount D c) →
      ∀ a : ℕ, Odd a → blockCount (exteriorPower.map a (1 + D) - 1) 1 = 0) :
    HalfSpinNotConjugateAt P hline u := by
  refine halfSpinNotConjugateAt_of_veryEven_of_not_conjugate P hline u hu
    fun k d hd_ev hfinV hbc => ?_
  obtain ⟨hD, _, h1⟩ := Core.piMap_shift_unip_data (K := K) d
  refine extParitySumMap_not_conjugate_of_blockCount_ne <|
    blockCount_evenOdd_zero_ne_one fun a ha => ?_
  rw [← h1]
  refine hodd (LinearMap.piMap fun i => JordanBlock.shift K (d i)) hD
    (by simpa [Module.finrank_pi_fintype, Module.finrank_fin_fun] using hfinV) (fun c => ?_) a ha
  rw [hbc c, blockCount_piMap]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by
    simp [blockCount_shift, Nat.ne_of_gt (hd_ev i).2]

end VeryEvenModel

end PolarizationEquiv

end Core.HalfSpin
