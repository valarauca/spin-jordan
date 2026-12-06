module

public import JordanCore.Exterior
public import TauCeti.RepresentationTheory.GrothendieckGroup.GroupAlgebra.PGroup
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

set_option linter.style.header false

/-!
# Exact and Projective-Quotient `G_0` Barrier for Finite `p`-Groups in Characteristic `p`

Formalizes the Grothendieck-group obstruction (`COD-343`) via
`TauCeti.RepresentationTheory.GrothendieckGroup.GroupAlgebra.PGroup`:
1. `exactK0_eq_finrankK0_smul_one`: every class in `G_0(k[G])` equals `finrankK0 • 1`.
2. `stableK0_hom_eq_finrank_smul`: every additive invariant vanishing on `(indK0 k ⊥).range`
   factors through dimension modulo `|G|`.
3. `stableK0_hom_eq_of_finrank_eq` / `stableK0_blind_to_halfSpin`: equal-dimension blindness
   (in particular `Λ^ev(M)` vs `Λ^odd(M)` for `1 ≤ finrank k M`).
4. `stableK0_no_sdim_descend`: `sdim mod p` does not descend to `G_0(k[G])` for odd prime `p`.
-/

namespace OddPBarriers

open Module JordanCore TauCeti
open scoped MonoidAlgebra

public section

universe u

variable {k G : Type u} [Field k] [Group G] [Finite G]

/-- Every class in `G_0(k[G])` for a finite `p`-group `G` in characteristic `p` equals its
integer dimension times the unit class `1 = [k]`. -/
theorem exactK0_eq_finrankK0_smul_one (p : ℕ) [Fact p.Prime] [CharP k p] (hG : IsPGroup p G)
    (x : ExactK0 (finiteModulesExactStructure k[G])) :
    x = finrankK0 k k[G] x • (1 : ExactK0 (finiteModulesExactStructure k[G])) := by
  rw [exactK0_one_eq_of_trivial]
  exact eq_finrankK0_smul_trivial_of_isPGroup p hG x

/-- **Stable `K_0` factorization (`COD-343`)**: every additive homomorphism
`χ : G_0(k[G]) →+ A` vanishing on `(indK0 k ⊥).range` satisfies
`χ x = finrankK0 k k[G] x • χ 1` and `(Nat.card G) • χ 1 = 0`. -/
theorem stableK0_hom_eq_finrank_smul (p : ℕ) [Fact p.Prime] [CharP k p] (hG : IsPGroup p G)
    {A : Type*} [AddCommGroup A]
    (χ : ExactK0 (finiteModulesExactStructure k[G]) →+ A)
    (hproj : ∀ y ∈ (indK0 k (⊥ : Subgroup G)).range, χ y = 0) :
    (∀ x, χ x = finrankK0 k k[G] x • χ 1) ∧ (Nat.card G) • χ 1 = 0 := by
  refine ⟨fun x ↦ ?_, ?_⟩
  · conv_lhs => rw [exactK0_eq_finrankK0_smul_one p hG x]
    rw [map_zsmul]
  · have hmem : (Nat.card G) • (1 : ExactK0 (finiteModulesExactStructure k[G])) ∈
        (indK0 k (⊥ : Subgroup G)).range := by
      rw [nsmul_one_mem_range_indK0_bot_iff_of_isPGroup p hG]
    rw [← map_nsmul]
    exact hproj _ hmem

/-- **Equal-dimension blindness of `G_0(k[G])` (`COD-343`)**:
any additive invariant `χ : G_0(k[G]) →+ A` assigns the same value to equal-dimension classes. -/
theorem stableK0_hom_eq_of_finrank_eq (p : ℕ) [Fact p.Prime] [CharP k p] (hG : IsPGroup p G)
    {A : Type*} [AddCommGroup A]
    (χ : ExactK0 (finiteModulesExactStructure k[G]) →+ A)
    {x y : ExactK0 (finiteModulesExactStructure k[G])}
    (hdim : finrankK0 k k[G] x = finrankK0 k k[G] y) :
    χ x = χ y := by
  rw [exactK0_eq_finrankK0_smul_one p hG x, exactK0_eq_finrankK0_smul_one p hG y, hdim]

/-- **Half-spin blindness of `G_0(k[G])` (`COD-343` + Barrier B5)**:
representations of the dimensions of `ExtEven k M` and `ExtOdd k M` (`1 ≤ finrank k M`) are
indistinguishable by every additive invariant `χ : G_0(k[G]) →+ A`. -/
theorem stableK0_blind_to_halfSpin (p : ℕ) [Fact p.Prime] [CharP k p] (hG : IsPGroup p G)
    {M : Type*} [AddCommGroup M] [Module k M] [FiniteDimensional k M] (hM : 1 ≤ finrank k M)
    {A : Type*} [AddCommGroup A]
    (χ : ExactK0 (finiteModulesExactStructure k[G]) →+ A)
    (V W : FDRep k G)
    (hV : finrank k V = finrank k (ExtEven k M))
    (hW : finrank k W = finrank k (ExtOdd k M)) :
    χ (fdRepK0RingEquiv k G (ExactK0.of V)) = χ (fdRepK0RingEquiv k G (ExactK0.of W)) := by
  refine stableK0_hom_eq_of_finrank_eq p hG χ ?_
  rw [finrankK0_fdRepK0RingEquiv_of, finrankK0_fdRepK0RingEquiv_of, hV, hW,
    finrank_extEven_eq_extOdd hM]

/-- **Obstruction to descending `sdim mod p` to `G_0(k[G])` (`COD-343`)**:
for an odd prime `p`, no additive homomorphism `χ : G_0(k[G]) →+ ZMod p` can satisfy `χ 1 = 1`
and `χ x = -2` on a 2-dimensional class `x`. -/
theorem stableK0_no_sdim_descend (p : ℕ) [Fact p.Prime] [CharP k p] (hp_odd : p ≠ 2)
    (hG : IsPGroup p G) (x : ExactK0 (finiteModulesExactStructure k[G]))
    (hx_dim : finrankK0 k k[G] x = 2) :
    ¬ ∃ χ : ExactK0 (finiteModulesExactStructure k[G]) →+ ZMod p,
        χ 1 = 1 ∧ χ x = (-2 : ZMod p) := by
  rintro ⟨χ, h1, h2⟩
  have hval : χ x = (2 : ZMod p) := by
    rw [exactK0_eq_finrankK0_smul_one p hG x, hx_dim, map_zsmul, h1]
    norm_num
  have h4 : (4 : ZMod p) = 0 := by
    have heq : (2 : ZMod p) = (-2 : ZMod p) := hval.symm.trans h2
    calc (4 : ZMod p) = 2 + 2 := by ring
      _ = 2 + -2 := by nth_rw 2 [heq]
      _ = 0 := by ring
  have hdvd : p ∣ 4 := (ZMod.natCast_eq_zero_iff 4 p).mp (by simpa using h4)
  have hp : p.Prime := Fact.out
  have hle : p ≤ 4 := Nat.le_of_dvd (by decide) hdvd
  have hge : 2 ≤ p := hp.two_le
  rcases (by omega : p = 3 ∨ p = 4) with rfl | rfl
  · exact absurd hdvd (by decide)
  · exact absurd hp (by decide)

end

end OddPBarriers
