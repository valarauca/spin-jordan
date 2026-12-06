module

public import SpinJordan.Defs
public import Mathlib.FieldTheory.Perfect
import SpinJordan.Proof.Clifford
import Mathlib.Algebra.CharP.Two
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic.LinearCombination

set_option linter.style.header false

/-!
# SpinJordan.Proof.InvariantForm

Proof of `exists_quadraticForm_comp_eq` (extend Lemma 3.1, Dye 1979 Thm. 2): every symplectic
automorphism over a perfect field of characteristic 2 fixes some quadratic form with the same
polar form.
-/

namespace SpinJordan

open Module

private lemma polarBilin_add_linMulLin_self {K V : Type*} [Field K] [CharP K 2]
    [AddCommGroup V] [Module K V] (q : QuadraticForm K V) (ν : Module.Dual K V) :
    (q + QuadraticMap.linMulLin ν ν).polarBilin = q.polarBilin := by
  ext x y
  simp only [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar, add_apply,
    QuadraticMap.linMulLin_apply, map_add]
  linear_combination ν x * ν y * (CharTwo.two_eq_zero (R := K))

public section

/-- **Statement 5, `exists_quadraticForm_comp_eq`** (extend Lemma 3.1, Dye 1979, Thm 2). -/
theorem exists_quadraticForm_comp_eq_proof {K V : Type*} [Field K] [CharP K 2] [PerfectField K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (q₀ : QuadraticForm K V) (g : V ≃ₗ[K] V)
    (hg : ∀ x y, q₀.polarBilin (g x) (g y) = q₀.polarBilin x y) :
    ∃ q : QuadraticForm K V, q.polarBilin = q₀.polarBilin ∧ ∀ x, q (g x) = q x := by
  have hpol : (q₀.comp g.toLinearMap).polarBilin = q₀.polarBilin := by
    ext x y
    simpa [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar] using hg x y
  obtain ⟨μ, hμ⟩ := exists_sq_eq_sub_of_polarBilin_eq hpol
  have hmem : μ ∈ LinearMap.range (1 + g.toLinearMap).dualMap := by
    rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker, Submodule.mem_dualAnnihilator]
    intro v hv
    rw [LinearMap.mem_ker, LinearMap.add_apply, Module.End.one_apply, LinearEquiv.coe_coe] at hv
    have hgv : g v = -v := eq_neg_of_add_eq_zero_right hv
    have h := hμ v
    simp only [QuadraticMap.comp_apply, LinearEquiv.coe_coe, hgv, QuadraticMap.map_neg,
      sub_self] at h
    exact mul_self_eq_zero.mp h
  obtain ⟨ν, hν⟩ := hmem
  have hνμ : ∀ x, μ x = ν x + ν (g x) := fun x ↦ by rw [← hν]; simp
  refine ⟨q₀ + QuadraticMap.linMulLin ν ν, polarBilin_add_linMulLin_self q₀ ν, fun x ↦ ?_⟩
  have h := hμ x
  rw [hνμ x] at h
  simp only [QuadraticMap.comp_apply, LinearEquiv.coe_coe] at h
  simp only [add_apply, QuadraticMap.linMulLin_apply]
  linear_combination h - (ν x * ν x + ν x * ν (g x)) * (CharTwo.two_eq_zero (R := K))

end

end SpinJordan
