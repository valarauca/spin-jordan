/-
Copyright (c) 2026 Spin-Jordan Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Core.CartierLayer
import Core.ExteriorLayerParity
import Core.ShearLayerParity
import Theory.ExteriorPower.HigherWidthExtremal
import Theory.ExteriorPower.TwoBlockLayerParity

/-!
# Higher-Width `exteriorF` Radical Splitting, `pSplit`, and `c = 2` Layer Parity

Thin instantiation of `Core.ShearLayerParity` and `Core.ExteriorLayerParity` for
`ExteriorAlgebra.exteriorF`:
* `isNegligible_exteriorFMap_add_sub`: additive radical-perturbation negligibility on
  `exteriorF K _ p` for distinct finite-dimensional `(M, D_M), (N, D_N)` with `D ^ (p - 1) = 0`,
  valid for all primes `p` (including `p = 2`).
* `hasParity_exteriorF_pSplit`: `pSplit` parity reduction for `exteriorF K (J_{k * p^(i+1) + r}) p`
  across all prime-power scales `p ^ (i + 1)` and all primes `p` (including `p = 2`).
* `hasParity_exteriorF_unip`, `hasLayerParity_exteriorDegP_c2`, and
  `hasParity_exteriorDegP_of_le_two_mul`: unified `exteriorF` parity and `c = 2` layer parity for
  all `w ≤ 2 * p - 1 ∨ (2 * p + 1 ≤ w ∧ 3 * (w - 2 * p) < p - 1)` and degree-`p` parity of
  `⋀^p(J_w)` for all `w ≤ 2 * p` (odd `p ≠ 2`).
-/

open LinearMap Module Module.End
open scoped TensorProduct

namespace Theory.ExteriorPower

universe u
variable {K : Type u} [Field K] {p : ℕ} [Fact p.Prime] [CharP K p]

/-- Additive radical-perturbation negligibility on `exteriorF K _ p` for distinct
finite-dimensional `(M, D_M), (N, D_N)` with `D_M ^ (p - 1) = 0`, `D_N ^ (p - 1) = 0`, and all
primes `p` (including `p = 2`). -/
theorem isNegligible_exteriorFMap_add_sub
    {M : Type u} [AddCommGroup M] [Module K M] [Module.Finite K M]
    {D_M : Module.End K M} (hDM : D_M ^ (p - 1) = 0)
    {N : Type u} [AddCommGroup N] [Module K N] [Module.Finite K N]
    {D_N : Module.End K N} (hDN : D_N ^ (p - 1) = 0)
    {f ρ : M →ₗ[K] N} (hf : f ∘ₗ D_M = D_N ∘ₗ f) (hρ : IsNegligible p D_M D_N ρ) :
    IsNegligible p (ExteriorAlgebra.exteriorFMap K (1 + D_M) p - 1)
      (ExteriorAlgebra.exteriorFMap K (1 + D_N) p - 1)
      (ExteriorAlgebra.exteriorFMap K (f + ρ) p - ExteriorAlgebra.exteriorFMap K f p) := by
  let hS : GradedAlgebra.IsShearExponent K p := .of_prime K p
  refine Core.vanishesBelow_of_equiv_smul (1 : K)
    (Core.exteriorShearLayerEquivF K M hS).symm (Core.exteriorShearLayerEquivF K N hS).symm
    (by simpa only [add_sub_cancel] using
      symm_comp_eq_comp_symm (Core.exteriorShearLayerEquivF_natural hS (1 + D_M)))
    (by simpa only [add_sub_cancel] using
      symm_comp_eq_comp_symm (Core.exteriorShearLayerEquivF_natural hS (1 + D_N))) ?_
    ((Core.exteriorExpAlg K).isNegligible_shearLayerMap_add_sub (Nat.sub_le p 1)
      (Core.singleBlockJordan_exteriorShearLayer hS) hDM hDN hf hρ)
  rw [one_smul, comp_sub, sub_comp,
    symm_comp_eq_comp_symm (Core.exteriorShearLayerEquivF_natural hS (f + ρ)),
    symm_comp_eq_comp_symm (Core.exteriorShearLayerEquivF_natural hS f)]

/-- `pSplit` parity reduction for `exteriorF K (J_{k * p^(i+1) + r}) p` across all prime-power
scales `p ^ (i + 1)`, all `k + 1 ≤ p - 1 ∨ (r = 0 ∧ k ≤ p - 1)`, all `r ≤ p ^ (i + 1)`, and all
primes `p` (including `p = 2`). -/
theorem hasParity_exteriorF_pSplit {i k r : ℕ}
    (hkm : k + 1 ≤ p - 1 ∨ (r = 0 ∧ k ≤ p - 1)) (hr : r ≤ p ^ (i + 1))
    (h1 : HasLayerParity
      (M := ExteriorAlgebra.exteriorF K ((Fin (p ^ (i + 1) - r) → K) ⊗[K] (Fin k → K)) p) p
      (ExteriorAlgebra.exteriorFMap K
        (1 + (JordanBlock.shift K k).lTensor (Fin (p ^ (i + 1) - r) → K)) p - 1)
      (ExteriorAlgebra.exteriorFMap K
        ((JordanBlock.unip K (p ^ (i + 1) - r)).rTensor (Fin k → K)) p)
      (k * p ^ (i + 1) + r))
    (h2 : HasLayerParity
      (M := ExteriorAlgebra.exteriorF K ((Fin r → K) ⊗[K] (Fin (k + 1) → K)) p) p
      (ExteriorAlgebra.exteriorFMap K
        (1 + (JordanBlock.shift K (k + 1)).lTensor (Fin r → K)) p - 1)
      (ExteriorAlgebra.exteriorFMap K
        ((JordanBlock.unip K r).rTensor (Fin (k + 1) → K)) p)
      (k * p ^ (i + 1) + r)) :
    HasParity p (ExteriorAlgebra.exteriorFMap K (JordanBlock.unip K (k * p ^ (i + 1) + r)) p - 1)
      (k * p ^ (i + 1) + r) := by
  let hS : GradedAlgebra.IsShearExponent K p := .of_prime K p
  have hsh := (Core.exteriorExpAlg K).hasParity_shearLayer_pSplit (Nat.sub_le p 1)
    (Core.singleBlockJordan_exteriorShearLayer hS) hkm hr
    ((hasLayerParity_iff_of_equiv (Core.exteriorShearLayerEquivF K _ hS)
      (intertwine_sub_one_iff.mpr (Core.exteriorShearLayerEquivF_natural hS _))
      (Core.exteriorShearLayerEquivF_natural hS _)).mpr h1)
    ((hasLayerParity_iff_of_equiv (Core.exteriorShearLayerEquivF K _ hS)
      (intertwine_sub_one_iff.mpr (Core.exteriorShearLayerEquivF_natural hS _))
      (Core.exteriorShearLayerEquivF_natural hS _)).mpr h2)
  exact (hasParity_iff_of_equiv (Core.exteriorShearLayerEquivF K _ hS)
    (intertwine_sub_one_iff.mpr (Core.exteriorShearLayerEquivF_natural hS _))).mp hsh

section UnifiedParity

variable {w : ℕ} (hp2 : p ≠ 2)
  (hw : w ≤ 2 * p - 1 ∨ (2 * p + 1 ≤ w ∧ 3 * (w - 2 * p) < p - 1))
include hp2 hw

/-- Unified Theorem 8 `exteriorF` parity for all odd primes `p ≠ 2` and all
`w ≤ 2 * p - 1 ∨ (2 * p + 1 ≤ w ∧ 3 * (w - 2 * p) < p - 1)`, subsuming `w ≤ 2 * p - 2`,
the extremal `w = 2 * p - 1`, and the `k = 2` vanishing range (including `w = 2 * p + 1` for
`5 ≤ p`). -/
theorem hasParity_exteriorF_unip :
    HasParity p (ExteriorAlgebra.exteriorFMap K (JordanBlock.unip K w) p - 1) w := by
  have hp : p.Prime := Fact.out
  obtain ⟨hp3, hodd⟩ := DistSl2.odd_prime_bounds hp2
  have h2_lp : ∀ m ε, m ≤ p - 1 → (m + 1) % 2 = ε % 2 →
      HasLayerParity (M := ExteriorAlgebra.exteriorF K ((Fin m → K) ⊗[K] (Fin 2 → K)) p) p
        (ExteriorAlgebra.exteriorFMap K (1 + (JordanBlock.shift K 2).lTensor (Fin m → K)) p - 1)
        (ExteriorAlgebra.exteriorFMap K ((JordanBlock.unip K m).rTensor (Fin 2 → K)) p) ε := by
    intro m ε hm hmod
    have h2 : (JordanBlock.unip K 2).lTensor (Fin m → K) =
        (1 : Module.End K _) + (JordanBlock.shift K 2).lTensor (Fin m → K) :=
      TensorProduct.ext' fun _ _ => by simp [JordanBlock.unip]
    exact (congrArg (fun f => HasLayerParity
      (M := ExteriorAlgebra.exteriorF K ((Fin m → K) ⊗[K] (Fin 2 → K)) p) p
      (ExteriorAlgebra.exteriorFMap K f p - 1)
      (ExteriorAlgebra.exteriorFMap K ((JordanBlock.unip K m).rTensor (Fin 2 → K)) p) ε) h2).mp
      ((hasLayerParity_exteriorF_tensor_two_of_le_sub_one (K := K) (p := p) hp2 hm).congr_mod hmod)
  rcases hw with hw1 | ⟨hw_lo, hw_hi⟩
  · by_cases hwp : w ≤ p
    · exact hasParity_exteriorFMap_unip (R := K) hp.two_le
        (fun _ => choose_prime_eq_zero_of_natCast_eq_zero hp (CharP.cast_eq_zero K p)) dvd_rfl hwp
    · let r := w - p
      have hw_eq : w = 1 * p ^ (0 + 1) + r := by rw [pow_one, one_mul]; omega
      rw [hw_eq]
      refine hasParity_exteriorF_pSplit (K := K) (i := 0) (k := 1) (r := r)
        (Or.inl (by omega)) (by rw [pow_one]; omega) ?_ ?_
      · exact Core.hasLayerParity_exteriorF_tensor_one (JordanBlock.unip K (p ^ (0 + 1) - r))
          ((hasParity_exteriorFMap_unip (R := K) hp.two_le
            (fun _ => choose_prime_eq_zero_of_natCast_eq_zero hp (CharP.cast_eq_zero K p))
            dvd_rfl (by rw [pow_one]; omega)).congr_mod (by rw [pow_one, one_mul]; omega))
      · exact h2_lp r _ (by omega) (by rw [pow_one, one_mul]; omega)
  · let r := w - 2 * p
    have hw_eq : w = 2 * p ^ (0 + 1) + r := by rw [pow_one]; omega
    rw [hw_eq]
    refine hasParity_exteriorF_pSplit (K := K) (i := 0) (k := 2) (r := r)
      (Or.inl (by omega)) (by rw [pow_one]; omega) ?_ ?_
    · exact h2_lp (p ^ (0 + 1) - r) _ (by rw [pow_one]; omega) (by rw [pow_one]; omega)
    · have : Subsingleton ↥(⋀[K]^(p - 1) ((Fin r → K) ⊗[K] (Fin 3 → K))) :=
        exteriorPower.subsingleton_of_finrank_lt (by
          rw [Module.finrank_tensorProduct, Module.finrank_fin_fun, Module.finrank_fin_fun]
          omega)
      have : Subsingleton (ExteriorAlgebra.exteriorF K ((Fin r → K) ⊗[K] (Fin 3 → K)) p) :=
        ExteriorAlgebra.subsingleton_exteriorF_of_subsingleton K _ p
      exact ⟨Subsingleton.elim _ _, fun _ _ _ => HasParity.of_subsingleton _⟩

/-- Unified Theorem 8 `c = 2` layer parity of `⋀^p(J_w ⊗ J_2)` for all odd primes `p ≠ 2` and
all `w ≤ 2 * p - 1 ∨ (2 * p + 1 ≤ w ∧ 3 * (w - 2 * p) < p - 1)`, matching
`Core.GradedExpAlg.HasPSplitBlockLayerParity`. -/
theorem hasLayerParity_exteriorDegP_c2 :
    HasLayerParity p
      (exteriorPower.map p (1 + (JordanBlock.shift K 2).lTensor (Fin w → K)) - 1)
      (exteriorPower.map p ((JordanBlock.unip K w).rTensor (Fin 2 → K)))
      (p * (w + 2) + 1) := by
  obtain ⟨_, hodd⟩ := DistSl2.odd_prime_bounds hp2
  have h2 : (1 : Module.End K _) + (JordanBlock.shift K 2).lTensor (Fin w → K) =
      (JordanBlock.unip K 2).lTensor (Fin w → K) :=
    TensorProduct.ext' fun _ _ => by simp [JordanBlock.unip]
  rw [h2]
  exact ((Core.hasLayerParity_exterior_tensor_two_iff hp2 ⟨w, JordanBlock.shift_pow_self K w⟩
      (HasParity.shift fun _ => rfl)).mpr (hasParity_exteriorF_unip hp2 hw)).congr_mod
    (by rw [Nat.add_mod (p * _), Nat.mul_mod, hodd]; omega)

end UnifiedParity

/-- All-scale (`p ^ (i + 1)`) degree-`p` exterior parity reflection: for any odd prime `p ≠ 2`,
any `i : ℕ`, and any `r ≤ p ^ (i + 1)` in the Theorem 8 `c = 2` range, degree-`p` exterior parity
at `p ^ (i + 1) - r` lifts to `p ^ (i + 1) + r`. -/
theorem hasParity_exteriorDegP_add_of_sub {i r : ℕ} (hp2 : p ≠ 2) (hr_le : r ≤ p ^ (i + 1))
    (hr : r ≤ 2 * p - 1 ∨ (2 * p + 1 ≤ r ∧ 3 * (r - 2 * p) < p - 1))
    (hsub : HasParity p (exteriorPower.map p (JordanBlock.unip K (p ^ (i + 1) - r)) - 1)
      (p * (p ^ (i + 1) - r - 1) + 1)) :
    HasParity p (exteriorPower.map p (JordanBlock.unip K (p ^ (i + 1) + r)) - 1)
      (p * (p ^ (i + 1) + r - 1) + 1) := by
  have hp : p.Prime := Fact.out
  obtain ⟨hp3, hodd⟩ := DistSl2.odd_prime_bounds hp2
  have hq_odd : (p ^ (i + 1)) % 2 = 1 := by
    rw [Nat.pow_mod, hodd, one_pow, Nat.one_mod]
  have hq_pos : 1 ≤ p ^ (i + 1) := Nat.one_le_pow _ _ hp.pos
  have hres := (Core.exteriorExpAlg K).hasParity_pSplit (i := i) (k := 1) (r := r) (n := p)
    (Core.hasSingleBlockSplitting_exteriorExpAlg p p)
    ⟨hr_le, Or.inl (by omega),
      fun a hap ha => by
        rw [show a = p from le_antisymm ha hap]
        refine (Core.exteriorExpAlg K).hasLayerParity_tensor_one _ ?_
        rw [Core.exteriorExpAlg_map]
        rcases eq_or_lt_of_le hr_le with hEq | hlt
        · have := exteriorPower.subsingleton_of_finrank_lt (R := K)
            (M := Fin (p ^ (i + 1) - r) → K) (m := p) (by rw [Module.finrank_fin_fun]; omega)
          exact HasParity.of_subsingleton _
        · refine hsub.congr_mod ?_
          rw [one_mul, Nat.add_mod (p * _), Nat.add_mod (p * _), Nat.mul_mod p, Nat.mul_mod p, hodd]
          omega,
      fun b hbp hb => by
        rw [show b = p from le_antisymm hb hbp]
        change HasLayerParity p ((Core.exteriorExpAlg K).map p _ - 1)
          ((Core.exteriorExpAlg K).map p _) _
        rw [Core.exteriorExpAlg_map, Core.exteriorExpAlg_map]
        refine (hasLayerParity_exteriorDegP_c2 (K := K) (p := p) (w := r) hp2 hr).congr_mod ?_
        rw [one_mul, Nat.add_mod (p * _), Nat.add_mod (p * _), Nat.mul_mod p, Nat.mul_mod p, hodd]
        omega⟩
  rw [one_mul, Core.exteriorExpAlg_map] at hres
  exact hres

/-- Degree-`p` exterior parity of `⋀^p(J_w)` for all odd primes `p ≠ 2` and all `w ≤ 2 * p`
(including `w = 2 * p`), via `hasParity_exteriorDegP_add_of_sub`. -/
theorem hasParity_exteriorDegP_of_le_two_mul {w : ℕ} (hp2 : p ≠ 2) (hw : w ≤ 2 * p) :
    HasParity p (exteriorPower.map p (JordanBlock.unip K w) - 1) (p * (w - 1) + 1) := by
  have hp : p.Prime := Fact.out
  obtain ⟨hp3, hodd⟩ := DistSl2.odd_prime_bounds hp2
  rcases lt_trichotomy p w with hgt | rfl | hlt
  · have hw_eq : w = p ^ (0 + 1) + (w - p) := by rw [pow_one]; omega
    rw [hw_eq]
    refine hasParity_exteriorDegP_add_of_sub (i := 0) (r := w - p) hp2
      (by rw [pow_one]; omega) (Or.inl (by omega)) ?_
    have := exteriorPower.subsingleton_of_finrank_lt (R := K)
      (M := Fin (p ^ (0 + 1) - (w - p)) → K) (m := p)
      (by rw [Module.finrank_fin_fun, pow_one]; omega)
    exact HasParity.of_subsingleton _
  · rw [exteriorPower.map_eq_det_smul_of_equiv hp.one_le
        (exteriorPower.topBasisEquiv (Pi.basisFun K (Fin p)) (Fintype.card_fin p)),
      JordanBlock.det_unip, one_smul, ← Module.End.one_eq_id, sub_self]
    exact HasParity.zero.congr_mod (by rw [Nat.add_mod (p * _), Nat.mul_mod, hodd]; omega)
  · have := exteriorPower.subsingleton_of_span_eq_top (m := p) (Pi.basisFun K (Fin w))
      (Module.Basis.span_eq _) (by simpa using hlt)
    exact HasParity.of_subsingleton _

end Theory.ExteriorPower
