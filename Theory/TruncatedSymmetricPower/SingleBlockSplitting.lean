/-
Copyright (c) 2026 Spin-Jordan Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Core.ExpAlgParity
import Core.SymondsDuality

/-! # Unconditional Single-Block Radical Splitting for Truncated Symmetric Powers (Theorem 4) -/

open LinearMap Module.End TruncatedSymmetricAlgebra

namespace Theory.TruncatedSymmetricPower

universe u

/-- Base degree `m = p` single-block radical negligibility over `[CommRing R]` (`a, b ≤ p`). -/
theorem isNegligible_truncSymDegP_of_isInRad {R : Type u} [CommRing R] {p a b : ℕ}
    (hp : p.Prime) (hp0 : (p : R) = 0) (hap : a ≤ p) (hbp : b ≤ p)
    {T : (Fin a → R) →ₗ[R] (Fin b → R)}
    (hT : IsInRad p (JordanBlock.shift R a) (JordanBlock.shift R b) T) :
    IsNegligible p (mapDeg R p (JordanBlock.unip R a) p - 1)
      (mapDeg R p (JordanBlock.unip R b) p - 1) (mapDeg R p T p) := by
  have hp2 := hp.two_le
  have hp1 : p ^ 1 = p := pow_one p
  by_cases h1 : a ≤ 1 ∨ b ≤ 1
  · have hle {x} (hx : x ≤ 1) : Fintype.card (Fin x) * (p - 1) < p := (Fintype.card_fin x).symm ▸
      lt_of_le_of_lt (Nat.mul_le_mul_right (p - 1) hx) (by rw [one_mul]; omega)
    exact VanishesBelow.of_subsingleton (h1.imp
      (fun h => subsingleton_homogeneousSubmodule_pi R p (hle h))
      (fun h => subsingleton_homogeneousSubmodule_pi R p (hle h))) _
  by_cases hab : a ≠ b
  · simpa only [hp1] using Core.isNegligible_truncSymDegP_of_lt_add_ne hp hp0 (N := 1)
      (by omega) (by omega) (by omega) (by omega) hab hT.intertwine
  obtain rfl : a = b := not_ne_iff.mp hab
  obtain ⟨T', hT', hfac⟩ := rad_jordanBlock_factors hT.intertwine
    (hT.bottomLayer_eq_zero (a - 1) (by omega))
  have hneg := Core.isNegligible_truncSymDegP_of_lt_add_ne hp hp0 (N := 1) (by omega) (by omega)
    (by omega) (by omega) (by omega) (LinearMap.ext fun _ => funext fun _ => rfl :
      shiftProj R a ∘ₗ JordanBlock.shift R a = JordanBlock.shift R (a - 1) ∘ₗ shiftProj R a)
  rw [hp1] at hneg
  rw [hfac, ← comp_assoc, mapDeg_comp]
  exact hneg.comp_left ((Core.truncSymExpAlg R p hp.one_lt
    (fun _ => choose_prime_eq_zero_of_natCast_eq_zero hp hp0)).map_intertwine_sub_one
    (by rw [comp_assoc, hT', ← comp_assoc, (LinearMap.ext fun _ => funext fun _ => rfl :
      shiftIncl R a ∘ₗ JordanBlock.shift R (a - 1) = JordanBlock.shift R a ∘ₗ shiftIncl R a),
      comp_assoc]) p)

variable {K : Type u} [Field K] {p : ℕ} [Fact p.Prime] [CharP K p]

/-- Unconditional all-primes, all-degrees `HasSingleBlockSplitting` for `Core.truncSymExpAlg`. -/
theorem hasSingleBlockSplitting_truncSymExpAlg (d : ℕ)
    (hp1 : 1 < p := (Fact.out : p.Prime).one_lt)
    (hchoose : ∀ k, 0 < k → k < p → (p.choose k : K) = 0 :=
      fun _ => choose_prime_eq_zero_of_natCast_eq_zero Fact.out (CharP.cast_eq_zero K p)) :
    Core.HasSingleBlockSplitting (Core.truncSymExpAlg K p hp1 hchoose) p d := by
  refine (Core.truncSymExpAlg K p hp1 hchoose).hasSingleBlockSplitting_of_prime_pow d
    fun {a b} _ hap _ hbp {T} hT {e} he1 _ => ?_
  rcases eq_or_lt_of_le he1 with rfl | he2
  · rw [pow_one]
    exact isNegligible_truncSymDegP_of_isInRad Fact.out (CharP.cast_eq_zero K p) hap hbp hT
  · refine VanishesBelow.of_subsingleton (Or.inl (subsingleton_homogeneousSubmodule_pi K p ?_)) _
    exact (Fintype.card_fin a).symm ▸ lt_of_le_of_lt (Nat.mul_le_mul_right (p - 1) hap)
      (lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left (by omega) (Fact.out : p.Prime).pos)
        (pow_two p ▸ Nat.pow_le_pow_right (Fact.out : p.Prime).pos he2))

section MultiBlock

variable {M N : Type*} [AddCommGroup M] [Module K M] [Module.Finite K M]
  [AddCommGroup N] [Module K N] [Module.Finite K N]
  {D_M : Module.End K M} {D_N : Module.End K N} (hDM : D_M ^ p = 0) (hDN : D_N ^ p = 0)
include hDM hDN

/-- **Theorem 4(2):** multi-block additive radical perturbation negligibility for all `p, n`. -/
theorem isNegligible_truncSym_mapDeg_add_sub {f ρ : M →ₗ[K] N} (hf : f ∘ₗ D_M = D_N ∘ₗ f)
    (hρ : IsInRad p D_M D_N ρ) (n : ℕ) :
    IsNegligible p (mapDeg K p (1 + D_M) n - 1) (mapDeg K p (1 + D_N) n - 1)
      (mapDeg K p (f + ρ) n - mapDeg K p f n) := by
  let eM := (Module.finBasis K M).equivFun
  let eN := (Module.finBasis K N).equivFun
  have heM := intertwine_of_conj_eq (e := eM) (A := D_M) rfl
  have heN := intertwine_of_conj_eq (e := eN) (A := D_N) rfl
  have hf' : (eN.toLinearMap ∘ₗ f ∘ₗ eM.symm.toLinearMap) ∘ₗ eM.conj D_M =
      eN.conj D_N ∘ₗ (eN.toLinearMap ∘ₗ f ∘ₗ eM.symm.toLinearMap) := LinearMap.ext fun v => by
    simpa [LinearEquiv.conj_apply] using congrArg eN (LinearMap.congr_fun hf (eM.symm v))
  have hres :=
    (Core.truncSymExpAlg K p (Fact.out : p.Prime).one_lt fun _ =>
      choose_prime_eq_zero_of_natCast_eq_zero Fact.out
        (CharP.cast_eq_zero K p)).map_add_sub_isNegligible
      (hasSingleBlockSplitting_truncSymExpAlg n) (pow_eq_zero_of_equiv eM heM hDM)
      (pow_eq_zero_of_equiv eN heN hDN) hf' (hρ.of_equiv eM eN heM heN) le_rfl
  convert hres.of_equiv (mapDegEquiv p eM.symm n) (mapDegEquiv p eN.symm n)
    (mapDegEquiv_intertwine_one_add p n eM.symm (symm_comp_eq_comp_symm heM))
    (mapDegEquiv_intertwine_one_add p n eN.symm (symm_comp_eq_comp_symm heN)) using 1
  rw [sub_comp, comp_sub, Core.truncSymExpAlg_map, Core.truncSymExpAlg_map,
    mapDegEquiv_toLinearMap,
    show (mapDegEquiv p eM.symm n).symm.toLinearMap = mapDeg K p eM.toLinearMap n from rfl,
    ← mapDeg_comp, ← mapDeg_comp, ← mapDeg_comp, ← mapDeg_comp]
  congr 2 <;> exact LinearMap.ext fun v => by simp

/-- **Theorem 4(1):** multi-block radical morphism negligibility for all `p ≥ 2` and `m ≥ 1`. -/
theorem isNegligible_truncSym_mapDeg_of_isInRad {T : M →ₗ[K] N} (hT : IsInRad p D_M D_N T)
    {m : ℕ} (hm : 1 ≤ m) :
    IsNegligible p (mapDeg K p (1 + D_M) m - 1) (mapDeg K p (1 + D_N) m - 1) (mapDeg K p T m) := by
  simpa only [zero_add, mapDeg_zero_of_pos K p hm, sub_zero] using
    isNegligible_truncSym_mapDeg_add_sub hDM hDN (f := 0) (by simp) hT m

end MultiBlock

/-- **Theorem 4 Corollary:** unconditional all-primes, all-degrees `pSplit` parity transfer. -/
theorem hasParity_truncSym_pSplit {i k r n : ℕ}
    (h : (Core.truncSymExpAlg K p (Fact.out : p.Prime).one_lt fun _ =>
      choose_prime_eq_zero_of_natCast_eq_zero Fact.out (CharP.cast_eq_zero K p)).PSplitHypothesis
      p i k r n) :
    HasParity p (mapDeg K p (JordanBlock.unip K (k * p ^ (i + 1) + r)) n - 1)
      (n * (k * p ^ (i + 1) + r - 1) + 1) :=
  (Core.truncSymExpAlg K p (Fact.out : p.Prime).one_lt fun _ =>
    choose_prime_eq_zero_of_natCast_eq_zero Fact.out (CharP.cast_eq_zero K p)).hasParity_pSplit
    (hasSingleBlockSplitting_truncSymExpAlg n) h

end Theory.TruncatedSymmetricPower
