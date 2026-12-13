/-
Copyright (c) 2026 Spin-Jordan Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Core.CartierLayer
import Core.SymondsDuality
import ForMathlib.LinearAlgebra.CyclicModule.RegularCartier
import ForMathlib.RepresentationTheory.Symmetric.GradedCoinvariants

/-!
# Exact `c = 2` Layer Decomposition and Layer Parity of `S̄^p(J_w ⊗ J_2)`

Establishes Theorem 6 uniformly for all `w ≤ p`:
* `sameModIp_cartierHMap_unip`: `cartierH(J_w) ≡ J_{w - 2} (mod I_p)` for all `w ≤ p` and all
  primes `p ≥ 2` (unifying `w ≤ 1`, `2 ≤ w < p`, and `w = p`).
* `sameModIp_cartierQMap_unip`: `cartierQ(J_w) ≡ J_{w - 2} ⊕ J_w (mod I_p)` for all `w ≤ p` and
  all primes `p ≥ 2`.
* `hasParity_cartierHMap_unip`: parity `w` for `cartierH(J_w)` (`w ≤ p`, all primes `p ≥ 2`).
* `hasLayerParity_truncSymDegP_c2`: Theorem 6 — `HasLayerParity` of `S̄^p(J_w ⊗ J_2)` with exact
  parity `p * (w + 2) + 1` for all odd primes `p ≠ 2` and all `w ≤ p`.
-/

open LinearMap Module Module.End TruncatedSymmetricAlgebra
open scoped TensorProduct

namespace Theory.TruncatedSymmetricPower

universe u

variable {K : Type u} [Field K] {p : ℕ} [Fact p.Prime] [CharP K p]

section TwoLeLt

variable {w : ℕ} (hS : GradedAlgebra.IsShearExponent K p)
  [((truncIdeal K p (Fin w → K)).restrictScalars K).IsCoideal]

omit [CharP K p] in
/-- Modular dimension `finrank K (cartierH (Fin w → K)) % p = w - 2` for `2 ≤ w < p`, derived via
`finrank_bottomLayer_sub_two_add_mul`, `finrank_bottomLayer_sub_two_cartier`, and
`finrank_mod_eq_sum_bottomLayer`. -/
private theorem finrank_cartierH_mod_eq (hw2 : 2 ≤ w) (hwp : w < p)
    (hfree_sym : IsFreeNilpotent
      (SymmetricAlgebra.mapDeg K (JordanBlock.unip K w) (p - 1) - 1) p)
    (htr_pow : (mapDeg K p (JordanBlock.unip K w) p - 1) ^ p = 0)
    (htr_equiv : ∀ j < p - 1,
      BottomLayer (mapDeg K p (JordanBlock.unip K w) p - 1) j ≃ₗ[K]
        BottomLayer (JordanBlock.shift K (p ^ 1 + p ^ (1 - 1) - w)) j) :
    Module.finrank K (cartierH K (Fin w → K) hS.two_le) % p = w - 2 := by
  have hp : p.Prime := Fact.out
  let V := Fin w → K
  let d := p ^ 1 + p ^ (1 - 1) - w
  have hd : d = p + 1 - w := by simp [d]
  have hfin_sym_mod :
      Module.finrank K ↥(TauCeti.SymmetricAlgebra.homogeneousSubmodule K V (p - 1)) % p = 0 := by
    rw [finrank_mod_eq_sum_bottomLayer _ hfree_sym.pow_eq_zero (Module.rank_lt_aleph0 K _),
      Finset.sum_eq_zero fun j hj => ?_, Nat.zero_mod]
    have := ((isFreeNilpotent_iff_subsingleton_bottomLayer _ p).mp hfree_sym).2 j
      (Finset.mem_range.mp hj)
    simp [Module.finrank_zero_of_subsingleton]
  have hfin_tr_mod :
      Module.finrank K ↥(TruncatedSymmetricAlgebra.homogeneousSubmodule K p V p) % p =
        (p + 1 - w) % p := by
    have h1 := finrank_mod_eq_sum_bottomLayer (mapDeg K p (JordanBlock.unip K w) p - 1)
      htr_pow (Module.rank_lt_aleph0 K _)
    have h2 := finrank_mod_eq_sum_bottomLayer (JordanBlock.shift K d) (n := p)
      (JordanBlock.shift_pow_eq_zero_of_le K (show d ≤ p by rw [hd]; omega))
      (Module.rank_lt_aleph0 K _)
    rw [Module.finrank_fin_fun] at h2
    exact h1.trans <| (congrArg (· % p) <| Finset.sum_congr rfl fun j hj =>
      congrArg ((j + 1) * ·) (htr_equiv j (Finset.mem_range.mp hj)).finrank_eq).trans <|
      h2.symm.trans (congrArg (· % p) hd)
  have hadd := finrank_bottomLayer_sub_two_add_mul K V hS
  rw [finrank_bottomLayer_sub_two_cartier K hS V (Module.rank_lt_aleph0 K _),
    Module.finrank_fin_fun] at hadd
  have hmod := congrArg (· % p) hadd
  rw [Nat.mul_mod, hfin_sym_mod, zero_mul, Nat.zero_mod, Nat.add_mod, Nat.add_mod, Nat.mul_mod,
    hfin_tr_mod, Nat.mod_eq_of_lt (show p + 1 - w < p by omega)] at hmod
  have hlt := Nat.mod_lt (Module.finrank K (cartierH K V hS.two_le)) hp.pos
  have hzero : (Module.finrank K (cartierH K V hS.two_le) % p + w + 2 * (p + 1 - w)) % p = 0 := by
    simpa [Nat.add_mod, Nat.mul_mod] using hmod
  obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero hzero
  have hq2 : q = 2 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hltq | hgtq
    · have := Nat.mul_le_mul_left p (show q ≤ 1 by omega)
      omega
    · have := Nat.mul_le_mul_left p (show 3 ≤ q by omega)
      omega
  subst hq2
  change Module.finrank K (cartierH K V hS.two_le) % p = w - 2
  omega

/-- Exact `C_p`-class of `cartierH(J_w)` for `2 ≤ w < p` via `Core.SymondsDuality`,
`cartierQShortExact`, `ShortExact.nonFreeCount_right_le_add`, `finrank_mod_eq_sum_bottomLayer`,
and `bottomLayerEquivShiftOfNonFreeCountLeOne` (no `w = 2` vs `3 ≤ w < p` split). -/
private theorem sameModIp_cartierHMap_unip_of_two_le_lt (hw2 : 2 ≤ w) (hwp : w < p)
    (hH_pow : (cartierHMap K hS (JordanBlock.unip K w) - 1) ^ p = 0) :
    SameModIp p (cartierHMap K hS (JordanBlock.unip K w) - 1)
      (JordanBlock.shift K (w - 2)) := by
  have hp : p.Prime := Fact.out
  have hp0 : (p : K) = 0 := CharP.cast_eq_zero K p
  let V := Fin w → K
  have hfree_sym : IsFreeNilpotent
      (SymmetricAlgebra.mapDeg K (JordanBlock.unip K w) (p - 1) - 1) p := by
    simpa [pow_one] using Core.isFreeNilpotent_symJordan_of_lt_add (R := K) hp hp0 (N := 1) le_rfl
      (by simpa [pow_one] using hwp.le) (by omega)
      (by simpa [pow_one] using (by omega : p < w + (p - 1)))
  let N_ten := TensorProduct.map (SymmetricAlgebra.mapDeg K (JordanBlock.unip K w) (p - 1))
    (JordanBlock.unip K w) - 1
  have hten_eq : N_ten = groupTensor
      (SymmetricAlgebra.mapDeg K (JordanBlock.unip K w) (p - 1) - 1) (JordanBlock.shift K w) := by
    refine (eq_sub_of_add_eq' ?_).symm
    rw [one_add_groupTensor, add_sub_cancel]
    rfl
  have hfree_ten : IsFreeNilpotent N_ten p :=
    hten_eq ▸ hfree_sym.groupTensor_left hp.one_le (fun _ => hS.choose_eq_zero)
      (JordanBlock.shift_pow_eq_zero_of_le K hwp.le)
  have htrunc_int : truncMulVec K p V ∘ₗ N_ten =
      (mapDeg K p (JordanBlock.unip K w) p - 1) ∘ₗ truncMulVec K p V := by
    simp only [N_ten, comp_sub, sub_comp, Module.End.one_eq_id, comp_id, id_comp]
    exact congrArg (· - truncMulVec K p V)
      (truncMulVec_naturality K (Nat.le_of_succ_le hS.two_le) (JordanBlock.unip K w)).symm
  let S₁ := ShortExact.ofKer (truncMulVec K p V) (truncMulVec_surjective K V hS) htrunc_int
  let d := p ^ 1 + p ^ (1 - 1) - w
  have hd : d = p + 1 - w := by simp [d]
  have htr_equiv : ∀ j < p - 1,
      BottomLayer (mapDeg K p (JordanBlock.unip K w) p - 1) j ≃ₗ[K]
        BottomLayer (JordanBlock.shift K d) j := fun j hj =>
    Core.truncSymDegP_bottomLayerEquiv_of_lt_add (R := K) hp hp0 (N := 1) (w := w) le_rfl
      (by simpa [pow_one] using hwp.le) (by simpa [pow_one] using (by omega : p < w + p))
      (by simpa [pow_one] using hj)
  have hnfc_tr : nonFreeCount K (mapDeg K p (JordanBlock.unip K w) p - 1) p = 1 := by
    have hsum : nonFreeCount K (mapDeg K p (JordanBlock.unip K w) p - 1) p =
        nonFreeCount K (JordanBlock.shift K d) p :=
      Finset.sum_congr rfl fun j hj => (htr_equiv j (Finset.mem_range.mp hj)).finrank_eq
    rw [hsum, nonFreeCount_shift, hd]
    simp [show 1 ≤ p + 1 - w ∧ p + 1 - w < p by omega]
  have hnfc_ker : nonFreeCount K
      (tensorKerEnd K (JordanBlock.unip K w) (truncMulVec K p V)
        (truncMulVec_naturality K (Nat.le_of_succ_le hS.two_le) (JordanBlock.unip K w))) p = 1 :=
    (S₁.nonFreeCount_eq_of_isFreeNilpotent hfree_ten).symm.trans hnfc_tr
  let S₂ := cartierQShortExact K hS (JordanBlock.unip K w)
  have hker_pow : (tensorKerEnd K (JordanBlock.unip K w) (truncMulVec K p V)
      (truncMulVec_naturality K (Nat.le_of_succ_le hS.two_le) (JordanBlock.unip K w))) ^ p = 0 :=
    S₁.pow_eq_zero_left hfree_ten.pow_eq_zero
  have hnfc_Q : nonFreeCount K (cartierQMap K hS (JordanBlock.unip K w) - 1) p ≤ 2 :=
    (S₂.nonFreeCount_right_le_add (Module.rank_lt_aleph0 K _) hker_pow).trans_eq <| by
      rw [hnfc_ker, hnfc_tr]
  have hnfc_frob : nonFreeCount K (frobTwistMap K p (JordanBlock.unip K w) - 1) p = 1 := by
    obtain ⟨eF, heF⟩ := Core.exists_equiv_frobTwistMap_of_isNilpotent (K := K) hS.ne_zero
      (fun _ => hS.choose_eq_zero) ⟨w, JordanBlock.shift_pow_self K w⟩
    rw [JordanBlock.unip, frobTwistMap_one_add_sub_one K hS.ne_zero (fun _ => hS.choose_eq_zero)
        (JordanBlock.shift K w),
      nonFreeCount_eq_of_equiv eF heF p, nonFreeCount_shift]
    simp [show 1 ≤ w ∧ w < p by omega]
  have hnfc_H : nonFreeCount K (cartierHMap K hS (JordanBlock.unip K w) - 1) p ≤ 1 := by
    rw [nonFreeCount_eq_of_equiv (cartierSplitting K hS V)
        (cartierSplitting_intertwine K hS (JordanBlock.unip K w)) p,
      nonFreeCount_prodMap _ _ p (Module.rank_lt_aleph0 K _) (Module.rank_lt_aleph0 K _),
      hnfc_frob] at hnfc_Q
    omega
  have hfin_H_mod := finrank_cartierH_mod_eq hS hw2 hwp hfree_sym
    (S₁.pow_eq_zero_right hfree_ten.pow_eq_zero) htr_equiv
  exact SameModIp.of_bottomLayerEquiv dvd_rfl hH_pow
    (JordanBlock.shift_pow_eq_zero_of_le K (by omega)) fun j hj _ =>
      bottomLayerEquivShiftOfNonFreeCountLeOne _ hH_pow hnfc_H hfin_H_mod hj

end TwoLeLt

/-- Exact `C_p`-class of `cartierH(J_w)` for ALL `w ≤ p` and ALL primes `p ≥ 2`
(unifying `w ≤ 1`, `2 ≤ w < p`, and `w = p`). -/
theorem sameModIp_cartierHMap_unip {w : ℕ} (hwp : w ≤ p) :
    SameModIp p (cartierHMap K (.of_prime K p) (JordanBlock.unip K w) - 1)
      (JordanBlock.shift K (w - 2)) := by
  have hp : p.Prime := Fact.out
  have hp0 : (p : K) = 0 := CharP.cast_eq_zero K p
  have hS : GradedAlgebra.IsShearExponent K p := .of_prime K p
  have := hS.isCoideal_truncIdeal (Fin w → K)
  have hH_pow : (cartierHMap K hS (JordanBlock.unip K w) - 1) ^ p = 0 :=
    cartierHMap_sub_one_pow_eq_zero K hS hp.one_le (fun _ => hS.choose_eq_zero) <| by
      simpa [pow_one] using JordanBlock.unip_pow_prime_pow_eq_one (R := K) (N := 1) hp hp0
        (show w ≤ p ^ 1 by simpa using hwp)
  if hw1 : w ≤ 1 then
    have : Subsingleton (cartierH K (Fin w → K) hS.two_le) :=
      subsingleton_cartierH_of_span_singleton K hS.two_le (v := fun _ : Fin w => (1 : K))
        (eq_top_iff.mpr fun f _ => Submodule.mem_span_singleton.mpr <|
          if h0 : 0 < w then ⟨f ⟨0, h0⟩, funext fun i => by
            rw [show i = ⟨0, h0⟩ from Fin.ext (by omega)]
            simp⟩
          else ⟨0, funext fun i => absurd i.2 (by omega)⟩)
    have : Subsingleton (Fin (w - 2) → K) := by
      rw [show w - 2 = 0 by omega]
      infer_instance
    exact SameModIp.of_bottomLayerEquiv dvd_rfl (Subsingleton.elim _ _) (Subsingleton.elim _ _)
      fun _ _ _ => LinearEquiv.ofSubsingleton _ _
  else if hlt : w < p then
    exact sameModIp_cartierHMap_unip_of_two_le_lt hS (by omega) hlt hH_pow
  else
    obtain rfl : w = p := by omega
    exact SameModIp.of_bottomLayerEquiv dvd_rfl hH_pow
      (JordanBlock.shift_pow_eq_zero_of_le K (by omega)) fun j hj _ =>
        cartierHMap_unip_self_bottomLayerEquiv K hS hj

/-- Exact `C_p`-class of `cartierQ(J_w) ≃ₗ L_{p-1}(S̄^p(J_w ⊗ J_2))` for ALL `w ≤ p` and ALL
primes `p ≥ 2`. -/
theorem sameModIp_cartierQMap_unip {w : ℕ} (hwp : w ≤ p) :
    SameModIp p (cartierQMap K (.of_prime K p) (JordanBlock.unip K w) - 1)
      ((JordanBlock.shift K (w - 2)).prodMap (JordanBlock.shift K w)) := by
  have hS : GradedAlgebra.IsShearExponent K p := .of_prime K p
  have := hS.isCoideal_truncIdeal (Fin w → K)
  obtain ⟨eF, heF⟩ := Core.exists_equiv_frobTwistMap_of_isNilpotent (K := K) hS.ne_zero
    (fun _ => hS.choose_eq_zero) ⟨w, JordanBlock.shift_pow_self K w⟩
  have hFrob :
      SameModIp p (frobTwistMap K p (JordanBlock.unip K w) - 1) (JordanBlock.shift K w) := by
    rw [JordanBlock.unip, frobTwistMap_one_add_sub_one K hS.ne_zero (fun _ => hS.choose_eq_zero)
      (JordanBlock.shift K w)]
    exact SameModIp.of_equiv eF heF
  exact (SameModIp.of_equiv (cartierSplitting K hS (Fin w → K))
      (cartierSplitting_intertwine K hS (JordanBlock.unip K w))).trans
    ((sameModIp_cartierHMap_unip (K := K) hwp).prodMap hFrob)

/-- Exact parity `w` of `cartierH(J_w)` for ALL `w ≤ p` and ALL primes `p ≥ 2`. -/
theorem hasParity_cartierHMap_unip {w : ℕ} (hwp : w ≤ p) :
    HasParity p (cartierHMap K (.of_prime K p) (JordanBlock.unip K w) - 1) w :=
  (HasParity.shift (R := K) fun hnd => by
    have : w - 2 ≠ 0 := fun h0 => hnd (h0 ▸ dvd_zero p)
    omega).of_sameModIp (sameModIp_cartierHMap_unip (K := K) hwp).symm

/-- **Theorem 6:** Exact `c = 2` layer parity of `S̄^p(J_w ⊗ J_2)` for ALL odd primes `p ≠ 2` and
ALL `w ≤ p`, matching `HasPSplitBlockLayerParity` and `WeightGapLayerParity`. -/
theorem hasLayerParity_truncSymDegP_c2 {w : ℕ} (hp2 : p ≠ 2) (hwp : w ≤ p) :
    HasLayerParity p
      (mapDeg K p (1 + (JordanBlock.shift K 2).lTensor (Fin w → K)) p - 1)
      (mapDeg K p ((JordanBlock.unip K w).rTensor (Fin 2 → K)) p)
      (p * (w + 2) + 1) := by
  have h1 : 1 + (JordanBlock.shift K 2).lTensor (Fin w → K) =
      (JordanBlock.unip K 2).lTensor (Fin w → K) := by
    simp only [JordanBlock.unip, LinearMap.lTensor_add, Module.End.one_eq_id, LinearMap.lTensor_id]
  have hpar := (Core.hasLayerParity_truncSym_tensor_two_iff (K := K) (p := p)
    (D := JordanBlock.shift K w) (δ := w) hp2 ⟨w, JordanBlock.shift_pow_self K w⟩
    (HasParity.shift fun _ => rfl)).mpr (hasParity_cartierHMap_unip hwp)
  rw [h1]
  have hodd : p % 2 = 1 := (DistSl2.odd_prime_bounds hp2).2
  exact hpar.congr_mod (by
    rw [Nat.add_mod (p * _), Nat.mul_mod, hodd]
    omega)

end Theory.TruncatedSymmetricPower
