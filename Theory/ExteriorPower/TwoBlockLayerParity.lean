/-
Copyright (c) 2026 Spin-Jordan Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Core.SymondsDuality
import ForMathlib.LinearAlgebra.ExteriorAlgebra.WedgeDuality

/-!
# Exact `psl_n` Block Counts and Single-Block `exteriorF` Parity

Formalizes the ring-level `psl_n` block counts and `exteriorF` parity results:
* `blockCount_exteriorFMap_unip` & `sameModIp_exteriorFMap_unip`: exact all-`c` Jordan block counts
  and `SameModIp p` equivalence for `F(J_n) ≃ₗ psl_n(R)` over `[CommRing R]` with vanishing middle
  binomials.
* `hasParity_exteriorFMap_unip`: exact parity `w` of `F(J_w)` for all `w ≤ n` and `p ∣ n`.
-/

open LinearMap Module Module.End

namespace Theory.ExteriorPower

section RingBlockCounts

variable {R : Type*} [CommRing R] {n : ℕ} (hn : 2 ≤ n)
  (hchoose : ∀ k, 0 < k → k < n → (n.choose k : R) = 0)
include hn hchoose

/-- **Theorem 7(4a) — Exact all-`c` Jordan block counts of `F(J_n) ≃ₗ psl_n(R)`** uniformly for
all `n ≥ 2` with vanishing middle binomials (`n - 1` at `c = n`, `1` at `c = n - 2` for `3 ≤ n`,
and `0` elsewhere, including `n = 2`). -/
theorem blockCount_exteriorFMap_unip [StrongRankCondition R] (c : ℕ) :
    blockCount (ExteriorAlgebra.exteriorFMap R (JordanBlock.unip R n) n - 1) c =
      (if c = n then n - 1 else 0) + blockCount (JordanBlock.shift R (n - 2)) c := by
  have : NeZero n := ⟨by omega⟩
  rw [blockCount_eq_of_equiv (ExteriorAlgebra.exteriorFUnipEquivPsl R hn hchoose)
    (ExteriorAlgebra.exteriorFUnipEquivPsl_intertwine R hn hchoose) c]
  rcases Nat.eq_zero_or_pos c with rfl | hcpos
  · simp [blockCount, show 0 ≠ n by omega]
  · rcases lt_trichotomy n c with hgt | rfl | hlt
    · rw [ite_eq_right (Nat.ne_of_gt hgt), zero_add,
        blockCount_eq_zero_of_pow_eq_zero (Matrix.pslShiftSubOne_pow_eq_zero R hn hchoose) hgt,
        blockCount_eq_zero_of_pow_eq_zero
          (JordanBlock.shift_pow_eq_zero_of_le R (by omega : n - 2 ≤ n)) hgt]
    · simp only [↓reduceIte, blockCount, Nat.ne_of_gt hcpos,
        (Matrix.pslShiftSubOne_bottomLayer_sub_one_equiv R hn hchoose).finrank_eq,
        Module.finrank_pi, Fintype.card_subtype_compl, ZMod.card, Fintype.card_unique]
      have := JordanBlock.subsingleton_bottomLayer R (d := n - 2) (k := n - 1) (by omega)
      rw [Module.finrank_zero_of_subsingleton, add_zero]
    · simp only [Nat.ne_of_lt hlt, ↓reduceIte, zero_add, blockCount, Nat.ne_of_gt hcpos]
      exact (Matrix.pslShiftSubOne_bottomLayerEquiv_shift R hn hchoose (by omega)).finrank_eq

/-- Uniform `SameModIp p` equivalence `F(J_n) ≡ J_{n - 2} (mod I_p)` for any `p ∣ n` over an
arbitrary `[CommRing R]` (no `StrongRankCondition`). -/
theorem sameModIp_exteriorFMap_unip {p : ℕ} (hpn : p ∣ n) :
    SameModIp p (ExteriorAlgebra.exteriorFMap R (JordanBlock.unip R n) n - 1)
      (JordanBlock.shift R (n - 2)) := by
  have : NeZero n := ⟨by omega⟩
  exact (SameModIp.of_equiv (ExteriorAlgebra.exteriorFUnipEquivPsl R hn hchoose)
      (ExteriorAlgebra.exteriorFUnipEquivPsl_intertwine R hn hchoose)).trans
    (SameModIp.of_bottomLayerEquiv hpn (Matrix.pslShiftSubOne_pow_eq_zero R hn hchoose)
      (JordanBlock.shift_pow_eq_zero_of_le R (by omega))
      fun _ hj _ => Matrix.pslShiftSubOne_bottomLayerEquiv_shift R hn hchoose hj)

/-- Exact parity `w` of `F(J_w)` for ALL `w ≤ n`, all `n ≥ 2` with vanishing middle binomials,
and any `p ∣ n` (unifying `w < n - 1`, `w = n - 1`, and `w = n`). -/
theorem hasParity_exteriorFMap_unip [StrongRankCondition R] {p w : ℕ}
    (hpn : p ∣ n) (hwn : w ≤ n) :
    HasParity p (ExteriorAlgebra.exteriorFMap R (JordanBlock.unip R w) n - 1) w := by
  by_cases hlt : w < n - 1
  · have := exteriorPower.subsingleton_of_span_eq_top (m := n - 1) (Pi.basisFun R (Fin w))
      (Module.Basis.span_eq _) (by simpa using hlt)
    have := ExteriorAlgebra.subsingleton_exteriorF_of_subsingleton R (Fin w → R) n
    exact HasParity.of_subsingleton _
  · by_cases heq : w = n - 1
    · let ω : ↥(⋀[R]^(n - 1) (Fin w → R)) ≃ₗ[R] R :=
        exteriorPower.topBasisEquiv (Pi.basisFun R (Fin w)) (by simp [heq])
      have hnat := ExteriorAlgebra.exteriorFEquivSelfOfSubOne_natural hn ω (JordanBlock.unip R w)
      generalize ExteriorAlgebra.exteriorFEquivSelfOfSubOne hn ω = e at hnat
      have hint : e.toLinearMap ∘ₗ (ExteriorAlgebra.exteriorFMap R (JordanBlock.unip R w) n - 1) =
          JordanBlock.shift R w ∘ₗ e.toLinearMap := LinearMap.ext fun z => by
        have hz := LinearMap.congr_fun hnat z
        simp only [LinearMap.comp_apply, LinearMap.smul_apply, JordanBlock.det_unip] at hz
        simpa [JordanBlock.unip] using congrArg (· - e z) hz
      exact (hasParity_iff_of_equiv e hint).mpr (HasParity.shift fun _ => rfl)
    · rw [show w = n by omega]
      exact (HasParity.shift fun hnd => by
        have : n - 2 ≠ 0 := fun h0 => hnd (h0 ▸ dvd_zero p)
        omega).of_sameModIp (sameModIp_exteriorFMap_unip hn hchoose hpn).symm

end RingBlockCounts

end Theory.ExteriorPower
