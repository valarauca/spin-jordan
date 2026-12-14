/-
Copyright (c) 2026 Spin-Jordan Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Core.JordanBlock
import ForMathlib.RepresentationTheory.SL2.NilpotentRealization

/-!
# Unconditional Characteristic-`0` Exterior-Power Jordan-Block Parity

Thin `[CharZero K]` client of `ForMathlib.RepresentationTheory.SL2.NilpotentRealization` proving
`Main.charZero_exteriorPower_parity` and `Main.charZero_exteriorPower_jordanBlock_parity`.
-/

open Module.End

namespace Main

/-- Unconditional characteristic-`0` exterior-power Jordan-block parity for an arbitrary
finite-dimensional unipotent endomorphism `1 + D` (`IsNilpotent D`) whose Jordan blocks all
have the same parity `ε % 2` (`ε = 0` is the all-even-blocks case `m % 2 = (a + 1) % 2`).
Non-vacuous for all `a ≤ Module.finrank K V` (including `a = 0`, where `m = 1` is the unique
block); `⋀^a V` is subsingleton for `a > Module.finrank K V`, and `blockCount _ 0 = 0`. -/
theorem charZero_exteriorPower_parity {K V : Type*} [Field K] [CharZero K]
    [AddCommGroup V] [Module K V] [Module.Finite K V]
    {D : Module.End K V} {ε : ℕ} (hD : IsNilpotent D)
    (hpar : ∀ c, blockCount D c ≠ 0 → c % 2 = ε % 2)
    (a m : ℕ) (hm : blockCount (exteriorPower.map a (1 + D) - 1) m ≠ 0) :
    m % 2 = (a * (ε + 1) + 1) % 2 := by
  obtain ⟨n, hn⟩ := hD
  have hm1 : 1 ≤ m := Nat.pos_of_ne_zero fun h => hm (by simp [h, blockCount])
  by_contra hne
  have := DistSl2.subsingleton_bottomLayer_exteriorPower_of_pow_eq_zero
    (B := n) (a := a) (k := m - 1) (by rw [pow_succ, hn, zero_mul])
    (isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)))
    (fun c hc1 hns => hpar c fun hbc => hns <| by
      simp only [blockCount, Nat.ne_of_gt hc1, ↓reduceIte] at hbc
      exact Module.finrank_zero_iff.mp hbc)
    (Or.inr (by omega))
  exact hm (by simp [blockCount, Module.finrank_zero_of_subsingleton])

/-- Unconditional characteristic-`0` exterior-power Jordan-block parity for a single Jordan block
`J_d` (`d a m : ℕ`). Non-vacuous for all `a ≤ d` (including `d = 0, a = 0` and `a = d`, where
`m = 1`); `⋀^a (Fin d → K)` is subsingleton for `a > d`, and `blockCount _ 0 = 0`. -/
theorem charZero_exteriorPower_jordanBlock_parity {K : Type*} [Field K] [CharZero K]
    (d a m : ℕ) (hm : blockCount (exteriorPower.map a (JordanBlock.unip K d) - 1) m ≠ 0) :
    m % 2 = (a * (d - 1) + 1) % 2 := by
  have hm1 : 1 ≤ m := Nat.pos_of_ne_zero fun h => hm (by simp [h, blockCount])
  by_contra hne
  have := DistSl2.subsingleton_bottomLayer_exteriorPower_jordanBlock
    (R := K) (d := d) (a := a) (k := m - 1)
    (isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)))
    (Or.inr (by omega))
  exact hm (by simp [blockCount, Module.finrank_zero_of_subsingleton])

end Main
