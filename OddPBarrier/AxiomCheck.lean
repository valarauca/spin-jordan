import OddPBarrier.Statements
import OddPBarrier.Sanity

/-!
# Axiom Audit for `OddPBarrier`

Checks via `#print axioms` that every formalized barrier theorem and non-vacuity check in
`OddPBarrier` depends only on the standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), with zero `sorryAx` and zero `Lean.ofReduceBool`.

Run with `lake env lean OddPBarrier/AxiomCheck.lean`. This file is not part of the `OddPBarrier`
library target.
-/

-- Barrier B5 (Dimension equality and exterior-power symmetries)
#print axioms OddPBarrier.finrank_extEven_eq_extOdd
#print axioms OddPBarrier.blockCount_extMap_compl
#print axioms OddPBarrier.blockCount_extEven_eq_extOdd_of_odd_finrank

-- Barrier B1 (Semisimplification non-descent)
#print axioms OddPBarrier.b1_ext_top_jordanBlock
#print axioms OddPBarrier.b1_parity_failure_char3

-- Barrier B10 (Blindness below degree p)
#print axioms OddPBarrier.b10_ext_jordanBlock_prime_blockCount
#print axioms OddPBarrier.b10_ext_jordanBlock_prime_inIp
#print axioms OddPBarrier.b10_blindness_below_p

-- Barrier B13 (Bottom-layer functor fails to commute with Λ^p)
#print axioms OddPBarrier.b13_bottomLayer_jordanBlock_zero
#print axioms OddPBarrier.b13_bottomLayer_ext_pos

-- Barrier B-K (Exact-functor / Koszul barrier)
#print axioms OddPBarrier.koszul_exact_jordanBlock_two
#print axioms OddPBarrier.blockCount_symMap_prime_jordanBlock_two
#print axioms OddPBarrier.sdim_symMap_prime_jordanBlock_two
#print axioms OddPBarrier.barrier_BK

-- Barrier B4 / Q10 and Proposition 6.1 (Restriction)
#print axioms OddPBarrier.barrier_B4_restriction_blind
#print axioms OddPBarrier.prop61_res_injective_on_Ip
#print axioms OddPBarrier.prop61_halfSpin_iff_sameModIp

-- Stable K_0 barrier (COD-343)
#print axioms OddPBarrier.exactK0_eq_finrankK0_smul_one
#print axioms OddPBarrier.stableK0_hom_eq_finrank_smul
#print axioms OddPBarrier.stableK0_hom_eq_of_finrank_eq
#print axioms OddPBarrier.stableK0_blind_to_halfSpin
#print axioms OddPBarrier.stableK0_no_sdim_descend

-- Gauss-congruence circularity and Frobenius-twist triviality
#print axioms OddPBarrier.gauss_step1_even_nNeg
#print axioms OddPBarrier.gauss_prop31_a
#print axioms OddPBarrier.gauss_prop31_b
#print axioms OddPBarrier.gauss_prop31_c
#print axioms OddPBarrier.gauss_prop31_d
#print axioms OddPBarrier.gauss_prop31_d_of_orbit
#print axioms OddPBarrier.gauss_cor32_circularity
#print axioms OddPBarrier.frobTwist_jordanBlock_matrix
#print axioms OddPBarrier.blockCount_frobTwist_jordanBlock
#print axioms OddPBarrier.blockCount_frobTwist_piMap_jordanBlock

-- Failure of (SPLIT) on T(p)
#print axioms OddPBarrier.symContract_comp_symIncl
#print axioms OddPBarrier.blockCount_symMap_pred_jordanBlock_two
#print axioms OddPBarrier.barrier_SPLIT_counterexample

-- Barrier B-O1 / Q2 (Wrong-parity block equivalence)
#print axioms OddPBarrier.blockCount_tensor_jordanBlock_two
#print axioms OddPBarrier.n1_tensor_self_pos
#print axioms OddPBarrier.barrier_BO1_wrong_parity_gives_trivial_odd

-- Barrier B-A (Lie filter), weight grading, Hodge duality, and Gysin sequence
#print axioms OddPBarrier.graded_block_offset_parity
#print axioms OddPBarrier.gysin_offset_arithmetic
#print axioms OddPBarrier.gysin_short_exact_jordanBlock
#print axioms OddPBarrier.derivationExt_shift_pow_basis
#print axioms OddPBarrier.derivationExt_shift_basis
#print axioms OddPBarrier.derivationExt_shift_mem_weightSubspace
#print axioms OddPBarrier.derivationExt_shift_weightZero
#print axioms OddPBarrier.graded_string_top_bottom_weight
#print axioms OddPBarrier.derivationExt_pow_prime
#print axioms OddPBarrier.derivationExtHodgeEquiv_comm
#print axioms OddPBarrier.blockCount_one_add_derivationExt_sub
#print axioms OddPBarrier.barrier_BA_lie_fails_char3
#print axioms OddPBarrier.barrier_BA_lie_halfSpin_equal_J8_char3

-- Barrier B11 (Brauer-quotient / relative-trace obstruction)
#print axioms OddPBarrier.relTraceMap_eq_sub_one_pow_pred
#print axioms OddPBarrier.sum_pow_range_prime_pow_eq_sub_one_pow
#print axioms OddPBarrier.map_relTraceMap_ker_pow_eq
#print axioms OddPBarrier.finrank_brauerQuot_eq_sum_lt_prime
#print axioms OddPBarrier.barrier_B11_prop31
#print axioms OddPBarrier.barrier_B11_of_brauerQuot_vanish

-- Barrier B12 (Restriction-lift failure at p = 3, q = 9)
#print axioms OddPBarrier.betaMult3_fourier_eq
#print axioms OddPBarrier.betaMult3_4_eq
#print axioms OddPBarrier.betaMult3_5_eq
#print axioms OddPBarrier.betaMult3_7_eq
#print axioms OddPBarrier.betaCharPoly_J7
#print axioms OddPBarrier.blockCount_extMap_3_J7_char3
#print axioms OddPBarrier.barrier_B12_beta_fails_char3

-- Non-vacuity / sanity witnesses
#print axioms OddPBarrier.Sanity.sanity_B5
#print axioms OddPBarrier.Sanity.sanity_B1
#print axioms OddPBarrier.Sanity.sanity_B10
#print axioms OddPBarrier.Sanity.sanity_B13
#print axioms OddPBarrier.Sanity.sanity_BK
#print axioms OddPBarrier.Sanity.sanity_B4_and_prop61
#print axioms OddPBarrier.Sanity.sanity_stableK0
#print axioms OddPBarrier.Sanity.sanity_gauss_and_frob
#print axioms OddPBarrier.Sanity.sanity_SPLIT
#print axioms OddPBarrier.Sanity.sanity_BO1
#print axioms OddPBarrier.Sanity.sanity_BA_and_gysin
#print axioms OddPBarrier.Sanity.sanity_B11_and_B12
