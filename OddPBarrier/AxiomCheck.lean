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

-- Barrier B5 (Dimension equality)
#print axioms OddPBarrier.finrank_extEven_eq_extOdd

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
#print axioms OddPBarrier.gauss_prop31_a
#print axioms OddPBarrier.gauss_prop31_c
#print axioms OddPBarrier.gauss_prop31_d
#print axioms OddPBarrier.gauss_cor32_circularity
#print axioms OddPBarrier.frobTwist_jordanBlock_matrix
#print axioms OddPBarrier.blockCount_frobTwist_jordanBlock

-- Failure of (SPLIT) on T(p)
#print axioms OddPBarrier.symContract_comp_symIncl
#print axioms OddPBarrier.blockCount_symMap_pred_jordanBlock_two
#print axioms OddPBarrier.barrier_SPLIT_counterexample

-- Barrier B-O1 / Q2 (Wrong-parity block equivalence)
#print axioms OddPBarrier.blockCount_tensor_jordanBlock_two
#print axioms OddPBarrier.n1_tensor_self_pos
#print axioms OddPBarrier.barrier_BO1_wrong_parity_gives_trivial_odd

-- Barrier B-A (Lie filter) and Gysin offset arithmetic
#print axioms OddPBarrier.graded_block_offset_parity
#print axioms OddPBarrier.gysin_offset_arithmetic
#print axioms OddPBarrier.barrier_BA_lie_fails_char3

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
