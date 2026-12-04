import OddPJordan.Statements
import OddPJordan.Sanity

/-!
# Axiom Audit for `OddPJordan`

Checks via `#print axioms` that every formalized positive theorem and non-vacuity check in
`OddPJordan` depends only on the standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), with zero `sorryAx` and zero `Lean.ofReduceBool`.

Run with `lake env lean OddPJordan/AxiomCheck.lean`. This file is not part of the `OddPJordan`
library target.
-/

-- 1. Bottom-layer functors, layer criteria, Lemma Z, and Δ-adic layers
#print axioms OddPJordan.finrank_bottomLayer_eq_blockCount
#print axioms OddPJordan.blockCount_bottomLayerMap_eq_sum
#print axioms OddPJordan.blockCount_bottomLayerMap_lt
#print axioms OddPJordan.sameModIp_of_bottomLayer_sameModIp
#print axioms OddPJordan.layer_parity_criterion
#print axioms OddPJordan.sdim_eq_sum_bottomLayer
#print axioms OddPJordan.square_zero_layer_readoff
#print axioms OddPJordan.lemmaZ
#print axioms OddPJordan.deltaLayer_blockCount
#print axioms OddPJordan.inIp_iff_deltaLayer_free

-- 2. Kouwenhoven (K2) module decomposition
#print axioms OddPJordan.kouwenhoven_K2

-- 3. Heller shift, Kouwenhoven (K1), and unconditional Theorem 1
#print axioms OddPJordan.heller_shift_blockCount
#print axioms OddPJordan.heller_shift_extMap_jordanBlock_sub_one
#print axioms OddPJordan.k1_lemma1
#print axioms OddPJordan.k1_lemma2
#print axioms OddPJordan.kouwenhoven_K1
#print axioms OddPJordan.theorem1_sub_one
#print axioms OddPJordan.theorem1_add_one
#print axioms OddPJordan.theorem1_sub_one_half_spin_sep
#print axioms OddPJordan.theorem1_add_one_half_spin_sep

-- 4. Boolean rank fact and Theorem 2 (Ten(J_2))
#print axioms OddPJordan.boolean_rank_inj
#print axioms OddPJordan.boolean_rank_surj
#print axioms OddPJordan.theorem2_ten_J2_blockCount
#print axioms OddPJordan.theorem2_ten_J2

-- 5. Tensor induction, Inflation, Ten-Heller, and Theorem T (Theorem 5)
#print axioms OddPJordan.blockCount_cyclicIndOp
#print axioms OddPJordan.inIp_of_cyclic_pieces
#print axioms OddPJordan.twistedCyclicOp_conj_cyclicIndOp
#print axioms OddPJordan.tenOp_inflation
#print axioms OddPJordan.tenOp_jordanBlock_two_sameModIp
#print axioms OddPJordan.tenOp_jordanBlock_prime_pow_free
#print axioms OddPJordan.tenHeller_J_sub_one_blockCount
#print axioms OddPJordan.tenHeller_J_sub_one
#print axioms OddPJordan.theoremT
#print axioms OddPJordan.theoremT_even_parity

-- 6. Lucas base-p closure, J_1-quotient algebra, and graded Ten/Λ machinery
#print axioms OddPJordan.inIp_of_twistedCyclicOp
#print axioms OddPJordan.inIp_tensor_right
#print axioms OddPJordan.inIp_tensor_left
#print axioms OddPJordan.wedge_summand_of_choose_ne_zero
#print axioms OddPJordan.lucas_parity_closure
#print axioms OddPJordan.lucas_parity_closure_lt_two_mul
#print axioms OddPJordan.hasParity_extMap_of_bCore
#print axioms OddPJordan.half_spin_sep_of_bCore
#print axioms OddPJordan.finrank_j1Quot_eq_n1
#print axioms OddPJordan.j1QuotPairing_isPerfPair
#print axioms OddPJordan.j1ExtQuot_poincare_duality
#print axioms OddPJordan.j1ExtMul_comm
#print axioms OddPJordan.j1QuotTensorMap_injective
#print axioms OddPJordan.j1ExtProdMap_injective
#print axioms OddPJordan.tenOp_prodMap_sameModIp
#print axioms OddPJordan.tenOp_prodFunOp_conj
#print axioms OddPJordan.blockCount_tenOp_prodFunOp
#print axioms OddPJordan.tenOp_cyclicIndOp_inIp
#print axioms OddPJordan.extMap_cyclicIndOp_inIp_of_not_dvd
#print axioms OddPJordan.extMap_cyclicIndOp_sameModIp_tenOp
#print axioms OddPJordan.extMap_jordanBlock_mul_prime_inIp
#print axioms OddPJordan.extMap_jordanBlock_mul_prime_sameModIp

-- 7. Quiet-species digit rule and λ-superdimension (WB_core) equivalence
#print axioms OddPJordan.sdimNat_sub_prime_pow
#print axioms OddPJordan.map_sLevel1_mod_p
#print axioms OddPJordan.bensonSpecies_inflation
#print axioms OddPJordan.quiet_species_digit_rule
#print axioms OddPJordan.card_quiet_species
#print axioms OddPJordan.mirror_species_digit_rule
#print axioms OddPJordan.card_mirror_species
#print axioms OddPJordan.poly_mod_p_factorization
#print axioms OddPJordan.lambda_sdim_iff_wb_core
#print axioms OddPJordan.lambda_sdim_of_lt_two_mul
#print axioms OddPJordan.sdim_of_hasParity
#print axioms OddPJordan.sdim_extMap_of_hasParity
#print axioms OddPJordan.wb_core_of_hasParity
#print axioms OddPJordan.sdim_extEven_sub_extOdd
#print axioms OddPJordan.half_spin_sep_of_sdim_ne
#print axioms OddPJordan.half_spin_sep_of_sdim_extMap

-- 8. Non-vacuity / sanity witnesses
#print axioms OddPJordan.Sanity.sanity_layerFunctors
#print axioms OddPJordan.Sanity.sanity_K2
#print axioms OddPJordan.Sanity.sanity_K1_and_theorem1
#print axioms OddPJordan.Sanity.sanity_theorem2
#print axioms OddPJordan.Sanity.sanity_tenHeller_and_theoremT
#print axioms OddPJordan.Sanity.sanity_lucas_j1_and_tenExt
#print axioms OddPJordan.Sanity.sanity_quiet_and_lambda
