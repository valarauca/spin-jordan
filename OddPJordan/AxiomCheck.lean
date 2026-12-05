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
#print axioms OddPJordan.barrier_layers_lt_p_not_determining
#print axioms OddPJordan.layer_parity_criterion
#print axioms OddPJordan.sdim_eq_sum_bottomLayer
#print axioms OddPJordan.square_zero_layer_readoff
#print axioms OddPJordan.lemmaZ
#print axioms OddPJordan.deltaLayer_blockCount
#print axioms OddPJordan.inIp_iff_deltaLayer_free

-- 2. Kouwenhoven (K2) module decomposition
#print axioms OddPJordan.kouwenhoven_K2

-- 3. Heller shift, Kouwenhoven (K1), Nam-Oh Lemma 4.7, Theorem 1, and B11 Cor. 3.2
#print axioms OddPJordan.heller_shift_blockCount
#print axioms OddPJordan.heller_shift_extMap_jordanBlock_sub_one
#print axioms OddPJordan.k1_lemma1
#print axioms OddPJordan.k1_lemma2
#print axioms OddPJordan.kouwenhoven_K1
#print axioms OddPJordan.theorem1_sub_one
#print axioms OddPJordan.theorem1_add_one
#print axioms OddPJordan.theorem1_sub_one_half_spin_sep
#print axioms OddPJordan.theorem1_add_one_half_spin_sep
#print axioms OddPJordan.k1_p2_counterexample
#print axioms OddPJordan.nam_oh_lemma47
#print axioms OddPJordan.barrier_B11_cor32_all_odd_p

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
#print axioms OddPJordan.wedge_retract_of_choose_ne_zero
#print axioms OddPJordan.wedge_summand_of_choose_ne_zero
#print axioms OddPJordan.lucas_parity_closure
#print axioms OddPJordan.lucas_parity_closure_lt_two_mul
#print axioms OddPJordan.n1_extEven_ge_two
#print axioms OddPJordan.half_spin_sep_of_n1_extOdd_zero
#print axioms OddPJordan.n1_extOdd_eq_zero_of_parity
#print axioms OddPJordan.hasParity_tensor_of_tensorParityLaw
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

-- 7. Quiet-species digit rule, λ-superdimension (WB_core), Level-2 equiv, wrong-parity mass
#print axioms OddPJordan.sdimNat_sub_prime_pow
#print axioms OddPJordan.map_sLevel1_mod_p
#print axioms OddPJordan.bensonSpecies_inflation
#print axioms OddPJordan.bensonSpecies_eq_sum_bottomLayerMap
#print axioms OddPJordan.quiet_species_digit_rule
#print axioms OddPJordan.card_quiet_species
#print axioms OddPJordan.mirror_species_digit_rule
#print axioms OddPJordan.card_mirror_species
#print axioms OddPJordan.quiet_referee_C2_all_ones
#print axioms OddPJordan.mirror_all_p_sub_one
#print axioms OddPJordan.quiet_referee_C4_quiet_survival
#print axioms OddPJordan.poly_mod_p_of_roots
#print axioms OddPJordan.even_nNeg_of_prod_eq_one
#print axioms OddPJordan.poly_mod_p_factorization
#print axioms OddPJordan.lambda_sdim_iff_wb_core
#print axioms OddPJordan.lambda_sdim_of_lt_two_mul
#print axioms OddPJordan.sdim_of_hasParity
#print axioms OddPJordan.sdim_extMap_of_hasParity
#print axioms OddPJordan.wb_core_of_hasParity
#print axioms OddPJordan.sdim_extEven_sub_extOdd
#print axioms OddPJordan.half_spin_sep_of_sdim_ne
#print axioms OddPJordan.half_spin_sep_of_sdim_extMap
#print axioms OddPJordan.parity_note_sec7_level2_equiv
#print axioms OddPJordan.sdim_eq_sub_two_mul_wrongParityMass
#print axioms OddPJordan.kgen_phi_dossier_sec2_ii
#print axioms OddPJordan.kgen_phi_dossier_sec2_iii_phi
#print axioms OddPJordan.kgen_phi_dossier_sec2_iii_sdim

-- 8. Unconditional Ver_p monoidality, tensor parity law (A), sdim multiplicativity, Green rec.
#print axioms OddPJordan.isNegligible_tensor_right
#print axioms OddPJordan.isNegligible_tensor_left
#print axioms OddPJordan.isNegligible_iff_bottomLayerHom_zero
#print axioms OddPJordan.exists_pSplit_equiv
#print axioms OddPJordan.blockCount_bottomLayerMap_tensor
#print axioms OddPJordan.hasParity_tensor_unconditional
#print axioms OddPJordan.sdim_tensorMap
#print axioms OddPJordan.blockCount_tensor_jordanBlock_prime_pow
#print axioms OddPJordan.blockCount_tensor_jordanBlock_sub_one
#print axioms OddPJordan.blockCount_tensor_jordanBlock_add_one_le
#print axioms OddPJordan.green_recurrence_mod_Ip
#print axioms OddPJordan.bottomLayer_chain_ambiguity
#print axioms OddPJordan.blockCount_h0LayerMap_jordanBlock

-- 9. Parity Note Thms. 3, 6, 7, Prop. 4, and unconditional solve.md Thms. 4.1, 6.8, 6.9
#print axioms OddPJordan.tensorParityLaw_unconditional
#print axioms OddPJordan.theorem6_conjectureC_jordanBlock
#print axioms OddPJordan.theorem6_conjectureC
#print axioms OddPJordan.solve_prop74
#print axioms OddPJordan.theorem6_mul_prime_pow
#print axioms OddPJordan.theorem7_sdim_tenOp_jordanBlock
#print axioms OddPJordan.theorem7_sdim_tenOp
#print axioms OddPJordan.sdimLambdaPoly_prodMap
#print axioms OddPJordan.sdimLambdaPoly_piMap
#print axioms OddPJordan.theorem7_lambda_sdim_mul_prime_pow
#print axioms OddPJordan.half_spin_sep_of_per_block_lambda_sdim
#print axioms OddPJordan.solve_prop64
#print axioms OddPJordan.solve_cor65
#print axioms OddPJordan.theorem3_prime_pow_mul
#print axioms OddPJordan.adams_extend_propE7_3
#print axioms OddPJordan.adams_extend_r2_rem2
#print axioms OddPJordan.proposition4_reduction
#print axioms OddPJordan.hasParity_extMap_piMap_of_blocks
#print axioms OddPJordan.hasParity_extMap_jordanBlock_lt_two_mul
#print axioms OddPJordan.solve_thm68
#print axioms OddPJordan.solve_thm41
#print axioms OddPJordan.solve_thm69
#print axioms OddPJordan.corollary_sec3_half_spin_sep

-- 10. Green-ring Q12 and n_1 structure
#print axioms OddPJordan.n1_tensor_jordanBlock_iff
#print axioms OddPJordan.card_grIdx
#print axioms OddPJordan.n1_contra_prop62
#print axioms OddPJordan.n1_contra_cor63
#print axioms OddPJordan.n1_contra_sec72_hereditary
#print axioms OddPJordan.n1_contra_sec72_mid_even

-- 11. kgen-phi Theorems A-D, (CC) identities, surviving Thm. E cases, and Lemma M
#print axioms OddPJordan.kgen_phi_theoremA
#print axioms OddPJordan.kgen_phi_corollaryB
#print axioms OddPJordan.kgen_phi_lemma41
#print axioms OddPJordan.sdimSP_outerTensor
#print axioms OddPJordan.sdimSPPoly_prodMap
#print axioms OddPJordan.kgen_phi_corollaryC_general
#print axioms OddPJordan.pSplit_jordanBlock_equiv
#print axioms OddPJordan.kgen_phi_corollaryC
#print axioms OddPJordan.kgen_phi_corollaryC_Q3a
#print axioms OddPJordan.blockCount_bottomLayerMap_baseChange
#print axioms OddPJordan.blockCount_bottomLayer_extMap_jordanBlock_prime
#print axioms OddPJordan.kgen_phi_factcheck_sec31_CC_c_eq_p
#print axioms OddPJordan.sdimLambdaPoly_palindromic
#print axioms OddPJordan.ar_referee_sec34_CC_low_high
#print axioms OddPJordan.ar_referee_sec34_CC_lt_two_mul
#print axioms OddPJordan.kgen_phi_theoremD
#print axioms OddPJordan.lambda_sdim_unconditional_lt_two_mul
#print axioms OddPJordan.kgen_phi_factcheck_sec32_Q3a_r_eq_p
#print axioms OddPJordan.ar_referee_sec34_surviving_thmE
#print axioms OddPJordan.kgen_phi_factcheck_sec31_p3_equiv
#print axioms OddPJordan.level72_check_top_chain
#print axioms OddPJordan.ar_referee_lemmaM

-- 12. Normal-form reduction and Lefschetz / Pieri notes
#print axioms OddPJordan.lefschetz_sec1_pieri_dictionary
#print axioms OddPJordan.normal_form_lemma1_unit_and_subst
#print axioms OddPJordan.normal_form_lemma2_powerSumIdeal
#print axioms OddPJordan.normal_form_lemma3_order_reduction
#print axioms OddPJordan.normal_form_theorem4_a_lt_p
#print axioms OddPJordan.normal_form_theorem4_p_le_a_lt_2p
#print axioms OddPJordan.normal_form_proposition5_group_lambda_one
#print axioms OddPJordan.normal_form_corollary6_a_lt_p
#print axioms OddPJordan.normal_form_corollary6_group_eq_e1_add_ep
#print axioms OddPJordan.lefschetz_sec3_mcninch_schur
#print axioms OddPJordan.lefschetz_sec3_cor2_lambda_p_diff_additive
#print axioms OddPJordan.lefschetz_sec5_AB_implies_parity

-- 13. Degree-p strand, Cartier cohomology, pairing & hook checks, char-0 Thm. 3.1
#print axioms OddPJordan.sdim_eq_rankSeq_sum
#print axioms OddPJordan.elementary_move_sdim_change
#print axioms OddPJordan.no_neutral_elementary_move_Cp
#print axioms OddPJordan.degPStrand_koszul_and_cartier
#print axioms OddPJordan.degPStrand_cartier_H1_finrank
#print axioms OddPJordan.degPStrand_H_equiv_im_T
#print axioms OddPJordan.degPStrand_defect_telescoping
#print axioms OddPJordan.degPStrand_E_module_structure
#print axioms OddPJordan.degPStrand_canonical_filtration_pairing
#print axioms OddPJordan.pairing_check_c_lt_p_reduction
#print axioms OddPJordan.pairing_check_symP_norm_splitting
#print axioms OddPJordan.degPStrand_cartier_degree0_additivity
#print axioms OddPJordan.hook_check_claim1
#print axioms OddPJordan.solve_thm31_charZero_block_parity
#print axioms OddPJordan.solve_thm31_charZero_half_spin_sep
#print axioms OddPJordan.n1_contra_prop81_connecting_map
#print axioms OddPJordan.n1_extend_r2_lemma32_exp_action

-- 14. Exact degree-p symmetric powers, Koszul resolution, and Frobenius quotient
#print axioms OddPJordan.koszulSub_exact
#print axioms OddPJordan.polyDeg_jordanBlock_prime_pow_free
#print axioms OddPJordan.polyDeg_jordanBlock_prime_pow_deg_p
#print axioms OddPJordan.bottomLayer_heller_equiv
#print axioms OddPJordan.symP_jordanBlock_le_prime
#print axioms OddPJordan.symP_jordanBlock_blockCount
#print axioms OddPJordan.frobSub_invariant
#print axioms OddPJordan.frob_kernel_gen_mem_range_pow
#print axioms OddPJordan.symP_mod_frob_jordanBlock_blockCount
#print axioms OddPJordan.symP_mod_frob_jordanBlock_le_prime

-- 15. Unconditional (B_core) families and extended multi-block solve_thm69
#print axioms OddPJordan.bottomLayer_extMap_p_sub_one
#print axioms OddPJordan.extMap_tensor_jordanBlock_dual_equiv
#print axioms OddPJordan.hasParity_extMap_jordanBlock_of_layerSplit
#print axioms OddPJordan.bCore_deg3_all_d
#print axioms OddPJordan.hasParity_extMap_jordanBlock_of_degP_lt_two_sq
#print axioms OddPJordan.hasParity_extMap_jordanBlock_char3_lt_18
#print axioms OddPJordan.bCore_degP_of_split
#print axioms OddPJordan.bCore_degP_sq_sub
#print axioms OddPJordan.bCore_degP_sq_add
#print axioms OddPJordan.hasParity_extMap_jordanBlock_level2_settled
#print axioms OddPJordan.hasParity_extMap_jordanBlock_sq_sub
#print axioms OddPJordan.hasParity_extMap_jordanBlock_sq_add
#print axioms OddPJordan.hasParity_extMap_jordanBlock_char7_24
#print axioms OddPJordan.solve_thm69_extended

-- 16. General-p Ver_p monoidal primitives, TruncSym, TruncSymSplitting, and complete char-3 proof
#print axioms OddPJordan.ver3TensorMap_bijective
#print axioms OddPJordan.Ver3Alg.odd_sq_zero
#print axioms OddPJordan.Ver3Alg.odd_comm
#print axioms OddPJordan.hasLayerParity_truncSym_prodMap
#print axioms OddPJordan.hasLayerParity_truncSym_tensor_one
#print axioms OddPJordan.blockCount_bottomLayer_truncSym_jordanBlock_prime
#print axioms OddPJordan.hasLayerParity_truncSym_tensor_prime
#print axioms OddPJordan.finrank_bottomLayer_truncSym_shift_prime
#print axioms OddPJordan.truncSym_theoremA_of_singleBlock
#print axioms OddPJordan.truncSym_corollaryB_of_singleBlock
#print axioms OddPJordan.blockCount_bottomLayerMap_truncSym_pSplit_of_singleBlock
#print axioms OddPJordan.hasParity_truncSym_jordanBlock_of_layerSplit_of_singleBlock
#print axioms OddPJordan.truncSymSingleBlockSubOne_char3
#print axioms OddPJordan.truncSymSingleBlockMap_char3
#print axioms OddPJordan.truncSym_theoremA_char3
#print axioms OddPJordan.truncSym_corollaryB_char3
#print axioms OddPJordan.hasParity_truncSym_jordanBlock_of_layerSplit_char3
#print axioms OddPJordan.bottomLayer_extMap_tensor_J2_char3
#print axioms OddPJordan.hasLayerParity_extMap_tensor_J2_char3
#print axioms OddPJordan.bottomLayer_truncSym_tensor_J2_char3
#print axioms OddPJordan.hasLayerParity_truncSym_tensor_J2_char3
#print axioms OddPJordan.hasLayerParity_extMap_tensor_prime
#print axioms OddPJordan.hasParity_extMap_and_truncSym_level_char3
#print axioms OddPJordan.hasParity_extMap_jordanBlock_char3_all
#print axioms OddPJordan.hasParity_truncSym_jordanBlock_char3_all
#print axioms OddPJordan.bCore_char3_all
#print axioms OddPJordan.solve_thm69_char3_unconditional
#print axioms OddPJordan.lambda_sdim_char3_all

-- 17. All-level general-p tower lifting and iterated-sdimSP non-commutativity barrier
#print axioms OddPJordan.wedge_retract_of_choose_ne_zero_forall
#print axioms OddPJordan.hasLayerParity_extMap_of_choose_not_dvd
#print axioms OddPJordan.hasLayerParity_extMap_all_of_mul_lt_two_sq
#print axioms OddPJordan.hasLambdaSdim_of_fullParity
#print axioms OddPJordan.fullParity_mul_prime_pow
#print axioms OddPJordan.hasLayerParity_extMap_tensor_c_prime_all
#print axioms OddPJordan.fullParity_of_degP_lt_two_sq
#print axioms OddPJordan.fullParity_of_lt_two_mul
#print axioms OddPJordan.fullParity_of_level2_settled
#print axioms OddPJordan.fullParity_tower_sub_step
#print axioms OddPJordan.fullParity_prime_pow_sub_le_prime
#print axioms OddPJordan.fullParity_prime_pow_sub_of_settled_sq
#print axioms OddPJordan.fullParity_prime_pow_sub_le_add_two
#print axioms OddPJordan.fullParity_tower_add_step
#print axioms OddPJordan.fullParity_prime_pow_add
#print axioms OddPJordan.fullParity_char3_pow_sub
#print axioms OddPJordan.fullParity_char3_pow_add
#print axioms OddPJordan.fullParity_char3_lt_36
#print axioms OddPJordan.hasParity_char3_20
#print axioms OddPJordan.hasParity_char3_22
#print axioms OddPJordan.hasParity_char3_32
#print axioms OddPJordan.hasParity_char3_34
#print axioms OddPJordan.hasParity_char5_118
#print axioms OddPJordan.hasParity_char5_122
#print axioms OddPJordan.hasParity_char5_128
#print axioms OddPJordan.hasParity_char7_334
#print axioms OddPJordan.hasParity_char7_338
#print axioms OddPJordan.hasParity_char7_346
#print axioms OddPJordan.fullParity_of_isTowerSettledBlock_even
#print axioms OddPJordan.solve_thm69_tower
#print axioms OddPJordan.hasLambdaSdim_tower
#print axioms OddPJordan.doubleSemisimpD1_pow_apply
#print axioms OddPJordan.doubleSemisimpD1_pow_prime
#print axioms OddPJordan.doubleSemisimpD1_pow_sub_one_ne_zero
#print axioms OddPJordan.doubleSemisimpD2_sq
#print axioms OddPJordan.doubleSemisimpD2_ne_zero
#print axioms OddPJordan.doubleSemisimpD2_pow_prime
#print axioms OddPJordan.doubleSemisimpD1_mul_D2
#print axioms OddPJordan.doubleSemisimpD2_mul_D1
#print axioms OddPJordan.commute_doubleSemisimpD1_one_add_D2
#print axioms OddPJordan.commute_doubleSemisimpD2_one_add_D1
#print axioms OddPJordan.sdimSP_doubleSemisimp_order1
#print axioms OddPJordan.sdimSP_doubleSemisimp_order2
#print axioms OddPJordan.barrier_sdimSP_noncomm

-- 18. Verlinde-shaped obstructions for p ≥ 5
#print axioms OddPJordan.verChebyshev_eval_neg_two_zmod
#print axioms OddPJordan.verChebyshev_two_eval_pm_one
#print axioms OddPJordan.verChebyshev_eval_int_ne_zero_of_prime_ge_five
#print axioms OddPJordan.verChebyshev_eval_rat_ne_zero_of_prime_ge_five
#print axioms OddPJordan.isVerPFusionInvariant_jordanBlock_eq_chebyshev
#print axioms OddPJordan.isVerPFusionInvariant_chebyshev_eq_zero
#print axioms OddPJordan.barrier_verP_no_int_fusion_hom
#print axioms OddPJordan.barrier_verP_no_rat_fusion_hom
#print axioms OddPJordan.barrier_verP_no_sVec_fusion_hom
#print axioms OddPJordan.ver3_sVec_fusion_invariant_exists
#print axioms OddPJordan.verP_clebsch_gordan
#print axioms OddPJordan.barrier_verP_nonpointed_intermediate
#print axioms OddPJordan.barrier_verP_nonFreeLayerDim_not_mult
#print axioms OddPJordan.ver3_nonFreeLayerDim_J2_mul
#print axioms OddPJordan.barrier_verP_TS_multiLayer_intermediate
#print axioms OddPJordan.barrier_verP_TS_multiLayer_J2_exact
#print axioms OddPJordan.blockCount_truncSym_prime_jordanBlock_le_prime
#print axioms OddPJordan.barrier_verP_TT_degree_p_wrong_layer
#print axioms OddPJordan.barrier_verP_TT_top_degree_exceeds_exterior

-- 19. Spin group and half-spin Lagrangian bridge (solve.md Props 2.1 & 2.2 → Spin(Q))
#print axioms OddPJordan.exteriorAlgebra_map_mem_evenOdd
#print axioms OddPJordan.extEvenToEvenOdd_bijective
#print axioms OddPJordan.extOddToEvenOdd_bijective
#print axioms OddPJordan.evenOddZeroEquivExtEven_map
#print axioms OddPJordan.evenOddZeroEquivExtOdd_map
#print axioms OddPJordan.extEvenCongr_map
#print axioms OddPJordan.extOddCongr_map
#print axioms OddPJordan.isUnit_one_add_of_isUnipotent
#print axioms OddPJordan.cayleyNilpotent_mul_one_add
#print axioms OddPJordan.one_add_mul_cayleyNilpotent
#print axioms OddPJordan.isNilpotent_cayleyNilpotent
#print axioms OddPJordan.cayleyNilpotent_pow_eq
#print axioms OddPJordan.blockCount_one_add_cayleyNilpotent
#print axioms OddPJordan.submodule_map_le_iff_cayley
#print axioms OddPJordan.cayleyNilpotent_skewAdjoint
#print axioms OddPJordan.solve_prop21_lagrangian_normalForm
#print axioms OddPJordan.even_blockCount_of_orthogonal_veryEven
#print axioms OddPJordan.spinRep_eq_smul_exteriorAlgebra_map
#print axioms OddPJordan.spinHalfSpin_equiv_of_polarizations
#print axioms OddPJordan.solve_prop22_spinGroup_halfSpin_model
#print axioms OddPJordan.siegelTransvection_mem_spinGroup
#print axioms OddPJordan.exists_unipotent_spinGroup_of_partition
#print axioms OddPJordan.solve_thm31_charZero_spinGroup
#print axioms OddPJordan.solve_thm31_charZero_spinGroup_ofNondegenerate
#print axioms OddPJordan.solve_thm69_char3_spinGroup
#print axioms OddPJordan.solve_thm69_tower_spinGroup

-- 20. Generic ExpAlgData splitting engine and shared utilities
#print axioms OddPJordan.rad_jordanBlock_strictUpper
#print axioms OddPJordan.hasLayerParity_expProd
#print axioms OddPJordan.hasLayerParity_of_zero_equiv
#print axioms OddPJordan.ExpAlgData.piMap_rad_sub_one_isNegligible
#print axioms OddPJordan.ExpAlgData.hasLayerParity_prodMap
#print axioms OddPJordan.ExpAlgData.hasLayerParity_tensor_one
#print axioms OddPJordan.theoremA_of_expAlg
#print axioms OddPJordan.corollaryB_of_theoremA
#print axioms OddPJordan.ExpAlgData.hasParity_jordanBlock_of_layerSplit_of_singleBlock
#print axioms OddPJordan.extExpAlgData_singleBlockSubOne
#print axioms OddPJordan.extExpAlgData_singleBlockMap
#print axioms OddPJordan.blockCount_bottomLayerMap_of_retract
#print axioms OddPJordan.blockCount_inv_eq
#print axioms OddPJordan.blockCount_dual_inv_eq
#print axioms OddPJordan.eq_one_of_isUnipotent_of_finrank_le_one
#print axioms OddPJordan.tensorMap_sub_one_pow_prime

-- 21. Two-layer symmetry, height-∞ Frobenius collapse, N=1 Lie foil, height ≥ 2 collapse, q-trace
#print axioms OddPJordan.sameModIp_tensor_jordanBlock_mul_add_one
#print axioms OddPJordan.sameModIp_tensor_jordanBlock_mul_sub_one
#print axioms OddPJordan.odd_of_isKpGenerator
#print axioms OddPJordan.ceo_eq54_step_factorization
#print axioms OddPJordan.sVec_verPPlus_factorization_level1
#print axioms OddPJordan.twoLayer_sVec_greenRing_factorization
#print axioms OddPJordan.pow_factorial_dvd_mul_factorial
#print axioms OddPJordan.padicValNat_prime_mul_factorial_div_pow
#print axioms OddPJordan.DividedPowerTrunc.mul_comm'
#print axioms OddPJordan.DividedPowerTrunc.mul_assoc'
#print axioms OddPJordan.DividedPowerTrunc.dpBasis_mul
#print axioms OddPJordan.DividedPowerTrunc.dpBasis_pow
#print axioms OddPJordan.DividedPowerTrunc.dividedPower_basis_pow_prime_eq_zero
#print axioms OddPJordan.symDeriv_ι
#print axioms OddPJordan.truncAlgDeriv_ι
#print axioms OddPJordan.truncAlgDeriv_mkₐ
#print axioms OddPJordan.truncAlgDeriv_mem_truncSym
#print axioms OddPJordan.derivation_pow_mul
#print axioms OddPJordan.truncAlgDeriv_pow_prime_eq_zero
#print axioms OddPJordan.truncSymDeriv_pow_prime_eq_zero
#print axioms OddPJordan.blockCount_pos_of_witness
#print axioms OddPJordan.shiftUp_single
#print axioms OddPJordan.mvPoly_shiftUpDeriv_pow_sub_one_eq_neg_X1_pow
#print axioms OddPJordan.truncSym_prime_lie_has_even_block
#print axioms OddPJordan.barrier_N1_truncSym_prime_height1_vs_lie
#print axioms OddPJordan.pow_mul_pow_eq_zero_of_add_ge
#print axioms OddPJordan.formalGroup_height_ge_two_eval_eq_add
#print axioms OddPJordan.barrier_N1_height_ge_two_collapse
#print axioms OddPJordan.qInt_eq_zero_of_dvd
#print axioms OddPJordan.gradedTraceLambdaPoly_eq_prod
#print axioms OddPJordan.gradedTraceLambdaPoly_mul_prime_of_pow_eq_one
#print axioms OddPJordan.gradedTraceLambdaPoly_mul_prime_of_pow_eq_neg_one

-- 22. Non-vacuity / sanity witnesses
#print axioms OddPJordan.Sanity.sanity_layerFunctors
#print axioms OddPJordan.Sanity.sanity_K2
#print axioms OddPJordan.Sanity.sanity_K1_and_theorem1
#print axioms OddPJordan.Sanity.sanity_theorem2
#print axioms OddPJordan.Sanity.sanity_tenHeller_and_theoremT
#print axioms OddPJordan.Sanity.sanity_lucas_j1_and_tenExt
#print axioms OddPJordan.Sanity.sanity_quiet_and_lambda
#print axioms OddPJordan.Sanity.sanity_verP_and_theorems367
#print axioms OddPJordan.Sanity.sanity_kgen_normalForm_strand
#print axioms OddPJordan.Sanity.sanity_normalForm_lefschetz_strand
#print axioms OddPJordan.Sanity.sanity_symPKoszul_and_bCoreFamilies
#print axioms OddPJordan.Sanity.sanity_char3Complete_and_verP_truncSym
#print axioms OddPJordan.Sanity.sanity_towerLifting_and_doubleSemisimpBarrier
#print axioms OddPJordan.Sanity.sanity_verlindeObstruction
#print axioms OddPJordan.Sanity.sanity_spinHalfSpinBridge
#print axioms OddPJordan.Sanity.sanity_expAlgSplitting
#print axioms OddPJordan.Sanity.sanity_twoLayerSymmetry
