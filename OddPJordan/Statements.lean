module

public import OddPJordan.LayerFunctors
public import OddPJordan.K2
public import OddPJordan.HellerShift
public import OddPJordan.K1AndTheorem1
public import OddPJordan.BooleanRankAndTenJ2
public import OddPJordan.TenHeller
public import OddPJordan.TheoremT
public import OddPJordan.LucasClosureAndJ1Algebra
public import OddPJordan.QuietSpeciesAndSdim
public import OddPJordan.VerPAndGreenRecurrence
public import OddPJordan.Theorem3And67
public import OddPJordan.GreenRingAndQ12
public import OddPJordan.ExpAlgSplitting
public import OddPJordan.LayerSplitting
public import OddPJordan.CommutingCC
public import OddPJordan.NormalForm
public import OddPJordan.ExtContraction
public import OddPJordan.DegreePStrand
public import OddPJordan.SymPKoszul
public import OddPJordan.HookCheck
public import OddPJordan.CharZeroAndConnecting
public import OddPJordan.BCoreFamilies
public import OddPJordan.TowerLifting
public import OddPJordan.DoubleSemisimpBarrier
public import OddPJordan.VerPMonoidal
public import OddPJordan.TruncSym
public import OddPJordan.TruncSymSplitting
public import OddPJordan.Char3Complete
public import OddPJordan.VerlindeObstruction
public import OddPJordan.SpinHalfSpinBridge
public import OddPJordan.TwoLayerSymmetry

set_option linter.style.header false

/-!
# Catalog of Verified Odd-Characteristic Jordan-Block Theorems

Single entrypoint re-exporting all reviewed, fact-checked, and mathematically verified positive
load-bearing lemmas and theorems formalized for `COD-338` / `COD-340..343` (half-spin Jordan types
of very even unipotent classes in odd characteristic `p`).

Every theorem listed below is proved with zero `sorry`, zero custom `axiom`, and zero
`native_decide`, and is verified for non-vacuity in `OddPJordan/Sanity.lean` and for standard
axioms only in `OddPJordan/AxiomCheck.lean`.

## Theorem Map (Lean Theorem ↔ Archive Source)

1. **Bottom-Layer Functors, Layer Criteria, Lemma Z, and `Δ`-adic Layers**
   (`OddPJordan/LayerFunctors.lean`):
   * `OddPJordan.finrank_bottomLayer_eq_blockCount` (`Benson Lemma 5.4.1`;
     `results/half-spin-oddp-tx-proof.md` §2, `2d094b2`, refereed in
     `results/half-spin-oddp-tx-referee.md` §3, `87c68b4`): `dim F_c(u - 1) = n_c(u)`.
   * `OddPJordan.blockCount_bottomLayerMap_eq_sum`,
     `OddPJordan.blockCount_bottomLayerMap_lt`,
     `OddPJordan.sameModIp_of_bottomLayer_sameModIp` (`tx-proof.md` §2, refereed `87c68b4`):
     exact layer dictionary on `J_m` and triangular read-off mod `I_p`.
   * `OddPJordan.barrier_layers_lt_p_not_determining`
     (`results/half-spin-oddp-kgen-phi-factcheck-extend.md` §1 row 14 & §3.3, `25a6757`):
     `J_4` and `J_8 ⊕ J_2` over char `3` share `F_1 ≅ J_2` and `F_2 ≅ J_1` yet differ mod `I_3`.
   * `OddPJordan.layer_parity_criterion` (`results/half-spin-oddp-n1-contra-r2.md` Thm. 2.3,
     verified in `results/half-spin-oddp-n1-factcheck-contra-r2.md` row 3, `632c10a`;
     also `results/half-spin-oddp-n1-extend-r2.md` Prop. 3.1, `6347a20`):
     block parity on `M` is equivalent to shifted parity on layers `F_1, ..., F_{p-1}`.
   * `OddPJordan.sdim_eq_sum_bottomLayer` (Formula N3 / `Q7` / Lemma A,
     `results/half-spin-oddp-kgen-phi-extend.md` §1, `results/half-spin-oddp-kgen-phi-dossier.md`
     §3 N3, verified `25a6757`; `results/half-spin-oddp-level72-check.md` §2 Lemma A, `88c314b` /
     `a392de0`): `sdim_p(u) = ∑_{c=1}^{p-1} (-1)^(c+1) c · sdim_p(F_c(u))`.
   * `OddPJordan.square_zero_layer_readoff` (`results/half-spin-oddp-n1-extend.md` Lemma 4.1 &
     Cor. 4.2, verified `632c10a`): exact two-layer read-off when `(u^q - 1)^2 = 0`.
   * `OddPJordan.lemmaZ` (`tx-proof.md` §3.2, `2d094b2`, independently refereed in
     `tx-referee.md` §§3, 4.2, `87c68b4`): `F_k(π ⊗ id) = 0`, `F_k(ι ⊗ id) = 0`,
     `F_k(X_2 ⊗ id) = 0` for `1 ≤ k ≤ p - 1`.
   * `OddPJordan.deltaLayer_blockCount`, `OddPJordan.inIp_iff_deltaLayer_free` (Lemma R2.1,
     `results/half-spin-oddp-adams-extend-r2.md` §2, verified in
     `results/half-spin-oddp-adams-factcheck-extend-r2.md` row 1, `3bb4c16`).
   * Shared unipotency, `blockCount`, and retraction utilities (`OddPJordan.isUnit_of_isUnipotent`,
     `OddPJordan.blockCount_bottomLayerMap_of_retract`, `OddPJordan.blockCount_inv_eq`,
     `OddPJordan.blockCount_dual_inv_eq`, `OddPJordan.eq_one_of_isUnipotent_of_finrank_le_one`).

2. **Kouwenhoven `(K2)` Module Decomposition** (`OddPJordan/K2.lean`,
   `results/half-spin-oddp-n1-extend.md` Thm. 4.3, fact-checked in
   `results/half-spin-oddp-n1-factcheck-extend.md` §2, `632c10a`):
   * `OddPJordan.kouwenhoven_K2`: exact Jordan-block multiplicities of `Λ^r(J_{q + 1})` in terms
     of `Λ^{r-2}(J_{q-1})`, `Λ^{r-1}(J_{q-1})`, and `Λ^r(J_{q-1})` for `q = p^k`.

3. **Heller Shift, Kouwenhoven `(K1)`, Nam–Oh Lemma 4.7, Unconditional Theorem 1, and B11 Cor. 3.2**
   (`OddPJordan/HellerShift.lean`, `OddPJordan/K1AndTheorem1.lean`,
   `results/half-spin-oddp-k1-proof.md` Thm. 1.1 & §§3.1–3.9, `919926f`, independently refereed
   in `results/half-spin-oddp-k1-check.md`, `a60ee1e`;
   `papers/oddp-parity-note/oddp-parity-note.md` Thm. 1 / §4, `a392de0`):
   * `OddPJordan.heller_shift_blockCount`,
     `OddPJordan.heller_shift_extMap_jordanBlock_sub_one`
   * `OddPJordan.k1_lemma1`, `OddPJordan.k1_lemma2`, `OddPJordan.kouwenhoven_K1`
   * `OddPJordan.theorem1_sub_one`, `OddPJordan.theorem1_add_one`,
     `OddPJordan.theorem1_sub_one_half_spin_sep`, `OddPJordan.theorem1_add_one_half_spin_sep`
   * `OddPJordan.k1_p2_counterexample`, `OddPJordan.nam_oh_lemma47`
   * `OddPJordan.barrier_B11_cor32_all_odd_p` (`results/half-spin-oddp-n1-contra.md` §3.1 Cor. 3.2,
     `632c10a`, fact-check row 7): for every odd prime `p`, `L = J_{p^2 - 1}` violates Q7 in
     degree `p` (`W_p(L) ⊊ R_p(L)`).

4. **Boolean Rank Fact and Theorem 2 (`Ten_{C_p}^{C_{p²}}(J_2)`)**
   (`OddPJordan/BooleanRankAndTenJ2.lean`):
   * `OddPJordan.boolean_rank_inj`, `OddPJordan.boolean_rank_surj` (Theorem 5.3 / Lemma R2.2a,
     `results/half-spin-oddp-n1-extend.md` §5, verified `632c10a`).
   * `OddPJordan.theorem2_ten_J2_blockCount`, `OddPJordan.theorem2_ten_J2` (Theorem R2.2,
     `results/half-spin-oddp-adams-extend-r2.md` §3, `3bb4c16`; `oddp-parity-note.md` Thm. 2,
     `a392de0`): `Ten_{C_p}^{C_{p²}}(J_2) ≡ J_{p² - p + 2} (mod I_p)` (the `|H| ≥ p` second
     sentence of Thm. 2 follows via `tenOp_jordanBlock_two_sameModIp` + `tenOp_inflation`).

5. **Tensor Induction `Ten`, Inflation Lemma, Ten–Heller Lemma, and Theorem T (Theorem 5)**
   (`OddPJordan/TenHeller.lean`, `OddPJordan/TheoremT.lean`):
   * `OddPJordan.blockCount_cyclicIndOp`, `OddPJordan.inIp_of_cyclic_pieces`,
     `OddPJordan.twistedCyclicOp_conj_cyclicIndOp` (`results/half-spin-oddp-solve.md` Lemma 5.1,
     `f21407e`).
   * `OddPJordan.tenOp_inflation` (`results/half-spin-oddp-adams-contra.md` §5.1, `3bb4c16`).
   * `OddPJordan.tenOp_jordanBlock_two_sameModIp`,
     `OddPJordan.tenOp_jordanBlock_prime_pow_free` (generalizing the exact `p = 3` data
     `Ten(J_3) ≡ 0`, `Ten(J_9) ≡ 0` of `results/half-spin-oddp-solve.md` §7, `f21407e`, to all
     primes `p` and `i ≥ 1`).
   * `OddPJordan.tenHeller_J_sub_one_blockCount`, `OddPJordan.tenHeller_J_sub_one`
     (`adams-contra.md` §5.2, `3bb4c16`).
   * `OddPJordan.theoremT`, `OddPJordan.theoremT_even_parity` (`tx-proof.md` §§3.1–3.4, `2d094b2`,
     independently refereed in `tx-referee.md`, `87c68b4`; `oddp-parity-note.md` Thm. 5, `a392de0`).

6. **Lucas Base-`p` Closure, `J_1`-Quotient Algebra, and Graded Tensor-Induction Machinery**
   (`OddPJordan/LucasClosureAndJ1Algebra.lean`):
   * `OddPJordan.inIp_of_twistedCyclicOp`, `OddPJordan.inIp_tensor_right`,
     `OddPJordan.inIp_tensor_left` (`solve.md` Lemma 5.1(b), `f21407e`).
   * `OddPJordan.wedge_retract_of_choose_ne_zero`, `OddPJordan.wedge_summand_of_choose_ne_zero`
     (`solve.md` Lemma 6.6, `f21407e`: explicit `f`-equivariant split monomorphism
     `⋀^a M ↪ ⋀^b M ⊗ ⋀^(a - b) M` and retraction, plus `blockCount` inequality),
     `OddPJordan.lucas_parity_closure`, `OddPJordan.lucas_parity_closure_lt_two_mul`
     (`solve.md` Prop. 6.7, `f21407e`).
   * `OddPJordan.n1_extEven_ge_two`, `OddPJordan.half_spin_sep_of_n1_extOdd_zero`,
     `OddPJordan.n1_extOdd_eq_zero_of_parity`, `OddPJordan.hasParity_tensor_of_tensorParityLaw`,
     `OddPJordan.hasParity_extMap_of_bCore`, `OddPJordan.half_spin_sep_of_bCore`
     (`solve.md` Cor. 2.3, Thm. 5.2, Prop. 6.7, `f21407e`; abstract closure step — see §9 for the
     unconditional theorems `solve_thm68`, `solve_thm41`, `solve_thm69`, and
     `corollary_sec3_half_spin_sep` discharging `(A)`, `Prop 6.4`, and `Cor 6.5`).
   * `OddPJordan.finrank_j1Quot_eq_n1`, `OddPJordan.j1QuotPairing_isPerfPair`,
     `OddPJordan.j1ExtQuot_poincare_duality`, `OddPJordan.j1ExtMul_comm`,
     `OddPJordan.j1QuotTensorMap_injective`, `OddPJordan.j1ExtProdMap_injective`
     (`results/half-spin-oddp-n1-extend.md` Lemma 2.2, Props. 2.3–2.4, `632c10a`).
   * `OddPJordan.tenOp_prodMap_sameModIp`, `OddPJordan.tenOp_prodFunOp_conj`,
     `OddPJordan.blockCount_tenOp_prodFunOp`, `OddPJordan.tenOp_cyclicIndOp_inIp`
     (`solve.md` Lemma 7.2(a)–(c), `f21407e`).
   * `OddPJordan.extMap_cyclicIndOp_inIp_of_not_dvd`,
     `OddPJordan.extMap_cyclicIndOp_sameModIp_tenOp`,
     `OddPJordan.extMap_jordanBlock_mul_prime_inIp`,
     `OddPJordan.extMap_jordanBlock_mul_prime_sameModIp` (`solve.md` Prop. 7.1 & Cor. 7.3,
     `f21407e`).

7. **Quiet-Species Digit Rule, `λ`-Superdimension `(WB_core)` Equivalence, Level-2 Equivalence,
   and Wrong-Parity Mass** (`OddPJordan/QuietSpeciesAndSdim.lean`):
   * `OddPJordan.sdimNat_sub_prime_pow`, `OddPJordan.map_sLevel1_mod_p`,
     `OddPJordan.bensonSpecies_inflation`, `OddPJordan.bensonSpecies_eq_sum_bottomLayerMap`,
     `OddPJordan.quiet_species_digit_rule`, `OddPJordan.card_quiet_species`,
     `OddPJordan.mirror_species_digit_rule`, `OddPJordan.card_mirror_species`,
     `OddPJordan.quiet_referee_C2_all_ones`, `OddPJordan.mirror_all_p_sub_one`,
     `OddPJordan.quiet_referee_C4_quiet_survival`
     (`results/half-spin-oddp-quiet-referee.md` §§1–4, Step S4, C2, C4, `4134ee2` / `6347a20`).
   * `OddPJordan.poly_mod_p_of_roots`, `OddPJordan.even_nNeg_of_prod_eq_one`,
     `OddPJordan.poly_mod_p_factorization`, `OddPJordan.lambda_sdim_iff_wb_core`,
     `OddPJordan.lambda_sdim_of_lt_two_mul`, `OddPJordan.sdim_of_hasParity`,
     `OddPJordan.sdim_extMap_of_hasParity`, `OddPJordan.wb_core_of_hasParity`,
     `OddPJordan.sdim_extEven_sub_extOdd`, `OddPJordan.half_spin_sep_of_sdim_ne`,
     `OddPJordan.half_spin_sep_of_sdim_extMap`
     (`results/half-spin-oddp-gauss-reduction.md` §4, polynomial core of Thm. 4.3 & Cor. 4.4,
     `57de803`; note Thm. 4.1's species-root reduction `(H)` is external to this library, while
     `OddPJordan.lambda_sdim_unconditional_lt_two_mul` proves `(Λ-sdim)` unconditionally on actual
     `J_m` for `m < 2p` and `OddPJordan.half_spin_sep_of_per_block_lambda_sdim` gives full
     multi-block Cor. 4.4(d)).
   * `OddPJordan.parity_note_sec7_level2_equiv` (`papers/oddp-parity-note/oddp-parity-note.md`
     §7 "Level 2, and every level", `a392de0`: exact `(ZMod p)[X]` Level-2 coefficient identity
     `[t^p](σ̄_m · λ̄_m(-t)) = 2 ε K(m)` and equivalence with `e(m) = e(p^2 - m) = 0`).
   * `OddPJordan.sdim_eq_sub_two_mul_wrongParityMass`,
     `OddPJordan.kgen_phi_dossier_sec2_ii`, `OddPJordan.kgen_phi_dossier_sec2_iii_phi`,
     `OddPJordan.kgen_phi_dossier_sec2_iii_sdim`
     (`results/half-spin-oddp-kgen-phi-dossier.md` §2(ii)–(iii), `25a6757`).

8. **Unconditional `Ver_p` Monoidality, Tensor Parity Law `(A)`, Multiplicative `sdim`, and
   Green Recurrence** (`OddPJordan/VerPAndGreenRecurrence.lean`,
   `results/half-spin-oddp-solve.md` Thm. 5.2, `f21407e`;
   `results/half-spin-oddp-n1-contra-r2.md` §3, `632c10a`;
   `results/half-spin-oddp-kgen-phi-extend.md` §1, `25a6757`):
   * `OddPJordan.isNegligible_tensor_right`, `OddPJordan.isNegligible_tensor_left`,
     `OddPJordan.isNegligible_iff_bottomLayerHom_zero`, `OddPJordan.exists_pSplit_equiv`,
     `OddPJordan.blockCount_bottomLayerMap_tensor`, `OddPJordan.tensorMap_sub_one_pow_prime`
   * `OddPJordan.hasParity_tensor_unconditional`: unconditional proof of the Tensor Parity Law
     `(A)` for ALL odd primes `p` and ALL unipotent operators `u, v`.
   * `OddPJordan.sdim_tensorMap`: unconditional multiplicativity
     `sdim_p(u ⊗ v) = sdim_p(u) · sdim_p(v)`.
   * `OddPJordan.blockCount_tensor_jordanBlock_prime_pow`,
     `OddPJordan.blockCount_tensor_jordanBlock_sub_one`,
     `OddPJordan.blockCount_tensor_jordanBlock_add_one_le`,
     `OddPJordan.green_recurrence_mod_Ip`, `OddPJordan.bottomLayer_chain_ambiguity`,
     `OddPJordan.blockCount_h0LayerMap_jordanBlock`.

9. **Parity Note Theorems 3, 6, 7, Proposition 4, and Unconditional `solve.md` Theorems 4.1,
   6.8, 6.9, Prop. 6.4, Cor. 6.5** (`OddPJordan/Theorem3And67.lean`,
   `papers/oddp-parity-note/oddp-parity-note.md` §§3–6, Thms. 3, 6, 7 & Prop. 4, `a392de0`;
   `results/half-spin-oddp-solve.md` Props. 6.4, 7.4, Cor. 6.5, Thms. 4.1, 6.8, 6.9, `f21407e`):
   * `OddPJordan.tensorParityLaw_unconditional`: proves `TensorParityLaw K p` unconditionally.
   * `OddPJordan.theorem6_conjectureC_jordanBlock`, `OddPJordan.theorem6_conjectureC`,
     `OddPJordan.solve_prop74`, `OddPJordan.theorem6_mul_prime_pow`: Parity Note Theorem 6
     (Conjecture `(C)` proved unconditionally via `Ver_p` monoidality + `Ten` formulas).
   * `OddPJordan.theorem7_sdim_tenOp_jordanBlock`, `OddPJordan.theorem7_sdim_tenOp`,
     `OddPJordan.sdimLambdaPoly_prodMap`, `OddPJordan.sdimLambdaPoly_piMap`,
     `OddPJordan.theorem7_lambda_sdim_mul_prime_pow`,
     `OddPJordan.half_spin_sep_of_per_block_lambda_sdim`: Parity Note Theorem 7
     (`sdim_p(Ten(Y)) = sdim_p(Y)` and per-block `(Λ-sdim)` half-spin separation).
   * `OddPJordan.solve_prop64`, `OddPJordan.solve_cor65`: unconditional proof of `P(d)` for
     `a < p` and `d - a < p` via `Ver_p` + Weyl/fermion calculation.
   * `OddPJordan.theorem3_prime_pow_mul`, `OddPJordan.adams_extend_propE7_3`,
     `OddPJordan.adams_extend_r2_rem2`: Parity Note Theorem 3 (`d = p^k e`, `1 ≤ e < p`).
   * `OddPJordan.proposition4_reduction`: Parity Note Proposition 4 (reduction to `p ∤ d`).
   * `OddPJordan.hasParity_extMap_piMap_of_blocks`,
     `OddPJordan.hasParity_extMap_jordanBlock_lt_two_mul`,
     `OddPJordan.solve_thm68`, `OddPJordan.solve_thm41`, `OddPJordan.solve_thm69`,
     `OddPJordan.corollary_sec3_half_spin_sep`: unconditional `solve.md` Thms. 6.8 (`d_i < 2p`),
     4.1 (`d_i < p`), 6.9 (per-block `(B_core)` reduction), and Parity Note §3 Corollary.

10. **Green-Ring Non-Zero-Divisor Equivalence (`Q12`) and `n_1` Structure**
    (`OddPJordan/GreenRingAndQ12.lean`, `results/half-spin-oddp-n1-contra.md`
    §§6.2, 7.2, `632c10a`):
    * `OddPJordan.n1_tensor_jordanBlock_iff`, `OddPJordan.card_grIdx`
    * `OddPJordan.n1_contra_prop62`, `OddPJordan.n1_contra_cor63` (Prop. 6.2 & Cor. 6.3 / `Q12`)
    * `OddPJordan.n1_contra_sec72_hereditary`, `OddPJordan.n1_contra_sec72_mid_even`.

11. **Generic Exponential-Algebra Splitting Engine, `kgen-phi` Theorems A–D, `(CC)` Identities,
    Surviving Thm. E Cases, and Lemma M**
    (`OddPJordan/ExpAlgSplitting.lean`, `OddPJordan/LayerSplitting.lean`,
    `OddPJordan/CommutingCC.lean`,
    `results/half-spin-oddp-kgen-phi-extend.md`,
    `results/half-spin-oddp-kgen-phi-factcheck-extend.md`, `25a6757`;
    `results/half-spin-oddp-ar-referee.md`, `4e66299`;
    `results/half-spin-oddp-level72-check.md`, `88c314b` / `a392de0`):
    * Generic `ExpAlgData` LDU radical-splitting and layer-parity engine
      (`OddPJordan.ExpAlgData.piMap_rad_sub_one_isNegligible`, `OddPJordan.theoremA_of_expAlg`,
      `OddPJordan.corollaryB_of_theoremA`,
      `OddPJordan.ExpAlgData.hasParity_jordanBlock_of_layerSplit_of_singleBlock`,
      `OddPJordan.ExpAlgData.hasLayerParity_prodMap`,
      `OddPJordan.ExpAlgData.hasLayerParity_tensor_one`, `OddPJordan.hasLayerParity_expProd`,
      `OddPJordan.hasLayerParity_of_zero_equiv`, `OddPJordan.rad_jordanBlock_strictUpper`),
      instantiated by `OddPJordan.extExpAlgData` (`ExteriorAlgebra`) and
      `OddPJordan.truncSymExpAlgData` (`TruncAlg`).
    * `OddPJordan.kgen_phi_theoremA`, `OddPJordan.kgen_phi_corollaryB`,
      `OddPJordan.kgen_phi_lemma41`, `OddPJordan.sdimSP_outerTensor`,
      `OddPJordan.sdimSPPoly_prodMap`, `OddPJordan.kgen_phi_corollaryC_general`,
      `OddPJordan.pSplit_jordanBlock_equiv`,
      `OddPJordan.kgen_phi_corollaryC`, `OddPJordan.kgen_phi_corollaryC_Q3a`
      (Theorems A, B, C & `Q3a`; Layer Formula N3 is `OddPJordan.sdim_eq_sum_bottomLayer` in §1).
    * `OddPJordan.blockCount_bottomLayerMap_baseChange`,
      `OddPJordan.blockCount_bottomLayer_extMap_jordanBlock_prime`,
      `OddPJordan.kgen_phi_factcheck_sec31_CC_c_eq_p`, `OddPJordan.sdimLambdaPoly_palindromic`,
      `OddPJordan.ar_referee_sec34_CC_low_high`, `OddPJordan.ar_referee_sec34_CC_lt_two_mul`,
      `OddPJordan.kgen_phi_theoremD`, `OddPJordan.lambda_sdim_unconditional_lt_two_mul`,
      `OddPJordan.kgen_phi_factcheck_sec32_Q3a_r_eq_p`,
      `OddPJordan.ar_referee_sec34_surviving_thmE`,
      `OddPJordan.kgen_phi_factcheck_sec31_p3_equiv`, `OddPJordan.level72_check_top_chain`,
      `OddPJordan.ar_referee_lemmaM` (the `SL_2`-equivariant `(SPLIT)` counterexample from
      `ar-referee.md` §3.3 is formalized in `OddPBarrier.barrier_SPLIT_counterexample`).

12. **Normal-Form Reduction and Lefschetz / Pieri Notes** (`OddPJordan/NormalForm.lean`,
    `results/half-spin-oddp-normal-form-note.md`, `fbd0a2b`;
    `results/half-spin-oddp-lefschetz-note.md`, `55b3c39`):
    * `OddPJordan.lefschetz_sec1_pieri_dictionary`,
      `OddPJordan.normal_form_lemma1_unit_and_subst`,
      `OddPJordan.normal_form_lemma2_powerSumIdeal`,
      `OddPJordan.normal_form_lemma3_order_reduction`,
      `OddPJordan.normal_form_theorem4_a_lt_p`, `OddPJordan.normal_form_theorem4_p_le_a_lt_2p`,
      `OddPJordan.normal_form_proposition5_group_lambda_one`,
      `OddPJordan.normal_form_corollary6_a_lt_p`,
      `OddPJordan.normal_form_corollary6_group_eq_e1_add_ep`,
      `OddPJordan.lefschetz_sec3_mcninch_schur`,
      `OddPJordan.lefschetz_sec3_cor2_lambda_p_diff_additive`,
      `OddPJordan.lefschetz_sec5_AB_implies_parity`.

13. **Degree-`p` Strand, Cartier Cohomology, Pairing & Hook Checks, Characteristic-0 Theorem 3.1,
    and Connecting-Map / Exponential Lemmas** (`OddPJordan/ExtContraction.lean`,
    `OddPJordan/DegreePStrand.lean`, `OddPJordan/HookCheck.lean`,
    `OddPJordan/CharZeroAndConnecting.lean`;
    `results/half-spin-oddp-moves-check.md`, `d2c434d`;
    `results/half-spin-oddp-cartier-check.md`, `69a5c3c`;
    `results/half-spin-oddp-pairing-check.md`, `cd55087` / `a392de0`;
    `results/half-spin-oddp-hook-check.md`, `84d4eac` / `a392de0`;
    `results/half-spin-oddp-solve.md` Thm. 3.1, `f21407e`;
    `results/half-spin-oddp-n1-contra.md` Prop. 8.1, `632c10a`;
    `results/half-spin-oddp-n1-extend-r2.md` Lemma 3.2, `6347a20`):
    * `OddPJordan.sdim_eq_rankSeq_sum`, `OddPJordan.elementary_move_sdim_change`,
      `OddPJordan.no_neutral_elementary_move_Cp`
    * `OddPJordan.degPStrand_koszul_and_cartier`, `OddPJordan.degPStrand_cartier_H1_finrank`,
      `OddPJordan.degPStrand_H_equiv_im_T`, `OddPJordan.degPStrand_defect_telescoping`,
      `OddPJordan.degPStrand_E_module_structure`,
      `OddPJordan.degPStrand_canonical_filtration_pairing`,
      `OddPJordan.pairing_check_c_lt_p_reduction`, `OddPJordan.pairing_check_symP_norm_splitting`,
      `OddPJordan.degPStrand_cartier_degree0_additivity`
    * `OddPJordan.hook_check_claim1`
    * `OddPJordan.solve_thm31_charZero_block_parity`,
      `OddPJordan.solve_thm31_charZero_half_spin_sep`
    * `OddPJordan.n1_contra_prop81_connecting_map`, `OddPJordan.n1_extend_r2_lemma32_exp_action`.

14. **Exact Degree-`p` Symmetric Powers, Koszul Resolution, and Frobenius Quotient**
    (`OddPJordan/SymPKoszul.lean`, proved completely from first principles with zero external
    citations):
    * `OddPJordan.koszulSub_exact`: exactness and equivariance of the degree-`r` symmetric–exterior
      Koszul complex on a split subspace `0 → K^m → K^(m + w) → K^w → 0`.
    * `OddPJordan.polyDeg_jordanBlock_prime_pow_free`,
      `OddPJordan.polyDeg_jordanBlock_prime_pow_deg_p`: orbit-freeness of `S^k(J_{p^N})` for
      `1 ≤ k < p` and exact degree-`p` cyclic splitting `S^p(J_{p^N}) ≅ J_{p^{N-1}} ⊕ F`.
    * `OddPJordan.bottomLayer_heller_equiv`: `(P, A)`-equivariant Heller-layer isomorphism
      `F_c^P(Y) ≃ₗ F_{p - c}^P(X)` across a `P`-free short exact sequence.
    * `OddPJordan.symP_jordanBlock_le_prime`, `OddPJordan.symP_jordanBlock_blockCount`: exact
      degree-`p` Symonds Jordan-block decomposition of `S^p(J_w)` (`1 ≤ w ≤ p` for all primes `p`
      including `p = 2`, and `p^{N-1} ≤ w ≤ p^N` for all odd primes `p`).
    * `OddPJordan.frobSub_invariant`, `OddPJordan.frob_kernel_gen_mem_range_pow`,
      `OddPJordan.symP_mod_frob_jordanBlock_blockCount`,
      `OddPJordan.symP_mod_frob_jordanBlock_le_prime`: invariance of the Frobenius submodule
      `V^(1) ⊂ S^p(J_w)`, integral lifting of the top Frobenius-kernel generator
      (`V^(1) ∩ ker ψ`), and exact Jordan-block multiplicities of `S^p(J_w) / V^(1)` (in particular
      `S^p(J_w) / V^(1) ≡ J_{p + 1 - w} (mod I_p)` for `1 ≤ w ≤ p`).

15. **Unconditional `(B_core)` Families and Extended Multi-Block `solve_thm69`**
    (`OddPJordan/BCoreFamilies.lean`, proved from first principles by combining `SymPKoszul`,
    `CommutingCC`, `LayerSplitting`, `VerPAndGreenRecurrence`, and `Theorem3And67`):
    * `OddPJordan.bottomLayer_extMap_p_sub_one`: exact `c = p - 1` degree-`p` `P`-layer theorem
      (`F_{c'}^P(Λ^p(J_w ⊠ J_{p - 1}^P)) = 0` for `1 ≤ c' ≤ p - 2` and
      `F_{p - 1}^P(Λ^p(J_w ⊠ J_{p - 1}^P)) ≃ₗ[K] SymPModFrob K w p` intertwining `x`).
    * `OddPJordan.extMap_tensor_jordanBlock_dual_equiv`: `(1 + D, x)`-equivariant exterior duality
      `Λ^r(J_w ⊠ J_c^P) ≃ₗ[K] Λ^{w c - r}(J_w ⊠ J_c^P)`.
    * `OddPJordan.hasParity_extMap_jordanBlock_of_layerSplit`: general `P`-layer parity criterion
      for `Λ^n(J_{k p^i + r})`.
    * `OddPJordan.bCore_deg3_all_d`: unconditional degree-3 `(B_core)` for **all** `d : ℕ` in
      characteristic `3` (both even and odd `d`).
    * `OddPJordan.hasParity_extMap_jordanBlock_of_degP_lt_two_sq`,
      `OddPJordan.hasParity_extMap_jordanBlock_char3_lt_18`: full `P(d)` for all even `d < 18` at
      `p = 3` (settling `d = 14, 16` and all `3^k e`).
    * `OddPJordan.bCore_degP_of_split`, `OddPJordan.bCore_degP_sq_sub`,
      `OddPJordan.bCore_degP_sq_add`: unconditional degree-`p` `(B_core)` for all odd primes `p` on
      settled splits `k p + r`, `p^2 - w` (`w ≤ p`), and `p^2 + w` (`w < p`).
    * `OddPJordan.hasParity_extMap_jordanBlock_level2_settled`,
      `OddPJordan.hasParity_extMap_jordanBlock_sq_sub`,
      `OddPJordan.hasParity_extMap_jordanBlock_sq_add`,
      `OddPJordan.hasParity_extMap_jordanBlock_char7_24`: unconditional full `P(d)` for all settled
      even blocks `d < 2 * p^2` (including `d = 12, 18, 22, 28` at `p = 5` and
      `d = 16, 18, 24, 40, 44, 46, 52, 54` at `p = 7`).
    * `OddPJordan.solve_thm69_extended`: unconditional multi-block `solve_thm69` (full parity `(B)`,
      `n_1(Λ^odd L) = 0`, `2 ≤ n_1(Λ^ev L)`, and `S⁺ ≇ S⁻`) for every very even Lagrangian
      `L = ⨁ J_{p^{k_i} e_i}` whose even base blocks `e_i` satisfy `IsSettledEvenBlock p e_i`.

16. **General-`p` `Ver_p` Monoidal Primitives, `Ver3Alg`, and `Ver_3 ≃ sVec_K`**
    (`OddPJordan/VerPMonoidal.lean`):
    * General-`p` unipotent-bilinear layer pairings (`IsUnipBilin`, `verPBilin11`, `verPBilin1c`,
      `verPBilinc1`, and associativity across all `(1, 1, c)` combinations).
    * Characteristic-`3` `ver3Bilin22`, the `Ver_3` super-algebra functor `Ver3Alg K P`
      (`Ver3Alg.map`, supercommutative when `R` is commutative via `Ver3Alg.odd_sq_zero`, and
      commuting on anti-commuting lifts via `Ver3Alg.odd_comm`), and the strong monoidal
      equivalence `OddPJordan.ver3TensorMap_bijective` (`Ver_3 ≃ sVec_K`).

17. **General-`p` Truncated Symmetric Algebra `T^a(M)` and Base `P`-Layers**
    (`OddPJordan/TruncSym.lean`, 100% general prime `p`):
    * `TruncAlg K p M = S(M) / (v^p : v ∈ M)`, graded components `TruncSym K p M a`, monomial basis
      `truncSymCoordEquiv`, degree-`0`/`1` equivalences, and product decomposition
      `truncSymProdEquiv`.
    * `OddPJordan.hasLayerParity_truncSym_prodMap`, `OddPJordan.hasLayerParity_truncSym_tensor_one`,
      `OddPJordan.blockCount_bottomLayer_truncSym_jordanBlock_prime`,
      `OddPJordan.hasLayerParity_truncSym_tensor_prime`, and
      `OddPJordan.finrank_bottomLayer_truncSym_shift_prime`.

18. **`TruncSym` Layer Splitting (Theorems A & B for `T^a`)**
    (`OddPJordan/TruncSymSplitting.lean`):
    * General-`p` block-LDU splitting engine (`OddPJordan.truncSym_theoremA_of_singleBlock`,
      `OddPJordan.truncSym_corollaryB_of_singleBlock`,
      `OddPJordan.blockCount_bottomLayerMap_truncSym_pSplit_of_singleBlock`,
      `OddPJordan.hasParity_truncSym_jordanBlock_of_layerSplit_of_singleBlock`) factored cleanly
      over abstract single-block hypotheses `TruncSymSingleBlockSubOne` / `TruncSymSingleBlockMap`.
    * Characteristic-`3` specialization (`OddPJordan.truncSymSingleBlockSubOne_char3`,
      `OddPJordan.truncSymSingleBlockMap_char3`, `OddPJordan.truncSym_theoremA_char3`,
      `OddPJordan.truncSym_corollaryB_char3`,
      `OddPJordan.hasParity_truncSym_jordanBlock_of_layerSplit_char3`).

19. **Complete Unconditional Proof of Ammon's Conjecture in Characteristic `3`**
    (`OddPJordan/Char3Complete.lean`, over ANY field `K` with `[CharP K 3]`):
    * Core formula `(TS)` (`OddPJordan.bottomLayer_extMap_tensor_J2_char3`,
      `OddPJordan.hasLayerParity_extMap_tensor_J2_char3`): `F_1(⋀^a(A ⊠ J_2^P)) ≅ T^a(A)` (`F_2=0`)
      for even `a`, and `F_2(⋀^a(A ⊠ J_2^P)) ≅ T^a(A)` (`F_1=0`) for odd `a`.
    * Core formula `(TT)` (`OddPJordan.bottomLayer_truncSym_tensor_J2_char3`,
      `OddPJordan.hasLayerParity_truncSym_tensor_J2_char3`): `F_1`/`F_2` of `T^b(J_w ⊠ J_2^P)`
      as direct sums of `⋀^{b₁}(J_w) ⊗ ⋀^{b₂}(J_w)` over `b₁ + 3 b₂ = b`.
    * General odd-prime `c = p` exterior layer transfer
      (`OddPJordan.hasLayerParity_extMap_tensor_prime`).
    * Simultaneous level induction and unconditional char-`3` headlines:
      `OddPJordan.hasParity_extMap_and_truncSym_level_char3`,
      `OddPJordan.hasParity_extMap_jordanBlock_char3_all` (`P(d)` for all `d, a`),
      `OddPJordan.hasParity_truncSym_jordanBlock_char3_all` (`P_T(d)` for all `d, a`),
      `OddPJordan.bCore_char3_all`, `OddPJordan.solve_thm69_char3_unconditional` (Ammon's conjecture
      for all very even partitions in characteristic `3`), and `OddPJordan.lambda_sdim_char3_all`.

20. **All-Level General-`p` Tower Lifting** (`OddPJordan/TowerLifting.lean`, breaking the
    `d < 2 * p ^ 2` ceiling for every odd prime `p`):
    * Simultaneous equivariant exterior retraction and Lucas closure on `HasLayerParity`:
      `OddPJordan.wedge_retract_of_choose_ne_zero_forall`,
      `OddPJordan.hasLayerParity_extMap_of_choose_not_dvd`,
      `OddPJordan.hasLayerParity_extMap_all_of_mul_lt_two_sq`, and all-degree `c = p` transfer
      `OddPJordan.hasLayerParity_extMap_tensor_c_prime_all`.
    * Odd-and-even `FullParity K p d`, closure under `p ^ k`, and `< 2 * p ^ 2` foundations:
      `OddPJordan.hasLambdaSdim_of_fullParity`, `OddPJordan.fullParity_mul_prime_pow`,
      `OddPJordan.fullParity_of_degP_lt_two_sq`, `OddPJordan.fullParity_of_lt_two_mul`,
      `OddPJordan.fullParity_of_level2_settled`.
    * All-level upper- and lower-band tower lifting for all odd primes `p`:
      `OddPJordan.fullParity_tower_sub_step`, `OddPJordan.fullParity_prime_pow_sub_le_prime`
      (`p ^ N - w`, `N ≥ 1`, `w ≤ p`), `OddPJordan.fullParity_prime_pow_sub_of_settled_sq`,
      `OddPJordan.fullParity_prime_pow_sub_le_add_two` (`p ^ N - w`, `N ≥ 2`, `w ≤ p + 2`),
      `OddPJordan.fullParity_tower_add_step`, `OddPJordan.fullParity_prime_pow_add`
      (`p ^ N + w`, `N ≥ 1`, `w < p`), plus char-`3` `p`-uniform specializations
      `OddPJordan.fullParity_char3_pow_sub`, `OddPJordan.fullParity_char3_pow_add`,
      `OddPJordan.fullParity_char3_lt_36`, and concrete block corollaries
      `OddPJordan.hasParity_char3_20`, `OddPJordan.hasParity_char3_22`,
      `OddPJordan.hasParity_char3_32`, `OddPJordan.hasParity_char3_34`,
      `OddPJordan.hasParity_char5_118`, `OddPJordan.hasParity_char5_122`,
      `OddPJordan.hasParity_char5_128`, `OddPJordan.hasParity_char7_334`,
      `OddPJordan.hasParity_char7_338`, `OddPJordan.hasParity_char7_346`.
    * Upgraded general-`p` multi-block `OddPJordan.fullParity_of_isTowerSettledBlock_even`,
      `OddPJordan.solve_thm69_tower`, and `OddPJordan.hasLambdaSdim_tower`.

21. **Barrier: Non-Commutativity of Iterated `sdimSP` on `C_p × C_p`**
    (`OddPJordan/DoubleSemisimpBarrier.lean`, refuting the untested double-semisimplification
    commutativity hypothesis from `results/half-spin-oddp-kgen-phi-extend.md` §8):
    * Explicit `(p + 1)`-dimensional `K[D₁, D₂]/(D₁^p, D₂^2, D₁ D₂)` counterexample
      (`OddPJordan.doubleSemisimpD1`, `OddPJordan.doubleSemisimpD2`) with power formula
      `OddPJordan.doubleSemisimpD1_pow_apply`, verified defining relations and non-vanishing
      `OddPJordan.doubleSemisimpD1_pow_prime` (`D₁^p = 0`),
      `OddPJordan.doubleSemisimpD1_pow_sub_one_ne_zero` (`D₁^(p - 1) ≠ 0`),
      `OddPJordan.doubleSemisimpD2_sq` (`D₂^2 = 0`),
      `OddPJordan.doubleSemisimpD2_ne_zero` (`D₂ ≠ 0`),
      `OddPJordan.doubleSemisimpD2_pow_prime` (`D₂^p = 0`),
      `OddPJordan.doubleSemisimpD1_mul_D2` (`D₁ D₂ = 0`),
      `OddPJordan.doubleSemisimpD2_mul_D1` (`D₂ D₁ = 0`), and commutativity helpers
      `OddPJordan.commute_doubleSemisimpD1_one_add_D2`,
      `OddPJordan.commute_doubleSemisimpD2_one_add_D1`.
    * `OddPJordan.sdimSP_doubleSemisimp_order1`, `OddPJordan.sdimSP_doubleSemisimp_order2`, and
      `OddPJordan.barrier_sdimSP_noncomm`: for every odd prime `p` and every field `K`,
      `sdimSP p D₁ (1 + D₂) = 1 ≠ -1 = sdimSP p D₂ (1 + D₁)` in `ZMod p`.

22. **Barriers: Verlinde-Shaped Obstructions for `p ≥ 5`**
    (`OddPJordan/VerlindeObstruction.lean`, formalizing the four exact structural obstructions
    that prevent generalizing the unconditional `p = 3` `Ver_3 ≃ sVec_K` / `(TS)` / `(TT)` proof
    directly to odd primes `p ≥ 5`):
    * **Chebyshev fusion-ring obstruction to `Ver_p → sVec_K`**:
      `OddPJordan.verChebyshev_eval_neg_two_zmod` (explaining why `sdim_p` survives mod `p`),
      `OddPJordan.verChebyshev_two_eval_pm_one` (`p = 3` integer roots `±1`),
      `OddPJordan.verChebyshev_eval_int_ne_zero_of_prime_ge_five`,
      `OddPJordan.verChebyshev_eval_rat_ne_zero_of_prime_ge_five`,
      `OddPJordan.isVerPFusionInvariant_jordanBlock_eq_chebyshev`,
      `OddPJordan.isVerPFusionInvariant_chebyshev_eq_zero`,
      `OddPJordan.barrier_verP_no_int_fusion_hom`,
      `OddPJordan.barrier_verP_no_rat_fusion_hom`,
      `OddPJordan.barrier_verP_no_sVec_fusion_hom` (for every prime `p ≥ 5` and every `[CharP K p]`
      field `K`, `Ver_p` admits no fusion-ring invariant into `ℤ`, `ℚ`, or `SVecK0 = K_0(sVec)`),
      and sharp `p = 3` contrast `OddPJordan.ver3_sVec_fusion_invariant_exists`.
    * **Truncated Clebsch–Gordan rule and non-pointedness of intermediate simples**:
      `OddPJordan.verP_clebsch_gordan`,
      `OddPJordan.barrier_verP_nonpointed_intermediate` (for all `p ≥ 5` and `2 ≤ c ≤ p - 2`,
      `J_c ⊗ J_c` contains both `J_1` and `J_3` with multiplicity `1`),
      `OddPJordan.barrier_verP_nonFreeLayerDim_not_mult` (`nonFreeLayerDim (J_2 ⊗ J_2) = 2 ≠ 1`),
      and sharp `p = 3` contrast `OddPJordan.ver3_nonFreeLayerDim_J2_mul`.
    * **Failure of single-layer `(TS)` on intermediate `P`-layers**:
      `OddPJordan.barrier_verP_TS_multiLayer_intermediate` (for all `p ≥ 5` and `2 ≤ c ≤ p - 2`,
      `⋀^2(K^2 ⊠ J_c^P)` has both `F_1` and `F_3` nonzero) and exact `c = 2` witness
      `OddPJordan.barrier_verP_TS_multiLayer_J2_exact` (`dim F_1 = 3`, `dim F_3 = 1`).
    * **Failure of `(TT)` at `c = p - 1` (Verlinde shift & degree excess)**:
      general-`p` bridge `OddPJordan.truncSymPrimeEquivSymPModFrob`,
      `OddPJordan.blockCount_truncSym_prime_jordanBlock_le_prime`
      (`T^p(J_w) ≡ J_{p + 1 - w} (mod I_p)` for `1 ≤ w ≤ p`),
      `OddPJordan.barrier_verP_TT_degree_p_wrong_layer` (at `p ≥ 5`, `T^p(J_1 ⊠ J_{p - 1}^P)`
      has `dim F_2 = 1` and `dim F_{p - 1} = 0`, landing in non-invertible `L_2`), and
      `OddPJordan.barrier_verP_TT_top_degree_exceeds_exterior` (`p + 1 < (p - 1)^2` with
      `dim F_1(T^{(p - 1)^2}(J_1 ⊠ J_{p - 1}^P)) = 1` while every `⋀^{b₁}(J_1) ⊗ ⋀^{b₂}(J_1)`
      with `b₁ + p b₂ = (p - 1)^2` vanishes).

23. **Spin Group and Half-Spin Lagrangian Bridge (`solve.md` Propositions 2.1 & 2.2 → `Spin(Q)`)**
    (`OddPJordan/SpinHalfSpinBridge.lean`, formalizing `results/half-spin-oddp-solve.md` §2
    Propositions 2.1 & 2.2, `f21407e`, connecting `CliffordAlgebra.spinGroup Q` and
    `TauCeti.spinPlus` / `TauCeti.spinMinus` to `OddPBarrier.ExtEven` / `OddPBarrier.ExtOdd` of
    `⨁ J_{d_i}`):
    * **Exterior parity grading bridge** (characteristic-free):
      `OddPJordan.exteriorAlgebra_map_mem_evenOdd`, `OddPJordan.extEvenToEvenOdd_bijective`,
      `OddPJordan.extOddToEvenOdd_bijective`, `OddPJordan.evenOddZeroEquivExtEven_map`,
      `OddPJordan.evenOddZeroEquivExtOdd_map`, `OddPJordan.extEvenCongr_map`, and
      `OddPJordan.extOddCongr_map`.
    * **Cayley transform & Proposition 2.1 (`solve_prop21_lagrangian_normalForm`)**:
      `OddPJordan.isUnit_one_add_of_isUnipotent`, `OddPJordan.cayleyNilpotent_mul_one_add`,
      `OddPJordan.one_add_mul_cayleyNilpotent`, `OddPJordan.isNilpotent_cayleyNilpotent`,
      `OddPJordan.cayleyNilpotent_pow_eq`, `OddPJordan.blockCount_one_add_cayleyNilpotent`,
      `OddPJordan.submodule_map_le_iff_cayley`, `OddPJordan.cayleyNilpotent_skewAdjoint`,
      `OddPJordan.solve_prop21_lagrangian_normalForm` (over any field with `[Invertible (2 : K)]`,
      every orthogonal unipotent with all Jordan blocks even stabilizes a hyperbolic polarization
      `P : TauCeti.SpinPolarizationData Q` with `P.line = ⊥` and `g|_{P.W} ≃ ⨁ J_{d_i}`), and
      `OddPJordan.even_blockCount_of_orthogonal_veryEven` (even multiplicity of every block size).
    * **Proposition 2.2 & Siegel lifts (`solve_prop22_spinGroup_halfSpin_model`)**:
      `OddPJordan.spinRep_eq_smul_exteriorAlgebra_map` (`TauCeti.spinRep Q P u = c • ⋀(g|_{P.W})`
      with `c ^ 2 * det(g|_{P.W}) = 1` via the Chevalley reversal form, and
      `c = 1 ↔ IsUnipotent (spinRep Q P u)`),
      `OddPJordan.spinHalfSpin_equiv_of_polarizations` (polarization independence of the unordered
      pair `{spinPlus, spinMinus}` of `CliffordAlgebra.even Q`-modules via
      `evenCliffordEquivProdEnd` and Skolem–Noether),
      `OddPJordan.solve_prop22_spinGroup_halfSpin_model` (conjugacy of
      `{spinPlusAction u, spinMinusAction u}` to `{c • extEven (⨁ J_{d_i}), c • extOdd (⨁ J_{d_i})}`
      for ANY polarization `P` with `P.line = ⊥` and `2 ≤ finrank K V`),
      `OddPJordan.siegelTransvection_mem_spinGroup`, and
      `OddPJordan.exists_unipotent_spinGroup_of_partition` (explicit unipotent very-even lifts in
      `CliffordAlgebra.spinGroup (TauCeti.splitEvenForm K (∑ i, d i))`).
    * **End-to-end unconditional `Spin(Q)` half-spin separation theorems (`S⁺ ≇ S⁻`)**:
      `OddPJordan.solve_thm31_charZero_spinGroup` and
      `OddPJordan.solve_thm31_charZero_spinGroup_ofNondegenerate` (unconditional characteristic-`0`
      half-spin separation directly on `CliffordAlgebra.spinGroup Q` and
      `TauCeti.spinPlus` / `TauCeti.spinMinus`),
      `OddPJordan.solve_thm69_char3_spinGroup` (unconditional characteristic-`3` separation on
      `CliffordAlgebra.spinGroup Q`), and
      `OddPJordan.solve_thm69_tower_spinGroup` (tower-settled general odd-`p` separation on
      `CliffordAlgebra.spinGroup Q`).

24. **Two-Layer Symmetry, Height-`∞` Frobenius Collapse, Universal `N = 1` Lie Foil, Height `≥ 2`
    Hopf Collapse, and Graded `q`-Binomial Trace Collapse**
    (`OddPJordan/TwoLayerSymmetry.lean`, formalizing the proved self-contained theorems from
    `results/half-spin-oddp-two-layer-symmetry.md` §§1–5):
    * **Layer 1: `K_p` / `sVec ⊠ Ver_p^+ ⊠ 𝒟^(⊠(N-1))` Green-ring factorization**
      (explaining the "weirdness" of why height-1 `C_{p^N}` parity persists across levels: every
      higher-level `K_p` generator and every `Ver_p^+` simple has odd dimension and lies in the
      `+1`-eigenspace of the super-parity automorphism `θ(u_d) = (-1)^(d - 1) u_d`, while all
      odd-vs-even sign flips live solely in the level-1 `sVec` reflection `J_{p - 1}`):
      `OddPJordan.sameModIp_tensor_jordanBlock_mul_add_one`,
      `OddPJordan.sameModIp_tensor_jordanBlock_mul_sub_one`,
      `OddPJordan.odd_of_isKpGenerator`, `OddPJordan.ceo_eq54_step_factorization`,
      `OddPJordan.sVec_verPPlus_factorization_level1`, and
      `OddPJordan.twoLayer_sVec_greenRing_factorization`.
    * **Layer 2: Legendre `p`-adic valuation and height-`∞` Frobenius collapse (`F_{G_∞} = 0`)**:
      `OddPJordan.pow_factorial_dvd_mul_factorial`,
      `OddPJordan.padicValNat_prime_mul_factorial_div_pow`
      (`v_p((p n)! / (n!)^p) = s_p(n)`), and
      `OddPJordan.DividedPowerTrunc.dividedPower_basis_pow_prime_eq_zero` (`e_n^p = 0` for `n ≥ 1`
      in the truncated divided-power dual algebra `Γ_K(y) / (y^[q])`).
    * **Universal `N = 1` height-1 vs. height-`∞` parity separation on `T^p(J_p)`**
      (demonstrating that odd-`p` parity is genuinely a height-1 formal-group phenomenon and fails
      already at level `N = 1` under the primitive `α_p` / Lie derivation):
      `OddPJordan.truncAlgDeriv_pow_prime_eq_zero`, `OddPJordan.truncSymDeriv_pow_prime_eq_zero`,
      `OddPJordan.blockCount_pos_of_witness`,
      `OddPJordan.mvPoly_shiftUpDeriv_pow_sub_one_eq_neg_X1_pow`
      (`δ^(p - 1)(X_0^(p - 1) X_1) = -X_1^p`),
      `OddPJordan.truncSym_prime_lie_has_even_block`
      (`1 ≤ blockCount (1 + D) (p - 1)` and failure of `HasParity` on `T^p(J_p)`), and
      `OddPJordan.barrier_N1_truncSym_prime_height1_vs_lie` (sharp contrast with height-1
      `truncSymMap p p (jordanBlock K p)` where `T^p(J_p) ≡ J_1 (mod I_p)` satisfies `HasParity`).
    * **Formal-group height `h ≥ 2` Hopf collapse at `N = 1`**:
      `OddPJordan.pow_mul_pow_eq_zero_of_add_ge`,
      `OddPJordan.formalGroup_height_ge_two_eval_eq_add` (any `p`-typical formal group law with
      `v_1 = 0`, agreeing with `X + Y` below degree `p^2`, evaluates identically to `x + y` on
      pairs with `x^p = y^p = 0`), and
      `OddPJordan.barrier_N1_height_ge_two_collapse`.
    * **Offset-weighted graded `q`-binomial trace collapse on `Λ^*(J_{p k})`**:
      `OddPJordan.qInt_eq_zero_of_dvd`, `OddPJordan.gradedTraceLambdaPoly_eq_prod`,
      `OddPJordan.gradedTraceLambdaPoly_mul_prime_of_pow_eq_one` (`(1 + X^p)^k` when `s^p = 1`,
      `s^2 ≠ 1`), and `OddPJordan.gradedTraceLambdaPoly_mul_prime_of_pow_eq_neg_one`
      (`(1 + (-1)^(k + 1) X^p)^k` when `s^p = -1`, `s^2 ≠ 1`).

## Explicitly Excluded and External-Theory Archive Results

The following items from the investigation are intentionally excluded from formalization:
* **Refuted / overclaimed / unsupported claims**:
  - `results/half-spin-oddp-kgen-phi-extend.md` §6 "Input 1" (product-tilting `(SPLIT)`, refuted
    as Prop. 2.1 in `results/half-spin-oddp-ar-referee.md`, `4e66299`) and the general proof of
    `Thm E` (`25a6757`). The surviving proven cases of `Thm E` ARE formalized in
    `OddPJordan.ar_referee_sec34_surviving_thmE`.
  - In `results/proof-barrier-investigation.md` and `results/proof-barrier-investigation-check.md`
    (`c8db08b`, `C1–C15`): `OVERCLAIM` Rows 1 & 6, `CORRECTED` Row 2 mixed terms and Row 5 general
    `p ∤ d` claim, and `REFUTED` / `UNSUPPORTED` Rows 3 & 4.
* **Verified reductions resting on unformalized external literature / heavy analytic theory**:
  - **Species root-of-unity factorization `(H)`** (`results/half-spin-oddp-species-check.md` §3,
    `a7f8d69`, `results/half-spin-oddp-gauss-reduction.md` Thm. 4.1, `57de803`): reduction to
    Bryant–Johnson (2011) Thm. 4.8 (`ψ^n_Λ` periodicity), `φ(δ(V)) ≥ 0`, and the collapsed
    Adams criterion.
  - **Symonds `S^r(J_m) ≅ Ω^{-r} Λ^r(J_{q - m})` for general `r ≠ p`**
    (`papers/oddp-parity-note/oddp-parity-note.md` §7 "Level 2, and every level", `a392de0`):
    reduction to Symonds (2007) Cor. 3.11 + `(H)` (the exact degree-`p` Symonds theorem
    `symP_jordanBlock_blockCount` and Frobenius-quotient theorem
    `symP_mod_frob_jordanBlock_blockCount` ARE formalized from first principles in §14, and the
    exact `(ZMod p)[X]` Level-2 coefficient equivalence IS formalized in
    `OddPJordan.parity_note_sec7_level2_equiv`).
  - **Complex `FPdim` / `σ` closed forms and `(C-Z)` root-of-unity reductions**
    (`results/half-spin-oddp-quiet-referee.md` §3 C1, C5 & §3.3, `4134ee2`;
    `results/half-spin-oddp-n1-extend-r2.md` Props. 1.1, 1.2, 2.3 & Lemma 2.4, `6347a20`;
    `results/half-spin-oddp-n1-contra-r2.md` Cor. 2.4 & Prop. 4.3, `632c10a`): depend on
    Perron–Frobenius uniqueness on fusion rings, Bryant–Johnson (2010) Prop. 2.2, and `(H)` (the
    quiet/mirror digit rules, Step S4, C2, and mod-`p` survival C4 ARE formalized in §7).
  - **Adams operations `ψ^n_Λ` / `ψ^n_S` reductions**
    (`results/half-spin-oddp-adams-extend.md` Props. E1–E4, Lemma E5, `3bb4c16`;
    `results/half-spin-oddp-moves-check.md` §3 Prop. 3.1, `d2c434d`): depend on rational Adams
    operations in `A(G) ⊗ ℚ` and Bryant–Johnson (2010) Props. 2.1–2.2.
  - **Rational `GL_c` / `SL_2` hook linkage & general `S^r(J_c)` tilting**
    (`results/half-spin-oddp-hook-check.md` §3.1–§3.2, `84d4eac` / `a392de0`;
    `results/half-spin-oddp-pairing-check.md` §2 Step 1 `SL_2`-tilting trace for general `S^r(J_c)`,
    `cd55087` / `a392de0`): depend on rational `GL_c` linkage / `SL_2` tilting character theory
    (Claim 1 for `c = 2`, Step 2 reduction, and Step 3 norm splitting ARE formalized in §13, and
    `S^k(J_{p^N})` orbit-freeness / degree-`p` splitting ARE formalized in §14).
  - **Two-layer symmetry explicit do-not-attempt boundaries**
    (`results/half-spin-oddp-two-layer-symmetry.md` §5.5):
    1. *Unweighted `μ_{2p}`-collapse of `P^Lie_(φ, J_d)(t)` across all Benson species `φ` for
       general `d`*: open empirical claim (do not attempt beyond the proved `d = p k`
       offset-weighted graded trace collapse `gradedTraceLambdaPoly_mul_prime_of_pow_eq_one` /
       `gradedTraceLambdaPoly_mul_prime_of_pow_eq_neg_one` in §24).
    2. *Full `T^p(J_p)|_(α_p) ≅ (p - 1) J_{p - 1} ⊕ free` multiplicity*: do not attempt beyond the
       proved lower bound `1 ≤ blockCount (1 + truncSymDeriv p p (shift K p)) (p - 1)` in §24
       (`truncSym_prime_lie_has_even_block`).
    3. *External tensor-category classification theorems*
       (`Rep_K(H_F)̄ ≃ Ver_p ⊠ 𝒟^(⊠(N-1))`, Coulembier–Etingof–Ostrik `arXiv:2301.09804v3`
       Cor. 5.12; Etingof–Ostrik `arXiv:1912.12947v2` Cor. 8.12): external Tannakian / tensor
       category classification machinery; only the self-contained Green-ring level factorization
       `twoLayer_sVec_greenRing_factorization` is formalized in §24.
* **Open global conjectures**: Characteristic `0` (`solve_thm31_charZero_spinGroup`,
  `solve_thm31_charZero_spinGroup_ofNondegenerate`) and characteristic `p = 3`
  (`solve_thm69_char3_spinGroup`, `solve_thm69_char3_unconditional`,
  `hasParity_extMap_jordanBlock_char3_all`, `hasParity_truncSym_jordanBlock_char3_all`,
  `lambda_sdim_char3_all`) are now **completely settled unconditionally** directly on
  `CliffordAlgebra.spinGroup Q` and `TauCeti.spinPlus` / `TauCeti.spinMinus`. For general odd
  primes `p ≥ 5`, `IsTowerSettledBlock` (`TowerLifting.lean`, lifted to `Spin(Q)` in
  `solve_thm69_tower_spinGroup`) settles all levels `p ^ N - w` (`w ≤ p + 2`, `N ≥ 2`),
  `p ^ N + w` (`w < p`, `N ≥ 1`), and all `p ^ k * e` for tower-settled `e`, while `P(d)` for
  general even `d ≥ 2p` outside `IsTowerSettledBlock`, full `(B_core)` beyond settled families,
  full `(Λ-sdim)` / `(CC)` in degrees `p ≤ j ≤ cd - p`, `(C-Z)` / `Q4`, and `Δ_0 = χ` / `Δ_b = 0`
  remain open.
See `results/oddp-lean-fidelity-check.md` (`548c87f`) for the baseline fidelity audit.
-/
