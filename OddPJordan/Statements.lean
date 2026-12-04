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

set_option linter.style.header false

/-!
# Catalog of Reviewed and Refereed Odd-Characteristic Jordan-Block Theorems

Single entrypoint re-exporting all reviewed, fact-checked, and independently refereed positive
load-bearing lemmas and theorems formalized for `COD-338` / `COD-340..343` (half-spin Jordan types
of very even unipotent classes in odd characteristic `p`).

Every theorem listed below is proved with zero `sorry`, zero custom `axiom`, and zero
`native_decide`, and is verified for non-vacuity in `OddPJordan/Sanity.lean` and for standard
axioms only in `OddPJordan/AxiomCheck.lean`.

## Theorem Map (Lean Theorem ↔ Reviewed Archive Source)

1. **Bottom-Layer Functors, Layer Criteria, Lemma Z, and `Δ`-adic Layers**
   (`OddPJordan/LayerFunctors.lean`):
   * `OddPJordan.finrank_bottomLayer_eq_blockCount` (`Benson Lemma 5.4.1`;
     `results/half-spin-oddp-tx-proof.md` §2, `2d094b2`, refereed in
     `results/half-spin-oddp-tx-referee.md` §3, `87c68b4`):
     `dim F_c(u - 1) = n_c(u)`.
   * `OddPJordan.blockCount_bottomLayerMap_eq_sum`,
     `OddPJordan.blockCount_bottomLayerMap_lt`,
     `OddPJordan.sameModIp_of_bottomLayer_sameModIp` (`tx-proof.md` §2, refereed `87c68b4`):
     exact layer dictionary on `J_m` and triangular read-off mod `I_p`.
   * `OddPJordan.layer_parity_criterion` (`results/half-spin-oddp-n1-contra-r2.md` Thm. 2.3,
     verified in `results/half-spin-oddp-n1-factcheck-contra-r2.md` row 3, `632c10a`):
     block parity on `M` is equivalent to shifted parity on layers `F_1, ..., F_{p-1}`.
   * `OddPJordan.sdim_eq_sum_bottomLayer` (Formula N3,
     `results/half-spin-oddp-kgen-phi-extend.md` §1, verified `25a6757`):
     `sdim_p(u) = ∑_{c=1}^{p-1} (-1)^(c+1) c · sdim_p(F_c(u))`.
   * `OddPJordan.square_zero_layer_readoff` (`results/half-spin-oddp-n1-extend.md` Lemma 4.1 &
     Cor. 4.2, verified `632c10a`): exact two-layer read-off when `(u^q - 1)^2 = 0`.
   * `OddPJordan.lemmaZ` (`tx-proof.md` §3.2, `2d094b2`, independently refereed in
     `tx-referee.md` §§3, 4.2, `87c68b4`): `F_k(π ⊗ id) = 0`, `F_k(ι ⊗ id) = 0`,
     `F_k(X_2 ⊗ id) = 0` for `1 ≤ k ≤ p - 1`.
   * `OddPJordan.deltaLayer_blockCount`, `OddPJordan.inIp_iff_deltaLayer_free` (Lemma R2.1,
     `results/half-spin-oddp-adams-extend-r2.md` §2, verified in
     `results/half-spin-oddp-adams-factcheck-extend-r2.md` row 1, `3bb4c16`).

2. **Kouwenhoven `(K2)` Module Decomposition** (`OddPJordan/K2.lean`,
   `results/half-spin-oddp-n1-extend.md` Thm. 4.3, fact-checked in
   `results/half-spin-oddp-n1-factcheck-extend.md` §2, `632c10a`):
   * `OddPJordan.kouwenhoven_K2`: exact Jordan-block multiplicities of `Λ^r(J_{q + 1})` in terms
     of `Λ^{r-2}(J_{q-1})`, `Λ^{r-1}(J_{q-1})`, and `Λ^r(J_{q-1})` for `q = p^k`.

3. **Heller Shift, Kouwenhoven `(K1)`, and Unconditional Theorem 1**
   (`OddPJordan/HellerShift.lean`, `OddPJordan/K1AndTheorem1.lean`,
   `results/half-spin-oddp-k1-proof.md` Thm. 1.1 & §§3.1–3.5, `919926f`, independently refereed
   in `results/half-spin-oddp-k1-check.md`, `a60ee1e`;
   `papers/oddp-parity-note/oddp-parity-note.md` Thm. 1 / §4, `a392de0`):
   * `OddPJordan.heller_shift_blockCount`,
     `OddPJordan.heller_shift_extMap_jordanBlock_sub_one`:
     for `¬ p ∣ r`, `n_j(Λ^r(J_{q-1})) = n_{q-j}(Λ^{r-1}(J_{q-1}))` (`1 ≤ j < q`).
   * `OddPJordan.k1_lemma1`, `OddPJordan.k1_lemma2`, `OddPJordan.kouwenhoven_K1`:
     `Λ^{np}(J_{p^k - 1}) ≅ Λ^n(J_{p^{k-1} - 1}) ⊕ J_{p^k}^{⊕ M}`.
   * `OddPJordan.theorem1_sub_one`, `OddPJordan.theorem1_add_one`:
     unconditional exterior-power parity law for `J_{p^k - 1}` and `J_{p^k + 1}`.
   * `OddPJordan.theorem1_sub_one_half_spin_sep`,
     `OddPJordan.theorem1_add_one_half_spin_sep`:
     unconditional half-spin non-isomorphism `Λ^ev ≢ Λ^odd (mod I_p)` for `J_{p^k ± 1}`.

4. **Boolean Rank Fact and Theorem 2 (`Ten_{C_p}^{C_{p²}}(J_2)`)**
   (`OddPJordan/BooleanRankAndTenJ2.lean`):
   * `OddPJordan.boolean_rank_inj`, `OddPJordan.boolean_rank_surj` (Theorem 5.3 / Lemma R2.2a,
     `results/half-spin-oddp-n1-extend.md` §5, verified `632c10a`):
     full-rank multiplication by `e_1^a` in the Boolean algebra `K[x_1,...,x_p]/(x_i^2)`.
   * `OddPJordan.theorem2_ten_J2_blockCount`, `OddPJordan.theorem2_ten_J2` (Theorem R2.2,
     `results/half-spin-oddp-adams-extend-r2.md` §3, verified in
     `results/half-spin-oddp-adams-factcheck-extend-r2.md` row 3, `3bb4c16`, rechecked in
     `tx-referee.md` §2, `87c68b4`):
     `Ten_{C_p}^{C_{p²}}(J_2) ≡ J_{p² - p + 2} (mod I_p)`.

5. **Tensor Induction `Ten`, Inflation Lemma, Ten–Heller Lemma, and Theorem T (Theorem 5)**
   (`OddPJordan/TenHeller.lean`, `OddPJordan/TheoremT.lean`):
   * `OddPJordan.blockCount_cyclicIndOp`, `OddPJordan.inIp_of_cyclic_pieces`,
     `OddPJordan.twistedCyclicOp_conj_cyclicIndOp` (`results/half-spin-oddp-solve.md` Lemma 5.1,
     `f21407e`).
   * `OddPJordan.tenOp_inflation` (Inflation Lemma,
     `results/half-spin-oddp-adams-contra.md` §5.1, verified in
     `results/half-spin-oddp-adams-factcheck-contra.md` row 11, `3bb4c16`).
   * `OddPJordan.tenOp_jordanBlock_two_sameModIp`,
     `OddPJordan.tenOp_jordanBlock_prime_pow_free`.
   * `OddPJordan.tenHeller_J_sub_one_blockCount`, `OddPJordan.tenHeller_J_sub_one`
     (Ten–Heller Lemma, `adams-contra.md` §5.2, verified in `adams-factcheck-contra.md` row 12,
     `3bb4c16`): `Ten(J_{q - 1}) ≡ J_{pq - 1} (mod I_p)`.
   * `OddPJordan.theoremT`, `OddPJordan.theoremT_even_parity` (Theorem T / Theorem 5,
     `results/half-spin-oddp-tx-proof.md` §§3.1–3.4, `2d094b2`, independently refereed in
     `results/half-spin-oddp-tx-referee.md`, `87c68b4`;
     `papers/oddp-parity-note/oddp-parity-note.md` Thm. 5, `a392de0`):
     `Ten(J_{q + 1}) ≡ J_{p² q - p + 2} ⊕ J_{pq - 1} (mod I_p)` (`q = p^i`, `i ≥ 1`).

6. **Lucas Base-`p` Closure, `J_1`-Quotient Algebra, and Graded Tensor-Induction Machinery**
   (`OddPJordan/LucasClosureAndJ1Algebra.lean`):
   * `OddPJordan.inIp_of_twistedCyclicOp`, `OddPJordan.inIp_tensor_right`,
     `OddPJordan.inIp_tensor_left` (`solve.md` Lemma 5.1(b), `f21407e`).
   * `OddPJordan.wedge_summand_of_choose_ne_zero` (`solve.md` Lemma 6.6, `f21407e`),
     `OddPJordan.lucas_parity_closure`, `OddPJordan.lucas_parity_closure_lt_two_mul`
     (`solve.md` Prop. 6.7, `f21407e`),
     `OddPJordan.hasParity_extMap_of_bCore`, `OddPJordan.half_spin_sep_of_bCore`
     (`solve.md` Thms. 5.2, 6.8–6.9, `f21407e`, verified in `check.md`, `f21407e`).
   * `OddPJordan.finrank_j1Quot_eq_n1`, `OddPJordan.j1QuotPairing_isPerfPair`,
     `OddPJordan.j1ExtQuot_poincare_duality`, `OddPJordan.j1ExtMul_comm`,
     `OddPJordan.j1QuotTensorMap_injective`, `OddPJordan.j1ExtProdMap_injective`
     (`results/half-spin-oddp-n1-extend.md` Lemma 2.2, Props. 2.3–2.4, verified in
     `results/half-spin-oddp-n1-factcheck-extend.md`, `632c10a`).
   * `OddPJordan.tenOp_prodMap_sameModIp`, `OddPJordan.tenOp_prodFunOp_conj`,
     `OddPJordan.blockCount_tenOp_prodFunOp`, `OddPJordan.tenOp_cyclicIndOp_inIp`
     (`solve.md` Lemma 7.2(a)–(c), verified in `check.md` §2.13, `f21407e`).
   * `OddPJordan.extMap_cyclicIndOp_inIp_of_not_dvd`,
     `OddPJordan.extMap_cyclicIndOp_sameModIp_tenOp`,
     `OddPJordan.extMap_jordanBlock_mul_prime_inIp`,
     `OddPJordan.extMap_jordanBlock_mul_prime_sameModIp`
     (`solve.md` Prop. 7.1 & Cor. 7.3, verified in `check.md` §2.12, `f21407e`).

7. **Quiet-Species Digit Rule and `λ`-Superdimension `(WB_core)` Equivalence**
   (`OddPJordan/QuietSpeciesAndSdim.lean`):
   * `OddPJordan.sdimNat_sub_prime_pow`, `OddPJordan.map_sLevel1_mod_p`,
     `OddPJordan.bensonSpecies_inflation`, `OddPJordan.quiet_species_digit_rule`,
     `OddPJordan.card_quiet_species`, `OddPJordan.mirror_species_digit_rule`,
     `OddPJordan.card_mirror_species`
     (`results/half-spin-oddp-quiet-referee.md` §§1–4, `4134ee2`).
   * `OddPJordan.poly_mod_p_factorization`, `OddPJordan.lambda_sdim_iff_wb_core`,
     `OddPJordan.lambda_sdim_of_lt_two_mul`, `OddPJordan.sdim_of_hasParity`,
     `OddPJordan.sdim_extMap_of_hasParity`, `OddPJordan.wb_core_of_hasParity`,
     `OddPJordan.sdim_extEven_sub_extOdd`, `OddPJordan.half_spin_sep_of_sdim_ne`,
     `OddPJordan.half_spin_sep_of_sdim_extMap`
     (`results/half-spin-oddp-gauss-reduction.md` §4, Thms. 4.1, 4.3 & Cor. 4.4, `57de803`).

## Explicitly Excluded Claims

The following items from the investigation are intentionally excluded because they were refuted,
unsupported, or have not yet been independently refereed:
* `results/half-spin-oddp-kgen-phi-extend.md` §2 / `Thm E` beyond small cases (refuted in
  `results/half-spin-oddp-ar-referee.md`, `4e66299`).
* Rows 1, 3, 4, and 6 of `results/proof-barrier-investigation.md` (refuted or marked unsupported
  in `results/proof-barrier-investigation-check.md` C1–C14, uncommitted at `fbd0a2b`).
* Coordinator sketches in `results/half-spin-oddp-normal-form-note.md` (`fbd0a2b`, explicitly
  tagged "No referee has checked them" / "proved (sketch)").
* `papers/oddp-parity-note/oddp-parity-note.md` Theorems 6 & 7 (`a392de0`, explicitly tagged
  "not yet by an independent referee"; all of their proved and refereed inputs are formalized
  above).
-/
