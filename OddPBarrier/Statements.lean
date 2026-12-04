module

public import OddPBarrier.Basic
public import OddPBarrier.Semisimplification
public import OddPBarrier.Koszul
public import OddPBarrier.Restriction
public import OddPBarrier.StableK0
public import OddPBarrier.GaussCircularity
public import OddPBarrier.SplitCounterexample
public import OddPBarrier.ParityEquivalence
public import OddPBarrier.LieFilter
public import OddPBarrier.AdditionalBarriers

set_option linter.style.header false

/-!
# Catalog of Accepted and Reviewed Odd-Characteristic Proof Barriers

Single entrypoint re-exporting all accepted and reviewed proof barriers formalized for `COD-338`
/ `COD-340..343` (half-spin Jordan types of very even unipotent classes in odd characteristic `p`).

Every theorem listed below is proved with zero `sorry`, zero custom `axiom`, and zero
`native_decide`, and is verified for non-vacuity in `OddPBarrier/Sanity.lean` and for standard
axioms only in `OddPBarrier/AxiomCheck.lean`.

## Barrier Map (Lean Theorem ↔ Accepted Archive Source)

1. **Barrier B5 (Dimension equality and exterior-power symmetries)**
   (`results/half-spin-oddp-n1-dossier.md` §6, `632c10a`):
   * `OddPBarrier.finrank_extEven_eq_extOdd`: `dim Λ^ev(M) = dim Λ^odd(M)` for any nonzero
     finite-dimensional space `M`.
   * `OddPBarrier.blockCount_extMap_compl`,
     `OddPBarrier.blockCount_extEven_eq_extOdd_of_odd_finrank`: Hodge complement symmetry
     `blockCount (Λ^r f) c = blockCount (Λ^(d - r) f) c` and half-spin equality in odd dimension.

2. **Barrier B1 (Semisimplification non-descent)** (`results/half-spin-oddp-solve.md` §8,
   `f21407e`, verified in `results/half-spin-oddp-check.md` §2.14, `f21407e`):
   * `OddPBarrier.b1_ext_top_jordanBlock`: `J_p ∈ I_p` (`sdim_p(J_p) = 0`), yet
     `Λ^p(J_p) ≅ J_1 ∉ I_p` (`sdim_p = 1`).
   * `OddPBarrier.b1_parity_failure_char3`: in characteristic `3`, `J_2 ⊕ J_3 ≡ J_2 (mod I_3)`
     and `Λ^3(J_2) = 0`, yet `Λ^3(J_2 ⊕ J_3)` has `n_1 = 1`, violating both congruence mod `I_3`
     and even-block parity `ε = 0`.

3. **Barrier B10 (Blindness below degree `p`)** (`results/half-spin-oddp-n1-contra.md` §6.4,
   `632c10a`, verified in `results/half-spin-oddp-n1-factcheck-contra.md` row 20, `632c10a`):
   * `OddPBarrier.b10_ext_jordanBlock_prime_blockCount`,
     `OddPBarrier.b10_ext_jordanBlock_prime_inIp`
   * `OddPBarrier.b10_blindness_below_p`: for any odd prime `p` and unipotent `f`, adjoining `J_p`
     (`X = f ⊕ J_p`) leaves `X ≡ f` and `Λ^r(X) ≡ Λ^r(f) (mod I_p)` for all `r < p`, while forcing
     `Λ^ev(X) ≅ Λ^odd(X)` (`blockCount`, `SameModIp`, and `sdim` all coincide).

4. **Barrier B13 (Bottom-layer functor fails to commute with `Λ^p`)**
   (`results/half-spin-oddp-n1-contra-r2.md` §6, `632c10a`, verified in
   `results/half-spin-oddp-n1-factcheck-contra-r2.md` row 20, `632c10a`):
   * `OddPBarrier.b13_bottomLayer_jordanBlock_zero`: `Φ(J_{p s}) = 0` (`s = p^i`).
   * `OddPBarrier.b13_bottomLayer_ext_pos`: `dim F_1(Λ^p(J_{p s})) ≥ s > 0`.

5. **Barrier B-K (Exact-functor / Koszul barrier)** (`results/half-spin-oddp-kgen-phi-dossier.md`
   §4 & `results/half-spin-oddp-kgen-phi-extend.md` §2, `25a6757`, verified in
   `results/half-spin-oddp-kgen-phi-factcheck-extend.md` Q8 and row 2, `25a6757`):
   * `OddPBarrier.koszul_exact_jordanBlock_two`: exactness of the canonical degree-`n` Koszul
     sequence on `J_2`.
   * `OddPBarrier.blockCount_symMap_prime_jordanBlock_two` &
     `OddPBarrier.sdim_symMap_prime_jordanBlock_two`: `S^p(J_2) ≅ J_p ⊕ J_1` (`sdim_p = 1`).
   * `OddPBarrier.barrier_BK`: no `ZMod p`-valued invariant can be conjugacy-invariant, additive
     on direct sums and the canonical degree-`n` Koszul exact sequences on `J_2`, multiplicative on
     tensor products, and agree with `sdim_p` on `J_1`, `J_2`, and `J_p`.

6. **Barrier B4 / Q10 (Restriction blindness) and Proposition 6.1**
   (`results/half-spin-oddp-n1-contra.md` §6.1 & §7.1, `632c10a`, verified in
   `results/half-spin-oddp-n1-factcheck-contra.md` rows 13–14, `632c10a`):
   * `OddPBarrier.barrier_B4_restriction_blind`: if `¬ InIp p f`, then
     `blockCount ((extEven f) ^ p) = blockCount ((extOdd f) ^ p)` (fact-check row 13).
   * `OddPBarrier.prop61_res_injective_on_Ip`: `SameModIp p f g` and equal `p`-th power Jordan
     types imply identical full Jordan types (fact-check row 14).
   * `OddPBarrier.prop61_halfSpin_iff_sameModIp`: when `¬ InIp p f`, full half-spin equality is
     equivalent to `SameModIp p (extEven f) (extOdd f)`.

7. **Grothendieck-group / Stable `K_0` barrier** (Linear-tracked barrier `COD-343`, formalized
   via `TauCeti.RepresentationTheory.GrothendieckGroup`, not backed by a standalone archive file;
   see `results/oddp-lean-fidelity-check.md`, `548c87f`):
   * `OddPBarrier.exactK0_eq_finrankK0_smul_one`, `OddPBarrier.stableK0_hom_eq_finrank_smul`:
     every additive homomorphism on `G_0(k[G])` vanishing on `(indK0 k ⊥).range` (projective
     classes) factors through dimension modulo `|G|` (and hence through
     `K_0(stmod k[G]) = G_0(k[G]) / (indK0 k ⊥).range ≅ ℤ / |G|ℤ`).
   * `OddPBarrier.stableK0_hom_eq_of_finrank_eq`, `OddPBarrier.stableK0_blind_to_halfSpin`:
     equal-dimension representations (including `Λ^ev(M)` and `Λ^odd(M)`) have identical image
     under every additive homomorphism on `G_0(k[G])`.
   * `OddPBarrier.stableK0_no_sdim_descend`: `sdim mod p` does not descend to `G_0(k[G])` (or
     its quotient `G_0(k[G]) / (indK0 k ⊥).range`) for any odd prime `p`.

8. **Gauss-congruence circularity and Frobenius-twist triviality**
   (`results/half-spin-oddp-gauss-reduction.md` §3, Step 1, Prop. 3.1(a)–(d), Cor. 3.2, `57de803`;
   `papers/oddp-parity-note/oddp-parity-note.md` §7, `a392de0`, Linear `COD-340`):
   * `OddPBarrier.gauss_step1_even_nNeg`: `∏ z ∈ Z, z = 1` forces an even count of `z` with
     `z^q = -1`.
   * `OddPBarrier.gauss_prop31_a`, `OddPBarrier.gauss_prop31_b`, `OddPBarrier.gauss_prop31_c`,
     `OddPBarrier.gauss_prop31_d`, `OddPBarrier.gauss_prop31_d_of_orbit`,
     `OddPBarrier.gauss_cor32_circularity`: full Galois-orbit proof that `H`-stability of `Z`
     automatically forces `(p - 1) p^(N - 1) ∣ g · D_N(Z)` and the tautological Gauss congruence
     `p^N ∣ (g · Φ - S_{q/p})`, giving the exact equivalence between `T = S_{q/p} / g` and
     `Φ mod p^N`.
   * `OddPBarrier.frobTwist_jordanBlock_matrix`, `OddPBarrier.blockCount_frobTwist_jordanBlock`,
     `OddPBarrier.blockCount_frobTwist_piMap_jordanBlock`: entrywise Frobenius twist fixes every
     Jordan block and every direct sum of Jordan blocks identically.

9. **Failure of `(SPLIT)` on the `SL_2`-tilting module `T(p)`**
   (`results/half-spin-oddp-ar-referee.md` §3.3, `4e66299`;
   `papers/oddp-parity-note/oddp-parity-note.md` §7, `a392de0`):
   * `OddPBarrier.symContract_comp_symIncl`,
     `OddPBarrier.blockCount_symMap_pred_jordanBlock_two`,
     `OddPBarrier.barrier_SPLIT_counterexample`: on `T(p) = Sym^(p - 1)(K^2) ⊗ K^2`,
     `x = 1 + splitRho K p` is an order-`p` `SL_2(K)`-equivariant unipotent operator with
     `sdim p x = 4 ≠ 0 = sdim p 1`, while the `SL_2`-action `u_T` of `J_2` lies in `I_p`.

10. **Barrier B-O1 / Q2 (Wrong-parity block in `Λ^a(J_d)` produces `n_1(Λ^odd) ≥ 1`)**
    (`results/half-spin-oddp-n1-contra.md` §2, `632c10a`, verified in
    `results/half-spin-oddp-n1-factcheck-contra.md` row 1, `632c10a`):
    * `OddPBarrier.blockCount_tensor_jordanBlock_two`, `OddPBarrier.n1_tensor_self_pos`,
      `OddPBarrier.barrier_BO1_wrong_parity_gives_trivial_odd`: proves the `¬ P(d) ⇒ ¬ Q1`
      direction of `Q1 ⇔ P(d)` (a non-`p`-divisible wrong-parity block `J_k` in `Λ^a(J_d)` builds
      an explicit 2-block or 3-block even-part partition with `1 ≤ n1 (extOdd _)`).

11. **Barrier B-A (Lie-algebra / primitive-Hopf filter), weight grading, Hodge duality, and
    Gysin short exact sequence** (`papers/oddp-parity-note/oddp-parity-note.md` §7, `a392de0`;
    `results/half-spin-oddp-tx-referee.md` §5, `87c68b4`;
    `results/half-spin-oddp-lefschetz-note.md` §2, `55b3c39`;
    `results/proof-barrier-investigation.md` Row 5, verified in
    `results/proof-barrier-investigation-check.md` C10, `c8db08b`):
    * `OddPBarrier.graded_block_offset_parity`, `OddPBarrier.gysin_offset_arithmetic`,
      `OddPBarrier.gysin_short_exact_jordanBlock`: graded `c_1`-string offset parity, the exact
      `D`- and `(1 + N)`-equivariant Gysin short exact sequence
      `0 → Λ^(r + 1)(J_d) → Λ^(r + 1)(J_{d + 1}) → Λ^r(J_d) → 0`, and Row 5 offset arithmetic.
    * `OddPBarrier.derivationExt_shift_pow_basis`, `OddPBarrier.derivationExt_shift_basis`,
      `OddPBarrier.derivationExt_shift_mem_weightSubspace`,
      `OddPBarrier.derivationExt_shift_weightZero`,
      `OddPBarrier.graded_string_top_bottom_weight`: exact weight-grading structure for
      `D = derivationExt a (shift K d)` and top/bottom string-weight identity.
    * `OddPBarrier.derivationExt_pow_prime`: general char-`p` Frobenius-Leibniz identity
      `(derivationExt r N) ^ p = derivationExt r (N ^ p)`.
    * `OddPBarrier.derivationExtHodgeEquiv_comm`,
      `OddPBarrier.blockCount_one_add_derivationExt_sub`: general sign-free Hodge duality
      `blockCount (1 + D_r) c = blockCount (1 + D_{d - r}) c`.
    * `OddPBarrier.barrier_BA_lie_fails_char3`: in characteristic `3`, on `Λ^3(K^6)`,
      `1 + derivationExt 3 (shift K 6)` has exact Jordan type `2 J_7 ⊕ J_6` (breaking `P(6)`),
      while `rankSeq (extMap 3 (jordanBlock K 6)) 7 ≥ 1 ≠ 0 = rankSeq (1 + D) 7`.
    * `OddPBarrier.barrier_BA_lie_halfSpin_equal_J8_char3`
      (`papers/oddp-parity-note/oddp-parity-note.md` §7, `a392de0`): in characteristic `3`, on
      `J_8`, `oneAddDerivationExtEven K 8` and `oneAddDerivationExtOdd K 8` both have exact Jordan
      type `4 J_1 ⊕ 2 J_8 ⊕ 12 J_9` and admit an explicit `K[D]`-module isomorphism
      `ExtEven K (Fin 8 → K) ≃ₗ[K] ExtOdd K (Fin 8 → K)` (breaking half-spin separation `(S)`).

12. **Barrier B11 (Brauer-quotient / relative-trace generation obstruction)**
    (`results/half-spin-oddp-n1-contra.md` §3.1 Prop. 3.1, `632c10a`, verified in
    `results/half-spin-oddp-n1-factcheck-contra.md` row 6, `632c10a`):
    * `OddPBarrier.relTraceMap_eq_sub_one_pow_pred`,
      `OddPBarrier.sum_pow_range_prime_pow_eq_sub_one_pow`,
      `OddPBarrier.map_relTraceMap_ker_pow_eq`,
      `OddPBarrier.finrank_brauerQuot_eq_sum_lt_prime`
    * `OddPBarrier.barrier_B11_prop31`, `OddPBarrier.barrier_B11_of_brauerQuot_vanish`:
      `W_r(L)` surjects onto `brauerOddLowIdeal p u r` in `Br_G(⋀^r L)`, so `W_r(L) = (⋀^r L)^G`
      iff `brauerOddLowIdeal p u r = ⊤`. The infinite odd-prime family `L = J_{p^2 - 1}`
      (Cor. 3.2) is formalized as `OddPJordan.barrier_B11_cor32_all_odd_p`.

13. **Barrier B12 (Restriction-lift virtual character failure at `p = 3, q = 9`)**
    (`results/half-spin-oddp-n1-contra-r2.md` §4.1 & §6, `632c10a`, verified in
    `results/half-spin-oddp-n1-factcheck-contra-r2.md` row 10, `632c10a`):
    * `OddPBarrier.betaMult3_fourier_eq`, `OddPBarrier.betaMult3_4_eq`,
      `OddPBarrier.betaMult3_5_eq`, `OddPBarrier.betaMult3_7_eq`,
      `OddPBarrier.betaCharPoly_J7`, `OddPBarrier.blockCount_extMap_3_J7_char3`,
      `OddPBarrier.barrier_B12_beta_fails_char3`: exact rational Fourier multiplicities show
      `β(J_4)` (`m_0 = -2/3`) and `β(J_5)` (`m_3 = -1/3`) are not characters, while `β(J_7)` IS
      a character with `e_3(Z) = -1` yet `⋀^3(J_7) ≅ J_1 ⊕ J_7 ⊕ 3 J_9` has `σ_9 = 2`
      (discrepancy `3`).

## Explicitly Excluded and External-Theory Archive Results

The following items from the barrier investigation are intentionally excluded:
* **Refuted / overclaimed / unsupported claims in `results/proof-barrier-investigation.md` and
  `results/proof-barrier-investigation-check.md` (`c8db08b`, checks `C1–C15`)**:
  - Row 1 & Row 6 (`OVERCLAIM`): overclaimed level-`≥ 2` extension of Prop. 5 and wild-type
    pincer claims.
  - Row 2 mixed-term claim & Row 5 general `p ∤ d` claim (`CORRECTED`): only the verified Gysin
    sequence and offset arithmetic of Row 5 (`C10`) are formalized above.
  - Row 3 & Row 4 (`REFUTED` / `UNSUPPORTED`): `L_max` as exact depth and odd-`p` level-2 failure.
* **Verified external-theory / specialized computations left outside this library**:
  - `proof-barrier-investigation-check.md` Rows 1–2 verified Artin–Hasse Witt identity and exact
    Witt residues (`W_2 ≡ e_9 - e_3 e_6 mod (3, J)`, `W_3 ≡ e_8 + e_2 e_6 + e_2^2 e_4 mod (2, J)`,
    `c8db08b` C1–C2; Witt-vector ring identities not used downstream).
  - `results/half-spin-oddp-ar-referee.md` §2.1 Prop. 2.1 & §2.3 (`4e66299`): rational
    `GL(W) × GL(U)` and `SL_2' × SL_2` product-tilting refutations (depend on rational reductive
    group Weyl/tilting character theory; the `(SPLIT)` consequence on `T(p)` IS formalized as
    `OddPBarrier.barrier_SPLIT_counterexample`).
  - `results/half-spin-oddp-adams-contra.md` §2.2–§2.4 (`3bb4c16`): refutation of the `(K_gen)`
    factorization lemma at `(p, q, a, b) = (3, 3, 2, 2)` and Adams `ψ^n_Λ` failure at `d = 8,
    p = 3` (depend on rational Adams operations in `A(G) ⊗ ℚ`).
See `results/oddp-lean-fidelity-check.md` (`548c87f`) for the fidelity audit baseline.
-/
