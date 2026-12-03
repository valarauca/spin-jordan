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

set_option linter.style.header false

/-!
# Catalog of Accepted and Reviewed Odd-Characteristic Proof Barriers

Single entrypoint re-exporting all accepted and reviewed proof barriers formalized for `COD-338`
/ `COD-340..343` (half-spin Jordan types of very even unipotent classes in odd characteristic `p`).

Every theorem listed below is proved with zero `sorry`, zero custom `axiom`, and zero
`native_decide`, and is verified for non-vacuity in `OddPBarrier/Sanity.lean` and for standard
axioms only in `OddPBarrier/AxiomCheck.lean`.

## Barrier Map (Lean Theorem ↔ Accepted Archive Source)

1. **Barrier B5 (Dimension equality)** (`results/half-spin-oddp-n1-dossier.md` §6, `632c10a`):
   * `OddPBarrier.finrank_extEven_eq_extOdd`: `dim Λ^ev(M) = dim Λ^odd(M)` for any nonzero
     finite-dimensional space `M`.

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
   * `OddPBarrier.koszul_exact_jordanBlock_two`: exactness of the canonical Koszul sequence on
     `J_2`.
   * `OddPBarrier.blockCount_symMap_prime_jordanBlock_two` &
     `OddPBarrier.sdim_symMap_prime_jordanBlock_two`: `S^p(J_2) ≅ J_p ⊕ J_1` (`sdim_p = 1`).
   * `OddPBarrier.barrier_BK`: no `ZMod p`-valued invariant can be conjugacy-invariant, additive
     on direct sums and Koszul short exact sequences, multiplicative on tensor products, and agree
     with `sdim_p` on `J_1`, `J_2`, and `J_p`.

6. **Barrier B4 / Q10 (Restriction blindness) and Proposition 6.1**
   (`results/half-spin-oddp-n1-contra.md` §6.1 & §7.1, `632c10a`, verified in
   `results/half-spin-oddp-n1-factcheck-contra.md` rows 13–14, `632c10a`):
   * `OddPBarrier.barrier_B4_restriction_blind`: if `¬ InIp p f`, then
     `blockCount ((extEven f) ^ p) = blockCount ((extOdd f) ^ p)`.
   * `OddPBarrier.prop61_res_injective_on_Ip`: `SameModIp p f g` and equal `p`-th power Jordan
     types imply identical full Jordan types.
   * `OddPBarrier.prop61_halfSpin_iff_sameModIp`: when `¬ InIp p f`, full half-spin equality is
     equivalent to `SameModIp p (extEven f) (extOdd f)`.

7. **Stable `K_0` barrier (`COD-343`)** (via `TauCeti.RepresentationTheory.GrothendieckGroup`):
   * `OddPBarrier.stableK0_hom_eq_finrank_smul`: every additive invariant on `G_0(k[G])` vanishing
     on projective classes factors through dimension modulo `|G|`.
   * `OddPBarrier.stableK0_blind_to_halfSpin`: equal-dimension representations (including
     `Λ^ev(M)` and `Λ^odd(M)`) have identical image under every additive invariant on `G_0(k[G])`.
   * `OddPBarrier.stableK0_no_sdim_descend`: `sdim mod p` does not descend to `G_0(k[G])` or
     `K_0(stmod k[G])` for any odd prime `p`.

8. **Gauss-congruence circularity and Frobenius-twist triviality**
   (`results/half-spin-oddp-gauss-reduction.md` Prop. 3.1 & Cor. 3.2, `57de803`; `COD-340`;
   `papers/oddp-parity-note/oddp-parity-note.md` §7, `a392de0`):
   * `OddPBarrier.gauss_prop31_a`, `OddPBarrier.gauss_prop31_c`, `OddPBarrier.gauss_prop31_d`,
     `OddPBarrier.gauss_cor32_circularity`: exact algebraic equivalence between `T = S_{q/p} / g`
     and `Φ mod p^N`.
   * `OddPBarrier.frobTwist_jordanBlock_matrix`, `OddPBarrier.blockCount_frobTwist_jordanBlock`:
     entrywise Frobenius twist fixes `jordanBlock K d` identically.

9. **Failure of `(SPLIT)` on the `SL_2`-tilting module `T(p)`**
   (`results/half-spin-oddp-ar-referee.md` §3.3, `4e66299`;
   `papers/oddp-parity-note/oddp-parity-note.md` §7, `a392de0`):
   * `OddPBarrier.barrier_SPLIT_counterexample`: on `T(p) = Sym^(p - 1)(K^2) ⊗ K^2`,
     `x = 1 + splitRho K p` is an order-`p` `SL_2(K)`-equivariant unipotent operator with
     `sdim p x = 4 ≠ 0 = sdim p 1`, while the `SL_2`-action `u_T` of `J_2` lies in `I_p`.

10. **Barrier B-O1 / Q2 (Wrong-parity block in `Λ^a(J_d)` produces `n_1(Λ^odd) ≥ 1`)**
    (`results/half-spin-oddp-n1-contra.md` §2, `632c10a`, verified in
    `results/half-spin-oddp-n1-factcheck-contra.md` row 1, `632c10a`):
    * `OddPBarrier.blockCount_tensor_jordanBlock_two`, `OddPBarrier.n1_tensor_self_pos`,
      `OddPBarrier.barrier_BO1_wrong_parity_gives_trivial_odd`: a non-`p`-divisible wrong-parity
      block `J_k` in `Λ^a(J_d)` constructs a 2-block (even `a`) or 3-block (odd `a`) even-part
      partition with `1 ≤ n1 (extOdd _)`.

11. **Barrier B-A (Lie-algebra / primitive-Hopf filter) and verified Gysin offset arithmetic**
    (`papers/oddp-parity-note/oddp-parity-note.md` §7, `a392de0`;
    `results/half-spin-oddp-tx-referee.md` §5, `87c68b4`;
    `results/half-spin-oddp-lefschetz-note.md` §2, `55b3c39`;
    `results/proof-barrier-investigation.md` Row 5 verified in
    `results/proof-barrier-investigation-check.md` C10, uncommitted at `fbd0a2b`):
    * `OddPBarrier.graded_block_offset_parity`
    * `OddPBarrier.gysin_offset_arithmetic`
    * `OddPBarrier.barrier_BA_lie_fails_char3`: in characteristic `3`, on `Λ^3(K^6)`,
      `D = derivationExt 3 (shift K 6)` has `1 ≤ blockCount (1 + D) 7` and `¬ HasParity 3 (1 + D) 0`
      while `rankSeq (extMap 3 (jordanBlock K 6)) 7 ≥ 1 ≠ 0 = rankSeq (1 + D) 7`.

## Explicitly Excluded Claims

Rows 1, 3, 4, and 6 of `results/proof-barrier-investigation.md` (uncommitted at `fbd0a2b`) were
refuted or marked unsupported in `results/proof-barrier-investigation-check.md` (C1–C14,
uncommitted at `fbd0a2b`) and are intentionally excluded from this formalization.
-/
