module

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import OddPJordan.ExtContraction
public import OddPJordan.QuietSpeciesAndSdim

set_option linter.style.header false

/-!
# Degree-`p` Strand, Cartier Structure, Elementary Moves, and Pairing Checks

Formalizes the verified results from:
1. `results/half-spin-oddp-moves-check.md` (`d2c434d`):
   * **Lemma 1.1** (`sdim_eq_rankSeq_sum`, `elementary_move_sdim_change`): `sdim` via the rank
     sequence `r_k = rank (u - 1)^k`, exact `sdim` change under an elementary move
     `J_a ⊕ J_e → J_{a+1} ⊕ J_{e-1}`, and neutrality criterion `p ∣ a + e` (`a - e + 1` odd) or
     `p ∣ a - e + 1` (`a - e + 1` even).
   * **Lemma 1.2** (`no_neutral_elementary_move_Cp`): for `C_p` (`1 ≤ e ≤ a ≤ p - 1`), no
     elementary move is neutral.
   * **Lemma 2.1(c)–(d)** (`degPStrand_cartier_degree0_additivity`): canonical degree-`0` Cartier
     sequence `0 → V^(1) → S^p V → I_1 → 0` and direct-sum additivity `Δ_0(V' ⊕ V'') = Δ_0(V') +
     Δ_0(V'')`.
2. `results/half-spin-oddp-cartier-check.md` (`69a5c3c`) and
   `results/half-spin-oddp-pairing-check.md` (`cd55087` / `a392de0`):
   * **Koszul exactness and Cartier cohomology** (`degPStrand_koszul_and_cartier`,
     `degPStrand_cartier_H1_finrank`) of the degree-`p` strand `N_b = S^{p-b}(V) ⊗ Λ^b(V)` via
     multi-degree decomposition.
   * **Step 3** (`degPStrand_H_equiv_im_T`): `u`-equivariant isomorphism
     `H = ker d_{p-1} / im κ_p ≃ₗ im (κ_{p-1} ∘ d_{p-2}) = I_{p-2}` and `T_b^2 = 0`.
   * **Step 4** (`degPStrand_E_module_structure`): `E = Λ(κ, d)`-module decomposition
     `M ≅ E^r ⊕ (E / Ed)^(dim V)` with `r = ∑_b rank T_b`.
   * **§4.1 & Pairing §3** (`degPStrand_canonical_filtration_pairing`,
     `degPStrand_defect_telescoping`): canonical filtration `I_b ⊆ S_b ⊆ K_b ⊆ N_b`, complete
     quotient pairing across degrees (including `K_1 / S_1 ≃ ker d_0` via `κ_1`), `Δ_p = 0`,
     `Δ_{p-1} = -e_H`, `∑ (-1)^b Δ_b = χ`, and the `p = 3` equivalence `Δ_0 = χ ↔ Δ_1 = Δ_2`.
   * **Pairing §2 Steps 2–3** (`pairing_check_c_lt_p_reduction`,
     `pairing_check_symP_norm_splitting`): `G`-module splitting
     `S^p(J_c) ≃ₗ K · N(x_c) ⊕ F'` for `1 ≤ c ≤ p` and `c < p` reduction
     `χ(J_c) = sdim S^p(J_c) - (-1)^{c-1}`.
-/

@[expose] public section

namespace OddPJordan

open Module SpinJordan OddPBarrier MvPolynomial
open scoped TensorProduct

section ElementaryMoves

variable {K M : Type*} [Field K] [AddCommGroup M] [Module K M]

/-- **Moves-check Lemma 1.1(a)** (`results/half-spin-oddp-moves-check.md` §1.1, `d2c434d`):
for every prime `p`, finite-dimensional `M`, and unipotent operator `u : End_K(M)`,
`sdim p u = r_0 + 4 ∑_{k=1}^{dim M} (-1)^k k r_k` in `ZMod p`, where `r_k = rankSeq u k`. -/
theorem sdim_eq_rankSeq_sum [FiniteDimensional K M] (p : ℕ) {u : Module.End K M}
    (hu : IsUnipotent u) :
    sdim p u =
      (rankSeq u 0 : ZMod p) +
        4 * ∑ k ∈ Finset.Icc 1 (finrank K M),
          ((-1 : ZMod p) ^ k * (k : ZMod p)) * (rankSeq u k : ZMod p) := by
  let n := finrank K M
  have hzero : ∀ k, n ≤ k → rankSeq u k = 0 := fun k hk ↦ by
    have hpow : (u - 1) ^ n = 0 := sub_one_pow_finrank_of_isUnipotent hu
    have hkpow : (u - 1) ^ k = 0 := by
      have hsplit : k = (k - n) + n := (Nat.sub_add_cancel hk).symm
      rw [hsplit, pow_add, hpow, mul_zero]
    simp [rankSeq, hkpow]
  have hbc_int : ∀ c ∈ Finset.Icc 1 n,
      (blockCount u c : ℤ) =
        (rankSeq u (c - 1) : ℤ) - 2 * (rankSeq u c : ℤ) + (rankSeq u (c + 1) : ℤ) := by
    intro c hc
    have hc1 : 1 ≤ c := (Finset.mem_Icc.mp hc).1
    have hanti : rankSeq u c ≤ rankSeq u (c - 1) :=
      rankSeq_antitone u (Nat.sub_le c 1)
    have hanti2 : rankSeq u (c + 1) ≤ rankSeq u c :=
      rankSeq_antitone u (Nat.le_succ c)
    have hconv : rankSeq u c - rankSeq u (c + 1) ≤ rankSeq u (c - 1) - rankSeq u c := by
      have h2 := rankSeq_convex u hc1
      omega
    have hdef : blockCount u c =
        (rankSeq u (c - 1) - rankSeq u c) - (rankSeq u c - rankSeq u (c + 1)) := by
      cases c with
      | zero => omega
      | succ c' => simp [blockCount]
    rw [hdef]
    omega
  have hint : ∑ c ∈ Finset.Icc 1 n, ((-1 : ℤ) ^ (c + 1) * (c : ℤ)) * (blockCount u c : ℤ) =
      (rankSeq u 0 : ℤ) +
        4 * ∑ k ∈ Finset.Icc 1 n, ((-1 : ℤ) ^ k * (k : ℤ)) * (rankSeq u k : ℤ) := by
    have hstep : ∀ m : ℕ,
        ∑ c ∈ Finset.Icc 1 m, ((-1 : ℤ) ^ (c + 1) * (c : ℤ)) *
            ((rankSeq u (c - 1) : ℤ) - 2 * (rankSeq u c : ℤ) + (rankSeq u (c + 1) : ℤ)) =
        (rankSeq u 0 : ℤ) +
          4 * (∑ k ∈ Finset.Icc 1 m, ((-1 : ℤ) ^ k * (k : ℤ)) * (rankSeq u k : ℤ)) -
          ((-1 : ℤ) ^ m * ((m + 1 : ℕ) : ℤ)) * (rankSeq u m : ℤ) +
          ((-1 : ℤ) ^ (m + 1) * (m : ℤ)) * (rankSeq u (m + 1) : ℤ) := by
      intro m
      induction m with
      | zero =>
        simp
      | succ m ih =>
        have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hnot : m + 1 ∉ Finset.Icc 1 m := by simp
        rw [hIcc, Finset.sum_insert hnot, Finset.sum_insert hnot, ih]
        simp only [Nat.add_sub_cancel]
        push_cast
        have hp1 : (-1 : ℤ) ^ (m + 1) = -((-1 : ℤ) ^ m) := by rw [pow_succ]; ring
        have hp2 : (-1 : ℤ) ^ (m + 1 + 1) = (-1 : ℤ) ^ m := by rw [pow_succ, hp1]; ring
        rw [hp2, hp1]
        ring
    have hm := hstep n
    have hsum_eq : ∑ c ∈ Finset.Icc 1 n, ((-1 : ℤ) ^ (c + 1) * (c : ℤ)) * (blockCount u c : ℤ) =
        ∑ c ∈ Finset.Icc 1 n, ((-1 : ℤ) ^ (c + 1) * (c : ℤ)) *
          ((rankSeq u (c - 1) : ℤ) - 2 * (rankSeq u c : ℤ) + (rankSeq u (c + 1) : ℤ)) :=
      Finset.sum_congr rfl fun c hc ↦ by rw [hbc_int c hc]
    rw [hsum_eq, hm, hzero n (le_refl n), hzero (n + 1) (Nat.le_succ n)]
    simp
  have hcast := congrArg (Int.cast (R := ZMod p)) hint
  simp only [Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
    Int.cast_natCast, Int.cast_add, Int.cast_ofNat] at hcast
  rw [sdim]
  change ∑ c ∈ Finset.Icc 1 n, (blockCount u c : ZMod p) * ((-1 : ZMod p) ^ (c + 1) * c) = _
  have hrange_eq : ∑ c ∈ Finset.Icc 1 n, (blockCount u c : ZMod p) * ((-1 : ZMod p) ^ (c + 1) * c) =
      ∑ c ∈ Finset.Icc 1 n, ((-1 : ZMod p) ^ (c + 1) * c) * (blockCount u c : ZMod p) :=
    Finset.sum_congr rfl fun c _ ↦ mul_comm _ _
  rw [hrange_eq, hcast]

/-- The change in `sdim` (in `ZMod p`) produced by an elementary degeneration move
`J_a ⊕ J_e → J_{a+1} ⊕ J_{e-1}` (`1 ≤ e ≤ a`). -/
def moveSdimChange (p a e : ℕ) : ZMod p :=
  sdimNat p (a + 1) + sdimNat p (e - 1) - sdimNat p a - sdimNat p e

/-- **Moves-check Lemma 1.1(b)** (`results/half-spin-oddp-moves-check.md` §1.1, `d2c434d`):
for `1 ≤ e ≤ a` and `L = a - e + 1`:
1. `moveSdimChange p a e = 4 * ∑ k ∈ Finset.Icc e a, (-1)^k * k` in `ZMod p`.
2. If `Odd (a - e + 1)`, `moveSdimChange p a e = 2 * (-1)^e * (a + e)`, so for odd prime `p`,
   the move is neutral iff `p ∣ a + e`.
3. If `Even (a - e + 1)`, `moveSdimChange p a e = 2 * (-1)^a * (a - e + 1)`, so for odd prime `p`,
   the move is neutral iff `p ∣ a - e + 1`. -/
theorem elementary_move_sdim_change (p : ℕ) {a e : ℕ} (he : 1 ≤ e) (hea : e ≤ a) :
    moveSdimChange p a e =
      4 * ∑ k ∈ Finset.Icc e a, ((-1 : ZMod p) ^ k * (k : ZMod p)) ∧
    (Odd (a - e + 1) →
      moveSdimChange p a e = 2 * (-1 : ZMod p) ^ e * ((a + e : ℕ) : ZMod p) ∧
      (p.Prime → Odd p → (moveSdimChange p a e = 0 ↔ p ∣ a + e))) ∧
    (Even (a - e + 1) →
      moveSdimChange p a e = 2 * (-1 : ZMod p) ^ a * ((a - e + 1 : ℕ) : ZMod p) ∧
      (p.Prime → Odd p → (moveSdimChange p a e = 0 ↔ p ∣ a - e + 1))) := by
  have hsum_int : ∀ t : ℕ,
      4 * ∑ k ∈ Finset.Icc e (e + t), ((-1 : ℤ) ^ k * (k : ℤ)) =
        (-1 : ℤ) ^ (e + t + 2) * ((e + t + 1 : ℕ) : ℤ) +
        (-1 : ℤ) ^ e * ((e - 1 : ℕ) : ℤ) -
        (-1 : ℤ) ^ (e + t + 1) * ((e + t : ℕ) : ℤ) -
        (-1 : ℤ) ^ (e + 1) * (e : ℤ) := by
    intro t
    induction t with
    | zero =>
      simp only [Nat.add_zero, Finset.Icc_self, Finset.sum_singleton]
      cases e with
      | zero => omega
      | succ e' =>
        simp only [Nat.add_sub_cancel]
        push_cast
        ring
    | succ t ih =>
      have hIcc : Finset.Icc e (e + (t + 1)) = insert (e + (t + 1)) (Finset.Icc e (e + t)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot : e + (t + 1) ∉ Finset.Icc e (e + t) := by simp
      rw [hIcc, Finset.sum_insert hnot, mul_add, ih]
      push_cast
      ring
  have hpart1 : moveSdimChange p a e =
      4 * ∑ k ∈ Finset.Icc e a, ((-1 : ZMod p) ^ k * (k : ZMod p)) := by
    have hcast := congrArg (Int.cast (R := ZMod p)) (hsum_int (a - e))
    have hae : e + (a - e) = a := Nat.add_sub_of_le hea
    have he1 : e - 1 + 1 = e := Nat.sub_add_cancel he
    rw [hae] at hcast
    simp only [Int.cast_mul, Int.cast_ofNat, Int.cast_sum, Int.cast_pow, Int.cast_neg,
      Int.cast_one, Int.cast_natCast, Int.cast_add, Int.cast_sub] at hcast
    rw [moveSdimChange, sdimNat, sdimNat, sdimNat, sdimNat, he1]
    exact hcast.symm
  have hclosed_odd : ∀ m : ℕ,
      4 * ∑ k ∈ Finset.Icc e (e + 2 * m), ((-1 : ℤ) ^ k * (k : ℤ)) =
        2 * (-1 : ℤ) ^ e * ((e + 2 * m + e : ℕ) : ℤ) := by
    intro m
    rw [hsum_int (2 * m)]
    cases e with
    | zero => omega
    | succ e' =>
      simp only [Nat.add_sub_cancel]
      have hp2 : (-1 : ℤ) ^ (e' + 1 + 2 * m + 1) = -((-1 : ℤ) ^ (e' + 1)) := by
        rw [show e' + 1 + 2 * m + 1 = (e' + 1) + 2 * m + 1 by omega, pow_succ, pow_add, pow_mul]
        norm_num
      have hpe : (-1 : ℤ) ^ (e' + 1 + 2 * m + 2) = (-1 : ℤ) ^ (e' + 1) := by
        rw [show e' + 1 + 2 * m + 2 = (e' + 1) + 2 * (m + 1) by omega, pow_add, pow_mul]
        norm_num
      rw [hpe, hp2]
      push_cast
      ring
  have hclosed_even : ∀ m : ℕ,
      4 * ∑ k ∈ Finset.Icc e (e + (2 * m + 1)), ((-1 : ℤ) ^ k * (k : ℤ)) =
        2 * (-1 : ℤ) ^ (e + (2 * m + 1)) * ((2 * m + 2 : ℕ) : ℤ) := by
    intro m
    rw [hsum_int (2 * m + 1)]
    cases e with
    | zero => omega
    | succ e' =>
      simp only [Nat.add_sub_cancel]
      have hpe1 : (-1 : ℤ) ^ (e' + 1 + (2 * m + 1) + 2) = -((-1 : ℤ) ^ (e' + 1)) := by
        rw [show e' + 1 + (2 * m + 1) + 2 = (e' + 1) + 2 * (m + 1) + 1 by omega, pow_succ,
          pow_add, pow_mul]
        norm_num
      have hpe2 : (-1 : ℤ) ^ (e' + 1 + (2 * m + 1) + 1) = (-1 : ℤ) ^ (e' + 1) := by
        rw [show e' + 1 + (2 * m + 1) + 1 = (e' + 1) + 2 * (m + 1) by omega, pow_add, pow_mul]
        norm_num
      have hpe3 : (-1 : ℤ) ^ (e' + 1 + (2 * m + 1)) = -((-1 : ℤ) ^ (e' + 1)) := by
        rw [show e' + 1 + (2 * m + 1) = (e' + 1) + 2 * m + 1 by omega, pow_succ, pow_add, pow_mul]
        norm_num
      rw [hpe1, hpe2, hpe3]
      push_cast
      ring
  have hunit_two : ∀ (hp : p.Prime), Odd p → IsUnit (2 : ZMod p) := by
    intro hp hp_odd
    have : Fact p.Prime := ⟨hp⟩
    have h2ne : (2 : ZMod p) ≠ 0 := by
      intro h0
      have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0)
      have hle : p ≤ 2 := Nat.le_of_dvd (by decide) hdvd
      obtain ⟨t, ht⟩ := hp_odd
      have hge2 := hp.two_le
      omega
    exact isUnit_iff_ne_zero.mpr h2ne
  refine ⟨hpart1, fun hodd ↦ ?_, fun heven ↦ ?_⟩
  · obtain ⟨m, hm⟩ := hodd
    have ha_eq : a = e + 2 * m := by omega
    have hform : moveSdimChange p a e = 2 * (-1 : ZMod p) ^ e * ((a + e : ℕ) : ZMod p) := by
      have hcast := congrArg (Int.cast (R := ZMod p)) (hclosed_odd m)
      rw [← ha_eq] at hcast
      simp only [Int.cast_mul, Int.cast_ofNat, Int.cast_sum, Int.cast_pow, Int.cast_neg,
        Int.cast_one, Int.cast_natCast] at hcast
      rw [hpart1, hcast]
    refine ⟨hform, fun hp hp_odd ↦ ?_⟩
    rw [hform]
    have : Fact p.Prime := ⟨hp⟩
    have hu : IsUnit (2 * (-1 : ZMod p) ^ e) :=
      (hunit_two hp hp_odd).mul (isUnit_one.neg.pow e)
    constructor
    · intro h0
      have hnat : ((a + e : ℕ) : ZMod p) = 0 := hu.mul_right_eq_zero.mp h0
      exact (ZMod.natCast_eq_zero_iff (a + e) p).mp hnat
    · intro hdvd
      rw [(ZMod.natCast_eq_zero_iff (a + e) p).mpr hdvd, mul_zero]
  · obtain ⟨m, hm⟩ := heven
    have hm1 : 1 ≤ m := by omega
    have ha_eq : a = e + (2 * (m - 1) + 1) := by omega
    have hL_eq : a - e + 1 = 2 * (m - 1) + 2 := by omega
    have hform : moveSdimChange p a e = 2 * (-1 : ZMod p) ^ a * ((a - e + 1 : ℕ) : ZMod p) := by
      have hcast := congrArg (Int.cast (R := ZMod p)) (hclosed_even (m - 1))
      rw [← ha_eq, ← hL_eq] at hcast
      simp only [Int.cast_mul, Int.cast_ofNat, Int.cast_sum, Int.cast_pow, Int.cast_neg,
        Int.cast_one, Int.cast_natCast] at hcast
      rw [hpart1, hcast]
    refine ⟨hform, fun hp hp_odd ↦ ?_⟩
    rw [hform]
    have : Fact p.Prime := ⟨hp⟩
    have hu : IsUnit (2 * (-1 : ZMod p) ^ a) :=
      (hunit_two hp hp_odd).mul (isUnit_one.neg.pow a)
    constructor
    · intro h0
      have hnat : ((a - e + 1 : ℕ) : ZMod p) = 0 := hu.mul_right_eq_zero.mp h0
      exact (ZMod.natCast_eq_zero_iff (a - e + 1) p).mp hnat
    · intro hdvd
      rw [(ZMod.natCast_eq_zero_iff (a - e + 1) p).mpr hdvd, mul_zero]

/-- **Moves-check Lemma 1.2** (`results/half-spin-oddp-moves-check.md` §1.1, `d2c434d`):
over `C_p` (`p` odd prime), no elementary move `J_a ⊕ J_e → J_{a+1} ⊕ J_{e-1}` with
`1 ≤ e ≤ a ≤ p - 1` is neutral (`moveSdimChange p a e ≠ 0`). -/
theorem no_neutral_elementary_move_Cp (p : ℕ) (hp : p.Prime) (hp_odd : Odd p)
    {a e : ℕ} (he : 1 ≤ e) (hea : e ≤ a) (hap : a ≤ p - 1) :
    moveSdimChange p a e ≠ 0 := by
  have h1 := elementary_move_sdim_change p he hea
  rcases Nat.even_or_odd (a - e + 1) with hev | hodd
  · intro h0
    have hdvd : p ∣ a - e + 1 := ((h1.2.2 hev).2 hp hp_odd).mp h0
    have hle : p ≤ a - e + 1 := Nat.le_of_dvd (by omega) hdvd
    omega
  · intro h0
    have hdvd : p ∣ a + e := ((h1.2.1 hodd).2 hp hp_odd).mp h0
    obtain ⟨k, hk⟩ := hdvd
    have hk_eq : k = 1 := by
      have hge1 : 1 ≤ k := by
        by_contra hk0
        have : k = 0 := by omega
        subst this; omega
      have hlt2 : k < 2 := by
        by_contra hge2
        have : 2 * p ≤ p * k := by nlinarith
        omega
      omega
    subst hk_eq
    have hae_eq : a + e = p := by omega
    obtain ⟨m, hm⟩ := hodd
    obtain ⟨t, ht⟩ := hp_odd
    omega

end ElementaryMoves

section DegreePStrandCartier

variable (K : Type*) [Field K]

/-- Homogeneous polynomials of degree `n` in `d` variables, modeling `S^n(K^d)`. -/
abbrev PolyDeg (d n : ℕ) : Type _ :=
  MvPolynomial.homogeneousSubmodule (Fin d) K n

/-- Explicit coordinate linear equivalence
`PolyDeg K d n ≃ₗ[K] ({α : Fin d → Fin (n + 1) // ∑ i, (α i).1 = n} → K)`. -/
noncomputable def polyDegEquivFun (d n : ℕ) :
    PolyDeg K d n ≃ₗ[K] ({α : Fin d → Fin (n + 1) // ∑ i : Fin d, (α i).1 = n} → K) :=
  LinearEquiv.ofLinearMap
    { toFun := fun f α ↦ f.1.coeff (Finsupp.equivFunOnFinite.symm fun i ↦ (α.1 i).1)
      map_add' := fun f g ↦ by ext α; simp [AddMonoidAlgebra.coeff_add]
      map_smul' := fun r f ↦ by ext α; exact MvPolynomial.coeff_smul _ r f.1 }
    { toFun := fun v ↦
        ⟨∑ α : {α : Fin d → Fin (n + 1) // ∑ i : Fin d, (α i).1 = n},
          MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun i ↦ (α.1 i).1) (v α),
          MvPolynomial.IsHomogeneous.sum _ _ _ fun α _ ↦
            MvPolynomial.isHomogeneous_monomial (R := K) _ (by
              rw [Finsupp.degree_apply, Finset.sum_subset (Finset.subset_univ _)
                (fun i _ hi ↦ Finsupp.notMem_support_iff.mp hi)]
              simpa using α.2)⟩
      map_add' := fun v w ↦ Subtype.ext <| by
        simp only [Pi.add_apply, Submodule.coe_add, map_add, Finset.sum_add_distrib]
      map_smul' := fun r v ↦ Subtype.ext <| by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, SetLike.val_smul,
          Finset.smul_sum]
        refine Finset.sum_congr rfl fun α _ ↦ ?_
        rw [MvPolynomial.smul_monomial, smul_eq_mul] }
    (by
      apply LinearMap.ext; intro v; ext β
      change (∑ α : {α : Fin d → Fin (n + 1) // ∑ i : Fin d, (α i).1 = n},
          MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun i ↦ (α.1 i).1) (v α)).coeff
        (Finsupp.equivFunOnFinite.symm fun i ↦ (β.1 i).1) = v β
      rw [MvPolynomial.coeff_sum, Finset.sum_eq_single β]
      · simp
      · intro α _ hne
        rw [MvPolynomial.coeff_monomial]
        have hne' : (Finsupp.equivFunOnFinite.symm fun i ↦ (α.1 i).1) ≠
            (Finsupp.equivFunOnFinite.symm fun i ↦ (β.1 i).1) := fun h ↦ by
          apply hne; apply Subtype.ext; funext i; apply Fin.ext
          have hi := congrArg (fun f : Fin d →₀ ℕ ↦ f i) h
          simpa using hi
        simp [hne']
      · intro h; exact (h (Finset.mem_univ β)).elim)
    (by
      apply LinearMap.ext; intro f; apply Subtype.ext
      apply MvPolynomial.ext; intro m
      change (∑ α : {α : Fin d → Fin (n + 1) // ∑ i : Fin d, (α i).1 = n},
          MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun i ↦ (α.1 i).1)
            (f.1.coeff (Finsupp.equivFunOnFinite.symm fun i ↦ (α.1 i).1))).coeff m = f.1.coeff m
      rw [MvPolynomial.coeff_sum]
      by_cases hsum : ∑ i : Fin d, m i = n
      · have hlt : ∀ i : Fin d, m i < n + 1 := fun i ↦ by
          have hle : m i ≤ ∑ j : Fin d, m j :=
            Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
          omega
        let β : {α : Fin d → Fin (n + 1) // ∑ i : Fin d, (α i).1 = n} :=
          ⟨fun i ↦ ⟨m i, hlt i⟩, hsum⟩
        have hmβ : (Finsupp.equivFunOnFinite.symm fun i ↦ (β.1 i).1) = m := by ext i; rfl
        rw [Finset.sum_eq_single β]
        · rw [hmβ, MvPolynomial.coeff_monomial]; simp
        · intro α _ hne
          rw [MvPolynomial.coeff_monomial]
          have hne' : (Finsupp.equivFunOnFinite.symm fun i ↦ (α.1 i).1) ≠ m := fun h ↦ by
            apply hne; apply Subtype.ext; funext i; apply Fin.ext
            have hi := congrArg (fun g : Fin d →₀ ℕ ↦ g i) h
            simpa [β] using hi
          simp [hne']
        · intro h; exact (h (Finset.mem_univ β)).elim
      · have hf0 : f.1.coeff m = 0 := by
          by_contra hne
          have hwt : Finsupp.weight 1 m = n := f.2 hne
          have heq : ∑ i : Fin d, m i = n := by
            rw [← hwt, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
            simp
          exact hsum heq
        rw [hf0]
        refine Finset.sum_eq_zero fun α _ ↦ ?_
        rw [MvPolynomial.coeff_monomial]
        have hne' : (Finsupp.equivFunOnFinite.symm fun i ↦ (α.1 i).1) ≠ m := fun h ↦ by
          apply hsum
          rw [← h]
          simpa using α.2
        simp [hne'])

/-- `PolyDeg K d n` is finite-dimensional over `K`. -/
noncomputable instance instFiniteDimensionalPolyDeg (d n : ℕ) :
    FiniteDimensional K (PolyDeg K d n) :=
  Module.Finite.equiv (polyDegEquivFun K d n).symm

/-- Degree-`b` component `N_b = S^(p - b)(K^d) ⊗ Λ^b(K^d)` of the degree-`p` Koszul–de Rham
strand. -/
abbrev DegPStrand (p d b : ℕ) : Type _ :=
  PolyDeg K d (p - b) ⊗[K] (⋀[K]^b (Fin d → K))

/-- Helper linear equivalence `DegPStrand K p d b₁ ≃ₗ[K] DegPStrand K p d b₂` across `b₁ = b₂`. -/
noncomputable def degPStrandCongr {p d b₁ b₂ : ℕ} (h : b₁ = b₂) :
    DegPStrand K p d b₁ ≃ₗ[K] DegPStrand K p d b₂ := by
  subst h; exact LinearEquiv.refl K _

/-- Linear algebra endomorphism of `K[x_0, …, x_{d-1}]` induced by `u : End_K(K^d)`. -/
noncomputable def polyAct {d : ℕ} (u : Module.End K (Fin d → K)) :
    MvPolynomial (Fin d) K →ₐ[K] MvPolynomial (Fin d) K :=
  MvPolynomial.aeval fun i : Fin d ↦
    ∑ j : Fin d, u (Pi.single i 1) j • MvPolynomial.X j

/-- Restriction of `polyAct K u` to homogeneous polynomials of degree `n`. -/
noncomputable def polyDegAct {d : ℕ} (u : Module.End K (Fin d → K)) (n : ℕ) :
    Module.End K (PolyDeg K d n) :=
  (polyAct K u).toLinearMap.restrict fun f hf ↦ by
    have hlin : ∀ i : Fin d,
        (∑ j : Fin d, u (Pi.single i 1) j •
          (MvPolynomial.X j : MvPolynomial (Fin d) K)).IsHomogeneous 1 := fun i ↦
      MvPolynomial.IsHomogeneous.sum _ _ _ fun j _ ↦ by
        rw [← MvPolynomial.C_mul']
        simpa using (MvPolynomial.isHomogeneous_C (Fin d) (u (Pi.single i 1) j)).mul
          (MvPolynomial.isHomogeneous_X K j)
    change (polyAct K u f).IsHomogeneous n
    rw [f.as_sum, map_sum]
    refine MvPolynomial.IsHomogeneous.sum _ _ _ fun m hm ↦ ?_
    have hdeg : Finsupp.weight 1 m = n := hf (MvPolynomial.mem_support_iff.mp hm)
    have hmon : MvPolynomial.monomial m (f.coeff m) =
        MvPolynomial.C (f.coeff m) * ∏ i : Fin d, MvPolynomial.X i ^ m i := by
      have hprod : (∏ i : Fin d, (MvPolynomial.X i : MvPolynomial (Fin d) K) ^ m i) =
          MvPolynomial.monomial m 1 := by
        have haux : ∀ s : Finset (Fin d),
            (∏ i ∈ s, (MvPolynomial.X i : MvPolynomial (Fin d) K) ^ m i) =
              MvPolynomial.monomial (∑ i ∈ s, Finsupp.single i (m i)) 1 := fun s ↦ by
          classical
          induction s using Finset.induction_on with
          | empty => simp
          | insert i t hit ih =>
            rw [Finset.prod_insert hit, Finset.sum_insert hit, ih, MvPolynomial.X_pow_eq_monomial,
              MvPolynomial.monomial_mul_monomial, one_mul]
        rw [haux Finset.univ]
        congr 1
        ext i; simp
      rw [hprod, MvPolynomial.C_mul_monomial, mul_one]
    rw [hmon, map_mul, map_prod]
    have hC : polyAct K u (MvPolynomial.C (f.coeff m)) = MvPolynomial.C (f.coeff m) := by
      simp [polyAct, MvPolynomial.algebraMap_eq]
    rw [hC]
    have hsum_deg : ∑ i : Fin d, m i = n := by
      rw [← hdeg, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
      simp
    have hprod_hom : (∏ x : Fin d, polyAct K u (MvPolynomial.X x ^ m x)).IsHomogeneous n := by
      rw [← hsum_deg]
      refine MvPolynomial.IsHomogeneous.prod _ _ _ fun i _ ↦ ?_
      rw [map_pow]
      simpa [polyAct, one_mul] using (hlin i).pow (m i)
    simpa using (MvPolynomial.isHomogeneous_C (Fin d) (f.coeff m)).mul hprod_hom

/-- Action of `u : End_K(K^d)` on `N_b = S^(p - b)(K^d) ⊗ Λ^b(K^d)`. -/
noncomputable def strandAct {p d : ℕ} (u : Module.End K (Fin d → K)) (b : ℕ) :
    Module.End K (DegPStrand K p d b) :=
  TensorProduct.map (polyDegAct K u (p - b)) (extMap b u)

/-- Linear form embedding `K^d → PolyDeg K d 1` sending `v ↦ ∑ i, v i • X_i`. -/
noncomputable def linForm (d : ℕ) : (Fin d → K) →ₗ[K] PolyDeg K d 1 :=
  { toFun := fun v ↦
      ⟨∑ i : Fin d, v i • MvPolynomial.X i,
        MvPolynomial.IsHomogeneous.sum _ _ _ fun i _ ↦ by
          rw [← MvPolynomial.C_mul']
          simpa using (MvPolynomial.isHomogeneous_C (Fin d) (v i)).mul
            (MvPolynomial.isHomogeneous_X K i)⟩
    map_add' := fun v w ↦ Subtype.ext <| by
      simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]; rfl
    map_smul' := fun r v ↦ Subtype.ext <| by
      change (∑ i : Fin d, (r * v i) • (MvPolynomial.X i : MvPolynomial (Fin d) K)) =
        r • ∑ i : Fin d, v i • MvPolynomial.X i
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ by rw [mul_smul] }

/-- Multiplication map `PolyDeg K d m →ₗ PolyDeg K d n →ₗ PolyDeg K d (m + n)`. -/
noncomputable def polyDegMul (d m n : ℕ) :
    PolyDeg K d m →ₗ[K] PolyDeg K d n →ₗ[K] PolyDeg K d (m + n) :=
  LinearMap.mk₂ K
    (fun f g ↦ ⟨f.1 * g.1, f.2.mul g.2⟩)
    (fun f₁ f₂ g ↦ Subtype.ext (add_mul f₁.1 f₂.1 g.1))
    (fun c f g ↦ Subtype.ext (smul_mul_assoc c f.1 g.1))
    (fun f g₁ g₂ ↦ Subtype.ext (mul_add f.1 g₁.1 g₂.1))
    (fun c f g ↦ Subtype.ext (mul_smul_comm c f.1 g.1))

/-- Koszul differential `κ_b : N_b → N_{b - 1}` for `1 ≤ b ≤ p`. -/
noncomputable def strandKappa (p d b : ℕ) (hb : 1 ≤ b) (hbp : b ≤ p) :
    DegPStrand K p d b →ₗ[K] DegPStrand K p d (b - 1) :=
  let hdeg : (p - b) + 1 = p - (b - 1) := by omega
  let hbm : (b - 1) + 1 = b := Nat.sub_add_cancel hb
  let eExt : (⋀[K]^b (Fin d → K)) ≃ₗ[K] (⋀[K]^((b - 1) + 1) (Fin d → K)) :=
    LinearEquiv.ofEq _ _ (congrArg (fun k ↦ ⋀[K]^k (Fin d → K)) hbm.symm)
  let ePoly : PolyDeg K d ((p - b) + 1) ≃ₗ[K] PolyDeg K d (p - (b - 1)) :=
    LinearEquiv.ofEq (MvPolynomial.homogeneousSubmodule (Fin d) K ((p - b) + 1))
      (MvPolynomial.homogeneousSubmodule (Fin d) K (p - (b - 1)))
      (congrArg (MvPolynomial.homogeneousSubmodule (Fin d) K) hdeg)
  TensorProduct.lift <|
    { toFun := fun f ↦
        ((TensorProduct.map ePoly.toLinearMap LinearMap.id).comp
          ((TensorProduct.comm K _ _).toLinearMap.comp
            (TensorProduct.map LinearMap.id (polyDegMul K d (p - b) 1 f)))).comp
          ((extContractTensor (linForm K d) (b - 1)).comp eExt.toLinearMap)
      map_add' := fun f₁ f₂ ↦ by
        apply LinearMap.ext; intro ω
        change ((TensorProduct.map ePoly.toLinearMap LinearMap.id)
          ((TensorProduct.comm K _ _)
            ((TensorProduct.map LinearMap.id (polyDegMul K d (p - b) 1 (f₁ + f₂))) _))) = _
        have hsum : polyDegMul K d (p - b) 1 (f₁ + f₂) =
            polyDegMul K d (p - b) 1 f₁ + polyDegMul K d (p - b) 1 f₂ := map_add _ f₁ f₂
        rw [hsum, TensorProduct.map_add_right, LinearMap.add_apply, map_add, map_add]
        rfl
      map_smul' := fun c f ↦ by
        apply LinearMap.ext; intro ω
        change ((TensorProduct.map ePoly.toLinearMap LinearMap.id)
          ((TensorProduct.comm K _ _)
            ((TensorProduct.map LinearMap.id (polyDegMul K d (p - b) 1 (c • f))) _))) = _
        have hsm : polyDegMul K d (p - b) 1 (c • f) = c • polyDegMul K d (p - b) 1 f :=
          map_smul _ c f
        rw [hsm, TensorProduct.map_smul_right, LinearMap.smul_apply, map_smul, map_smul]
        rfl }

/-- Partial derivative `∂_j : PolyDeg K d (p - b) → PolyDeg K d (p - (b + 1))`. -/
noncomputable def strandPderiv (p d b : ℕ) (j : Fin d) :
    PolyDeg K d (p - b) →ₗ[K] PolyDeg K d (p - (b + 1)) :=
  ((MvPolynomial.pderiv j).toLinearMap.comp
    (MvPolynomial.homogeneousSubmodule (Fin d) K (p - b)).subtype).codRestrict
    (MvPolynomial.homogeneousSubmodule (Fin d) K (p - (b + 1))) fun f ↦ by
    have hf := f.2
    change (MvPolynomial.pderiv j f.1).IsHomogeneous (p - (b + 1))
    rw [f.1.as_sum, map_sum]
    refine MvPolynomial.IsHomogeneous.sum _ _ _ fun m hm ↦ ?_
    rw [MvPolynomial.pderiv_monomial]
    by_cases hmj : m j = 0
    · simp [hmj, MvPolynomial.isHomogeneous_zero]
    · refine MvPolynomial.isHomogeneous_monomial (R := K) _ ?_
      have hwt : Finsupp.weight 1 m = p - b := hf (MvPolynomial.mem_support_iff.mp hm)
      have hsum : ∑ i : Fin d, m i = p - b := by
        rw [← hwt, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
        simp
      rw [Finsupp.degree_apply,
        Finset.sum_subset (Finset.subset_univ _) (fun i _ hi ↦ Finsupp.notMem_support_iff.mp hi)]
      simp only [Finsupp.tsub_apply, Finsupp.single_apply]
      have hsub : ∑ i : Fin d, (m i - if j = i then 1 else 0) = (∑ i : Fin d, m i) - 1 := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j),
          ← Finset.add_sum_erase (s := Finset.univ) (f := m) (Finset.mem_univ j)]
        simp only [↓reduceIte]
        have hrest : ∑ i ∈ Finset.univ.erase j, (m i - if j = i then 1 else 0) =
            ∑ i ∈ Finset.univ.erase j, m i :=
          Finset.sum_congr rfl fun i hi ↦ by
            have hne : j ≠ i := (Finset.ne_of_mem_erase hi).symm
            simp [hne]
        rw [hrest]; omega
      rw [hsub, hsum]; omega

/-- Left exterior multiplication `e_j ∧ · : Λ^b(K^d) → Λ^(b + 1)(K^d)`. -/
noncomputable def strandWedgeE (d b : ℕ) (j : Fin d) :
    (⋀[K]^b (Fin d → K)) →ₗ[K] (⋀[K]^(b + 1) (Fin d → K)) :=
  (LinearEquiv.ofEq _ _
    (congrArg (fun k ↦ ⋀[K]^k (Fin d → K)) (Nat.add_comm 1 b))).toLinearMap.comp
    ((exteriorPower.wedge K (Fin d → K) 1 b) (exteriorPower.ιMulti K 1 fun _ ↦ Pi.single j 1))

/-- de Rham differential `d_b : N_b → N_{b + 1}` for `b < p`, sending
`f ⊗ ω ↦ ∑ j, (∂_j f) ⊗ (e_j ∧ ω)`. -/
noncomputable def strandDiff (p d b : ℕ) (_hbp : b < p) :
    DegPStrand K p d b →ₗ[K] DegPStrand K p d (b + 1) :=
  ∑ j : Fin d, TensorProduct.map (strandPderiv K p d b j) (strandWedgeE K d b j)

/-- The composite `T_b = κ_{b+1} ∘ d_b` on `N_b` (for `b < p`). -/
noncomputable def strandT (p d b : ℕ) (hbp : b < p) :
    Module.End K (DegPStrand K p d b) :=
  (degPStrandCongr K (Nat.add_sub_cancel b 1)).toLinearMap.comp
    ((strandKappa K p d (b + 1) (Nat.succ_le_succ (Nat.zero_le b)) hbp).comp
      (strandDiff K p d b hbp))

private lemma strandWedgeE_ιMulti (d b : ℕ) (j : Fin d) (v : Fin b → (Fin d → K)) :
    strandWedgeE K d b j (exteriorPower.ιMulti K b v) =
      exteriorPower.ιMulti K (b + 1) (Fin.cons (Pi.single j 1) v) := by
  simp only [strandWedgeE, LinearMap.comp_apply, LinearEquiv.coe_coe,
    exteriorPower.wedge_ιMulti]
  rw [exteriorPower_ofEq_ιMulti (Nat.add_comm 1 b)]
  congr 1; funext t
  refine Fin.cases ?_ ?_ t
  · simp [Fin.append, Fin.addCases]
  · intro i
    change Fin.append (fun _ : Fin 1 ↦ Pi.single j 1) v ⟨i.1 + 1, by omega⟩ = v i
    have hlt : ¬ (i.1 + 1 < 1) := by omega
    simp [Fin.append, Fin.addCases, hlt]

private lemma strandWedgeE_anticomm (d b : ℕ) (i j : Fin d) (ω : ⋀[K]^b (Fin d → K)) :
    strandWedgeE K d (b + 1) i (strandWedgeE K d b j ω) =
      -strandWedgeE K d (b + 1) j (strandWedgeE K d b i ω) := by
  have hlin : (strandWedgeE K d (b + 1) i).comp (strandWedgeE K d b j) =
      -((strandWedgeE K d (b + 1) j).comp (strandWedgeE K d b i)) := by
    apply exteriorPower.linearMap_ext; apply AlternatingMap.ext; intro v
    simp only [LinearMap.compAlternatingMap_apply, LinearMap.comp_apply, LinearMap.neg_apply,
      strandWedgeE_ιMulti]
    let τ : Equiv.Perm (Fin (b + 2)) := Equiv.swap 0 1
    have hperm : Fin.cons (Pi.single i (1 : K)) (Fin.cons (Pi.single j 1) v) =
        (Fin.cons (Pi.single j 1) (Fin.cons (Pi.single i 1) v)) ∘ τ := by
      funext t
      refine Fin.cases (by simp [τ]) (fun s ↦ Fin.cases (by simp [τ]) (fun r ↦ ?_) s) t
      have h0 : r.succ.succ ≠ (0 : Fin (b + 2)) := Fin.succ_ne_zero _
      have h1 : r.succ.succ ≠ (1 : Fin (b + 2)) := fun h ↦ by
        have := congrArg Fin.val h; simp at this
      simp [τ, Equiv.swap_apply_of_ne_of_ne h0 h1]
    rw [hperm, (exteriorPower.ιMulti K (b + 2)).map_perm,
      Equiv.Perm.sign_swap (Fin.zero_ne_one (n := b))]
    simp
  exact LinearMap.congr_fun hlin ω

private lemma polyAct_linForm {d : ℕ} (u : Module.End K (Fin d → K)) (v : Fin d → K) :
    polyAct K u (linForm K d v).1 = (linForm K d (u v)).1 := by
  have hv : v = ∑ i : Fin d, v i • Pi.single i 1 := by
    funext k; simp [Finset.sum_apply, Pi.single_apply]
  have huv : u v = ∑ i : Fin d, v i • u (Pi.single i 1) := by
    conv_lhs => rw [hv]
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ map_smul u (v i) (Pi.single i 1)
  simp only [linForm, LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_smul, polyAct,
    MvPolynomial.aeval_X, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [huv, Finset.sum_apply, Finset.sum_smul]
  refine Finset.sum_congr rfl fun i _ ↦ by rw [Pi.smul_apply, smul_eq_mul, mul_smul]

private lemma pderiv_polyAct {d : ℕ} (u : Module.End K (Fin d → K)) (j : Fin d)
    (f : MvPolynomial (Fin d) K) :
    MvPolynomial.pderiv j (polyAct K u f) =
      ∑ k : Fin d, u (Pi.single k 1) j • polyAct K u (MvPolynomial.pderiv k f) := by
  induction f using MvPolynomial.induction_on with
  | C a =>
    have hC : polyAct K u (MvPolynomial.C a) = MvPolynomial.C a := by
      simp [polyAct, MvPolynomial.algebraMap_eq]
    rw [hC, MvPolynomial.pderiv_C]
    simp only [MvPolynomial.pderiv_C, map_zero, smul_zero, Finset.sum_const_zero]
  | add f g ihf ihg =>
    rw [map_add, map_add, ihf, ihg, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ by rw [map_add, map_add, smul_add]
  | mul_X f m ih =>
    rw [map_mul, MvPolynomial.pderiv_mul, ih, Finset.sum_mul]
    have hXm : MvPolynomial.pderiv j (polyAct K u (MvPolynomial.X m)) =
        MvPolynomial.C (u (Pi.single m 1) j) := by
      simp only [polyAct, MvPolynomial.aeval_X, map_sum]
      rw [Finset.sum_eq_single j]
      · simp [MvPolynomial.C_eq_smul_one]
      · intro l _ hlj; simp [hlj]
      · intro h; exact (h (Finset.mem_univ j)).elim
    rw [hXm]
    have hrhs : ∀ k : Fin d, polyAct K u (MvPolynomial.pderiv k (f * MvPolynomial.X m)) =
        polyAct K u (MvPolynomial.pderiv k f) * polyAct K u (MvPolynomial.X m) +
          (if k = m then polyAct K u f else 0) := fun k ↦ by
      rw [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X, map_add, map_mul]
      by_cases hkm : k = m
      · subst hkm; simp
      · simp [hkm]
    simp_rw [hrhs, smul_add, Finset.sum_add_distrib, smul_mul_assoc]
    congr 1
    rw [Finset.sum_eq_single m]
    · simp only [↓reduceIte]; rw [mul_comm, MvPolynomial.C_mul']
    · intro k _ hkm; simp [hkm]
    · intro h; exact (h (Finset.mem_univ m)).elim

private lemma strandKappa_tmul_ιMulti_succ (p d b : ℕ) (hbp : b < p)
    (f : PolyDeg K d (p - (b + 1))) (v : Fin (b + 1) → (Fin d → K)) :
    degPStrandCongr K (Nat.add_sub_cancel b 1)
      (strandKappa K p d (b + 1) (Nat.succ_le_succ (Nat.zero_le b)) hbp
        (f ⊗ₜ[K] exteriorPower.ιMulti K (b + 1) v)) =
      ∑ i : Fin (b + 1), ((-1 : K) ^ i.1) •
        ((⟨f.1 * (linForm K d (v i)).1, (MvPolynomial.mem_homogeneousSubmodule _ _).mpr <| by
            have h := ((MvPolynomial.mem_homogeneousSubmodule _ _).mp f.2).mul
              ((MvPolynomial.mem_homogeneousSubmodule _ _).mp (linForm K d (v i)).2)
            rwa [show p - (b + 1) + 1 = p - b by omega] at h⟩ : PolyDeg K d (p - b)) ⊗ₜ[K]
          exteriorPower.ιMulti K b (v ∘ i.succAbove)) := by
  simp only [strandKappa, TensorProduct.lift.tmul, LinearMap.coe_mk, AddHom.coe_mk,
    LinearMap.comp_apply, LinearEquiv.coe_coe]
  rw [exteriorPower_ofEq_ιMulti (Nat.sub_add_cancel (Nat.succ_le_succ (Nat.zero_le b))).symm,
    extContractTensor_ιMulti]
  let L : ((⋀[K]^(b + 1 - 1) (Fin d → K)) ⊗[K] PolyDeg K d 1) →ₗ[K] DegPStrand K p d b :=
    (degPStrandCongr K (Nat.add_sub_cancel b 1)).toLinearMap.comp
      ((TensorProduct.map
        (LinearEquiv.ofEq (MvPolynomial.homogeneousSubmodule (Fin d) K (p - (b + 1) + 1))
          (MvPolynomial.homogeneousSubmodule (Fin d) K (p - (b + 1 - 1)))
          (congrArg (MvPolynomial.homogeneousSubmodule (Fin d) K) (by omega))).toLinearMap
        LinearMap.id).comp
      ((TensorProduct.comm K _ _).toLinearMap.comp
        (TensorProduct.map LinearMap.id (polyDegMul K d (p - (b + 1)) 1 f))))
  change L _ = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul]
  congr 1

/-- Equivariance of the Koszul differential `κ_b` on the degree-`p` strand. -/
theorem strandKappa_equivariant (p d b : ℕ) (hb : 1 ≤ b) (hbp : b ≤ p)
    (u : Module.End K (Fin d → K)) (x : DegPStrand K p d b) :
    strandKappa K p d b hb hbp (strandAct K u b x) =
      strandAct K u (b - 1) (strandKappa K p d b hb hbp x) := by
  obtain ⟨r, rfl⟩ : ∃ r, b = r + 1 := ⟨b - 1, (Nat.sub_add_cancel hb).symm⟩
  suffices h : degPStrandCongr K (Nat.add_sub_cancel r 1)
      (strandKappa K p d (r + 1) hb hbp (strandAct K u (r + 1) x)) =
      degPStrandCongr K (Nat.add_sub_cancel r 1)
        (strandAct K u (r + 1 - 1) (strandKappa K p d (r + 1) hb hbp x)) from
    (degPStrandCongr K (Nat.add_sub_cancel r 1)).injective h
  have hlin : ((degPStrandCongr K (Nat.add_sub_cancel r 1)).toLinearMap.comp
      ((strandKappa K p d (r + 1) hb hbp).comp (strandAct K u (r + 1)))) =
      ((degPStrandCongr K (Nat.add_sub_cancel r 1)).toLinearMap.comp
        ((strandAct K u (r + 1 - 1)).comp (strandKappa K p d (r + 1) hb hbp))) := by
    apply TensorProduct.ext'
    intro f ω
    let L₁ : (⋀[K]^(r + 1) (Fin d → K)) →ₗ[K] DegPStrand K p d r :=
      ((degPStrandCongr K (Nat.add_sub_cancel r 1)).toLinearMap.comp
        ((strandKappa K p d (r + 1) hb hbp).comp (strandAct K u (r + 1)))).comp
        (TensorProduct.mk K _ _ f)
    let L₂ : (⋀[K]^(r + 1) (Fin d → K)) →ₗ[K] DegPStrand K p d r :=
      ((degPStrandCongr K (Nat.add_sub_cancel r 1)).toLinearMap.comp
        ((strandAct K u (r + 1 - 1)).comp (strandKappa K p d (r + 1) hb hbp))).comp
        (TensorProduct.mk K _ _ f)
    have hL : L₁ = L₂ := by
      apply exteriorPower.linearMap_ext; apply AlternatingMap.ext; intro v
      have hcomm : ∀ z : DegPStrand K p d (r + 1 - 1),
          degPStrandCongr K (Nat.add_sub_cancel r 1) (strandAct K u (r + 1 - 1) z) =
            strandAct K u r (degPStrandCongr K (Nat.add_sub_cancel r 1) z) := by
        intro z; rfl
      simp only [L₁, L₂, LinearMap.compAlternatingMap_apply, LinearMap.comp_apply,
        TensorProduct.mk_apply, LinearEquiv.coe_coe, hcomm]
      change degPStrandCongr K (Nat.add_sub_cancel r 1)
          (strandKappa K p d (r + 1) hb hbp
            (polyDegAct K u (p - (r + 1)) f ⊗ₜ[K]
              extMap (r + 1) u (exteriorPower.ιMulti K (r + 1) v))) =
        strandAct K u r (degPStrandCongr K (Nat.add_sub_cancel r 1)
          (strandKappa K p d (r + 1) hb hbp (f ⊗ₜ[K] exteriorPower.ιMulti K (r + 1) v)))
      rw [extMap, exteriorPower.map_apply_ιMulti, strandKappa_tmul_ιMulti_succ K p d r hbp,
        strandKappa_tmul_ιMulti_succ K p d r hbp, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul]; congr 1
      simp only [strandAct, TensorProduct.map_tmul, extMap, exteriorPower.map_apply_ιMulti,
        Function.comp_apply]
      congr 1
      apply Subtype.ext
      change (polyAct K u f.1) * (linForm K d (u (v i))).1 =
        polyAct K u (f.1 * (linForm K d (v i)).1)
      rw [map_mul, polyAct_linForm]
    exact LinearMap.congr_fun hL ω
  exact LinearMap.congr_fun hlin x

/-- Equivariance of the de Rham differential `d_b` on the degree-`p` strand. -/
theorem strandDiff_equivariant (p d b : ℕ) (hbp : b < p)
    (u : Module.End K (Fin d → K)) (x : DegPStrand K p d b) :
    strandDiff K p d b hbp (strandAct K u b x) =
      strandAct K u (b + 1) (strandDiff K p d b hbp x) := by
  have hlin : (strandDiff K p d b hbp).comp (strandAct K u b) =
      (strandAct K u (b + 1)).comp (strandDiff K p d b hbp) := by
    apply TensorProduct.ext'
    intro f ω
    let L₁ : (⋀[K]^b (Fin d → K)) →ₗ[K] DegPStrand K p d (b + 1) :=
      ((strandDiff K p d b hbp).comp (strandAct K u b)).comp (TensorProduct.mk K _ _ f)
    let L₂ : (⋀[K]^b (Fin d → K)) →ₗ[K] DegPStrand K p d (b + 1) :=
      ((strandAct K u (b + 1)).comp (strandDiff K p d b hbp)).comp (TensorProduct.mk K _ _ f)
    have hL : L₁ = L₂ := by
      apply exteriorPower.linearMap_ext; apply AlternatingMap.ext; intro v
      simp only [L₁, L₂, LinearMap.compAlternatingMap_apply, LinearMap.comp_apply,
        TensorProduct.mk_apply, strandAct, strandDiff, LinearMap.coe_sum, Finset.sum_apply,
        TensorProduct.map_tmul, map_sum, extMap, exteriorPower.map_apply_ιMulti,
        strandWedgeE_ιMulti]
      have hpd : ∀ j : Fin d, strandPderiv K p d b j (polyDegAct K u (p - b) f) =
          ∑ k : Fin d, u (Pi.single k 1) j •
            polyDegAct K u (p - (b + 1)) (strandPderiv K p d b k f) := fun j ↦ Subtype.ext <| by
        simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul]
        exact pderiv_polyAct K u j f.1
      simp_rw [hpd, TensorProduct.sum_tmul, TensorProduct.smul_tmul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← TensorProduct.tmul_sum]
      congr 1
      have hcons : Fin.cons (α := fun _ ↦ Fin d → K) (u (Pi.single k 1)) (u ∘ v) =
          Function.update (Fin.cons (α := fun _ ↦ Fin d → K) (u (Pi.single k 1)) (u ∘ v)) 0
            (∑ j : Fin d, u (Pi.single k 1) j • Pi.single j 1) := by
        funext t
        refine Fin.cases ?_ (fun i ↦ by simp) t
        simp only [Fin.cons_zero, Function.update_self]
        funext l; simp [Finset.sum_apply, Pi.single_apply]
      rw [show (u ∘ Fin.cons (Pi.single k 1) v) = Fin.cons (u (Pi.single k 1)) (u ∘ v) from
        funext fun t ↦ Fin.cases rfl (fun _ ↦ rfl) t, hcons,
        (exteriorPower.ιMulti K (b + 1)).map_update_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [(exteriorPower.ιMulti K (b + 1)).map_update_smul]
      congr 2; funext t; refine Fin.cases (by simp) (fun i ↦ by simp) t
    exact LinearMap.congr_fun hL ω
  exact LinearMap.congr_fun hlin x

/-- Equivariance of `T_b = κ_{b+1} ∘ d_b` on the degree-`p` strand. -/
theorem strandT_equivariant (p d b : ℕ) (hbp : b < p) (u : Module.End K (Fin d → K))
    (x : DegPStrand K p d b) :
    strandT K p d b hbp (strandAct K u b x) = strandAct K u b (strandT K p d b hbp x) := by
  simp only [strandT, LinearMap.comp_apply, LinearEquiv.coe_coe]
  rw [strandDiff_equivariant K p d b hbp u x,
    strandKappa_equivariant K p d (b + 1) (Nat.succ_le_succ (Nat.zero_le b)) hbp u]
  rfl

/-- `κ_b ∘ κ_{b + 1} = 0` on the degree-`p` strand. -/
theorem strandKappa_sq (p d b : ℕ) (hb : 1 ≤ b) (hbp : b < p) :
    (strandKappa K p d b hb (le_of_lt hbp)).comp
      ((degPStrandCongr K (Nat.add_sub_cancel b 1)).toLinearMap.comp
        (strandKappa K p d (b + 1) (by omega) hbp)) = 0 := by
  obtain ⟨r, rfl⟩ : ∃ r, b = r + 1 := ⟨b - 1, (Nat.sub_add_cancel hb).symm⟩
  suffices h : (degPStrandCongr K (Nat.add_sub_cancel r 1)).toLinearMap.comp
      ((strandKappa K p d (r + 1) hb (le_of_lt hbp)).comp
        ((degPStrandCongr K (Nat.add_sub_cancel (r + 1) 1)).toLinearMap.comp
          (strandKappa K p d (r + 2) (by omega) hbp))) = 0 by
    apply LinearMap.ext; intro x
    exact (degPStrandCongr K (Nat.add_sub_cancel r 1)).injective
      (by simpa [LinearMap.comp_apply] using LinearMap.congr_fun h x)
  apply TensorProduct.ext'
  intro f ω
  let L : (⋀[K]^(r + 2) (Fin d → K)) →ₗ[K] DegPStrand K p d r :=
    ((degPStrandCongr K (Nat.add_sub_cancel r 1)).toLinearMap.comp
      ((strandKappa K p d (r + 1) hb (le_of_lt hbp)).comp
        ((degPStrandCongr K (Nat.add_sub_cancel (r + 1) 1)).toLinearMap.comp
          (strandKappa K p d (r + 2) (by omega) hbp)))).comp (TensorProduct.mk K _ _ f)
  have hL : L = 0 := by
    apply exteriorPower.linearMap_ext; apply AlternatingMap.ext; intro v
    simp only [L, LinearMap.compAlternatingMap_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
      TensorProduct.mk_apply, LinearMap.zero_apply]
    rw [strandKappa_tmul_ιMulti_succ K p d (r + 1) hbp, map_sum, map_sum]
    simp_rw [map_smul, strandKappa_tmul_ιMulti_succ K p d r (by omega), Finset.smul_sum, smul_smul,
      ← pow_add]
    let term : Fin (r + 2) → Fin (r + 1) → DegPStrand K p d r := fun i j ↦
      ((-1 : K) ^ (i.1 + j.1)) •
        ((⟨f.1 * (linForm K d (v i)).1 * (linForm K d (v (i.succAbove j))).1, by
            have h := (f.2.mul (linForm K d (v i)).2).mul (linForm K d (v (i.succAbove j))).2
            rwa [show p - (r + 2) + 1 + 1 = p - r by omega] at h⟩ : PolyDeg K d (p - r)) ⊗ₜ[K]
          exteriorPower.ιMulti K r ((v ∘ i.succAbove) ∘ j.succAbove))
    change ∑ i : Fin (r + 2), ∑ j : Fin (r + 1), term i j = 0
    have hsplit : (∑ i : Fin (r + 2), ∑ j : Fin (r + 1), term i j) =
        (∑ q : Fin (r + 2) × Fin (r + 1) with q.1.1 ≤ q.2.1, term q.1 q.2) +
        (∑ q : Fin (r + 2) × Fin (r + 1) with q.2.1 < q.1.1, term q.1 q.2) := by
      rw [← Fintype.sum_prod_type', ← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun q : Fin (r + 2) × Fin (r + 1) ↦ q.1.1 ≤ q.2.1)]
      congr 1; refine Finset.sum_congr (by ext q; simp) fun _ _ ↦ rfl
    rw [hsplit]
    have hbij : (∑ q : Fin (r + 2) × Fin (r + 1) with q.2.1 < q.1.1, term q.1 q.2) =
        -(∑ q : Fin (r + 2) × Fin (r + 1) with q.1.1 ≤ q.2.1, term q.1 q.2) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_bij
        (fun q _ ↦ (⟨q.2.1, by omega⟩, ⟨q.1.1 - 1, by omega⟩)) ?_ ?_ ?_ ?_
      · intro q hq; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢; omega
      · intro q₁ hq₁ q₂ hq₂ heq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq₁ hq₂
        have h1 := congrArg (fun z : Fin (r + 2) × Fin (r + 1) ↦ z.1.1) heq
        have h2 := congrArg (fun z : Fin (r + 2) × Fin (r + 1) ↦ z.2.1) heq
        dsimp only at h1 h2
        exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
      · intro q' hq'
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq'
        refine ⟨(⟨q'.2.1 + 1, by omega⟩, ⟨q'.1.1, by omega⟩),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩,
          Prod.ext (Fin.ext rfl) (Fin.ext (by dsimp only; omega))⟩
      · intro q hq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
        let i' : Fin (r + 2) := ⟨q.2.1, by omega⟩
        let j' : Fin (r + 1) := ⟨q.1.1 - 1, by omega⟩
        have hs1 : q.1.succAbove q.2 = i' := by
          apply Fin.ext
          rw [Fin.succAbove_of_castSucc_lt _ _ (by change q.2.1 < q.1.1; exact hq)]
          rfl
        have hs2 : i'.succAbove j' = q.1 := by
          apply Fin.ext
          rw [Fin.succAbove_of_le_castSucc _ _ (by change q.2.1 ≤ q.1.1 - 1; omega)]
          dsimp [j']; omega
        have hcomp : q.1.succAbove ∘ q.2.succAbove = i'.succAbove ∘ j'.succAbove := by
          funext s; apply Fin.ext
          by_cases hs : s.1 < q.2.1
          · have h1 : q.2.succAbove s = s.castSucc :=
              Fin.succAbove_of_castSucc_lt _ _ (by change s.1 < q.2.1; exact hs)
            have h2 : j'.succAbove s = s.castSucc :=
              Fin.succAbove_of_castSucc_lt _ _ (by change s.1 < q.1.1 - 1; omega)
            rw [Function.comp_apply, Function.comp_apply, h1, h2,
              Fin.succAbove_of_castSucc_lt _ _ (by change s.1 < q.1.1; omega),
              Fin.succAbove_of_castSucc_lt _ _ (by change s.1 < q.2.1; omega)]
          · have h1 : q.2.succAbove s = s.succ :=
              Fin.succAbove_of_le_castSucc _ _ (by change q.2.1 ≤ s.1; omega)
            by_cases hs' : s.1 + 1 < q.1.1
            · have h2 : j'.succAbove s = s.castSucc :=
                Fin.succAbove_of_castSucc_lt _ _ (by change s.1 < q.1.1 - 1; omega)
              rw [Function.comp_apply, Function.comp_apply, h1, h2,
                Fin.succAbove_of_castSucc_lt _ _ (by change s.1 + 1 < q.1.1; omega),
                Fin.succAbove_of_le_castSucc _ _ (by change q.2.1 ≤ s.1; omega)]
              rfl
            · have h2 : j'.succAbove s = s.succ :=
                Fin.succAbove_of_le_castSucc _ _ (by change q.1.1 - 1 ≤ s.1; omega)
              rw [Function.comp_apply, Function.comp_apply, h1, h2,
                Fin.succAbove_of_le_castSucc _ _ (by change q.1.1 ≤ s.1 + 1; omega),
                Fin.succAbove_of_le_castSucc _ _ (by change q.2.1 ≤ s.1 + 1; omega)]
        dsimp only [term]
        rw [← neg_smul]
        have hsign : (-1 : K) ^ (q.1.1 + q.2.1) = -((-1 : K) ^ (i'.1 + j'.1)) := by
          have hexp : q.1.1 + q.2.1 = (i'.1 + j'.1) + 1 := by dsimp [i', j']; omega
          rw [hexp, pow_succ]; ring
        have hpoly : (⟨f.1 * (linForm K d (v q.1)).1 * (linForm K d (v (q.1.succAbove q.2))).1,
            by have h := (f.2.mul (linForm K d (v q.1)).2).mul
                  (linForm K d (v (q.1.succAbove q.2))).2
               rwa [show p - (r + 2) + 1 + 1 = p - r by omega] at h⟩ : PolyDeg K d (p - r)) =
            ⟨f.1 * (linForm K d (v i')).1 * (linForm K d (v (i'.succAbove j'))).1,
            by have h := (f.2.mul (linForm K d (v i')).2).mul
                  (linForm K d (v (i'.succAbove j'))).2
               rwa [show p - (r + 2) + 1 + 1 = p - r by omega] at h⟩ := by
          apply Subtype.ext; rw [hs1, hs2]; ring
        have hext : (v ∘ q.1.succAbove) ∘ q.2.succAbove = (v ∘ i'.succAbove) ∘ j'.succAbove := by
          rw [Function.comp_assoc, Function.comp_assoc, hcomp]
        rw [hsign, hpoly, hext]
    rw [hbij, add_neg_cancel]
  exact LinearMap.congr_fun hL ω

/-- `d_{b + 1} ∘ d_b = 0` on the degree-`p` strand. -/
theorem strandDiff_sq (p d b : ℕ) (hbp : b + 1 < p) :
    (strandDiff K p d (b + 1) hbp).comp (strandDiff K p d b (by omega)) = 0 := by
  apply TensorProduct.ext'; intro f ω
  simp only [LinearMap.comp_apply, LinearMap.zero_apply, strandDiff, LinearMap.coe_sum,
    Finset.sum_apply, TensorProduct.map_tmul, map_sum]
  have hcomm : ∀ i j : Fin d,
      strandPderiv K p d (b + 1) i (strandPderiv K p d b j f) =
        strandPderiv K p d (b + 1) j (strandPderiv K p d b i f) := fun i j ↦ Subtype.ext <| by
    change MvPolynomial.pderiv i (MvPolynomial.pderiv j f.1) =
      MvPolynomial.pderiv j (MvPolynomial.pderiv i f.1)
    exact MvPolynomial.pderiv_comm i j f.1
  let term (i j : Fin d) : DegPStrand K p d (b + 2) :=
    strandPderiv K p d (b + 1) i (strandPderiv K p d b j f) ⊗ₜ[K]
      strandWedgeE K d (b + 1) i (strandWedgeE K d b j ω)
  change ∑ j : Fin d, ∑ i : Fin d, term i j = 0
  have hanti : ∀ i j : Fin d, term i j = -term j i := fun i j ↦ by
    dsimp [term]
    rw [hcomm i j, strandWedgeE_anticomm K d b i j ω, TensorProduct.tmul_neg]
  have hdiag : ∀ i : Fin d, term i i = 0 := fun i ↦ by
    dsimp [term]
    have h0 : strandWedgeE K d (b + 1) i (strandWedgeE K d b i ω) = 0 := by
      have hlin : (strandWedgeE K d (b + 1) i).comp (strandWedgeE K d b i) = 0 := by
        apply exteriorPower.linearMap_ext; apply AlternatingMap.ext; intro v
        simp only [LinearMap.compAlternatingMap_apply, LinearMap.comp_apply, LinearMap.zero_apply,
          strandWedgeE_ιMulti]
        exact (exteriorPower.ιMulti K (b + 2)).map_eq_zero_of_eq _ (i := 0) (j := 1) rfl
          (Fin.zero_ne_one (n := b))
      exact LinearMap.congr_fun hlin ω
    rw [h0, TensorProduct.tmul_zero]
  rw [← Fintype.sum_prod_type']
  have hsplit : (∑ q : Fin d × Fin d, term q.2 q.1) =
      (∑ q : Fin d × Fin d with q.1 < q.2, term q.2 q.1) +
      (∑ q : Fin d × Fin d with q.2 < q.1, term q.2 q.1) +
      (∑ q : Fin d × Fin d with q.1 = q.2, term q.2 q.1) := by
    have h1 := (Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun q : Fin d × Fin d ↦ q.1 < q.2) (fun q ↦ term q.2 q.1)).symm
    have h2 := (Finset.sum_filter_add_sum_filter_not
      (Finset.univ.filter fun q : Fin d × Fin d ↦ ¬ q.1 < q.2)
      (fun q : Fin d × Fin d ↦ q.2 < q.1) (fun q ↦ term q.2 q.1)).symm
    rw [h1, h2, Finset.filter_filter, Finset.filter_filter, ← add_assoc]
    congr 1
    · congr 1; refine Finset.sum_congr (by ext q; simp; omega) fun _ _ ↦ rfl
    · refine Finset.sum_congr (by ext q; simp [Fin.ext_iff]; omega) fun _ _ ↦ rfl
  rw [hsplit]
  have h3 : (∑ q : Fin d × Fin d with q.1 = q.2, term q.2 q.1) = 0 :=
    Finset.sum_eq_zero fun q hq ↦ by
      have heq : q.1 = q.2 := (Finset.mem_filter.mp hq).2
      rw [heq, hdiag]
  have hswap : (∑ q : Fin d × Fin d with q.2 < q.1, term q.2 q.1) =
      -(∑ q : Fin d × Fin d with q.1 < q.2, term q.2 q.1) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_bij (fun q _ ↦ (q.2, q.1))
      (fun q hq ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hq).2⟩)
      (fun q₁ _ q₂ _ h ↦ Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
      (fun q hq ↦ ⟨(q.2, q.1),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hq).2⟩, rfl⟩)
      (fun q _ ↦ hanti q.2 q.1)
  rw [h3, add_zero, hswap, add_neg_cancel]

private lemma euler_pderiv_sum (d n : ℕ) (f : PolyDeg K d n) :
    ∑ j : Fin d, MvPolynomial.pderiv j f.1 * MvPolynomial.X j = (n : K) • f.1 := by
  have hf := f.2
  conv_lhs => rw [f.1.as_sum]
  conv_rhs => rw [f.1.as_sum]
  rw [Finset.smul_sum]
  simp_rw [map_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hwt : Finsupp.weight 1 m = n := hf (MvPolynomial.mem_support_iff.mp hm)
  have hsum : ∑ j : Fin d, m j = n := by
    rw [← hwt, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]; simp
  have hterm : ∀ j : Fin d,
      MvPolynomial.pderiv j (MvPolynomial.monomial m (f.1.coeff m)) * MvPolynomial.X j =
        (m j : K) • MvPolynomial.monomial m (f.1.coeff m) := fun j ↦ by
    rw [MvPolynomial.pderiv_monomial]
    by_cases hmj : m j = 0
    · simp [hmj]
    · rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one,
        MvPolynomial.smul_monomial, smul_eq_mul, mul_comm (f.1.coeff m)]
      have hexp : m - Finsupp.single j 1 + Finsupp.single j 1 = m := by
        ext i
        by_cases hij : j = i
        · subst hij
          simp only [Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply,
            Finsupp.single_eq_same]
          omega
        · simp [Finsupp.single_eq_of_ne (Ne.symm hij)]
      rw [hexp]
  simp_rw [hterm, ← Finset.sum_smul, ← Nat.cast_sum, hsum]

private lemma strandKappa_tmul_wedgeE_zero (p d : ℕ) (hp : 1 ≤ p) (j : Fin d)
    (f : PolyDeg K d (p - 1)) (ω : ⋀[K]^0 (Fin d → K)) :
    strandKappa K p d 1 le_rfl hp (f ⊗ₜ[K] strandWedgeE K d 0 j ω) =
      (⟨f.1 * MvPolynomial.X j, (MvPolynomial.mem_homogeneousSubmodule _ _).mpr <| by
          have h := ((MvPolynomial.mem_homogeneousSubmodule _ _).mp f.2).mul
            (MvPolynomial.isHomogeneous_X K j)
          rwa [Nat.sub_add_cancel hp] at h⟩ : PolyDeg K d p) ⊗ₜ[K] ω := by
  let L₁ : (⋀[K]^0 (Fin d → K)) →ₗ[K] DegPStrand K p d 0 :=
    (strandKappa K p d 1 le_rfl hp).comp
      ((TensorProduct.mk K _ _ f).comp (strandWedgeE K d 0 j))
  let L₂ : (⋀[K]^0 (Fin d → K)) →ₗ[K] DegPStrand K p d 0 :=
    TensorProduct.mk K _ _ ⟨f.1 * MvPolynomial.X j,
      (MvPolynomial.mem_homogeneousSubmodule _ _).mpr <| by
        have h := ((MvPolynomial.mem_homogeneousSubmodule _ _).mp f.2).mul
          (MvPolynomial.isHomogeneous_X K j)
        rwa [Nat.sub_add_cancel hp] at h⟩
  have hL : L₁ = L₂ := by
    apply exteriorPower.linearMap_ext; apply AlternatingMap.ext; intro v
    simp only [L₁, L₂, LinearMap.compAlternatingMap_apply, LinearMap.comp_apply,
      TensorProduct.mk_apply, strandWedgeE_ιMulti]
    have hcon := strandKappa_tmul_ιMulti_succ K p d 0 hp f (Fin.cons (Pi.single j 1) v)
    change strandKappa K p d 1 le_rfl hp _ = _
    have hid : degPStrandCongr K (p := p) (d := d) (Nat.add_sub_cancel 0 1) =
        LinearEquiv.refl K _ := rfl
    rw [hid, LinearEquiv.refl_apply] at hcon
    rw [hcon, Fin.sum_univ_one]
    simp only [Fin.val_zero, pow_zero, one_smul, Fin.cons_zero]
    have hlinX : (linForm K d (Pi.single j 1)).1 = MvPolynomial.X j := by
      simp only [linForm, LinearMap.coe_mk, AddHom.coe_mk]
      rw [Finset.sum_eq_single j]
      · simp
      · intro l _ hlj; simp [Pi.single_eq_of_ne hlj]
      · intro h; exact (h (Finset.mem_univ j)).elim
    congr 1
    · apply Subtype.ext; exact congrArg (f.1 * ·) hlinX
  exact LinearMap.congr_fun hL ω

private lemma ιMulti_cons_succAbove {M : Type*} [AddCommGroup M] [Module K M] {r : ℕ}
    (v : Fin (r + 1) → M) (i : Fin (r + 1)) :
    exteriorPower.ιMulti K (r + 1) (Fin.cons (v i) (v ∘ i.succAbove)) =
      ((-1 : K) ^ i.1) • exteriorPower.ιMulti K (r + 1) v := by
  have hi : 0 + i.1 < r + 1 := by omega
  let σ : Equiv.Perm (Fin (r + 1)) := (finShiftCycle 0 i.1 hi)⁻¹
  have hperm : Fin.cons (v i) (v ∘ i.succAbove) = v ∘ σ := by
    funext t
    refine Fin.cases ?_ ?_ t
    · simp only [Fin.cons_zero, Function.comp_apply]
      congr 1; apply (finShiftCycle 0 i.1 hi).injective
      change finShiftCycle 0 i.1 hi i = finShiftCycle 0 i.1 hi ((finShiftCycle 0 i.1 hi).symm 0)
      rw [Equiv.apply_symm_apply]
      apply Fin.ext
      have ha := finShiftCycle_apply 0 i.1 hi i
      simpa using ha
    · intro s
      simp only [Fin.cons_succ, Function.comp_apply]
      congr 1; apply (finShiftCycle 0 i.1 hi).injective
      change finShiftCycle 0 i.1 hi (i.succAbove s) =
        finShiftCycle 0 i.1 hi ((finShiftCycle 0 i.1 hi).symm s.succ)
      rw [Equiv.apply_symm_apply]
      apply Fin.ext
      have ha := finShiftCycle_apply 0 i.1 hi (i.succAbove s)
      by_cases hsi : s.1 < i.1
      · rw [Fin.succAbove_of_castSucc_lt _ _ (by change s.1 < i.1; exact hsi)] at ha ⊢
        simpa [hsi] using ha
      · rw [Fin.succAbove_of_le_castSucc _ _ (by change i.1 ≤ s.1; omega)] at ha ⊢
        have h1 : ¬ s.1 + 1 < i.1 := by omega
        have h2 : s.1 + 1 ≠ i.1 := by omega
        simpa [h1, h2] using ha
  rw [hperm, (exteriorPower.ιMulti K (r + 1)).map_perm, map_inv, Int.units_inv_eq_self,
    Units.smul_def, finShiftCycle_sign, ← Int.cast_smul_eq_zsmul K]
  simp

/-- Cartan / Euler anticommutator `d_{b - 1} ∘ κ_b + κ_{b + 1} ∘ d_b = 0` in char `p`
for `1 ≤ b < p`, plus boundary cases `κ_1 ∘ d_0 = 0` and `d_{p - 1} ∘ κ_p = 0`. -/
theorem strandDiff_comp_strandKappa_add_eq_zero (p d : ℕ) [Fact p.Prime] [CharP K p] :
    (strandKappa K p d 1 le_rfl (Fact.out : p.Prime).pos).comp
      (strandDiff K p d 0 (Fact.out : p.Prime).pos) = 0 ∧
    (∀ b (hb : 1 ≤ b) (hbp : b < p),
      ((degPStrandCongr K (Nat.sub_add_cancel hb)).toLinearMap.comp
          ((strandDiff K p d (b - 1) (by omega)).comp
            (strandKappa K p d b hb (le_of_lt hbp)))) +
        strandT K p d b hbp = 0) ∧
    (strandDiff K p d (p - 1) (by have := (Fact.out : p.Prime).pos; omega)).comp
      (strandKappa K p d p (Fact.out : p.Prime).pos le_rfl) = 0 := by
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  refine ⟨?_, ?_, ?_⟩
  · apply TensorProduct.ext'; intro f ω
    simp only [LinearMap.comp_apply, LinearMap.zero_apply, strandDiff, LinearMap.coe_sum,
      Finset.sum_apply, map_sum, TensorProduct.map_tmul]
    simp_rw [strandKappa_tmul_wedgeE_zero K p d hp_pos]
    rw [← TensorProduct.sum_tmul]
    have h0 : (∑ j : Fin d, (⟨(strandPderiv K p d 0 j f).1 * MvPolynomial.X j, by
        have h := (strandPderiv K p d 0 j f).2.mul (MvPolynomial.isHomogeneous_X K j)
        rwa [Nat.sub_add_cancel hp_pos] at h⟩ : PolyDeg K d p)) = 0 := by
      apply Subtype.ext
      rw [AddSubmonoidClass.coe_finsetSum, ZeroMemClass.coe_zero]
      change ∑ j : Fin d, MvPolynomial.pderiv j f.1 * MvPolynomial.X j = 0
      rw [euler_pderiv_sum K d p f, CharP.cast_eq_zero K p, zero_smul]
    rw [h0, TensorProduct.zero_tmul]
  · intro b hb hbp
    obtain ⟨r, rfl⟩ : ∃ r, b = r + 1 := ⟨b - 1, (Nat.sub_add_cancel hb).symm⟩
    apply TensorProduct.ext'; intro f ω
    let L : (⋀[K]^(r + 1) (Fin d → K)) →ₗ[K] DegPStrand K p d (r + 1) :=
      (((degPStrandCongr K (Nat.sub_add_cancel hb)).toLinearMap.comp
          ((strandDiff K p d (r + 1 - 1) (by omega)).comp
            (strandKappa K p d (r + 1) hb (le_of_lt hbp)))) +
        strandT K p d (r + 1) hbp).comp (TensorProduct.mk K _ _ f)
    have hL : L = 0 := by
      apply exteriorPower.linearMap_ext; apply AlternatingMap.ext; intro v
      simp only [L, LinearMap.compAlternatingMap_apply, LinearMap.add_apply, LinearMap.comp_apply,
        LinearEquiv.coe_coe, TensorProduct.mk_apply, LinearMap.zero_apply, strandT]
      have hd_comm : degPStrandCongr K (Nat.sub_add_cancel hb)
          (strandDiff K p d (r + 1 - 1) (by omega)
            (strandKappa K p d (r + 1) hb (le_of_lt hbp)
              (f ⊗ₜ[K] exteriorPower.ιMulti K (r + 1) v))) =
          strandDiff K p d r (by omega)
            (degPStrandCongr K (Nat.add_sub_cancel r 1)
              (strandKappa K p d (r + 1) hb (le_of_lt hbp)
                (f ⊗ₜ[K] exteriorPower.ιMulti K (r + 1) v))) := rfl
      rw [hd_comm, strandKappa_tmul_ιMulti_succ K p d r (le_of_lt hbp), map_sum]
      simp_rw [map_smul, strandDiff, LinearMap.coe_sum, Finset.sum_apply,
        TensorProduct.map_tmul, map_sum, strandWedgeE_ιMulti,
        strandKappa_tmul_ιMulti_succ K p d (r + 1) hbp]
      have hterm1 : ∀ i : Fin (r + 1), ∀ j : Fin d,
          strandPderiv K p d r j ⟨f.1 * (linForm K d (v i)).1,
              (MvPolynomial.mem_homogeneousSubmodule _ _).mpr <| by
                have h := ((MvPolynomial.mem_homogeneousSubmodule _ _).mp f.2).mul
                  ((MvPolynomial.mem_homogeneousSubmodule _ _).mp (linForm K d (v i)).2)
                rwa [show p - (r + 1) + 1 = p - r by omega] at h⟩ =
            ⟨(strandPderiv K p d (r + 1) j f).1 * (linForm K d (v i)).1,
              (MvPolynomial.mem_homogeneousSubmodule _ _).mpr <| by
                have h := ((MvPolynomial.mem_homogeneousSubmodule _ _).mp
                  (strandPderiv K p d (r + 1) j f).2).mul
                  ((MvPolynomial.mem_homogeneousSubmodule _ _).mp (linForm K d (v i)).2)
                rwa [show p - (r + 2) + 1 = p - (r + 1) by omega] at h⟩ +
            v i j • f := fun i j ↦ Subtype.ext <| by
        change MvPolynomial.pderiv j (f.1 * (linForm K d (v i)).1) =
          MvPolynomial.pderiv j f.1 * (linForm K d (v i)).1 + v i j • f.1
        rw [MvPolynomial.pderiv_mul]
        congr 1
        have hpdlin : MvPolynomial.pderiv j (linForm K d (v i)).1 = MvPolynomial.C (v i j) := by
          simp only [linForm, LinearMap.coe_mk, AddHom.coe_mk, map_sum]
          rw [Finset.sum_eq_single j]
          · simp [MvPolynomial.C_eq_smul_one]
          · intro l _ hlj; simp [hlj]
          · intro h; exact (h (Finset.mem_univ j)).elim
        rw [hpdlin, mul_comm, MvPolynomial.C_mul']
      simp_rw [hterm1, TensorProduct.add_tmul, Finset.sum_add_distrib, smul_add,
        Finset.smul_sum, Finset.sum_add_distrib]
      have hT_expand : ∑ j : Fin d, ∑ i : Fin (r + 2), ((-1 : K) ^ i.1) •
          ((⟨(strandPderiv K p d (r + 1) j f).1 *
              (linForm K d (Fin.cons (α := fun _ ↦ Fin d → K) (Pi.single j 1) v i)).1,
              (MvPolynomial.mem_homogeneousSubmodule _ _).mpr <| by
                have h := ((MvPolynomial.mem_homogeneousSubmodule _ _).mp
                  (strandPderiv K p d (r + 1) j f).2).mul
                  ((MvPolynomial.mem_homogeneousSubmodule _ _).mp
                    (linForm K d (Fin.cons (α := fun _ ↦ Fin d → K) (Pi.single j 1) v i)).2)
                rwa [show p - (r + 2) + 1 = p - (r + 1) by omega] at h⟩ :
              PolyDeg K d (p - (r + 1))) ⊗ₜ[K]
            exteriorPower.ιMulti K (r + 1)
              (Fin.cons (α := fun _ ↦ Fin d → K) (Pi.single j 1) v ∘ i.succAbove)) =
          ((p - (r + 1) : ℕ) : K) • (f ⊗ₜ[K] exteriorPower.ιMulti K (r + 1) v) -
          ∑ i : Fin (r + 1), ∑ j : Fin d, ((-1 : K) ^ i.1) •
            ((⟨(strandPderiv K p d (r + 1) j f).1 * (linForm K d (v i)).1,
              (MvPolynomial.mem_homogeneousSubmodule _ _).mpr <| by
                have h := ((MvPolynomial.mem_homogeneousSubmodule _ _).mp
                  (strandPderiv K p d (r + 1) j f).2).mul
                  ((MvPolynomial.mem_homogeneousSubmodule _ _).mp (linForm K d (v i)).2)
                rwa [show p - (r + 2) + 1 = p - (r + 1) by omega] at h⟩ :
              PolyDeg K d (p - (r + 1))) ⊗ₜ[K]
              exteriorPower.ιMulti K (r + 1) (Fin.cons (Pi.single j 1) (v ∘ i.succAbove))) := by
        conv_lhs =>
          arg 2
          ext j
          rw [Fin.sum_univ_succ]
        rw [Finset.sum_add_distrib]
        rw [sub_eq_add_neg]; congr 1
        · simp only [Fin.val_zero, pow_zero, one_smul, Fin.cons_zero]
          have hcons0 : ∀ j : Fin d,
              Fin.cons (α := fun _ ↦ Fin d → K) (Pi.single j (1 : K)) v ∘
                (0 : Fin (r + 2)).succAbove = v := fun j ↦ funext fun s ↦ rfl
          simp_rw [hcons0, ← TensorProduct.sum_tmul, TensorProduct.smul_tmul']
          congr 1; apply Subtype.ext
          rw [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul]
          have hlinX : ∀ j : Fin d, (linForm K d (Pi.single j 1)).1 = MvPolynomial.X j := fun j ↦ by
            simp only [linForm, LinearMap.coe_mk, AddHom.coe_mk]
            rw [Finset.sum_eq_single j]
            · simp
            · intro l _ hlj; simp [Pi.single_eq_of_ne hlj]
            · intro h; exact (h (Finset.mem_univ j)).elim
          change ∑ j : Fin d, MvPolynomial.pderiv j f.1 * (linForm K d (Pi.single j 1)).1 = _
          simp_rw [hlinX]
          exact euler_pderiv_sum K d (p - (r + 1)) f
        · rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp only [Fin.val_succ, pow_succ, mul_neg_one, neg_smul, Fin.cons_succ]
          congr 2; congr 1
          refine congrArg (exteriorPower.ιMulti K (r + 1)) (funext fun t ↦ ?_)
          refine Fin.cases rfl (fun s ↦ by simp [Fin.succ_succAbove_succ]) t
      have hterm2 : ∑ i : Fin (r + 1), ∑ j : Fin d, ((-1 : K) ^ i.1) •
          ((v i j • f) ⊗ₜ[K] exteriorPower.ιMulti K (r + 1)
            (Fin.cons (Pi.single j 1) (v ∘ i.succAbove))) =
          ((r + 1 : ℕ) : K) • (f ⊗ₜ[K] exteriorPower.ιMulti K (r + 1) v) := by
        have hinner : ∀ i : Fin (r + 1),
            ∑ j : Fin d, ((-1 : K) ^ i.1) • ((v i j • f) ⊗ₜ[K]
              exteriorPower.ιMulti K (r + 1) (Fin.cons (Pi.single j 1) (v ∘ i.succAbove))) =
              f ⊗ₜ[K] exteriorPower.ιMulti K (r + 1) v := fun i ↦ by
          simp_rw [TensorProduct.smul_tmul, ← Finset.smul_sum, ← TensorProduct.tmul_sum]
          have hsum_e : ∑ j : Fin d, v i j • exteriorPower.ιMulti K (r + 1)
              (Fin.cons (Pi.single j 1) (v ∘ i.succAbove)) =
              exteriorPower.ιMulti K (r + 1) (Fin.cons (v i) (v ∘ i.succAbove)) := by
            have hv : v i = ∑ j : Fin d, v i j • Pi.single j 1 := by
              funext l; simp [Finset.sum_apply, Pi.single_apply]
            have hupd : Fin.cons (α := fun _ ↦ Fin d → K) (v i) (v ∘ i.succAbove) =
                Function.update (Fin.cons (α := fun _ ↦ Fin d → K) (v i) (v ∘ i.succAbove)) 0
                  (∑ j : Fin d, v i j • Pi.single j 1) := by
              funext t
              refine Fin.cases (by rw [Fin.cons_zero, Function.update_self, ← hv])
                (fun s ↦ by simp) t
            rw [hupd, (exteriorPower.ιMulti K (r + 1)).map_update_sum]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [(exteriorPower.ιMulti K (r + 1)).map_update_smul]
            congr 2; funext t; refine Fin.cases (by simp) (fun s ↦ by simp) t
          rw [hsum_e, ιMulti_cons_succAbove K v i, TensorProduct.tmul_smul, smul_smul, ← pow_add,
            ← two_mul, pow_mul, neg_one_sq, one_pow, one_smul]
        simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          ← Nat.cast_smul_eq_nsmul K]
      rw [hT_expand, hterm2]
      have hp_zero : ((r + 1 : ℕ) : K) + ((p - (r + 1) : ℕ) : K) = 0 := by
        rw [← Nat.cast_add, Nat.add_sub_of_le (le_of_lt hbp), CharP.cast_eq_zero K p]
      have hcancel : ∀ x y z : DegPStrand K p d (r + 1),
          x + y + (z - x) = y + z := fun x y z ↦ by abel
      rw [hcancel, ← add_smul, hp_zero, zero_smul]
    exact LinearMap.congr_fun hL ω
  · obtain ⟨r, hr⟩ : ∃ r, p = r + 1 := ⟨p - 1, (Nat.sub_add_cancel hp_pos).symm⟩
    apply TensorProduct.ext'; intro f ω
    let L : (⋀[K]^p (Fin d → K)) →ₗ[K] DegPStrand K p d (p - 1 + 1) :=
      ((strandDiff K p d (p - 1) (by omega)).comp
        (strandKappa K p d p hp_pos le_rfl)).comp (TensorProduct.mk K _ _ f)
    have hL : L = 0 := by
      apply exteriorPower.linearMap_ext; apply AlternatingMap.ext; intro v
      simp only [L, LinearMap.compAlternatingMap_apply, LinearMap.comp_apply,
        TensorProduct.mk_apply, LinearMap.zero_apply]
      have hcon : degPStrandCongr K (Nat.sub_add_cancel hp_pos)
          (strandDiff K p d (p - 1) (by omega)
            (strandKappa K p d p hp_pos le_rfl (f ⊗ₜ[K] exteriorPower.ιMulti K p v))) = 0 := by
        subst hr
        change strandDiff K (r + 1) d r (Nat.lt_succ_self r)
          (degPStrandCongr K (Nat.add_sub_cancel r 1)
            (strandKappa K (r + 1) d (r + 1) (by omega) le_rfl
              (f ⊗ₜ[K] exteriorPower.ιMulti K (r + 1) v))) = 0
        rw [strandKappa_tmul_ιMulti_succ K (r + 1) d r (Nat.lt_succ_self r), map_sum]
        simp_rw [map_smul, strandDiff, LinearMap.coe_sum, Finset.sum_apply,
          TensorProduct.map_tmul, strandWedgeE_ιMulti, Finset.smul_sum]
        have hf_const : ∀ j : Fin d, MvPolynomial.pderiv j f.1 = 0 := fun j ↦ by
          have h0 : ∃ y, MvPolynomial.C y = f.1 := by simpa using f.2
          obtain ⟨y, hy⟩ := h0
          rw [← hy, MvPolynomial.pderiv_C]
        have hpd : ∀ (i : Fin (r + 1)) (j : Fin d),
            strandPderiv K (r + 1) d r j ⟨f.1 * (linForm K d (v i)).1,
              (MvPolynomial.mem_homogeneousSubmodule _ _).mpr <| by
                have h := ((MvPolynomial.mem_homogeneousSubmodule _ _).mp f.2).mul
                  ((MvPolynomial.mem_homogeneousSubmodule _ _).mp (linForm K d (v i)).2)
                simpa using h⟩ = v i j • f := fun i j ↦ Subtype.ext <| by
          change MvPolynomial.pderiv j (f.1 * (linForm K d (v i)).1) = v i j • f.1
          rw [MvPolynomial.pderiv_mul, hf_const j, zero_mul, zero_add]
          have hpdlin : MvPolynomial.pderiv j (linForm K d (v i)).1 = MvPolynomial.C (v i j) := by
            simp only [linForm, LinearMap.coe_mk, AddHom.coe_mk, map_sum]
            rw [Finset.sum_eq_single j]
            · simp [MvPolynomial.C_eq_smul_one]
            · intro l _ hlj; simp [hlj]
            · intro h; exact (h (Finset.mem_univ j)).elim
          rw [hpdlin, mul_comm, MvPolynomial.C_mul']
        simp_rw [hpd]
        have hinner : ∀ i : Fin (r + 1),
            ∑ j : Fin d, ((-1 : K) ^ i.1) • ((v i j • f) ⊗ₜ[K]
              exteriorPower.ιMulti K (r + 1) (Fin.cons (Pi.single j 1) (v ∘ i.succAbove))) =
              f ⊗ₜ[K] exteriorPower.ιMulti K (r + 1) v := fun i ↦ by
          simp_rw [TensorProduct.smul_tmul, ← Finset.smul_sum, ← TensorProduct.tmul_sum]
          have hsum_e : ∑ j : Fin d, v i j • exteriorPower.ιMulti K (r + 1)
              (Fin.cons (Pi.single j 1) (v ∘ i.succAbove)) =
              exteriorPower.ιMulti K (r + 1) (Fin.cons (v i) (v ∘ i.succAbove)) := by
            have hv : v i = ∑ j : Fin d, v i j • Pi.single j 1 := by
              funext l; simp [Finset.sum_apply, Pi.single_apply]
            have hupd : Fin.cons (α := fun _ ↦ Fin d → K) (v i) (v ∘ i.succAbove) =
                Function.update (Fin.cons (α := fun _ ↦ Fin d → K) (v i) (v ∘ i.succAbove)) 0
                  (∑ j : Fin d, v i j • Pi.single j 1) := by
              funext t
              refine Fin.cases (by rw [Fin.cons_zero, Function.update_self, ← hv])
                (fun s ↦ by simp) t
            rw [hupd, (exteriorPower.ιMulti K (r + 1)).map_update_sum]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [(exteriorPower.ιMulti K (r + 1)).map_update_smul]
            congr 2; funext t; refine Fin.cases (by simp) (fun s ↦ by simp) t
          rw [hsum_e, ιMulti_cons_succAbove K v i, TensorProduct.tmul_smul, smul_smul, ← pow_add,
            ← two_mul, pow_mul, neg_one_sq, one_pow, one_smul]
        simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          ← Nat.cast_smul_eq_nsmul K, CharP.cast_eq_zero K (r + 1), zero_smul]
      exact (degPStrandCongr K (Nat.sub_add_cancel hp_pos)).injective (by rw [map_zero]; exact hcon)
    exact LinearMap.congr_fun hL ω

/-- `T_b^2 = 0` on every degree `b < p` of the degree-`p` strand. -/
theorem strandT_sq (p d b : ℕ) [Fact p.Prime] [CharP K p] (hbp : b < p) :
    strandT K p d b hbp ∘ₗ strandT K p d b hbp = 0 := by
  by_cases hb0 : b = 0
  · subst hb0
    have h0 : strandT K p d 0 hbp = 0 := by
      have h := (strandDiff_comp_strandKappa_add_eq_zero K p d).1
      apply LinearMap.ext; intro x
      simpa [strandT] using LinearMap.congr_fun h x
    rw [h0, LinearMap.zero_comp]
  · have hb1 : 1 ≤ b := Nat.pos_of_ne_zero hb0
    have hanticomm := (strandDiff_comp_strandKappa_add_eq_zero K p d).2.1 b hb1 hbp
    have hT_eq : strandT K p d b hbp =
        -((degPStrandCongr K (Nat.sub_add_cancel hb1)).toLinearMap.comp
          ((strandDiff K p d (b - 1) (by omega)).comp
            (strandKappa K p d b hb1 (le_of_lt hbp)))) := eq_neg_of_add_eq_zero_right hanticomm
    apply LinearMap.ext; intro x
    simp only [LinearMap.comp_apply, LinearMap.zero_apply]
    have h1 : strandT K p d b hbp (strandT K p d b hbp x) =
        -((degPStrandCongr K (Nat.sub_add_cancel hb1)).toLinearMap
          ((strandDiff K p d (b - 1) (by omega))
            (strandKappa K p d b hb1 (le_of_lt hbp) (strandT K p d b hbp x)))) := by
      simpa [LinearMap.comp_apply] using LinearMap.congr_fun hT_eq (strandT K p d b hbp x)
    rw [h1]
    simp only [strandT, LinearMap.comp_apply, LinearEquiv.coe_coe]
    have hkk := LinearMap.congr_fun (strandKappa_sq K p d b hb1 hbp) (strandDiff K p d b hbp x)
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.zero_apply] at hkk
    rw [hkk, map_zero, map_zero, neg_zero]

/-- Monomial basis of `PolyDeg K d n`. -/
private noncomputable def polyDegBasis (d n : ℕ) :
    Basis {α : Fin d → Fin (n + 1) // ∑ i : Fin d, (α i).1 = n} K (PolyDeg K d n) :=
  (Pi.basisFun K _).map (polyDegEquivFun K d n).symm

private lemma polyDegBasis_val (d n : ℕ)
    (α : {α : Fin d → Fin (n + 1) // ∑ i : Fin d, (α i).1 = n}) :
    (polyDegBasis K d n α).1 =
      MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun i ↦ (α.1 i).1) (1 : K) := by
  rw [polyDegBasis, Basis.map_apply, Pi.basisFun_apply]
  change (∑ β : {β : Fin d → Fin (n + 1) // ∑ i : Fin d, (β i).1 = n},
      MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun i ↦ (β.1 i).1)
        (Pi.single α (1 : K) β)) = _
  rw [Finset.sum_eq_single α]
  · simp
  · intro β _ hne; simp [Pi.single_eq_of_ne hne]
  · intro h; exact (h (Finset.mem_univ α)).elim

/-- Tensor-product monomial-exterior basis of `DegPStrand K p d b`. -/
private noncomputable def strandBasis (p d b : ℕ) :
    Basis ({α : Fin d → Fin (p - b + 1) // ∑ i : Fin d, (α i).1 = p - b} ×
      Set.powersetCard (Fin d) b) K (DegPStrand K p d b) :=
  (polyDegBasis K d (p - b)).tensorProduct ((Pi.basisFun K (Fin d)).exteriorPower b)

private lemma strandBasis_apply (p d b : ℕ)
    (α : {α : Fin d → Fin (p - b + 1) // ∑ i : Fin d, (α i).1 = p - b})
    (S : Set.powersetCard (Fin d) b) :
    strandBasis K p d b (α, S) =
      polyDegBasis K d (p - b) α ⊗ₜ[K] (Pi.basisFun K (Fin d)).exteriorPower b S :=
  Basis.tensorProduct_apply _ _ α S

/-- Total multi-degree `μ(α, S) i = α i + [i ∈ S]` of a basis element of `DegPStrand K p d b`. -/
private def strandMultiDeg {p d b : ℕ}
    (α : {α : Fin d → Fin (p - b + 1) // ∑ i : Fin d, (α i).1 = p - b})
    (S : Set.powersetCard (Fin d) b) (i : Fin d) : ℕ :=
  (α.1 i).1 + if i ∈ S.1 then 1 else 0

private lemma sum_strandMultiDeg {p d b : ℕ} (hbp : b ≤ p)
    (α : {α : Fin d → Fin (p - b + 1) // ∑ i : Fin d, (α i).1 = p - b})
    (S : Set.powersetCard (Fin d) b) :
    ∑ i : Fin d, strandMultiDeg α S i = p := by
  simp only [strandMultiDeg, Finset.sum_add_distrib, α.2, Finset.sum_boole, Nat.cast_id]
  have hcard : (Finset.univ.filter fun i : Fin d ↦ i ∈ S.1).card = b := by
    rw [show Finset.univ.filter (fun i : Fin d ↦ i ∈ S.1) = S.1 from by ext i; simp]
    exact S.2
  rw [hcard]; omega

private lemma strandMultiDeg_supp_nonempty {p d b : ℕ} (hp : 1 ≤ p) (hbp : b ≤ p)
    (α : {α : Fin d → Fin (p - b + 1) // ∑ i : Fin d, (α i).1 = p - b})
    (S : Set.powersetCard (Fin d) b) :
    (Finset.univ.filter fun i : Fin d ↦ 0 < strandMultiDeg α S i).Nonempty := by
  by_contra h
  rw [Finset.not_nonempty_iff_eq_empty] at h
  have h0 : ∀ i : Fin d, strandMultiDeg α S i = 0 := fun i ↦ by
    have hi : i ∉ Finset.univ.filter fun i : Fin d ↦ 0 < strandMultiDeg α S i := by
      rw [h]; exact Finset.notMem_empty i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt, Nat.le_zero] at hi
    exact hi
  have hsum := sum_strandMultiDeg hbp α S
  simp [h0] at hsum; omega

private lemma powersetCard_card {d k : ℕ} (S : Set.powersetCard (Fin d) k) : S.1.card = k := S.2

private lemma orderEmb_mem {d k : ℕ} (S : Set.powersetCard (Fin d) k) (t : Fin k) :
    Set.powersetCard.ofFinEmbEquiv.symm S t ∈ S.1 := by
  rw [Set.powersetCard.ofFinEmbEquiv_symm_apply]
  exact Finset.orderEmbOfFin_mem S.1 (powersetCard_card S) t

private lemma exists_orderEmbOfFin_eq {d k : ℕ} (S : Set.powersetCard (Fin d) k) {x : Fin d}
    (hx : x ∈ S.1) : ∃ t : Fin k, Set.powersetCard.ofFinEmbEquiv.symm S t = x :=
  (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem S x).mpr hx

private def powersetErase {d b : ℕ} (S : Set.powersetCard (Fin d) (b + 1)) {x : Fin d}
    (hx : x ∈ S.1) : Set.powersetCard (Fin d) b :=
  ⟨S.1.erase x, show (S.1.erase x).card = b by
    rw [Finset.card_erase_of_mem hx, powersetCard_card S]; omega⟩

private def powersetInsert {d b : ℕ} (S : Set.powersetCard (Fin d) b) {x : Fin d}
    (hx : x ∉ S.1) : Set.powersetCard (Fin d) (b + 1) :=
  ⟨insert x S.1, show (insert x S.1).card = b + 1 by
    rw [Finset.card_insert_of_notMem hx, powersetCard_card S]⟩

private def strandAddOne {p d b : ℕ} (hbp : b < p)
    (α : {α : Fin d → Fin (p - (b + 1) + 1) // ∑ i : Fin d, (α i).1 = p - (b + 1)})
    (j : Fin d) : {β : Fin d → Fin (p - b + 1) // ∑ i : Fin d, (β i).1 = p - b} :=
  ⟨fun i ↦ ⟨(α.1 i).1 + if i = j then 1 else 0, by
      have hle : (α.1 i).1 ≤ ∑ l : Fin d, (α.1 l).1 :=
        Finset.single_le_sum (f := fun l : Fin d ↦ (α.1 l).1) (fun _ _ ↦ Nat.zero_le _)
          (Finset.mem_univ i)
      rw [α.2] at hle; split_ifs <;> omega⟩, by
    simp only [Finset.sum_add_distrib, α.2, Finset.sum_boole, Finset.filter_eq',
      Finset.mem_univ, ↓reduceIte, Finset.card_singleton, Nat.cast_one]
    omega⟩

private def strandSubOne {p d b : ℕ} (hbp : b < p)
    (α : {α : Fin d → Fin (p - b + 1) // ∑ i : Fin d, (α i).1 = p - b})
    (j : Fin d) (hj : 0 < (α.1 j).1) :
    {β : Fin d → Fin (p - (b + 1) + 1) // ∑ i : Fin d, (β i).1 = p - (b + 1)} :=
  ⟨fun i ↦ ⟨(α.1 i).1 - if i = j then 1 else 0, by
      by_cases hi : i = j
      · subst hi; simp only [↓reduceIte]
        have h1 : (α.1 i).1 ≤ ∑ l : Fin d, (α.1 l).1 :=
          Finset.single_le_sum (f := fun l : Fin d ↦ (α.1 l).1) (fun _ _ ↦ Nat.zero_le _)
            (Finset.mem_univ i)
        rw [α.2] at h1; omega
      · simp only [hi, ↓reduceIte, Nat.sub_zero]
        have h1 : (α.1 i).1 + (α.1 j).1 ≤ ∑ l : Fin d, (α.1 l).1 := by
          rw [← Finset.add_sum_erase (f := fun l : Fin d ↦ (α.1 l).1) _ (Finset.mem_univ j),
            add_comm]
          have h2 : (α.1 i).1 ≤ ∑ l ∈ Finset.univ.erase j, (α.1 l).1 :=
            Finset.single_le_sum (f := fun l : Fin d ↦ (α.1 l).1) (fun _ _ ↦ Nat.zero_le _)
              (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩)
          omega
        rw [α.2] at h1; omega⟩, by
    rw [← Finset.add_sum_erase (f := fun i : Fin d ↦ (α.1 i).1 - if i = j then 1 else 0)
      _ (Finset.mem_univ j)]
    simp only [↓reduceIte]
    have hrest : ∑ i ∈ Finset.univ.erase j, ((α.1 i).1 - if i = j then 1 else 0) =
        ∑ i ∈ Finset.univ.erase j, (α.1 i).1 :=
      Finset.sum_congr rfl fun i hi ↦ by simp [Finset.ne_of_mem_erase hi]
    rw [hrest]
    have htot := α.2
    rw [← Finset.add_sum_erase (s := Finset.univ) (f := fun i : Fin d ↦ (α.1 i).1)
      (Finset.mem_univ j)] at htot
    omega⟩

private lemma strandMultiDeg_addOne_erase {p d b : ℕ} (hbp : b < p)
    (α : {α : Fin d → Fin (p - (b + 1) + 1) // ∑ i : Fin d, (α i).1 = p - (b + 1)})
    (S : Set.powersetCard (Fin d) (b + 1)) {x : Fin d} (hx : x ∈ S.1) (i : Fin d) :
    strandMultiDeg (strandAddOne hbp α x) (powersetErase S hx) i = strandMultiDeg α S i := by
  simp only [strandMultiDeg, strandAddOne, powersetErase, Finset.mem_erase]
  by_cases hi : i = x
  · subst hi; simp [hx]
  · simp [hi]

private lemma extBasis_erase_eq {d b : ℕ} (S : Set.powersetCard (Fin d) (b + 1))
    (t : Fin (b + 1)) :
    let eS := Set.powersetCard.ofFinEmbEquiv.symm S
    have hmem : eS t ∈ S.1 := orderEmb_mem S t
    exteriorPower.ιMulti K b (fun s ↦ Pi.single (eS (t.succAbove s)) (1 : K)) =
      (Pi.basisFun K (Fin d)).exteriorPower b (powersetErase S hmem) := by
  intro eS hmem
  rw [exteriorPower.basis_apply, exteriorPower.ιMulti_family]
  congr 1; funext s
  simp only [Function.comp_apply, Pi.basisFun_apply]
  congr 1
  have hcard : (S.1.erase (eS t)).card = b := by
    rw [Finset.card_erase_of_mem hmem, powersetCard_card S]; omega
  have hmem' : ∀ r : Fin b, eS (t.succAbove r) ∈ S.1.erase (eS t) := fun r ↦
    Finset.mem_erase.mpr ⟨fun h ↦ t.succAbove_ne r (eS.injective h), orderEmb_mem S (t.succAbove r)⟩
  have hmono : StrictMono (fun r : Fin b ↦ eS (t.succAbove r)) :=
    eS.strictMono.comp (Fin.strictMono_succAbove t)
  have hord := Finset.orderEmbOfFin_unique (s := S.1.erase (eS t)) hcard hmem' hmono
  rw [Set.powersetCard.ofFinEmbEquiv_symm_apply]
  exact congrFun hord s

private lemma strandWedgeE_extBasis_of_lt {d b : ℕ} (S : Set.powersetCard (Fin d) b)
    (i₀ : Fin d) (hlt : ∀ x ∈ S.1, i₀ < x) :
    have hnot : i₀ ∉ S.1 := fun h ↦ lt_irrefl i₀ (hlt i₀ h)
    strandWedgeE K d b i₀ ((Pi.basisFun K (Fin d)).exteriorPower b S) =
      (Pi.basisFun K (Fin d)).exteriorPower (b + 1) (powersetInsert S hnot) := by
  intro hnot
  let eS := Set.powersetCard.ofFinEmbEquiv.symm S
  rw [exteriorPower.basis_apply, exteriorPower.ιMulti_family, strandWedgeE_ιMulti,
    exteriorPower.basis_apply, exteriorPower.ιMulti_family]
  congr 1; funext t
  have hcard : (insert i₀ S.1).card = b + 1 := by
    rw [Finset.card_insert_of_notMem hnot, powersetCard_card S]
  have hmem' : ∀ r : Fin (b + 1), Fin.cons (α := fun _ ↦ Fin d) i₀ eS r ∈ insert i₀ S.1 := fun r ↦
    Fin.cases (Finset.mem_insert_self i₀ S.1)
      (fun s ↦ Finset.mem_insert_of_mem (orderEmb_mem S s)) r
  have hmono : StrictMono (Fin.cons (α := fun _ ↦ Fin d) i₀ eS) := by
    intro a c
    refine Fin.cases ?_ (fun a' ↦ ?_) a
    · refine Fin.cases (fun hac ↦ (lt_irrefl _ hac).elim) (fun c' _ ↦ ?_) c
      exact hlt (eS c') (orderEmb_mem S c')
    · refine Fin.cases (fun hac ↦ absurd hac (by simp)) (fun c' hac ↦ ?_) c
      exact eS.strictMono (Fin.succ_lt_succ_iff.mp hac)
  have hord := Finset.orderEmbOfFin_unique (s := insert i₀ S.1) hcard hmem' hmono
  have ht : Fin.cons (α := fun _ ↦ Fin d) i₀ eS t =
      Set.powersetCard.ofFinEmbEquiv.symm (powersetInsert S hnot) t := by
    rw [Set.powersetCard.ofFinEmbEquiv_symm_apply]
    exact congrFun hord t
  change Fin.cons (α := fun _ ↦ Fin d → K) (Pi.single i₀ (1 : K))
      (Pi.basisFun K (Fin d) ∘ eS) t =
    Pi.basisFun K (Fin d) (Set.powersetCard.ofFinEmbEquiv.symm (powersetInsert S hnot) t)
  rw [← ht]
  refine Fin.cases (by simp [Pi.basisFun_apply]) (fun s ↦ by simp [Pi.basisFun_apply]) t

private lemma strandKappa_basis_succ (p d b : ℕ) (hbp : b < p)
    (α : {α : Fin d → Fin (p - (b + 1) + 1) // ∑ i : Fin d, (α i).1 = p - (b + 1)})
    (S : Set.powersetCard (Fin d) (b + 1)) :
    let eS := Set.powersetCard.ofFinEmbEquiv.symm S
    degPStrandCongr K (Nat.add_sub_cancel b 1)
      (strandKappa K p d (b + 1) (Nat.succ_le_succ (Nat.zero_le b)) hbp
        (strandBasis K p d (b + 1) (α, S))) =
      ∑ t : Fin (b + 1), ((-1 : K) ^ t.1) •
        strandBasis K p d b
          (strandAddOne hbp α (eS t), powersetErase S (orderEmb_mem S t)) := by
  intro eS
  rw [strandBasis_apply, exteriorPower.basis_apply, exteriorPower.ιMulti_family,
    strandKappa_tmul_ιMulti_succ K p d b hbp]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  congr 1
  rw [strandBasis_apply]
  have hext : exteriorPower.ιMulti K b ((Pi.basisFun K (Fin d) ∘ eS) ∘ t.succAbove) =
      (Pi.basisFun K (Fin d)).exteriorPower b (powersetErase S (orderEmb_mem S t)) := by
    dsimp only [eS]
    simpa [Function.comp_def, Pi.basisFun_apply] using extBasis_erase_eq (K := K) S t
  rw [hext]
  refine congrArg (· ⊗ₜ[K] _) ?_
  apply Subtype.ext
  change (polyDegBasis K d (p - (b + 1)) α).1 * (linForm K d (Pi.basisFun K (Fin d) (eS t))).1 =
    (polyDegBasis K d (p - b) (strandAddOne hbp α (eS t))).1
  rw [polyDegBasis_val, polyDegBasis_val]
  have hlinX : (linForm K d (Pi.basisFun K (Fin d) (eS t))).1 = MvPolynomial.X (eS t) := by
    simp only [linForm, LinearMap.coe_mk, AddHom.coe_mk, Pi.basisFun_apply]
    rw [Finset.sum_eq_single (eS t)]
    · simp
    · intro l _ hl; simp [Pi.single_eq_of_ne hl]
    · intro h; exact (h (Finset.mem_univ _)).elim
  rw [hlinX, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul]
  have hexp :
      (Finsupp.equivFunOnFinite.symm fun i : Fin d ↦ (α.1 i).1) + Finsupp.single (eS t) 1 =
        Finsupp.equivFunOnFinite.symm fun i : Fin d ↦ ((strandAddOne hbp α (eS t)).1 i).1 := by
    ext i; simp [strandAddOne, Finsupp.single_apply, eq_comm]
  rw [hexp]

private lemma strandMultiDeg_min_alpha_pos {p d b : ℕ} (hp : 1 ≤ p) (hbp : b ≤ p)
    (α : {α : Fin d → Fin (p - b + 1) // ∑ i : Fin d, (α i).1 = p - b})
    (S : Set.powersetCard (Fin d) b)
    (hnot : (Finset.univ.filter fun i : Fin d ↦ 0 < strandMultiDeg α S i).min'
      (strandMultiDeg_supp_nonempty hp hbp α S) ∉ S.1) :
    0 < (α.1 ((Finset.univ.filter fun i : Fin d ↦ 0 < strandMultiDeg α S i).min'
      (strandMultiDeg_supp_nonempty hp hbp α S))).1 := by
  set i₀ := (Finset.univ.filter fun i : Fin d ↦ 0 < strandMultiDeg α S i).min'
    (strandMultiDeg_supp_nonempty hp hbp α S)
  have hm := Finset.min'_mem _ (strandMultiDeg_supp_nonempty hp hbp α S)
  rw [Finset.mem_filter] at hm
  have hpos : 0 < (α.1 i₀).1 + if i₀ ∈ S.1 then 1 else 0 := hm.2
  simp only [hnot, ↓reduceIte, add_zero] at hpos
  exact hpos

/-- Koszul contracting homotopy `h_κ : N_b →ₗ N_{b + 1}` (`b < p`, `1 ≤ p`), characteristic-free. -/
private noncomputable def strandKappaHomotopy (p d b : ℕ) (hp : 1 ≤ p) (hbp : b < p) :
    DegPStrand K p d b →ₗ[K] DegPStrand K p d (b + 1) :=
  (strandBasis K p d b).constr K fun ⟨α, S⟩ ↦
    let i₀ := (Finset.univ.filter fun i : Fin d ↦ 0 < strandMultiDeg α S i).min'
      (strandMultiDeg_supp_nonempty hp (le_of_lt hbp) α S)
    if hmem : i₀ ∈ S.1 then 0
    else
      strandBasis K p d (b + 1)
        (strandSubOne hbp α i₀ (strandMultiDeg_min_alpha_pos hp (le_of_lt hbp) α S hmem),
         powersetInsert S hmem)

private lemma strandKappaHomotopy_basis (p d b : ℕ) (hp : 1 ≤ p) (hbp : b < p)
    (α : {α : Fin d → Fin (p - b + 1) // ∑ i : Fin d, (α i).1 = p - b})
    (S : Set.powersetCard (Fin d) b) :
    let i₀ := (Finset.univ.filter fun i : Fin d ↦ 0 < strandMultiDeg α S i).min'
      (strandMultiDeg_supp_nonempty hp (le_of_lt hbp) α S)
    strandKappaHomotopy K p d b hp hbp (strandBasis K p d b (α, S)) =
      if hmem : i₀ ∈ S.1 then 0
      else
        strandBasis K p d (b + 1)
          (strandSubOne hbp α i₀ (strandMultiDeg_min_alpha_pos hp (le_of_lt hbp) α S hmem),
           powersetInsert S hmem) := by
  intro i₀
  rw [strandKappaHomotopy, Basis.constr_basis]

private lemma strandKappaHomotopy_basis_of_mem {p d b : ℕ} (hp : 1 ≤ p) (hbp : b < p)
    (α : {α : Fin d → Fin (p - b + 1) // ∑ i : Fin d, (α i).1 = p - b})
    (S : Set.powersetCard (Fin d) b) {i₀ : Fin d}
    (hi₀ : (Finset.univ.filter fun i : Fin d ↦ 0 < strandMultiDeg α S i).min'
      (strandMultiDeg_supp_nonempty hp (le_of_lt hbp) α S) = i₀)
    (hmem : i₀ ∈ S.1) :
    strandKappaHomotopy K p d b hp hbp (strandBasis K p d b (α, S)) = 0 := by
  rw [strandKappaHomotopy_basis]
  have hmem' : (Finset.univ.filter fun i : Fin d ↦ 0 < strandMultiDeg α S i).min'
      (strandMultiDeg_supp_nonempty hp (le_of_lt hbp) α S) ∈ S.1 := hi₀ ▸ hmem
  simp only [hmem', ↓reduceDIte]

private lemma strandKappaHomotopy_basis_of_notMem {p d b : ℕ} (hp : 1 ≤ p) (hbp : b < p)
    (α : {α : Fin d → Fin (p - b + 1) // ∑ i : Fin d, (α i).1 = p - b})
    (S : Set.powersetCard (Fin d) b) {i₀ : Fin d}
    (hi₀ : (Finset.univ.filter fun i : Fin d ↦ 0 < strandMultiDeg α S i).min'
      (strandMultiDeg_supp_nonempty hp (le_of_lt hbp) α S) = i₀)
    (hnot : i₀ ∉ S.1) (hpos : 0 < (α.1 i₀).1) :
    strandKappaHomotopy K p d b hp hbp (strandBasis K p d b (α, S)) =
      strandBasis K p d (b + 1) (strandSubOne hbp α i₀ hpos, powersetInsert S hnot) := by
  rw [strandKappaHomotopy_basis]
  have hnot' : (Finset.univ.filter fun i : Fin d ↦ 0 < strandMultiDeg α S i).min'
      (strandMultiDeg_supp_nonempty hp (le_of_lt hbp) α S) ∉ S.1 := hi₀ ▸ hnot
  simp only [hnot', ↓reduceDIte]
  congr 1; apply Prod.ext
  · apply Subtype.ext; funext i; apply Fin.ext; simp [strandSubOne, hi₀]
  · apply Subtype.ext; simp [powersetInsert, hi₀]

private lemma strandMultiDeg_min_congr {p d b₁ b₂ : ℕ} (hp : 1 ≤ p)
    (hb₁ : b₁ ≤ p) (hb₂ : b₂ ≤ p)
    (α₁ : {α : Fin d → Fin (p - b₁ + 1) // ∑ i : Fin d, (α i).1 = p - b₁})
    (S₁ : Set.powersetCard (Fin d) b₁)
    (α₂ : {α : Fin d → Fin (p - b₂ + 1) // ∑ i : Fin d, (α i).1 = p - b₂})
    (S₂ : Set.powersetCard (Fin d) b₂)
    (heq : ∀ i, strandMultiDeg α₁ S₁ i = strandMultiDeg α₂ S₂ i) :
    (Finset.univ.filter fun i : Fin d ↦ 0 < strandMultiDeg α₁ S₁ i).min'
        (strandMultiDeg_supp_nonempty hp hb₁ α₁ S₁) =
      (Finset.univ.filter fun i : Fin d ↦ 0 < strandMultiDeg α₂ S₂ i).min'
        (strandMultiDeg_supp_nonempty hp hb₂ α₂ S₂) := by
  congr 1; ext i; simp [heq i]

private lemma strandKappa_homotopy_zero (p d : ℕ) (hp : 1 ≤ p) :
    (strandKappa K p d 1 le_rfl hp).comp (strandKappaHomotopy K p d 0 hp hp) = LinearMap.id := by
  apply (strandBasis K p d 0).ext; rintro ⟨α, S⟩
  simp only [LinearMap.comp_apply, LinearMap.id_apply]
  have hS_empty : S.1 = ∅ := Finset.card_eq_zero.mp (powersetCard_card S)
  set i₀ := (Finset.univ.filter fun i : Fin d ↦ 0 < strandMultiDeg α S i).min'
    (strandMultiDeg_supp_nonempty hp (Nat.zero_le p) α S)
  have hnot : i₀ ∉ S.1 := by rw [hS_empty]; exact Finset.notMem_empty i₀
  have hpos : 0 < (α.1 i₀).1 := strandMultiDeg_min_alpha_pos hp (Nat.zero_le p) α S hnot
  rw [strandKappaHomotopy_basis_of_notMem K hp hp α S (rfl : _ = i₀) hnot hpos]
  have hid : degPStrandCongr K (p := p) (d := d) (Nat.add_sub_cancel 0 1) =
      LinearEquiv.refl K _ := rfl
  have hkap := strandKappa_basis_succ K p d 0 hp
    (strandSubOne hp α i₀ hpos) (powersetInsert S hnot)
  rw [hid, LinearEquiv.refl_apply] at hkap
  rw [hkap, Fin.sum_univ_one]
  simp only [Fin.val_zero, pow_zero, one_smul]
  have he0 : Set.powersetCard.ofFinEmbEquiv.symm (powersetInsert S hnot) (0 : Fin 1) = i₀ := by
    have hm : Set.powersetCard.ofFinEmbEquiv.symm (powersetInsert S hnot) (0 : Fin 1) ∈
        insert i₀ S.1 := orderEmb_mem (powersetInsert S hnot) (0 : Fin 1)
    simpa [hS_empty] using hm
  congr 1; apply Prod.ext
  · apply Subtype.ext; funext i; apply Fin.ext
    simp only [strandAddOne, strandSubOne, he0]
    by_cases hi : i = i₀
    · subst hi; simp only [↓reduceIte]; omega
    · simp [hi]
  · apply Subtype.ext
    change (insert i₀ S.1).erase
      (Set.powersetCard.ofFinEmbEquiv.symm (powersetInsert S hnot) (0 : Fin 1)) = S.1
    rw [he0, hS_empty]; simp

private lemma strandKappa_homotopy_mid (p d b : ℕ) (hp : 1 ≤ p) (hb : 1 ≤ b) (hbp : b < p) :
    ((degPStrandCongr K (Nat.add_sub_cancel b 1)).toLinearMap.comp
        ((strandKappa K p d (b + 1) (by omega) hbp).comp (strandKappaHomotopy K p d b hp hbp))) +
      ((degPStrandCongr K (Nat.sub_add_cancel hb)).toLinearMap.comp
        ((strandKappaHomotopy K p d (b - 1) hp (by omega)).comp
          (strandKappa K p d b hb (le_of_lt hbp)))) = LinearMap.id := by
  obtain ⟨r, rfl⟩ : ∃ r, b = r + 1 := ⟨b - 1, (Nat.sub_add_cancel hb).symm⟩
  apply (strandBasis K p d (r + 1)).ext; rintro ⟨α, S⟩
  simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.id_apply]
  set i₀ := (Finset.univ.filter fun i : Fin d ↦ 0 < strandMultiDeg α S i).min'
    (strandMultiDeg_supp_nonempty hp (le_of_lt hbp) α S)
  have hle_S : ∀ x ∈ S.1, i₀ ≤ x := fun x hx ↦
    Finset.min'_le _ x (Finset.mem_filter.mpr ⟨Finset.mem_univ x, by
      simp only [strandMultiDeg, hx, ↓reduceIte]; omega⟩)
  let eS := Set.powersetCard.ofFinEmbEquiv.symm S
  have hkap_term : degPStrandCongr K (Nat.sub_add_cancel hb)
      (strandKappaHomotopy K p d (r + 1 - 1) hp (by omega)
        (strandKappa K p d (r + 1) hb (le_of_lt hbp) (strandBasis K p d (r + 1) (α, S)))) =
      strandKappaHomotopy K p d r hp (by omega)
        (degPStrandCongr K (Nat.add_sub_cancel r 1)
          (strandKappa K p d (r + 1) hb (le_of_lt hbp) (strandBasis K p d (r + 1) (α, S)))) :=
    rfl
  rw [hkap_term, strandKappa_basis_succ K p d r (le_of_lt hbp) α S, map_sum]
  by_cases hmem : i₀ ∈ S.1
  · rw [strandKappaHomotopy_basis_of_mem K hp hbp α S rfl hmem, map_zero, map_zero, zero_add]
    have he0 : Set.powersetCard.ofFinEmbEquiv.symm S 0 = i₀ := by
      have hle0 : i₀ ≤ eS 0 := hle_S (eS 0) (orderEmb_mem S 0)
      obtain ⟨t₀, ht₀⟩ := exists_orderEmbOfFin_eq S hmem
      exact le_antisymm (ht₀ ▸ eS.monotone (Fin.zero_le t₀)) hle0
    rw [Finset.sum_eq_single (0 : Fin (r + 1))]
    · simp only [Fin.val_zero, pow_zero, one_smul]
      have hmin0 : (Finset.univ.filter fun i : Fin d ↦
            0 < strandMultiDeg (strandAddOne (le_of_lt hbp) α (eS 0))
              (powersetErase S (orderEmb_mem S 0)) i).min'
          (strandMultiDeg_supp_nonempty hp (by omega) _ _) = i₀ :=
        strandMultiDeg_min_congr hp (by omega) (le_of_lt hbp) _ _ α S
          (strandMultiDeg_addOne_erase (le_of_lt hbp) α S (orderEmb_mem S 0))
      have hnot0 : i₀ ∉ (powersetErase S (orderEmb_mem S 0)).1 := by
        simp only [powersetErase, he0]; exact Finset.notMem_erase i₀ S.1
      have hpos0 : 0 < ((strandAddOne (le_of_lt hbp) α (eS 0)).1 i₀).1 := by
        simp only [strandAddOne, eS, he0, ↓reduceIte]; omega
      rw [strandKappaHomotopy_basis_of_notMem K hp (by omega) _ _ hmin0 hnot0 hpos0]
      congr 1; apply Prod.ext
      · apply Subtype.ext; funext i; apply Fin.ext
        simp only [strandSubOne, strandAddOne, eS, he0]
        by_cases hi : i = i₀
        · subst hi; simp only [↓reduceIte]; omega
        · simp [hi]
      · apply Subtype.ext; simp only [powersetInsert, powersetErase, he0, Finset.insert_erase hmem]
    · intro t _ ht0
      have hmint := strandMultiDeg_min_congr hp (by omega) (le_of_lt hbp) _ _ α S
        (strandMultiDeg_addOne_erase (le_of_lt hbp) α S (orderEmb_mem S t))
      have hmemt : i₀ ∈ (powersetErase S (orderEmb_mem S t)).1 :=
        Finset.mem_erase.mpr ⟨fun h ↦ ht0 (eS.injective (h.symm.trans he0.symm)), hmem⟩
      rw [map_smul, strandKappaHomotopy_basis_of_mem K hp (by omega) _ _ hmint hmemt, smul_zero]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · have hpos : 0 < (α.1 i₀).1 := strandMultiDeg_min_alpha_pos hp (le_of_lt hbp) α S hmem
    rw [strandKappaHomotopy_basis_of_notMem K hp hbp α S (rfl : _ = i₀) hmem hpos]
    rw [strandKappa_basis_succ K p d (r + 1) hbp]
    have hlt_S : ∀ x ∈ S.1, i₀ < x := fun x hx ↦
      lt_of_le_of_ne (hle_S x hx) (fun h ↦ hmem (h ▸ hx))
    let S' : Set.powersetCard (Fin d) (r + 2) := powersetInsert S hmem
    have heS' : ∀ t : Fin (r + 2),
        Set.powersetCard.ofFinEmbEquiv.symm S' t = Fin.cons (α := fun _ ↦ Fin d) i₀ eS t :=
      fun t ↦ by
        have hcard : (insert i₀ S.1).card = r + 2 := by
          rw [Finset.card_insert_of_notMem hmem, powersetCard_card S]
        have hmem' : ∀ u : Fin (r + 2), Fin.cons (α := fun _ ↦ Fin d) i₀ eS u ∈ insert i₀ S.1 :=
          fun u ↦ Fin.cases (Finset.mem_insert_self i₀ S.1)
            (fun s ↦ Finset.mem_insert_of_mem (orderEmb_mem S s)) u
        have hmono : StrictMono (Fin.cons (α := fun _ ↦ Fin d) i₀ eS) := by
          intro a c
          refine Fin.cases ?_ (fun a' ↦ ?_) a
          · refine Fin.cases (fun hac ↦ (lt_irrefl _ hac).elim) (fun c' _ ↦ ?_) c
            exact hlt_S (eS c') (orderEmb_mem S c')
          · refine Fin.cases (fun hac ↦ absurd hac (by simp)) (fun c' hac ↦ ?_) c
            exact eS.strictMono (Fin.succ_lt_succ_iff.mp hac)
        rw [Set.powersetCard.ofFinEmbEquiv_symm_apply]
        exact (congrFun (Finset.orderEmbOfFin_unique (s := insert i₀ S.1)
          hcard hmem' hmono) t).symm
    rw [Fin.sum_univ_succ]
    have hterm0 : ((-1 : K) ^ (0 : Fin (r + 2)).1) •
        strandBasis K p d (r + 1)
          (strandAddOne hbp (strandSubOne hbp α i₀ hpos)
            (Set.powersetCard.ofFinEmbEquiv.symm S' 0),
           powersetErase S' (orderEmb_mem S' 0)) =
        strandBasis K p d (r + 1) (α, S) := by
      simp only [Fin.val_zero, pow_zero, one_smul]
      congr 1; apply Prod.ext
      · apply Subtype.ext; funext i; apply Fin.ext
        simp only [strandAddOne, strandSubOne, heS' 0, Fin.cons_zero]
        by_cases hi : i = i₀
        · subst hi; simp only [↓reduceIte]; omega
        · simp [hi]
      · apply Subtype.ext
        change S'.1.erase (Set.powersetCard.ofFinEmbEquiv.symm S' 0) = S.1
        rw [heS' 0, Fin.cons_zero]
        exact Finset.erase_insert hmem
    rw [hterm0, add_assoc]
    suffices hcancel : (∑ t : Fin (r + 1), ((-1 : K) ^ t.succ.1) •
          strandBasis K p d (r + 1)
            (strandAddOne hbp (strandSubOne hbp α i₀ hpos)
              (Set.powersetCard.ofFinEmbEquiv.symm S' t.succ),
             powersetErase S' (orderEmb_mem S' t.succ))) +
        (∑ t : Fin (r + 1), strandKappaHomotopy K p d r hp (by omega)
          (((-1 : K) ^ t.1) • strandBasis K p d r
            (strandAddOne (le_of_lt hbp) α (eS t),
             powersetErase S (orderEmb_mem S t)))) = 0 by
      rw [hcancel, add_zero]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun t _ ↦ ?_
    have hmint : (Finset.univ.filter fun i : Fin d ↦
          0 < strandMultiDeg (strandAddOne (le_of_lt hbp) α (eS t))
            (powersetErase S (orderEmb_mem S t)) i).min'
        (strandMultiDeg_supp_nonempty hp (by omega) _ _) = i₀ :=
      strandMultiDeg_min_congr hp (by omega) (le_of_lt hbp) _ _ α S
        (strandMultiDeg_addOne_erase (le_of_lt hbp) α S (orderEmb_mem S t))
    have hne_t : eS t ≠ i₀ := ne_of_gt (hlt_S (eS t) (orderEmb_mem S t))
    have hnot_t : i₀ ∉ (powersetErase S (orderEmb_mem S t)).1 :=
      fun h ↦ hmem (Finset.mem_of_mem_erase h)
    have hpos_t : 0 < ((strandAddOne (le_of_lt hbp) α (eS t)).1 i₀).1 := by
      simp only [strandAddOne]; omega
    rw [map_smul, strandKappaHomotopy_basis_of_notMem K hp (by omega) _ _ hmint hnot_t hpos_t]
    have hbase_eq :
        strandBasis K p d (r + 1)
          (strandAddOne hbp (strandSubOne hbp α i₀ hpos)
            (Set.powersetCard.ofFinEmbEquiv.symm S' t.succ),
           powersetErase S' (orderEmb_mem S' t.succ)) =
        strandBasis K p d (r + 1)
          (strandSubOne (by omega) (strandAddOne (le_of_lt hbp) α (eS t)) i₀ hpos_t,
           powersetInsert (powersetErase S (orderEmb_mem S t)) hnot_t) := by
      congr 1; apply Prod.ext
      · apply Subtype.ext; funext i; apply Fin.ext
        simp only [strandAddOne, strandSubOne, heS' t.succ, Fin.cons_succ]
        by_cases hi1 : i = i₀
        · subst hi1; simp only [↓reduceIte, hne_t.symm]; omega
        · by_cases hi2 : i = eS t
          · subst hi2; simp [hi1]
          · simp [hi1, hi2]
      · apply Subtype.ext
        change S'.1.erase (Set.powersetCard.ofFinEmbEquiv.symm S' t.succ) =
          insert i₀ (S.1.erase (eS t))
        rw [heS' t.succ, Fin.cons_succ]
        exact Finset.erase_insert_of_ne hne_t.symm
    rw [hbase_eq, ← add_smul, Fin.val_succ, pow_succ]
    have h0 : (-1 : K) ^ t.1 * -1 + (-1 : K) ^ t.1 = 0 := by ring
    rw [h0, zero_smul]

private lemma strandKappa_homotopy_top (p d : ℕ) (hp : 1 ≤ p) :
    (degPStrandCongr K (Nat.sub_add_cancel hp)).toLinearMap.comp
        ((strandKappaHomotopy K p d (p - 1) hp (by omega)).comp
          (strandKappa K p d p hp le_rfl)) = LinearMap.id := by
  obtain ⟨r, rfl⟩ : ∃ r, p = r + 1 := ⟨p - 1, (Nat.sub_add_cancel hp).symm⟩
  apply (strandBasis K (r + 1) d (r + 1)).ext; rintro ⟨α, S⟩
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.id_apply]
  set i₀ := (Finset.univ.filter fun i : Fin d ↦ 0 < strandMultiDeg α S i).min'
    (strandMultiDeg_supp_nonempty hp le_rfl α S)
  have hα0 : ∀ i : Fin d, (α.1 i).1 = 0 := fun i ↦ by
    have hle : (α.1 i).1 ≤ ∑ j : Fin d, (α.1 j).1 :=
      Finset.single_le_sum (f := fun j : Fin d ↦ (α.1 j).1) (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_univ i)
    have hs := α.2; simp at hs; omega
  have hmem : i₀ ∈ S.1 := by
    have hm := Finset.min'_mem _ (strandMultiDeg_supp_nonempty hp le_rfl α S)
    rw [Finset.mem_filter] at hm
    have hpos : 0 < (α.1 i₀).1 + if i₀ ∈ S.1 then 1 else 0 := hm.2
    rw [hα0 i₀, zero_add] at hpos
    by_contra hnot; simp [hnot] at hpos
  have hle_S : ∀ x ∈ S.1, i₀ ≤ x := fun x hx ↦
    Finset.min'_le _ x (Finset.mem_filter.mpr ⟨Finset.mem_univ x, by
      simp only [strandMultiDeg, hx, ↓reduceIte]; omega⟩)
  let eS := Set.powersetCard.ofFinEmbEquiv.symm S
  have he0 : Set.powersetCard.ofFinEmbEquiv.symm S 0 = i₀ := by
    have hle0 : i₀ ≤ eS 0 := hle_S (eS 0) (orderEmb_mem S 0)
    obtain ⟨t₀, ht₀⟩ := exists_orderEmbOfFin_eq S hmem
    exact le_antisymm (ht₀ ▸ eS.monotone (Fin.zero_le t₀)) hle0
  change strandKappaHomotopy K (r + 1) d r hp (Nat.lt_succ_self r)
    (degPStrandCongr K (Nat.add_sub_cancel r 1)
      (strandKappa K (r + 1) d (r + 1) hp le_rfl (strandBasis K (r + 1) d (r + 1) (α, S)))) = _
  rw [strandKappa_basis_succ K (r + 1) d r (Nat.lt_succ_self r) α S, map_sum]
  rw [Finset.sum_eq_single (0 : Fin (r + 1))]
  · simp only [Fin.val_zero, pow_zero, one_smul]
    have hmin0 : (Finset.univ.filter fun i : Fin d ↦
          0 < strandMultiDeg (strandAddOne (Nat.lt_succ_self r) α (eS 0))
            (powersetErase S (orderEmb_mem S 0)) i).min'
        (strandMultiDeg_supp_nonempty hp (by omega) _ _) = i₀ :=
      strandMultiDeg_min_congr hp (by omega) le_rfl _ _ α S
        (strandMultiDeg_addOne_erase (Nat.lt_succ_self r) α S (orderEmb_mem S 0))
    have hnot0 : i₀ ∉ (powersetErase S (orderEmb_mem S 0)).1 := by
      simp only [powersetErase, he0]; exact Finset.notMem_erase i₀ S.1
    have hpos0 : 0 < ((strandAddOne (Nat.lt_succ_self r) α (eS 0)).1 i₀).1 := by
      simp only [strandAddOne, eS, he0, ↓reduceIte]; omega
    rw [strandKappaHomotopy_basis_of_notMem K hp (Nat.lt_succ_self r) _ _ hmin0 hnot0 hpos0]
    congr 1; apply Prod.ext
    · apply Subtype.ext; funext i; apply Fin.ext
      simp only [strandSubOne, strandAddOne, eS, he0]
      by_cases hi : i = i₀
      · subst hi; simp only [↓reduceIte]; omega
      · simp [hi]
    · apply Subtype.ext; simp only [powersetInsert, powersetErase, he0, Finset.insert_erase hmem]
  · intro t _ ht0
    have hmint := strandMultiDeg_min_congr hp (by omega) le_rfl _ _ α S
      (strandMultiDeg_addOne_erase (Nat.lt_succ_self r) α S (orderEmb_mem S t))
    have hmemt : i₀ ∈ (powersetErase S (orderEmb_mem S t)).1 :=
      Finset.mem_erase.mpr ⟨fun h ↦ ht0 (eS.injective (h.symm.trans he0.symm)), hmem⟩
    rw [map_smul, strandKappaHomotopy_basis_of_mem K hp (Nat.lt_succ_self r) _ _ hmint hmemt,
      smul_zero]
  · intro h; exact (h (Finset.mem_univ _)).elim

private lemma strandKappa_homotopy_eq_id (p d : ℕ) (hp : 1 ≤ p) :
    ((strandKappa K p d 1 le_rfl hp).comp (strandKappaHomotopy K p d 0 hp hp) = LinearMap.id) ∧
    (∀ b (hb : 1 ≤ b) (hbp : b < p),
      ((degPStrandCongr K (Nat.add_sub_cancel b 1)).toLinearMap.comp
          ((strandKappa K p d (b + 1) (by omega) hbp).comp (strandKappaHomotopy K p d b hp hbp))) +
        ((degPStrandCongr K (Nat.sub_add_cancel hb)).toLinearMap.comp
          ((strandKappaHomotopy K p d (b - 1) hp (by omega)).comp
            (strandKappa K p d b hb (le_of_lt hbp)))) = LinearMap.id) ∧
    ((degPStrandCongr K (Nat.sub_add_cancel hp)).toLinearMap.comp
        ((strandKappaHomotopy K p d (p - 1) hp (by omega)).comp
          (strandKappa K p d p hp le_rfl)) = LinearMap.id) :=
  ⟨strandKappa_homotopy_zero K p d hp,
   fun b hb hbp ↦ strandKappa_homotopy_mid K p d b hp hb hbp,
   strandKappa_homotopy_top K p d hp⟩

private lemma extContract_strandWedgeE_zero (d : ℕ) (j₀ j : Fin d) (ω : ⋀[K]^0 (Fin d → K)) :
    extContract (LinearMap.proj j₀) 0 (strandWedgeE K d 0 j ω) =
      if j = j₀ then ω else 0 := by
  let L₁ : (⋀[K]^0 (Fin d → K)) →ₗ[K] (⋀[K]^0 (Fin d → K)) :=
    (extContract (LinearMap.proj j₀) 0).comp (strandWedgeE K d 0 j)
  let L₂ : (⋀[K]^0 (Fin d → K)) →ₗ[K] (⋀[K]^0 (Fin d → K)) :=
    if j = j₀ then LinearMap.id else 0
  have hL : L₁ = L₂ := by
    apply exteriorPower.linearMap_ext; apply AlternatingMap.ext; intro v
    simp only [L₁, L₂, LinearMap.compAlternatingMap_apply, LinearMap.comp_apply,
      strandWedgeE_ιMulti, extContract_ιMulti, LinearMap.proj_apply]
    change ∑ i : Fin 1, ((-1 : K) ^ i.1 *
        Fin.cons (α := fun _ ↦ Fin d → K) (Pi.single j (1 : K)) v i j₀) •
        exteriorPower.ιMulti K 0
          (Fin.cons (α := fun _ ↦ Fin d → K) (Pi.single j (1 : K)) v ∘ i.succAbove) = _
    rw [Fin.sum_univ_one]
    simp only [Fin.val_zero, pow_zero, one_mul, Fin.cons_zero]
    have hv : Fin.cons (α := fun _ ↦ Fin d → K) (Pi.single j (1 : K)) v ∘
        (0 : Fin 1).succAbove = v := funext fun t ↦ t.elim0
    rw [hv]
    by_cases h : j = j₀
    · subst h; simp
    · simp [h]
  have := LinearMap.congr_fun hL ω
  by_cases h : j = j₀ <;> simpa [L₁, L₂, h] using this

private lemma extContract_strandWedgeE_succ (d r : ℕ) (j₀ j : Fin d)
    (ω : ⋀[K]^(r + 1) (Fin d → K)) :
    extContract (LinearMap.proj j₀) (r + 1) (strandWedgeE K d (r + 1) j ω) =
      (if j = j₀ then ω else 0) -
        strandWedgeE K d r j (extContract (LinearMap.proj j₀) r ω) := by
  let L₁ : (⋀[K]^(r + 1) (Fin d → K)) →ₗ[K] (⋀[K]^(r + 1) (Fin d → K)) :=
    (extContract (LinearMap.proj j₀) (r + 1)).comp (strandWedgeE K d (r + 1) j)
  let L₂ : (⋀[K]^(r + 1) (Fin d → K)) →ₗ[K] (⋀[K]^(r + 1) (Fin d → K)) :=
    (if j = j₀ then LinearMap.id else 0) -
      (strandWedgeE K d r j).comp (extContract (LinearMap.proj j₀) r)
  have hL : L₁ = L₂ := by
    apply exteriorPower.linearMap_ext; apply AlternatingMap.ext; intro v
    simp only [L₁, L₂, LinearMap.compAlternatingMap_apply, LinearMap.comp_apply,
      LinearMap.sub_apply, strandWedgeE_ιMulti, extContract_ιMulti, LinearMap.proj_apply]
    rw [Fin.sum_univ_succ, map_sum]
    simp_rw [map_smul, strandWedgeE_ιMulti]
    simp only [Fin.val_zero, pow_zero, one_mul, Fin.cons_zero, Fin.val_succ, Fin.cons_succ]
    have h0 : ((Pi.single j (1 : K) : Fin d → K) j₀) •
        exteriorPower.ιMulti K (r + 1) (Fin.cons (Pi.single j 1) v ∘ (0 : Fin (r + 2)).succAbove) =
        (if j = j₀ then LinearMap.id else (0 : Module.End K _))
          (exteriorPower.ιMulti K (r + 1) v) := by
      have hv0 : Fin.cons (α := fun _ ↦ Fin d → K) (Pi.single j (1 : K)) v ∘
          (0 : Fin (r + 2)).succAbove = v := funext fun _ ↦ rfl
      rw [hv0]
      by_cases h : j = j₀
      · subst h; simp
      · simp [h]
    rw [h0, sub_eq_add_neg]; congr 1
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [pow_succ, show (-1 : K) ^ t.1 * -1 * v t j₀ = -((-1 : K) ^ t.1 * v t j₀) by ring,
      neg_smul]
    congr 2; congr 1; funext s
    refine Fin.cases rfl (fun s' ↦ by simp [Fin.succ_succAbove_succ]) s
  have := LinearMap.congr_fun hL ω
  by_cases h : j = j₀ <;> simpa [L₁, L₂, h] using this

private lemma strandWedgeE_extContract_extBasis {d r : ℕ} (j₀ : Fin d)
    (S : Set.powersetCard (Fin d) (r + 1)) :
    strandWedgeE K d r j₀ (extContract (LinearMap.proj j₀) r
        ((Pi.basisFun K (Fin d)).exteriorPower (r + 1) S)) =
      if j₀ ∈ S.1 then (Pi.basisFun K (Fin d)).exteriorPower (r + 1) S else 0 := by
  let eS := Set.powersetCard.ofFinEmbEquiv.symm S
  rw [exteriorPower.basis_apply, exteriorPower.ιMulti_family, extContract_ιMulti, map_sum]
  by_cases hmem : j₀ ∈ S.1
  · simp only [hmem, ↓reduceIte]
    obtain ⟨t₀, ht₀⟩ := exists_orderEmbOfFin_eq S hmem
    rw [Finset.sum_eq_single t₀]
    · simp only [Function.comp_apply, Pi.basisFun_apply, LinearMap.proj_apply, ht₀,
        Pi.single_eq_same, mul_one, map_smul, strandWedgeE_ιMulti]
      have hcons : Fin.cons (α := fun _ ↦ Fin d → K) (Pi.single j₀ (1 : K))
          ((Pi.basisFun K (Fin d) ∘ Set.powersetCard.ofFinEmbEquiv.symm S) ∘ t₀.succAbove) =
          Fin.cons (α := fun _ ↦ Fin d → K)
            ((Pi.basisFun K (Fin d) ∘ Set.powersetCard.ofFinEmbEquiv.symm S) t₀)
            ((Pi.basisFun K (Fin d) ∘ Set.powersetCard.ofFinEmbEquiv.symm S) ∘ t₀.succAbove) := by
        funext u; refine Fin.cases (by simp [ht₀, Pi.basisFun_apply]) (fun _ ↦ rfl) u
      rw [hcons, ιMulti_cons_succAbove K (Pi.basisFun K (Fin d) ∘ eS) t₀, smul_smul, ← pow_add,
        ← two_mul, pow_mul, neg_one_sq, one_pow, one_smul]
    · intro t _ hne
      have hne' : Set.powersetCard.ofFinEmbEquiv.symm S t ≠ j₀ :=
        fun h ↦ hne ((Set.powersetCard.ofFinEmbEquiv.symm S).injective (h.trans ht₀.symm))
      simp [Pi.basisFun_apply, Pi.single_eq_of_ne hne'.symm]
    · intro h; exact (h (Finset.mem_univ t₀)).elim
  · simp only [hmem, ↓reduceIte]
    refine Finset.sum_eq_zero fun t _ ↦ ?_
    have hne : Set.powersetCard.ofFinEmbEquiv.symm S t ≠ j₀ :=
      fun h ↦ hmem (h ▸ orderEmb_mem S t)
    simp [Pi.basisFun_apply, Pi.single_eq_of_ne hne.symm]

/-- Global de Rham contraction step `H_{j₀} : N_{r + 1} →ₗ N_r`, sending
`f ⊗ ω ↦ (X_{j₀} * f) ⊗ ι_{e_{j₀}^*}(ω)`. -/
private noncomputable def strandDiffContractStep (p d r : ℕ) (hrp : r < p) (j₀ : Fin d) :
    DegPStrand K p d (r + 1) →ₗ[K] DegPStrand K p d r :=
  let mulX : PolyDeg K d (p - (r + 1)) →ₗ[K] PolyDeg K d (p - r) :=
    (LinearEquiv.ofEq _ _ (congrArg (MvPolynomial.homogeneousSubmodule (Fin d) K)
      (show p - (r + 1) + 1 = p - r by omega))).toLinearMap.comp
      ((polyDegMul K d (p - (r + 1)) 1).flip
        ⟨MvPolynomial.X j₀,
          (MvPolynomial.mem_homogeneousSubmodule _ _).mpr (MvPolynomial.isHomogeneous_X K j₀)⟩)
  TensorProduct.map mulX (extContract (LinearMap.proj j₀) r)

private lemma strandDiff_anticomm_contractStep (p d : ℕ) (j₀ : Fin d) :
    (∀ (hp : 0 < p) (α : {α : Fin d → Fin (p + 1) // ∑ i : Fin d, (α i).1 = p})
      (S : Set.powersetCard (Fin d) 0),
      strandDiffContractStep K p d 0 hp j₀
        (strandDiff K p d 0 hp (strandBasis K p d 0 (α, S))) =
      ((strandMultiDeg α S j₀ : ℕ) : K) • strandBasis K p d 0 (α, S)) ∧
    (∀ (r : ℕ) (hrp : r + 1 < p)
      (α : {α : Fin d → Fin (p - (r + 1) + 1) // ∑ i : Fin d, (α i).1 = p - (r + 1)})
      (S : Set.powersetCard (Fin d) (r + 1)),
      strandDiff K p d r (by omega)
        (strandDiffContractStep K p d r (by omega) j₀ (strandBasis K p d (r + 1) (α, S))) +
      strandDiffContractStep K p d (r + 1) hrp j₀
        (strandDiff K p d (r + 1) hrp (strandBasis K p d (r + 1) (α, S))) =
      ((strandMultiDeg α S j₀ : ℕ) : K) • strandBasis K p d (r + 1) (α, S)) ∧
    (∀ (hp : 1 ≤ p)
      (α : {α : Fin d → Fin (p - p + 1) // ∑ i : Fin d, (α i).1 = p - p})
      (S : Set.powersetCard (Fin d) p),
      degPStrandCongr K (Nat.sub_add_cancel hp)
        (strandDiff K p d (p - 1) (by omega)
          (strandDiffContractStep K p d (p - 1) (by omega) j₀
            ((degPStrandCongr K (Nat.sub_add_cancel hp).symm) (strandBasis K p d p (α, S))))) =
      ((strandMultiDeg α S j₀ : ℕ) : K) • strandBasis K p d p (α, S)) := by
  have hpderiv_mon : ∀ (n : ℕ) (α : {α : Fin d → Fin (n + 1) // ∑ i : Fin d, (α i).1 = n})
      (j : Fin d),
      MvPolynomial.pderiv j (polyDegBasis K d n α).1 * MvPolynomial.X j =
        ((α.1 j).1 : K) • (polyDegBasis K d n α).1 := fun n α j ↦ by
    rw [polyDegBasis_val, MvPolynomial.pderiv_monomial]
    by_cases h0 : (α.1 j).1 = 0
    · simp [h0]
    · rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul, mul_one,
        MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
      have hexp :
          (Finsupp.equivFunOnFinite.symm fun i : Fin d ↦ (α.1 i).1) -
              Finsupp.single j 1 + Finsupp.single j 1 =
            Finsupp.equivFunOnFinite.symm fun i : Fin d ↦ (α.1 i).1 := by
        ext i
        by_cases hij : j = i
        · subst hij
          simp only [Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply,
            Finsupp.single_eq_same]
          change (α.1 j).1 - 1 + 1 = (α.1 j).1
          omega
        · simp [Finsupp.single_eq_of_ne (Ne.symm hij)]
      rw [hexp]; simp
  have hleibniz_X : ∀ (f : MvPolynomial (Fin d) K) (j : Fin d),
      MvPolynomial.pderiv j (f * MvPolynomial.X j₀) =
        MvPolynomial.pderiv j f * MvPolynomial.X j₀ + (if j = j₀ then f else 0) := fun f j ↦ by
    rw [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X]
    by_cases h : j = j₀
    · subst h; simp
    · simp [h]
  refine ⟨?_, ?_, ?_⟩
  · intro hp α S
    have hS0 : S.1 = ∅ := Finset.card_eq_zero.mp (powersetCard_card S)
    rw [strandBasis_apply, strandDiff, LinearMap.coe_sum, Finset.sum_apply, map_sum]
    simp only [TensorProduct.map_tmul, strandDiffContractStep, extContract_strandWedgeE_zero]
    rw [Finset.sum_eq_single j₀]
    · simp only [↓reduceIte, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.flip_apply]
      rw [TensorProduct.smul_tmul']
      congr 1; apply Subtype.ext
      rw [SetLike.val_smul]
      have h0 : strandMultiDeg α S j₀ = (α.1 j₀).1 := by simp [strandMultiDeg, hS0]
      rw [h0]
      exact hpderiv_mon p α j₀
    · intro j _ hne; simp [hne]
    · intro h; exact (h (Finset.mem_univ j₀)).elim
  · intro r hrp α S
    rw [strandBasis_apply]
    simp only [strandDiff, strandDiffContractStep, LinearMap.coe_sum, Finset.sum_apply,
      TensorProduct.map_tmul, LinearMap.comp_apply, map_sum, extContract_strandWedgeE_succ,
      TensorProduct.tmul_sub, Finset.sum_sub_distrib]
    have hfirst : ∀ j : Fin d,
        strandPderiv K p d r j
          ((LinearEquiv.ofEq _ _ (congrArg (MvPolynomial.homogeneousSubmodule (Fin d) K)
            (show p - (r + 1) + 1 = p - r by omega))).toLinearMap
            ((polyDegMul K d (p - (r + 1)) 1).flip
              ⟨MvPolynomial.X j₀, (MvPolynomial.mem_homogeneousSubmodule _ _).mpr
                (MvPolynomial.isHomogeneous_X K j₀)⟩
              (polyDegBasis K d (p - (r + 1)) α))) =
        ((LinearEquiv.ofEq _ _ (congrArg (MvPolynomial.homogeneousSubmodule (Fin d) K)
          (show p - (r + 2) + 1 = p - (r + 1) by omega))).toLinearMap
          ((polyDegMul K d (p - (r + 2)) 1).flip
            ⟨MvPolynomial.X j₀, (MvPolynomial.mem_homogeneousSubmodule _ _).mpr
              (MvPolynomial.isHomogeneous_X K j₀)⟩
            (strandPderiv K p d (r + 1) j (polyDegBasis K d (p - (r + 1)) α)))) +
        (if j = j₀ then polyDegBasis K d (p - (r + 1)) α else 0) := fun j ↦ Subtype.ext <| by
      rw [Submodule.coe_add]
      change MvPolynomial.pderiv j ((polyDegBasis K d (p - (r + 1)) α).1 * MvPolynomial.X j₀) =
        MvPolynomial.pderiv j (polyDegBasis K d (p - (r + 1)) α).1 * MvPolynomial.X j₀ +
        (if j = j₀ then polyDegBasis K d (p - (r + 1)) α else 0 : PolyDeg K d (p - (r + 1))).1
      rw [hleibniz_X]
      congr 1; split_ifs <;> rfl
    simp_rw [hfirst, TensorProduct.add_tmul, Finset.sum_add_distrib]
    have hdiag1 : (∑ j : Fin d, (if j = j₀ then polyDegBasis K d (p - (r + 1)) α else 0) ⊗ₜ[K]
        strandWedgeE K d r j (extContract (LinearMap.proj j₀) r
          ((Pi.basisFun K (Fin d)).exteriorPower (r + 1) S))) =
        (if j₀ ∈ S.1 then (1 : K) else 0) • strandBasis K p d (r + 1) (α, S) := by
      rw [Finset.sum_eq_single j₀]
      · simp only [↓reduceIte, strandWedgeE_extContract_extBasis, strandBasis_apply]
        split_ifs <;> simp
      · intro j _ hne; simp [hne]
      · intro h; exact (h (Finset.mem_univ j₀)).elim
    have hdiag2 : (∑ j : Fin d,
        ((LinearEquiv.ofEq _ _ (congrArg (MvPolynomial.homogeneousSubmodule (Fin d) K)
          (show p - (r + 2) + 1 = p - (r + 1) by omega))).toLinearMap
          ((polyDegMul K d (p - (r + 2)) 1).flip
            ⟨MvPolynomial.X j₀, (MvPolynomial.mem_homogeneousSubmodule _ _).mpr
              (MvPolynomial.isHomogeneous_X K j₀)⟩
            (strandPderiv K p d (r + 1) j (polyDegBasis K d (p - (r + 1)) α)))) ⊗ₜ[K]
          (if j = j₀ then (Pi.basisFun K (Fin d)).exteriorPower (r + 1) S else 0)) =
        ((α.1 j₀).1 : K) • strandBasis K p d (r + 1) (α, S) := by
      rw [Finset.sum_eq_single j₀]
      · simp only [↓reduceIte, strandBasis_apply, TensorProduct.smul_tmul']
        congr 1; apply Subtype.ext; rw [SetLike.val_smul]
        exact hpderiv_mon (p - (r + 1)) α j₀
      · intro j _ hne; simp [hne]
      · intro h; exact (h (Finset.mem_univ j₀)).elim
    rw [hdiag1, hdiag2]
    have hcancel : ∀ a b c : DegPStrand K p d (r + 1), (a + b) + (c - a) = c + b :=
      fun a b c ↦ by abel
    rw [hcancel, ← add_smul, strandBasis_apply]
    congr 1
    simp only [strandMultiDeg, Nat.cast_add]
    split_ifs <;> simp
  · intro hp α S
    obtain ⟨r, rfl⟩ : ∃ r, p = r + 1 := ⟨p - 1, (Nat.sub_add_cancel hp).symm⟩
    have hα0 : ∀ i : Fin d, (α.1 i).1 = 0 := fun i ↦ by
      have hle : (α.1 i).1 ≤ ∑ j : Fin d, (α.1 j).1 :=
        Finset.single_le_sum (f := fun j : Fin d ↦ (α.1 j).1) (fun _ _ ↦ Nat.zero_le _)
          (Finset.mem_univ i)
      have hs := α.2; simp at hs; omega
    have hα_val : (polyDegBasis K d (r + 1 - (r + 1)) α).1 = 1 := by
      rw [polyDegBasis_val]
      have h0 : (Finsupp.equivFunOnFinite.symm fun i : Fin d ↦ (α.1 i).1) = 0 := by
        ext i; simp [hα0 i]
      rw [h0]; rfl
    change strandDiff K (r + 1) d r (Nat.lt_succ_self r)
      (strandDiffContractStep K (r + 1) d r (Nat.lt_succ_self r) j₀
        (strandBasis K (r + 1) d (r + 1) (α, S))) = _
    rw [strandBasis_apply, strandDiff, strandDiffContractStep, LinearMap.coe_sum, Finset.sum_apply,
      TensorProduct.map_tmul]
    simp only [TensorProduct.map_tmul, LinearMap.comp_apply]
    have hpd : ∀ j : Fin d,
        strandPderiv K (r + 1) d r j
          ((LinearEquiv.ofEq _ _ (congrArg (MvPolynomial.homogeneousSubmodule (Fin d) K)
            (show r + 1 - (r + 1) + 1 = r + 1 - r by omega))).toLinearMap
            ((polyDegMul K d (r + 1 - (r + 1)) 1).flip
              ⟨MvPolynomial.X j₀, (MvPolynomial.mem_homogeneousSubmodule _ _).mpr
                (MvPolynomial.isHomogeneous_X K j₀)⟩
              (polyDegBasis K d (r + 1 - (r + 1)) α))) =
        if j = j₀ then polyDegBasis K d (r + 1 - (r + 1)) α else 0 := fun j ↦ Subtype.ext <| by
      change MvPolynomial.pderiv j ((polyDegBasis K d (r + 1 - (r + 1)) α).1 * MvPolynomial.X j₀) =
        (if j = j₀ then polyDegBasis K d (r + 1 - (r + 1)) α else 0 :
          PolyDeg K d (r + 1 - (r + 1))).1
      rw [hα_val, one_mul, MvPolynomial.pderiv_X]
      by_cases h : j = j₀
      · subst h; simp [hα_val]
      · simp [h]
    simp_rw [hpd]
    rw [Finset.sum_eq_single j₀]
    · simp only [↓reduceIte, strandWedgeE_extContract_extBasis, strandMultiDeg, hα0, zero_add]
      split_ifs <;> simp
    · intro j _ hne; simp [hne]
    · intro h; exact (h (Finset.mem_univ j₀)).elim

/-- Cartier / de Rham contracting homotopy `h_d : N_b →ₗ N_{b - 1}` (`1 ≤ b ≤ p`) in char `p`,
vanishing on pure `p`-th power multi-degrees `μ = p • δ_i` and inverting `d` on all others. -/
private noncomputable def strandDiffHomotopy (p d r : ℕ) [Fact p.Prime] [CharP K p] (hrp : r < p) :
    DegPStrand K p d (r + 1) →ₗ[K] DegPStrand K p d r :=
  (strandBasis K p d (r + 1)).constr K fun ⟨α, S⟩ ↦
    let A := Finset.univ.filter fun i : Fin d ↦
      0 < strandMultiDeg α S i ∧ strandMultiDeg α S i < p
    if hA : A.Nonempty then
      let j₀ := A.min' hA
      ((strandMultiDeg α S j₀ : K)⁻¹) •
        strandDiffContractStep K p d r hrp j₀ (strandBasis K p d (r + 1) (α, S))
    else 0

private lemma strandDiff_preserves_multiDeg_homotopy (p d : ℕ) [Fact p.Prime] [CharP K p] :
    (∀ (α : {α : Fin d → Fin (p + 1) // ∑ i : Fin d, (α i).1 = p})
      (S : Set.powersetCard (Fin d) 0),
      (Finset.univ.filter fun i : Fin d ↦
        0 < strandMultiDeg α S i ∧ strandMultiDeg α S i < p).Nonempty →
      strandDiffHomotopy K p d 0 (Fact.out : p.Prime).pos
        (strandDiff K p d 0 (Fact.out : p.Prime).pos (strandBasis K p d 0 (α, S))) =
      strandBasis K p d 0 (α, S)) ∧
    (∀ (r : ℕ) (hrp : r + 1 < p)
      (α : {α : Fin d → Fin (p - (r + 1) + 1) // ∑ i : Fin d, (α i).1 = p - (r + 1)})
      (S : Set.powersetCard (Fin d) (r + 1)),
      (Finset.univ.filter fun i : Fin d ↦
        0 < strandMultiDeg α S i ∧ strandMultiDeg α S i < p).Nonempty →
      strandDiff K p d r (by omega)
        (strandDiffHomotopy K p d r (by omega) (strandBasis K p d (r + 1) (α, S))) +
      strandDiffHomotopy K p d (r + 1) hrp
        (strandDiff K p d (r + 1) hrp (strandBasis K p d (r + 1) (α, S))) =
      strandBasis K p d (r + 1) (α, S)) ∧
    (∀ (hp2 : 2 ≤ p)
      (α : {α : Fin d → Fin (p - p + 1) // ∑ i : Fin d, (α i).1 = p - p})
      (S : Set.powersetCard (Fin d) p),
      degPStrandCongr K (Nat.sub_add_cancel (by omega : 1 ≤ p))
        (strandDiff K p d (p - 1) (by omega)
          (strandDiffHomotopy K p d (p - 1) (by omega)
            ((degPStrandCongr K (Nat.sub_add_cancel (by omega : 1 ≤ p)).symm)
              (strandBasis K p d p (α, S))))) =
      strandBasis K p d p (α, S)) := by
  have hp_prime : p.Prime := Fact.out
  have hp_pos : 0 < p := hp_prime.pos
  have hcast_ne : ∀ m : ℕ, 0 < m → m < p → (m : K) ≠ 0 := fun m hm1 hm2 h0 ↦ by
    have hdvd := (CharP.cast_eq_zero_iff K p m).mp h0
    have := Nat.le_of_dvd hm1 hdvd; omega
  have hdiff_on_basis : ∀ (b : ℕ) (hbp : b < p)
      (α : {α : Fin d → Fin (p - b + 1) // ∑ i : Fin d, (α i).1 = p - b})
      (S : Set.powersetCard (Fin d) b)
      (hA : (Finset.univ.filter fun i : Fin d ↦
        0 < strandMultiDeg α S i ∧ strandMultiDeg α S i < p).Nonempty),
      let j₀ := (Finset.univ.filter fun i : Fin d ↦
        0 < strandMultiDeg α S i ∧ strandMultiDeg α S i < p).min' hA
      strandDiffHomotopy K p d b hbp (strandDiff K p d b hbp (strandBasis K p d b (α, S))) =
        ((strandMultiDeg α S j₀ : K)⁻¹) •
          strandDiffContractStep K p d b hbp j₀
            (strandDiff K p d b hbp (strandBasis K p d b (α, S))) := by
    intro b hbp α S hA j₀
    rw [strandBasis_apply, strandDiff, LinearMap.coe_sum, Finset.sum_apply, map_sum, map_sum,
      Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [TensorProduct.map_tmul]
    by_cases hαj : (α.1 j).1 = 0
    · have hpd0 : strandPderiv K p d b j (polyDegBasis K d (p - b) α) = 0 := Subtype.ext <| by
        change MvPolynomial.pderiv j (polyDegBasis K d (p - b) α).1 = 0
        rw [polyDegBasis_val, MvPolynomial.pderiv_monomial]; simp [hαj]
      rw [hpd0, TensorProduct.zero_tmul, map_zero, map_zero, smul_zero]
    · by_cases hjS : j ∈ S.1
      · have hw0 : strandWedgeE K d b j ((Pi.basisFun K (Fin d)).exteriorPower b S) = 0 := by
          let eS := Set.powersetCard.ofFinEmbEquiv.symm S
          obtain ⟨t₀, ht₀⟩ := exists_orderEmbOfFin_eq S hjS
          rw [exteriorPower.basis_apply, exteriorPower.ιMulti_family, strandWedgeE_ιMulti]
          exact (exteriorPower.ιMulti K (b + 1)).map_eq_zero_of_eq _ (i := 0) (j := t₀.succ)
            (by simp [Pi.basisFun_apply, ht₀]) (Fin.succ_ne_zero t₀).symm
        rw [hw0, TensorProduct.tmul_zero, map_zero, map_zero, smul_zero]
      · have hposj : 0 < (α.1 j).1 := Nat.pos_of_ne_zero hαj
        let α' := strandSubOne hbp α j hposj
        have hpd_eq : strandPderiv K p d b j (polyDegBasis K d (p - b) α) =
            ((α.1 j).1 : K) • polyDegBasis K d (p - (b + 1)) α' := Subtype.ext <| by
          change MvPolynomial.pderiv j (polyDegBasis K d (p - b) α).1 =
            ((α.1 j).1 : K) • (polyDegBasis K d (p - (b + 1)) α').1
          rw [polyDegBasis_val, polyDegBasis_val, MvPolynomial.pderiv_monomial,
            MvPolynomial.smul_monomial, smul_eq_mul, one_mul, mul_one]
          have hexp :
              (Finsupp.equivFunOnFinite.symm fun i : Fin d ↦ (α.1 i).1) - Finsupp.single j 1 =
                Finsupp.equivFunOnFinite.symm fun i : Fin d ↦ (α'.1 i).1 := by
            ext i; simp [Finsupp.single_apply, eq_comm, α', strandSubOne]
          rw [hexp]
          change MvPolynomial.monomial _ ((α.1 j).1 : K) = _
          rfl
        let S' : Set.powersetCard (Fin d) (b + 1) := powersetInsert S hjS
        let eS' := Set.powersetCard.ofFinEmbEquiv.symm S'
        obtain ⟨t₀, ht₀⟩ := exists_orderEmbOfFin_eq S' (Finset.mem_insert_self j S.1)
        have hw_eq : strandWedgeE K d b j ((Pi.basisFun K (Fin d)).exteriorPower b S) =
            ((-1 : K) ^ t₀.1) • (Pi.basisFun K (Fin d)).exteriorPower (b + 1) S' := by
          have herase : S'.1.erase (eS' t₀) = S.1 := by
            dsimp only [eS']; rw [ht₀]
            dsimp only [S', powersetInsert]; exact Finset.erase_insert hjS
          have heq_b : exteriorPower.ιMulti K b (fun s ↦ Pi.single (eS' (t₀.succAbove s)) (1 : K)) =
              (Pi.basisFun K (Fin d)).exteriorPower b S := by
            have h1 := extBasis_erase_eq (K := K) S' t₀
            have hS_sub : powersetErase S' (orderEmb_mem S' t₀) = S := Subtype.ext herase
            dsimp only [eS']
            simpa [hS_sub] using h1
          rw [← heq_b, strandWedgeE_ιMulti, exteriorPower.basis_apply, exteriorPower.ιMulti_family]
          have hcons : Fin.cons (α := fun _ ↦ Fin d → K) (Pi.single j (1 : K))
              (fun s ↦ Pi.single (eS' (t₀.succAbove s)) 1) =
              Fin.cons (α := fun _ ↦ Fin d → K) ((Pi.basisFun K (Fin d) ∘ eS') t₀)
                ((Pi.basisFun K (Fin d) ∘ eS') ∘ t₀.succAbove) := by
            funext u; refine Fin.cases (by simp [eS', ht₀, Pi.basisFun_apply]) (fun s ↦ by
              simp [Pi.basisFun_apply]) u
          rw [hcons, ιMulti_cons_succAbove K (Pi.basisFun K (Fin d) ∘ eS') t₀]
        rw [hpd_eq, hw_eq, ← TensorProduct.smul_tmul', TensorProduct.tmul_smul, map_smul, map_smul,
          map_smul, map_smul, ← strandBasis_apply K p d (b + 1) α' S']
        have hμ_same : ∀ i : Fin d, strandMultiDeg α' S' i = strandMultiDeg α S i := fun i ↦ by
          simp only [strandMultiDeg, α', strandSubOne, S', powersetInsert, Finset.mem_insert]
          by_cases hij : i = j
          · subst hij; simp [hjS]; omega
          · simp [hij]
        have hA_eq : (Finset.univ.filter fun i : Fin d ↦
              0 < strandMultiDeg α' S' i ∧ strandMultiDeg α' S' i < p) =
            (Finset.univ.filter fun i : Fin d ↦
              0 < strandMultiDeg α S i ∧ strandMultiDeg α S i < p) := by
          ext i; simp [hμ_same i]
        have hA' : (Finset.univ.filter fun i : Fin d ↦
            0 < strandMultiDeg α' S' i ∧ strandMultiDeg α' S' i < p).Nonempty := by
          rwa [hA_eq]
        rw [strandDiffHomotopy, Basis.constr_basis]
        simp only [hA', ↓reduceDIte]
        have hj0_eq : (Finset.univ.filter fun i : Fin d ↦
            0 < strandMultiDeg α' S' i ∧ strandMultiDeg α' S' i < p).min' hA' = j₀ := by
          congr 1
        rw [hj0_eq, hμ_same j₀, smul_smul, smul_smul, smul_smul, smul_smul]
        congr 1; ring
  refine ⟨?_, ?_, ?_⟩
  · intro α S hA
    let j₀ := (Finset.univ.filter fun i : Fin d ↦
      0 < strandMultiDeg α S i ∧ strandMultiDeg α S i < p).min' hA
    have hj₀_mem := Finset.min'_mem _ hA
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj₀_mem
    rw [hdiff_on_basis 0 hp_pos α S hA,
      (strandDiff_anticomm_contractStep K p d j₀).1 hp_pos α S, smul_smul,
      inv_mul_cancel₀ (hcast_ne _ hj₀_mem.1 hj₀_mem.2), one_smul]
  · intro r hrp α S hA
    let j₀ := (Finset.univ.filter fun i : Fin d ↦
      0 < strandMultiDeg α S i ∧ strandMultiDeg α S i < p).min' hA
    have hj₀_mem := Finset.min'_mem _ hA
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj₀_mem
    rw [hdiff_on_basis (r + 1) hrp α S hA]
    have hfirst : strandDiffHomotopy K p d r (by omega) (strandBasis K p d (r + 1) (α, S)) =
        ((strandMultiDeg α S j₀ : K)⁻¹) •
          strandDiffContractStep K p d r (by omega) j₀ (strandBasis K p d (r + 1) (α, S)) := by
      rw [strandDiffHomotopy, Basis.constr_basis]; simp only [hA, ↓reduceDIte, j₀]
    rw [hfirst, map_smul, ← smul_add,
      (strandDiff_anticomm_contractStep K p d j₀).2.1 r hrp α S, smul_smul,
      inv_mul_cancel₀ (hcast_ne _ hj₀_mem.1 hj₀_mem.2), one_smul]
  · intro hp2 α S
    have hα0 : ∀ i : Fin d, (α.1 i).1 = 0 := fun i ↦ by
      have hle : (α.1 i).1 ≤ ∑ j : Fin d, (α.1 j).1 :=
        Finset.single_le_sum (f := fun j : Fin d ↦ (α.1 j).1) (fun _ _ ↦ Nat.zero_le _)
          (Finset.mem_univ i)
      have hs := α.2; simp at hs; omega
    have hA : (Finset.univ.filter fun i : Fin d ↦
        0 < strandMultiDeg α S i ∧ strandMultiDeg α S i < p).Nonempty := by
      have hS_ne : S.1.Nonempty := Finset.card_pos.mp (by rw [powersetCard_card S]; omega)
      obtain ⟨i, hi⟩ := hS_ne
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, by
        simp only [strandMultiDeg, hα0 i, zero_add, hi, ↓reduceIte]; omega⟩⟩
    obtain ⟨m, rfl⟩ : ∃ m, p = m + 1 := ⟨p - 1, (Nat.sub_add_cancel hp_pos).symm⟩
    let j₀ := (Finset.univ.filter fun i : Fin d ↦
      0 < strandMultiDeg α S i ∧ strandMultiDeg α S i < m + 1).min' hA
    have hj₀_mem := Finset.min'_mem _ hA
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj₀_mem
    change strandDiff K (m + 1) d m (Nat.lt_succ_self m)
      (strandDiffHomotopy K (m + 1) d m (Nat.lt_succ_self m)
        (strandBasis K (m + 1) d (m + 1) (α, S))) = _
    have hfirst : strandDiffHomotopy K (m + 1) d m (Nat.lt_succ_self m)
        (strandBasis K (m + 1) d (m + 1) (α, S)) =
        ((strandMultiDeg α S j₀ : K)⁻¹) •
          strandDiffContractStep K (m + 1) d m (Nat.lt_succ_self m) j₀
            (strandBasis K (m + 1) d (m + 1) (α, S)) := by
      rw [strandDiffHomotopy, Basis.constr_basis]; simp only [hA, ↓reduceDIte, j₀]
    rw [hfirst, map_smul]
    have hstep := (strandDiff_anticomm_contractStep K (m + 1) d j₀).2.2 hp_pos α S
    change strandDiff K (m + 1) d m (Nat.lt_succ_self m)
      (strandDiffContractStep K (m + 1) d m (Nat.lt_succ_self m) j₀
        (strandBasis K (m + 1) d (m + 1) (α, S))) = _ at hstep
    rw [hstep, smul_smul, inv_mul_cancel₀ (hcast_ne _ hj₀_mem.1 hj₀_mem.2), one_smul]

/-- **Koszul exactness, Cartier cohomology, and bicomplex identities on `N_b`**
(`results/half-spin-oddp-cartier-check.md` §§2.1–2.2, `69a5c3c`):
in prime characteristic `p`, on the degree-`p` strand `N_b = S^{p-b}(K^d) ⊗ Λ^b(K^d)`:
1. `κ_b` and `d_b` are `u`-equivariant for every `u : End_K(K^d)`.
2. `κ² = 0`, `d² = 0`, and `dκ + κd = 0` in every degree `b`.
3. Koszul exactness: `ker κ_b = im κ_{b+1}` for `1 ≤ b < p`, `κ_p` is injective, `κ_1` is
   surjective.
4. Cartier cohomology: `ker d_0 = span{X_i^p}` (dimension `d`), `dim (ker d_1 / im d_0) = d`, and
   `ker d_b = im d_{b-1}` for `2 ≤ b < p`, `im d_{p-1} = ⊤`. -/
theorem degPStrand_koszul_and_cartier (p : ℕ) [Fact p.Prime] [CharP K p]
    (d : ℕ) (u : Module.End K (Fin d → K)) :
    (∀ b (hb : 1 ≤ b) (hbp : b ≤ p) x,
      strandKappa K p d b hb hbp (strandAct K u b x) =
        strandAct K u (b - 1) (strandKappa K p d b hb hbp x)) ∧
    (∀ b (hbp : b < p) x,
      strandDiff K p d b hbp (strandAct K u b x) =
        strandAct K u (b + 1) (strandDiff K p d b hbp x)) ∧
    (∀ b (hb : 1 ≤ b) (hbp : b < p),
      LinearMap.ker (strandKappa K p d b hb (le_of_lt hbp)) =
        LinearMap.range ((degPStrandCongr K (Nat.add_sub_cancel b 1)).toLinearMap.comp
          (strandKappa K p d (b + 1) (by omega) hbp))) ∧
    (LinearMap.ker (strandKappa K p d p (by have := (Fact.out : p.Prime).pos; omega) (le_refl p)) =
      ⊥) ∧
    (LinearMap.range (strandKappa K p d 1 (le_refl 1) (Fact.out : p.Prime).pos) = ⊤) ∧
    (finrank K (LinearMap.ker (strandDiff K p d 0 (Fact.out : p.Prime).pos)) = d) ∧
    (∀ b (hb : 2 ≤ b) (hbp : b < p),
      LinearMap.ker (strandDiff K p d b hbp) =
        LinearMap.range ((degPStrandCongr K
          (Nat.sub_add_cancel (by omega : 1 ≤ b))).toLinearMap.comp
          (strandDiff K p d (b - 1) (by omega)))) ∧
    (LinearMap.range ((degPStrandCongr K
        (Nat.sub_add_cancel (Fact.out : p.Prime).pos)).toLinearMap.comp
      (strandDiff K p d (p - 1) (by have := (Fact.out : p.Prime).pos; omega))) = ⊤) ∧
    (∀ b (hbp : b < p), strandT K p d b hbp ∘ₗ strandT K p d b hbp = 0) := by
  have hp_prime : p.Prime := Fact.out
  have hp_pos : 0 < p := hp_prime.pos
  have hp2 : 2 ≤ p := hp_prime.two_le
  have hkap_hom := strandKappa_homotopy_eq_id K p d hp_pos
  have hdiff_hom := strandDiff_preserves_multiDeg_homotopy K p d
  refine ⟨fun b hb hbp x ↦ strandKappa_equivariant K p d b hb hbp u x,
    fun b hbp x ↦ strandDiff_equivariant K p d b hbp u x, ?_, ?_, ?_, ?_, ?_, ?_,
    fun b hbp ↦ strandT_sq K p d b hbp⟩
  · intro b hb hbp
    apply le_antisymm
    · intro x hx
      have h1 := LinearMap.congr_fun (hkap_hom.2.1 b hb hbp) x
      simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
        LinearMap.id_apply, LinearMap.mem_ker.mp hx, map_zero, add_zero] at h1
      exact ⟨strandKappaHomotopy K p d b hp_pos hbp x, h1⟩
    · rintro _ ⟨y, rfl⟩
      exact LinearMap.mem_ker.mpr (LinearMap.congr_fun (strandKappa_sq K p d b hb hbp) y)
  · rw [LinearMap.ker_eq_bot']
    intro x hx
    have h1 := LinearMap.congr_fun hkap_hom.2.2 x
    simp only [LinearMap.comp_apply, LinearMap.id_apply, hx, map_zero] at h1
    exact h1.symm
  · rw [LinearMap.range_eq_top]
    intro y
    exact ⟨strandKappaHomotopy K p d 0 hp_pos hp_pos y, LinearMap.congr_fun hkap_hom.1 y⟩
  · -- `ker d_0` is spanned by the `d` pure `p`-th power basis vectors `X_j^p ⊗ 1`.
    let S0 : Set.powersetCard (Fin d) 0 := ⟨∅, Finset.card_empty⟩
    let αPure (j : Fin d) : {α : Fin d → Fin (p - 0 + 1) // ∑ i : Fin d, (α i).1 = p - 0} :=
      ⟨fun i ↦ ⟨if i = j then p else 0, by split_ifs <;> omega⟩, by
        simp [Finset.sum_ite_eq']⟩
    let pureVec (j : Fin d) : DegPStrand K p d 0 := strandBasis K p d 0 (αPure j, S0)
    have hpure_mem : ∀ j : Fin d,
        pureVec j ∈ LinearMap.ker (strandDiff K p d 0 hp_pos) := fun j ↦ by
      rw [LinearMap.mem_ker]; dsimp only [pureVec]
      rw [strandBasis_apply, strandDiff, LinearMap.coe_sum, Finset.sum_apply]
      refine Finset.sum_eq_zero fun l _ ↦ ?_
      simp only [TensorProduct.map_tmul]
      have hpd0 : strandPderiv K p d 0 l (polyDegBasis K d (p - 0) (αPure j)) = 0 :=
          Subtype.ext <| by
        change MvPolynomial.pderiv l (polyDegBasis K d (p - 0) (αPure j)).1 = 0
        rw [polyDegBasis_val, MvPolynomial.pderiv_monomial]
        by_cases hlj : l = j
        · subst hlj; simp [αPure]
        · simp [αPure, hlj]
      rw [hpd0, TensorProduct.zero_tmul]
    have hker_eq : LinearMap.ker (strandDiff K p d 0 hp_pos) =
        Submodule.span K (Set.range pureVec) := by
      apply le_antisymm
      · intro x hx
        have hrepr := ((strandBasis K p d 0).sum_repr x).symm
        have hhd : strandDiffHomotopy K p d 0 hp_pos (strandDiff K p d 0 hp_pos x) = 0 := by
          rw [LinearMap.mem_ker.mp hx, map_zero]
        have hdiff_zero :
            ∀ (α : {α : Fin d → Fin (p - 0 + 1) // ∑ i : Fin d, (α i).1 = p - 0})
              (S : Set.powersetCard (Fin d) 0),
            (¬ (Finset.univ.filter fun i : Fin d ↦
              0 < strandMultiDeg α S i ∧ strandMultiDeg α S i < p).Nonempty) →
            ∃ j : Fin d, (α, S) = (αPure j, S0) := fun α S hnot ↦ by
          have hS_eq : S = S0 := Subtype.ext (Finset.card_eq_zero.mp (powersetCard_card S))
          have h0p : ∀ i : Fin d, (α.1 i).1 = 0 ∨ (α.1 i).1 = p := fun i ↦ by
            have hle : (α.1 i).1 ≤ p := by
              have h1 : (α.1 i).1 ≤ ∑ l : Fin d, (α.1 l).1 :=
                Finset.single_le_sum (f := fun l : Fin d ↦ (α.1 l).1)
                  (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
              rw [α.2] at h1; exact h1
            by_contra hne; push Not at hne
            apply hnot
            refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_⟩⟩
            have hμ : strandMultiDeg α S i = (α.1 i).1 := by
              simp [strandMultiDeg, hS_eq, S0]
            rw [hμ]; omega
          have hex : ∃ j : Fin d, (α.1 j).1 = p := by
            by_contra hall; push Not at hall
            have h0 : ∀ i : Fin d, (α.1 i).1 = 0 := fun i ↦ (h0p i).resolve_right (hall i)
            have hsum := α.2; simp [h0] at hsum; omega
          obtain ⟨j, hj⟩ := hex
          refine ⟨j, Prod.ext (Subtype.ext (funext fun i ↦ Fin.ext ?_)) hS_eq⟩
          by_cases hij : i = j
          · subst hij; simp [αPure, hj]
          · simp only [αPure, hij, ↓reduceIte]
            rcases h0p i with h0 | hp_i
            · exact h0
            · exfalso
              have hsum := α.2
              rw [← Finset.add_sum_erase (f := fun l : Fin d ↦ (α.1 l).1) _
                (Finset.mem_univ j), hj] at hsum
              have hle : (α.1 i).1 ≤ ∑ l ∈ Finset.univ.erase j, (α.1 l).1 :=
                Finset.single_le_sum (f := fun l : Fin d ↦ (α.1 l).1) (fun _ _ ↦ Nat.zero_le _)
                  (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩)
              omega
        let isGood := fun idx : {α : Fin d → Fin (p - 0 + 1) // ∑ i : Fin d, (α i).1 = p - 0} ×
            Set.powersetCard (Fin d) 0 ↦
          (Finset.univ.filter fun i : Fin d ↦
            0 < strandMultiDeg idx.1 idx.2 i ∧ strandMultiDeg idx.1 idx.2 i < p).Nonempty
        have hhd_eval : strandDiffHomotopy K p d 0 hp_pos (strandDiff K p d 0 hp_pos x) =
            ∑ idx ∈ Finset.univ.filter isGood,
              ((strandBasis K p d 0).repr x idx) • strandBasis K p d 0 idx := by
          conv_lhs => rw [hrepr]
          rw [map_sum, map_sum, ← Finset.sum_filter_add_sum_filter_not Finset.univ isGood]
          have hpart1 : ∑ idx ∈ Finset.univ.filter isGood,
              strandDiffHomotopy K p d 0 hp_pos (strandDiff K p d 0 hp_pos
                (((strandBasis K p d 0).repr x idx) • strandBasis K p d 0 idx)) =
              ∑ idx ∈ Finset.univ.filter isGood,
                ((strandBasis K p d 0).repr x idx) • strandBasis K p d 0 idx :=
            Finset.sum_congr rfl fun idx hidx ↦ by
              rw [map_smul, map_smul, hdiff_hom.1 idx.1 idx.2 (Finset.mem_filter.mp hidx).2]
          have hpart2 : ∑ idx ∈ Finset.univ.filter (fun idx ↦ ¬ isGood idx),
              strandDiffHomotopy K p d 0 hp_pos (strandDiff K p d 0 hp_pos
                (((strandBasis K p d 0).repr x idx) • strandBasis K p d 0 idx)) = 0 :=
            Finset.sum_eq_zero fun idx hidx ↦ by
              obtain ⟨j, hj⟩ := hdiff_zero idx.1 idx.2 (Finset.mem_filter.mp hidx).2
              rw [map_smul, map_smul, show strandBasis K p d 0 idx = pureVec j from
                congrArg (strandBasis K p d 0) hj, LinearMap.mem_ker.mp (hpure_mem j),
                map_zero, smul_zero]
          rw [hpart1, hpart2, add_zero]
        rw [hhd_eval] at hhd
        have hzero_coeff : ∀ idx, isGood idx → (strandBasis K p d 0).repr x idx = 0 :=
          fun idx hA ↦ by
            have hlin := Fintype.linearIndependent_iff.mp (strandBasis K p d 0).linearIndependent
            have hsum0 : ∑ q, (if isGood q then (strandBasis K p d 0).repr x q else 0) •
                strandBasis K p d 0 q = 0 := by
              rw [← hhd, Finset.sum_filter]
              refine Finset.sum_congr rfl fun q _ ↦ ?_
              split_ifs <;> simp
            simpa [hA] using hlin _ hsum0 idx
        rw [hrepr]
        refine Submodule.sum_mem _ fun idx _ ↦ ?_
        by_cases hA : isGood idx
        · rw [hzero_coeff idx hA, zero_smul]; exact zero_mem _
        · obtain ⟨j, hj⟩ := hdiff_zero idx.1 idx.2 hA
          rw [show strandBasis K p d 0 idx = pureVec j from congrArg (strandBasis K p d 0) hj]
          exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
      · rw [Submodule.span_le]; rintro _ ⟨j, rfl⟩; exact hpure_mem j
    have hpure_li : LinearIndependent K pureVec := by
      have hinj : Function.Injective (fun j : Fin d ↦ (αPure j, S0)) := fun j₁ j₂ h ↦ by
        have hα := congrArg (fun q : _ × _ ↦ (q.1.1 j₁).1) h
        dsimp [αPure] at hα
        by_contra hne; simp [hne] at hα; omega
      exact (strandBasis K p d 0).linearIndependent.comp _ hinj
    rw [hker_eq, finrank_span_eq_card hpure_li, Fintype.card_fin]
  · intro b hb hbp
    obtain ⟨r, rfl⟩ : ∃ r, b = r + 1 := ⟨b - 1, (Nat.sub_add_cancel (by omega)).symm⟩
    apply le_antisymm
    · intro x hx
      have hA_all :
          ∀ (α : {α : Fin d → Fin (p - (r + 1) + 1) // ∑ i : Fin d, (α i).1 = p - (r + 1)})
            (S : Set.powersetCard (Fin d) (r + 1)),
          (Finset.univ.filter fun i : Fin d ↦
            0 < strandMultiDeg α S i ∧ strandMultiDeg α S i < p).Nonempty := fun α S ↦ by
        have hS2 : 2 ≤ S.1.card := by rw [powersetCard_card S]; omega
        obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp (by omega : 1 < S.1.card)
        refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_, ?_⟩⟩
        · simp only [strandMultiDeg, hi, ↓reduceIte]; omega
        · have hsum := sum_strandMultiDeg (le_of_lt hbp) α S
          have hpos_j : 1 ≤ strandMultiDeg α S j := by
            simp only [strandMultiDeg, hj, ↓reduceIte]; omega
          have hle : strandMultiDeg α S i + strandMultiDeg α S j ≤
              ∑ l : Fin d, strandMultiDeg α S l := by
            rw [← Finset.add_sum_erase (f := fun l : Fin d ↦ strandMultiDeg α S l) _
              (Finset.mem_univ i)]
            have h2 : strandMultiDeg α S j ≤ ∑ l ∈ Finset.univ.erase i, strandMultiDeg α S l :=
              Finset.single_le_sum (f := fun l : Fin d ↦ strandMultiDeg α S l)
                (fun _ _ ↦ Nat.zero_le _) (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)
            omega
          omega
      have hhom : (strandDiff K p d r (by omega)).comp (strandDiffHomotopy K p d r (by omega)) +
          (strandDiffHomotopy K p d (r + 1) hbp).comp (strandDiff K p d (r + 1) hbp) =
          LinearMap.id := by
        apply (strandBasis K p d (r + 1)).ext; rintro ⟨α, S⟩
        exact hdiff_hom.2.1 r hbp α S (hA_all α S)
      have hx' := LinearMap.congr_fun hhom x
      simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply,
        LinearMap.mem_ker.mp hx, map_zero, add_zero] at hx'
      exact ⟨strandDiffHomotopy K p d r (by omega) x, hx'⟩
    · rintro _ ⟨y, rfl⟩
      exact LinearMap.mem_ker.mpr (LinearMap.congr_fun (strandDiff_sq K p d r hbp) y)
  · rw [LinearMap.range_eq_top]
    intro y
    refine ⟨strandDiffHomotopy K p d (p - 1) (by omega)
      ((degPStrandCongr K (Nat.sub_add_cancel hp_pos).symm) y), ?_⟩
    have hlin : ((degPStrandCongr K (Nat.sub_add_cancel hp_pos)).toLinearMap.comp
        ((strandDiff K p d (p - 1) (by omega)).comp
          ((strandDiffHomotopy K p d (p - 1) (by omega)).comp
            (degPStrandCongr K (Nat.sub_add_cancel hp_pos).symm).toLinearMap))) = LinearMap.id := by
      apply (strandBasis K p d p).ext; rintro ⟨α, S⟩
      exact hdiff_hom.2.2 hp2 α S
    exact LinearMap.congr_fun hlin y

/-- **Cartier `H^1_dR` dimension**: `dim (ker d_1 / im d_0) = d` in prime characteristic `p`
(`results/half-spin-oddp-cartier-check.md` §2.1, `69a5c3c`). -/
theorem degPStrand_cartier_H1_finrank (p : ℕ) [Fact p.Prime] [CharP K p] (d : ℕ) :
    have hp1 : 1 < p := (Fact.out : p.Prime).one_lt
    have hp0 : 0 < p := (Fact.out : p.Prime).pos
    finrank K (LinearMap.ker (strandDiff K p d 1 hp1) ⧸
      (LinearMap.range (strandDiff K p d 0 hp0)).comap
        (LinearMap.ker (strandDiff K p d 1 hp1)).subtype) = d := by
  intro hp1 hp0
  have hdiff_hom := strandDiff_preserves_multiDeg_homotopy K p d
  let S1 (j : Fin d) : Set.powersetCard (Fin d) 1 := ⟨{j}, Finset.card_singleton j⟩
  let α1 (j : Fin d) : {α : Fin d → Fin (p - 1 + 1) // ∑ i : Fin d, (α i).1 = p - 1} :=
    ⟨fun i ↦ ⟨if i = j then p - 1 else 0, by split_ifs <;> omega⟩, by simp [Finset.sum_ite_eq']⟩
  let cart1 (j : Fin d) : DegPStrand K p d 1 := strandBasis K p d 1 (α1 j, S1 j)
  have hcart1_ker : ∀ j : Fin d, cart1 j ∈ LinearMap.ker (strandDiff K p d 1 hp1) := fun j ↦ by
    rw [LinearMap.mem_ker]; dsimp only [cart1]
    rw [strandBasis_apply, strandDiff, LinearMap.coe_sum, Finset.sum_apply]
    refine Finset.sum_eq_zero fun l _ ↦ ?_
    simp only [TensorProduct.map_tmul]
    by_cases hlj : l = j
    · subst hlj
      have hw0 : strandWedgeE K d 1 l ((Pi.basisFun K (Fin d)).exteriorPower 1 (S1 l)) = 0 := by
        rw [exteriorPower.basis_apply, exteriorPower.ιMulti_family, strandWedgeE_ιMulti]
        have he0 : Set.powersetCard.ofFinEmbEquiv.symm (S1 l) (0 : Fin 1) = l := by
          have hm := orderEmb_mem (S1 l) (0 : Fin 1)
          simpa [S1] using hm
        exact (exteriorPower.ιMulti K 2).map_eq_zero_of_eq _ (i := 0) (j := 1)
          (by simp [Pi.basisFun_apply, he0]) (Fin.zero_ne_one (n := 0))
      rw [hw0, TensorProduct.tmul_zero]
    · have hpd0 : strandPderiv K p d 1 l (polyDegBasis K d (p - 1) (α1 j)) = 0 := Subtype.ext <| by
        change MvPolynomial.pderiv l (polyDegBasis K d (p - 1) (α1 j)).1 = 0
        rw [polyDegBasis_val, MvPolynomial.pderiv_monomial]; simp [α1, hlj]
      rw [hpd0, TensorProduct.zero_tmul]
  have hnotA_iff : ∀ (α : {α : Fin d → Fin (p - 1 + 1) // ∑ i : Fin d, (α i).1 = p - 1})
      (S : Set.powersetCard (Fin d) 1),
      (¬ (Finset.univ.filter fun i : Fin d ↦
        0 < strandMultiDeg α S i ∧ strandMultiDeg α S i < p).Nonempty) ↔
      ∃ j : Fin d, (α, S) = (α1 j, S1 j) := fun α S ↦ by
    constructor
    · intro hnot
      obtain ⟨j, hj⟩ := Finset.card_eq_one.mp (powersetCard_card S)
      have h0p : ∀ i : Fin d, strandMultiDeg α S i = 0 ∨ strandMultiDeg α S i = p := fun i ↦ by
        have hle : strandMultiDeg α S i ≤ p := by
          have h1 : strandMultiDeg α S i ≤ ∑ l : Fin d, strandMultiDeg α S l :=
            Finset.single_le_sum (f := fun l : Fin d ↦ strandMultiDeg α S l)
              (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
          rw [sum_strandMultiDeg (le_of_lt hp1) α S] at h1; exact h1
        by_contra hne; push Not at hne
        exact hnot ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, by omega⟩⟩
      have hμj : strandMultiDeg α S j = p :=
        (h0p j).resolve_left (by
          simp only [strandMultiDeg, hj, Finset.mem_singleton, ↓reduceIte]; omega)
      refine ⟨j, Prod.ext (Subtype.ext (funext fun i ↦ Fin.ext ?_)) (Subtype.ext hj)⟩
      by_cases hij : i = j
      · subst hij
        simp only [strandMultiDeg, hj, Finset.mem_singleton, ↓reduceIte] at hμj
        simp only [α1, ↓reduceIte]; omega
      · simp only [α1, hij, ↓reduceIte]
        have hμi : strandMultiDeg α S i = 0 := by
          rcases h0p i with h0 | hpi
          · exact h0
          · exfalso
            have hsum := sum_strandMultiDeg (le_of_lt hp1) α S
            rw [← Finset.add_sum_erase (f := fun l : Fin d ↦ strandMultiDeg α S l) _
              (Finset.mem_univ j), hμj] at hsum
            have hle : strandMultiDeg α S i ≤ ∑ l ∈ Finset.univ.erase j, strandMultiDeg α S l :=
              Finset.single_le_sum (f := fun l : Fin d ↦ strandMultiDeg α S l)
                (fun _ _ ↦ Nat.zero_le _) (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩)
            omega
        simp only [strandMultiDeg, hj, Finset.mem_singleton, hij, ↓reduceIte, add_zero] at hμi
        exact hμi
    · rintro ⟨j, hEq⟩ ⟨i, hi⟩
      have hα := congrArg Prod.fst hEq
      have hS := congrArg Prod.snd hEq
      subst hα; subst hS
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, strandMultiDeg, α1, S1,
        Finset.mem_singleton] at hi
      by_cases hij : i = j
      · subst hij; simp at hi; omega
      · simp [hij] at hi
  let isGood1 := fun idx : {α : Fin d → Fin (p - 1 + 1) // ∑ i : Fin d, (α i).1 = p - 1} ×
      Set.powersetCard (Fin d) 1 ↦
    (Finset.univ.filter fun i : Fin d ↦
      0 < strandMultiDeg idx.1 idx.2 i ∧ strandMultiDeg idx.1 idx.2 i < p).Nonempty
  let goodSpan : Submodule K (DegPStrand K p d 1) :=
    Submodule.span K ((strandBasis K p d 1) '' {idx | isGood1 idx})
  have him_le_good : LinearMap.range (strandDiff K p d 0 hp0) ≤ goodSpan := by
    rintro _ ⟨x, rfl⟩
    rw [← (strandBasis K p d 0).sum_repr x, map_sum]
    refine Submodule.sum_mem _ fun ⟨α, S⟩ _ ↦ ?_
    rw [map_smul]
    refine Submodule.smul_mem _ _ ?_
    rw [strandBasis_apply, strandDiff, LinearMap.coe_sum, Finset.sum_apply]
    refine Submodule.sum_mem _ fun j _ ↦ ?_
    simp only [TensorProduct.map_tmul]
    by_cases hαj : (α.1 j).1 = 0 ∨ (α.1 j).1 = p
    · have hpd0 : strandPderiv K p d 0 j (polyDegBasis K d (p - 0) α) = 0 := Subtype.ext <| by
        change MvPolynomial.pderiv j (polyDegBasis K d (p - 0) α).1 = 0
        rw [polyDegBasis_val, MvPolynomial.pderiv_monomial]
        rcases hαj with h0 | hpj
        · simp [h0]
        · simp [hpj]
      rw [hpd0, TensorProduct.zero_tmul]; exact zero_mem _
    · push Not at hαj
      have hposj : 0 < (α.1 j).1 := Nat.pos_of_ne_zero hαj.1
      have hle_j : (α.1 j).1 ≤ p := by
        have h1 : (α.1 j).1 ≤ ∑ l : Fin d, (α.1 l).1 :=
          Finset.single_le_sum (f := fun l : Fin d ↦ (α.1 l).1) (fun _ _ ↦ Nat.zero_le _)
            (Finset.mem_univ j)
        rw [α.2] at h1; exact h1
      have hS0 : S.1 = ∅ := Finset.card_eq_zero.mp (powersetCard_card S)
      let α' := strandSubOne hp0 α j hposj
      have hpd_eq : strandPderiv K p d 0 j (polyDegBasis K d (p - 0) α) =
          ((α.1 j).1 : K) • polyDegBasis K d (p - 1) α' := Subtype.ext <| by
        change MvPolynomial.pderiv j (polyDegBasis K d (p - 0) α).1 =
          ((α.1 j).1 : K) • (polyDegBasis K d (p - 1) α').1
        rw [polyDegBasis_val, polyDegBasis_val, MvPolynomial.pderiv_monomial,
          MvPolynomial.smul_monomial, smul_eq_mul, one_mul, mul_one]
        have hexp :
            (Finsupp.equivFunOnFinite.symm fun i : Fin d ↦ (α.1 i).1) - Finsupp.single j 1 =
              Finsupp.equivFunOnFinite.symm fun i : Fin d ↦ (α'.1 i).1 := by
          ext i; simp [Finsupp.single_apply, eq_comm, α', strandSubOne]
        rw [hexp]
        change MvPolynomial.monomial _ ((α.1 j).1 : K) = _
        rfl
      have hw_eq : strandWedgeE K d 0 j ((Pi.basisFun K (Fin d)).exteriorPower 0 S) =
          (Pi.basisFun K (Fin d)).exteriorPower 1 (S1 j) := by
        have h1 := strandWedgeE_extBasis_of_lt (K := K) S j (by simp [hS0])
        have hS1 : powersetInsert S (by simp [hS0] : j ∉ S.1) = S1 j := by
          apply Subtype.ext; simp [powersetInsert, S1, hS0]
        simpa [hS1] using h1
      rw [hpd_eq, hw_eq, ← TensorProduct.smul_tmul', ← strandBasis_apply K p d 1 α' (S1 j)]
      refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨(α', S1 j), ?_, rfl⟩)
      refine ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, ?_⟩⟩
      simp only [strandMultiDeg, α', strandSubOne, S1, Finset.mem_singleton, ↓reduceIte]; omega
  let toKer : (Fin d → K) →ₗ[K] LinearMap.ker (strandDiff K p d 1 hp1) :=
    { toFun := fun c ↦ ⟨∑ j : Fin d, c j • cart1 j,
        Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (hcart1_ker j)⟩
      map_add' := fun c₁ c₂ ↦ Subtype.ext <| by
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, Submodule.coe_add]
      map_smul' := fun r c ↦ Subtype.ext <| by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, SetLike.val_smul,
          Finset.smul_sum, mul_smul] }
  let φ : (Fin d → K) →ₗ[K] (LinearMap.ker (strandDiff K p d 1 hp1) ⧸
      (LinearMap.range (strandDiff K p d 0 hp0)).comap
        (LinearMap.ker (strandDiff K p d 1 hp1)).subtype) :=
    ((LinearMap.range (strandDiff K p d 0 hp0)).comap
      (LinearMap.ker (strandDiff K p d 1 hp1)).subtype).mkQ.comp toKer
  have hφ_bij : Function.Bijective φ := by
    constructor
    · rw [injective_iff_map_eq_zero]
      intro c hc
      have hmem : ∑ j : Fin d, c j • cart1 j ∈ LinearMap.range (strandDiff K p d 0 hp0) := by
        have hq : Submodule.Quotient.mk (p := (LinearMap.range (strandDiff K p d 0 hp0)).comap
            (LinearMap.ker (strandDiff K p d 1 hp1)).subtype) (toKer c) = 0 := hc
        exact (Submodule.Quotient.mk_eq_zero ((LinearMap.range (strandDiff K p d 0 hp0)).comap
            (LinearMap.ker (strandDiff K p d 1 hp1)).subtype)).mp hq
      have hgood : ∑ j : Fin d, c j • cart1 j ∈ goodSpan := him_le_good hmem
      have hdisj : Disjoint (Submodule.span K (Set.range cart1)) goodSpan := by
        have hcart_eq : Set.range cart1 = (strandBasis K p d 1) '' {idx | ¬ isGood1 idx} := by
          ext v; simp only [Set.mem_range, Set.mem_image, Set.mem_ofPred_eq]
          constructor
          · rintro ⟨j, rfl⟩; exact ⟨(α1 j, S1 j), fun h ↦ ((hnotA_iff _ _).mpr ⟨j, rfl⟩) h, rfl⟩
          · rintro ⟨⟨α, S⟩, hnot, rfl⟩
            obtain ⟨j, hj⟩ := (hnotA_iff α S).mp hnot
            exact ⟨j, congrArg (strandBasis K p d 1) hj.symm⟩
        rw [hcart_eq]
        exact (strandBasis K p d 1).linearIndependent.disjoint_span_image
          (Set.disjoint_left.mpr fun _ h1 h2 ↦ h1 h2)
      have h0 : ∑ j : Fin d, c j • cart1 j = 0 :=
        Submodule.disjoint_def.mp hdisj _
          (Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩))
          hgood
      have hli : LinearIndependent K cart1 := by
        have hinj : Function.Injective (fun j : Fin d ↦ (α1 j, S1 j)) := fun j₁ j₂ h ↦ by
          have hS := congrArg (fun q : _ × _ ↦ q.2.1) h
          dsimp [S1] at hS
          exact Finset.singleton_injective hS
        exact (strandBasis K p d 1).linearIndependent.comp _ hinj
      funext j
      exact Fintype.linearIndependent_iff.mp hli c h0 j
    · intro q
      rcases Submodule.Quotient.mk_surjective _ q with ⟨⟨x, hx⟩, rfl⟩
      refine ⟨fun j ↦ (strandBasis K p d 1).repr x (α1 j, S1 j), ?_⟩
      rw [show φ (fun j ↦ (strandBasis K p d 1).repr x (α1 j, S1 j)) =
        Submodule.Quotient.mk ⟨∑ j : Fin d, (strandBasis K p d 1).repr x (α1 j, S1 j) • cart1 j, _⟩
        from rfl, Submodule.Quotient.eq]
      change (∑ j : Fin d, (strandBasis K p d 1).repr x (α1 j, S1 j) • cart1 j) - x ∈
        LinearMap.range (strandDiff K p d 0 hp0)
      have hsub : x - ∑ j : Fin d, (strandBasis K p d 1).repr x (α1 j, S1 j) • cart1 j =
          strandDiff K p d 0 hp0 (strandDiffHomotopy K p d 0 hp0 x) := by
        have hrepr := ((strandBasis K p d 1).sum_repr x).symm
        have hhd : strandDiffHomotopy K p d 1 hp1 (strandDiff K p d 1 hp1 x) = 0 := by
          rw [LinearMap.mem_ker.mp hx, map_zero]
        have hcalc : strandDiff K p d 0 hp0 (strandDiffHomotopy K p d 0 hp0 x) =
            ∑ idx ∈ Finset.univ.filter isGood1,
              ((strandBasis K p d 1).repr x idx) • strandBasis K p d 1 idx := by
          have hadd0 : strandDiff K p d 0 hp0 (strandDiffHomotopy K p d 0 hp0 x) =
              strandDiff K p d 0 hp0 (strandDiffHomotopy K p d 0 hp0 x) +
              strandDiffHomotopy K p d 1 hp1 (strandDiff K p d 1 hp1 x) := by rw [hhd, add_zero]
          rw [hadd0]
          conv_lhs => rw [hrepr]
          rw [map_sum, map_sum, map_sum, map_sum, ← Finset.sum_add_distrib,
            ← Finset.sum_filter_add_sum_filter_not Finset.univ isGood1]
          have h1 : ∑ idx ∈ Finset.univ.filter isGood1,
              (strandDiff K p d 0 hp0 (strandDiffHomotopy K p d 0 hp0
                (((strandBasis K p d 1).repr x idx) • strandBasis K p d 1 idx)) +
               strandDiffHomotopy K p d 1 hp1 (strandDiff K p d 1 hp1
                (((strandBasis K p d 1).repr x idx) • strandBasis K p d 1 idx))) =
              ∑ idx ∈ Finset.univ.filter isGood1,
                ((strandBasis K p d 1).repr x idx) • strandBasis K p d 1 idx :=
            Finset.sum_congr rfl fun idx hidx ↦ by
              rw [map_smul, map_smul, map_smul, map_smul, ← smul_add,
                hdiff_hom.2.1 0 hp1 idx.1 idx.2 (Finset.mem_filter.mp hidx).2]
          have h2 : ∑ idx ∈ Finset.univ.filter (fun idx ↦ ¬ isGood1 idx),
              (strandDiff K p d 0 hp0 (strandDiffHomotopy K p d 0 hp0
                (((strandBasis K p d 1).repr x idx) • strandBasis K p d 1 idx)) +
               strandDiffHomotopy K p d 1 hp1 (strandDiff K p d 1 hp1
                (((strandBasis K p d 1).repr x idx) • strandBasis K p d 1 idx))) = 0 :=
            Finset.sum_eq_zero fun idx hidx ↦ by
              have hnot := (Finset.mem_filter.mp hidx).2
              obtain ⟨j, hj⟩ := (hnotA_iff idx.1 idx.2).mp hnot
              have hdh : strandDiffHomotopy K p d 0 hp0 (strandBasis K p d 1 idx) = 0 := by
                have hnot' : ¬ (Finset.univ.filter fun i : Fin d ↦
                    0 < strandMultiDeg idx.1 idx.2 i ∧
                      strandMultiDeg idx.1 idx.2 i < p).Nonempty := hnot
                rw [strandDiffHomotopy, Basis.constr_basis]; simp only [hnot', ↓reduceDIte]
              have hcart_eq : strandBasis K p d 1 idx = cart1 j :=
                congrArg (strandBasis K p d 1) hj
              rw [map_smul, map_smul, map_smul, map_smul, hdh, map_zero, smul_zero, hcart_eq,
                LinearMap.mem_ker.mp (hcart1_ker j), map_zero, smul_zero, add_zero]
          rw [h1, h2, add_zero]
        rw [hcalc]
        have hbad : ∑ idx ∈ Finset.univ.filter (fun idx ↦ ¬ isGood1 idx),
            ((strandBasis K p d 1).repr x idx) • strandBasis K p d 1 idx =
            ∑ j : Fin d, ((strandBasis K p d 1).repr x (α1 j, S1 j)) • cart1 j := by
          refine Finset.sum_bij (fun idx hidx ↦ Classical.choose
              ((hnotA_iff idx.1 idx.2).mp (Finset.mem_filter.mp hidx).2))
            (fun _ _ ↦ Finset.mem_univ _)
            (fun idx₁ h₁ idx₂ h₂ heq ↦ by
              have h1 := Classical.choose_spec
                ((hnotA_iff idx₁.1 idx₁.2).mp (Finset.mem_filter.mp h₁).2)
              have h2 := Classical.choose_spec
                ((hnotA_iff idx₂.1 idx₂.2).mp (Finset.mem_filter.mp h₂).2)
              rw [heq] at h1; exact h1.trans h2.symm)
            (fun j _ ↦ by
              have hnot : ¬ isGood1 (α1 j, S1 j) := (hnotA_iff (α1 j) (S1 j)).mpr ⟨j, rfl⟩
              refine ⟨(α1 j, S1 j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot⟩, ?_⟩
              have hspec := Classical.choose_spec ((hnotA_iff (α1 j) (S1 j)).mp hnot)
              have hS := congrArg (fun q : _ × _ ↦ q.2.1) hspec
              dsimp [S1] at hS
              exact (Finset.singleton_injective hS).symm)
            (fun idx hidx ↦ by
              have hspec := Classical.choose_spec
                ((hnotA_iff idx.1 idx.2).mp (Finset.mem_filter.mp hidx).2)
              conv_lhs => rw [show idx = (α1 _, S1 _) from hspec])
        conv_lhs => arg 1; rw [hrepr]
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ isGood1, hbad, add_sub_cancel_right]
      exact ⟨-strandDiffHomotopy K p d 0 hp0 x, by rw [map_neg, ← hsub, neg_sub]⟩
  rw [← (LinearEquiv.ofBijective φ hφ_bij).finrank_eq, finrank_fin_fun]

private lemma strandT_eq_congr_kappa_diff (p d m b : ℕ) (hm : m < p) (hmb : m + 1 = b)
    (hb : 1 ≤ b) (hbp : b ≤ p) (y : DegPStrand K p d m) :
    degPStrandCongr K (by omega : b - 1 = m)
      (strandKappa K p d b hb hbp (degPStrandCongr K hmb (strandDiff K p d m hm y))) =
    strandT K p d m hm y := by
  subst hmb; rfl

private lemma degPStrandCongr_strandAct {p d b₁ b₂ : ℕ} (h : b₁ = b₂)
    (u : Module.End K (Fin d → K)) (x : DegPStrand K p d b₁) :
    degPStrandCongr K h (strandAct K u b₁ x) = strandAct K u b₂ (degPStrandCongr K h x) := by
  subst h; rfl

private lemma strandKappa_range_congr (p d m b : ℕ) (hm : m < p) (hmb : m + 1 = b)
    (hb : 1 ≤ b) (hbp : b ≤ p) :
    LinearMap.range ((degPStrandCongr K (Nat.add_sub_cancel m 1)).toLinearMap.comp
      (strandKappa K p d (m + 1) (by omega) hm)) =
    LinearMap.range ((degPStrandCongr K (by omega : b - 1 = m)).toLinearMap.comp
      (strandKappa K p d b hb hbp)) := by
  subst hmb; rfl

private lemma strandDiff_range_congr (p d m b : ℕ) (hb : 1 ≤ b) (hmb : m = b - 1)
    (hm : m < p) :
    LinearMap.range ((degPStrandCongr K (Nat.sub_add_cancel hb)).toLinearMap.comp
      (strandDiff K p d (b - 1) (by omega))) =
    LinearMap.range ((degPStrandCongr K (by omega : m + 1 = b)).toLinearMap.comp
      (strandDiff K p d m hm)) := by
  subst hmb; rfl

private lemma degPStrand_H_equiv_im_T_abstract {N0 N1 N2 N2' : Type*}
    [AddCommGroup N0] [Module K N0] [AddCommGroup N1] [Module K N1]
    [AddCommGroup N2] [Module K N2] [AddCommGroup N2'] [Module K N2']
    (d0 : N0 →ₗ[K] N1) (d1 : N1 →ₗ[K] N2')
    (κ1 : N1 →ₗ[K] N0) (κ2 : N2 →ₗ[K] N1)
    (T0 : Module.End K N0) (hT0 : T0 = κ1.comp d0)
    (u0 : Module.End K N0) (u1 : Module.End K N1) (u2 : Module.End K N2)
    (hker_d1 : LinearMap.ker d1 = LinearMap.range d0)
    (hker_κ1 : LinearMap.ker κ1 = LinearMap.range κ2)
    (hκ1_eq : ∀ x, κ1 (u1 x) = u0 (κ1 x))
    (hκ2_eq : ∀ x, κ2 (u2 x) = u1 (κ2 x))
    (hker_inv : ∀ x ∈ LinearMap.ker d1, u1 x ∈ LinearMap.ker d1)
    (him_inv : ∀ x ∈ LinearMap.range T0, u0 x ∈ LinearMap.range T0) :
    ∃ e : (LinearMap.ker d1 ⧸ (LinearMap.range κ2).comap (LinearMap.ker d1).subtype) ≃ₗ[K]
        LinearMap.range T0,
      ∀ x, e (Submodule.mapQ _ _ (u1.restrict hker_inv) (by
          rintro ⟨z, hz⟩ ⟨y, hy⟩
          exact ⟨u2 y, by
            change κ2 (u2 y) = u1 z
            rw [hκ2_eq, hy]; rfl⟩) x) =
        (u0.restrict him_inv) (e x) := by
  let kapToIm : LinearMap.ker d1 →ₗ[K] LinearMap.range T0 :=
    (κ1.comp (LinearMap.ker d1).subtype).codRestrict (LinearMap.range T0) fun ⟨x, hx⟩ ↦ by
      have hx' : x ∈ LinearMap.range d0 := hker_d1 ▸ hx
      rcases hx' with ⟨y, rfl⟩
      exact ⟨y, by rw [hT0]; rfl⟩
  have hker_kap : LinearMap.ker kapToIm =
      (LinearMap.range κ2).comap (LinearMap.ker d1).subtype := by
    ext ⟨x, hx⟩
    rw [LinearMap.mem_ker, Submodule.mem_comap]
    change (⟨κ1 x, _⟩ : LinearMap.range T0) = 0 ↔ x ∈ LinearMap.range κ2
    rw [Subtype.ext_iff, ZeroMemClass.coe_zero, ← LinearMap.mem_ker, hker_κ1]
  have hsurj_kap : Function.Surjective kapToIm := by
    rintro ⟨z, ⟨y, rfl⟩⟩
    refine ⟨⟨d0 y, by rw [hker_d1]; exact ⟨y, rfl⟩⟩, Subtype.ext ?_⟩
    change κ1 (d0 y) = T0 y
    rw [hT0]; rfl
  let e := Submodule.liftQ _ kapToIm (le_of_eq hker_kap.symm)
  have he_bij : Function.Bijective e := by
    refine ⟨?_, ?_⟩
    · rw [injective_iff_map_eq_zero]
      intro q hq
      rcases Submodule.Quotient.mk_surjective _ q with ⟨v, rfl⟩
      rw [Submodule.Quotient.mk_eq_zero, ← hker_kap]
      exact LinearMap.mem_ker.mpr hq
    · intro z
      rcases hsurj_kap z with ⟨v, rfl⟩
      exact ⟨Submodule.Quotient.mk v, rfl⟩
  refine ⟨LinearEquiv.ofBijective e he_bij, fun q ↦ ?_⟩
  rcases Submodule.Quotient.mk_surjective _ q with ⟨⟨x, hx⟩, rfl⟩
  apply Subtype.ext
  exact hκ1_eq x

/-- **Cartier-check Step 3** (`results/half-spin-oddp-cartier-check.md` §2.2, `69a5c3c`):
for every odd prime `p`, `d`, and `u : End_K(K^d)`, the homology `H = ker d_{p-1} / im κ_p` is
`u`-equivariantly isomorphic to `I_{p-2} = im (κ_{p-1} ∘ d_{p-2})`. -/
theorem degPStrand_H_equiv_im_T (p : ℕ) [Fact p.Prime] [CharP K p] (hp_odd : Odd p)
    (d : ℕ) (u : Module.End K (Fin d → K)) :
    have hp3 : 3 ≤ p := by
      have hp := (Fact.out : p.Prime).two_le
      obtain ⟨t, ht⟩ := hp_odd; omega
    have hker_inv : ∀ x ∈ LinearMap.ker (strandDiff K p d (p - 1) (by omega)),
        strandAct K u (p - 1) x ∈ LinearMap.ker (strandDiff K p d (p - 1) (by omega)) :=
      fun x hx ↦ by
        rw [LinearMap.mem_ker, strandDiff_equivariant, LinearMap.mem_ker.mp hx, map_zero]
    have him_inv : ∀ x ∈ LinearMap.range (strandT K p d (p - 2) (by omega)),
        strandAct K u (p - 2) x ∈ LinearMap.range (strandT K p d (p - 2) (by omega)) := by
      rintro _ ⟨y, rfl⟩
      exact ⟨strandAct K u (p - 2) y, strandT_equivariant K p d (p - 2) (by omega) u y⟩
    ∃ e : (LinearMap.ker (strandDiff K p d (p - 1) (by omega)) ⧸
            (LinearMap.range (strandKappa K p d p (by omega) (le_refl p))).comap
              (LinearMap.ker (strandDiff K p d (p - 1) (by omega))).subtype) ≃ₗ[K]
          LinearMap.range (strandT K p d (p - 2) (by omega)),
      ∀ x, e (Submodule.mapQ _ _ ((strandAct K u (p - 1)).restrict hker_inv) (by
          rintro ⟨z, hz⟩ ⟨y, hy⟩
          exact ⟨strandAct K u p y, by
            change strandKappa K p d p _ _ (strandAct K u p y) = strandAct K u (p - 1) z
            rw [strandKappa_equivariant, hy]; rfl⟩) x) =
        ((strandAct K u (p - 2)).restrict him_inv) (e x) := by
  intro hp3 hker_inv him_inv
  have hkc := degPStrand_koszul_and_cartier K p d u
  let d0 : DegPStrand K p d (p - 2) →ₗ[K] DegPStrand K p d (p - 1) :=
    (degPStrandCongr K (by omega : p - 2 + 1 = p - 1)).toLinearMap.comp
      (strandDiff K p d (p - 2) (by omega))
  let d1 : DegPStrand K p d (p - 1) →ₗ[K] DegPStrand K p d (p - 1 + 1) :=
    strandDiff K p d (p - 1) (by omega)
  let κ1 : DegPStrand K p d (p - 1) →ₗ[K] DegPStrand K p d (p - 2) :=
    (degPStrandCongr K (by omega : p - 1 - 1 = p - 2)).toLinearMap.comp
      (strandKappa K p d (p - 1) (by omega) (by omega))
  let κ2 : DegPStrand K p d p →ₗ[K] DegPStrand K p d (p - 1) :=
    strandKappa K p d p (by omega) (le_refl p)
  exact degPStrand_H_equiv_im_T_abstract (K := K) d0 d1 κ1 κ2
    (strandT K p d (p - 2) (by omega))
    (LinearMap.ext fun y ↦ (strandT_eq_congr_kappa_diff K p d (p - 2) (p - 1)
      (by omega) (by omega) (by omega) (by omega) y).symm)
    (strandAct K u (p - 2)) (strandAct K u (p - 1)) (strandAct K u p)
    (by
      rw [hkc.2.2.2.2.2.2.1 (p - 1) (by omega) (by omega)]
      exact strandDiff_range_congr K p d (p - 2) (p - 1) (by omega) (by omega) (by omega))
    (by
      have hkeq := hkc.2.2.1 (p - 1) (by omega) (by omega)
      have hker : LinearMap.ker κ1 =
          LinearMap.ker (strandKappa K p d (p - 1) (by omega) (by omega)) := by
        ext x; simp [κ1]
      rw [hker, hkeq, strandKappa_range_congr K p d (p - 1) p (by omega) (by omega)
        (by omega) (le_refl p)]
      rfl)
    (fun x ↦ by
      change degPStrandCongr K (by omega : p - 1 - 1 = p - 2)
          (strandKappa K p d (p - 1) (by omega) (by omega) (strandAct K u (p - 1) x)) = _
      rw [strandKappa_equivariant, degPStrandCongr_strandAct]; rfl)
    (fun x ↦ strandKappa_equivariant K p d p (by omega) (le_refl p) u x)
    hker_inv him_inv

/-- **Cartier-check §4.1 & Pairing-check §3.3 (Defects, Telescoping, and `p = 3` Equivalence)**
(`results/half-spin-oddp-cartier-check.md` §4.1 `69a5c3c`;
`results/half-spin-oddp-pairing-check.md` §3.1, §3.3 `a392de0`):
given the strand `sdim` values `n_b = sdim(N_b)` and `a_b = sdim(I_b)` (`a_0 = a_p = 0`,
`a_{p-1} = n_p`, `a_{p-2} = sdim H`), define
`Δ_b = n_b - 2 a_b - a_{b+1} - a_{b-1} - [b ≤ 1] sdim V` and `χ = ∑_{b=0}^p (-1)^b n_b`.
Then:
1. `Δ_p = 0`.
2. `Δ_{p-1} = -(sdim H - n_{p-1} + 2 n_p) = -e_H`.
3. `∑_{b=0}^p (-1)^b Δ_b = χ`.
4. `Δ_0 = χ ↔ ∑_{b=1}^p (-1)^b Δ_b = 0`; in particular at `p = 3`, `Δ_0 = χ ↔ Δ_1 = Δ_2`. -/
theorem degPStrand_defect_telescoping (p : ℕ) (hp_odd : Odd p) (hp3 : 3 ≤ p)
    (n a : ℕ → ZMod p) (sV sH : ZMod p)
    (ha0 : a 0 = 0) (hap : a p = 0) (hap1 : a (p - 1) = n p) (hap2 : a (p - 2) = sH) :
    let Δ : ℕ → ZMod p := fun b ↦
      n b - 2 * a b - (if b < p then a (b + 1) else 0) -
        (if 1 ≤ b then a (b - 1) else 0) - (if b ≤ 1 then sV else 0)
    let χ : ZMod p := ∑ b ∈ Finset.range (p + 1), (-1 : ZMod p) ^ b * n b
    Δ p = 0 ∧
    Δ (p - 1) = -(sH - n (p - 1) + 2 * n p) ∧
    (∑ b ∈ Finset.range (p + 1), (-1 : ZMod p) ^ b * Δ b) = χ ∧
    (Δ 0 = χ ↔ ∑ b ∈ Finset.Icc 1 p, (-1 : ZMod p) ^ b * Δ b = 0) ∧
    (p = 3 → (Δ 0 = χ ↔ Δ 1 = Δ 2)) := by
  dsimp only
  have hp_neg1 : (-1 : ZMod p) ^ p = -1 := by
    obtain ⟨t, ht⟩ := hp_odd
    rw [ht, pow_succ, pow_mul]; norm_num
  have hΔp : n p - 2 * a p - (if p < p then a (p + 1) else 0) -
      (if 1 ≤ p then a (p - 1) else 0) - (if p ≤ 1 then sV else 0) = 0 := by
    have h1 : ¬ p < p := lt_irrefl p
    have h2 : 1 ≤ p := by omega
    have h3 : ¬ p ≤ 1 := by omega
    simp [h2, h3, hap, hap1]
  have hΔp1 : n (p - 1) - 2 * a (p - 1) - (if p - 1 < p then a (p - 1 + 1) else 0) -
      (if 1 ≤ p - 1 then a (p - 1 - 1) else 0) - (if p - 1 ≤ 1 then sV else 0) =
      -(sH - n (p - 1) + 2 * n p) := by
    have h1 : p - 1 < p := by omega
    have h2 : 1 ≤ p - 1 := by omega
    have h3 : ¬ p - 1 ≤ 1 := by omega
    have h4 : p - 1 + 1 = p := by omega
    have h5 : p - 1 - 1 = p - 2 := by omega
    simp only [h1, h2, h3, ↓reduceIte, h4, h5, hap, hap1, hap2]
    ring
  have htele : ∑ b ∈ Finset.range (p + 1), (-1 : ZMod p) ^ b *
      (n b - 2 * a b - (if b < p then a (b + 1) else 0) -
        (if 1 ≤ b then a (b - 1) else 0) - (if b ≤ 1 then sV else 0)) =
      ∑ b ∈ Finset.range (p + 1), (-1 : ZMod p) ^ b * n b := by
    have hsplit : ∑ b ∈ Finset.range (p + 1), (-1 : ZMod p) ^ b *
        (n b - 2 * a b - (if b < p then a (b + 1) else 0) -
          (if 1 ≤ b then a (b - 1) else 0) - (if b ≤ 1 then sV else 0)) =
        (∑ b ∈ Finset.range (p + 1), (-1 : ZMod p) ^ b * n b) -
        2 * (∑ b ∈ Finset.range (p + 1), (-1 : ZMod p) ^ b * a b) -
        (∑ b ∈ Finset.range (p + 1), (-1 : ZMod p) ^ b * (if b < p then a (b + 1) else 0)) -
        (∑ b ∈ Finset.range (p + 1), (-1 : ZMod p) ^ b * (if 1 ≤ b then a (b - 1) else 0)) -
        (∑ b ∈ Finset.range (p + 1), (-1 : ZMod p) ^ b * (if b ≤ 1 then sV else 0)) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
        ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun b _ ↦ by ring
    rw [hsplit]
    have hV : ∑ b ∈ Finset.range (p + 1), (-1 : ZMod p) ^ b * (if b ≤ 1 then sV else 0) = 0 := by
      have hsub : Finset.range (p + 1) = Finset.range (2 + (p - 1)) := by congr 1; omega
      rw [hsub, Finset.sum_range_add, Finset.sum_range_succ, Finset.sum_range_one]
      have hrest : ∑ x ∈ Finset.range (p - 1),
          (-1 : ZMod p) ^ (2 + x) * (if 2 + x ≤ 1 then sV else 0) = 0 :=
        Finset.sum_eq_zero fun x _ ↦ by
          have hx : ¬ 2 + x ≤ 1 := by omega
          simp [hx]
      rw [hrest, add_zero]
      simp
    have hup : ∑ b ∈ Finset.range (p + 1), (-1 : ZMod p) ^ b * (if b < p then a (b + 1) else 0) =
        -(∑ b ∈ Finset.range (p + 1), (-1 : ZMod p) ^ b * a b) := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ']
      simp only [lt_irrefl, ↓reduceIte, mul_zero, add_zero, pow_zero, ha0]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun b hb ↦ ?_
      have hbp : b < p := Finset.mem_range.mp hb
      simp only [hbp, ↓reduceIte, pow_succ]
      ring
    have hdn : ∑ b ∈ Finset.range (p + 1), (-1 : ZMod p) ^ b * (if 1 ≤ b then a (b - 1) else 0) =
        -(∑ b ∈ Finset.range (p + 1), (-1 : ZMod p) ^ b * a b) := by
      rw [Finset.sum_range_succ', Finset.sum_range_succ]
      have h0 : ¬ 1 ≤ 0 := by decide
      simp only [h0, ↓reduceIte, mul_zero, add_zero, hap]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      have hb1 : 1 ≤ b + 1 := Nat.succ_le_succ (Nat.zero_le b)
      simp only [hb1, ↓reduceIte, Nat.add_sub_cancel, pow_succ]
      ring
    rw [hV, hup, hdn]
    ring
  have hsplit0 : ∑ b ∈ Finset.range (p + 1), (-1 : ZMod p) ^ b *
      (n b - 2 * a b - (if b < p then a (b + 1) else 0) -
        (if 1 ≤ b then a (b - 1) else 0) - (if b ≤ 1 then sV else 0)) =
      (n 0 - 2 * a 0 - (if 0 < p then a (0 + 1) else 0) -
        (if 1 ≤ 0 then a (0 - 1) else 0) - (if 0 ≤ 1 then sV else 0)) +
      ∑ b ∈ Finset.Icc 1 p, (-1 : ZMod p) ^ b *
        (n b - 2 * a b - (if b < p then a (b + 1) else 0) -
          (if 1 ≤ b then a (b - 1) else 0) - (if b ≤ 1 then sV else 0)) := by
    have hset : Finset.range (p + 1) = insert 0 (Finset.Icc 1 p) := by
      ext b; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hset, Finset.sum_insert (by simp)]
    simp
  have hiff : (n 0 - 2 * a 0 - (if 0 < p then a (0 + 1) else 0) -
        (if 1 ≤ 0 then a (0 - 1) else 0) - (if 0 ≤ 1 then sV else 0) =
        ∑ b ∈ Finset.range (p + 1), (-1 : ZMod p) ^ b * n b) ↔
      ∑ b ∈ Finset.Icc 1 p, (-1 : ZMod p) ^ b *
        (n b - 2 * a b - (if b < p then a (b + 1) else 0) -
          (if 1 ≤ b then a (b - 1) else 0) - (if b ≤ 1 then sV else 0)) = 0 := by
    rw [← htele, hsplit0]
    constructor
    · intro h; exact eq_of_sub_eq_zero (by linear_combination -h)
    · intro h; rw [h, add_zero]
  refine ⟨hΔp, hΔp1, htele, hiff, fun hp_eq ↦ ?_⟩
  rw [hiff]
  subst hp_eq
  have hIcc3 : Finset.Icc 1 3 = {1, 2, 3} := by decide
  rw [hIcc3]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, OfNat.one_ne_ofNat,
    Nat.reduceEqDiff, or_self, not_false_eq_true, Finset.sum_singleton, hΔp, mul_zero, add_zero]
  have h1 : (-1 : ZMod 3) ^ 1 = -1 := by decide
  have h2 : (-1 : ZMod 3) ^ 2 = 1 := by decide
  rw [h1, h2]
  constructor
  · intro h; exact eq_of_sub_eq_zero (by linear_combination -h)
  · intro h; rw [h]; ring

section GradedCartierAbstract

private structure GradedCartierOps {K : Type*} [Field K] {N : ℕ → Type*}
    [∀ b, AddCommGroup (N b)] [∀ b, Module K (N b)] [∀ b, FiniteDimensional K (N b)]
    (p c : ℕ) where
  d : ∀ b, N b →ₗ[K] N (b + 1)
  κ : ∀ b, N (b + 1) →ₗ[K] N b
  u : ∀ b, Module.End K (N b)
  subsingleton_gt : ∀ b, p < b → Subsingleton (N b)
  κ_sq : ∀ b, (κ b).comp (κ (b + 1)) = 0
  d_sq : ∀ b, (d (b + 1)).comp (d b) = 0
  anticomm : ∀ b, (d b).comp (κ b) + (κ (b + 1)).comp (d (b + 1)) = 0
  T0_zero : (κ 0).comp (d 0) = 0
  κ0_surj : Function.Surjective (κ 0)
  κ_exact : ∀ b, LinearMap.ker (κ b) = LinearMap.range (κ (b + 1))
  d_H0 : finrank K (LinearMap.ker (d 0)) = c
  d_exact_ge2 : ∀ b, 1 ≤ b → LinearMap.ker (d (b + 1)) = LinearMap.range (d b)
  d_equiv : ∀ b x, d b (u b x) = u (b + 1) (d b x)
  κ_equiv : ∀ b x, κ b (u (b + 1) x) = u b (κ b x)

private def GradedCartierOps.T {K : Type*} [Field K] {N : ℕ → Type*}
    [∀ b, AddCommGroup (N b)] [∀ b, Module K (N b)] [∀ b, FiniteDimensional K (N b)]
    {p c : ℕ} (G : GradedCartierOps (K := K) (N := N) p c) (b : ℕ) : Module.End K (N b) :=
  (G.κ b).comp (G.d b)

private def GradedCartierOps.I {K : Type*} [Field K] {N : ℕ → Type*}
    [∀ b, AddCommGroup (N b)] [∀ b, Module K (N b)] [∀ b, FiniteDimensional K (N b)]
    {p c : ℕ} (G : GradedCartierOps (K := K) (N := N) p c) (b : ℕ) : Submodule K (N b) :=
  LinearMap.range (G.T b)

private def GradedCartierOps.Ksub {K : Type*} [Field K] {N : ℕ → Type*}
    [∀ b, AddCommGroup (N b)] [∀ b, Module K (N b)] [∀ b, FiniteDimensional K (N b)]
    {p c : ℕ} (G : GradedCartierOps (K := K) (N := N) p c) (b : ℕ) : Submodule K (N b) :=
  LinearMap.ker (G.T b)

private def GradedCartierOps.Ssub {K : Type*} [Field K] {N : ℕ → Type*}
    [∀ b, AddCommGroup (N b)] [∀ b, Module K (N b)] [∀ b, FiniteDimensional K (N b)]
    {p c : ℕ} (G : GradedCartierOps (K := K) (N := N) p c) : ∀ b : ℕ, Submodule K (N b)
  | 0 => LinearMap.range (G.κ 0)
  | b + 1 => LinearMap.range (G.κ (b + 1)) ⊔ LinearMap.range (G.d b)

private def GradedCartierOps.EW {K : Type*} [Field K] {N : ℕ → Type*}
    [∀ b, AddCommGroup (N b)] [∀ b, Module K (N b)] [∀ b, FiniteDimensional K (N b)]
    {p c : ℕ} (G : GradedCartierOps (K := K) (N := N) p c) (W : ∀ b, Submodule K (N b)) :
    ∀ b : ℕ, Submodule K (N b)
  | 0 => (W 1).map (G.κ 0)
  | b + 1 => W (b + 1) ⊔ (W (b + 2)).map (G.κ (b + 1)) ⊔
      (W b).map (G.d b) ⊔ (W (b + 1)).map (G.T (b + 1))


private lemma GradedCartierOps.d_comp_κ_eq_neg_T {K : Type*} [Field K] {N : ℕ → Type*}
    [∀ b, AddCommGroup (N b)] [∀ b, Module K (N b)] [∀ b, FiniteDimensional K (N b)]
    {p c : ℕ} (G : GradedCartierOps (K := K) (N := N) p c) (b : ℕ) (x : N (b + 1)) :
    G.d b (G.κ b x) = -G.T (b + 1) x := by
  have h := LinearMap.congr_fun (G.anticomm b) x
  simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.zero_apply] at h
  exact eq_neg_of_add_eq_zero_left h

private lemma GradedCartierOps.T_sq {K : Type*} [Field K] {N : ℕ → Type*}
    [∀ b, AddCommGroup (N b)] [∀ b, Module K (N b)] [∀ b, FiniteDimensional K (N b)]
    {p c : ℕ} (G : GradedCartierOps (K := K) (N := N) p c) (b : ℕ) (x : N b) :
    G.T b (G.T b x) = 0 := by
  simp only [GradedCartierOps.T, LinearMap.comp_apply]
  have h1 : G.d b (G.κ b (G.d b x)) = -G.T (b + 1) (G.d b x) := G.d_comp_κ_eq_neg_T b (G.d b x)
  have h2 : G.d (b + 1) (G.d b x) = 0 := LinearMap.congr_fun (G.d_sq b) x
  rw [h1, GradedCartierOps.T, LinearMap.comp_apply, h2, map_zero, neg_zero, map_zero]

private lemma GradedCartierOps.T_comp_κ {K : Type*} [Field K] {N : ℕ → Type*}
    [∀ b, AddCommGroup (N b)] [∀ b, Module K (N b)] [∀ b, FiniteDimensional K (N b)]
    {p c : ℕ} (G : GradedCartierOps (K := K) (N := N) p c) (b : ℕ) (x : N (b + 1)) :
    G.T b (G.κ b x) = 0 := by
  rw [GradedCartierOps.T, LinearMap.comp_apply, G.d_comp_κ_eq_neg_T, map_neg,
    GradedCartierOps.T, LinearMap.comp_apply]
  have h0 : G.κ b (G.κ (b + 1) (G.d (b + 1) x)) = 0 :=
    LinearMap.congr_fun (G.κ_sq b) (G.d (b + 1) x)
  rw [h0, neg_zero]

private lemma GradedCartierOps.T_comp_d {K : Type*} [Field K] {N : ℕ → Type*}
    [∀ b, AddCommGroup (N b)] [∀ b, Module K (N b)] [∀ b, FiniteDimensional K (N b)]
    {p c : ℕ} (G : GradedCartierOps (K := K) (N := N) p c) (b : ℕ) (x : N b) :
    G.T (b + 1) (G.d b x) = 0 := by
  have hd2 : G.d (b + 1) (G.d b x) = 0 := LinearMap.congr_fun (G.d_sq b) x
  rw [GradedCartierOps.T, LinearMap.comp_apply, hd2, map_zero]

private lemma GradedCartierOps.d_comp_T {K : Type*} [Field K] {N : ℕ → Type*}
    [∀ b, AddCommGroup (N b)] [∀ b, Module K (N b)] [∀ b, FiniteDimensional K (N b)]
    {p c : ℕ} (G : GradedCartierOps (K := K) (N := N) p c) (b : ℕ) (x : N b) :
    G.d b (G.T b x) = 0 := by
  rw [GradedCartierOps.T, LinearMap.comp_apply, G.d_comp_κ_eq_neg_T, G.T_comp_d, neg_zero]

private lemma GradedCartierOps.κ_comp_T {K : Type*} [Field K] {N : ℕ → Type*}
    [∀ b, AddCommGroup (N b)] [∀ b, Module K (N b)] [∀ b, FiniteDimensional K (N b)]
    {p c : ℕ} (G : GradedCartierOps (K := K) (N := N) p c) (b : ℕ) (x : N (b + 1)) :
    G.κ b (G.T (b + 1) x) = 0 :=
  LinearMap.congr_fun (G.κ_sq b) (G.d (b + 1) x)

private lemma GradedCartierOps.EW_directSum_inj {K : Type*} [Field K] {N : ℕ → Type*}
    [∀ b, AddCommGroup (N b)] [∀ b, Module K (N b)] [∀ b, FiniteDimensional K (N b)]
    {p c : ℕ} (G : GradedCartierOps (K := K) (N := N) p c)
    (W : ∀ b, Submodule K (N b)) (hW : ∀ b, IsCompl (W b) (G.Ksub b)) (b : ℕ)
    {w0 wt : N (b + 1)} {wp : N (b + 2)} {wm : N b}
    (h0 : w0 ∈ W (b + 1)) (hp : wp ∈ W (b + 2)) (hm : wm ∈ W b) (ht : wt ∈ W (b + 1))
    (hsum : w0 + G.κ (b + 1) wp + G.d b wm + G.T (b + 1) wt = 0) :
    w0 = 0 ∧ wp = 0 ∧ wm = 0 ∧ wt = 0 := by
  have hT_inj : ∀ k (z : N k), z ∈ W k → G.T k z = 0 → z = 0 := fun k z hz hTz ↦
    Submodule.disjoint_def.mp (hW k).disjoint z hz (LinearMap.mem_ker.mpr hTz)
  have hw0 : w0 = 0 := by
    have h1 := congrArg (G.T (b + 1)) hsum
    simp only [map_add, map_zero, G.T_comp_κ, G.T_comp_d, G.T_sq, add_zero] at h1
    exact hT_inj (b + 1) w0 h0 h1
  subst hw0; rw [zero_add] at hsum
  have hwp : wp = 0 := by
    have h1 := congrArg (G.d (b + 1)) hsum
    have hd_sq : G.d (b + 1) (G.d b wm) = 0 := LinearMap.congr_fun (G.d_sq b) wm
    simp only [map_add, map_zero, G.d_comp_κ_eq_neg_T, hd_sq, G.d_comp_T, add_zero, neg_eq_zero]
      at h1
    exact hT_inj (b + 2) wp hp h1
  subst hwp; rw [map_zero, zero_add] at hsum
  have hwm : wm = 0 := by
    have h1 := congrArg (G.κ b) hsum
    simp only [map_add, map_zero, G.κ_comp_T, add_zero] at h1
    exact hT_inj b wm hm h1
  subst hwm; rw [map_zero, zero_add] at hsum
  exact ⟨rfl, rfl, rfl, hT_inj (b + 1) wt ht hsum⟩

private lemma GradedCartierOps.E_module_decomp {K : Type*} [Field K] {N : ℕ → Type*}
    [∀ b, AddCommGroup (N b)] [∀ b, Module K (N b)] [∀ b, FiniteDimensional K (N b)]
    {p c : ℕ} (G : GradedCartierOps (K := K) (N := N) p c) :
    ∃ (W M'' : ∀ b, Submodule K (N b)),
      (∀ b, IsCompl (W b) (G.Ksub b)) ∧
      (∀ b, IsCompl (G.EW W b) (M'' b)) ∧
      (finrank K (G.EW W 0) = finrank K (G.I 1)) ∧
      (∀ b, finrank K (G.EW W (b + 1)) =
        2 * finrank K (G.I (b + 1)) + finrank K (G.I (b + 2)) + finrank K (G.I b)) ∧
      (∀ b, ∀ x ∈ G.EW W b, G.d b x ∈ G.EW W (b + 1)) ∧
      (∀ b, ∀ x ∈ G.EW W (b + 1), G.κ b x ∈ G.EW W b) ∧
      (∀ b, 2 ≤ b → M'' b = ⊥) ∧
      M'' 0 = LinearMap.ker (G.d 0) ∧
      (∀ b, ∀ x ∈ M'' b, G.d b x = 0) ∧
      (∀ x ∈ M'' 1, G.κ 0 x ∈ M'' 0) ∧
      (∃ e : M'' 1 ≃ₗ[K] M'' 0, ∀ x, (e x).1 = G.κ 0 x.1) ∧
      LinearMap.range (G.d 0) = G.I 1 := by
  choose W hW' using fun b ↦ Submodule.exists_isCompl (G.Ksub b)
  have hW : ∀ b, IsCompl (W b) (G.Ksub b) := fun b ↦ (hW' b).symm
  have hT_inj : ∀ k (z : N k), z ∈ W k → G.T k z = 0 → z = 0 := fun k z hz hTz ↦
    Submodule.disjoint_def.mp (hW k).disjoint z hz (LinearMap.mem_ker.mpr hTz)
  have hW0_bot : W 0 = ⊥ := by
    have hK0 : G.Ksub 0 = ⊤ := by
      rw [GradedCartierOps.Ksub, GradedCartierOps.T, G.T0_zero]; exact LinearMap.ker_zero
    have hc := hW 0; rw [hK0] at hc
    have h1 := hc.inf_eq_bot; rw [inf_top_eq] at h1; exact h1
  have hW_finrank : ∀ b, finrank K (W b) = finrank K (G.I b) := fun b ↦ by
    let f : W b →ₗ[K] G.I b := ((G.T b).comp (W b).subtype).codRestrict (G.I b) fun x ↦ ⟨x.1, rfl⟩
    have hinj : Function.Injective f := by
      rw [injective_iff_map_eq_zero]
      rintro ⟨x, hx⟩ h0
      exact Subtype.ext (hT_inj b x hx (congrArg Subtype.val h0))
    have hsurj : Function.Surjective f := by
      rintro ⟨_, ⟨z, rfl⟩⟩
      have hz : z ∈ W b ⊔ G.Ksub b := by rw [(hW b).sup_eq_top]; trivial
      rcases Submodule.mem_sup.mp hz with ⟨w, hw, k, hk, rfl⟩
      refine ⟨⟨w, hw⟩, Subtype.ext ?_⟩
      change G.T b w = G.T b (w + k)
      rw [map_add, LinearMap.mem_ker.mp hk, add_zero]
    exact (LinearEquiv.ofBijective f ⟨hinj, hsurj⟩).finrank_eq
  have hEW_mem : ∀ b x, x ∈ G.EW W (b + 1) ↔
      ∃ w0 ∈ W (b + 1), ∃ wp ∈ W (b + 2), ∃ wm ∈ W b, ∃ wt ∈ W (b + 1),
        x = w0 + G.κ (b + 1) wp + G.d b wm + G.T (b + 1) wt := fun b x ↦ by
    constructor
    · intro hx
      rcases Submodule.mem_sup.mp hx with ⟨a1, ha1, t, ht, rfl⟩
      rcases Submodule.mem_sup.mp ha1 with ⟨a2, ha2, m, hm, rfl⟩
      rcases Submodule.mem_sup.mp ha2 with ⟨w0, hw0, q, hq, rfl⟩
      rcases hq with ⟨wp, hwp, rfl⟩
      rcases hm with ⟨wm, hwm, rfl⟩
      rcases ht with ⟨wt, hwt, rfl⟩
      exact ⟨w0, hw0, wp, hwp, wm, hwm, wt, hwt, rfl⟩
    · rintro ⟨w0, hw0, wp, hwp, wm, hwm, wt, hwt, rfl⟩
      exact Submodule.add_mem_sup
        (Submodule.add_mem_sup (Submodule.add_mem_sup hw0 ⟨wp, hwp, rfl⟩) ⟨wm, hwm, rfl⟩)
        ⟨wt, hwt, rfl⟩
  have hEW0_finrank : finrank K (G.EW W 0) = finrank K (G.I 1) := by
    let f0 : W 1 →ₗ[K] G.EW W 0 :=
      ((G.κ 0).comp (W 1).subtype).codRestrict (G.EW W 0) fun x ↦ ⟨x.1, x.2, rfl⟩
    have hinj : Function.Injective f0 := by
      rw [injective_iff_map_eq_zero]
      rintro ⟨w, hw⟩ h0
      have hκ0 : G.κ 0 w = 0 := congrArg Subtype.val h0
      have hT1 : G.T 1 w = 0 := by
        have := congrArg (G.d 0) hκ0
        rw [G.d_comp_κ_eq_neg_T, map_zero, neg_eq_zero] at this
        exact this
      exact Subtype.ext (hT_inj 1 w hw hT1)
    have hsurj : Function.Surjective f0 := by
      rintro ⟨_, ⟨w, hw, rfl⟩⟩; exact ⟨⟨w, hw⟩, rfl⟩
    rw [← (LinearEquiv.ofBijective f0 ⟨hinj, hsurj⟩).finrank_eq, hW_finrank 1]
  have hEW_succ_finrank : ∀ b, finrank K (G.EW W (b + 1)) =
      2 * finrank K (G.I (b + 1)) + finrank K (G.I (b + 2)) + finrank K (G.I b) := fun b ↦ by
    let φ : (W (b + 1) × W (b + 2) × W b × W (b + 1)) →ₗ[K] G.EW W (b + 1) :=
      { toFun := fun q ↦
          ⟨q.1.1 + G.κ (b + 1) q.2.1.1 + G.d b q.2.2.1.1 + G.T (b + 1) q.2.2.2.1,
            (hEW_mem b _).mpr ⟨q.1.1, q.1.2, q.2.1.1, q.2.1.2, q.2.2.1.1, q.2.2.1.2,
              q.2.2.2.1, q.2.2.2.2, rfl⟩⟩
        map_add' := fun x y ↦ Subtype.ext (by
          simp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add, map_add]
          abel)
        map_smul' := fun r x ↦ Subtype.ext <| by simp only [Prod.smul_fst, Prod.smul_snd,
          SetLike.val_smul, map_smul, RingHom.id_apply, smul_add] }
    have hinj : Function.Injective φ := by
      rw [injective_iff_map_eq_zero]
      rintro ⟨⟨w0, h0⟩, ⟨wp, hp⟩, ⟨wm, hm⟩, ⟨wt, ht⟩⟩ hq
      obtain ⟨rfl, rfl, rfl, rfl⟩ :=
        G.EW_directSum_inj W hW b h0 hp hm ht (congrArg Subtype.val hq)
      rfl
    have hsurj : Function.Surjective φ := by
      rintro ⟨x, hx⟩
      obtain ⟨w0, h0, wp, hp, wm, hm, wt, ht, rfl⟩ := (hEW_mem b x).mp hx
      exact ⟨(⟨w0, h0⟩, ⟨wp, hp⟩, ⟨wm, hm⟩, ⟨wt, ht⟩), rfl⟩
    rw [← (LinearEquiv.ofBijective φ ⟨hinj, hsurj⟩).finrank_eq,
      Module.finrank_prod, Module.finrank_prod, Module.finrank_prod,
      hW_finrank (b + 1), hW_finrank (b + 2), hW_finrank b]
    ring
  have hEW_d : ∀ b, ∀ x ∈ G.EW W b, G.d b x ∈ G.EW W (b + 1) := fun b x hx ↦ by
    cases b with
    | zero =>
      rcases hx with ⟨w, hw, rfl⟩
      rw [G.d_comp_κ_eq_neg_T]
      exact (hEW_mem 0 _).mpr ⟨0, zero_mem _, 0, zero_mem _, 0, zero_mem _, -w, neg_mem hw,
        by simp⟩
    | succ m =>
      obtain ⟨w0, h0, wp, hp, wm, hm, wt, ht, rfl⟩ := (hEW_mem m x).mp hx
      have hd_sq : G.d (m + 1) (G.d m wm) = 0 := LinearMap.congr_fun (G.d_sq m) wm
      rw [map_add, map_add, map_add, G.d_comp_κ_eq_neg_T, hd_sq, G.d_comp_T, add_zero]
      exact (hEW_mem (m + 1) _).mpr ⟨0, zero_mem _, 0, zero_mem _, w0, h0, -wp, neg_mem hp,
        by simp⟩
  have hEW_κ : ∀ b, ∀ x ∈ G.EW W (b + 1), G.κ b x ∈ G.EW W b := fun b x hx ↦ by
    obtain ⟨w0, h0, wp, hp, wm, hm, wt, ht, rfl⟩ := (hEW_mem b x).mp hx
    have hκ_sq : G.κ b (G.κ (b + 1) wp) = 0 := LinearMap.congr_fun (G.κ_sq b) wp
    rw [map_add, map_add, map_add, hκ_sq, add_zero, G.κ_comp_T, add_zero]
    cases b with
    | zero =>
      rw [hW0_bot, Submodule.mem_bot] at hm; subst hm
      rw [map_zero, map_zero, add_zero]
      exact ⟨w0, h0, rfl⟩
    | succ m =>
      exact (hEW_mem m _).mpr ⟨0, zero_mem _, w0, h0, 0, zero_mem _, wm, hm,
        by simp only [zero_add, map_zero, add_zero]; rfl⟩
  have hEW_d_exact : ∀ b, ∀ x ∈ G.EW W (b + 1), G.d (b + 1) x = 0 →
      ∃ y ∈ G.EW W b, G.d b y = x := fun b x hx hdx ↦ by
    obtain ⟨w0, h0, wp, hp, wm, hm, wt, ht, rfl⟩ := (hEW_mem b x).mp hx
    have hd_sq : G.d (b + 1) (G.d b wm) = 0 := LinearMap.congr_fun (G.d_sq b) wm
    rw [map_add, map_add, map_add, G.d_comp_κ_eq_neg_T, hd_sq, G.d_comp_T, add_zero] at hdx
    have hsum0 : (0 : N (b + 2)) + G.κ (b + 2) 0 + G.d (b + 1) w0 + G.T (b + 2) (-wp) = 0 := by
      simpa [sub_eq_add_neg] using hdx
    obtain ⟨_, _, hw0, hwp⟩ := G.EW_directSum_inj W hW (b + 1) (zero_mem _) (zero_mem _) h0
      (neg_mem hp) hsum0
    have hwp0 : wp = 0 := neg_eq_zero.mp hwp
    subst hw0; subst hwp0
    refine ⟨wm - G.κ b wt, ?_, ?_⟩
    · cases b with
      | zero =>
        rw [hW0_bot, Submodule.mem_bot] at hm; subst hm
        rw [zero_sub]
        exact neg_mem ⟨wt, ht, rfl⟩
      | succ m =>
        exact (hEW_mem m _).mpr ⟨wm, hm, -wt, neg_mem ht, 0, zero_mem _, 0, zero_mem _,
          by simp [sub_eq_add_neg]⟩
    · rw [map_sub, G.d_comp_κ_eq_neg_T, sub_neg_eq_add]; simp
  have hEW_top_ge2 : ∀ b, 2 ≤ b → G.EW W b = ⊤ := by
    have hdown : ∀ k b, b = p + 1 - k → 2 ≤ b → G.EW W b = ⊤ := fun k ↦ by
      induction k with
      | zero =>
        intro b hb _
        have := G.subsingleton_gt b (by omega)
        ext x; simp [Subsingleton.elim x 0]
      | succ k ih =>
        intro b hb hb2
        by_cases hgt : p < b
        · have := G.subsingleton_gt b hgt
          ext x; simp [Subsingleton.elim x 0]
        · have hnext : G.EW W (b + 1) = ⊤ := ih (b + 1) (by omega) (by omega)
          ext x; simp only [Submodule.mem_top, iff_true]
          have hdx_mem : G.d b x ∈ G.EW W (b + 1) := by rw [hnext]; trivial
          have hddx : G.d (b + 1) (G.d b x) = 0 := LinearMap.congr_fun (G.d_sq b) x
          obtain ⟨e, he, hde⟩ := hEW_d_exact b (G.d b x) hdx_mem hddx
          have hdy : G.d b (x - e) = 0 := by rw [map_sub, hde, sub_self]
          obtain ⟨m, rfl⟩ : ∃ m, b = m + 1 := ⟨b - 1, (Nat.sub_add_cancel (by omega)).symm⟩
          have hy_range : x - e ∈ LinearMap.range (G.d m) := by
            rw [← G.d_exact_ge2 m (by omega)]; exact LinearMap.mem_ker.mpr hdy
          rcases hy_range with ⟨z, hz⟩
          have hz_split : z ∈ W m ⊔ G.Ksub m := by rw [(hW m).sup_eq_top]; trivial
          rcases Submodule.mem_sup.mp hz_split with ⟨w, hw, k₀, hk₀, rfl⟩
          have hker_κ : (x - e - G.d m w) ∈ LinearMap.ker (G.κ m) := by
            rw [LinearMap.mem_ker, ← hz, map_add, add_sub_cancel_left]
            exact LinearMap.mem_ker.mp hk₀
          rw [G.κ_exact m] at hker_κ
          rcases hker_κ with ⟨v, hv⟩
          have hv_mem : v ∈ G.EW W (m + 1 + 1) := by rw [hnext]; trivial
          have hκv : G.κ (m + 1) v ∈ G.EW W (m + 1) := hEW_κ (m + 1) v hv_mem
          have hdw : G.d m w ∈ G.EW W (m + 1) :=
            (hEW_mem m _).mpr ⟨0, zero_mem _, 0, zero_mem _, w, hw, 0, zero_mem _, by simp⟩
          have hxeq : x = e + G.d m w + G.κ (m + 1) v := by rw [hv]; abel
          rw [hxeq]
          exact add_mem (add_mem he hdw) hκv
    intro b hb2
    by_cases hle : b ≤ p + 1
    · exact hdown (p + 1 - b) b (by omega) hb2
    · have := G.subsingleton_gt b (by omega)
      ext x; simp [Subsingleton.elim x 0]
  have hrange_d0 : LinearMap.range (G.d 0) = G.I 1 := by
    ext y; constructor
    · rintro ⟨x, rfl⟩
      obtain ⟨z, rfl⟩ := G.κ0_surj x
      exact ⟨-z, by rw [map_neg, ← G.d_comp_κ_eq_neg_T]⟩
    · rintro ⟨z, rfl⟩
      exact ⟨-G.κ 0 z, by rw [map_neg, G.d_comp_κ_eq_neg_T, neg_neg]⟩
  have hcompl0 : IsCompl (G.EW W 0) (LinearMap.ker (G.d 0)) := by
    constructor
    · rw [Submodule.disjoint_def]
      rintro _ ⟨w, hw, rfl⟩ hker
      have hT1 : G.T 1 w = 0 := by
        have := LinearMap.mem_ker.mp hker
        rw [G.d_comp_κ_eq_neg_T, neg_eq_zero] at this; exact this
      rw [hT_inj 1 w hw hT1, map_zero]
    · rw [codisjoint_iff, eq_top_iff]
      intro x _
      have hdx : G.d 0 x ∈ G.I 1 := hrange_d0 ▸ ⟨x, rfl⟩
      rcases hdx with ⟨z, hz⟩
      have hz_split : z ∈ W 1 ⊔ G.Ksub 1 := by rw [(hW 1).sup_eq_top]; trivial
      rcases Submodule.mem_sup.mp hz_split with ⟨w, hw, k₀, hk₀, rfl⟩
      have hdx_eq : G.d 0 x = G.d 0 (-G.κ 0 w) := by
        rw [map_neg, G.d_comp_κ_eq_neg_T, neg_neg, ← hz, map_add, LinearMap.mem_ker.mp hk₀,
          add_zero]
      have hmem0 : -G.κ 0 w ∈ G.EW W 0 := neg_mem ⟨w, hw, rfl⟩
      have hmemk : x - (-G.κ 0 w) ∈ LinearMap.ker (G.d 0) := by
        rw [LinearMap.mem_ker, map_sub, hdx_eq, sub_self]
      rw [show x = (-G.κ 0 w) + (x - (-G.κ 0 w)) by abel]
      exact Submodule.add_mem_sup hmem0 hmemk
  have hsup1 : G.EW W 1 ⊔ LinearMap.ker (G.d 1) = ⊤ := by
    rw [eq_top_iff]; intro x _
    have hdx_mem : G.d 1 x ∈ G.EW W 2 := by rw [hEW_top_ge2 2 le_rfl]; trivial
    have hddx : G.d 2 (G.d 1 x) = 0 := LinearMap.congr_fun (G.d_sq 1) x
    obtain ⟨e, he, hde⟩ := hEW_d_exact 1 (G.d 1 x) hdx_mem hddx
    have hker : x - e ∈ LinearMap.ker (G.d 1) := by rw [LinearMap.mem_ker, map_sub, hde, sub_self]
    rw [show x = e + (x - e) by abel]
    exact Submodule.add_mem_sup he hker
  obtain ⟨M1_sub, hM1_compl⟩ :=
    Submodule.exists_isCompl ((G.EW W 1).comap (LinearMap.ker (G.d 1)).subtype)
  let M1 : Submodule K (N 1) := M1_sub.map (LinearMap.ker (G.d 1)).subtype
  have hM1_le_ker : M1 ≤ LinearMap.ker (G.d 1) := by
    rintro _ ⟨⟨x, hx⟩, _, rfl⟩; exact hx
  have hcompl1 : IsCompl (G.EW W 1) M1 := by
    constructor
    · rw [Submodule.disjoint_def]
      rintro x hxE ⟨⟨y, hyk⟩, hyM, rfl⟩
      have hmem : (⟨y, hyk⟩ : LinearMap.ker (G.d 1)) ∈
          (G.EW W 1).comap (LinearMap.ker (G.d 1)).subtype := hxE
      have h0 := Submodule.disjoint_def.mp hM1_compl.disjoint ⟨y, hyk⟩ hmem hyM
      exact congrArg Subtype.val h0
    · rw [codisjoint_iff, eq_top_iff]
      intro x _
      have hx : x ∈ G.EW W 1 ⊔ LinearMap.ker (G.d 1) := by rw [hsup1]; trivial
      rcases Submodule.mem_sup.mp hx with ⟨e, he, k, hk, rfl⟩
      have hk_split : (⟨k, hk⟩ : LinearMap.ker (G.d 1)) ∈
          (G.EW W 1).comap (LinearMap.ker (G.d 1)).subtype ⊔ M1_sub := by
        rw [hM1_compl.sup_eq_top]; trivial
      rcases Submodule.mem_sup.mp hk_split with ⟨⟨a, hak⟩, haE, ⟨m, hmk⟩, hmM, hkm⟩
      have hkeq : k = a + m := (congrArg Subtype.val hkm).symm
      rw [hkeq, ← add_assoc]
      exact Submodule.add_mem_sup (add_mem he haE) ⟨⟨m, hmk⟩, hmM, rfl⟩
  let M'' : ∀ b, Submodule K (N b)
    | 0 => LinearMap.ker (G.d 0)
    | 1 => M1
    | _ + 2 => ⊥
  have hM1_κ : ∀ x ∈ M'' 1, G.κ 0 x ∈ M'' 0 := fun x hx ↦ by
    rw [LinearMap.mem_ker, G.d_comp_κ_eq_neg_T, neg_eq_zero, GradedCartierOps.T,
      LinearMap.comp_apply, LinearMap.mem_ker.mp (hM1_le_ker hx), map_zero]
  let κM : M'' 1 →ₗ[K] M'' 0 :=
    ((G.κ 0).comp (M'' 1).subtype).codRestrict (M'' 0) fun ⟨x, hx⟩ ↦ hM1_κ x hx
  have hκM_bij : Function.Bijective κM := by
    refine ⟨?_, ?_⟩
    · rw [injective_iff_map_eq_zero]
      rintro ⟨x, hx⟩ h0
      have hker : x ∈ LinearMap.ker (G.κ 0) := LinearMap.mem_ker.mpr (congrArg Subtype.val h0)
      rw [G.κ_exact 0] at hker
      rcases hker with ⟨v, rfl⟩
      have hv_mem : v ∈ G.EW W 2 := by rw [hEW_top_ge2 2 le_rfl]; trivial
      exact Subtype.ext (Submodule.disjoint_def.mp hcompl1.disjoint _ (hEW_κ 1 v hv_mem) hx)
    · rintro ⟨y, hy⟩
      obtain ⟨z, rfl⟩ := G.κ0_surj y
      have hz : z ∈ G.EW W 1 ⊔ M'' 1 := by rw [hcompl1.sup_eq_top]; trivial
      rcases Submodule.mem_sup.mp hz with ⟨e, he, m, hm, rfl⟩
      have hmem_add : G.κ 0 e + G.κ 0 m ∈ M'' 0 := by rwa [← map_add]
      have hκe_mem0 : G.κ 0 e ∈ M'' 0 := by
        have := sub_mem hmem_add (hM1_κ m hm); simpa using this
      have hκe_0 : G.κ 0 e = 0 :=
        Submodule.disjoint_def.mp hcompl0.disjoint _ (hEW_κ 0 e he) hκe_mem0
      exact ⟨⟨m, hm⟩, Subtype.ext (by
        change G.κ 0 m = G.κ 0 (e + m)
        rw [map_add, hκe_0]
        exact (zero_add _).symm)⟩
  refine ⟨W, M'', hW, ?_, hEW0_finrank, hEW_succ_finrank, hEW_d, hEW_κ, ?_, rfl, ?_, hM1_κ,
    ⟨LinearEquiv.ofBijective κM hκM_bij, fun _ ↦ rfl⟩, hrange_d0⟩
  · intro b; rcases b with _ | _ | b
    · exact hcompl0
    · exact hcompl1
    · rw [hEW_top_ge2 (b + 2) (by omega)]; exact isCompl_top_bot
  · intro b hb; rcases b with _ | _ | b <;> [omega; omega; rfl]
  · intro b x hx; rcases b with _ | _ | b
    · exact LinearMap.mem_ker.mp hx
    · exact LinearMap.mem_ker.mp (hM1_le_ker hx)
    · rw [(Submodule.mem_bot K).mp hx, map_zero]

private lemma GradedCartierOps.canonical_filtration_props {K : Type*} [Field K] {N : ℕ → Type*}
    [∀ b, AddCommGroup (N b)] [∀ b, Module K (N b)] [∀ b, FiniteDimensional K (N b)]
    {p c : ℕ} (G : GradedCartierOps (K := K) (N := N) p c) :
    (∀ b, G.I (b + 1) ≤ G.Ssub (b + 1) ∧ G.Ssub (b + 1) ≤ G.Ksub (b + 1)) ∧
    (∀ b, LinearMap.range (G.κ (b + 1)) ⊓ LinearMap.range (G.d b) = G.I (b + 1)) ∧
    (∀ b, (G.I (b + 1)).comap (G.κ (b + 1)) = G.Ksub (b + 2)) ∧
    (∀ b, (G.I (b + 2)).comap (G.d (b + 1)) = G.Ksub (b + 1)) ∧
    (∀ b, 2 ≤ b → G.Ksub b = G.Ssub b) ∧
    LinearMap.range (G.d 0) = G.I 1 ∧
    (∀ x ∈ G.Ssub 1, G.κ 0 x = 0) ∧
    (∀ x ∈ G.Ksub 1, G.κ 0 x ∈ LinearMap.ker (G.d 0)) ∧
    (LinearMap.ker ((G.κ 0).comp (G.Ksub 1).subtype) =
      (G.Ssub 1).comap (G.Ksub 1).subtype) ∧
    (∀ y ∈ LinearMap.ker (G.d 0), ∃ x ∈ G.Ksub 1, G.κ 0 x = y) := by
  obtain ⟨W, M'', hW, hEW_compl, _, _, _, _, hM_ge2, hM0, hMd, hM1_κ, ⟨eM, heM⟩, hrange_d0⟩ :=
    G.E_module_decomp
  have hEW_mem : ∀ b x, x ∈ G.EW W (b + 1) ↔
      ∃ w0 ∈ W (b + 1), ∃ wp ∈ W (b + 2), ∃ wm ∈ W b, ∃ wt ∈ W (b + 1),
        x = w0 + G.κ (b + 1) wp + G.d b wm + G.T (b + 1) wt := fun b x ↦ by
    constructor
    · intro hx
      rcases Submodule.mem_sup.mp hx with ⟨a1, ha1, t, ht, rfl⟩
      rcases Submodule.mem_sup.mp ha1 with ⟨a2, ha2, m, hm, rfl⟩
      rcases Submodule.mem_sup.mp ha2 with ⟨w0, hw0, q, hq, rfl⟩
      rcases hq with ⟨wp, hwp, rfl⟩
      rcases hm with ⟨wm, hwm, rfl⟩
      rcases ht with ⟨wt, hwt, rfl⟩
      exact ⟨w0, hw0, wp, hwp, wm, hwm, wt, hwt, rfl⟩
    · rintro ⟨w0, hw0, wp, hwp, wm, hwm, wt, hwt, rfl⟩
      exact Submodule.add_mem_sup
        (Submodule.add_mem_sup (Submodule.add_mem_sup hw0 ⟨wp, hwp, rfl⟩) ⟨wm, hwm, rfl⟩)
        ⟨wt, hwt, rfl⟩
  have hEW_top : ∀ b, 2 ≤ b → G.EW W b = ⊤ := fun b hb ↦ by
    have hc := hEW_compl b; rw [hM_ge2 b hb] at hc
    have h1 := hc.sup_eq_top; rwa [sup_bot_eq] at h1
  have hT_eq_W : ∀ b (y : N b), y ∈ G.I b ↔ ∃ w ∈ W b, G.T b w = y := fun b y ↦ by
    constructor
    · rintro ⟨x, rfl⟩
      have hx : x ∈ W b ⊔ G.Ksub b := by rw [(hW b).sup_eq_top]; trivial
      rcases Submodule.mem_sup.mp hx with ⟨w, hw, k, hk, rfl⟩
      exact ⟨w, hw, by rw [map_add, LinearMap.mem_ker.mp hk, add_zero]⟩
    · rintro ⟨w, _, rfl⟩; exact ⟨w, rfl⟩
  have hκ_mem : ∀ b x, x ∈ LinearMap.range (G.κ (b + 1)) ↔
      ∃ wp ∈ W (b + 2), ∃ wt ∈ W (b + 1), x = G.κ (b + 1) wp + G.T (b + 1) wt := fun b x ↦ by
    constructor
    · rintro ⟨y, rfl⟩
      have hy : y ∈ G.EW W (b + 2) := by rw [hEW_top (b + 2) (by omega)]; trivial
      obtain ⟨w0, h0, wp, hp, wm, hm, wt, ht, rfl⟩ := (hEW_mem (b + 1) y).mp hy
      have hκ_sq : G.κ (b + 1) (G.κ (b + 2) wp) = 0 := LinearMap.congr_fun (G.κ_sq (b + 1)) wp
      rw [map_add, map_add, map_add, hκ_sq, add_zero, G.κ_comp_T, add_zero]
      exact ⟨w0, h0, wm, hm, rfl⟩
    · rintro ⟨wp, _, wt, _, rfl⟩
      exact ⟨wp + G.d (b + 1) wt, by rw [map_add]; rfl⟩
  have hd_mem : ∀ b x, x ∈ LinearMap.range (G.d b) ↔
      ∃ wm ∈ W b, ∃ wt ∈ W (b + 1), x = G.d b wm + G.T (b + 1) wt := fun b x ↦ by
    constructor
    · rintro ⟨y, rfl⟩
      cases b with
      | zero =>
        have hI1 : G.d 0 y ∈ G.I 1 := hrange_d0 ▸ ⟨y, rfl⟩
        obtain ⟨wt, ht, hwt⟩ := (hT_eq_W 1 _).mp hI1
        exact ⟨0, zero_mem _, wt, ht, by rw [map_zero]; exact hwt.symm.trans (zero_add _).symm⟩
      | succ m =>
        have hy : y ∈ G.EW W (m + 1) ⊔ M'' (m + 1) := by
          rw [(hEW_compl (m + 1)).sup_eq_top]; trivial
        rcases Submodule.mem_sup.mp hy with ⟨e, he, q, hq, rfl⟩
        rw [map_add, hMd (m + 1) q hq, add_zero]
        obtain ⟨w0, h0, wp, hp, wm, hm, wt, ht, rfl⟩ := (hEW_mem m e).mp he
        have hd_sq : G.d (m + 1) (G.d m wm) = 0 := LinearMap.congr_fun (G.d_sq m) wm
        rw [map_add, map_add, map_add, G.d_comp_κ_eq_neg_T, hd_sq, G.d_comp_T, add_zero]
        exact ⟨w0, h0, -wp, neg_mem hp, by simp⟩
    · rintro ⟨wm, _, wt, _, rfl⟩
      exact ⟨wm - G.κ b wt, by rw [map_sub, G.d_comp_κ_eq_neg_T, sub_neg_eq_add]⟩
  have hI_le_S : ∀ b, G.I (b + 1) ≤ G.Ssub (b + 1) := fun b _ hx ↦ by
    rcases hx with ⟨y, rfl⟩
    exact Submodule.mem_sup_left ⟨G.d (b + 1) y, rfl⟩
  have hS_le_K : ∀ b, G.Ssub (b + 1) ≤ G.Ksub (b + 1) := fun b x hx ↦ by
    rcases Submodule.mem_sup.mp hx with ⟨a, ha, q, hq, rfl⟩
    rw [GradedCartierOps.Ksub, LinearMap.mem_ker, map_add]
    rcases ha with ⟨y, rfl⟩
    rcases hq with ⟨z, rfl⟩
    rw [G.T_comp_κ, G.T_comp_d, add_zero]
  have hinf : ∀ b, LinearMap.range (G.κ (b + 1)) ⊓ LinearMap.range (G.d b) = G.I (b + 1) := by
    intro b; ext x; constructor
    · rintro ⟨hκx, hdx⟩
      obtain ⟨wp, hp, wt1, ht1, hx1⟩ := (hκ_mem b x).mp hκx
      obtain ⟨wm, hm, wt2, ht2, hx2⟩ := (hd_mem b x).mp hdx
      have hsum0 : (0 : N (b + 1)) + G.κ (b + 1) wp + G.d b (-wm) +
          G.T (b + 1) (wt1 - wt2) = 0 := by
        simp only [zero_add, map_neg, map_sub]
        have := hx1.symm.trans hx2
        rw [← sub_eq_zero] at this
        simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using this
      obtain ⟨_, hwp, _, _⟩ := G.EW_directSum_inj W hW b (zero_mem _) hp (neg_mem hm)
        (sub_mem ht1 ht2) hsum0
      subst hwp; rw [hx1, map_zero, zero_add]; exact ⟨wt1, rfl⟩
    · intro hx
      obtain ⟨w, hw, rfl⟩ := (hT_eq_W (b + 1) x).mp hx
      exact ⟨(hκ_mem b _).mpr ⟨0, zero_mem _, w, hw, by simp⟩,
        (hd_mem b _).mpr ⟨0, zero_mem _, w, hw, by simp⟩⟩
  have hκ_comap : ∀ b, (G.I (b + 1)).comap (G.κ (b + 1)) = G.Ksub (b + 2) := fun b ↦ by
    ext x; rw [Submodule.mem_comap, GradedCartierOps.Ksub, LinearMap.mem_ker]
    have hx : x ∈ G.EW W (b + 2) := by rw [hEW_top (b + 2) (by omega)]; trivial
    obtain ⟨w0, h0, wp, hp, wm, hm, wt, ht, rfl⟩ := (hEW_mem (b + 1) x).mp hx
    have hTx : G.T (b + 2) (w0 + G.κ (b + 2) wp + G.d (b + 1) wm + G.T (b + 2) wt) =
        G.T (b + 2) w0 := by
      simp only [map_add, G.T_comp_κ, G.T_comp_d, G.T_sq, add_zero]
    have hκx : G.κ (b + 1) (w0 + G.κ (b + 2) wp + G.d (b + 1) wm + G.T (b + 2) wt) =
        G.κ (b + 1) w0 + G.T (b + 1) wm := by
      have hκ_sq : G.κ (b + 1) (G.κ (b + 2) wp) = 0 := LinearMap.congr_fun (G.κ_sq (b + 1)) wp
      simp only [map_add, hκ_sq, G.κ_comp_T, add_zero]; rfl
    rw [hTx, hκx]
    constructor
    · intro hmem
      obtain ⟨w', hw', hw'eq⟩ := (hT_eq_W (b + 1) _).mp hmem
      have hsum0 : (0 : N (b + 1)) + G.κ (b + 1) w0 + G.d b 0 + G.T (b + 1) (wm - w') = 0 := by
        simp only [zero_add, map_zero, map_sub]
        have := hw'eq.symm
        rw [← sub_eq_zero] at this
        simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using this
      obtain ⟨_, hw0, _, _⟩ := G.EW_directSum_inj W hW b (zero_mem _) h0 (zero_mem _)
        (sub_mem hm hw') hsum0
      rw [hw0, map_zero]
    · intro hTw0
      have hw0 : w0 = 0 :=
        Submodule.disjoint_def.mp (hW (b + 2)).disjoint w0 h0 (LinearMap.mem_ker.mpr hTw0)
      rw [hw0, map_zero, zero_add]; exact ⟨wm, rfl⟩
  have hd_comap : ∀ b, (G.I (b + 2)).comap (G.d (b + 1)) = G.Ksub (b + 1) := fun b ↦ by
    ext x; rw [Submodule.mem_comap, GradedCartierOps.Ksub, LinearMap.mem_ker]
    have hx : x ∈ G.EW W (b + 1) ⊔ M'' (b + 1) := by rw [(hEW_compl (b + 1)).sup_eq_top]; trivial
    rcases Submodule.mem_sup.mp hx with ⟨e, he, q, hq, rfl⟩
    obtain ⟨w0, h0, wp, hp, wm, hm, wt, ht, rfl⟩ := (hEW_mem b e).mp he
    have hTq : G.T (b + 1) q = 0 := by
      rw [GradedCartierOps.T, LinearMap.comp_apply, hMd (b + 1) q hq, map_zero]
    have hTx : G.T (b + 1) (w0 + G.κ (b + 1) wp + G.d b wm + G.T (b + 1) wt + q) =
        G.T (b + 1) w0 := by
      simp only [map_add, G.T_comp_κ, G.T_comp_d, G.T_sq, hTq, add_zero]
    have hdx : G.d (b + 1) (w0 + G.κ (b + 1) wp + G.d b wm + G.T (b + 1) wt + q) =
        G.d (b + 1) w0 - G.T (b + 2) wp := by
      have hd_sq : G.d (b + 1) (G.d b wm) = 0 := LinearMap.congr_fun (G.d_sq b) wm
      simp only [map_add, G.d_comp_κ_eq_neg_T, hd_sq, G.d_comp_T, hMd (b + 1) q hq, add_zero,
        sub_eq_add_neg]
    rw [hTx, hdx]
    constructor
    · intro hmem
      obtain ⟨w', hw', hw'eq⟩ := (hT_eq_W (b + 2) _).mp hmem
      have hsum0 : (0 : N (b + 2)) + G.κ (b + 2) 0 + G.d (b + 1) w0 +
          G.T (b + 2) (-wp - w') = 0 := by
        simp only [zero_add, map_zero, map_sub, map_neg]
        have := hw'eq.symm
        rw [← sub_eq_zero] at this
        simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using this
      obtain ⟨_, _, hw0, _⟩ := G.EW_directSum_inj W hW (b + 1) (zero_mem _) (zero_mem _) h0
        (sub_mem (neg_mem hp) hw') hsum0
      rw [hw0, map_zero]
    · intro hTw0
      have hw0 : w0 = 0 :=
        Submodule.disjoint_def.mp (hW (b + 1)).disjoint w0 h0 (LinearMap.mem_ker.mpr hTw0)
      rw [hw0, map_zero, zero_sub]; exact ⟨-wp, by rw [map_neg]⟩
  have hKS_ge2 : ∀ b, 2 ≤ b → G.Ksub b = G.Ssub b := fun b hb2 ↦ by
    obtain ⟨m, rfl⟩ : ∃ m, b = m + 1 := ⟨b - 1, (Nat.sub_add_cancel (by omega)).symm⟩
    apply le_antisymm _ (hS_le_K m)
    intro x hx
    have hxEW : x ∈ G.EW W (m + 1) := by rw [hEW_top (m + 1) hb2]; trivial
    obtain ⟨w0, h0, wp, hp, wm, hm, wt, ht, rfl⟩ := (hEW_mem m x).mp hxEW
    have hTw0 : G.T (m + 1) w0 = 0 := by
      have := LinearMap.mem_ker.mp hx
      simp only [map_add, G.T_comp_κ, G.T_comp_d, G.T_sq, add_zero] at this
      exact this
    have hw0 : w0 = 0 :=
      Submodule.disjoint_def.mp (hW (m + 1)).disjoint w0 h0 (LinearMap.mem_ker.mpr hTw0)
    subst hw0; rw [zero_add, add_assoc]
    exact Submodule.add_mem_sup ⟨wp, rfl⟩ ((hd_mem m _).mpr ⟨wm, hm, wt, ht, rfl⟩)
  have hκS1 : ∀ x ∈ G.Ssub 1, G.κ 0 x = 0 := fun x hx ↦ by
    rcases Submodule.mem_sup.mp hx with ⟨a, ha, q, hq, rfl⟩
    rw [map_add]
    rcases ha with ⟨y, rfl⟩
    rcases hq with ⟨z, rfl⟩
    have h1 : G.κ 0 (G.κ 1 y) = 0 := LinearMap.congr_fun (G.κ_sq 0) y
    have h2 : G.κ 0 (G.d 0 z) = 0 := LinearMap.congr_fun G.T0_zero z
    rw [h1, h2, add_zero]
  have hκK1 : ∀ x ∈ G.Ksub 1, G.κ 0 x ∈ LinearMap.ker (G.d 0) := fun x hx ↦ by
    rw [LinearMap.mem_ker, G.d_comp_κ_eq_neg_T, LinearMap.mem_ker.mp hx, neg_zero]
  have hκK1_ker : LinearMap.ker ((G.κ 0).comp (G.Ksub 1).subtype) =
      (G.Ssub 1).comap (G.Ksub 1).subtype := by
    ext ⟨x, hx⟩
    rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.coe_subtype, Submodule.mem_comap]
    constructor
    · intro h0
      have hxκ : x ∈ LinearMap.ker (G.κ 0) := LinearMap.mem_ker.mpr h0
      rw [G.κ_exact 0] at hxκ
      exact Submodule.mem_sup_left hxκ
    · intro hxS; exact hκS1 x hxS
  have hκK1_surj : ∀ y ∈ LinearMap.ker (G.d 0), ∃ x ∈ G.Ksub 1, G.κ 0 x = y := fun y hy ↦ by
    have hyM : y ∈ M'' 0 := hM0 ▸ hy
    let z := eM.symm ⟨y, hyM⟩
    refine ⟨z.1, ?_, ?_⟩
    · rw [GradedCartierOps.Ksub, LinearMap.mem_ker, GradedCartierOps.T, LinearMap.comp_apply,
        hMd 1 z.1 z.2, map_zero]
    · rw [← heM z, LinearEquiv.apply_symm_apply]
  exact ⟨fun b ↦ ⟨hI_le_S b, hS_le_K b⟩, hinf, hκ_comap, hd_comap, hKS_ge2, hrange_d0,
    hκS1, hκK1, hκK1_ker, hκK1_surj⟩

private noncomputable def quotProdEquivProdQuot {M N : Type*} [AddCommGroup M] [Module K M]
    [AddCommGroup N] [Module K N] (P : Submodule K M) (Q : Submodule K N) :
    ((M × N) ⧸ P.prod Q) ≃ₗ[K] (M ⧸ P) × (N ⧸ Q) :=
  LinearEquiv.ofBijective
    (Submodule.liftQ (P.prod Q) (LinearMap.prodMap P.mkQ Q.mkQ) fun ⟨a, b⟩ hab ↦ by
      rw [LinearMap.mem_ker, LinearMap.prodMap_apply, Prod.mk_eq_zero]
      exact ⟨(Submodule.Quotient.mk_eq_zero P).mpr hab.1,
        (Submodule.Quotient.mk_eq_zero Q).mpr hab.2⟩) <| by
    refine ⟨?_, ?_⟩
    · rw [injective_iff_map_eq_zero]
      intro q hq
      rcases Submodule.Quotient.mk_surjective _ q with ⟨⟨a, b⟩, rfl⟩
      rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_prod]
      have h1 : P.mkQ a = 0 := congrArg Prod.fst hq
      have h2 : Q.mkQ b = 0 := congrArg Prod.snd hq
      exact ⟨(Submodule.Quotient.mk_eq_zero P).mp h1, (Submodule.Quotient.mk_eq_zero Q).mp h2⟩
    · rintro ⟨q₁, q₂⟩
      rcases Submodule.Quotient.mk_surjective _ q₁ with ⟨a, rfl⟩
      rcases Submodule.Quotient.mk_surjective _ q₂ with ⟨b, rfl⟩
      exact ⟨Submodule.Quotient.mk (a, b), rfl⟩

private lemma GradedCartierOps.equivariant_first_isom {K : Type*} [Field K]
    {A B : Type*} [AddCommGroup A] [Module K A] [AddCommGroup B] [Module K B]
    (f : A →ₗ[K] B) (uA : Module.End K A) (uB : Module.End K B)
    (hf : ∀ x, f (uA x) = uB (f x))
    (Ksub : Submodule K A) (Isub : Submodule K B)
    (hK_inv : ∀ x ∈ Ksub, uA x ∈ Ksub) (hI_inv : ∀ y ∈ Isub, uB y ∈ Isub)
    (hK : Ksub = LinearMap.ker f) (hI : Isub = LinearMap.range f) :
    ∃ e : (A ⧸ Ksub) ≃ₗ[K] Isub,
      ∀ q, e (Submodule.mapQ Ksub Ksub uA hK_inv q) = (uB.restrict hI_inv) (e q) := by
  subst hK; subst hI
  let g : A →ₗ[K] LinearMap.range f := f.rangeRestrict
  have hker_g : LinearMap.ker g = LinearMap.ker f := by ext x; simp [g]
  have hsurj_g : Function.Surjective g := by rintro ⟨_, ⟨x, rfl⟩⟩; exact ⟨x, rfl⟩
  let e0 := Submodule.liftQ (LinearMap.ker f) g (le_of_eq hker_g.symm)
  refine ⟨LinearEquiv.ofBijective e0 ⟨?_, ?_⟩, fun q ↦ ?_⟩
  · rw [injective_iff_map_eq_zero]; intro q hq
    rcases Submodule.Quotient.mk_surjective _ q with ⟨x, rfl⟩
    rw [Submodule.Quotient.mk_eq_zero, ← hker_g]; exact LinearMap.mem_ker.mpr hq
  · intro z; rcases hsurj_g z with ⟨x, rfl⟩; exact ⟨Submodule.Quotient.mk x, rfl⟩
  · rcases Submodule.Quotient.mk_surjective _ q with ⟨x, rfl⟩
    apply Subtype.ext; exact hf x

private lemma GradedCartierOps.equivariant_sup_quotient_of_eq {K : Type*} [Field K]
    {A : Type*} [AddCommGroup A] [Module K A]
    (u : Module.End K A) (S P Q R : Submodule K A)
    (hS : S = P ⊔ Q) (hinf : P ⊓ Q = R)
    (hS_inv : ∀ x ∈ S, u x ∈ S)
    (hP_inv : ∀ x ∈ P, u x ∈ P) (hQ_inv : ∀ x ∈ Q, u x ∈ Q) (hR_inv : ∀ x ∈ R, u x ∈ R) :
    ∃ e : (S ⧸ R.comap S.subtype) ≃ₗ[K]
        (P ⧸ R.comap P.subtype) × (Q ⧸ R.comap Q.subtype),
      ∀ q, e (Submodule.mapQ (R.comap S.subtype) (R.comap S.subtype)
          (u.restrict hS_inv) (fun ⟨x, _⟩ hx ↦ hR_inv x hx) q) =
        (LinearMap.prodMap
          (Submodule.mapQ (R.comap P.subtype) (R.comap P.subtype) (u.restrict hP_inv)
            (fun ⟨x, _⟩ hx ↦ hR_inv x hx))
          (Submodule.mapQ (R.comap Q.subtype) (R.comap Q.subtype) (u.restrict hQ_inv)
            (fun ⟨x, _⟩ hx ↦ hR_inv x hx))) (e q) := by
  subst hS
  have hRQ : R ≤ Q := hinf ▸ inf_le_right
  let addMap : (P × Q) →ₗ[K] (P ⊔ Q : Submodule K A) :=
    { toFun := fun pq ↦ ⟨pq.1.1 + pq.2.1, Submodule.add_mem_sup pq.1.2 pq.2.2⟩
      map_add' := fun _ _ ↦ Subtype.ext (by simp [add_add_add_comm])
      map_smul' := fun r _ ↦ Subtype.ext (by simp [smul_add]) }
  let φ : (P × Q) →ₗ[K] ((P ⊔ Q : Submodule K A) ⧸ R.comap (P ⊔ Q).subtype) :=
    (R.comap (P ⊔ Q).subtype).mkQ.comp addMap
  have hker_φ : LinearMap.ker φ = (R.comap P.subtype).prod (R.comap Q.subtype) := by
    ext ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    rw [LinearMap.mem_ker, Submodule.mem_prod, Submodule.mem_comap, Submodule.mem_comap]
    change (R.comap (P ⊔ Q).subtype).mkQ ⟨a + b, _⟩ = 0 ↔ a ∈ R ∧ b ∈ R
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap]
    change a + b ∈ R ↔ a ∈ R ∧ b ∈ R
    constructor
    · intro hab
      have haR : a ∈ R := by
        have h1 : a = (a + b) - b := by abel
        have haQ : a ∈ Q := by rw [h1]; exact Q.sub_mem (hRQ hab) hb
        rw [← hinf]; exact ⟨ha, haQ⟩
      have hbR : b ∈ R := by
        have h1 : b = (a + b) - a := by abel
        rw [h1]; exact R.sub_mem hab haR
      exact ⟨haR, hbR⟩
    · rintro ⟨haR, hbR⟩; exact R.add_mem haR hbR
  have hsurj_φ : Function.Surjective φ := by
    intro q
    rcases Submodule.Quotient.mk_surjective _ q with ⟨⟨x, hx⟩, rfl⟩
    rcases Submodule.mem_sup.mp hx with ⟨a, ha, b, hb, rfl⟩
    exact ⟨(⟨a, ha⟩, ⟨b, hb⟩), rfl⟩
  let ePQ : ((P × Q) ⧸ (R.comap P.subtype).prod (R.comap Q.subtype)) ≃ₗ[K]
      ((P ⊔ Q : Submodule K A) ⧸ R.comap (P ⊔ Q).subtype) :=
    LinearEquiv.ofBijective (Submodule.liftQ _ φ (le_of_eq hker_φ.symm)) <| by
      refine ⟨?_, ?_⟩
      · rw [injective_iff_map_eq_zero]; intro q hq
        rcases Submodule.Quotient.mk_surjective _ q with ⟨x, rfl⟩
        rw [Submodule.Quotient.mk_eq_zero, ← hker_φ]; exact LinearMap.mem_ker.mpr hq
      · intro z; rcases hsurj_φ z with ⟨x, rfl⟩; exact ⟨Submodule.Quotient.mk x, rfl⟩
  let eSplit := quotProdEquivProdQuot K (R.comap P.subtype) (R.comap Q.subtype)
  refine ⟨ePQ.symm.trans eSplit, fun q ↦ ?_⟩
  rcases Submodule.Quotient.mk_surjective _ q with ⟨⟨x, hx⟩, rfl⟩
  rcases Submodule.mem_sup.mp hx with ⟨a, ha, b, hb, rfl⟩
  have h1 : (Submodule.Quotient.mk ⟨a + b, Submodule.add_mem_sup ha hb⟩ :
      (P ⊔ Q : Submodule K A) ⧸ R.comap (P ⊔ Q).subtype) =
      ePQ (Submodule.Quotient.mk (⟨a, ha⟩, ⟨b, hb⟩)) := rfl
  have h2 : Submodule.mapQ (R.comap (P ⊔ Q).subtype) (R.comap (P ⊔ Q).subtype)
      (u.restrict hS_inv) (fun ⟨x, _⟩ hx ↦ hR_inv x hx)
      (Submodule.Quotient.mk ⟨a + b, Submodule.add_mem_sup ha hb⟩) =
      ePQ (Submodule.Quotient.mk (⟨u a, hP_inv a ha⟩, ⟨u b, hQ_inv b hb⟩)) := by
    change Submodule.Quotient.mk (p := R.comap (P ⊔ Q).subtype) ⟨u (a + b), _⟩ =
      Submodule.Quotient.mk (p := R.comap (P ⊔ Q).subtype) ⟨u a + u b, _⟩
    congr 1; apply Subtype.ext; exact map_add u a b
  rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, h2, ePQ.symm_apply_apply,
    h1, ePQ.symm_apply_apply]
  rfl

private lemma GradedCartierOps.equivariant_sub_quotient_isom {K : Type*} [Field K]
    {A B : Type*} [AddCommGroup A] [Module K A] [AddCommGroup B] [Module K B]
    (f : A →ₗ[K] B) (uA : Module.End K A) (uB : Module.End K B)
    (hf : ∀ x, f (uA x) = uB (f x))
    (K1 S1 : Submodule K A) (K0 : Submodule K B)
    (hK1_inv : ∀ x ∈ K1, uA x ∈ K1) (hS1_inv : ∀ x ∈ S1, uA x ∈ S1)
    (hK0_inv : ∀ y ∈ K0, uB y ∈ K0)
    (hmap : ∀ x ∈ K1, f x ∈ K0)
    (hker : ∀ x ∈ K1, f x = 0 ↔ x ∈ S1)
    (hsurj : ∀ y ∈ K0, ∃ x ∈ K1, f x = y) :
    ∃ e : (K1 ⧸ S1.comap K1.subtype) ≃ₗ[K] K0,
      ∀ q, e (Submodule.mapQ (S1.comap K1.subtype) (S1.comap K1.subtype)
          (uA.restrict hK1_inv) (fun ⟨x, _⟩ hx ↦ hS1_inv x hx) q) =
        (uB.restrict hK0_inv) (e q) := by
  let φ : K1 →ₗ[K] K0 := (f.comp K1.subtype).codRestrict K0 fun ⟨x, hx⟩ ↦ hmap x hx
  have hker_φ : LinearMap.ker φ = S1.comap K1.subtype := by
    ext ⟨x, hx⟩
    rw [LinearMap.mem_ker, Submodule.mem_comap]
    change (⟨f x, _⟩ : K0) = 0 ↔ x ∈ S1
    rw [Subtype.ext_iff, ZeroMemClass.coe_zero]
    exact hker x hx
  have hsurj_φ : Function.Surjective φ := by
    rintro ⟨y, hy⟩; obtain ⟨x, hx, rfl⟩ := hsurj y hy; exact ⟨⟨x, hx⟩, rfl⟩
  let e0 := Submodule.liftQ (S1.comap K1.subtype) φ (le_of_eq hker_φ.symm)
  refine ⟨LinearEquiv.ofBijective e0 ⟨?_, ?_⟩, fun q ↦ ?_⟩
  · rw [injective_iff_map_eq_zero]; intro q hq
    rcases Submodule.Quotient.mk_surjective _ q with ⟨x, rfl⟩
    rw [Submodule.Quotient.mk_eq_zero, ← hker_φ]; exact LinearMap.mem_ker.mpr hq
  · intro z; rcases hsurj_φ z with ⟨x, rfl⟩; exact ⟨Submodule.Quotient.mk x, rfl⟩
  · rcases Submodule.Quotient.mk_surjective _ q with ⟨⟨x, hx⟩, rfl⟩
    apply Subtype.ext; exact hf x

private lemma GradedCartierOps.equivariant_quotient_isom {K : Type*} [Field K]
    {A B : Type*} [AddCommGroup A] [Module K A] [AddCommGroup B] [Module K B]
    (f : A →ₗ[K] B) (uA : Module.End K A) (uB : Module.End K B)
    (hf : ∀ x, f (uA x) = uB (f x))
    (P : Submodule K A) (Q : Submodule K B)
    (hP_inv : ∀ x ∈ P, uA x ∈ P) (hQ_inv : ∀ y ∈ Q, uB y ∈ Q)
    (hcomap : Q.comap f = P) :
    have hrange_inv : ∀ y ∈ LinearMap.range f, uB y ∈ LinearMap.range f := by
      rintro _ ⟨x, rfl⟩; exact ⟨uA x, hf x⟩
    ∃ e : (A ⧸ P) ≃ₗ[K] (LinearMap.range f ⧸ Q.comap (LinearMap.range f).subtype),
      ∀ q, e (Submodule.mapQ P P uA hP_inv q) =
        Submodule.mapQ (Q.comap (LinearMap.range f).subtype)
          (Q.comap (LinearMap.range f).subtype) (uB.restrict hrange_inv)
          (fun ⟨y, _⟩ hy ↦ hQ_inv y hy) (e q) := by
  intro hrange_inv
  let g : A →ₗ[K] (LinearMap.range f ⧸ Q.comap (LinearMap.range f).subtype) :=
    (Q.comap (LinearMap.range f).subtype).mkQ.comp (f.rangeRestrict)
  have hker : LinearMap.ker g = P := by
    ext x
    rw [LinearMap.mem_ker, ← hcomap, Submodule.mem_comap]
    change (Q.comap (LinearMap.range f).subtype).mkQ ⟨f x, ⟨x, rfl⟩⟩ = 0 ↔ f x ∈ Q
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap]
    rfl
  have hsurj : Function.Surjective g := by
    intro q
    rcases Submodule.Quotient.mk_surjective _ q with ⟨⟨_, ⟨x, rfl⟩⟩, rfl⟩
    exact ⟨x, rfl⟩
  let e0 := Submodule.liftQ P g (le_of_eq hker.symm)
  have hbij : Function.Bijective e0 := by
    refine ⟨?_, ?_⟩
    · rw [injective_iff_map_eq_zero]
      intro q hq
      rcases Submodule.Quotient.mk_surjective _ q with ⟨x, rfl⟩
      rw [Submodule.Quotient.mk_eq_zero, ← hker]
      exact LinearMap.mem_ker.mpr hq
    · intro z
      rcases hsurj z with ⟨x, rfl⟩
      exact ⟨Submodule.Quotient.mk x, rfl⟩
  refine ⟨LinearEquiv.ofBijective e0 hbij, fun q ↦ ?_⟩
  rcases Submodule.Quotient.mk_surjective _ q with ⟨x, rfl⟩
  change Submodule.Quotient.mk (p := Q.comap (LinearMap.range f).subtype) ⟨f (uA x), _⟩ =
    Submodule.Quotient.mk (p := Q.comap (LinearMap.range f).subtype) ⟨uB (f x), _⟩
  congr 1; apply Subtype.ext; exact hf x

end GradedCartierAbstract

private lemma isCompl_map_linearEquiv {M N : Type*} [AddCommGroup M] [Module K M]
    [AddCommGroup N] [Module K N] (e : M ≃ₗ[K] N) {A B : Submodule K M} (h : IsCompl A B) :
    IsCompl (A.map e.toLinearMap) (B.map e.toLinearMap) := by
  constructor
  · rw [Submodule.disjoint_def]
    intro y hyA hyB
    rcases hyA with ⟨a, ha, rfl⟩
    rcases hyB with ⟨b, hb, hab⟩
    have hEq : b = a := e.injective hab
    subst hEq
    rw [Submodule.disjoint_def.mp h.disjoint b ha hb, map_zero]
  · rw [codisjoint_iff, eq_top_iff]
    intro y _
    have hmem : e.symm y ∈ A ⊔ B := by rw [h.sup_eq_top]; trivial
    rcases Submodule.mem_sup.mp hmem with ⟨a, ha, b, hb, hab⟩
    have hy : y = e a + e b := by
      have := congrArg e hab
      rw [LinearEquiv.apply_symm_apply, map_add] at this
      exact this.symm
    rw [hy]
    exact Submodule.add_mem_sup ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩

private noncomputable def quotEquivOfMap {M N : Type*} [AddCommGroup M] [Module K M]
    [AddCommGroup N] [Module K N] (P : Submodule K M) (Q : Submodule K N)
    (e : M ≃ₗ[K] N) (hmap : P.map e.toLinearMap = Q) :
    (M ⧸ P) ≃ₗ[K] (N ⧸ Q) :=
  LinearEquiv.ofBijective
    (Submodule.liftQ P (Q.mkQ.comp e.toLinearMap) fun x hx ↦ by
      rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero, ← hmap]
      exact ⟨x, hx, rfl⟩) <| by
    refine ⟨?_, ?_⟩
    · rw [injective_iff_map_eq_zero]
      intro q hq
      rcases Submodule.Quotient.mk_surjective _ q with ⟨x, rfl⟩
      rw [Submodule.Quotient.mk_eq_zero]
      have hxQ : e x ∈ Q := (Submodule.Quotient.mk_eq_zero Q).mp hq
      rw [← hmap] at hxQ
      rcases hxQ with ⟨y, hy, hyx⟩
      exact e.injective hyx ▸ hy
    · intro q
      rcases Submodule.Quotient.mk_surjective _ q with ⟨y, rfl⟩
      exact ⟨Submodule.Quotient.mk (e.symm y), by
        change Submodule.Quotient.mk (e (e.symm y)) = Submodule.Quotient.mk y
        rw [LinearEquiv.apply_symm_apply]⟩

private def DegPStrandExt (p d b : ℕ) : Type _ :=
  ↥(if b ≤ p then (⊤ : Submodule K (DegPStrand K p d b)) else ⊥)

private noncomputable instance degPStrandExtAddCommGroup (p d b : ℕ) :
    AddCommGroup (DegPStrandExt K p d b) := by
  unfold DegPStrandExt; infer_instance

private noncomputable instance degPStrandExtModule (p d b : ℕ) :
    Module K (DegPStrandExt K p d b) := by
  unfold DegPStrandExt; infer_instance

private noncomputable instance degPStrandExtFiniteDimensional (p d b : ℕ) :
    FiniteDimensional K (DegPStrandExt K p d b) := by
  unfold DegPStrandExt; infer_instance

private noncomputable def degPStrandExtEquiv {p d b : ℕ} (hb : b ≤ p) :
    DegPStrandExt K p d b ≃ₗ[K] DegPStrand K p d b :=
  (LinearEquiv.ofEq _ _ (show (if b ≤ p then (⊤ : Submodule K (DegPStrand K p d b)) else ⊥) = ⊤
    by simp only [hb, ↓reduceIte])).trans Submodule.topEquiv

private lemma finrank_ker_conj {A B C D : Type*} [AddCommGroup A] [Module K A]
    [AddCommGroup B] [Module K B] [AddCommGroup C] [Module K C] [AddCommGroup D] [Module K D]
    (e₁ : A ≃ₗ[K] B) (e₂ : C ≃ₗ[K] D) (f : B →ₗ[K] C) :
    finrank K (LinearMap.ker (e₂.toLinearMap.comp (f.comp e₁.toLinearMap))) =
      finrank K (LinearMap.ker f) := by
  let eKer : LinearMap.ker (e₂.toLinearMap.comp (f.comp e₁.toLinearMap)) ≃ₗ[K] LinearMap.ker f :=
    { toFun := fun x ↦ ⟨e₁ x.1, by
        have hx := LinearMap.mem_ker.mp x.2
        simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at hx
        exact LinearMap.mem_ker.mpr (e₂.injective (by simpa using hx))⟩
      map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _)
      map_smul' := fun _ _ ↦ Subtype.ext (map_smul _ _ _)
      invFun := fun y ↦ ⟨e₁.symm y.1, by
        simp only [LinearMap.mem_ker, LinearMap.comp_apply, LinearEquiv.coe_coe,
          LinearEquiv.apply_symm_apply, LinearMap.mem_ker.mp y.2, map_zero]⟩
      left_inv := fun _ ↦ Subtype.ext (LinearEquiv.symm_apply_apply _ _)
      right_inv := fun _ ↦ Subtype.ext (LinearEquiv.apply_symm_apply _ _) }
  exact eKer.finrank_eq

private lemma degPStrandExt_subsingleton (p : ℕ) [Fact p.Prime] [CharP K p] (d b : ℕ)
    (hb : p < b) : Subsingleton (DegPStrandExt K p d b) :=
  ⟨fun x y ↦ Subtype.ext <| by
    have hx := x.2
    have hy := y.2
    simp only [show ¬ b ≤ p by omega, ↓reduceIte, Submodule.mem_bot] at hx hy
    rw [hx, hy]⟩

private lemma degPStrandExt_κ_exact (p : ℕ) [Fact p.Prime] [CharP K p] (d b : ℕ) :
    let κ_ext (m : ℕ) : DegPStrandExt K p d (m + 1) →ₗ[K] DegPStrandExt K p d m :=
      if h : m < p then
        (degPStrandExtEquiv K (le_of_lt h)).symm.toLinearMap.comp
          ((degPStrandCongr K (Nat.add_sub_cancel m 1)).toLinearMap.comp
            ((strandKappa K p d (m + 1) (Nat.succ_le_succ (Nat.zero_le m)) h).comp
              (degPStrandExtEquiv K (by omega : m + 1 ≤ p)).toLinearMap))
      else 0
    LinearMap.ker (κ_ext b) = LinearMap.range (κ_ext (b + 1)) := by
  intro κ_ext
  have hkc := degPStrand_koszul_and_cartier K p d (1 : Module.End K (Fin d → K))
  by_cases h1 : b + 1 < p
  · have h0 : b < p := by omega
    ext x
    simp only [LinearMap.mem_ker, LinearMap.mem_range, κ_ext, h0, h1, ↓reduceDIte,
      LinearMap.comp_apply, LinearEquiv.coe_coe]
    have hker_eq := hkc.2.2.1 (b + 1) (by omega) h1
    have hiff : degPStrandExtEquiv K (by omega : b + 1 ≤ p) x ∈
        LinearMap.ker (strandKappa K p d (b + 1) (by omega) h0) ↔
        degPStrandExtEquiv K (by omega : b + 1 ≤ p) x ∈
        LinearMap.range ((degPStrandCongr K (Nat.add_sub_cancel (b + 1) 1)).toLinearMap.comp
          (strandKappa K p d (b + 2) (by omega) h1)) := by rw [hker_eq]
    constructor
    · intro hx0
      have hx_ker : degPStrandExtEquiv K (by omega : b + 1 ≤ p) x ∈
          LinearMap.ker (strandKappa K p d (b + 1) (by omega) h0) := by
        rw [LinearMap.mem_ker]
        exact (degPStrandCongr K (Nat.add_sub_cancel b 1)).injective
          ((degPStrandExtEquiv K (le_of_lt h0)).symm.injective (by simpa using hx0))
      rcases hiff.mp hx_ker with ⟨z, hz⟩
      refine ⟨(degPStrandExtEquiv K (by omega : b + 1 + 1 ≤ p)).symm z, ?_⟩
      rw [LinearEquiv.apply_symm_apply]
      apply (degPStrandExtEquiv K (by omega : b + 1 ≤ p)).injective
      rw [LinearEquiv.apply_symm_apply]
      exact hz
    · rintro ⟨z, rfl⟩
      rw [LinearEquiv.apply_symm_apply]
      have hz_mem : degPStrandCongr K (Nat.add_sub_cancel (b + 1) 1)
          (strandKappa K p d (b + 2) (by omega) h1
            (degPStrandExtEquiv K (by omega : b + 1 + 1 ≤ p) z)) ∈
          LinearMap.ker (strandKappa K p d (b + 1) (by omega) h0) := by
        rw [hker_eq]; exact ⟨degPStrandExtEquiv K (by omega : b + 1 + 1 ≤ p) z, rfl⟩
      rw [LinearMap.mem_ker.mp hz_mem, map_zero, map_zero]
  · by_cases h0 : b < p
    · have hbp : b + 1 = p := by omega
      ext x
      simp only [LinearMap.mem_ker, LinearMap.mem_range, κ_ext, h0, h1, ↓reduceDIte,
        LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.zero_apply]
      constructor
      · intro hx0
        have hx_kap : strandKappa K p d (b + 1) (by omega) h0
            (degPStrandExtEquiv K (by omega : b + 1 ≤ p) x) = 0 :=
          (degPStrandCongr K (Nat.add_sub_cancel b 1)).injective
            ((degPStrandExtEquiv K (le_of_lt h0)).symm.injective (by simpa using hx0))
        have hinj_p : ∀ (m : ℕ) (hm : m + 1 = p) (hm_lt : m < p)
            (y : DegPStrand K p d (m + 1)),
            strandKappa K p d (m + 1) (by omega) hm_lt y = 0 → y = 0 := by
          intro m hm hm_lt y hy; subst hm
          have hmem : y ∈ LinearMap.ker (strandKappa K (m + 1) d (m + 1) (by omega) le_rfl) :=
            LinearMap.mem_ker.mpr hy
          rw [hkc.2.2.2.1, Submodule.mem_bot] at hmem; exact hmem
        have hxeq : x = 0 := (degPStrandExtEquiv K (by omega : b + 1 ≤ p)).injective
          (by rw [map_zero]; exact hinj_p b hbp h0 _ hx_kap)
        exact ⟨0, hxeq.symm⟩
      · rintro ⟨_, rfl⟩
        rw [map_zero, map_zero, map_zero, map_zero]
    · have := degPStrandExt_subsingleton (K := K) p d (b + 1) (by omega)
      ext x
      rw [Subsingleton.elim x 0]
      simp only [LinearMap.mem_ker, LinearMap.mem_range, map_zero]
      exact ⟨fun _ ↦ ⟨0, map_zero _⟩, fun _ ↦ trivial⟩

private lemma degPStrandExt_d_exact_ge2 (p : ℕ) [Fact p.Prime] [CharP K p] (d b : ℕ)
    (hb1 : 1 ≤ b) :
    let d_ext (m : ℕ) : DegPStrandExt K p d m →ₗ[K] DegPStrandExt K p d (m + 1) :=
      if h : m < p then
        (degPStrandExtEquiv K (by omega : m + 1 ≤ p)).symm.toLinearMap.comp
          ((strandDiff K p d m h).comp (degPStrandExtEquiv K (le_of_lt h)).toLinearMap)
      else 0
    LinearMap.ker (d_ext (b + 1)) = LinearMap.range (d_ext b) := by
  intro d_ext
  have hkc := degPStrand_koszul_and_cartier K p d (1 : Module.End K (Fin d → K))
  by_cases h1 : b + 1 < p
  · have h0 : b < p := by omega
    ext x
    simp only [LinearMap.mem_ker, LinearMap.mem_range, d_ext, h0, h1, ↓reduceDIte,
      LinearMap.comp_apply, LinearEquiv.coe_coe]
    have hker_eq := hkc.2.2.2.2.2.2.1 (b + 1) (by omega) h1
    have hiff : degPStrandExtEquiv K (by omega : b + 1 ≤ p) x ∈
        LinearMap.ker (strandDiff K p d (b + 1) h1) ↔
        degPStrandExtEquiv K (by omega : b + 1 ≤ p) x ∈
        LinearMap.range
          ((degPStrandCongr K (Nat.sub_add_cancel (by omega : 1 ≤ b + 1))).toLinearMap.comp
            (strandDiff K p d (b + 1 - 1) (by omega))) := by rw [hker_eq]
    constructor
    · intro hx0
      have hx_ker : degPStrandExtEquiv K (by omega : b + 1 ≤ p) x ∈
          LinearMap.ker (strandDiff K p d (b + 1) h1) :=
        LinearMap.mem_ker.mpr ((degPStrandExtEquiv K (by omega : b + 1 + 1 ≤ p)).symm.injective
          (by simpa using hx0))
      rcases hiff.mp hx_ker with ⟨z, hz⟩
      refine ⟨(degPStrandExtEquiv K (le_of_lt h0)).symm z, ?_⟩
      rw [LinearEquiv.apply_symm_apply]
      apply (degPStrandExtEquiv K (by omega : b + 1 ≤ p)).injective
      rw [LinearEquiv.apply_symm_apply]
      exact hz
    · rintro ⟨z, rfl⟩
      rw [LinearEquiv.apply_symm_apply]
      have hz_mem : strandDiff K p d b h0 (degPStrandExtEquiv K (le_of_lt h0) z) ∈
          LinearMap.ker (strandDiff K p d (b + 1) h1) := by
        rw [hker_eq]; exact ⟨degPStrandExtEquiv K (le_of_lt h0) z, rfl⟩
      rw [LinearMap.mem_ker.mp hz_mem, map_zero]
  · by_cases h0 : b < p
    · have hbp : b + 1 = p := by omega
      ext x
      simp only [LinearMap.mem_ker, LinearMap.mem_range, d_ext, h0, h1, ↓reduceDIte,
        LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.zero_apply, true_iff]
      have hsurj_p : ∀ (m : ℕ) (hm : m + 1 = p) (hm_lt : m < p)
          (y : DegPStrand K p d (m + 1)), ∃ z : DegPStrand K p d m,
            strandDiff K p d m hm_lt z = y := by
        intro m hm hm_lt y
        subst hm
        have hmem : y ∈ LinearMap.range
            ((degPStrandCongr K (Nat.sub_add_cancel (by omega : 1 ≤ m + 1))).toLinearMap.comp
              (strandDiff K (m + 1) d (m + 1 - 1) (by omega))) := by
          rw [hkc.2.2.2.2.2.2.2.1]; trivial
        rcases hmem with ⟨z, hz⟩
        exact ⟨z, hz⟩
      obtain ⟨z, hz⟩ := hsurj_p b hbp h0 (degPStrandExtEquiv K (by omega : b + 1 ≤ p) x)
      refine ⟨(degPStrandExtEquiv K (le_of_lt h0)).symm z, ?_⟩
      rw [LinearEquiv.apply_symm_apply, hz, LinearEquiv.symm_apply_apply]
    · have := degPStrandExt_subsingleton (K := K) p d (b + 1) (by omega)
      ext x
      rw [Subsingleton.elim x 0]
      simp only [LinearMap.mem_ker, LinearMap.mem_range, map_zero]
      exact ⟨fun _ ↦ ⟨0, map_zero _⟩, fun _ ↦ trivial⟩

private noncomputable def degPStrandCartierOps (p : ℕ) [Fact p.Prime] [CharP K p]
    (d : ℕ) (u : Module.End K (Fin d → K)) :
    GradedCartierOps (K := K) (N := DegPStrandExt K p d) p d :=
  { d := fun b ↦
      if h : b < p then
        (degPStrandExtEquiv K (by omega : b + 1 ≤ p)).symm.toLinearMap.comp
          ((strandDiff K p d b h).comp (degPStrandExtEquiv K (le_of_lt h)).toLinearMap)
      else 0
    κ := fun b ↦
      if h : b < p then
        (degPStrandExtEquiv K (le_of_lt h)).symm.toLinearMap.comp
          ((degPStrandCongr K (Nat.add_sub_cancel b 1)).toLinearMap.comp
            ((strandKappa K p d (b + 1) (Nat.succ_le_succ (Nat.zero_le b)) h).comp
              (degPStrandExtEquiv K (by omega : b + 1 ≤ p)).toLinearMap))
      else 0
    u := fun b ↦
      if h : b ≤ p then
        (degPStrandExtEquiv K h).symm.toLinearMap.comp
          ((strandAct K u b).comp (degPStrandExtEquiv K h).toLinearMap)
      else 0
    subsingleton_gt := fun b hb ↦ degPStrandExt_subsingleton (K := K) p d b hb
    κ_sq := fun b ↦ by
      ext x
      by_cases h1 : b + 1 < p
      · have h0 : b < p := by omega
        simp only [h0, h1, ↓reduceDIte, LinearMap.comp_apply, LinearEquiv.coe_coe,
          LinearEquiv.apply_symm_apply, LinearMap.zero_apply]
        have hsq : strandKappa K p d (b + 1) (Nat.succ_le_succ (Nat.zero_le b)) h0
            (degPStrandCongr K (Nat.add_sub_cancel (b + 1) 1)
              (strandKappa K p d (b + 1 + 1) (Nat.succ_le_succ (Nat.zero_le (b + 1))) h1
                (degPStrandExtEquiv K (by omega : b + 1 + 1 ≤ p) x))) = 0 :=
          LinearMap.congr_fun
            (strandKappa_sq K p d (b + 1) (Nat.succ_le_succ (Nat.zero_le b)) h1)
            (degPStrandExtEquiv K (by omega : b + 1 + 1 ≤ p) x)
        rw [hsq, map_zero, map_zero]
      · simp [h1]
    d_sq := fun b ↦ by
      ext x
      by_cases h1 : b + 1 < p
      · have h0 : b < p := by omega
        simp only [h0, h1, ↓reduceDIte, LinearMap.comp_apply, LinearEquiv.coe_coe,
          LinearEquiv.apply_symm_apply, LinearMap.zero_apply]
        have hsq := LinearMap.congr_fun (strandDiff_sq K p d b h1)
          (degPStrandExtEquiv K (le_of_lt h0) x)
        simp only [LinearMap.comp_apply, LinearMap.zero_apply] at hsq
        rw [hsq, map_zero]
      · simp [h1]
    anticomm := fun b ↦ by
      have hac := strandDiff_comp_strandKappa_add_eq_zero K p d
      ext x
      by_cases h1 : b + 1 < p
      · have h0 : b < p := by omega
        simp only [h0, h1, ↓reduceDIte, LinearMap.add_apply, LinearMap.comp_apply,
          LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply, LinearMap.zero_apply]
        rw [← map_add]
        have hsum := LinearMap.congr_fun (hac.2.1 (b + 1) (by omega) h1)
          (degPStrandExtEquiv K (by omega : b + 1 ≤ p) x)
        simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
          LinearMap.zero_apply, strandT] at hsum
        have hfirst : strandDiff K p d b h0
            (degPStrandCongr K (Nat.add_sub_cancel b 1)
              (strandKappa K p d (b + 1) (by omega) h0
                (degPStrandExtEquiv K (by omega : b + 1 ≤ p) x))) =
            degPStrandCongr K (Nat.sub_add_cancel (by omega : 1 ≤ b + 1))
              (strandDiff K p d (b + 1 - 1) (by omega)
                (strandKappa K p d (b + 1) (by omega) h0
                  (degPStrandExtEquiv K (by omega : b + 1 ≤ p) x))) := rfl
        rw [hfirst, hsum, map_zero]
      · by_cases h0 : b < p
        · have hbp : b + 1 = p := by omega
          simp only [h0, h1, ↓reduceDIte, LinearMap.add_apply, LinearMap.comp_apply,
            LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply, LinearMap.zero_apply, add_zero]
          have htop : ∀ (m : ℕ) (hm : m + 1 = p) (hm_lt : m < p) (y : DegPStrand K p d (m + 1)),
              strandDiff K p d m hm_lt
                (degPStrandCongr K (Nat.add_sub_cancel m 1)
                  (strandKappa K p d (m + 1) (by omega) hm_lt y)) = 0 := by
            intro m hm hm_lt y
            subst hm
            exact LinearMap.congr_fun hac.2.2 y
          rw [htop b hbp h0, map_zero]
        · simp [h0, h1]
    T0_zero := by
      have hp0 : 0 < p := (Fact.out : p.Prime).pos
      ext x
      simp only [hp0, ↓reduceDIte, LinearMap.comp_apply, LinearEquiv.coe_coe,
        LinearEquiv.apply_symm_apply, LinearMap.zero_apply]
      have h0 := LinearMap.congr_fun (strandDiff_comp_strandKappa_add_eq_zero K p d).1
        (degPStrandExtEquiv K (Nat.zero_le p) x)
      simp only [LinearMap.comp_apply, LinearMap.zero_apply] at h0
      have hid : degPStrandCongr K (p := p) (d := d) (Nat.add_sub_cancel 0 1) =
          LinearEquiv.refl K _ := rfl
      rw [hid, LinearEquiv.refl_apply, h0, map_zero]
    κ0_surj := fun y ↦ by
      have hp0 : 0 < p := (Fact.out : p.Prime).pos
      have hkc := degPStrand_koszul_and_cartier K p d u
      have hmem : degPStrandExtEquiv K (Nat.zero_le p) y ∈
          LinearMap.range (strandKappa K p d 1 le_rfl hp0) := by
        rw [hkc.2.2.2.2.1]; trivial
      obtain ⟨z, hz⟩ := hmem
      refine ⟨(degPStrandExtEquiv K (by omega : 1 ≤ p)).symm z, ?_⟩
      simp only [hp0, ↓reduceDIte, LinearMap.comp_apply, LinearEquiv.coe_coe,
        LinearEquiv.apply_symm_apply]
      have hid : degPStrandCongr K (p := p) (d := d) (Nat.add_sub_cancel 0 1) =
          LinearEquiv.refl K _ := rfl
      rw [hid, LinearEquiv.refl_apply, hz, LinearEquiv.symm_apply_apply]
    κ_exact := fun b ↦ degPStrandExt_κ_exact (K := K) p d b
    d_H0 := by
      have hp0 : 0 < p := (Fact.out : p.Prime).pos
      have hkc := degPStrand_koszul_and_cartier K p d u
      have hEq : (if h : 0 < p then
            (degPStrandExtEquiv K (by omega : 0 + 1 ≤ p)).symm.toLinearMap.comp
              ((strandDiff K p d 0 h).comp (degPStrandExtEquiv K (le_of_lt h)).toLinearMap)
          else 0) =
          (degPStrandExtEquiv K (by omega : 0 + 1 ≤ p)).symm.toLinearMap.comp
            ((strandDiff K p d 0 hp0).comp (degPStrandExtEquiv K (le_of_lt hp0)).toLinearMap) := by
        simp only [hp0, ↓reduceDIte]
      rw [hEq]
      rw [finrank_ker_conj K (degPStrandExtEquiv K (Nat.zero_le p))
        (degPStrandExtEquiv K (by omega : 1 ≤ p)).symm (strandDiff K p d 0 hp0)]
      exact hkc.2.2.2.2.2.1
    d_exact_ge2 := fun b hb1 ↦ degPStrandExt_d_exact_ge2 (K := K) p d b hb1
    d_equiv := fun b x ↦ by
      by_cases h : b < p
      · have hb : b ≤ p := le_of_lt h
        have hb1 : b + 1 ≤ p := by omega
        simp only [h, hb, hb1, ↓reduceDIte, LinearMap.comp_apply, LinearEquiv.coe_coe,
          LinearEquiv.apply_symm_apply, strandDiff_equivariant]
      · simp [h]
    κ_equiv := fun b x ↦ by
      by_cases h : b < p
      · have hb : b ≤ p := le_of_lt h
        have hb1 : b + 1 ≤ p := by omega
        simp only [h, hb, hb1, ↓reduceDIte, LinearMap.comp_apply, LinearEquiv.coe_coe,
          LinearEquiv.apply_symm_apply, strandKappa_equivariant, degPStrandCongr_strandAct]
      · simp [h] }

/-- **Cartier-check §2.3 Step 4 (`E = Λ(κ, d)`-module structure of the degree-`p` strand)**
(`results/half-spin-oddp-cartier-check.md` §2.3, `69a5c3c`):
for every prime `p` and `d : ℕ`, the degree-`p` strand `M = ⨁_{b=0}^p N_b` decomposes as a graded
`E = Λ(κ, d)`-module into `M = EW ⊕ M''`, where:
1. `W_b` complements `ker T_b` (`W_0 = W_p = 0`), generating the free `E`-summand `EW` of degree-`b`
   dimension `2 rank T_b + rank T_{b+1} + rank T_{b-1}` (`rank T_0 = rank T_p = 0`), with total
   dimension `4 ∑_b rank T_b`.
2. `M''` is concentrated in degrees `0` and `1` (`M''_b = 0` for `b ≥ 2`), `d = 0` on `M''`,
   `M''_0 = ker d_0` has dimension `d`, and `κ_1` restricts to a bijection `M''_1 ≃ₗ M''_0`. -/
theorem degPStrand_E_module_structure (p : ℕ) [Fact p.Prime] [CharP K p] (d : ℕ) :
    let hp : 1 ≤ p := (Fact.out : p.Prime).one_le
    let hp0 : 0 < p := (Fact.out : p.Prime).pos
    let T_fn (b : ℕ) (h : b < p) : Module.End K (DegPStrand K p d b) := strandT K p d b h
    let κ_fn (b : ℕ) (h : b < p) : DegPStrand K p d (b + 1) →ₗ[K] DegPStrand K p d b :=
      (degPStrandCongr K (Nat.add_sub_cancel b 1)).toLinearMap.comp
        (strandKappa K p d (b + 1) (Nat.succ_le_succ (Nat.zero_le b)) h)
    let rT (b : ℕ) : ℕ :=
      if h : b < p then finrank K (LinearMap.range (T_fn b h)) else 0
    ∃ (W M'' : ∀ b : Fin (p + 1), Submodule K (DegPStrand K p d b.1)),
      let EW (b : Fin (p + 1)) : Submodule K (DegPStrand K p d b.1) :=
        W b ⊔
        (if h : b.1 < p then (W ⟨b.1 + 1, by omega⟩).map (κ_fn b.1 h) else ⊥) ⊔
        (if h : 1 ≤ b.1 then
          ((W ⟨b.1 - 1, by omega⟩).map (strandDiff K p d (b.1 - 1) (by omega))).map
            (degPStrandCongr K (Nat.sub_add_cancel h)).toLinearMap
        else ⊥) ⊔
        (if h : b.1 < p then (W b).map (T_fn b.1 h) else ⊥)
      (∀ b : Fin (p + 1), ∀ h : b.1 < p, IsCompl (W b) (LinearMap.ker (T_fn b.1 h))) ∧
      W ⟨0, by omega⟩ = ⊥ ∧
      W ⟨p, Nat.lt_succ_self p⟩ = ⊥ ∧
      (∀ b : Fin (p + 1), IsCompl (EW b) (M'' b)) ∧
      (∀ b : Fin (p + 1), finrank K (EW b) =
        2 * rT b.1 + rT (b.1 + 1) + (if 1 ≤ b.1 then rT (b.1 - 1) else 0)) ∧
      (∀ (b : ℕ) (h : b < p), ∀ x : DegPStrand K p d b, x ∈ EW ⟨b, by omega⟩ →
        strandDiff K p d b h x ∈ EW ⟨b + 1, by omega⟩) ∧
      (∀ (b : ℕ) (h : b < p), ∀ x : DegPStrand K p d (b + 1), x ∈ EW ⟨b + 1, by omega⟩ →
        κ_fn b h x ∈ EW ⟨b, by omega⟩) ∧
      (∀ b : Fin (p + 1), 2 ≤ b.1 → M'' b = ⊥) ∧
      M'' ⟨0, by omega⟩ = LinearMap.ker (strandDiff K p d 0 hp0) ∧
      finrank K (M'' ⟨0, by omega⟩) = d ∧
      finrank K (M'' ⟨1, by omega⟩) = d ∧
      (∀ (b : ℕ) (h : b < p), ∀ x : DegPStrand K p d b, x ∈ M'' ⟨b, by omega⟩ →
        strandDiff K p d b h x = 0) ∧
      (∃ e : M'' ⟨1, by omega⟩ ≃ₗ[K] M'' ⟨0, by omega⟩,
        ∀ x, (e x).1 = κ_fn 0 hp0 x.1) ∧
      LinearMap.range (strandDiff K p d 0 hp0) =
        LinearMap.range (T_fn 1 (Fact.out : p.Prime).one_lt) := by
  intro hp hp0 T_fn κ_fn rT
  let G := degPStrandCartierOps K p d (1 : Module.End K (Fin d → K))
  obtain ⟨W₀, M₀, hW₀, hEW₀_compl, hEW₀_0, hEW₀_succ, hEW₀_d, hEW₀_κ,
    hM₀_ge2, hM₀_0, hM₀_d, hM₀_κ, ⟨eM₀, heM₀⟩, hrange_d0⟩ := G.E_module_decomp
  let W : ∀ b : Fin (p + 1), Submodule K (DegPStrand K p d b.1) := fun b ↦
    (W₀ b.1).map (degPStrandExtEquiv K (Nat.le_of_lt_succ b.2)).toLinearMap
  let M'' : ∀ b : Fin (p + 1), Submodule K (DegPStrand K p d b.1) := fun b ↦
    (M₀ b.1).map (degPStrandExtEquiv K (Nat.le_of_lt_succ b.2)).toLinearMap
  have hT_conj : ∀ (b : ℕ) (h : b < p),
      G.T b = (degPStrandExtEquiv K (le_of_lt h)).symm.toLinearMap.comp
        ((T_fn b h).comp (degPStrandExtEquiv K (le_of_lt h)).toLinearMap) := fun b h ↦ by
    ext x
    simp only [GradedCartierOps.T, G, degPStrandCartierOps, h, ↓reduceDIte,
      LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
    rfl
  have hW0_bot : W₀ 0 = ⊥ := by
    have hK0 : G.Ksub 0 = ⊤ := by
      rw [GradedCartierOps.Ksub, GradedCartierOps.T, G.T0_zero]; exact LinearMap.ker_zero
    have hc := hW₀ 0; rw [hK0] at hc
    have h1 := hc.inf_eq_bot; rw [inf_top_eq] at h1; exact h1
  have hWp_bot : W₀ p = ⊥ := by
    have hKp : G.Ksub p = ⊤ := by
      ext x; simp only [GradedCartierOps.Ksub, LinearMap.mem_ker, Submodule.mem_top, iff_true,
        GradedCartierOps.T, LinearMap.comp_apply, G, degPStrandCartierOps, lt_irrefl, ↓reduceDIte]
      rfl
    have hc := hW₀ p; rw [hKp] at hc
    have h1 := hc.inf_eq_bot; rw [inf_top_eq] at h1; exact h1
  have hEW_eq : ∀ b : Fin (p + 1),
      (W b ⊔
        (if h : b.1 < p then (W ⟨b.1 + 1, by omega⟩).map (κ_fn b.1 h) else ⊥) ⊔
        (if h : 1 ≤ b.1 then
          ((W ⟨b.1 - 1, by omega⟩).map (strandDiff K p d (b.1 - 1) (by omega))).map
            (degPStrandCongr K (Nat.sub_add_cancel h)).toLinearMap
        else ⊥) ⊔
        (if h : b.1 < p then (W b).map (T_fn b.1 h) else ⊥)) =
      (G.EW W₀ b.1).map (degPStrandExtEquiv K (Nat.le_of_lt_succ b.2)).toLinearMap := by
    rintro ⟨k, hk⟩
    cases k with
    | zero =>
      have h0 : W ⟨0, hk⟩ = ⊥ := by change (W₀ 0).map _ = ⊥; rw [hW0_bot, Submodule.map_bot]
      have hnot1 : ¬ 1 ≤ (0 : ℕ) := by decide
      simp only [h0, hp0, hnot1, ↓reduceDIte, Submodule.map_bot, bot_sup_eq, sup_bot_eq]
      change ((W₀ 1).map (degPStrandExtEquiv K (by omega : 1 ≤ p)).toLinearMap).map (κ_fn 0 hp0) =
        ((W₀ 1).map (G.κ 0)).map (degPStrandExtEquiv K (Nat.zero_le p)).toLinearMap
      rw [← Submodule.map_comp, ← Submodule.map_comp]
      congr 1; ext x
      simp only [G, degPStrandCartierOps, hp0, ↓reduceDIte, LinearMap.comp_apply,
        LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply, κ_fn]
    | succ m =>
      have hm_lt : m < p := by omega
      have hge1 : 1 ≤ m + 1 := Nat.succ_le_succ (Nat.zero_le m)
      have hsub : m + 1 - 1 = m := Nat.add_sub_cancel m 1
      have hmap_d : ((W ⟨m + 1 - 1, by omega⟩).map (strandDiff K p d (m + 1 - 1) (by omega))).map
          (degPStrandCongr K (Nat.sub_add_cancel hge1)).toLinearMap =
          ((W₀ m).map (G.d m)).map
            (degPStrandExtEquiv K (Nat.le_of_lt_succ hk)).toLinearMap := by
        change (((W₀ m).map (degPStrandExtEquiv K (le_of_lt hm_lt)).toLinearMap).map
          (strandDiff K p d m hm_lt)).map (LinearEquiv.refl K _).toLinearMap = _
        rw [← Submodule.map_comp, ← Submodule.map_comp, ← Submodule.map_comp]
        congr 1; ext x
        simp only [G, degPStrandCartierOps, hm_lt, ↓reduceDIte, LinearMap.comp_apply,
          LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply, LinearEquiv.refl_apply]
      have hmap_κ : (if h : m + 1 < p then (W ⟨m + 1 + 1, by omega⟩).map (κ_fn (m + 1) h) else ⊥) =
          ((W₀ (m + 2)).map (G.κ (m + 1))).map
            (degPStrandExtEquiv K (Nat.le_of_lt_succ hk)).toLinearMap := by
        by_cases h : m + 1 < p
        · simp only [h, ↓reduceDIte]
          change ((W₀ (m + 2)).map (degPStrandExtEquiv K (by omega : m + 2 ≤ p)).toLinearMap).map
            (κ_fn (m + 1) h) = _
          rw [← Submodule.map_comp, ← Submodule.map_comp]
          congr 1; ext x
          simp only [G, degPStrandCartierOps, h, ↓reduceDIte, LinearMap.comp_apply,
            LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply, κ_fn]
        · simp only [h, ↓reduceDIte, G, degPStrandCartierOps, Submodule.map_zero, Submodule.map_bot]
      have hmap_T : (if h : m + 1 < p then (W ⟨m + 1, hk⟩).map (T_fn (m + 1) h) else ⊥) =
          ((W₀ (m + 1)).map (G.T (m + 1))).map
            (degPStrandExtEquiv K (Nat.le_of_lt_succ hk)).toLinearMap := by
        by_cases h : m + 1 < p
        · simp only [h, ↓reduceDIte]
          change ((W₀ (m + 1)).map (degPStrandExtEquiv K (le_of_lt h)).toLinearMap).map
            (T_fn (m + 1) h) = _
          rw [← Submodule.map_comp, ← Submodule.map_comp]
          congr 1; ext x
          simp only [hT_conj (m + 1) h, LinearMap.comp_apply, LinearEquiv.coe_coe,
            LinearEquiv.apply_symm_apply]
        · simp only [h, ↓reduceDIte]
          have hT0 : G.T (m + 1) = 0 := by
            ext x; simp [GradedCartierOps.T, G, degPStrandCartierOps, h]
          rw [hT0, Submodule.map_zero, Submodule.map_bot]
      simp only [GradedCartierOps.EW, Submodule.map_sup, hge1, ↓reduceDIte, hmap_d, hmap_κ, hmap_T]
      rfl
  have hrT_eq : ∀ b : ℕ, rT b = finrank K (G.I b) := fun b ↦ by
    dsimp only [rT]
    by_cases h : b < p
    · simp only [h, ↓reduceDIte]
      have hI : LinearMap.range (T_fn b h) =
          (G.I b).map (degPStrandExtEquiv K (le_of_lt h)).toLinearMap := by
        ext y; simp only [LinearMap.mem_range, Submodule.mem_map, GradedCartierOps.I, hT_conj b h,
          LinearMap.comp_apply, LinearEquiv.coe_coe]
        constructor
        · rintro ⟨x, rfl⟩
          exact ⟨(degPStrandExtEquiv K (le_of_lt h)).symm (T_fn b h x),
            ⟨(degPStrandExtEquiv K (le_of_lt h)).symm x, by simp⟩, by simp⟩
        · rintro ⟨_, ⟨z, rfl⟩, rfl⟩
          exact ⟨degPStrandExtEquiv K (le_of_lt h) z, by simp⟩
      rw [hI, ((degPStrandExtEquiv K (le_of_lt h)).submoduleMap (G.I b)).finrank_eq.symm]
    · simp only [h, ↓reduceDIte]
      have hI0 : G.I b = ⊥ := by
        have hT0 : G.T b = 0 := by ext x; simp [GradedCartierOps.T, G, degPStrandCartierOps, h]
        rw [GradedCartierOps.I, hT0, LinearMap.range_zero]
      rw [hI0, finrank_bot]
  refine ⟨W, M'', ?_⟩
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro b h
    have hK : LinearMap.ker (T_fn b.1 h) =
        (G.Ksub b.1).map (degPStrandExtEquiv K (Nat.le_of_lt_succ b.2)).toLinearMap := by
      ext y; simp only [Submodule.mem_map, GradedCartierOps.Ksub, LinearMap.mem_ker, hT_conj b.1 h,
        LinearMap.comp_apply, LinearEquiv.coe_coe]
      constructor
      · intro hy
        refine ⟨(degPStrandExtEquiv K (Nat.le_of_lt_succ b.2)).symm y, ?_,
          LinearEquiv.apply_symm_apply _ _⟩
        rw [LinearEquiv.apply_symm_apply, hy, map_zero]
      · rintro ⟨x, hx, rfl⟩
        exact (degPStrandExtEquiv K (le_of_lt h)).symm.injective (by simpa using hx)
    rw [hK]
    exact isCompl_map_linearEquiv K (degPStrandExtEquiv K (Nat.le_of_lt_succ b.2)) (hW₀ b.1)
  · change (W₀ 0).map _ = ⊥; rw [hW0_bot, Submodule.map_bot]
  · change (W₀ p).map _ = ⊥; rw [hWp_bot, Submodule.map_bot]
  · intro b
    rw [hEW_eq b]
    exact isCompl_map_linearEquiv K (degPStrandExtEquiv K (Nat.le_of_lt_succ b.2))
      (hEW₀_compl b.1)
  · intro b
    have hfeq := congrArg (fun S : Submodule K (DegPStrand K p d b.1) ↦ finrank K S) (hEW_eq b)
    rw [hfeq, ← ((degPStrandExtEquiv K (Nat.le_of_lt_succ b.2)).submoduleMap _).finrank_eq]
    rcases b with ⟨k, hk⟩
    cases k with
    | zero =>
      have h0 : rT 0 = 0 := by
        rw [hrT_eq 0, GradedCartierOps.I, GradedCartierOps.T, G.T0_zero, LinearMap.range_zero,
          finrank_bot]
      simp [h0, hEW₀_0, hrT_eq 1]
    | succ m =>
      simp only [Nat.succ_le_succ_iff, Nat.zero_le, ↓reduceIte, Nat.add_sub_cancel, hrT_eq]
      exact hEW₀_succ m
  · intro b h x hx
    rw [hEW_eq ⟨b, by omega⟩] at hx
    rw [hEW_eq ⟨b + 1, by omega⟩]
    rcases hx with ⟨y, hy, rfl⟩
    refine ⟨G.d b y, hEW₀_d b y hy, ?_⟩
    simp [G, degPStrandCartierOps, h]
  · intro b h x hx
    rw [hEW_eq ⟨b + 1, by omega⟩] at hx
    rw [hEW_eq ⟨b, by omega⟩]
    rcases hx with ⟨y, hy, rfl⟩
    refine ⟨G.κ b y, hEW₀_κ b y hy, ?_⟩
    simp [G, degPStrandCartierOps, h, κ_fn]
  · intro b hb
    simp [M'', hM₀_ge2 b.1 hb]
  · ext y
    simp only [M'', hM₀_0, Submodule.mem_map, LinearMap.mem_ker, G, degPStrandCartierOps, hp0,
      ↓reduceDIte, LinearMap.comp_apply, LinearEquiv.coe_coe]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact (degPStrandExtEquiv K (by omega : 1 ≤ p)).symm.injective (by simpa using hx)
    · intro hy
      refine ⟨(degPStrandExtEquiv K (Nat.zero_le p)).symm y, ?_, LinearEquiv.apply_symm_apply _ _⟩
      rw [LinearEquiv.apply_symm_apply, hy, map_zero]
  · rw [show finrank K (M'' ⟨0, by omega⟩) = finrank K (M₀ 0) from
      ((degPStrandExtEquiv K (Nat.zero_le p)).submoduleMap _).finrank_eq.symm, hM₀_0, G.d_H0]
  · rw [show finrank K (M'' ⟨1, by omega⟩) = finrank K (M₀ 1) from
      ((degPStrandExtEquiv K (by omega : 1 ≤ p)).submoduleMap _).finrank_eq.symm,
      eM₀.finrank_eq, hM₀_0, G.d_H0]
  · intro b h x hx
    rcases hx with ⟨y, hy, rfl⟩
    have h0 := hM₀_d b y hy
    simp only [G, degPStrandCartierOps, h, ↓reduceDIte, LinearMap.comp_apply,
      LinearEquiv.coe_coe] at h0
    exact (degPStrandExtEquiv K (by omega : b + 1 ≤ p)).symm.injective (by simpa using h0)
  · let e1 : M'' ⟨1, by omega⟩ ≃ₗ[K] M₀ 1 :=
      (LinearEquiv.submoduleMap (degPStrandExtEquiv K (by omega : 1 ≤ p)) (M₀ 1)).symm
    let e0 : M₀ 0 ≃ₗ[K] M'' ⟨0, by omega⟩ :=
      LinearEquiv.submoduleMap (degPStrandExtEquiv K (Nat.zero_le p)) (M₀ 0)
    refine ⟨e1.trans (eM₀.trans e0), fun ⟨x, hx⟩ ↦ ?_⟩
    rcases hx with ⟨y, hy, rfl⟩
    have h1 : e1 ⟨degPStrandExtEquiv K (by omega : 1 ≤ p) y, ⟨y, hy, rfl⟩⟩ = ⟨y, hy⟩ := by
      apply e1.symm.injective; rfl
    change (e0 (eM₀ (e1 ⟨degPStrandExtEquiv K (by omega : 1 ≤ p) y, ⟨y, hy, rfl⟩⟩))).1 = _
    rw [h1]
    have h2 : (e0 (eM₀ ⟨y, hy⟩)).1 = degPStrandExtEquiv K (Nat.zero_le p) (eM₀ ⟨y, hy⟩).1 := rfl
    rw [h2, heM₀ ⟨y, hy⟩]
    simp [G, degPStrandCartierOps, hp0, κ_fn]
  · ext y
    have h1 : y ∈ LinearMap.range (strandDiff K p d 0 hp0) ↔
        (degPStrandExtEquiv K (by omega : 1 ≤ p)).symm y ∈ LinearMap.range (G.d 0) := by
      simp only [LinearMap.mem_range, G, degPStrandCartierOps, hp0, ↓reduceDIte,
        LinearMap.comp_apply, LinearEquiv.coe_coe]
      constructor
      · rintro ⟨x, rfl⟩
        exact ⟨(degPStrandExtEquiv K (Nat.zero_le p)).symm x, by simp⟩
      · rintro ⟨x, hx⟩
        exact ⟨degPStrandExtEquiv K (Nat.zero_le p) x,
          (degPStrandExtEquiv K (by omega : 1 ≤ p)).symm.injective hx⟩
    have h2 : y ∈ LinearMap.range (T_fn 1 (Fact.out : p.Prime).one_lt) ↔
        (degPStrandExtEquiv K (by omega : 1 ≤ p)).symm y ∈ G.I 1 := by
      rw [GradedCartierOps.I, hT_conj 1 (Fact.out : p.Prime).one_lt]
      simp only [LinearMap.mem_range, LinearMap.comp_apply, LinearEquiv.coe_coe]
      constructor
      · rintro ⟨x, rfl⟩
        exact ⟨(degPStrandExtEquiv K (by omega : 1 ≤ p)).symm x, by simp⟩
      · rintro ⟨x, hx⟩
        exact ⟨degPStrandExtEquiv K (by omega : 1 ≤ p) x,
          (degPStrandExtEquiv K (by omega : 1 ≤ p)).symm.injective hx⟩
    rw [h1, h2, hrange_d0]

/-- Degree-shifted Koszul map `κ_{b+1} : N_{b+1} →ₗ N_b` (`b < p`). -/
noncomputable def strandKappaShift (p d b : ℕ) (h : b < p) :
    DegPStrand K p d (b + 1) →ₗ[K] DegPStrand K p d b :=
  (degPStrandCongr K (Nat.add_sub_cancel b 1)).toLinearMap.comp
    (strandKappa K p d (b + 1) (Nat.succ_le_succ (Nat.zero_le b)) h)

/-- Degree-shifted de Rham map `d_{b-1} : N_{b-1} →ₗ N_b` (`1 ≤ b ≤ p`). -/
noncomputable def strandDiffPrev (p d b : ℕ) (hb : 1 ≤ b) (hbp : b ≤ p) :
    DegPStrand K p d (b - 1) →ₗ[K] DegPStrand K p d b :=
  (degPStrandCongr K (Nat.sub_add_cancel hb)).toLinearMap.comp
    (strandDiff K p d (b - 1) (by omega))

/-- Canonical filtration bottom piece `I_b = im T_b` (`b < p`) and `0` (`b ≥ p`). -/
noncomputable def strandI (p d b : ℕ) : Submodule K (DegPStrand K p d b) :=
  if h : b < p then LinearMap.range (strandT K p d b h) else ⊥

/-- Canonical filtration top piece `K_b = ker T_b` (`b < p`) and `N_b` (`b ≥ p`). -/
noncomputable def strandK (p d b : ℕ) : Submodule K (DegPStrand K p d b) :=
  if h : b < p then LinearMap.ker (strandT K p d b h) else ⊤

/-- Canonical filtration middle piece `S_b = κ(N_{b+1}) + d(N_{b-1})` (`1 ≤ b ≤ p`). -/
noncomputable def strandS (p d b : ℕ) (hb : 1 ≤ b) (hbp : b ≤ p) :
    Submodule K (DegPStrand K p d b) :=
  (if h : b < p then LinearMap.range (strandKappaShift K p d b h) else ⊥) ⊔
    LinearMap.range (strandDiffPrev K p d b hb hbp)

lemma strandI_inv (p d b : ℕ) (u : Module.End K (Fin d → K)) :
    ∀ x ∈ strandI K p d b, strandAct K u b x ∈ strandI K p d b := fun x hx ↦ by
  dsimp only [strandI] at hx ⊢
  split_ifs at hx ⊢ with h
  · rcases hx with ⟨y, rfl⟩
    exact ⟨strandAct K u b y, strandT_equivariant K p d b h u y⟩
  · rw [(Submodule.mem_bot K).mp hx, map_zero]; exact zero_mem _

lemma strandK_inv (p d b : ℕ) (u : Module.End K (Fin d → K)) :
    ∀ x ∈ strandK K p d b, strandAct K u b x ∈ strandK K p d b := fun x hx ↦ by
  dsimp only [strandK] at hx ⊢
  split_ifs at hx ⊢ with h
  · rw [LinearMap.mem_ker, strandT_equivariant, LinearMap.mem_ker.mp hx, map_zero]
  · trivial

lemma strandKappaShift_range_inv (p d b : ℕ) (h : b < p) (u : Module.End K (Fin d → K)) :
    ∀ x ∈ LinearMap.range (strandKappaShift K p d b h),
      strandAct K u b x ∈ LinearMap.range (strandKappaShift K p d b h) := by
  rintro _ ⟨y, rfl⟩
  refine ⟨strandAct K u (b + 1) y, ?_⟩
  simp only [strandKappaShift, LinearMap.comp_apply, LinearEquiv.coe_coe,
    strandKappa_equivariant, degPStrandCongr_strandAct]

lemma strandDiffPrev_range_inv (p d b : ℕ) (hb : 1 ≤ b) (hbp : b ≤ p)
    (u : Module.End K (Fin d → K)) :
    ∀ x ∈ LinearMap.range (strandDiffPrev K p d b hb hbp),
      strandAct K u b x ∈ LinearMap.range (strandDiffPrev K p d b hb hbp) := by
  rintro _ ⟨y, rfl⟩
  refine ⟨strandAct K u (b - 1) y, ?_⟩
  simp only [strandDiffPrev, LinearMap.comp_apply, LinearEquiv.coe_coe,
    strandDiff_equivariant, degPStrandCongr_strandAct]

lemma strandS_inv (p d b : ℕ) (hb : 1 ≤ b) (hbp : b ≤ p) (u : Module.End K (Fin d → K)) :
    ∀ x ∈ strandS K p d b hb hbp, strandAct K u b x ∈ strandS K p d b hb hbp := fun x hx ↦ by
  rcases Submodule.mem_sup.mp hx with ⟨a, ha, c, hc, rfl⟩
  rw [map_add]
  refine Submodule.add_mem_sup ?_ (strandDiffPrev_range_inv K p d b hb hbp u c hc)
  split_ifs at ha ⊢ with h
  · exact strandKappaShift_range_inv K p d b h u a ha
  · rw [(Submodule.mem_bot K).mp ha, map_zero]; exact zero_mem _

lemma strandKerDiff0_inv (p d : ℕ) (hp0 : 0 < p) (u : Module.End K (Fin d → K)) :
    ∀ x ∈ LinearMap.ker (strandDiff K p d 0 hp0),
      strandAct K u 0 x ∈ LinearMap.ker (strandDiff K p d 0 hp0) := fun x hx ↦ by
  rw [LinearMap.mem_ker, strandDiff_equivariant, LinearMap.mem_ker.mp hx, map_zero]

private lemma degPStrand_canonical_bridges (p : ℕ) [Fact p.Prime] [CharP K p] (d : ℕ) :
    have hp0 : 0 < p := (Fact.out : p.Prime).pos
    have hp1 : 1 < p := (Fact.out : p.Prime).one_lt
    (∀ (b : ℕ) (hb : 1 ≤ b) (hbp : b ≤ p),
      strandI K p d b ≤ strandS K p d b hb hbp ∧ strandS K p d b hb hbp ≤ strandK K p d b) ∧
    (∀ (b : ℕ) (hb : 1 ≤ b) (hbp : b < p),
      LinearMap.range (strandKappaShift K p d b hbp) ⊓
        LinearMap.range (strandDiffPrev K p d b hb (le_of_lt hbp)) = strandI K p d b) ∧
    (∀ (b : ℕ) (_ : 1 ≤ b) (hbp : b < p),
      (strandI K p d b).comap (strandKappaShift K p d b hbp) = strandK K p d (b + 1)) ∧
    (∀ (b : ℕ) (hb2 : 2 ≤ b) (hbp : b ≤ p),
      (strandI K p d b).comap (strandDiffPrev K p d b (Nat.le_of_succ_le hb2) hbp) =
        strandK K p d (b - 1)) ∧
    LinearMap.range (strandDiff K p d 0 hp0) = strandI K p d 1 ∧
    (∀ (b : ℕ) (hb2 : 2 ≤ b) (hbp : b ≤ p),
      strandK K p d b = strandS K p d b (Nat.le_of_succ_le hb2) hbp) ∧
    (∀ x ∈ strandK K p d 1,
      strandKappaShift K p d 0 hp0 x ∈ LinearMap.ker (strandDiff K p d 0 hp0)) ∧
    (∀ x ∈ strandK K p d 1,
      (strandKappaShift K p d 0 hp0 x = 0 ↔ x ∈ strandS K p d 1 le_rfl (le_of_lt hp1))) ∧
    (∀ z ∈ LinearMap.ker (strandDiff K p d 0 hp0),
      ∃ x ∈ strandK K p d 1, strandKappaShift K p d 0 hp0 x = z) := by
  intro hp0 hp1
  let G := degPStrandCartierOps K p d (1 : Module.End K (Fin d → K))
  obtain ⟨hISK, hinf, hκ_comap, hd_comap, hKS_ge2, hd0_range, _, hκK1, hκK1_ker, hκK1_surj⟩ :=
    G.canonical_filtration_props
  have hT_conj : ∀ (b : ℕ) (h : b < p),
      G.T b = (degPStrandExtEquiv K (le_of_lt h)).symm.toLinearMap.comp
        ((strandT K p d b h).comp (degPStrandExtEquiv K (le_of_lt h)).toLinearMap) := fun b h ↦ by
    ext x
    simp only [GradedCartierOps.T, G, degPStrandCartierOps, h, ↓reduceDIte,
      LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
    rfl
  have hbridge_I : ∀ (b : ℕ) (hbp : b ≤ p),
      strandI K p d b = (G.I b).map (degPStrandExtEquiv K hbp).toLinearMap := fun b hbp ↦ by
    by_cases h : b < p
    · ext y
      simp only [strandI, h, ↓reduceDIte, LinearMap.mem_range, Submodule.mem_map,
        GradedCartierOps.I, hT_conj b h, LinearMap.comp_apply, LinearEquiv.coe_coe]
      constructor
      · rintro ⟨x, rfl⟩
        exact ⟨(degPStrandExtEquiv K hbp).symm (strandT K p d b h x),
          ⟨(degPStrandExtEquiv K hbp).symm x, by simp⟩, by simp⟩
      · rintro ⟨_, ⟨z, rfl⟩, rfl⟩
        exact ⟨degPStrandExtEquiv K hbp z, by simp⟩
    · have hI0 : G.I b = ⊥ := by
        have hT0 : G.T b = 0 := by ext x; simp [GradedCartierOps.T, G, degPStrandCartierOps, h]
        rw [GradedCartierOps.I, hT0, LinearMap.range_zero]
      simp [strandI, h, hI0]
  have hbridge_K : ∀ (b : ℕ) (hbp : b ≤ p),
      strandK K p d b = (G.Ksub b).map (degPStrandExtEquiv K hbp).toLinearMap := fun b hbp ↦ by
    by_cases h : b < p
    · ext y
      simp only [strandK, h, ↓reduceDIte, LinearMap.mem_ker, Submodule.mem_map,
        GradedCartierOps.Ksub, hT_conj b h, LinearMap.comp_apply, LinearEquiv.coe_coe]
      constructor
      · intro hy
        refine ⟨(degPStrandExtEquiv K hbp).symm y, ?_, LinearEquiv.apply_symm_apply _ _⟩
        rw [LinearEquiv.apply_symm_apply, hy, map_zero]
      · rintro ⟨x, hx, rfl⟩
        exact (degPStrandExtEquiv K hbp).symm.injective (by simpa using hx)
    · have hK0 : G.Ksub b = ⊤ := by
        have hT0 : G.T b = 0 := by ext x; simp [GradedCartierOps.T, G, degPStrandCartierOps, h]
        rw [GradedCartierOps.Ksub, hT0, LinearMap.ker_zero]
      simp [strandK, h, hK0]
  have hbridge_κ_range : ∀ (b : ℕ) (h : b < p),
      LinearMap.range (strandKappaShift K p d b h) =
        (LinearMap.range (G.κ b)).map (degPStrandExtEquiv K (le_of_lt h)).toLinearMap :=
    fun b h ↦ by
      ext y
      simp only [LinearMap.mem_range, Submodule.mem_map, G, degPStrandCartierOps, h, ↓reduceDIte,
        LinearMap.comp_apply, LinearEquiv.coe_coe]
      constructor
      · rintro ⟨x, rfl⟩
        exact ⟨(degPStrandExtEquiv K (le_of_lt h)).symm (strandKappaShift K p d b h x),
          ⟨(degPStrandExtEquiv K (by omega : b + 1 ≤ p)).symm x, by
            simp [strandKappaShift]⟩, by simp⟩
      · rintro ⟨_, ⟨z, rfl⟩, rfl⟩
        exact ⟨degPStrandExtEquiv K (by omega : b + 1 ≤ p) z, by simp [strandKappaShift]⟩
  have hbridge_d_range : ∀ (m : ℕ) (hm : m < p),
      LinearMap.range (strandDiffPrev K p d (m + 1) (Nat.succ_le_succ (Nat.zero_le m)) hm) =
        (LinearMap.range (G.d m)).map (degPStrandExtEquiv K hm).toLinearMap := by
    intro m hm
    ext y
    simp only [LinearMap.mem_range, Submodule.mem_map, G, degPStrandCartierOps, hm, ↓reduceDIte,
      LinearMap.comp_apply, LinearEquiv.coe_coe]
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨(degPStrandExtEquiv K hm).symm
          (strandDiffPrev K p d (m + 1) (Nat.succ_le_succ (Nat.zero_le m)) hm x),
        ⟨(degPStrandExtEquiv K (le_of_lt hm)).symm x, by
          simp only [LinearEquiv.apply_symm_apply]; rfl⟩, by simp⟩
    · rintro ⟨_, ⟨z, rfl⟩, rfl⟩
      exact ⟨degPStrandExtEquiv K (le_of_lt hm) z, by
        simp only [LinearEquiv.apply_symm_apply]; rfl⟩
  have hbridge_S : ∀ (b : ℕ) (hb : 1 ≤ b) (hbp : b ≤ p),
      strandS K p d b hb hbp = (G.Ssub b).map (degPStrandExtEquiv K hbp).toLinearMap := by
    intro b hb hbp
    obtain ⟨m, rfl⟩ : ∃ m, b = m + 1 := ⟨b - 1, (Nat.sub_add_cancel hb).symm⟩
    simp only [strandS, GradedCartierOps.Ssub, Submodule.map_sup]
    rw [hbridge_d_range m hbp]
    congr 1
    by_cases h : m + 1 < p
    · simp only [h, ↓reduceDIte]; exact hbridge_κ_range (m + 1) h
    · simp only [h, ↓reduceDIte, G, degPStrandCartierOps, LinearMap.range_zero, Submodule.map_bot]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro b hb hbp
    obtain ⟨m, rfl⟩ : ∃ m, b = m + 1 := ⟨b - 1, (Nat.sub_add_cancel hb).symm⟩
    rw [hbridge_I (m + 1) hbp, hbridge_S (m + 1) hb hbp, hbridge_K (m + 1) hbp]
    exact ⟨Submodule.map_mono (hISK m).1, Submodule.map_mono (hISK m).2⟩
  · intro b hb hbp
    obtain ⟨m, rfl⟩ : ∃ m, b = m + 1 := ⟨b - 1, (Nat.sub_add_cancel hb).symm⟩
    rw [hbridge_κ_range (m + 1) hbp, hbridge_d_range m (le_of_lt hbp),
      hbridge_I (m + 1) (le_of_lt hbp),
      ← Submodule.map_inf _ (degPStrandExtEquiv K (le_of_lt hbp)).injective, hinf m]
  · intro b hb hbp
    obtain ⟨m, rfl⟩ : ∃ m, b = m + 1 := ⟨b - 1, (Nat.sub_add_cancel hb).symm⟩
    ext x
    rw [Submodule.mem_comap, hbridge_I (m + 1) (le_of_lt hbp), hbridge_K (m + 2) (by omega)]
    have hiff : (degPStrandExtEquiv K (by omega : m + 2 ≤ p)).symm x ∈
        (G.I (m + 1)).comap (G.κ (m + 1)) ↔
        (degPStrandExtEquiv K (by omega : m + 2 ≤ p)).symm x ∈ G.Ksub (m + 2) := by
      rw [hκ_comap m]
    simp only [Submodule.mem_comap, Submodule.mem_map] at hiff ⊢
    constructor
    · rintro ⟨y, hyI, hyx⟩
      have hκ_eq : G.κ (m + 1) ((degPStrandExtEquiv K (by omega : m + 2 ≤ p)).symm x) = y := by
        apply (degPStrandExtEquiv K (le_of_lt hbp)).injective
        simp only [G, degPStrandCartierOps, hbp, ↓reduceDIte, LinearMap.comp_apply,
          LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
        exact hyx.symm
      exact ⟨(degPStrandExtEquiv K (by omega : m + 2 ≤ p)).symm x, hiff.mp (hκ_eq.symm ▸ hyI),
        LinearEquiv.apply_symm_apply _ _⟩
    · rintro ⟨z, hzK, rfl⟩
      have hzI : G.κ (m + 1) z ∈ G.I (m + 1) := by
        have := hiff.mpr (by rwa [LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply])
        simpa using this
      exact ⟨G.κ (m + 1) z, hzI, by
        simp [G, degPStrandCartierOps, hbp, strandKappaShift]⟩
  · intro b hb2 hbp
    obtain ⟨m, rfl⟩ : ∃ m, b = m + 2 := ⟨b - 2, (Nat.sub_add_cancel hb2).symm⟩
    have hm1 : m + 1 < p := by omega
    ext x
    rw [Submodule.mem_comap, hbridge_I (m + 2) hbp, hbridge_K (m + 2 - 1) (by omega)]
    have hiff : (degPStrandExtEquiv K (le_of_lt hm1)).symm x ∈ (G.I (m + 2)).comap (G.d (m + 1)) ↔
        (degPStrandExtEquiv K (le_of_lt hm1)).symm x ∈ G.Ksub (m + 1) := by rw [hd_comap m]
    simp only [Submodule.mem_comap, Submodule.mem_map] at hiff ⊢
    constructor
    · rintro ⟨y, hyI, hyx⟩
      have hd_eq : G.d (m + 1) ((degPStrandExtEquiv K (le_of_lt hm1)).symm x) = y := by
        apply (degPStrandExtEquiv K hbp).injective
        simp only [G, degPStrandCartierOps, hm1, ↓reduceDIte, LinearMap.comp_apply,
          LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
        exact hyx.symm
      exact ⟨(degPStrandExtEquiv K (le_of_lt hm1)).symm x, hiff.mp (hd_eq.symm ▸ hyI),
        LinearEquiv.apply_symm_apply _ _⟩
    · rintro ⟨z, hzK, rfl⟩
      have hzI : G.d (m + 1) z ∈ G.I (m + 2) := by
        have := hiff.mpr (by rwa [LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply])
        simpa using this
      exact ⟨G.d (m + 1) z, hzI, by
        simp only [G, degPStrandCartierOps, hm1, ↓reduceDIte, LinearMap.comp_apply,
          LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]; rfl⟩
  · have h1 := hbridge_d_range 0 hp0
    rw [hbridge_I 1 (le_of_lt hp1), ← hd0_range]
    simpa [strandDiffPrev, degPStrandCongr] using h1
  · intro b hb2 hbp
    rw [hbridge_K b hbp, hbridge_S b (Nat.le_of_succ_le hb2) hbp, hKS_ge2 b hb2]
  · intro x hx
    rw [hbridge_K 1 (le_of_lt hp1)] at hx
    rcases hx with ⟨y, hy, rfl⟩
    have h0 := hκK1 y hy
    simp only [LinearMap.mem_ker, G, degPStrandCartierOps, hp0, ↓reduceDIte,
      LinearMap.comp_apply, LinearEquiv.coe_coe] at h0 ⊢
    exact (degPStrandExtEquiv K (by omega : 1 ≤ p)).symm.injective
      (by simpa [strandKappaShift] using h0)
  · intro x hx
    rw [hbridge_K 1 (le_of_lt hp1)] at hx
    rcases hx with ⟨y, hy, rfl⟩
    rw [hbridge_S 1 le_rfl (le_of_lt hp1)]
    have hiff : ⟨y, hy⟩ ∈ LinearMap.ker ((G.κ 0).comp (G.Ksub 1).subtype) ↔
        ⟨y, hy⟩ ∈ (G.Ssub 1).comap (G.Ksub 1).subtype := by rw [hκK1_ker]
    simp only [LinearMap.mem_ker, Submodule.mem_comap, LinearMap.comp_apply,
      Submodule.coe_subtype, Submodule.mem_map] at hiff ⊢
    constructor
    · intro h0
      have hy0 : G.κ 0 y = 0 := by
        simp only [G, degPStrandCartierOps, hp0, ↓reduceDIte, LinearMap.comp_apply,
          LinearEquiv.coe_coe]
        change (degPStrandExtEquiv K (Nat.zero_le p)).symm
          (strandKappaShift K p d 0 hp0 (degPStrandExtEquiv K (le_of_lt hp1) y)) = 0
        rw [LinearEquiv.coe_coe] at h0
        rw [h0, map_zero]
      exact ⟨y, hiff.mp hy0, rfl⟩
    · rintro ⟨z, hz, hzy⟩
      have hz_eq : z = y := (degPStrandExtEquiv K (le_of_lt hp1)).injective hzy
      subst hz_eq
      have hy0 : G.κ 0 z = 0 := hiff.mpr hz
      simp only [G, degPStrandCartierOps, hp0, ↓reduceDIte, LinearMap.comp_apply,
        LinearEquiv.coe_coe] at hy0
      exact (degPStrandExtEquiv K (Nat.zero_le p)).symm.injective
        (by simpa [strandKappaShift] using hy0)
  · intro z hz
    have hz' : (degPStrandExtEquiv K (Nat.zero_le p)).symm z ∈ LinearMap.ker (G.d 0) := by
      simp only [LinearMap.mem_ker, G, degPStrandCartierOps, hp0, ↓reduceDIte,
        LinearMap.comp_apply, LinearEquiv.coe_coe]
      rw [LinearEquiv.apply_symm_apply, LinearMap.mem_ker.mp hz, map_zero]
    obtain ⟨y, hyK, hyκ⟩ := hκK1_surj _ hz'
    refine ⟨degPStrandExtEquiv K (le_of_lt hp1) y, ?_, ?_⟩
    · rw [hbridge_K 1 (le_of_lt hp1)]; exact ⟨y, hyK, rfl⟩
    · simp only [G, degPStrandCartierOps, hp0, ↓reduceDIte, LinearMap.comp_apply,
        LinearEquiv.coe_coe] at hyκ
      exact (degPStrandExtEquiv K (Nat.zero_le p)).symm.injective
        (by simpa [strandKappaShift] using hyκ)

private lemma degPStrand_top_kappa_isom (p : ℕ) [Fact p.Prime] [CharP K p] (d : ℕ)
    (u : Module.End K (Fin d → K)) :
    LinearMap.range (strandKappaShift K p d (p - 1)
        (Nat.sub_lt (Fact.out : p.Prime).pos Nat.zero_lt_one)) = strandI K p d (p - 1) ∧
    ∃ e : DegPStrand K p d p ≃ₗ[K] strandI K p d (p - 1),
      ∀ x, e (strandAct K u p x) =
        ((strandAct K u (p - 1)).restrict (strandI_inv K p d (p - 1) u)) (e x) := by
  have hp0 : 0 < p := (Fact.out : p.Prime).pos
  have hkc := degPStrand_koszul_and_cartier K p d u
  have hpm1 : p - 1 < p := Nat.sub_lt hp0 Nat.zero_lt_one
  have hrange_eq : LinearMap.range (strandKappaShift K p d (p - 1) hpm1) =
      strandI K p d (p - 1) := by
    have hsurj_d : LinearMap.range
        ((degPStrandCongr K (Nat.sub_add_cancel (by omega : 1 ≤ p))).toLinearMap.comp
          (strandDiff K p d (p - 1) hpm1)) = ⊤ := hkc.2.2.2.2.2.2.2.1
    ext y
    simp only [strandI, hpm1, ↓reduceDIte, LinearMap.mem_range, strandKappaShift, strandT,
      LinearMap.comp_apply, LinearEquiv.coe_coe]
    constructor
    · rintro ⟨x, rfl⟩
      have hx : degPStrandCongr K (Nat.sub_add_cancel (by omega : 1 ≤ p)) x ∈
          LinearMap.range
            ((degPStrandCongr K (Nat.sub_add_cancel (by omega : 1 ≤ p))).toLinearMap.comp
              (strandDiff K p d (p - 1) hpm1)) := by rw [hsurj_d]; trivial
      rcases hx with ⟨z, hz⟩
      have hz' : strandDiff K p d (p - 1) hpm1 z = x :=
        (degPStrandCongr K (Nat.sub_add_cancel (by omega : 1 ≤ p))).injective hz
      exact ⟨z, by rw [hz']⟩
    · rintro ⟨z, rfl⟩
      exact ⟨strandDiff K p d (p - 1) hpm1 z, rfl⟩
  refine ⟨hrange_eq, ?_⟩
  have hcon_p : ∀ x : DegPStrand K p d p,
      strandKappaShift K p d (p - 1) hpm1
        (degPStrandCongr K (Nat.sub_add_cancel (by omega : 1 ≤ p)).symm x) =
      strandKappa K p d p (by omega) le_rfl x := fun x ↦ by
    have heq : p - 1 + 1 = p := Nat.sub_add_cancel (by omega : 1 ≤ p)
    have h1 : ∀ (m : ℕ) (hm : m + 1 = p) (hm_lt : m < p) (y : DegPStrand K p d p),
        degPStrandCongr K (by omega : m = p - 1)
          (strandKappaShift K p d m hm_lt (degPStrandCongr K hm.symm y)) =
        strandKappa K p d p (by omega) le_rfl y := by
      intro m hm hm_lt y; subst hm; rfl
    exact h1 (p - 1) heq hpm1 x
  let φ : DegPStrand K p d p →ₗ[K] strandI K p d (p - 1) :=
    (strandKappa K p d p (by omega) le_rfl).codRestrict (strandI K p d (p - 1)) fun x ↦ by
      rw [← hrange_eq, ← hcon_p x]; exact ⟨_, rfl⟩
  have hbij : Function.Bijective φ := by
    refine ⟨?_, ?_⟩
    · rw [injective_iff_map_eq_zero]
      intro x hx
      have hmem : x ∈ LinearMap.ker (strandKappa K p d p (by omega) le_rfl) :=
        LinearMap.mem_ker.mpr (congrArg Subtype.val hx)
      rw [hkc.2.2.2.1, Submodule.mem_bot] at hmem
      exact hmem
    · rintro ⟨y, hy⟩
      rw [← hrange_eq] at hy
      rcases hy with ⟨z, rfl⟩
      refine ⟨degPStrandCongr K (Nat.sub_add_cancel (by omega : 1 ≤ p)) z, Subtype.ext ?_⟩
      change strandKappa K p d p (by omega) le_rfl
        (degPStrandCongr K (Nat.sub_add_cancel (by omega : 1 ≤ p)) z) = _
      have hcancel : ∀ (m : ℕ) (h : m = p) (w : DegPStrand K p d m),
          degPStrandCongr K h.symm (degPStrandCongr K h w) = w := by
        rintro _ rfl w; rfl
      rw [← hcon_p, hcancel]
  refine ⟨LinearEquiv.ofBijective φ hbij, fun x ↦ Subtype.ext ?_⟩
  exact strandKappa_equivariant K p d p (by omega) le_rfl u x

/-- Equivariant linear isomorphism of two `K`-modules with endomorphisms. -/
def EquivEnd {M N : Type*} [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
    (f : Module.End K M) (g : Module.End K N) : Prop :=
  ∃ e : M ≃ₗ[K] N, ∀ x, e (f x) = g (e x)

/-- Induced endomorphism on a quotient `M ⧸ P` for an `f`-invariant submodule `P`. -/
noncomputable def strandQuotAct {M : Type*} [AddCommGroup M] [Module K M]
    (f : Module.End K M) (P : Submodule K M) (hP : ∀ x ∈ P, f x ∈ P) :
    Module.End K (M ⧸ P) :=
  Submodule.mapQ P P f hP

/-- Induced endomorphism on a subquotient `P ⧸ (Q.comap P.subtype)` for `f`-invariant `P, Q`. -/
noncomputable def strandSubQuotAct {M : Type*} [AddCommGroup M] [Module K M]
    (f : Module.End K M) (P Q : Submodule K M)
    (hP : ∀ x ∈ P, f x ∈ P) (hQ : ∀ x ∈ Q, f x ∈ Q) :
    Module.End K (P ⧸ Q.comap P.subtype) :=
  Submodule.mapQ (Q.comap P.subtype) (Q.comap P.subtype) (f.restrict hP)
    (fun ⟨x, _⟩ hx ↦ hQ x hx)

private lemma degPStrand_pair_T (p : ℕ) [Fact p.Prime] [CharP K p] (d : ℕ)
    (u : Module.End K (Fin d → K)) (b : ℕ) (hbp : b < p) :
    EquivEnd K
      (strandQuotAct K (strandAct K u b) (strandK K p d b) (strandK_inv K p d b u))
      ((strandAct K u b).restrict (strandI_inv K p d b u)) :=
  GradedCartierOps.equivariant_first_isom (strandT K p d b hbp)
    (strandAct K u b) (strandAct K u b) (strandT_equivariant K p d b hbp u)
    (strandK K p d b) (strandI K p d b) (strandK_inv K p d b u) (strandI_inv K p d b u)
    (by simp [strandK, hbp]) (by simp [strandI, hbp])

private lemma degPStrand_pair_d0 (p : ℕ) [Fact p.Prime] [CharP K p] (d : ℕ)
    (u : Module.End K (Fin d → K))
    (hd0 : LinearMap.range (strandDiff K p d 0 (Fact.out : p.Prime).pos) = strandI K p d 1) :
    EquivEnd K
      (strandQuotAct K (strandAct K u 0)
        (LinearMap.ker (strandDiff K p d 0 (Fact.out : p.Prime).pos))
        (strandKerDiff0_inv K p d (Fact.out : p.Prime).pos u))
      ((strandAct K u 1).restrict (strandI_inv K p d 1 u)) :=
  GradedCartierOps.equivariant_first_isom (strandDiff K p d 0 (Fact.out : p.Prime).pos)
    (strandAct K u 0) (strandAct K u 1)
    (strandDiff_equivariant K p d 0 (Fact.out : p.Prime).pos u)
    (LinearMap.ker (strandDiff K p d 0 (Fact.out : p.Prime).pos)) (strandI K p d 1)
    (strandKerDiff0_inv K p d (Fact.out : p.Prime).pos u) (strandI_inv K p d 1 u) rfl hd0.symm

private lemma degPStrand_pair_S (p : ℕ) [Fact p.Prime] [CharP K p] (d : ℕ)
    (u : Module.End K (Fin d → K)) (b : ℕ) (hb : 1 ≤ b) (hbp : b < p)
    (hinf : LinearMap.range (strandKappaShift K p d b hbp) ⊓
      LinearMap.range (strandDiffPrev K p d b hb (le_of_lt hbp)) = strandI K p d b) :
    EquivEnd K
      (strandSubQuotAct K (strandAct K u b)
        (strandS K p d b hb (le_of_lt hbp)) (strandI K p d b)
        (strandS_inv K p d b hb (le_of_lt hbp) u) (strandI_inv K p d b u))
      (LinearMap.prodMap
        (strandSubQuotAct K (strandAct K u b)
          (LinearMap.range (strandKappaShift K p d b hbp)) (strandI K p d b)
          (strandKappaShift_range_inv K p d b hbp u) (strandI_inv K p d b u))
        (strandSubQuotAct K (strandAct K u b)
          (LinearMap.range (strandDiffPrev K p d b hb (le_of_lt hbp))) (strandI K p d b)
          (strandDiffPrev_range_inv K p d b hb (le_of_lt hbp) u)
          (strandI_inv K p d b u))) :=
  GradedCartierOps.equivariant_sup_quotient_of_eq (strandAct K u b)
    (strandS K p d b hb (le_of_lt hbp))
    (LinearMap.range (strandKappaShift K p d b hbp))
    (LinearMap.range (strandDiffPrev K p d b hb (le_of_lt hbp)))
    (strandI K p d b) (by simp [strandS, hbp]) hinf
    (strandS_inv K p d b hb (le_of_lt hbp) u) (strandKappaShift_range_inv K p d b hbp u)
    (strandDiffPrev_range_inv K p d b hb (le_of_lt hbp) u) (strandI_inv K p d b u)

private lemma degPStrand_pair_kappa (p : ℕ) [Fact p.Prime] [CharP K p] (d : ℕ)
    (u : Module.End K (Fin d → K)) (b : ℕ) (hbp : b < p)
    (hκ_comap : (strandI K p d b).comap (strandKappaShift K p d b hbp) =
      strandK K p d (b + 1)) :
    EquivEnd K
      (strandQuotAct K (strandAct K u (b + 1)) (strandK K p d (b + 1))
        (strandK_inv K p d (b + 1) u))
      (strandSubQuotAct K (strandAct K u b)
        (LinearMap.range (strandKappaShift K p d b hbp)) (strandI K p d b)
        (strandKappaShift_range_inv K p d b hbp u) (strandI_inv K p d b u)) :=
  GradedCartierOps.equivariant_quotient_isom (strandKappaShift K p d b hbp)
    (strandAct K u (b + 1)) (strandAct K u b)
    (fun x ↦ by
      simp only [strandKappaShift, LinearMap.comp_apply, LinearEquiv.coe_coe,
        strandKappa_equivariant, degPStrandCongr_strandAct])
    (strandK K p d (b + 1)) (strandI K p d b)
    (strandK_inv K p d (b + 1) u) (strandI_inv K p d b u) hκ_comap

private lemma degPStrand_pair_d (p : ℕ) [Fact p.Prime] [CharP K p] (d : ℕ)
    (u : Module.End K (Fin d → K)) (b : ℕ) (hb2 : 2 ≤ b) (hbp : b ≤ p)
    (hd_comap : (strandI K p d b).comap
        (strandDiffPrev K p d b (Nat.le_of_succ_le hb2) hbp) = strandK K p d (b - 1)) :
    EquivEnd K
      (strandQuotAct K (strandAct K u (b - 1)) (strandK K p d (b - 1))
        (strandK_inv K p d (b - 1) u))
      (strandSubQuotAct K (strandAct K u b)
        (LinearMap.range (strandDiffPrev K p d b (Nat.le_of_succ_le hb2) hbp))
        (strandI K p d b)
        (strandDiffPrev_range_inv K p d b (Nat.le_of_succ_le hb2) hbp u)
        (strandI_inv K p d b u)) :=
  GradedCartierOps.equivariant_quotient_isom
    (strandDiffPrev K p d b (Nat.le_of_succ_le hb2) hbp)
    (strandAct K u (b - 1)) (strandAct K u b)
    (fun x ↦ by
      simp only [strandDiffPrev, LinearMap.comp_apply, LinearEquiv.coe_coe,
        strandDiff_equivariant, degPStrandCongr_strandAct])
    (strandK K p d (b - 1)) (strandI K p d b)
    (strandK_inv K p d (b - 1) u) (strandI_inv K p d b u) hd_comap

private lemma degPStrand_pair_K1 (p : ℕ) [Fact p.Prime] [CharP K p] (d : ℕ)
    (u : Module.End K (Fin d → K))
    (hκK1 : ∀ x ∈ strandK K p d 1,
      strandKappaShift K p d 0 (Fact.out : p.Prime).pos x ∈
        LinearMap.ker (strandDiff K p d 0 (Fact.out : p.Prime).pos))
    (hκK1_ker : ∀ x ∈ strandK K p d 1,
      (strandKappaShift K p d 0 (Fact.out : p.Prime).pos x = 0 ↔
        x ∈ strandS K p d 1 le_rfl (Fact.out : p.Prime).one_le))
    (hκK1_surj : ∀ z ∈ LinearMap.ker (strandDiff K p d 0 (Fact.out : p.Prime).pos),
      ∃ x ∈ strandK K p d 1,
        strandKappaShift K p d 0 (Fact.out : p.Prime).pos x = z) :
    EquivEnd K
      (strandSubQuotAct K (strandAct K u 1)
        (strandK K p d 1) (strandS K p d 1 le_rfl (Fact.out : p.Prime).one_le)
        (strandK_inv K p d 1 u)
        (strandS_inv K p d 1 le_rfl (Fact.out : p.Prime).one_le u))
      ((strandAct K u 0).restrict
        (strandKerDiff0_inv K p d (Fact.out : p.Prime).pos u)) :=
  GradedCartierOps.equivariant_sub_quotient_isom
    (strandKappaShift K p d 0 (Fact.out : p.Prime).pos)
    (strandAct K u 1) (strandAct K u 0)
    (fun x ↦ by
      simp only [strandKappaShift, LinearMap.comp_apply, LinearEquiv.coe_coe,
        strandKappa_equivariant, degPStrandCongr_strandAct])
    (strandK K p d 1) (strandS K p d 1 le_rfl (Fact.out : p.Prime).one_le)
    (LinearMap.ker (strandDiff K p d 0 (Fact.out : p.Prime).pos))
    (strandK_inv K p d 1 u) (strandS_inv K p d 1 le_rfl (Fact.out : p.Prime).one_le u)
    (strandKerDiff0_inv K p d (Fact.out : p.Prime).pos u) hκK1 hκK1_ker hκK1_surj

/-- **Cartier-check §4.1 & Pairing-check §3.1 (Canonical filtration & quotient pairing)**
(`results/half-spin-oddp-cartier-check.md` §4.1, `69a5c3c`;
`results/half-spin-oddp-pairing-check.md` §3.1, `a392de0`):
for every prime `p`, `d : ℕ`, and `u : End_K(K^d)`, the canonical filtration
`I_b ⊆ S_b ⊆ K_b ⊆ N_b` (`1 ≤ b ≤ p`) is `u`-stable and every filtration quotient pairs
`u`-equivariantly across degrees:
1. `N_b / K_b ≃ₗ I_b` via `T_b` (`1 ≤ b < p`).
2. `S_b / I_b ≃ₗ (κN_{b+1} / I_b) × (dN_{b-1} / I_b)` (`1 ≤ b < p`),
   via `κN_{b+1} ∩ dN_{b-1} = I_b`.
3. `N_{b+1} / K_{b+1} ≃ₗ κN_{b+1} / I_b` via `κ_{b+1}` (`1 ≤ b ≤ p - 2`), and `κN_p = I_{p-1}`
   with `N_p ≃ₗ I_{p-1}` via `κ_p`.
4. `N_{b-1} / K_{b-1} ≃ₗ dN_{b-1} / I_b` via `d_{b-1}` (`2 ≤ b ≤ p`), and `dN_0 = I_1` with
   `N_0 / ker d_0 ≃ₗ I_1` via `d_0`.
5. `K_b = S_b` for `2 ≤ b ≤ p`, and `K_1 / S_1 ≃ₗ ker d_0` via `κ_1`. -/
theorem degPStrand_canonical_filtration_pairing (p : ℕ) [Fact p.Prime] [CharP K p]
    (d : ℕ) (u : Module.End K (Fin d → K)) :
    (∀ (b : ℕ) (hb : 1 ≤ b) (hbp : b ≤ p),
      strandI K p d b ≤ strandS K p d b hb hbp ∧ strandS K p d b hb hbp ≤ strandK K p d b) ∧
    (∀ (b : ℕ) (_ : 1 ≤ b) (_ : b < p),
      EquivEnd K
        (strandQuotAct K (strandAct K u b) (strandK K p d b) (strandK_inv K p d b u))
        ((strandAct K u b).restrict (strandI_inv K p d b u))) ∧
    (∀ (b : ℕ) (hb : 1 ≤ b) (hbp : b < p),
      LinearMap.range (strandKappaShift K p d b hbp) ⊓
        LinearMap.range (strandDiffPrev K p d b hb (le_of_lt hbp)) = strandI K p d b ∧
      EquivEnd K
        (strandSubQuotAct K (strandAct K u b)
          (strandS K p d b hb (le_of_lt hbp)) (strandI K p d b)
          (strandS_inv K p d b hb (le_of_lt hbp) u) (strandI_inv K p d b u))
        (LinearMap.prodMap
          (strandSubQuotAct K (strandAct K u b)
            (LinearMap.range (strandKappaShift K p d b hbp)) (strandI K p d b)
            (strandKappaShift_range_inv K p d b hbp u) (strandI_inv K p d b u))
          (strandSubQuotAct K (strandAct K u b)
            (LinearMap.range (strandDiffPrev K p d b hb (le_of_lt hbp))) (strandI K p d b)
            (strandDiffPrev_range_inv K p d b hb (le_of_lt hbp) u)
            (strandI_inv K p d b u)))) ∧
    (∀ (b : ℕ) (_ : 1 ≤ b) (hbp : b < p),
      EquivEnd K
        (strandQuotAct K (strandAct K u (b + 1)) (strandK K p d (b + 1))
          (strandK_inv K p d (b + 1) u))
        (strandSubQuotAct K (strandAct K u b)
          (LinearMap.range (strandKappaShift K p d b hbp)) (strandI K p d b)
          (strandKappaShift_range_inv K p d b hbp u) (strandI_inv K p d b u))) ∧
    (LinearMap.range (strandKappaShift K p d (p - 1)
        (Nat.sub_lt (Fact.out : p.Prime).pos Nat.zero_lt_one)) = strandI K p d (p - 1) ∧
      EquivEnd K (strandAct (p := p) K u p)
        ((strandAct K u (p - 1)).restrict (strandI_inv K p d (p - 1) u))) ∧
    (∀ (b : ℕ) (hb2 : 2 ≤ b) (hbp : b ≤ p),
      EquivEnd K
        (strandQuotAct K (strandAct K u (b - 1)) (strandK K p d (b - 1))
          (strandK_inv K p d (b - 1) u))
        (strandSubQuotAct K (strandAct K u b)
          (LinearMap.range (strandDiffPrev K p d b (Nat.le_of_succ_le hb2) hbp))
          (strandI K p d b)
          (strandDiffPrev_range_inv K p d b (Nat.le_of_succ_le hb2) hbp u)
          (strandI_inv K p d b u))) ∧
    (LinearMap.range (strandDiff K p d 0 (Fact.out : p.Prime).pos) = strandI K p d 1 ∧
      EquivEnd K
        (strandQuotAct K (strandAct K u 0)
          (LinearMap.ker (strandDiff K p d 0 (Fact.out : p.Prime).pos))
          (strandKerDiff0_inv K p d (Fact.out : p.Prime).pos u))
        ((strandAct K u 1).restrict (strandI_inv K p d 1 u))) ∧
    (∀ (b : ℕ) (hb2 : 2 ≤ b) (hbp : b ≤ p),
      strandK K p d b = strandS K p d b (Nat.le_of_succ_le hb2) hbp) ∧
    EquivEnd K
      (strandSubQuotAct K (strandAct K u 1)
        (strandK K p d 1) (strandS K p d 1 le_rfl (Fact.out : p.Prime).one_le)
        (strandK_inv K p d 1 u)
        (strandS_inv K p d 1 le_rfl (Fact.out : p.Prime).one_le u))
      ((strandAct K u 0).restrict
        (strandKerDiff0_inv K p d (Fact.out : p.Prime).pos u)) := by
  obtain ⟨hISK, hinf, hκ_comap, hd_comap, hd0, hKS_ge2, hκK1, hκK1_ker, hκK1_surj⟩ :=
    degPStrand_canonical_bridges (K := K) p d
  exact ⟨hISK,
    fun b _ hbp ↦ degPStrand_pair_T (K := K) p d u b hbp,
    fun b hb hbp ↦ ⟨hinf b hb hbp, degPStrand_pair_S (K := K) p d u b hb hbp (hinf b hb hbp)⟩,
    fun b hb hbp ↦ degPStrand_pair_kappa (K := K) p d u b hbp (hκ_comap b hb hbp),
    degPStrand_top_kappa_isom (K := K) p d u,
    fun b hb2 hbp ↦ degPStrand_pair_d (K := K) p d u b hb2 hbp (hd_comap b hb2 hbp),
    ⟨hd0, degPStrand_pair_d0 (K := K) p d u hd0⟩,
    hKS_ge2,
    degPStrand_pair_K1 (K := K) p d u hκK1 hκK1_ker hκK1_surj⟩

/-- **Pairing-check §2 Step 2 (`c < p` reduction of `sdim X(J_c)` to `sdim S^p(J_c) - ε`)**
(`results/half-spin-oddp-pairing-check.md` §2 Step 2, `a392de0`):
for odd prime `p`, `1 ≤ c < p`, and `ε = (-1)^(c - 1) ∈ ZMod p`, given `s_r = ε^r C(c + r - 1, r)`
and `l_r = ε^r C(c, r)` for `1 ≤ r < p` (`l_0 = 1`, `l_p = 0`), we have
`∑_{b=0}^p (-1)^b s_{p - b} l_b = s_p - ε` in `ZMod p`. -/
theorem pairing_check_c_lt_p_reduction (p : ℕ) [Fact p.Prime] (hp_odd : Odd p)
    {c : ℕ} (hc1 : 1 ≤ c) (hcp : c < p) (s l : ℕ → ZMod p)
    (hl0 : l 0 = 1) (hlp : l p = 0)
    (hs : ∀ r, 1 ≤ r → r < p →
      s r = ((-1 : ZMod p) ^ (c - 1)) ^ r * (Nat.choose (c + r - 1) r : ZMod p))
    (hl : ∀ r, 1 ≤ r → r < p →
      l r = ((-1 : ZMod p) ^ (c - 1)) ^ r * (Nat.choose c r : ZMod p)) :
    ∑ b ∈ Finset.range (p + 1), (-1 : ZMod p) ^ b * s (p - b) * l b =
      s p - (-1 : ZMod p) ^ (c - 1) := by
  have hp_prime : p.Prime := Fact.out
  have hp_pos : 0 < p := hp_prime.pos
  set ε : ZMod p := (-1 : ZMod p) ^ (c - 1)
  have hε_p : ε ^ p = ε := by
    obtain ⟨t, ht⟩ := hp_odd
    have hsq : ε ^ 2 = 1 := by
      dsimp only [ε]; rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
    calc ε ^ p = ε ^ (2 * t + 1) := congrArg (ε ^ ·) ht
      _ = (ε ^ 2) ^ t * ε := by rw [pow_succ, pow_mul]
      _ = ε := by rw [hsq, one_pow, one_mul]
  have hint_id : ∀ (m : ℕ) (hm : 1 ≤ m) (k : ℕ) (hk : k ≤ p),
      (∑ b ∈ Finset.range (k + 1), (-1 : ℤ) ^ b *
        (Nat.choose (m + (k - b) - 1) (k - b) : ℤ) * (Nat.choose m b : ℤ)) =
      if k = 0 then 1 else 0 := by
    intro m hm
    obtain ⟨r, rfl⟩ : ∃ r, m = r + 1 := ⟨m - 1, (Nat.sub_add_cancel hm).symm⟩
    induction r with
    | zero =>
      intro k hk
      cases k with
      | zero => simp
      | succ n =>
        rw [Finset.sum_range_succ', Finset.sum_range_succ']
        have hrest : ∑ x ∈ Finset.range n, (-1 : ℤ) ^ (x + 1 + 1) *
            (Nat.choose (1 + (n + 1 - (x + 1 + 1)) - 1) (n + 1 - (x + 1 + 1)) : ℤ) *
            (Nat.choose 1 (x + 1 + 1) : ℤ) = 0 :=
          Finset.sum_eq_zero fun x _ ↦ by
            rw [Nat.choose_eq_zero_of_lt (show 1 < x + 1 + 1 by omega)]; simp
        rw [hrest]; simp
    | succ r ih =>
      let S (a : ℕ) : Polynomial ℤ :=
        ∑ j ∈ Finset.range (p + 1),
          Polynomial.C (Nat.choose (a + j - 1) j : ℤ) * Polynomial.X ^ j
      have hpoly_coeff : ∀ (a : ℕ) (ha : 1 ≤ a) (k : ℕ) (hk : k ≤ p),
          (S a * (1 - Polynomial.X) ^ a).coeff k =
            ∑ b ∈ Finset.range (k + 1), (-1 : ℤ) ^ b *
              (Nat.choose (a + (k - b) - 1) (k - b) : ℤ) * (Nat.choose a b : ℤ) := by
        intro a _ k hk
        rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
        have h1mX : ∀ b : ℕ, ((1 - Polynomial.X : Polynomial ℤ) ^ a).coeff b =
            (-1 : ℤ) ^ b * (Nat.choose a b : ℤ) := fun b ↦ by
          rw [sub_eq_add_neg, add_comm, add_pow, Polynomial.finsetSum_coeff]
          have hterm : ∀ j : ℕ,
              ((-Polynomial.X : Polynomial ℤ) ^ j * 1 ^ (a - j) *
                  (Nat.choose a j : Polynomial ℤ)).coeff b =
                if b = j then (-1 : ℤ) ^ j * (Nat.choose a j : ℤ) else 0 := fun j ↦ by
            have heq : (-Polynomial.X : Polynomial ℤ) ^ j * 1 ^ (a - j) *
                (Nat.choose a j : Polynomial ℤ) =
                Polynomial.C ((-1 : ℤ) ^ j * (Nat.choose a j : ℤ)) * Polynomial.X ^ j := by
              rw [one_pow, mul_one, neg_eq_neg_one_mul, mul_pow, Polynomial.C_mul,
                Polynomial.C_pow, Polynomial.C_neg, Polynomial.C_1, Polynomial.C_eq_natCast]
              ring
            rw [heq, Polynomial.coeff_C_mul_X_pow]
          simp_rw [hterm]
          by_cases hba : b ≤ a
          · rw [Finset.sum_eq_single b]
            · simp
            · intro j _ hjb; simp [Ne.symm hjb]
            · intro h; exact (h (Finset.mem_range.mpr (by omega))).elim
          · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, mul_zero]
            refine Finset.sum_eq_zero fun j hj ↦ ?_
            have hjb : b ≠ j := by have := Finset.mem_range.mp hj; omega
            simp [hjb]
        have hS_coeff : ∀ j : ℕ, j ≤ p →
            (S a).coeff j = (Nat.choose (a + j - 1) j : ℤ) := fun j hj ↦ by
          dsimp only [S]
          rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single j]
          · simp
          · intro l _ hlj; simp [Ne.symm hlj]
          · intro h; exact (h (Finset.mem_range.mpr (by omega))).elim
        rw [← Finset.sum_range_reflect]
        refine Finset.sum_congr rfl fun b hb ↦ ?_
        have hbk : b ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hb)
        simp only [Nat.succ_sub_one, Nat.sub_sub_self hbk]
        rw [hS_coeff (k - b) (by omega), h1mX b]
        ring
      have hstep : ∀ j ≤ p, (S (r + 1 + 1) * (1 - Polynomial.X)).coeff j = (S (r + 1)).coeff j := by
        intro j hj
        have hS_coeff : ∀ (a l : ℕ), l ≤ p →
            (S a).coeff l = (Nat.choose (a + l - 1) l : ℤ) := fun a l hl ↦ by
          dsimp only [S]
          rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single l]
          · simp
          · intro t _ htl; simp [Ne.symm htl]
          · intro h; exact (h (Finset.mem_range.mpr (by omega))).elim
        rw [mul_sub, mul_one, Polynomial.coeff_sub, hS_coeff (r + 1 + 1) j hj,
          hS_coeff (r + 1) j hj]
        cases j with
        | zero => simp
        | succ t =>
          rw [Polynomial.coeff_mul_X, hS_coeff (r + 1 + 1) t (by omega)]
          have hpas : Nat.choose (r + 1 + 1 + (t + 1) - 1) (t + 1) =
              Nat.choose (r + 1 + (t + 1) - 1) (t + 1) +
              Nat.choose (r + 1 + 1 + t - 1) t := by
            have h1 : r + 1 + 1 + (t + 1) - 1 = (r + t + 1) + 1 := by omega
            have h2 : r + 1 + (t + 1) - 1 = r + t + 1 := by omega
            have h3 : r + 1 + 1 + t - 1 = r + t + 1 := by omega
            rw [h1, h2, h3, Nat.choose_succ_succ, add_comm]
          rw [hpas, Nat.cast_add]; ring
      intro k hk
      rw [← hpoly_coeff (r + 1 + 1) (by omega) k hk, pow_succ', ← mul_assoc]
      have hmul_eq : (S (r + 1 + 1) * (1 - Polynomial.X) * (1 - Polynomial.X) ^ (r + 1)).coeff k =
          (S (r + 1) * (1 - Polynomial.X) ^ (r + 1)).coeff k := by
        rw [Polynomial.coeff_mul, Polynomial.coeff_mul]
        refine Finset.sum_congr rfl fun xy hxy ↦ ?_
        have hx : xy.1 ≤ k := by have := Finset.mem_antidiagonal.mp hxy; omega
        rw [hstep xy.1 (by omega)]
      rw [hmul_eq, hpoly_coeff (r + 1) (by omega) k hk]
      exact ih (by omega) k hk
  have hcast : (∑ b ∈ Finset.range (p + 1), (-1 : ZMod p) ^ b *
      (Nat.choose (c + (p - b) - 1) (p - b) : ZMod p) * (Nat.choose c b : ZMod p)) = 0 := by
    have h0 := congrArg (Int.cast (R := ZMod p)) (hint_id c hc1 p le_rfl)
    simp only [Nat.ne_of_gt hp_pos, ↓reduceIte, Int.cast_zero, Int.cast_sum, Int.cast_mul,
      Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_natCast] at h0
    exact h0
  have hlucas : (Nat.choose (c + p - 1) p : ZMod p) = 1 := by
    have hmod := Choose.choose_modEq_choose_mod_mul_choose_div_nat (n := c + p - 1) (k := p)
      (p := p)
    have h1 : (c + p - 1) % p = c - 1 := by
      rw [show c + p - 1 = (c - 1) + p by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have h2 : (c + p - 1) / p = 1 := by
      rw [show c + p - 1 = (c - 1) + 1 * p by omega, Nat.add_mul_div_right _ _ hp_pos,
        Nat.div_eq_of_lt (by omega), zero_add]
    rw [h1, h2, Nat.mod_self, Nat.div_self hp_pos, Nat.choose_zero_right, Nat.choose_one_right,
      mul_one] at hmod
    have hZ := (ZMod.natCast_eq_natCast_iff _ _ p).mpr hmod
    simpa using hZ
  have hsplit : Finset.range (p + 1) = insert 0 (insert p (Finset.Icc 1 (p - 1))) := by
    ext b; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  have h0not : (0 : ℕ) ∉ insert p (Finset.Icc 1 (p - 1)) := by
    simp only [Finset.mem_insert, Finset.mem_Icc]; omega
  have hpnot : p ∉ Finset.Icc 1 (p - 1) := by simp only [Finset.mem_Icc]; omega
  rw [hsplit, Finset.sum_insert h0not, Finset.sum_insert hpnot] at hcast ⊢
  simp only [pow_zero, one_mul, Nat.sub_zero, hl0, mul_one, hlp, mul_zero, zero_add,
    Nat.choose_zero_right, Nat.cast_one, Nat.choose_eq_zero_of_lt hcp, Nat.cast_zero,
    hlucas] at hcast ⊢
  have hmid : ∑ b ∈ Finset.Icc 1 (p - 1), (-1 : ZMod p) ^ b * s (p - b) * l b =
      ε * ∑ b ∈ Finset.Icc 1 (p - 1), (-1 : ZMod p) ^ b *
        (Nat.choose (c + (p - b) - 1) (p - b) : ZMod p) * (Nat.choose c b : ZMod p) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b hb ↦ ?_
    have hb1 : 1 ≤ b := (Finset.mem_Icc.mp hb).1
    have hbp : b < p := by have := (Finset.mem_Icc.mp hb).2; omega
    rw [hs (p - b) (by omega) (by omega), hl b hb1 hbp]
    have hpow : ε ^ (p - b) * ε ^ b = ε := by
      rw [← pow_add, Nat.sub_add_cancel (le_of_lt hbp), hε_p]
    calc (-1 : ZMod p) ^ b * (ε ^ (p - b) * ↑(Nat.choose (c + (p - b) - 1) (p - b))) *
          (ε ^ b * ↑(Nat.choose c b))
        = (ε ^ (p - b) * ε ^ b) *
            ((-1 : ZMod p) ^ b * ↑(Nat.choose (c + (p - b) - 1) (p - b)) * ↑(Nat.choose c b)) := by
          ring
      _ = ε * ((-1 : ZMod p) ^ b * ↑(Nat.choose (c + (p - b) - 1) (p - b)) *
            ↑(Nat.choose c b)) := by rw [hpow]
  rw [hmid]
  have hsum_mid : ∑ b ∈ Finset.Icc 1 (p - 1), (-1 : ZMod p) ^ b *
      (Nat.choose (c + (p - b) - 1) (p - b) : ZMod p) * (Nat.choose c b : ZMod p) = -1 :=
    eq_neg_of_add_eq_zero_right hcast
  rw [hsum_mid]
  ring

private lemma polyAct_mul {d : ℕ} (v w : Module.End K (Fin d → K)) (g : MvPolynomial (Fin d) K) :
    polyAct K (v * w) g = polyAct K v (polyAct K w g) := by
  have hcomp : polyAct K (v * w) = (polyAct K v).comp (polyAct K w) := by
    apply MvPolynomial.algHom_ext; intro i
    simp only [polyAct, AlgHom.comp_apply, MvPolynomial.aeval_X, map_sum, map_smul,
      Module.End.mul_apply, Finset.smul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hvec : w (Pi.single i 1) = ∑ j : Fin d, w (Pi.single i 1) j • Pi.single j 1 := by
      funext t; simp [Finset.sum_apply, Pi.single_apply]
    have hv_apply : v (w (Pi.single i 1)) l =
        ∑ j : Fin d, w (Pi.single i 1) j * v (Pi.single j 1) l := by
      conv_lhs => rw [hvec]
      rw [map_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun j _ ↦ by rw [map_smul]; rfl
    rw [hv_apply, Finset.sum_smul]
    refine Finset.sum_congr rfl fun j _ ↦ by rw [smul_smul]
  exact AlgHom.congr_fun hcomp g

private lemma polyAct_one {d : ℕ} (g : MvPolynomial (Fin d) K) :
    polyAct K (1 : Module.End K (Fin d → K)) g = g := by
  have hid : polyAct K (1 : Module.End K (Fin d → K)) = AlgHom.id K _ := by
    apply MvPolynomial.algHom_ext; intro i
    simp only [polyAct, MvPolynomial.aeval_X, AlgHom.id_apply, Module.End.one_apply]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [Pi.single_eq_of_ne hji]
    · intro h; exact (h (Finset.mem_univ i)).elim
  exact AlgHom.congr_fun hid g

private lemma polyDegAct_pow {d : ℕ} (u : Module.End K (Fin d → K)) (n k : ℕ) :
    (polyDegAct K u n) ^ k = polyDegAct K (u ^ k) n := by
  induction k with
  | zero =>
    apply LinearMap.ext; intro f; apply Subtype.ext
    change f.1 = polyAct K (1 : Module.End K (Fin d → K)) f.1
    exact (polyAct_one K f.1).symm
  | succ k ih =>
    rw [pow_succ', pow_succ', ih]
    apply LinearMap.ext; intro f; apply Subtype.ext
    change polyAct K u (polyAct K (u ^ k) f.1) = polyAct K (u * u ^ k) f.1
    exact (polyAct_mul K u (u ^ k) f.1).symm

private lemma isUnipotent_polyDegAct (p : ℕ) [Fact p.Prime] [CharP K p] {d : ℕ}
    {u : Module.End K (Fin d → K)} (hu : IsUnipotent u) (n : ℕ) :
    IsUnipotent (polyDegAct K u n) := by
  obtain ⟨e, he⟩ := (isUnipotent_iff_exists_pow_prime_pow_eq_one p u).mp hu
  rw [isUnipotent_iff_exists_pow_prime_pow_eq_one p]
  refine ⟨e, ?_⟩
  rw [polyDegAct_pow, he]
  apply LinearMap.ext; intro f; apply Subtype.ext
  exact polyAct_one K f.1


/-- **Pairing-check §2 Step 3 (Norm splitting of `S^p(J_c)`)**
(`results/half-spin-oddp-pairing-check.md` §2 Step 3, `a392de0`):
for prime `p`, field `K` of characteristic `p`, and `1 ≤ c ≤ p`, the norm element
`N(x_{c-1}) = ∏_{i=0}^{p-1} u^i(X_{c-1})` spans a `u`-invariant line in `S^p(J_c) = PolyDeg K c p`
complemented `u`-equivariantly by `F' = {f ∈ S^p(J_c) | deg_{X_{c-1}}(f) < p}`.
Consequently `S^p(J_c) ≃ₗ K · N(x_{c-1}) × F'` `u`-equivariantly and
`sdim p (polyDegAct K (jordanBlock K c) p) = 1 + sdim p (polyDegAct|_{F'})`. -/
theorem pairing_check_symP_norm_splitting (p : ℕ) [Fact p.Prime] [CharP K p]
    {c : ℕ} (hc1 : 1 ≤ c) (hcp : c ≤ p) :
    let u := jordanBlock K c
    let F' : Submodule K (PolyDeg K c p) :=
      { carrier := {f | ∀ m ∈ f.1.support, m ⟨c - 1, by omega⟩ < p}
        zero_mem' := fun m hm ↦ by simp at hm
        add_mem' := fun {f g} hf hg m hm ↦ by
          rw [MvPolynomial.mem_support_iff, Submodule.coe_add, AddMonoidAlgebra.coeff_add,
            Finsupp.add_apply] at hm
          by_cases h1 : f.1.coeff m ≠ 0
          · exact hf m (MvPolynomial.mem_support_iff.mpr h1)
          · push Not at h1; rw [h1, zero_add] at hm
            exact hg m (MvPolynomial.mem_support_iff.mpr hm)
        smul_mem' := fun r {f} hf m hm ↦ by
          rw [MvPolynomial.mem_support_iff, Submodule.coe_smul, MvPolynomial.coeff_smul,
            smul_eq_mul] at hm
          exact hf m (MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul hm)) }
    ∃ (hF'_inv : ∀ f ∈ F', polyDegAct K u p f ∈ F')
      (N : PolyDeg K c p),
      polyDegAct K u p N = N ∧
      N.1.coeff (Finsupp.single ⟨c - 1, by omega⟩ p) = 1 ∧
      IsCompl (Submodule.span K {N}) F' ∧
      sdim p (polyDegAct K u p) = 1 + sdim p ((polyDegAct K u p).restrict hF'_inv) := by
  intro u F'
  let eLast : Fin c := ⟨c - 1, by omega⟩
  let pt : Fin c → K := Pi.single eLast 1
  have hu_last : ∀ v : Fin c → K, u v eLast = v eLast := fun v ↦ by
    change (v + shift K c v) eLast = v eLast
    have h0 : shift K c v eLast = 0 := by
      have hlt : ¬ eLast.1 + 1 < c := by dsimp only [eLast]; omega
      simp [shift, hlt]
    simp [h0]
  have heval_polyAct : ∀ g : MvPolynomial (Fin c) K,
      MvPolynomial.aeval pt (polyAct K u g) = MvPolynomial.aeval pt g := fun g ↦ by
    have hcomp : (MvPolynomial.aeval pt).comp (polyAct K u) = MvPolynomial.aeval pt := by
      apply MvPolynomial.algHom_ext; intro i
      simp only [AlgHom.comp_apply, polyAct, MvPolynomial.aeval_X, map_sum, map_smul, smul_eq_mul]
      rw [Finset.sum_eq_single eLast]
      · rw [hu_last]; by_cases h : i = eLast <;> simp [pt, h, eq_comm]
      · intro j _ hje; simp [pt, Pi.single_eq_of_ne hje]
      · intro h; exact (h (Finset.mem_univ eLast)).elim
    exact AlgHom.congr_fun hcomp g
  have hmon_zero : ∀ (f : PolyDeg K c p) (m : Fin c →₀ ℕ),
      m ∈ f.1.support → m ≠ Finsupp.single eLast p →
      MvPolynomial.aeval pt (MvPolynomial.monomial m (f.1.coeff m)) = 0 := fun f m hm hne ↦ by
    have hf : f.1.IsHomogeneous p := (MvPolynomial.mem_homogeneousSubmodule _ _).mp f.2
    rw [MvPolynomial.aeval_monomial, Algebra.algebraMap_self, RingHom.id_apply]
    have hwt : Finsupp.weight 1 m = p := hf (MvPolynomial.mem_support_iff.mp hm)
    have hsum : ∑ i : Fin c, m i = p := by
      rw [← hwt, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]; simp
    have hex : ∃ j : Fin c, j ≠ eLast ∧ m j ≠ 0 := by
      by_contra hall; push Not at hall
      apply hne; ext j
      by_cases hj : j = eLast
      · subst hj
        rw [Finsupp.single_eq_same, ← hsum, Finset.sum_eq_single eLast]
        · intro i _ hie; exact hall i hie
        · intro h; exact (h (Finset.mem_univ eLast)).elim
      · rw [Finsupp.single_eq_of_ne hj]; exact hall j hj
    obtain ⟨j, hje, hmj⟩ := hex
    have hprod0 : m.prod (fun i k ↦ pt i ^ k) = 0 := by
      rw [Finsupp.prod]
      refine Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hmj) ?_
      dsimp only [pt]
      rw [Pi.single_eq_of_ne hje, zero_pow hmj]
    rw [hprod0, mul_zero]
  have heval_hom : ∀ f : PolyDeg K c p,
      MvPolynomial.aeval pt f.1 = f.1.coeff (Finsupp.single eLast p) := fun f ↦ by
    conv_lhs => rw [f.1.as_sum]
    rw [map_sum]
    by_cases hmem : Finsupp.single eLast p ∈ f.1.support
    · rw [Finset.sum_eq_single (Finsupp.single eLast p)]
      · rw [MvPolynomial.aeval_monomial, Algebra.algebraMap_self, RingHom.id_apply,
          Finsupp.prod_single_index (by simp)]
        simp [pt]
      · intro m hm hne; exact hmon_zero f m hm hne
      · intro h; exact absurd hmem h
    · rw [MvPolynomial.notMem_support_iff.mp hmem]
      refine Finset.sum_eq_zero fun m hm ↦ hmon_zero f m hm (fun h ↦ hmem (h ▸ hm))
  have hmem_F'_iff : ∀ f : PolyDeg K c p, f ∈ F' ↔ MvPolynomial.aeval pt f.1 = 0 := fun f ↦ by
    rw [heval_hom f]
    constructor
    · intro hf
      by_contra hne
      have hlt := hf (Finsupp.single eLast p) (MvPolynomial.mem_support_iff.mpr hne)
      simp [eLast] at hlt
    · intro h0 m hm
      have hf : f.1.IsHomogeneous p := (MvPolynomial.mem_homogeneousSubmodule _ _).mp f.2
      have hwt : Finsupp.weight 1 m = p := hf (MvPolynomial.mem_support_iff.mp hm)
      have hsum : ∑ i : Fin c, m i = p := by
        rw [← hwt, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]; simp
      have hle : m eLast ≤ p := by
        rw [← hsum]; exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ eLast)
      refine lt_of_le_of_ne hle fun heq ↦ ?_
      have hm_eq : m = Finsupp.single eLast p := by
        ext j
        by_cases hj : j = eLast
        · subst hj; simpa using heq
        · rw [Finsupp.single_eq_of_ne hj]
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ eLast), heq] at hsum
          have h0rest : ∑ i ∈ Finset.univ.erase eLast, m i = 0 := by omega
          exact (Finset.sum_eq_zero_iff.mp h0rest) j (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)
      rw [hm_eq] at hm
      exact MvPolynomial.mem_support_iff.mp hm h0
  have hF'_inv : ∀ f ∈ F', polyDegAct K u p f ∈ F' := fun f hf ↦ by
    rw [hmem_F'_iff] at hf ⊢
    exact (heval_polyAct f.1).trans hf
  let Npoly : MvPolynomial (Fin c) K :=
    ∏ i : Fin p, polyAct K (u ^ i.1) (MvPolynomial.X eLast)
  have hN_hom : Npoly.IsHomogeneous p := by
    have hcard : ∑ _ : Fin p, 1 = p := by simp
    rw [← hcard]
    refine MvPolynomial.IsHomogeneous.prod _ _ _ fun i _ ↦ ?_
    have hX : (MvPolynomial.X eLast : MvPolynomial (Fin c) K) ∈
        MvPolynomial.homogeneousSubmodule (Fin c) K 1 :=
      (MvPolynomial.mem_homogeneousSubmodule _ _).mpr (MvPolynomial.isHomogeneous_X K eLast)
    exact (MvPolynomial.mem_homogeneousSubmodule _ _).mp
      (polyDegAct K (u ^ i.1) 1 ⟨MvPolynomial.X eLast, hX⟩).2
  let N : PolyDeg K c p := ⟨Npoly, (MvPolynomial.mem_homogeneousSubmodule _ _).mpr hN_hom⟩
  have hup : u ^ p = 1 := by
    simpa only [pow_one] using jordanBlock_pow_prime_pow (K := K) p (d := c) (e := 1) (by simpa)
  have hN_inv : polyDegAct K u p N = N := Subtype.ext <| by
    change polyAct K u (∏ i : Fin p, polyAct K (u ^ i.1) (MvPolynomial.X eLast)) =
      ∏ i : Fin p, polyAct K (u ^ i.1) (MvPolynomial.X eLast)
    rw [map_prod]
    let eShift : Fin p ≃ Fin p :=
      { toFun := fun i ↦ ⟨(i.1 + 1) % p, Nat.mod_lt _ (Fact.out : p.Prime).pos⟩
        invFun := fun i ↦ ⟨(i.1 + (p - 1)) % p, Nat.mod_lt _ (Fact.out : p.Prime).pos⟩
        left_inv := fun i ↦ Fin.ext <| by
          have hp_pos : 0 < p := (Fact.out : p.Prime).pos
          dsimp only
          rw [Nat.mod_add_mod, show i.1 + 1 + (p - 1) = i.1 + p by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt i.2]
        right_inv := fun i ↦ Fin.ext <| by
          have hp_pos : 0 < p := (Fact.out : p.Prime).pos
          dsimp only
          rw [Nat.mod_add_mod, show i.1 + (p - 1) + 1 = i.1 + p by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt i.2] }
    refine Fintype.prod_equiv eShift _ _ fun i ↦ ?_
    rw [← polyAct_mul, ← pow_succ']
    by_cases hlast : i.1 + 1 < p
    · have hmod : (eShift i).1 = i.1 + 1 := Nat.mod_eq_of_lt hlast
      rw [hmod]
    · have heq : i.1 + 1 = p := by omega
      have hmod : (eShift i).1 = 0 := by simp [eShift, heq]
      rw [heq, hmod, pow_zero, hup]
  have hN_coeff : N.1.coeff (Finsupp.single eLast p) = 1 := by
    rw [← heval_hom N]
    change MvPolynomial.aeval pt (∏ i : Fin p, polyAct K (u ^ i.1) (MvPolynomial.X eLast)) = 1
    rw [map_prod]
    refine Finset.prod_eq_one fun i _ ↦ ?_
    have hev_pow : ∀ k : ℕ,
        MvPolynomial.aeval pt (polyAct K (u ^ k) (MvPolynomial.X eLast)) = 1 := by
      intro k
      induction k with
      | zero => rw [pow_zero, polyAct_one, MvPolynomial.aeval_X]; simp [pt]
      | succ k ih => rw [pow_succ', polyAct_mul, heval_polyAct, ih]
    exact hev_pow i.1
  have hcompl : IsCompl (Submodule.span K {N}) F' := by
    constructor
    · rw [Submodule.disjoint_def]
      intro x hx1 hx2
      rcases Submodule.mem_span_singleton.mp hx1 with ⟨r, rfl⟩
      rw [hmem_F'_iff, Submodule.coe_smul, map_smul, heval_hom N, hN_coeff, smul_eq_mul,
        mul_one] at hx2
      rw [hx2, zero_smul]
    · rw [codisjoint_iff, eq_top_iff]
      intro f _
      set r : K := MvPolynomial.aeval pt f.1
      have h1 : r • N ∈ Submodule.span K {N} :=
        Submodule.smul_mem _ r (Submodule.subset_span (Set.mem_singleton N))
      have h2 : f - r • N ∈ F' := by
        rw [hmem_F'_iff, Submodule.coe_sub, Submodule.coe_smul, map_sub, map_smul,
          heval_hom N, hN_coeff, smul_eq_mul, mul_one, sub_self]
      rw [show f = r • N + (f - r • N) by abel]
      exact Submodule.add_mem_sup h1 h2
  have hspan_inv : ∀ x ∈ Submodule.span K {N}, polyDegAct K u p x ∈ Submodule.span K {N} := by
    intro x hx
    rcases Submodule.mem_span_singleton.mp hx with ⟨r, rfl⟩
    rw [map_smul, hN_inv]
    exact Submodule.smul_mem _ r (Submodule.subset_span (Set.mem_singleton N))
  have hspan_eq_one : (polyDegAct K u p).restrict hspan_inv = 1 := by
    apply LinearMap.ext; rintro ⟨x, hx⟩
    rcases Submodule.mem_span_singleton.mp hx with ⟨r, rfl⟩
    apply Subtype.ext
    change polyDegAct K u p (r • N) = r • N
    rw [map_smul, hN_inv]
  have hN_ne : N ≠ 0 := fun h0 ↦ by
    have := hN_coeff; rw [h0] at this; simp at this
  have hspan_dim : finrank K (Submodule.span K {N}) = 1 :=
    finrank_span_singleton hN_ne
  let eSplit : (Submodule.span K {N} × F') ≃ₗ[K] PolyDeg K c p :=
    Submodule.prodEquivOfIsCompl (Submodule.span K {N}) F' hcompl
  have hu_unip : IsUnipotent u := isUnipotent_jordanBlock K c
  have hp_unip : IsUnipotent (polyDegAct K u p) := isUnipotent_polyDegAct K p hu_unip p
  have hsdim_eq : sdim p (polyDegAct K u p) =
      1 + sdim p ((polyDegAct K u p).restrict hF'_inv) := by
    have hconj := sdim_conj p
      (LinearMap.prodMap ((polyDegAct K u p).restrict hspan_inv)
        ((polyDegAct K u p).restrict hF'_inv))
      (polyDegAct K u p) eSplit fun ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ ↦ by
        change polyDegAct K u p a + polyDegAct K u p b = polyDegAct K u p (a + b)
        exact (map_add _ a b).symm
    rw [← hconj, sdim_prodMap p (isUnipotent_restrict hp_unip hspan_inv)
      (isUnipotent_restrict hp_unip hF'_inv), hspan_eq_one, sdim_one, hspan_dim, Nat.cast_one]
  exact ⟨hF'_inv, N, hN_inv, hN_coeff, hcompl, hsdim_eq⟩

private noncomputable def purePSubmodule (p d : ℕ) : Submodule K (PolyDeg K d p) :=
  Submodule.span K (Set.range fun j : Fin d ↦
    (⟨MvPolynomial.X j ^ p, (MvPolynomial.mem_homogeneousSubmodule _ _).mpr
      (by simpa using (MvPolynomial.isHomogeneous_X K j).pow p)⟩ : PolyDeg K d p))

private lemma degPStrand0_equiv_polyDeg (p : ℕ) [Fact p.Prime] [CharP K p] (d : ℕ)
    (u : Module.End K (Fin d → K)) :
    have hp0 : 0 < p := (Fact.out : p.Prime).pos
    ∃ e : DegPStrand K p d 0 ≃ₗ[K] PolyDeg K d p,
      (∀ x, e (strandAct K u 0 x) = polyDegAct K u p (e x)) ∧
      (LinearMap.ker (strandDiff K p d 0 hp0)).map e.toLinearMap = purePSubmodule K p d := by
  intro hp0
  let S0 : Set.powersetCard (Fin d) 0 := ⟨∅, Finset.card_empty⟩
  have huniq : ∀ S : Set.powersetCard (Fin d) 0, S = S0 := fun S ↦
    Subtype.ext (Finset.card_eq_zero.mp (powersetCard_card S))
  let eExt0 : (⋀[K]^0 (Fin d → K)) ≃ₗ[K] K :=
    ((Pi.basisFun K (Fin d)).exteriorPower 0).equivFun.trans
      { toFun := fun f ↦ f S0
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        invFun := fun r _ ↦ r
        left_inv := fun f ↦ funext fun S ↦ by rw [huniq S]
        right_inv := fun _ ↦ rfl }
  have hext0_id : extMap 0 u = LinearMap.id := by
    apply exteriorPower.linearMap_ext; apply AlternatingMap.ext; intro v
    simp only [extMap, LinearMap.compAlternatingMap_apply, LinearMap.id_apply,
      exteriorPower.map_apply_ιMulti]
    congr 1; funext i; exact i.elim0
  let e : DegPStrand K p d 0 ≃ₗ[K] PolyDeg K d p :=
    (TensorProduct.congr (LinearEquiv.refl K (PolyDeg K d p)) eExt0).trans
      (TensorProduct.rid K (PolyDeg K d p))
  have he_equiv : ∀ x, e (strandAct K u 0 x) = polyDegAct K u p (e x) := fun x ↦ by
    refine TensorProduct.inductionOn x (fun f ω ↦ ?_) (fun x y hx hy ↦ by
      rw [map_add, map_add, map_add, map_add, hx, hy])
    change e (polyDegAct K u p f ⊗ₜ[K] extMap 0 u ω) = _
    rw [hext0_id, LinearMap.id_apply]
    simp [e, TensorProduct.congr_tmul, map_smul]
  have hpure_le : purePSubmodule K p d ≤
      (LinearMap.ker (strandDiff K p d 0 hp0)).map e.toLinearMap := by
    rw [purePSubmodule, Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    let xp : PolyDeg K d p :=
      ⟨MvPolynomial.X j ^ p, (MvPolynomial.mem_homogeneousSubmodule _ _).mpr
        (by simpa using (MvPolynomial.isHomogeneous_X K j).pow p)⟩
    refine ⟨xp ⊗ₜ[K] eExt0.symm 1, ?_, ?_⟩
    · change xp ⊗ₜ[K] eExt0.symm 1 ∈ LinearMap.ker (strandDiff K p d 0 hp0)
      rw [LinearMap.mem_ker, strandDiff, LinearMap.coe_sum, Finset.sum_apply]
      refine Finset.sum_eq_zero fun l _ ↦ ?_
      simp only [TensorProduct.map_tmul]
      have hpd0 : strandPderiv K p d 0 l xp = 0 := Subtype.ext <| by
        change MvPolynomial.pderiv l (MvPolynomial.X j ^ p) = 0
        rw [Derivation.leibniz_pow, ← Nat.cast_smul_eq_nsmul K, CharP.cast_eq_zero K p, zero_smul]
      rw [hpd0, TensorProduct.zero_tmul]
    · simp [e, TensorProduct.congr_tmul, xp]
  have hpure_finrank : finrank K (purePSubmodule K p d) = d := by
    let v : Fin d → PolyDeg K d p := fun j ↦
      ⟨MvPolynomial.X j ^ p, (MvPolynomial.mem_homogeneousSubmodule _ _).mpr
        (by simpa using (MvPolynomial.isHomogeneous_X K j).pow p)⟩
    have hli : LinearIndependent K v := by
      rw [Fintype.linearIndependent_iff]
      intro c hc j
      have hcoeff := congrArg (fun f : PolyDeg K d p ↦ f.1.coeff (Finsupp.single j p)) hc
      rw [AddSubmonoidClass.coe_finsetSum, ZeroMemClass.coe_zero, MvPolynomial.coeff_sum] at hcoeff
      have h0 : (0 : MvPolynomial (Fin d) K).coeff (Finsupp.single j p) = 0 := rfl
      rw [h0] at hcoeff
      rw [Finset.sum_eq_single j] at hcoeff
      · simp only [SetLike.val_smul, MvPolynomial.coeff_smul, smul_eq_mul, v,
          MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial, ↓reduceIte, mul_one]
          at hcoeff
        exact hcoeff
      · intro l _ hlj
        have hne : Finsupp.single l p ≠ Finsupp.single j p := fun h ↦ by
          have := congrArg (fun m : Fin d →₀ ℕ ↦ m l) h
          rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne hlj] at this
          exact (Nat.ne_of_gt hp0) this
        simp [v, MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial, hne]
      · intro h; exact (h (Finset.mem_univ j)).elim
    rw [purePSubmodule, finrank_span_eq_card hli, Fintype.card_fin]
  have hker_finrank :
      finrank K ((LinearMap.ker (strandDiff K p d 0 hp0)).map e.toLinearMap) = d := by
    rw [← (e.submoduleMap _).finrank_eq]
    exact (degPStrand_koszul_and_cartier K p d u).2.2.2.2.2.1
  exact ⟨e, he_equiv, (Submodule.eq_of_le_of_finrank_eq hpure_le
    (hpure_finrank.trans hker_finrank.symm)).symm⟩

private lemma mvPoly_isHomogeneous_rename {σ τ : Type*} (f : σ → τ) {n : ℕ}
    {q : MvPolynomial σ K} (hq : q.IsHomogeneous n) :
    (MvPolynomial.rename f q).IsHomogeneous n := by
  rw [← MvPolynomial.mem_homogeneousSubmodule, q.as_sum, map_sum]
  refine Submodule.sum_mem _ fun s hs ↦ ?_
  rw [MvPolynomial.rename_monomial, MvPolynomial.mem_homogeneousSubmodule]
  refine MvPolynomial.isHomogeneous_monomial (d := Finsupp.mapDomain f s) (r := q.coeff s) ?_
  have hdeg : Finsupp.degree s = n := by
    have h := hq (Finsupp.mem_support_iff.mp hs)
    simp only [Finsupp.weight_apply, Finsupp.sum, Pi.one_apply, smul_eq_mul, mul_one] at h
    exact h
  simpa using hdeg

private lemma mapDomain_inj_apply {α β : Type*} (g : α → β) (hg : Function.Injective g)
    (f : α →₀ ℕ) (i : α) : Finsupp.mapDomain g f (g i) = f i := by
  rw [Finsupp.mapDomain, Finsupp.sum_apply, Finsupp.sum_eq_single i]
  · exact Finsupp.single_eq_same
  · intro a _ hai; exact Finsupp.single_eq_of_ne (fun h ↦ hai (hg h.symm))
  · intro _; simp

private lemma mapDomain_castAdd_apply (d₁ d₂ : ℕ) (f : Fin d₁ →₀ ℕ) (i : Fin d₁) :
    Finsupp.mapDomain (Fin.castAdd d₂) f (Fin.castAdd d₂ i) = f i :=
  mapDomain_inj_apply (Fin.castAdd d₂)
    (fun a b h ↦ Fin.ext (by simpa using congrArg Fin.val h)) f i

private lemma mapDomain_natAdd_apply (d₁ d₂ : ℕ) (f : Fin d₂ →₀ ℕ) (j : Fin d₂) :
    Finsupp.mapDomain (Fin.natAdd d₁) f (Fin.natAdd d₁ j) = f j :=
  mapDomain_inj_apply (Fin.natAdd d₁)
    (fun a b h ↦ Fin.ext (by simpa using congrArg Fin.val h)) f j

private noncomputable def polyDegIn1 (K : Type*) [Field K] (d₁ d₂ n : ℕ) :
    PolyDeg K d₁ n →ₗ[K] PolyDeg K (d₁ + d₂) n :=
  { toFun := fun f ↦ ⟨MvPolynomial.rename (Fin.castAdd d₂) f.1,
      (MvPolynomial.mem_homogeneousSubmodule _ _).mpr
        (mvPoly_isHomogeneous_rename K (Fin.castAdd d₂)
          ((MvPolynomial.mem_homogeneousSubmodule _ _).mp f.2))⟩
    map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _)
    map_smul' := fun _ _ ↦ Subtype.ext (map_smul _ _ _) }

private noncomputable def polyDegIn2 (K : Type*) [Field K] (d₁ d₂ n : ℕ) :
    PolyDeg K d₂ n →ₗ[K] PolyDeg K (d₁ + d₂) n :=
  { toFun := fun g ↦ ⟨MvPolynomial.rename (Fin.natAdd d₁) g.1,
      (MvPolynomial.mem_homogeneousSubmodule _ _).mpr
        (mvPoly_isHomogeneous_rename K (Fin.natAdd d₁)
          ((MvPolynomial.mem_homogeneousSubmodule _ _).mp g.2))⟩
    map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _)
    map_smul' := fun _ _ ↦ Subtype.ext (map_smul _ _ _) }

private noncomputable def polyDegMulMid (K : Type*) [Field K] (p d₁ d₂ : ℕ) (i : Fin (p - 1)) :
    (PolyDeg K d₁ (i.1 + 1) ⊗[K] PolyDeg K d₂ (p - (i.1 + 1))) →ₗ[K] PolyDeg K (d₁ + d₂) p :=
  TensorProduct.lift
    { toFun := fun f ↦
        { toFun := fun g ↦
            ⟨MvPolynomial.rename (Fin.castAdd d₂) f.1 * MvPolynomial.rename (Fin.natAdd d₁) g.1,
              (MvPolynomial.mem_homogeneousSubmodule _ _).mpr <| by
                have h1 := mvPoly_isHomogeneous_rename K (Fin.castAdd d₂)
                  ((MvPolynomial.mem_homogeneousSubmodule _ _).mp f.2)
                have h2 := mvPoly_isHomogeneous_rename K (Fin.natAdd d₁)
                  ((MvPolynomial.mem_homogeneousSubmodule _ _).mp g.2)
                have h := h1.mul h2
                rwa [Nat.add_sub_of_le (by omega : i.1 + 1 ≤ p)] at h⟩
          map_add' := fun _ _ ↦ Subtype.ext (by simp [mul_add])
          map_smul' := fun _ _ ↦ Subtype.ext (by simp) }
      map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ Subtype.ext (by simp [add_mul])
      map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ Subtype.ext (by simp) }

private noncomputable def polyDegSplitInv (K : Type*) [Field K] (p d₁ d₂ : ℕ) :
    ((PolyDeg K d₁ p × PolyDeg K d₂ p) ×
      (∀ i : Fin (p - 1), PolyDeg K d₁ (i.1 + 1) ⊗[K] PolyDeg K d₂ (p - (i.1 + 1)))) →ₗ[K]
      PolyDeg K (d₁ + d₂) p :=
  { toFun := fun z ↦
      polyDegIn1 K d₁ d₂ p z.1.1 + polyDegIn2 K d₁ d₂ p z.1.2 +
        ∑ i : Fin (p - 1), polyDegMulMid K p d₁ d₂ i (z.2 i)
    map_add' := fun x y ↦ by
      simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, map_add, Finset.sum_add_distrib]
      abel
    map_smul' := fun r x ↦ by
      simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, map_smul, RingHom.id_apply,
        smul_add, Finset.smul_sum] }

private noncomputable def polyDegSplitFwd (K : Type*) [Field K] (p d₁ d₂ : ℕ) :
    PolyDeg K (d₁ + d₂) p →ₗ[K]
      ((PolyDeg K d₁ p × PolyDeg K d₂ p) ×
        (∀ i : Fin (p - 1), PolyDeg K d₁ (i.1 + 1) ⊗[K] PolyDeg K d₂ (p - (i.1 + 1)))) :=
  (polyDegBasis K (d₁ + d₂) p).constr K fun α ↦
    let k₁ : ℕ := ∑ i : Fin d₁, (α.1 (Fin.castAdd d₂ i)).1
    let k₂ : ℕ := ∑ j : Fin d₂, (α.1 (Fin.natAdd d₁ j)).1
    have hksum : k₁ + k₂ = p := by
      have h := α.2; rw [Fin.sum_univ_add] at h; exact h
    have hle₁ : ∀ i : Fin d₁, (α.1 (Fin.castAdd d₂ i)).1 ≤ k₁ := fun i ↦
      Finset.single_le_sum (f := fun i : Fin d₁ ↦ (α.1 (Fin.castAdd d₂ i)).1)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
    have hle₂ : ∀ j : Fin d₂, (α.1 (Fin.natAdd d₁ j)).1 ≤ k₂ := fun j ↦
      Finset.single_le_sum (f := fun j : Fin d₂ ↦ (α.1 (Fin.natAdd d₁ j)).1)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
    if hk1_p : k₁ = p then
      ((polyDegBasis K d₁ p ⟨fun i ↦ ⟨(α.1 (Fin.castAdd d₂ i)).1, by have := hle₁ i; omega⟩,
        hk1_p⟩, 0), 0)
    else if hk1_0 : k₁ = 0 then
      ((0, polyDegBasis K d₂ p ⟨fun j ↦ ⟨(α.1 (Fin.natAdd d₁ j)).1, by have := hle₂ j; omega⟩,
        by change k₂ = p; omega⟩), 0)
    else
      ((0, 0), Pi.single (⟨k₁ - 1, by omega⟩ : Fin (p - 1))
        (polyDegBasis K d₁ (k₁ - 1 + 1)
            ⟨fun i ↦ ⟨(α.1 (Fin.castAdd d₂ i)).1, by have := hle₁ i; omega⟩,
              by change k₁ = k₁ - 1 + 1; omega⟩ ⊗ₜ[K]
          polyDegBasis K d₂ (p - (k₁ - 1 + 1))
            ⟨fun j ↦ ⟨(α.1 (Fin.natAdd d₁ j)).1, by have := hle₂ j; omega⟩,
              by change k₂ = p - (k₁ - 1 + 1); omega⟩))

private lemma polyDegSplit_ren_mul (d₁ d₂ n₁ n₂ : ℕ)
    (α₁ : {α : Fin d₁ → Fin (n₁ + 1) // ∑ i : Fin d₁, (α i).1 = n₁})
    (α₂ : {α : Fin d₂ → Fin (n₂ + 1) // ∑ j : Fin d₂, (α j).1 = n₂}) :
    MvPolynomial.rename (Fin.castAdd d₂) (polyDegBasis K d₁ n₁ α₁).1 *
      MvPolynomial.rename (Fin.natAdd d₁) (polyDegBasis K d₂ n₂ α₂).1 =
    MvPolynomial.monomial
      (Finsupp.equivFunOnFinite.symm fun t : Fin (d₁ + d₂) ↦
        Fin.addCases (fun i ↦ (α₁.1 i).1) (fun j ↦ (α₂.1 j).1) t) (1 : K) := by
  rw [polyDegBasis_val, polyDegBasis_val, MvPolynomial.rename_monomial,
    MvPolynomial.rename_monomial, MvPolynomial.monomial_mul_monomial, one_mul]
  have hexp :
      (Finsupp.mapDomain (Fin.castAdd d₂)
          (Finsupp.equivFunOnFinite.symm fun i : Fin d₁ ↦ (α₁.1 i).1)) +
      (Finsupp.mapDomain (Fin.natAdd d₁)
          (Finsupp.equivFunOnFinite.symm fun j : Fin d₂ ↦ (α₂.1 j).1)) =
      Finsupp.equivFunOnFinite.symm fun t : Fin (d₁ + d₂) ↦
        Fin.addCases (fun i ↦ (α₁.1 i).1) (fun j ↦ (α₂.1 j).1) t := by
    ext t
    refine Fin.addCases ?_ ?_ t
    · intro i
      have hnot2 : Fin.castAdd d₂ i ∉ Set.range (Fin.natAdd d₁) := by
        rintro ⟨j, hj⟩; have := congrArg Fin.val hj; simp at this; omega
      rw [Finsupp.coe_add, Pi.add_apply,
        mapDomain_castAdd_apply d₁ d₂,
        Finsupp.mapDomain_of_notMem_range _ _ hnot2, add_zero,
        Finsupp.equivFunOnFinite_symm_apply_apply, Finsupp.equivFunOnFinite_symm_apply_apply,
        Fin.addCases_left]
    · intro j
      have hnot1 : Fin.natAdd d₁ j ∉ Set.range (Fin.castAdd d₂) := by
        rintro ⟨i, hi⟩; have := congrArg Fin.val hi; simp at this; omega
      rw [Finsupp.coe_add, Pi.add_apply,
        Finsupp.mapDomain_of_notMem_range _ _ hnot1,
        mapDomain_natAdd_apply d₁ d₂, zero_add,
        Finsupp.equivFunOnFinite_symm_apply_apply, Finsupp.equivFunOnFinite_symm_apply_apply,
        Fin.addCases_right]
  rw [hexp]

private lemma polyDegIn1_val (d₁ d₂ n : ℕ) (f : PolyDeg K d₁ n) :
    (polyDegIn1 K d₁ d₂ n f).1 = MvPolynomial.rename (Fin.castAdd d₂) f.1 := rfl

private lemma polyDegIn2_val (d₁ d₂ n : ℕ) (g : PolyDeg K d₂ n) :
    (polyDegIn2 K d₁ d₂ n g).1 = MvPolynomial.rename (Fin.natAdd d₁) g.1 := rfl

private lemma polyDegSplitInv_apply (p d₁ d₂ : ℕ)
    (z : (PolyDeg K d₁ p × PolyDeg K d₂ p) ×
      (∀ i : Fin (p - 1), PolyDeg K d₁ (i.1 + 1) ⊗[K] PolyDeg K d₂ (p - (i.1 + 1)))) :
    polyDegSplitInv K p d₁ d₂ z =
      polyDegIn1 K d₁ d₂ p z.1.1 + polyDegIn2 K d₁ d₂ p z.1.2 +
        ∑ i : Fin (p - 1), polyDegMulMid K p d₁ d₂ i (z.2 i) := rfl

private lemma polyDegSplit_inv_comp_fwd (p d₁ d₂ : ℕ) :
    (polyDegSplitInv K p d₁ d₂).comp (polyDegSplitFwd K p d₁ d₂) = LinearMap.id := by
  apply (polyDegBasis K (d₁ + d₂) p).ext; intro α
  simp only [LinearMap.comp_apply, LinearMap.id_apply, polyDegSplitFwd, Basis.constr_basis]
  set k₁ : ℕ := ∑ i : Fin d₁, (α.1 (Fin.castAdd d₂ i)).1
  set k₂ : ℕ := ∑ j : Fin d₂, (α.1 (Fin.natAdd d₁ j)).1
  have hksum : k₁ + k₂ = p := by have h := α.2; rw [Fin.sum_univ_add] at h; exact h
  split_ifs with hk1_p hk1_0
  · apply Subtype.ext
    rw [polyDegSplitInv_apply]
    simp only [Pi.zero_apply, map_zero, Finset.sum_const_zero, add_zero]
    rw [polyDegIn1_val, polyDegBasis_val, polyDegBasis_val, MvPolynomial.rename_monomial]
    have hk2_0 : ∀ j : Fin d₂, (α.1 (Fin.natAdd d₁ j)).1 = 0 := fun j ↦ by
      have hle := Finset.single_le_sum (f := fun j : Fin d₂ ↦ (α.1 (Fin.natAdd d₁ j)).1)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
      omega
    have hexp : Finsupp.mapDomain (Fin.castAdd d₂)
          (Finsupp.equivFunOnFinite.symm fun i : Fin d₁ ↦ (α.1 (Fin.castAdd d₂ i)).1) =
        Finsupp.equivFunOnFinite.symm fun t : Fin (d₁ + d₂) ↦ (α.1 t).1 := by
      ext t; refine Fin.addCases ?_ ?_ t
      · intro i
        rw [mapDomain_castAdd_apply d₁ d₂,
          Finsupp.equivFunOnFinite_symm_apply_apply, Finsupp.equivFunOnFinite_symm_apply_apply]
      · intro j
        have hnot1 : Fin.natAdd d₁ j ∉ Set.range (Fin.castAdd d₂) := by
          rintro ⟨i, hi⟩; have := congrArg Fin.val hi; simp at this; omega
        rw [Finsupp.mapDomain_of_notMem_range _ _ hnot1,
          Finsupp.equivFunOnFinite_symm_apply_apply]
        exact (hk2_0 j).symm
    rw [hexp]
  · apply Subtype.ext
    rw [polyDegSplitInv_apply]
    simp only [Pi.zero_apply, map_zero, Finset.sum_const_zero, zero_add, add_zero]
    rw [polyDegIn2_val, polyDegBasis_val, polyDegBasis_val, MvPolynomial.rename_monomial]
    have hk1_all : ∀ i : Fin d₁, (α.1 (Fin.castAdd d₂ i)).1 = 0 := fun i ↦ by
      have hle := Finset.single_le_sum (f := fun i : Fin d₁ ↦ (α.1 (Fin.castAdd d₂ i)).1)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
      omega
    have hexp : Finsupp.mapDomain (Fin.natAdd d₁)
          (Finsupp.equivFunOnFinite.symm fun j : Fin d₂ ↦ (α.1 (Fin.natAdd d₁ j)).1) =
        Finsupp.equivFunOnFinite.symm fun t : Fin (d₁ + d₂) ↦ (α.1 t).1 := by
      ext t; refine Fin.addCases ?_ ?_ t
      · intro i
        have hnot2 : Fin.castAdd d₂ i ∉ Set.range (Fin.natAdd d₁) := by
          rintro ⟨j, hj⟩; have := congrArg Fin.val hj; simp at this; omega
        rw [Finsupp.mapDomain_of_notMem_range _ _ hnot2,
          Finsupp.equivFunOnFinite_symm_apply_apply]
        exact (hk1_all i).symm
      · intro j
        rw [mapDomain_natAdd_apply d₁ d₂,
          Finsupp.equivFunOnFinite_symm_apply_apply, Finsupp.equivFunOnFinite_symm_apply_apply]
    rw [hexp]
  · apply Subtype.ext
    rw [polyDegSplitInv_apply]
    rw [map_zero, map_zero, zero_add, zero_add]
    rw [Finset.sum_eq_single (⟨k₁ - 1, by omega⟩ : Fin (p - 1))]
    · dsimp only
      rw [Pi.single_eq_same]
      change MvPolynomial.rename (Fin.castAdd d₂) (polyDegBasis K d₁ (k₁ - 1 + 1) _).1 *
          MvPolynomial.rename (Fin.natAdd d₁) (polyDegBasis K d₂ (p - (k₁ - 1 + 1)) _).1 =
        (polyDegBasis K (d₁ + d₂) p α).1
      rw [polyDegSplit_ren_mul (K := K) d₁ d₂, polyDegBasis_val]
      have hexp :
          (Finsupp.equivFunOnFinite.symm fun t : Fin (d₁ + d₂) ↦
            Fin.addCases (fun i ↦ (α.1 (Fin.castAdd d₂ i)).1)
              (fun j ↦ (α.1 (Fin.natAdd d₁ j)).1) t) =
          Finsupp.equivFunOnFinite.symm fun t : Fin (d₁ + d₂) ↦ (α.1 t).1 := by
        ext t; refine Fin.addCases ?_ ?_ t <;> intro l <;>
          simp [Finsupp.equivFunOnFinite_symm_apply_apply]
      rw [hexp]
    · intro i _ hne
      dsimp only
      rw [Pi.single_eq_of_ne hne, map_zero]
    · intro h; exact (h (Finset.mem_univ _)).elim

private lemma polyDegSplit_fwd_comp_inv (p : ℕ) [Fact p.Prime] (d₁ d₂ : ℕ) :
    (polyDegSplitFwd K p d₁ d₂).comp (polyDegSplitInv K p d₁ d₂) = LinearMap.id := by
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  have h1 : ∀ f : PolyDeg K d₁ p,
      polyDegSplitFwd K p d₁ d₂ (polyDegIn1 K d₁ d₂ p f) = ((f, 0), 0) := by
    have hlin : (polyDegSplitFwd K p d₁ d₂).comp (polyDegIn1 K d₁ d₂ p) =
        (LinearMap.inl K (PolyDeg K d₁ p × PolyDeg K d₂ p) _).comp
          (LinearMap.inl K (PolyDeg K d₁ p) (PolyDeg K d₂ p)) := by
      apply (polyDegBasis K d₁ p).ext; intro α₁
      simp only [LinearMap.comp_apply, LinearMap.inl_apply]
      let α : {α : Fin (d₁ + d₂) → Fin (p + 1) // ∑ t : Fin (d₁ + d₂), (α t).1 = p} :=
        ⟨fun t ↦ Fin.addCases (motive := fun _ ↦ Fin (p + 1))
            (fun i ↦ α₁.1 i) (fun _ ↦ ⟨0, by omega⟩) t, by
          rw [Fin.sum_univ_add]; simp [α₁.2]⟩
      have hin : polyDegIn1 K d₁ d₂ p (polyDegBasis K d₁ p α₁) = polyDegBasis K (d₁ + d₂) p α := by
        apply Subtype.ext
        change MvPolynomial.rename (Fin.castAdd d₂) (polyDegBasis K d₁ p α₁).1 = _
        rw [polyDegBasis_val, polyDegBasis_val, MvPolynomial.rename_monomial]
        have hexp : Finsupp.mapDomain (Fin.castAdd d₂)
              (Finsupp.equivFunOnFinite.symm fun i : Fin d₁ ↦ (α₁.1 i).1) =
            Finsupp.equivFunOnFinite.symm fun t : Fin (d₁ + d₂) ↦ (α.1 t).1 := by
          ext t; refine Fin.addCases ?_ ?_ t
          · intro i
            rw [mapDomain_castAdd_apply d₁ d₂,
              Finsupp.equivFunOnFinite_symm_apply_apply,
              Finsupp.equivFunOnFinite_symm_apply_apply]
            simp [α]
          · intro j
            have hnot1 : Fin.natAdd d₁ j ∉ Set.range (Fin.castAdd d₂) := by
              rintro ⟨i, hi⟩; have := congrArg Fin.val hi; simp at this; omega
            rw [Finsupp.mapDomain_of_notMem_range _ _ hnot1,
              Finsupp.equivFunOnFinite_symm_apply_apply]
            simp [α]
        rw [hexp]
      rw [hin]; simp only [polyDegSplitFwd, Basis.constr_basis]
      have hk1 : ∑ i : Fin d₁, (α.1 (Fin.castAdd d₂ i)).1 = p := by simp [α, α₁.2]
      simp only [hk1, ↓reduceDIte]
      refine Prod.ext (Prod.ext ?_ rfl) rfl
      dsimp only
      congr 1; apply Subtype.ext; funext i; apply Fin.ext; simp [α]
    exact fun f ↦ LinearMap.congr_fun hlin f
  have h2 : ∀ g : PolyDeg K d₂ p,
      polyDegSplitFwd K p d₁ d₂ (polyDegIn2 K d₁ d₂ p g) = ((0, g), 0) := by
    have hlin : (polyDegSplitFwd K p d₁ d₂).comp (polyDegIn2 K d₁ d₂ p) =
        (LinearMap.inl K (PolyDeg K d₁ p × PolyDeg K d₂ p) _).comp
          (LinearMap.inr K (PolyDeg K d₁ p) (PolyDeg K d₂ p)) := by
      apply (polyDegBasis K d₂ p).ext; intro α₂
      simp only [LinearMap.comp_apply, LinearMap.inl_apply, LinearMap.inr_apply]
      let α : {α : Fin (d₁ + d₂) → Fin (p + 1) // ∑ t : Fin (d₁ + d₂), (α t).1 = p} :=
        ⟨fun t ↦ Fin.addCases (motive := fun _ ↦ Fin (p + 1))
            (fun _ ↦ ⟨0, by omega⟩) (fun j ↦ α₂.1 j) t, by
          rw [Fin.sum_univ_add]; simp [α₂.2]⟩
      have hin : polyDegIn2 K d₁ d₂ p (polyDegBasis K d₂ p α₂) = polyDegBasis K (d₁ + d₂) p α := by
        apply Subtype.ext
        change MvPolynomial.rename (Fin.natAdd d₁) (polyDegBasis K d₂ p α₂).1 = _
        rw [polyDegBasis_val, polyDegBasis_val, MvPolynomial.rename_monomial]
        have hexp : Finsupp.mapDomain (Fin.natAdd d₁)
              (Finsupp.equivFunOnFinite.symm fun j : Fin d₂ ↦ (α₂.1 j).1) =
            Finsupp.equivFunOnFinite.symm fun t : Fin (d₁ + d₂) ↦ (α.1 t).1 := by
          ext t; refine Fin.addCases ?_ ?_ t
          · intro i
            have hnot2 : Fin.castAdd d₂ i ∉ Set.range (Fin.natAdd d₁) := by
              rintro ⟨j, hj⟩; have := congrArg Fin.val hj; simp at this; omega
            rw [Finsupp.mapDomain_of_notMem_range _ _ hnot2,
              Finsupp.equivFunOnFinite_symm_apply_apply]
            simp [α]
          · intro j
            rw [mapDomain_natAdd_apply d₁ d₂,
              Finsupp.equivFunOnFinite_symm_apply_apply,
              Finsupp.equivFunOnFinite_symm_apply_apply]
            simp [α]
        rw [hexp]
      rw [hin]; simp only [polyDegSplitFwd, Basis.constr_basis]
      have hk1 : ∑ i : Fin d₁, (α.1 (Fin.castAdd d₂ i)).1 = 0 := by simp [α]
      have hne : (0 : ℕ) ≠ p := Nat.ne_of_lt hp_pos
      simp only [hk1, hne, ↓reduceDIte]
      refine Prod.ext (Prod.ext rfl ?_) rfl
      dsimp only
      congr 1; apply Subtype.ext; funext j; apply Fin.ext; simp [α]
    exact fun g ↦ LinearMap.congr_fun hlin g
  have h3 : ∀ (i : Fin (p - 1))
      (z : PolyDeg K d₁ (i.1 + 1) ⊗[K] PolyDeg K d₂ (p - (i.1 + 1))),
      polyDegSplitFwd K p d₁ d₂ (polyDegMulMid K p d₁ d₂ i z) = ((0, 0), Pi.single i z) := by
    intro i
    have hlin : (polyDegSplitFwd K p d₁ d₂).comp (polyDegMulMid K p d₁ d₂ i) =
        (LinearMap.inr K (PolyDeg K d₁ p × PolyDeg K d₂ p) _).comp
          (LinearMap.single K
            (fun j : Fin (p - 1) ↦
              PolyDeg K d₁ (j.1 + 1) ⊗[K] PolyDeg K d₂ (p - (j.1 + 1))) i) := by
      apply ((polyDegBasis K d₁ (i.1 + 1)).tensorProduct
        (polyDegBasis K d₂ (p - (i.1 + 1)))).ext
      rintro ⟨α₁, α₂⟩
      simp only [LinearMap.comp_apply, Basis.tensorProduct_apply, LinearMap.inr_apply,
        LinearMap.single_apply]
      let α : {α : Fin (d₁ + d₂) → Fin (p + 1) // ∑ t : Fin (d₁ + d₂), (α t).1 = p} :=
        ⟨fun t ↦ Fin.addCases (motive := fun _ ↦ Fin (p + 1))
            (fun a ↦ ⟨(α₁.1 a).1, by have := (α₁.1 a).2; omega⟩)
            (fun b ↦ ⟨(α₂.1 b).1, by have := (α₂.1 b).2; omega⟩) t, by
          rw [Fin.sum_univ_add]
          have h1s : (∑ a : Fin d₁, (Fin.addCases (motive := fun _ ↦ Fin (p + 1))
              (fun a ↦ ⟨(α₁.1 a).1, by have := (α₁.1 a).2; omega⟩)
              (fun b ↦ ⟨(α₂.1 b).1, by have := (α₂.1 b).2; omega⟩)
              (Fin.castAdd d₂ a)).1) = i.1 + 1 := by simp [α₁.2]
          have h2s : (∑ b : Fin d₂, (Fin.addCases (motive := fun _ ↦ Fin (p + 1))
              (fun a ↦ ⟨(α₁.1 a).1, by have := (α₁.1 a).2; omega⟩)
              (fun b ↦ ⟨(α₂.1 b).1, by have := (α₂.1 b).2; omega⟩)
              (Fin.natAdd d₁ b)).1) = p - (i.1 + 1) := by simp [α₂.2]
          rw [h1s, h2s]; omega⟩
      have hmul : polyDegMulMid K p d₁ d₂ i (polyDegBasis K d₁ (i.1 + 1) α₁ ⊗ₜ[K]
          polyDegBasis K d₂ (p - (i.1 + 1)) α₂) = polyDegBasis K (d₁ + d₂) p α := by
        apply Subtype.ext
        change MvPolynomial.rename (Fin.castAdd d₂) (polyDegBasis K d₁ (i.1 + 1) α₁).1 *
            MvPolynomial.rename (Fin.natAdd d₁) (polyDegBasis K d₂ (p - (i.1 + 1)) α₂).1 = _
        rw [polyDegSplit_ren_mul (K := K) d₁ d₂, polyDegBasis_val]
        have hexp :
            (Finsupp.equivFunOnFinite.symm fun t : Fin (d₁ + d₂) ↦
              Fin.addCases (fun a ↦ (α₁.1 a).1) (fun b ↦ (α₂.1 b).1) t) =
            Finsupp.equivFunOnFinite.symm fun t : Fin (d₁ + d₂) ↦ (α.1 t).1 := by
          ext t; refine Fin.addCases ?_ ?_ t <;> intro l <;>
            simp [α, Finsupp.equivFunOnFinite_symm_apply_apply]
        rw [hexp]
      rw [hmul]; simp only [polyDegSplitFwd, Basis.constr_basis]
      have hk1 : ∑ a : Fin d₁, (α.1 (Fin.castAdd d₂ a)).1 = i.1 + 1 := by simp [α, α₁.2]
      have hne_p : i.1 + 1 ≠ p := by omega
      have hne_0 : i.1 + 1 ≠ 0 := by omega
      simp only [hk1, hne_p, hne_0, ↓reduceDIte]
      refine Prod.ext rfl ?_
      dsimp only
      have hgen : ∀ (j : Fin (p - 1)) (hj : j = i)
          (β₁ : {β : Fin d₁ → Fin (j.1 + 1 + 1) // ∑ a, (β a).1 = j.1 + 1})
          (β₂ : {β : Fin d₂ → Fin (p - (j.1 + 1) + 1) // ∑ b, (β b).1 = p - (j.1 + 1)}),
          (∀ a, (β₁.1 a).1 = (α₁.1 a).1) → (∀ b, (β₂.1 b).1 = (α₂.1 b).1) →
          Pi.single (M := fun j : Fin (p - 1) ↦
              PolyDeg K d₁ (j.1 + 1) ⊗[K] PolyDeg K d₂ (p - (j.1 + 1))) j
            (polyDegBasis K d₁ (j.1 + 1) β₁ ⊗ₜ[K] polyDegBasis K d₂ (p - (j.1 + 1)) β₂) =
          Pi.single (M := fun j : Fin (p - 1) ↦
              PolyDeg K d₁ (j.1 + 1) ⊗[K] PolyDeg K d₂ (p - (j.1 + 1))) i
            (polyDegBasis K d₁ (i.1 + 1) α₁ ⊗ₜ[K]
              polyDegBasis K d₂ (p - (i.1 + 1)) α₂) := by
        rintro _ rfl β₁ β₂ hβ₁ hβ₂
        have h1eq : β₁ = α₁ := Subtype.ext (funext fun a ↦ Fin.ext (hβ₁ a))
        have h2eq : β₂ = α₂ := Subtype.ext (funext fun b ↦ Fin.ext (hβ₂ b))
        rw [h1eq, h2eq]
      exact hgen ⟨_, _⟩ (Fin.ext (by dsimp only; omega)) _ _
        (fun a ↦ by simp [α]) (fun b ↦ by simp [α])
    exact fun z ↦ LinearMap.congr_fun hlin z
  apply LinearMap.ext; rintro ⟨⟨f, g⟩, w⟩
  change polyDegSplitFwd K p d₁ d₂
      (polyDegIn1 K d₁ d₂ p f + polyDegIn2 K d₁ d₂ p g +
        ∑ i : Fin (p - 1), polyDegMulMid K p d₁ d₂ i (w i)) = ((f, g), w)
  simp only [map_add, map_sum, h1, h2, h3]
  apply Prod.ext
  · simp [Prod.fst_sum]
  · funext i
    simp only [Prod.snd_add, Prod.snd_sum, Pi.add_apply, Pi.zero_apply, zero_add, Finset.sum_apply]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [Pi.single_eq_of_ne (Ne.symm hji)]
    · intro h; exact (h (Finset.mem_univ i)).elim

private lemma polyDeg_directSum_split (p : ℕ) [Fact p.Prime] [CharP K p] (d₁ d₂ : ℕ)
    (u₁ : Module.End K (Fin d₁ → K)) (u₂ : Module.End K (Fin d₂ → K)) :
    let eSum : ((Fin d₁ → K) × (Fin d₂ → K)) ≃ₗ[K] (Fin (d₁ + d₂) → K) :=
      { toFun := fun v ↦ Fin.append v.1 v.2
        map_add' := fun v w ↦ by
          funext i; refine Fin.addCases ?_ ?_ i <;> intro j <;> simp
        map_smul' := fun r v ↦ by
          funext i; refine Fin.addCases ?_ ?_ i <;> intro j <;> simp
        invFun := fun v ↦ (fun i ↦ v (Fin.castAdd d₂ i), fun j ↦ v (Fin.natAdd d₁ j))
        left_inv := fun v ↦ by ext i <;> simp
        right_inv := fun v ↦ by funext i; refine Fin.addCases ?_ ?_ i <;> intro j <;> simp }
    let uSum : Module.End K (Fin (d₁ + d₂) → K) :=
      eSum.toLinearMap.comp ((LinearMap.prodMap u₁ u₂).comp eSum.symm.toLinearMap)
    ∃ e : PolyDeg K (d₁ + d₂) p ≃ₗ[K]
        (PolyDeg K d₁ p × PolyDeg K d₂ p) ×
          (∀ i : Fin (p - 1), PolyDeg K d₁ (i.1 + 1) ⊗[K] PolyDeg K d₂ (p - (i.1 + 1))),
      (∀ x, e (polyDegAct K uSum p x) =
        (LinearMap.prodMap
          (LinearMap.prodMap (polyDegAct K u₁ p) (polyDegAct K u₂ p))
          (LinearMap.piMap fun i : Fin (p - 1) ↦
            TensorProduct.map (polyDegAct K u₁ (i.1 + 1)) (polyDegAct K u₂ (p - (i.1 + 1)))))
          (e x)) ∧
      (purePSubmodule K p (d₁ + d₂)).map e.toLinearMap =
        ((purePSubmodule K p d₁).prod (purePSubmodule K p d₂)).prod ⊥ := by
  intro eSum uSum
  have hren1_act : ∀ f : MvPolynomial (Fin d₁) K,
      polyAct K uSum (MvPolynomial.rename (Fin.castAdd d₂) f) =
        MvPolynomial.rename (Fin.castAdd d₂) (polyAct K u₁ f) := by
    have hcomp : (polyAct K uSum).comp (MvPolynomial.rename (Fin.castAdd d₂)) =
        (MvPolynomial.rename (Fin.castAdd d₂)).comp (polyAct K u₁) := by
      apply MvPolynomial.algHom_ext; intro i
      simp only [AlgHom.comp_apply, MvPolynomial.rename_X, polyAct, MvPolynomial.aeval_X,
        map_sum, map_smul, Fin.sum_univ_add]
      have hsymm : eSum.symm (Pi.single (Fin.castAdd d₂ i) (1 : K) : Fin (d₁ + d₂) → K) =
          (Pi.single i (1 : K), 0) := by
        apply Prod.ext
        · funext a
          change (Pi.single (Fin.castAdd d₂ i) (1 : K) : Fin (d₁ + d₂) → K) (Fin.castAdd d₂ a) =
            (Pi.single i (1 : K) : Fin d₁ → K) a
          by_cases h : a = i
          · subst h; simp
          · have hne : Fin.castAdd d₂ a ≠ Fin.castAdd d₂ i :=
              fun hc ↦ h (Fin.ext (by simpa using congrArg Fin.val hc))
            rw [Pi.single_eq_of_ne hne, Pi.single_eq_of_ne h]
        · funext a
          change (Pi.single (Fin.castAdd d₂ i) (1 : K) : Fin (d₁ + d₂) → K) (Fin.natAdd d₁ a) = 0
          have hne : Fin.natAdd d₁ a ≠ Fin.castAdd d₂ i := by
            intro hc; have := congrArg Fin.val hc; simp at this; omega
          exact Pi.single_eq_of_ne (M := fun _ : Fin (d₁ + d₂) ↦ K) hne (1 : K)
      have huSum_eq : uSum (Pi.single (Fin.castAdd d₂ i) 1) =
          Fin.append (u₁ (Pi.single i 1)) 0 := by
        change eSum ((LinearMap.prodMap u₁ u₂) (eSum.symm (Pi.single (Fin.castAdd d₂ i) 1))) = _
        rw [hsymm, LinearMap.prodMap_apply, map_zero]; rfl
      have h1 : ∀ l : Fin d₁,
          uSum (Pi.single (Fin.castAdd d₂ i) 1) (Fin.castAdd d₂ l) = u₁ (Pi.single i 1) l := by
        intro l; rw [huSum_eq, Fin.append_left]
      have h2 : ∀ l : Fin d₂,
          uSum (Pi.single (Fin.castAdd d₂ i) 1) (Fin.natAdd d₁ l) = 0 := by
        intro l; rw [huSum_eq, Fin.append_right]; rfl
      simp_rw [h1, h2, zero_smul, Finset.sum_const_zero, add_zero]
    exact fun f ↦ AlgHom.congr_fun hcomp f
  have hren2_act : ∀ g : MvPolynomial (Fin d₂) K,
      polyAct K uSum (MvPolynomial.rename (Fin.natAdd d₁) g) =
        MvPolynomial.rename (Fin.natAdd d₁) (polyAct K u₂ g) := by
    have hcomp : (polyAct K uSum).comp (MvPolynomial.rename (Fin.natAdd d₁)) =
        (MvPolynomial.rename (Fin.natAdd d₁)).comp (polyAct K u₂) := by
      apply MvPolynomial.algHom_ext; intro j
      simp only [AlgHom.comp_apply, MvPolynomial.rename_X, polyAct, MvPolynomial.aeval_X,
        map_sum, map_smul, Fin.sum_univ_add]
      have hsymm : eSum.symm (Pi.single (Fin.natAdd d₁ j) (1 : K) : Fin (d₁ + d₂) → K) =
          (0, Pi.single j (1 : K)) := by
        apply Prod.ext
        · funext a
          change (Pi.single (Fin.natAdd d₁ j) (1 : K) : Fin (d₁ + d₂) → K) (Fin.castAdd d₂ a) = 0
          have hne : Fin.castAdd d₂ a ≠ Fin.natAdd d₁ j := by
            intro hc; have := congrArg Fin.val hc; simp at this; omega
          exact Pi.single_eq_of_ne (M := fun _ : Fin (d₁ + d₂) ↦ K) hne (1 : K)
        · funext a
          change (Pi.single (Fin.natAdd d₁ j) (1 : K) : Fin (d₁ + d₂) → K) (Fin.natAdd d₁ a) =
            (Pi.single j (1 : K) : Fin d₂ → K) a
          by_cases h : a = j
          · subst h; simp
          · have hne : Fin.natAdd d₁ a ≠ Fin.natAdd d₁ j :=
              fun hc ↦ h (Fin.ext (by simpa using congrArg Fin.val hc))
            rw [Pi.single_eq_of_ne hne, Pi.single_eq_of_ne h]
      have huSum_eq : uSum (Pi.single (Fin.natAdd d₁ j) 1) =
          Fin.append 0 (u₂ (Pi.single j 1)) := by
        change eSum ((LinearMap.prodMap u₁ u₂) (eSum.symm (Pi.single (Fin.natAdd d₁ j) 1))) = _
        rw [hsymm, LinearMap.prodMap_apply, map_zero]; rfl
      have h1 : ∀ l : Fin d₁,
          uSum (Pi.single (Fin.natAdd d₁ j) 1) (Fin.castAdd d₂ l) = 0 := by
        intro l; rw [huSum_eq, Fin.append_left]; rfl
      have h2 : ∀ l : Fin d₂,
          uSum (Pi.single (Fin.natAdd d₁ j) 1) (Fin.natAdd d₁ l) = u₂ (Pi.single j 1) l := by
        intro l; rw [huSum_eq, Fin.append_right]
      simp_rw [h1, h2, zero_smul, Finset.sum_const_zero, zero_add]
    exact fun g ↦ AlgHom.congr_fun hcomp g
  let e : PolyDeg K (d₁ + d₂) p ≃ₗ[K]
      (PolyDeg K d₁ p × PolyDeg K d₂ p) ×
        (∀ i : Fin (p - 1), PolyDeg K d₁ (i.1 + 1) ⊗[K] PolyDeg K d₂ (p - (i.1 + 1))) :=
    { toLinearMap := polyDegSplitFwd K p d₁ d₂
      invFun := polyDegSplitInv K p d₁ d₂
      left_inv := LinearMap.congr_fun (polyDegSplit_inv_comp_fwd (K := K) p d₁ d₂)
      right_inv := LinearMap.congr_fun (polyDegSplit_fwd_comp_inv (K := K) p d₁ d₂) }
  have hψ_equiv : ∀ z, polyDegAct K uSum p (polyDegSplitInv K p d₁ d₂ z) =
      polyDegSplitInv K p d₁ d₂ ((LinearMap.prodMap
          (LinearMap.prodMap (polyDegAct K u₁ p) (polyDegAct K u₂ p))
          (LinearMap.piMap fun i : Fin (p - 1) ↦
            TensorProduct.map (polyDegAct K u₁ (i.1 + 1))
              (polyDegAct K u₂ (p - (i.1 + 1))))) z) := by
    rintro ⟨⟨f, g⟩, w⟩
    apply Subtype.ext
    simp only [polyDegSplitInv, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.prodMap_apply,
      map_add, map_sum, Submodule.coe_add, AddSubmonoidClass.coe_finsetSum]
    change polyAct K uSum (polyDegIn1 K d₁ d₂ p f).1 + polyAct K uSum (polyDegIn2 K d₁ d₂ p g).1 +
        ∑ i : Fin (p - 1), polyAct K uSum (polyDegMulMid K p d₁ d₂ i (w i)).1 = _
    congr 1
    · congr 1
      · exact hren1_act f.1
      · exact hren2_act g.1
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      change polyAct K uSum (polyDegMulMid K p d₁ d₂ i (w i)).1 =
        (polyDegMulMid K p d₁ d₂ i
          (TensorProduct.map (polyDegAct K u₁ (i.1 + 1)) (polyDegAct K u₂ (p - (i.1 + 1)))
            (w i))).1
      refine TensorProduct.inductionOn (w i) (fun a b ↦ ?_) (fun x y hx hy ↦ by
        simp only [map_add, Submodule.coe_add, hx, hy])
      change polyAct K uSum
          (MvPolynomial.rename (Fin.castAdd d₂) a.1 * MvPolynomial.rename (Fin.natAdd d₁) b.1) =
        MvPolynomial.rename (Fin.castAdd d₂) (polyAct K u₁ a.1) *
          MvPolynomial.rename (Fin.natAdd d₁) (polyAct K u₂ b.1)
      rw [map_mul, hren1_act, hren2_act]
  have he_equiv : ∀ x, e (polyDegAct K uSum p x) =
      (LinearMap.prodMap
        (LinearMap.prodMap (polyDegAct K u₁ p) (polyDegAct K u₂ p))
        (LinearMap.piMap fun i : Fin (p - 1) ↦
          TensorProduct.map (polyDegAct K u₁ (i.1 + 1)) (polyDegAct K u₂ (p - (i.1 + 1)))))
        (e x) := fun x ↦ by
    apply e.symm.injective
    change polyDegSplitInv K p d₁ d₂ (e (polyDegAct K uSum p x)) = polyDegSplitInv K p d₁ d₂ _
    rw [← hψ_equiv (e x)]
    have hinv : polyDegSplitInv K p d₁ d₂ (e x) = x :=
      LinearMap.congr_fun (polyDegSplit_inv_comp_fwd (K := K) p d₁ d₂) x
    have hinv2 : polyDegSplitInv K p d₁ d₂ (e (polyDegAct K uSum p x)) = polyDegAct K uSum p x :=
      LinearMap.congr_fun (polyDegSplit_inv_comp_fwd (K := K) p d₁ d₂) (polyDegAct K uSum p x)
    rw [hinv, hinv2]
  have hpure_map : (purePSubmodule K p (d₁ + d₂)).map e.toLinearMap =
      ((purePSubmodule K p d₁).prod (purePSubmodule K p d₂)).prod ⊥ := by
    let pureX (d : ℕ) (i : Fin d) : PolyDeg K d p :=
      ⟨MvPolynomial.X i ^ p, (MvPolynomial.mem_homogeneousSubmodule _ _).mpr
        (by simpa using (MvPolynomial.isHomogeneous_X K i).pow p)⟩
    apply le_antisymm
    · rw [Submodule.map_le_iff_le_comap, purePSubmodule, Submodule.span_le]
      rintro _ ⟨t, rfl⟩
      rw [SetLike.mem_coe, Submodule.mem_comap]
      refine Fin.addCases ?_ ?_ t
      · intro i
        have hEq : pureX (d₁ + d₂) (Fin.castAdd d₂ i) =
            polyDegSplitInv K p d₁ d₂ ((pureX d₁ i, 0), 0) := Subtype.ext <| by
          simp [polyDegSplitInv, polyDegIn1, pureX]
        have heEq : e (polyDegSplitInv K p d₁ d₂ ((pureX d₁ i, 0), 0)) = ((pureX d₁ i, 0), 0) :=
          LinearMap.congr_fun (polyDegSplit_fwd_comp_inv (K := K) p d₁ d₂) ((pureX d₁ i, 0), 0)
        change e (pureX (d₁ + d₂) (Fin.castAdd d₂ i)) ∈ _
        rw [hEq, heEq]
        exact Submodule.mem_prod.mpr
          ⟨Submodule.mem_prod.mpr ⟨Submodule.subset_span ⟨i, rfl⟩, zero_mem _⟩,
            (Submodule.mem_bot K).mpr rfl⟩
      · intro j
        have hEq : pureX (d₁ + d₂) (Fin.natAdd d₁ j) =
            polyDegSplitInv K p d₁ d₂ ((0, pureX d₂ j), 0) := Subtype.ext <| by
          simp [polyDegSplitInv, polyDegIn2, pureX]
        have heEq : e (polyDegSplitInv K p d₁ d₂ ((0, pureX d₂ j), 0)) = ((0, pureX d₂ j), 0) :=
          LinearMap.congr_fun (polyDegSplit_fwd_comp_inv (K := K) p d₁ d₂) ((0, pureX d₂ j), 0)
        change e (pureX (d₁ + d₂) (Fin.natAdd d₁ j)) ∈ _
        rw [hEq, heEq]
        exact Submodule.mem_prod.mpr
          ⟨Submodule.mem_prod.mpr ⟨zero_mem _, Submodule.subset_span ⟨j, rfl⟩⟩,
            (Submodule.mem_bot K).mpr rfl⟩
    · rintro ⟨⟨f, g⟩, w⟩ hmem
      have h1 := (Submodule.mem_prod.mp (Submodule.mem_prod.mp hmem).1).1
      have h2 := (Submodule.mem_prod.mp (Submodule.mem_prod.mp hmem).1).2
      have h3 : w = 0 := (Submodule.mem_bot K).mp (Submodule.mem_prod.mp hmem).2
      subst h3
      refine ⟨polyDegSplitInv K p d₁ d₂ ((f, g), 0), ?_,
        LinearMap.congr_fun (polyDegSplit_fwd_comp_inv (K := K) p d₁ d₂) ((f, g), 0)⟩
      have hψ1 : polyDegIn1 K d₁ d₂ p f ∈ purePSubmodule K p (d₁ + d₂) := by
        have hle : (purePSubmodule K p d₁).map (polyDegIn1 K d₁ d₂ p) ≤
            purePSubmodule K p (d₁ + d₂) := by
          rw [Submodule.map_le_iff_le_comap, purePSubmodule, Submodule.span_le]
          rintro _ ⟨i, rfl⟩
          rw [SetLike.mem_coe, Submodule.mem_comap]
          have hEq : polyDegIn1 K d₁ d₂ p (pureX d₁ i) = pureX (d₁ + d₂) (Fin.castAdd d₂ i) :=
            Subtype.ext (by simp [polyDegIn1, pureX])
          change polyDegIn1 K d₁ d₂ p (pureX d₁ i) ∈ purePSubmodule K p (d₁ + d₂)
          rw [hEq]
          exact Submodule.subset_span ⟨Fin.castAdd d₂ i, rfl⟩
        exact hle ⟨f, h1, rfl⟩
      have hψ2 : polyDegIn2 K d₁ d₂ p g ∈ purePSubmodule K p (d₁ + d₂) := by
        have hle : (purePSubmodule K p d₂).map (polyDegIn2 K d₁ d₂ p) ≤
            purePSubmodule K p (d₁ + d₂) := by
          rw [Submodule.map_le_iff_le_comap, purePSubmodule, Submodule.span_le]
          rintro _ ⟨j, rfl⟩
          rw [SetLike.mem_coe, Submodule.mem_comap]
          have hEq : polyDegIn2 K d₁ d₂ p (pureX d₂ j) = pureX (d₁ + d₂) (Fin.natAdd d₁ j) :=
            Subtype.ext (by simp [polyDegIn2, pureX])
          change polyDegIn2 K d₁ d₂ p (pureX d₂ j) ∈ purePSubmodule K p (d₁ + d₂)
          rw [hEq]
          exact Submodule.subset_span ⟨Fin.natAdd d₁ j, rfl⟩
        exact hle ⟨g, h2, rfl⟩
      have hsum : polyDegSplitInv K p d₁ d₂ ((f, g), 0) =
          polyDegIn1 K d₁ d₂ p f + polyDegIn2 K d₁ d₂ p g := by simp [polyDegSplitInv]
      rw [hsum]
      exact add_mem hψ1 hψ2
  exact ⟨e, he_equiv, hpure_map⟩

/-- **Moves-check Lemma 2.1(d) (Direct-sum additivity of degree-0 Cartier defect `Δ_0`)**
(`results/half-spin-oddp-moves-check.md` §2 Lemma 2.1(c)–(d), `d2c434d`):
for `V = K^{d₁} × K^{d₂}` with `u = prodMap u₁ u₂`, `Δ_0(V) = sdim(S^p V) - sdim(ker d_0) -
sdim(S^p V / ker d_0)` is additive: `Δ_0(u₁ ⊕ u₂) = Δ_0(u₁) + Δ_0(u₂)`. -/
theorem degPStrand_cartier_degree0_additivity (p : ℕ) [Fact p.Prime] [CharP K p]
    (d₁ d₂ : ℕ) (u₁ : Module.End K (Fin d₁ → K)) (u₂ : Module.End K (Fin d₂ → K))
    (hu₁ : IsUnipotent u₁) (hu₂ : IsUnipotent u₂) :
    let eSum : ((Fin d₁ → K) × (Fin d₂ → K)) ≃ₗ[K] (Fin (d₁ + d₂) → K) :=
      { toFun := fun v ↦ Fin.append v.1 v.2
        map_add' := fun v w ↦ by
          funext i; refine Fin.addCases ?_ ?_ i <;> intro j <;> simp
        map_smul' := fun r v ↦ by
          funext i; refine Fin.addCases ?_ ?_ i <;> intro j <;> simp
        invFun := fun v ↦ (fun i ↦ v (Fin.castAdd d₂ i), fun j ↦ v (Fin.natAdd d₁ j))
        left_inv := fun v ↦ by ext i <;> simp
        right_inv := fun v ↦ by funext i; refine Fin.addCases ?_ ?_ i <;> intro j <;> simp }
    let uSum : Module.End K (Fin (d₁ + d₂) → K) :=
      eSum.toLinearMap.comp ((LinearMap.prodMap u₁ u₂).comp eSum.symm.toLinearMap)
    have hinv : ∀ (d : ℕ) (u : Module.End K (Fin d → K)),
        ∀ x ∈ LinearMap.ker (strandDiff K p d 0 (Fact.out : p.Prime).pos),
          strandAct K u 0 x ∈ LinearMap.ker (strandDiff K p d 0 (Fact.out : p.Prime).pos) :=
      fun d u x hx ↦ by
        rw [LinearMap.mem_ker, strandDiff_equivariant, LinearMap.mem_ker.mp hx, map_zero]
    let Δ₀ (d : ℕ) (u : Module.End K (Fin d → K)) : ZMod p :=
      sdim p (strandAct (p := p) K u 0) -
      sdim p ((strandAct (p := p) K u 0).restrict (hinv d u)) -
      sdim p (Submodule.mapQ (LinearMap.ker (strandDiff K p d 0 (Fact.out : p.Prime).pos))
        (LinearMap.ker (strandDiff K p d 0 (Fact.out : p.Prime).pos))
        (strandAct (p := p) K u 0) (fun x hx ↦ hinv d u x hx))
    Δ₀ (d₁ + d₂) uSum = Δ₀ d₁ u₁ + Δ₀ d₂ u₂ := by
  intro eSum uSum hinv Δ₀
  have hpure_inv : ∀ (d : ℕ) (u : Module.End K (Fin d → K)),
      ∀ x ∈ purePSubmodule K p d, polyDegAct K u p x ∈ purePSubmodule K p d := fun d u x hx ↦ by
    obtain ⟨e, he, hmap⟩ := degPStrand0_equiv_polyDeg K p d u
    rw [← hmap] at hx ⊢
    rcases hx with ⟨y, hy, rfl⟩
    exact ⟨strandAct K u 0 y, hinv d u y hy, he y⟩
  have hΔ₀_poly : ∀ (d : ℕ) (u : Module.End K (Fin d → K)),
      Δ₀ d u =
        sdim p (polyDegAct K u p) -
        sdim p ((polyDegAct K u p).restrict (hpure_inv d u)) -
        sdim p (Submodule.mapQ (purePSubmodule K p d) (purePSubmodule K p d)
          (polyDegAct K u p) (hpure_inv d u)) := fun d u ↦ by
    obtain ⟨e, he, hmap⟩ := degPStrand0_equiv_polyDeg K p d u
    have h1 : sdim p (strandAct (p := p) K u 0) = sdim p (polyDegAct K u p) :=
      sdim_conj p _ _ e he
    have h2 : sdim p ((strandAct (p := p) K u 0).restrict (hinv d u)) =
        sdim p ((polyDegAct K u p).restrict (hpure_inv d u)) := by
      let eSub : LinearMap.ker (strandDiff K p d 0 (Fact.out : p.Prime).pos) ≃ₗ[K]
          purePSubmodule K p d :=
        (LinearEquiv.submoduleMap e _).trans (LinearEquiv.ofEq _ _ hmap)
      exact sdim_conj p _ _ eSub fun ⟨x, hx⟩ ↦ Subtype.ext (he x)
    have h3 : sdim p (Submodule.mapQ (LinearMap.ker (strandDiff K p d 0 (Fact.out : p.Prime).pos))
          (LinearMap.ker (strandDiff K p d 0 (Fact.out : p.Prime).pos))
          (strandAct (p := p) K u 0) (fun x hx ↦ hinv d u x hx)) =
        sdim p (Submodule.mapQ (purePSubmodule K p d) (purePSubmodule K p d)
          (polyDegAct K u p) (hpure_inv d u)) := by
      let eQ : (DegPStrand K p d 0 ⧸ LinearMap.ker (strandDiff K p d 0 (Fact.out : p.Prime).pos))
          ≃ₗ[K] (PolyDeg K d p ⧸ purePSubmodule K p d) :=
        quotEquivOfMap K _ _ e hmap
      refine sdim_conj p _ _ eQ fun q ↦ ?_
      rcases Submodule.Quotient.mk_surjective _ q with ⟨x, rfl⟩
      change Submodule.Quotient.mk (e (strandAct K u 0 x)) =
        Submodule.Quotient.mk (polyDegAct K u p (e x))
      rw [he x]
    dsimp only [Δ₀]
    rw [h1, h2, h3]
  rw [hΔ₀_poly (d₁ + d₂) uSum, hΔ₀_poly d₁ u₁, hΔ₀_poly d₂ u₂]
  obtain ⟨e, he, hmap⟩ := polyDeg_directSum_split K p d₁ d₂ u₁ u₂
  let midAct : Module.End K
      (∀ i : Fin (p - 1), PolyDeg K d₁ (i.1 + 1) ⊗[K] PolyDeg K d₂ (p - (i.1 + 1))) :=
    LinearMap.piMap fun i : Fin (p - 1) ↦
      TensorProduct.map (polyDegAct K u₁ (i.1 + 1)) (polyDegAct K u₂ (p - (i.1 + 1)))
  have hu1_p : IsUnipotent (polyDegAct K u₁ p) := isUnipotent_polyDegAct K p hu₁ p
  have hu2_p : IsUnipotent (polyDegAct K u₂ p) := isUnipotent_polyDegAct K p hu₂ p
  have hmid_unip : IsUnipotent midAct :=
    isUnipotent_piMap _ fun i ↦
      IsUnipotent.tensorMap (isUnipotent_polyDegAct K p hu₁ (i.1 + 1))
        (isUnipotent_polyDegAct K p hu₂ (p - (i.1 + 1)))
  have h1 : sdim p (polyDegAct K uSum p) =
      sdim p (polyDegAct K u₁ p) + sdim p (polyDegAct K u₂ p) + sdim p midAct := by
    have hprod12 : IsUnipotent (LinearMap.prodMap (polyDegAct K u₁ p) (polyDegAct K u₂ p)) :=
      isUnipotent_prodMap hu1_p hu2_p
    rw [sdim_conj p _ _ e he, sdim_prodMap p hprod12 hmid_unip, sdim_prodMap p hu1_p hu2_p]
  have h2 : sdim p ((polyDegAct K uSum p).restrict (hpure_inv (d₁ + d₂) uSum)) =
      sdim p ((polyDegAct K u₁ p).restrict (hpure_inv d₁ u₁)) +
      sdim p ((polyDegAct K u₂ p).restrict (hpure_inv d₂ u₂)) := by
    let eSub := (LinearEquiv.submoduleMap e (purePSubmodule K p (d₁ + d₂))).trans
      (LinearEquiv.ofEq _ _ hmap)
    let eP : purePSubmodule K p (d₁ + d₂) ≃ₗ[K]
        (purePSubmodule K p d₁ × purePSubmodule K p d₂) :=
      { toFun := fun x ↦
          let y := eSub x
          (⟨y.1.1.1, (Submodule.mem_prod.mp (Submodule.mem_prod.mp y.2).1).1⟩,
           ⟨y.1.1.2, (Submodule.mem_prod.mp (Submodule.mem_prod.mp y.2).1).2⟩)
        map_add' := fun x y ↦ by ext <;> simp [map_add]
        map_smul' := fun r x ↦ by ext <;> simp [map_smul]
        invFun := fun pq ↦
          eSub.symm ⟨((pq.1.1, pq.2.1), 0),
            Submodule.mem_prod.mpr ⟨Submodule.mem_prod.mpr ⟨pq.1.2, pq.2.2⟩,
              (Submodule.mem_bot K).mpr rfl⟩⟩
        left_inv := fun ⟨x, hx⟩ ↦ by
          apply eSub.injective
          apply Subtype.ext
          change (eSub (eSub.symm ⟨(( (e x).1.1, (e x).1.2), 0), _⟩)).1 = (e x)
          rw [LinearEquiv.apply_symm_apply]
          have hbot : (e x).2 = 0 := by
            have hy : e x ∈ ((purePSubmodule K p d₁).prod (purePSubmodule K p d₂)).prod ⊥ := by
              rw [← hmap]; exact ⟨x, hx, rfl⟩
            exact (Submodule.mem_bot K).mp (Submodule.mem_prod.mp hy).2
          exact Prod.ext rfl hbot.symm
        right_inv := fun ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ ↦ by
          ext <;> simp [eSub] }
    have heP : ∀ x, eP (((polyDegAct K uSum p).restrict (hpure_inv (d₁ + d₂) uSum)) x) =
        (LinearMap.prodMap ((polyDegAct K u₁ p).restrict (hpure_inv d₁ u₁))
          ((polyDegAct K u₂ p).restrict (hpure_inv d₂ u₂))) (eP x) := fun ⟨x, hx⟩ ↦ by
      apply Prod.ext
      · apply Subtype.ext; exact congrArg (fun z ↦ z.1.1) (he x)
      · apply Subtype.ext; exact congrArg (fun z ↦ z.1.2) (he x)
    rw [sdim_conj p _ _ eP heP,
      sdim_prodMap p (isUnipotent_restrict hu1_p (hpure_inv d₁ u₁))
        (isUnipotent_restrict hu2_p (hpure_inv d₂ u₂))]
  have h3 : sdim p (Submodule.mapQ (purePSubmodule K p (d₁ + d₂))
        (purePSubmodule K p (d₁ + d₂)) (polyDegAct K uSum p) (hpure_inv (d₁ + d₂) uSum)) =
      sdim p (Submodule.mapQ (purePSubmodule K p d₁) (purePSubmodule K p d₁)
        (polyDegAct K u₁ p) (hpure_inv d₁ u₁)) +
      sdim p (Submodule.mapQ (purePSubmodule K p d₂) (purePSubmodule K p d₂)
        (polyDegAct K u₂ p) (hpure_inv d₂ u₂)) +
      sdim p midAct := by
    let eQ1 := quotEquivOfMap K (purePSubmodule K p (d₁ + d₂))
      (((purePSubmodule K p d₁).prod (purePSubmodule K p d₂)).prod ⊥) e hmap
    let eQ2 := quotProdEquivProdQuot K
      ((purePSubmodule K p d₁).prod (purePSubmodule K p d₂))
      (⊥ : Submodule K (∀ i : Fin (p - 1),
        PolyDeg K d₁ (i.1 + 1) ⊗[K] PolyDeg K d₂ (p - (i.1 + 1))))
    let eQ3 := LinearEquiv.prodCongr
      (quotProdEquivProdQuot K (purePSubmodule K p d₁) (purePSubmodule K p d₂))
      (Submodule.quotEquivOfEqBot
        (⊥ : Submodule K (∀ i : Fin (p - 1),
          PolyDeg K d₁ (i.1 + 1) ⊗[K] PolyDeg K d₂ (p - (i.1 + 1)))) rfl)
    let eQ := eQ1.trans (eQ2.trans eQ3)
    have heQ : ∀ q, eQ (Submodule.mapQ (purePSubmodule K p (d₁ + d₂))
          (purePSubmodule K p (d₁ + d₂)) (polyDegAct K uSum p) (hpure_inv (d₁ + d₂) uSum) q) =
        (LinearMap.prodMap
          (LinearMap.prodMap
            (Submodule.mapQ (purePSubmodule K p d₁) (purePSubmodule K p d₁)
              (polyDegAct K u₁ p) (hpure_inv d₁ u₁))
            (Submodule.mapQ (purePSubmodule K p d₂) (purePSubmodule K p d₂)
              (polyDegAct K u₂ p) (hpure_inv d₂ u₂)))
          midAct) (eQ q) := fun q ↦ by
      rcases Submodule.Quotient.mk_surjective _ q with ⟨x, rfl⟩
      have hx := he x
      apply Prod.ext
      · apply Prod.ext
        · change Submodule.Quotient.mk (e (polyDegAct K uSum p x)).1.1 =
            Submodule.Quotient.mk (polyDegAct K u₁ p (e x).1.1)
          rw [hx]; rfl
        · change Submodule.Quotient.mk (e (polyDegAct K uSum p x)).1.2 =
            Submodule.Quotient.mk (polyDegAct K u₂ p (e x).1.2)
          rw [hx]; rfl
      · change (e (polyDegAct K uSum p x)).2 = midAct (e x).2
        rw [hx]; rfl
    have hq1_u := isUnipotent_mapQ hu1_p (hpure_inv d₁ u₁)
    have hq2_u := isUnipotent_mapQ hu2_p (hpure_inv d₂ u₂)
    rw [sdim_conj p _ _ eQ heQ,
      sdim_prodMap p (isUnipotent_prodMap hq1_u hq2_u) hmid_unip,
      sdim_prodMap p hq1_u hq2_u]
  rw [h1, h2, h3]
  ring

end DegreePStrandCartier

end OddPJordan
