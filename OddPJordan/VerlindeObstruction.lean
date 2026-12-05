module

public import OddPJordan.TruncSym
public import OddPJordan.SymPKoszul

set_option linter.style.header false

/-!
# Verlinde-Shaped Proof Obstructions Separating Characteristic `3` from Odd Primes `p ≥ 5`

Explicitly formalizes the structural `Ver_p` obstructions explaining why the complete
characteristic-`3` proof in `OddPJordan.Char3Complete` (built on `Ver_3 ≃ sVec_K`, `(TS)`, and
`(TT)`) does **not** directly generalize to any odd prime `p ≥ 5`:

1. **Chebyshev / Fusion-Ring Obstruction (No `ℤ`/`ℚ` Fusion Invariant or `sVec` Fiber Functor for
   `p ≥ 5`)**:
   * `verChebyshev`: monic Chebyshev polynomials of the second kind `P_0 = 1`, `P_1 = X`,
     `P_{n + 2} = X * P_{n + 1} - P_n` governing `[L_c] = P_{c - 1}([L_2])` in `K_0(Ver_p)`.
   * `verChebyshev_eval_int_ne_zero_of_prime_ge_five` and
     `verChebyshev_eval_rat_ne_zero_of_prime_ge_five`: for every prime `p ≥ 5`, `P_{p - 1}` has no
     integer or rational roots (contrasting `p = 3`, where `P_2(±1) = 0`, and mod `p`, where
     `P_{p - 1}(-2) = 0` in `ZMod p`).
   * `barrier_verP_no_int_fusion_hom`, `barrier_verP_no_rat_fusion_hom`, and
     `barrier_verP_no_sVec_fusion_hom`: for every prime `p ≥ 5` and every field `K` of
     characteristic `p`, NO normalized (`J_1 ↦ 1`), conjugacy-invariant, direct-sum-additive,
     tensor-multiplicative invariant on `C_p`-modules vanishing on `J_p` exists into `ℤ`, `ℚ`, or
     `SVecK0 = K_0(sVec)`. In particular, no super-vector-space monoidal functor `Ver_p → sVec_K`
     (like `Ver3Alg` / `ver3TensorEquiv₁,₂` at `p = 3`) can exist.
   * `ver3_sVec_fusion_invariant_exists`: sharp `p = 3` contrast showing `SVecK0` DOES admit such a
     fusion invariant in characteristic `3` via `ver3TensorEquiv₁` and `ver3TensorEquiv₂`.
2. **Exact `Ver_p` Clebsch–Gordan Fusion Rule & Non-Pointedness for `p ≥ 5`**:
   * `verP_clebsch_gordan`: exact truncated Clebsch–Gordan multiplicities of `J_a ⊗ J_b` on
     non-free blocks `1 ≤ c < p` for all primes `p` and `1 ≤ a, b < p`.
   * `barrier_verP_nonpointed_intermediate`: for every odd prime `p ≥ 5` and every intermediate
     simple `2 ≤ c ≤ p - 2`, `J_c ⊗ J_c` has both `F_1` and `F_3` nonzero (each 1-dimensional),
     so no intermediate `L_c` is invertible in `Ver_p`.
   * `barrier_verP_nonFreeLayerDim_not_mult`: total non-free layer dimension fails to be
     multiplicative on `J_2 ⊗ J_2` for every prime `p ≥ 5` (`2 ≠ 1 * 1`, contrasting `1 = 1 * 1`
     at `p = 3`).
3. **Failure of `(TS)` Single-Layer Concentration for Every Intermediate `2 ≤ c ≤ p - 2`
   (`p ≥ 5`)**:
   * `barrier_verP_TS_multiLayer_intermediate` and `barrier_verP_TS_multiLayer_J2_exact`: for every
     odd prime `p ≥ 5` and every `2 ≤ c ≤ p - 2`, `⋀^2(K^2 ⊠ J_c^P)` has BOTH `F_1 ≠ 0` and
     `F_3 ≠ 0` simultaneously (with exact dimensions `3` and `1` at `c = 2`), breaking the
     single-layer `(TS)` structure that held for all non-trivial blocks at `p = 3`.
4. **General-`p` `T^p ≃ SymPModFrob` Bridge & Failure of `(TT)` Closure Even at `c = p - 1`
   (`p ≥ 5`)**:
   * `truncSymPrimeEquivSymPModFrob`, `truncSymPrimeEquivSymPModFrob_map`, and
     `blockCount_truncSym_prime_jordanBlock_le_prime`: equivariant isomorphism
     `SymPModFrob K w p ≃ₗ[K] TruncSym K p (Fin w → K) p` and exact non-free Jordan type
     `T^p(J_w) ≡ J_{p + 1 - w} (mod I_p)` for `1 ≤ w ≤ p`.
   * `barrier_verP_TT_degree_p_wrong_layer`: for every odd prime `p ≥ 5`, `T^p(J_1 ⊠ J_{p - 1}^P)`
     has `dim F_2 = 1` and `dim F_{p - 1} = 0` — the degree-`p` generator lands in the
     non-invertible object `L_2` rather than `L_{p - 1}` (`2 = p - 1` is an accident of `p = 3`).
   * `barrier_verP_TT_top_degree_exceeds_exterior`: for every odd prime `p ≥ 5`,
     `p + 1 < (p - 1) ^ 2` and `dim F_1(T^{(p - 1)^2}(J_1 ⊠ J_{p - 1}^P)) = 1`, whereas every
     `(b₁, b₂)` with `b₁ + p * b₂ = (p - 1) ^ 2` has `⋀^{b₁}(J_1) ⊗ ⋀^{b₂}(J_1) = 0`.
-/

@[expose] public section

namespace OddPJordan

open Module Polynomial SpinJordan OddPBarrier
open scoped TensorProduct

/-! ### 1. Chebyshev Polynomials and No `ℤ`/`ℚ` Fusion Invariant or `sVec` Fiber Functor -/

section VerChebyshevAndFusionObstruction

/-- Monic Chebyshev polynomials of the second kind in `ℤ[X]`:
`P_0 = 1`, `P_1 = X`, `P_{n + 2} = X * P_{n + 1} - P_n`, satisfying `[L_c] = P_{c - 1}([L_2])`
in the Verlinde fusion ring `K_0(Ver_p)`. -/
noncomputable def verChebyshev : ℕ → Polynomial ℤ
  | 0 => 1
  | 1 => Polynomial.X
  | n + 2 => Polynomial.X * verChebyshev (n + 1) - verChebyshev n

@[simp] lemma verChebyshev_zero : verChebyshev 0 = 1 := rfl
@[simp] lemma verChebyshev_one : verChebyshev 1 = Polynomial.X := rfl
lemma verChebyshev_succ_succ (n : ℕ) :
    verChebyshev (n + 2) = Polynomial.X * verChebyshev (n + 1) - verChebyshev n := rfl

lemma verChebyshev_eval_succ_succ (n : ℕ) (x : ℤ) :
    (verChebyshev (n + 2)).eval x =
      x * (verChebyshev (n + 1)).eval x - (verChebyshev n).eval x := by
  simp [verChebyshev_succ_succ]

lemma verChebyshev_aeval_succ_succ {R : Type*} [CommRing R] (n : ℕ) (x : R) :
    Polynomial.aeval x (verChebyshev (n + 2)) =
      x * Polynomial.aeval x (verChebyshev (n + 1)) - Polynomial.aeval x (verChebyshev n) := by
  simp [verChebyshev_succ_succ]

lemma verChebyshev_natDegree_and_monic (n : ℕ) :
    (verChebyshev n).natDegree = n ∧ (verChebyshev n).Monic := by
  have hpair : ∀ k, ((verChebyshev k).natDegree = k ∧ (verChebyshev k).Monic) ∧
      ((verChebyshev (k + 1)).natDegree = k + 1 ∧ (verChebyshev (k + 1)).Monic) := by
    intro k
    induction k with
    | zero =>
      exact ⟨⟨Polynomial.natDegree_one, Polynomial.monic_one⟩,
        ⟨Polynomial.natDegree_X, Polynomial.monic_X⟩⟩
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      have hm1 : (Polynomial.X * verChebyshev (k + 1)).Monic :=
        Polynomial.monic_X.mul ih.2.2
      have hd1 : (Polynomial.X * verChebyshev (k + 1)).natDegree = k + 2 := by
        rw [Polynomial.monic_X.natDegree_mul ih.2.2, Polynomial.natDegree_X, ih.2.1]; omega
      have hlt : (verChebyshev k).degree < (Polynomial.X * verChebyshev (k + 1)).degree := by
        rw [Polynomial.degree_eq_natDegree ih.1.2.ne_zero,
          Polynomial.degree_eq_natDegree hm1.ne_zero, ih.1.1, hd1]
        exact_mod_cast (by omega : k < k + 2)
      rw [verChebyshev_succ_succ]
      refine ⟨?_, ?_⟩
      · rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt (by rw [ih.1.1, hd1]; omega), hd1]
      · exact hm1.sub_of_left hlt
  exact (hpair n).1

lemma verChebyshev_monic (n : ℕ) : (verChebyshev n).Monic :=
  (verChebyshev_natDegree_and_monic n).2

lemma verChebyshev_eval_neg (n : ℕ) (x : ℤ) :
    (verChebyshev n).eval (-x) = (-1 : ℤ) ^ n * (verChebyshev n).eval x := by
  have hpair : ∀ k, (verChebyshev k).eval (-x) = (-1 : ℤ) ^ k * (verChebyshev k).eval x ∧
      (verChebyshev (k + 1)).eval (-x) = (-1 : ℤ) ^ (k + 1) * (verChebyshev (k + 1)).eval x := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      rw [verChebyshev_eval_succ_succ, verChebyshev_eval_succ_succ, ih.1, ih.2]
      ring
  exact (hpair n).1

lemma verChebyshev_eval_zero_even (m : ℕ) :
    (verChebyshev (2 * m)).eval 0 = (-1 : ℤ) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 2 by omega, verChebyshev_eval_succ_succ, zero_mul, zero_sub, ih]
    ring

lemma verChebyshev_eval_ge_two {x : ℤ} (hx : 2 ≤ x) (n : ℕ) :
    (n + 1 : ℤ) ≤ (verChebyshev n).eval x := by
  have hpair : ∀ k : ℕ, (k + 1 : ℤ) ≤ (verChebyshev k).eval x ∧
      (verChebyshev k).eval x + 1 ≤ (verChebyshev (k + 1)).eval x := by
    intro k
    induction k with
    | zero =>
      simp only [zero_add, verChebyshev_zero, Polynomial.eval_one, verChebyshev_one,
        Polynomial.eval_X]
      omega
    | succ k ih =>
      refine ⟨by push_cast; linarith, ?_⟩
      rw [verChebyshev_eval_succ_succ]
      nlinarith
  exact (hpair n).1

lemma verChebyshev_eval_one_mod_six (n : ℕ) :
    (verChebyshev n).eval 1 =
      match n % 6 with
      | 0 => 1
      | 1 => 1
      | 2 => 0
      | 3 => -1
      | 4 => -1
      | _ => 0 := by
  have hpair : ∀ k,
      ((verChebyshev k).eval 1 = match k % 6 with
        | 0 => 1 | 1 => 1 | 2 => 0 | 3 => -1 | 4 => -1 | _ => 0) ∧
      ((verChebyshev (k + 1)).eval 1 = match (k + 1) % 6 with
        | 0 => 1 | 1 => 1 | 2 => 0 | 3 => -1 | 4 => -1 | _ => 0) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      rw [verChebyshev_eval_succ_succ, one_mul, ih.1, ih.2]
      have hmod : k % 6 < 6 := Nat.mod_lt k (by decide)
      have h1 : (k + 1) % 6 = (k % 6 + 1) % 6 := by omega
      have h2 : (k + 2) % 6 = (k % 6 + 2) % 6 := by omega
      rw [h1, h2]
      generalize k % 6 = r at hmod
      interval_cases r <;> rfl
  exact (hpair n).1

lemma verChebyshev_eval_neg_two (n : ℕ) :
    (verChebyshev n).eval (-2) = (-1 : ℤ) ^ n * (n + 1 : ℤ) := by
  have hpair : ∀ k, (verChebyshev k).eval (-2) = (-1 : ℤ) ^ k * (k + 1 : ℤ) ∧
      (verChebyshev (k + 1)).eval (-2) = (-1 : ℤ) ^ (k + 1) * (k + 2 : ℤ) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      rw [verChebyshev_eval_succ_succ, ih.1, ih.2]
      push_cast
      ring
  exact (hpair n).1

/-- Contrast: in `ZMod p`, `x = -2` (the superdimension of `J_2`) IS always a root of
`verChebyshev (p - 1)`, explaining why `sdim_p : K_0(Ver_p) → ZMod p` exists. -/
theorem verChebyshev_eval_neg_two_zmod (p : ℕ) (hp : 1 ≤ p) :
    Polynomial.aeval (-2 : ZMod p) (verChebyshev (p - 1)) = 0 := by
  have hcast : Polynomial.aeval (-2 : ZMod p) (verChebyshev (p - 1)) =
      (((verChebyshev (p - 1)).eval (-2) : ℤ) : ZMod p) := by
    rw [show (-2 : ZMod p) = algebraMap ℤ (ZMod p) (-2) by simp,
      Polynomial.aeval_algebraMap_apply, eq_intCast]
    congr 1
  rw [hcast, verChebyshev_eval_neg_two]
  push_cast
  have hp0 : ((p - 1 : ℕ) : ZMod p) + 1 = 0 := by
    rw [Nat.cast_sub hp, ZMod.natCast_self]; ring
  rw [hp0, mul_zero]

/-- Contrast at `p = 3`: `verChebyshev (3 - 1) = X^2 - 1` has the two integer roots `±1`,
corresponding to `dim(F_1) ± dim(F_2)` in `Ver_3 ≃ sVec_K`. -/
theorem verChebyshev_two_eval_pm_one :
    (verChebyshev (3 - 1)).eval 1 = 0 ∧ (verChebyshev (3 - 1)).eval (-1) = 0 := by
  constructor <;> simp [verChebyshev_succ_succ]

/-- **Chebyshev Integer-Root Obstruction**: for every prime `p ≥ 5` and every integer `n : ℤ`,
`(verChebyshev (p - 1)).eval n ≠ 0`. -/
theorem verChebyshev_eval_int_ne_zero_of_prime_ge_five {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (n : ℤ) : (verChebyshev (p - 1)).eval n ≠ 0 := by
  have hp_odd : Odd p := hp.odd_of_ne_two (by omega)
  have h3ndvd : ¬ 3 ∣ p := by
    intro h3
    rcases (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h3 with rfl
    omega
  by_cases hge2 : 2 ≤ n
  · have h := verChebyshev_eval_ge_two hge2 (p - 1)
    omega
  · by_cases hle2 : n ≤ -2
    · rw [show n = -(-n) by ring, verChebyshev_eval_neg]
      have h := verChebyshev_eval_ge_two (by omega : 2 ≤ -n) (p - 1)
      intro h0
      rcases mul_eq_zero.mp h0 with hpow | hev
      · exact pow_ne_zero (p - 1) (by decide : (-1 : ℤ) ≠ 0) hpow
      · omega
    · have hcases : n = -1 ∨ n = 0 ∨ n = 1 := by omega
      rcases hcases with rfl | rfl | rfl
      · rw [show (-1 : ℤ) = -(1 : ℤ) by rfl, verChebyshev_eval_neg, verChebyshev_eval_one_mod_six]
        have hmod : (p - 1) % 6 ≠ 2 ∧ (p - 1) % 6 ≠ 5 := by omega
        have hlt : (p - 1) % 6 < 6 := Nat.mod_lt (p - 1) (by decide)
        intro h0
        rcases mul_eq_zero.mp h0 with hpow | hev
        · exact pow_ne_zero (p - 1) (by decide : (-1 : ℤ) ≠ 0) hpow
        · generalize (p - 1) % 6 = r at hmod hlt hev
          interval_cases r <;> simp at hmod hev
      · obtain ⟨m, hm⟩ := hp_odd
        rw [show p - 1 = 2 * m by omega, verChebyshev_eval_zero_even]
        exact pow_ne_zero m (by decide : (-1 : ℤ) ≠ 0)
      · rw [verChebyshev_eval_one_mod_six]
        have hmod : (p - 1) % 6 ≠ 2 ∧ (p - 1) % 6 ≠ 5 := by omega
        have hlt : (p - 1) % 6 < 6 := Nat.mod_lt (p - 1) (by decide)
        generalize (p - 1) % 6 = r at hmod hlt
        interval_cases r <;> simp at hmod ⊢

/-- **Chebyshev Rational-Root Obstruction**: for every prime `p ≥ 5` and every rational `q : ℚ`,
`Polynomial.aeval q (verChebyshev (p - 1)) ≠ 0`. -/
theorem verChebyshev_eval_rat_ne_zero_of_prime_ge_five {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (q : ℚ) : Polynomial.aeval q (verChebyshev (p - 1)) ≠ 0 := by
  intro hq
  have hint : IsIntegral ℤ q := ⟨verChebyshev (p - 1), verChebyshev_monic (p - 1), hq⟩
  obtain ⟨n, hn⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
  rw [← hn] at hq
  have hcast : Polynomial.aeval (algebraMap ℤ ℚ n) (verChebyshev (p - 1)) =
      (((verChebyshev (p - 1)).eval n : ℤ) : ℚ) := by
    rw [Polynomial.aeval_algebraMap_apply, eq_intCast]
    congr 1
  rw [hcast, Int.cast_eq_zero] at hq
  exact verChebyshev_eval_int_ne_zero_of_prime_ge_five hp hp5 n hq

/-- The Grothendieck ring `K_0(sVec) = ℤ[ℤ/2]` of finite-dimensional super vector spaces,
represented by `(even, odd)` dimension pairs with super-convolution multiplication. -/
@[ext]
structure SVecK0 where
  even : ℤ
  odd : ℤ
  deriving DecidableEq

namespace SVecK0

instance : Zero SVecK0 := ⟨⟨0, 0⟩⟩
instance : One SVecK0 := ⟨⟨1, 0⟩⟩
instance : Add SVecK0 := ⟨fun x y ↦ ⟨x.even + y.even, x.odd + y.odd⟩⟩
instance : Neg SVecK0 := ⟨fun x ↦ ⟨-x.even, -x.odd⟩⟩
instance : Sub SVecK0 := ⟨fun x y ↦ ⟨x.even - y.even, x.odd - y.odd⟩⟩
instance : Mul SVecK0 :=
  ⟨fun x y ↦ ⟨x.even * y.even + x.odd * y.odd, x.even * y.odd + x.odd * y.even⟩⟩

@[simp] lemma zero_even : (0 : SVecK0).even = 0 := rfl
@[simp] lemma zero_odd : (0 : SVecK0).odd = 0 := rfl
@[simp] lemma one_even : (1 : SVecK0).even = 1 := rfl
@[simp] lemma one_odd : (1 : SVecK0).odd = 0 := rfl
@[simp] lemma add_even (x y : SVecK0) : (x + y).even = x.even + y.even := rfl
@[simp] lemma add_odd (x y : SVecK0) : (x + y).odd = x.odd + y.odd := rfl
@[simp] lemma neg_even (x : SVecK0) : (-x).even = -x.even := rfl
@[simp] lemma neg_odd (x : SVecK0) : (-x).odd = -x.odd := rfl
@[simp] lemma sub_even (x y : SVecK0) : (x - y).even = x.even - y.even := rfl
@[simp] lemma sub_odd (x y : SVecK0) : (x - y).odd = x.odd - y.odd := rfl
@[simp] lemma mul_even (x y : SVecK0) :
    (x * y).even = x.even * y.even + x.odd * y.odd := rfl
@[simp] lemma mul_odd (x y : SVecK0) :
    (x * y).odd = x.even * y.odd + x.odd * y.even := rfl

instance : CommRing SVecK0 where
  add_assoc a b c := by ext <;> simp <;> ring
  zero_add a := by ext <;> simp
  add_zero a := by ext <;> simp
  add_comm a b := by ext <;> simp <;> ring
  neg_add_cancel a := by ext <;> simp
  sub_eq_add_neg a b := by ext <;> simp [sub_eq_add_neg]
  nsmul := nsmulRec
  zsmul := zsmulRec
  mul_assoc a b c := by ext <;> simp <;> ring
  one_mul a := by ext <;> simp
  mul_one a := by ext <;> simp
  mul_comm a b := by ext <;> simp <;> ring
  left_distrib a b c := by ext <;> simp <;> ring
  right_distrib a b c := by ext <;> simp <;> ring
  zero_mul a := by ext <;> simp
  mul_zero a := by ext <;> simp

/-- Total dimension ring homomorphism `K_0(sVec) →+* ℤ`, `(a, b) ↦ a + b`. -/
def dimHom : SVecK0 →+* ℤ where
  toFun x := x.even + x.odd
  map_one' := by simp
  map_mul' x y := by simp; ring
  map_zero' := by simp
  map_add' x y := by simp; ring

/-- Superdimension ring homomorphism `K_0(sVec) →+* ℤ`, `(a, b) ↦ a - b`. -/
def sdimHom : SVecK0 →+* ℤ where
  toFun x := x.even - x.odd
  map_one' := by simp
  map_mul' x y := by simp; ring
  map_zero' := by simp
  map_add' x y := by simp; ring

end SVecK0

universe u

/-- A `Ver_p` fusion-ring invariant valued in a commutative ring `R`:
conjugacy-invariant on finite-dimensional `C_p`-modules (`(u - 1)^p = 0`), normalized (`J_1 ↦ 1`),
vanishing on free `C_p`-blocks (`J_p ↦ 0`), additive on direct sums, and multiplicative on tensor
products. -/
structure IsVerPFusionInvariant (K : Type u) [Field K] (p : ℕ) (R : Type*) [CommRing R]
    (χ : ∀ (V : Type u) [AddCommGroup V] [Module K V] [FiniteDimensional K V],
      Module.End K V → R) : Prop where
  conj : ∀ {V W : Type u} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
      [AddCommGroup W] [Module K W] [FiniteDimensional K W]
      {u : Module.End K V} {v : Module.End K W}
      (_ : (u - 1) ^ p = 0) (_ : (v - 1) ^ p = 0) (e : V ≃ₗ[K] W),
      (∀ x, e (u x) = v (e x)) → χ V u = χ W v
  one : χ (Fin 1 → K) (jordanBlock K 1) = 1
  vanish_Jp : χ (Fin p → K) (jordanBlock K p) = 0
  add : ∀ {V W : Type u} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
      [AddCommGroup W] [Module K W] [FiniteDimensional K W]
      {u : Module.End K V} {v : Module.End K W},
      (u - 1) ^ p = 0 → (v - 1) ^ p = 0 →
      χ (V × W) (LinearMap.prodMap u v) = χ V u + χ W v
  mul : ∀ {V W : Type u} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
      [AddCommGroup W] [Module K W] [FiniteDimensional K W]
      {u : Module.End K V} {v : Module.End K W},
      (u - 1) ^ p = 0 → (v - 1) ^ p = 0 →
      χ (V ⊗[K] W) (TensorProduct.map u v) = χ V u * χ W v

private lemma jordanBlock_sub_one_pow_prime {K : Type u} [Field K] (p : ℕ) {m : ℕ} (hmp : m ≤ p) :
    (jordanBlock K m - 1) ^ p = 0 := by
  rw [jordanBlock_sub_one]
  exact shift_pow_eq_zero_of_le K hmp

private lemma prodMap_sub_one_pow_prime {K V W : Type u} [Field K]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W] (p : ℕ)
    {u : Module.End K V} {v : Module.End K W} (hu : (u - 1) ^ p = 0) (hv : (v - 1) ^ p = 0) :
    (LinearMap.prodMap u v - 1) ^ p = 0 := by
  have hsub : LinearMap.prodMap u v - 1 = LinearMap.prodMap (u - 1) (v - 1) := by
    apply LinearMap.ext; rintro ⟨x, y⟩; simp
  have hpow : ∀ k, (LinearMap.prodMap (u - 1) (v - 1)) ^ k =
      LinearMap.prodMap ((u - 1) ^ k) ((v - 1) ^ k) := fun k ↦ by
    induction k with
    | zero => apply LinearMap.ext; rintro ⟨x, y⟩; simp
    | succ k ih =>
      rw [pow_succ, pow_succ, pow_succ, ih]
      apply LinearMap.ext; rintro ⟨x, y⟩; simp
  rw [hsub, hpow, hu, hv]
  apply LinearMap.ext; rintro ⟨x, y⟩; simp

private lemma tensorMap_sub_one_pow_prime {K V W : Type u} [Field K] (p : ℕ) [Fact p.Prime]
    [CharP K p] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    {u : Module.End K V} {v : Module.End K W} (hu : (u - 1) ^ p = 0) (hv : (v - 1) ^ p = 0) :
    (TensorProduct.map u v - 1) ^ p = 0 := by
  have htd : TensorProduct.map u v - 1 = tensorDiff (u - 1) (v - 1) := by
    have h1 := one_add_tensorDiff (u - 1) (v - 1)
    simp only [add_sub_cancel] at h1
    rw [← h1, add_sub_cancel_left]
  rw [htd]
  exact tensorDiff_pow_prime p hu hv

/-- Every `Ver_p` fusion-ring invariant satisfies the Chebyshev formula
`χ(J_c) = P_{c - 1}(χ(J_2))` for `1 ≤ c ≤ p`. -/
theorem isVerPFusionInvariant_jordanBlock_eq_chebyshev {K : Type u} [Field K]
    (p : ℕ) [Fact p.Prime] [CharP K p] {R : Type*} [CommRing R]
    {χ : ∀ (V : Type u) [AddCommGroup V] [Module K V] [FiniteDimensional K V],
      Module.End K V → R}
    (hχ : IsVerPFusionInvariant K p R χ) {c : ℕ} (hc1 : 1 ≤ c) (hcp : c ≤ p) :
    χ (Fin c → K) (jordanBlock K c) =
      Polynomial.aeval (χ (Fin 2 → K) (jordanBlock K 2)) (verChebyshev (c - 1)) := by
  have hp : p.Prime := Fact.out
  have hp2 : 2 ≤ p := hp.two_le
  have hpair : ∀ k, k + 1 ≤ p →
      χ (Fin (k + 1) → K) (jordanBlock K (k + 1)) =
        Polynomial.aeval (χ (Fin 2 → K) (jordanBlock K 2)) (verChebyshev k) ∧
      (k + 2 ≤ p →
        χ (Fin (k + 2) → K) (jordanBlock K (k + 2)) =
          Polynomial.aeval (χ (Fin 2 → K) (jordanBlock K 2)) (verChebyshev (k + 1))) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨by simpa using hχ.one, fun _ ↦ by simp⟩
    | succ k ih =>
      intro hk1
      have hprev := ih (by omega)
      refine ⟨hprev.2 hk1, fun hk2 ↦ ?_⟩
      have hbc : ∀ d, blockCount (TensorProduct.map (jordanBlock K 2) (jordanBlock K (k + 2))) d =
          blockCount (LinearMap.prodMap (jordanBlock K (k + 3)) (jordanBlock K (k + 1))) d := by
        intro d
        rw [blockCount_tensor_jordanBlock_two_le_prime p (by omega : 1 ≤ k + 2) (by omega) d,
          blockCount_prodMap,
          blockCount_jordanBlock K (by omega : 0 < k + 3) d,
          blockCount_jordanBlock K (by omega : 0 < k + 1) d]
        have hne : k + 2 ≠ p := by omega
        simp [hne]
      have hpow_ten : (TensorProduct.map (jordanBlock K 2) (jordanBlock K (k + 2)) - 1) ^ p = 0 :=
        tensorMap_sub_one_pow_prime p (jordanBlock_sub_one_pow_prime p hp2)
          (jordanBlock_sub_one_pow_prime p (by omega))
      have hpow_prod :
          (LinearMap.prodMap (jordanBlock K (k + 3)) (jordanBlock K (k + 1)) - 1) ^ p = 0 :=
        prodMap_sub_one_pow_prime p (jordanBlock_sub_one_pow_prime p (by omega))
          (jordanBlock_sub_one_pow_prime p (by omega))
      obtain ⟨e, he⟩ := exists_linearEquiv_of_blockCount_eq ⟨p, hpow_ten⟩ ⟨p, hpow_prod⟩ hbc
      have hEq := hχ.conj hpow_ten hpow_prod e he
      rw [hχ.mul (jordanBlock_sub_one_pow_prime p hp2) (jordanBlock_sub_one_pow_prime p (by omega)),
        hχ.add (jordanBlock_sub_one_pow_prime p (by omega))
          (jordanBlock_sub_one_pow_prime p (by omega))] at hEq
      rw [verChebyshev_aeval_succ_succ, ← hprev.1, ← hprev.2 hk1]
      exact eq_sub_of_add_eq hEq.symm
  have h1 := (hpair (c - 1) (by omega)).1
  rwa [Nat.sub_add_cancel hc1] at h1

/-- Every `Ver_p` fusion-ring invariant forces `χ(J_2)` to be a root of `verChebyshev (p - 1)`. -/
theorem isVerPFusionInvariant_chebyshev_eq_zero {K : Type u} [Field K]
    (p : ℕ) [Fact p.Prime] [CharP K p] {R : Type*} [CommRing R]
    {χ : ∀ (V : Type u) [AddCommGroup V] [Module K V] [FiniteDimensional K V],
      Module.End K V → R}
    (hχ : IsVerPFusionInvariant K p R χ) :
    Polynomial.aeval (χ (Fin 2 → K) (jordanBlock K 2)) (verChebyshev (p - 1)) = 0 := by
  have hp : p.Prime := Fact.out
  rw [← isVerPFusionInvariant_jordanBlock_eq_chebyshev p hχ hp.one_le le_rfl]
  exact hχ.vanish_Jp

/-- **Barrier (`barrier_verP_no_int_fusion_hom`)**: for every prime `p ≥ 5` and every field `K` of
characteristic `p`, NO `ℤ`-valued `Ver_p` fusion-ring invariant exists. -/
theorem barrier_verP_no_int_fusion_hom {K : Type u} [Field K]
    (p : ℕ) [Fact p.Prime] [CharP K p] (hp5 : 5 ≤ p) :
    ¬ ∃ χ : ∀ (V : Type u) [AddCommGroup V] [Module K V] [FiniteDimensional K V],
        Module.End K V → ℤ,
      IsVerPFusionInvariant K p ℤ χ := by
  rintro ⟨χ, hχ⟩
  have h0 := isVerPFusionInvariant_chebyshev_eq_zero p hχ
  have hev : (verChebyshev (p - 1)).eval (χ (Fin 2 → K) (jordanBlock K 2)) = 0 := by
    simpa [Polynomial.aeval_def, Polynomial.eval₂_id] using h0
  exact verChebyshev_eval_int_ne_zero_of_prime_ge_five Fact.out hp5 _ hev

/-- **Barrier (`barrier_verP_no_rat_fusion_hom`)**: for every prime `p ≥ 5` and every field `K` of
characteristic `p`, NO `ℚ`-valued `Ver_p` fusion-ring invariant exists. -/
theorem barrier_verP_no_rat_fusion_hom {K : Type u} [Field K]
    (p : ℕ) [Fact p.Prime] [CharP K p] (hp5 : 5 ≤ p) :
    ¬ ∃ χ : ∀ (V : Type u) [AddCommGroup V] [Module K V] [FiniteDimensional K V],
        Module.End K V → ℚ,
      IsVerPFusionInvariant K p ℚ χ := by
  rintro ⟨χ, hχ⟩
  exact verChebyshev_eval_rat_ne_zero_of_prime_ge_five Fact.out hp5 _
    (isVerPFusionInvariant_chebyshev_eq_zero p hχ)

/-- **Barrier (`barrier_verP_no_sVec_fusion_hom`)**: for every prime `p ≥ 5` and every field `K` of
characteristic `p`, NO `K_0(sVec)`-valued (`SVecK0 = ℤ[ℤ/2]`) `Ver_p` fusion-ring invariant
exists. In particular, no super-vector-space monoidal functor `Ver_p → sVec_K` (like `Ver3Alg` /
`ver3TensorEquiv₁,₂` in characteristic `3`) can exist for any `p ≥ 5`. -/
theorem barrier_verP_no_sVec_fusion_hom {K : Type u} [Field K]
    (p : ℕ) [Fact p.Prime] [CharP K p] (hp5 : 5 ≤ p) :
    ¬ ∃ χ : ∀ (V : Type u) [AddCommGroup V] [Module K V] [FiniteDimensional K V],
        Module.End K V → SVecK0,
      IsVerPFusionInvariant K p SVecK0 χ := by
  rintro ⟨χ, hχ⟩
  refine barrier_verP_no_int_fusion_hom (K := K) p hp5
    ⟨fun V _ _ _ u ↦ SVecK0.dimHom (χ V u), ?_⟩
  exact
    { conj := fun hu hv e he ↦ congrArg SVecK0.dimHom (hχ.conj hu hv e he)
      one := by rw [hχ.one, map_one]
      vanish_Jp := by rw [hχ.vanish_Jp, map_zero]
      add := fun hu hv ↦ by rw [hχ.add hu hv, map_add]
      mul := fun hu hv ↦ by rw [hχ.mul hu hv, map_mul] }

/-- **Sharp `p = 3` Contrast (`ver3_sVec_fusion_invariant_exists`)**: in characteristic `3`,
`u ↦ (dim F_1(u - 1), dim F_2(u - 1))` IS a genuine `SVecK0`-valued `Ver_3` fusion-ring invariant
(proved directly via `ver3TensorEquiv₁` and `ver3TensorEquiv₂`). -/
theorem ver3_sVec_fusion_invariant_exists (K : Type u) [Field K] [CharP K 3] :
    IsVerPFusionInvariant K 3 SVecK0
      (fun _V _ _ _ u ↦
        ⟨(finrank K (BottomLayer (u - 1) 1) : ℤ), (finrank K (BottomLayer (u - 1) 2) : ℤ)⟩) := by
  refine
    { conj := fun {_V _W _ _ _ _ _ _ u v} _ _ e he ↦ ?_
      one := ?_
      vanish_Jp := ?_
      add := fun _ _ ↦ ?_
      mul := fun {_V _W _ _ _ _ _ _ u v} hu hv ↦ ?_ }
  · have hsub : ∀ x, e ((u - 1) x) = (v - 1) (e x) := fun x ↦ by
      simp [he]
    ext
    · exact congrArg Nat.cast (bottomLayerEquiv (u - 1) (v - 1) e hsub 1).finrank_eq
    · exact congrArg Nat.cast (bottomLayerEquiv (u - 1) (v - 1) e hsub 2).finrank_eq
  · ext
    · simp only [SVecK0.one_even, Nat.cast_eq_one, finrank_bottomLayer_eq_blockCount _ le_rfl,
        blockCount_jordanBlock K one_pos 1, ↓reduceIte]
    · simp only [SVecK0.one_odd, Nat.cast_eq_zero,
        finrank_bottomLayer_eq_blockCount _ (by decide : 1 ≤ 2),
        blockCount_jordanBlock K one_pos 2, OfNat.ofNat_ne_one, ↓reduceIte]
  · ext
    · simp only [SVecK0.zero_even, Nat.cast_eq_zero, finrank_bottomLayer_eq_blockCount _ le_rfl,
        blockCount_jordanBlock K (by decide : 0 < 3) 1, OfNat.one_ne_ofNat, ↓reduceIte]
    · simp only [SVecK0.zero_odd, Nat.cast_eq_zero,
        finrank_bottomLayer_eq_blockCount _ (by decide : 1 ≤ 2),
        blockCount_jordanBlock K (by decide : 0 < 3) 2, Nat.reduceEqDiff, ↓reduceIte]
  · ext
    · simp only [SVecK0.add_even, finrank_bottomLayer_eq_blockCount _ le_rfl, blockCount_prodMap,
        Nat.cast_add]
    · simp only [SVecK0.add_odd, finrank_bottomLayer_eq_blockCount _ (by decide : 1 ≤ 2),
        blockCount_prodMap, Nat.cast_add]
  · have htd : TensorProduct.map u v - 1 = tensorDiff (u - 1) (v - 1) := by
      have h1 := one_add_tensorDiff (u - 1) (v - 1)
      simp only [add_sub_cancel] at h1
      rw [← h1, add_sub_cancel_left]
    rw [htd]
    ext
    · rw [← (ver3TensorEquiv₁ hu hv).finrank_eq, Module.finrank_prod, Module.finrank_tensorProduct,
        Module.finrank_tensorProduct]
      push_cast; rfl
    · rw [← (ver3TensorEquiv₂ hu hv).finrank_eq, Module.finrank_prod, Module.finrank_tensorProduct,
        Module.finrank_tensorProduct]
      push_cast; rfl

end VerChebyshevAndFusionObstruction

/-! ### 2. Exact `Ver_p` Clebsch–Gordan Rule and Non-Pointedness for `p ≥ 5` -/

section VerPClebschGordanAndNonPointedness

variable {K : Type*} [Field K]

/-- **Exact `Ver_p` Truncated Clebsch–Gordan Fusion Rule**:
for every prime `p`, field `K` with `[CharP K p]`, and `1 ≤ a, b, c < p`, the multiplicity of
`J_c` in `J_a ⊗ J_b` is `1` iff `|a - b| + 1 ≤ c ≤ min(a + b - 1, 2p - 1 - a - b)` and
`a + b + c` is odd, and `0` otherwise. -/
theorem verP_clebsch_gordan (p : ℕ) [Fact p.Prime] [CharP K p]
    {a b c : ℕ} (ha1 : 1 ≤ a) (hap : a < p) (hb1 : 1 ≤ b) (hbp : b < p)
    (hc1 : 1 ≤ c) (hcp : c < p) :
    blockCount (TensorProduct.map (jordanBlock K a) (jordanBlock K b)) c =
      if b + 1 ≤ a + c ∧ a + c ≤ 2 * p - 1 - b ∧ a + 1 ≤ b + c ∧ c + 1 ≤ a + b ∧
          (a + b + c) % 2 = 1 then 1 else 0 := by
  have hp : p.Prime := Fact.out
  let cg : ℕ → ℕ → ℕ := fun a' c' ↦
    if b + 1 ≤ a' + c' ∧ a' + c' ≤ 2 * p - 1 - b ∧ a' + 1 ≤ b + c' ∧ c' + 1 ≤ a' + b ∧
        (a' + b + c') % 2 = 1 then 1 else 0
  change blockCount (TensorProduct.map (jordanBlock K a) (jordanBlock K b)) c = cg a c
  have hstep_ind : ∀ k, k + 1 < p →
      (∀ c', 1 ≤ c' → c' < p →
        blockCount (TensorProduct.map (jordanBlock K (k + 1)) (jordanBlock K b)) c' =
          cg (k + 1) c') ∧
      (k + 2 < p → ∀ c', 1 ≤ c' → c' < p →
        blockCount (TensorProduct.map (jordanBlock K (k + 2)) (jordanBlock K b)) c' =
          cg (k + 2) c') := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨fun c' hc1' hcp' ↦ ?_, fun hp2 c' hc1' hcp' ↦ ?_⟩
      · rw [blockCount_tensor_jordanBlock_one_left, blockCount_jordanBlock K hb1 c']
        dsimp only [cg]
        by_cases hcb : c' = b
        · have hcnd : b + 1 ≤ 1 + b ∧ 1 + b ≤ 2 * p - 1 - b ∧ 1 + 1 ≤ b + b ∧
              b + 1 ≤ 1 + b ∧ (1 + b + b) % 2 = 1 := by omega
          simp only [hcb, hcnd, and_self, ↓reduceIte]
        · have hnot : ¬ (b + 1 ≤ 1 + c' ∧ 1 + c' ≤ 2 * p - 1 - b ∧ 1 + 1 ≤ b + c' ∧
              c' + 1 ≤ 1 + b ∧ (1 + b + c') % 2 = 1) := by omega
          simp only [hcb, hnot, ↓reduceIte]
      · rw [blockCount_tensor_jordanBlock_two_le_prime p hb1 (by omega) c']
        have hne : b ≠ p := by omega
        simp only [hne, ↓reduceIte]
        dsimp only [cg]
        by_cases h1 : c' = b + 1
        · have h2 : ¬ (2 ≤ b ∧ b + 1 = b - 1) := by omega
          have hcnd : b + 1 ≤ 2 + (b + 1) ∧ 2 + (b + 1) ≤ 2 * p - 1 - b ∧
              2 + 1 ≤ b + (b + 1) ∧ b + 1 + 1 ≤ 2 + b ∧ (2 + b + (b + 1)) % 2 = 1 := by omega
          simp only [h1, h2, hcnd, and_self, ↓reduceIte, add_zero]
        · by_cases h2 : 2 ≤ b ∧ c' = b - 1
          · have h1' : b - 1 ≠ b + 1 := by omega
            have hcnd : b + 1 ≤ 2 + (b - 1) ∧ 2 + (b - 1) ≤ 2 * p - 1 - b ∧
                2 + 1 ≤ b + (b - 1) ∧ b - 1 + 1 ≤ 2 + b ∧ (2 + b + (b - 1)) % 2 = 1 := by omega
            rw [h2.2]
            simp only [h1', h2.1, and_self, hcnd, ↓reduceIte, zero_add]
          · have hnot : ¬ (b + 1 ≤ 2 + c' ∧ 2 + c' ≤ 2 * p - 1 - b ∧ 2 + 1 ≤ b + c' ∧
                c' + 1 ≤ 2 + b ∧ (2 + b + c') % 2 = 1) := by omega
            simp only [h1, h2, hnot, ↓reduceIte, add_zero]
    | succ k ih =>
      intro hk1
      have hprev := ih (by omega)
      refine ⟨hprev.2 hk1, fun hk2 c' hc1' hcp' ↦ ?_⟩
      have hpow_2 : (jordanBlock K 2 - 1) ^ p = 0 := by
        rw [jordanBlock_sub_one]; exact shift_pow_eq_zero_of_le K hp.two_le
      have hpow_k2 : (jordanBlock K (k + 2) - 1) ^ p = 0 := by
        rw [jordanBlock_sub_one]; exact shift_pow_eq_zero_of_le K (by omega)
      have hpow_b : (jordanBlock K b - 1) ^ p = 0 := by
        rw [jordanBlock_sub_one]; exact shift_pow_eq_zero_of_le K (by omega)
      have htd_2k2 : (TensorProduct.map (jordanBlock K 2) (jordanBlock K (k + 2)) - 1) ^ p = 0 := by
        have h1 := one_add_tensorDiff (jordanBlock K 2 - 1) (jordanBlock K (k + 2) - 1)
        simp only [add_sub_cancel] at h1
        rw [show TensorProduct.map (jordanBlock K 2) (jordanBlock K (k + 2)) - 1 =
            tensorDiff (jordanBlock K 2 - 1) (jordanBlock K (k + 2) - 1) by
          rw [← h1, add_sub_cancel_left]]
        exact tensorDiff_pow_prime p hpow_2 hpow_k2
      have htd_k2b : (TensorProduct.map (jordanBlock K (k + 2)) (jordanBlock K b) - 1) ^ p = 0 := by
        have h1 := one_add_tensorDiff (jordanBlock K (k + 2) - 1) (jordanBlock K b - 1)
        simp only [add_sub_cancel] at h1
        rw [show TensorProduct.map (jordanBlock K (k + 2)) (jordanBlock K b) - 1 =
            tensorDiff (jordanBlock K (k + 2) - 1) (jordanBlock K b - 1) by
          rw [← h1, add_sub_cancel_left]]
        exact tensorDiff_pow_prime p hpow_k2 hpow_b
      have hcongr_2a : ∀ d,
          blockCount (TensorProduct.map (jordanBlock K 2) (jordanBlock K (k + 2))) d =
          blockCount (LinearMap.prodMap (jordanBlock K (k + 3)) (jordanBlock K (k + 1))) d := by
        intro d
        rw [blockCount_tensor_jordanBlock_two_le_prime p (by omega : 1 ≤ k + 2) (by omega) d,
          blockCount_prodMap,
          blockCount_jordanBlock K (by omega : 0 < k + 3) d,
          blockCount_jordanBlock K (by omega : 0 < k + 1) d]
        have hne : k + 2 ≠ p := by omega
        simp [hne]
      have hleft_eq : blockCount (TensorProduct.map (jordanBlock K 2)
            (TensorProduct.map (jordanBlock K (k + 2)) (jordanBlock K b))) c' =
          blockCount (TensorProduct.map (jordanBlock K (k + 3)) (jordanBlock K b)) c' +
          blockCount (TensorProduct.map (jordanBlock K (k + 1)) (jordanBlock K b)) c' := by
        have hassoc : blockCount (TensorProduct.map (jordanBlock K 2)
              (TensorProduct.map (jordanBlock K (k + 2)) (jordanBlock K b))) c' =
            blockCount (TensorProduct.map
              (TensorProduct.map (jordanBlock K 2) (jordanBlock K (k + 2)))
              (jordanBlock K b)) c' :=
          blockCount_conj' _ _ (TensorProduct.assoc K _ _ _).symm (fun z ↦ by
            induction z using TensorProduct.inductionOn with
            | tmul x yz =>
              induction yz using TensorProduct.inductionOn with
              | tmul y z' => simp
              | add u v hu hv =>
                simp only [TensorProduct.tmul_add, map_add] at hu hv ⊢
                rw [hu, hv]
            | add u v hu hv => simp [map_add, hu, hv]) c'
        rw [hassoc, blockCount_tensor_congr ⟨p, htd_2k2⟩
          (isUnipotent_prodMap (isUnipotent_jordanBlock K (k + 3))
            (isUnipotent_jordanBlock K (k + 1)))
          (isUnipotent_jordanBlock K b) (isUnipotent_jordanBlock K b) hcongr_2a (fun _ ↦ rfl) c',
          blockCount_tensor_prodMap_left]
      obtain ⟨r, m, e, hm_pos, he, hm_card⟩ := exists_piMap_jordanBlock ⟨p, htd_k2b⟩
      have hm_le : ∀ j : Fin r, m j ≤ p := fun j ↦ by
        by_contra hgt
        have h0 := blockCount_eq_zero_of_sub_one_pow_eq_zero htd_k2b (by omega : p < m j)
        rw [hm_card (m j) (hm_pos j)] at h0
        have hpos : 0 < (Finset.univ.filter fun l : Fin r ↦ m l = m j).card :=
          Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, rfl⟩⟩
        omega
      have hright_eq : blockCount (TensorProduct.map (jordanBlock K 2)
            (TensorProduct.map (jordanBlock K (k + 2)) (jordanBlock K b))) c' =
          (if 2 ≤ c' then blockCount (TensorProduct.map (jordanBlock K (k + 2))
            (jordanBlock K b)) (c' - 1) else 0) +
          (if c' + 1 < p then blockCount (TensorProduct.map (jordanBlock K (k + 2))
            (jordanBlock K b)) (c' + 1) else 0) := by
        rw [blockCount_tensor_conj (f := jordanBlock K 2) (f' := jordanBlock K 2)
            (LinearEquiv.refl K _) e (fun _ ↦ rfl) he c',
          blockCount_tensor_piMap_right]
        have hterm : ∀ j : Fin r,
            blockCount (TensorProduct.map (jordanBlock K 2) (jordanBlock K (m j))) c' =
              (if 2 ≤ c' ∧ m j = c' - 1 then 1 else 0) +
              (if c' + 1 < p ∧ m j = c' + 1 then 1 else 0) := fun j ↦ by
          rw [blockCount_tensor_jordanBlock_two_le_prime p (hm_pos j) (hm_le j) c']
          by_cases hmp : m j = p
          · simp only [hmp, ↓reduceIte, show c' ≠ p by omega]
            have h1 : ¬ (2 ≤ c' ∧ p = c' - 1) := by omega
            have h2 : ¬ (c' + 1 < p ∧ p = c' + 1) := by omega
            simp [h1, h2]
          · simp only [hmp, ↓reduceIte]
            have hm_lt : m j < p := by have := hm_le j; omega
            have hm_ge : 1 ≤ m j := hm_pos j
            split_ifs <;> omega
        simp_rw [hterm, Finset.sum_add_distrib]
        congr 1
        · by_cases hc2 : 2 ≤ c'
          · simp only [hc2, ↓reduceIte, hm_card (c' - 1) (by omega), Finset.card_filter]
            exact Finset.sum_congr rfl fun j _ ↦ by simp only [true_and]
          · simp only [hc2, ↓reduceIte]
            exact Finset.sum_eq_zero fun j _ ↦ by simp only [false_and, ↓reduceIte]
        · by_cases hcp1 : c' + 1 < p
          · simp only [hcp1, ↓reduceIte, hm_card (c' + 1) (by omega), Finset.card_filter]
            exact Finset.sum_congr rfl fun j _ ↦ by simp only [true_and]
          · simp only [hcp1, ↓reduceIte]
            exact Finset.sum_eq_zero fun j _ ↦ by simp only [false_and, ↓reduceIte]
      have hcomb : blockCount (TensorProduct.map (jordanBlock K (k + 3)) (jordanBlock K b)) c' +
            cg (k + 1) c' =
          (if 2 ≤ c' then cg (k + 2) (c' - 1) else 0) +
          (if c' + 1 < p then cg (k + 2) (c' + 1) else 0) := by
        rw [← hprev.1 c' hc1' hcp', ← hleft_eq, hright_eq]
        congr 1
        · split_ifs with hc2
          · exact hprev.2 hk1 (c' - 1) (by omega) (by omega)
          · rfl
        · split_ifs with hcp1
          · exact hprev.2 hk1 (c' + 1) (by omega) hcp1
          · rfl
      have hcg_rec : cg (k + 3) c' + cg (k + 1) c' =
          (if 2 ≤ c' then cg (k + 2) (c' - 1) else 0) +
          (if c' + 1 < p then cg (k + 2) (c' + 1) else 0) := by
        dsimp only [cg]
        split_ifs <;> omega
      rw [show k + 1 + 2 = k + 3 by omega]
      omega
  have hres := (hstep_ind (a - 1) (by omega)).1 c hc1 hcp
  rwa [Nat.sub_add_cancel ha1] at hres

/-- **Non-Pointedness Barrier (`barrier_verP_nonpointed_intermediate`)**:
for every odd prime `p ≥ 5`, every field `K` of characteristic `p`, and every intermediate simple
object `2 ≤ c ≤ p - 2` of `Ver_p`, `J_c ⊗ J_c` has **both** `J_1` and `J_3` with multiplicity `1`
(so `dim F_1 = 1` and `dim F_3 = 1` simultaneously, and no intermediate `L_c` is invertible in
`Ver_p`). -/
theorem barrier_verP_nonpointed_intermediate (p : ℕ) [Fact p.Prime] [CharP K p] (hp5 : 5 ≤ p)
    {c : ℕ} (hc2 : 2 ≤ c) (hcp2 : c ≤ p - 2) :
    blockCount (TensorProduct.map (jordanBlock K c) (jordanBlock K c)) 1 = 1 ∧
    blockCount (TensorProduct.map (jordanBlock K c) (jordanBlock K c)) 3 = 1 ∧
    finrank K (BottomLayer (TensorProduct.map (jordanBlock K c) (jordanBlock K c) - 1) 1) = 1 ∧
    finrank K (BottomLayer (TensorProduct.map (jordanBlock K c) (jordanBlock K c) - 1) 3) = 1 := by
  have h1 : blockCount (TensorProduct.map (jordanBlock K c) (jordanBlock K c)) 1 = 1 := by
    rw [verP_clebsch_gordan p (by omega) (by omega) (by omega) (by omega) le_rfl (by omega)]
    simp [show c + 1 ≤ c + 1 ∧ c + 1 ≤ 2 * p - 1 - c ∧ 1 + 1 ≤ c + c ∧ (c + c + 1) % 2 = 1 by
      omega]
  have h3 : blockCount (TensorProduct.map (jordanBlock K c) (jordanBlock K c)) 3 = 1 := by
    rw [verP_clebsch_gordan p (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
    simp [show c + 1 ≤ c + 3 ∧ c + 3 ≤ 2 * p - 1 - c ∧ 3 + 1 ≤ c + c ∧ (c + c + 3) % 2 = 1 by
      omega]
  refine ⟨h1, h3, ?_, ?_⟩
  · rwa [finrank_bottomLayer_eq_blockCount _ le_rfl]
  · rwa [finrank_bottomLayer_eq_blockCount _ (by omega : 1 ≤ 3)]

/-- Total non-free `P`-layer dimension `∑_{c = 1}^{p - 1} dim F_c(u - 1)`. -/
noncomputable def nonFreeLayerDim (K : Type*) [Field K] {V : Type*} [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (p : ℕ) (u : Module.End K V) : ℕ :=
  ∑ c ∈ Finset.Icc 1 (p - 1), finrank K (BottomLayer (u - 1) c)

/-- **Non-Multiplicativity of Non-Free Layer Dimension (`p ≥ 5`)**:
for every prime `p ≥ 5`, `nonFreeLayerDim K p (J_2 ⊗ J_2) = 2 ≠ 1 = nonFreeLayerDim K p J_2 ^ 2`
(contrasting `p = 3`, where `1 = 1 * 1` via `Ver_3 ≃ sVec_K`). -/
theorem barrier_verP_nonFreeLayerDim_not_mult (p : ℕ) [Fact p.Prime] [CharP K p] (hp5 : 5 ≤ p) :
    nonFreeLayerDim K p (jordanBlock K 2) = 1 ∧
    nonFreeLayerDim K p (TensorProduct.map (jordanBlock K 2) (jordanBlock K 2)) = 2 ∧
    nonFreeLayerDim K p (TensorProduct.map (jordanBlock K 2) (jordanBlock K 2)) ≠
      nonFreeLayerDim K p (jordanBlock K 2) * nonFreeLayerDim K p (jordanBlock K 2) := by
  have hJ2 : nonFreeLayerDim K p (jordanBlock K 2) = 1 := by
    rw [nonFreeLayerDim, Finset.sum_eq_single 2]
    · rw [finrank_bottomLayer_eq_blockCount _ (by decide : 1 ≤ 2),
        blockCount_jordanBlock K (by decide : 0 < 2) 2]
      simp
    · intro c hc hc2
      rw [finrank_bottomLayer_eq_blockCount _ (Finset.mem_Icc.mp hc).1,
        blockCount_jordanBlock K (by decide : 0 < 2) c]
      simp [hc2]
    · intro hnot; exact absurd (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) hnot
  have hJ22 : nonFreeLayerDim K p (TensorProduct.map (jordanBlock K 2) (jordanBlock K 2)) = 2 := by
    have hsplit : Finset.Icc 1 (p - 1) =
        insert 1 (insert 3 ((Finset.Icc 1 (p - 1)).filter fun c ↦ c ≠ 1 ∧ c ≠ 3)) := by
      ext c; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_filter]; omega
    rw [nonFreeLayerDim, hsplit, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
    have hrest : ∑ c ∈ (Finset.Icc 1 (p - 1)).filter (fun c ↦ c ≠ 1 ∧ c ≠ 3),
        finrank K (BottomLayer (TensorProduct.map (jordanBlock K 2) (jordanBlock K 2) - 1) c) = 0 :=
      Finset.sum_eq_zero fun c hc ↦ by
        rw [Finset.mem_filter] at hc
        rw [finrank_bottomLayer_eq_blockCount _ (Finset.mem_Icc.mp hc.1).1,
          blockCount_tensor_jordanBlock_two_le_prime p (by decide) (by omega) c]
        have h2p : (2 : ℕ) ≠ p := by omega
        simp [h2p, hc.2.1, hc.2.2]
    have h13 := barrier_verP_nonpointed_intermediate (K := K) p hp5 le_rfl (by omega : 2 ≤ p - 2)
    rw [hrest, add_zero, h13.2.2.1, h13.2.2.2]
  exact ⟨hJ2, hJ22, by rw [hJ2, hJ22]; decide⟩

/-- Sharp `p = 3` contrast: `nonFreeLayerDim K 3 (J_2 ⊗ J_2) = 1 = 1 * 1`. -/
theorem ver3_nonFreeLayerDim_J2_mul [CharP K 3] :
    nonFreeLayerDim K 3 (jordanBlock K 2) = 1 ∧
    nonFreeLayerDim K 3 (TensorProduct.map (jordanBlock K 2) (jordanBlock K 2)) = 1 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hIcc : Finset.Icc 1 (3 - 1) = {1, 2} := by decide
  constructor
  · rw [nonFreeLayerDim, hIcc, Finset.sum_pair (by decide : (1 : ℕ) ≠ 2),
      finrank_bottomLayer_eq_blockCount _ le_rfl,
      finrank_bottomLayer_eq_blockCount _ (by decide : 1 ≤ 2),
      blockCount_jordanBlock K (by decide : 0 < 2) 1,
      blockCount_jordanBlock K (by decide : 0 < 2) 2]
    simp
  · rw [nonFreeLayerDim, hIcc, Finset.sum_pair (by decide : (1 : ℕ) ≠ 2),
      finrank_bottomLayer_eq_blockCount _ le_rfl,
      finrank_bottomLayer_eq_blockCount _ (by decide : 1 ≤ 2),
      blockCount_tensor_jordanBlock_two_le_prime 3 (by decide) (by decide) 1,
      blockCount_tensor_jordanBlock_two_le_prime 3 (by decide) (by decide) 2]
    simp

end VerPClebschGordanAndNonPointedness

/-! ### 3. Failure of `(TS)` Single-Layer Concentration for Intermediate Blocks `2 ≤ c ≤ p - 2` -/

section TSFailureIntermediate

variable {K : Type*} [Field K]

private noncomputable def twoTensorEquivProd (c : ℕ) :
    ((Fin 2 → K) ⊗[K] (Fin c → K)) ≃ₗ[K] ((Fin c → K) × (Fin c → K)) :=
  LinearEquiv.ofLinearMap
    (TensorProduct.lift (LinearMap.mk₂ K (fun (u : Fin 2 → K) (v : Fin c → K) ↦ (u 0 • v, u 1 • v))
      (fun u₁ u₂ v ↦ by ext i <;> simp <;> ring)
      (fun r u v ↦ by ext i <;> simp <;> ring)
      (fun u v₁ v₂ ↦ by ext i <;> simp <;> ring)
      (fun r u v ↦ by ext i <;> simp <;> ring)))
    { toFun := fun p ↦ (Pi.single 0 (1 : K)) ⊗ₜ[K] p.1 + (Pi.single 1 (1 : K)) ⊗ₜ[K] p.2
      map_add' := fun p q ↦ by
        simp only [Prod.fst_add, Prod.snd_add, TensorProduct.tmul_add]
        abel
      map_smul' := fun r p ↦ by
        simp only [Prod.smul_fst, Prod.smul_snd, RingHom.id_apply, smul_add,
          TensorProduct.tmul_smul] }
    (by
      apply LinearMap.ext; rintro ⟨v₁, v₂⟩
      ext i <;> simp)
    (by
      apply TensorProduct.ext'; intro u v
      have hu : u = u 0 • Pi.single 0 (1 : K) + u 1 • Pi.single 1 (1 : K) := by
        funext i; fin_cases i <;> simp
      conv_rhs => rw [hu]
      simp [TensorProduct.add_tmul, TensorProduct.smul_tmul'])

private lemma twoTensorEquivProd_map (c : ℕ) (z : (Fin 2 → K) ⊗[K] (Fin c → K)) :
    twoTensorEquivProd (K := K) c ((1 + LinearMap.lTensor (Fin 2 → K) (shift K c)) z) =
      LinearMap.prodMap (jordanBlock K c) (jordanBlock K c) (twoTensorEquivProd c z) := by
  induction z using TensorProduct.inductionOn with
  | tmul u v =>
    ext i <;>
      simp [twoTensorEquivProd, jordanBlock, smul_add]
  | add x y hx hy => rw [map_add, map_add, hx, hy, ← map_add, ← map_add]

private lemma blockCount_extMap_two_twoTensor (c d : ℕ) :
    blockCount (extMap 2 (1 + LinearMap.lTensor (Fin 2 → K) (shift K c))) d =
      2 * blockCount (extMap 2 (jordanBlock K c)) d +
      blockCount (TensorProduct.map (jordanBlock K c) (jordanBlock K c)) d := by
  have he : ∀ z, extMapLinearEquiv 2 (twoTensorEquivProd (K := K) c)
      (extMap 2 (1 + LinearMap.lTensor (Fin 2 → K) (shift K c)) z) =
      extMap 2 (LinearMap.prodMap (jordanBlock K c) (jordanBlock K c))
        (extMapLinearEquiv 2 (twoTensorEquivProd (K := K) c) z) := fun z ↦ by
    have hcomp : (exteriorPower.map 2 (twoTensorEquivProd (K := K) c).toLinearMap).comp
        (exteriorPower.map 2 (1 + LinearMap.lTensor (Fin 2 → K) (shift K c))) =
        (exteriorPower.map 2 (LinearMap.prodMap (jordanBlock K c) (jordanBlock K c))).comp
        (exteriorPower.map 2 (twoTensorEquivProd (K := K) c).toLinearMap) := by
      rw [← exteriorPower.map_comp, ← exteriorPower.map_comp]
      congr 1; apply LinearMap.ext; exact twoTensorEquivProd_map c
    exact LinearMap.congr_fun hcomp z
  rw [blockCount_conj' _ _ (extMapLinearEquiv 2 (twoTensorEquivProd (K := K) c)) he d,
    blockCount_extMap_prodMap, Fin.sum_univ_three]
  have h11 : blockCount (TensorProduct.map (extMap 1 (jordanBlock K c))
        (extMap 1 (jordanBlock K c))) d =
      blockCount (TensorProduct.map (jordanBlock K c) (jordanBlock K c)) d := by
    let e1 := TensorProduct.congr (exteriorPower.oneEquiv K (Fin c → K))
      (exteriorPower.oneEquiv K (Fin c → K))
    refine blockCount_conj' _ _ e1 (fun z ↦ ?_) d
    induction z using TensorProduct.inductionOn with
    | tmul x y =>
      simp only [e1, TensorProduct.congr_tmul, TensorProduct.map_tmul]
      have h1 : ∀ w : ⋀[K]^1 (Fin c → K), exteriorPower.oneEquiv K (Fin c → K)
          (extMap 1 (jordanBlock K c) w) =
          jordanBlock K c (exteriorPower.oneEquiv K (Fin c → K) w) := by
        intro w
        have hcomp : (exteriorPower.oneEquiv K (Fin c → K)).toLinearMap.comp
            (extMap 1 (jordanBlock K c)) =
            (jordanBlock K c).comp (exteriorPower.oneEquiv K (Fin c → K)).toLinearMap := by
          apply exteriorPower.linearMap_ext; apply AlternatingMap.ext; intro v
          simp [extMap, exteriorPower.map_apply_ιMulti, exteriorPower.oneEquiv]
        exact LinearMap.congr_fun hcomp w
      rw [h1, h1]
    | add u v hu hv => simp [map_add, hu, hv]
  have h02 : blockCount (TensorProduct.map (extMap 0 (jordanBlock K c))
        (extMap 2 (jordanBlock K c))) d =
      blockCount (extMap 2 (jordanBlock K c)) d := by
    let e0 := (TensorProduct.congr (exteriorPower.zeroEquiv K (Fin c → K))
      (LinearEquiv.refl K (⋀[K]^2 (Fin c → K)))).trans (TensorProduct.lid K _)
    refine blockCount_conj' _ _ e0 (fun z ↦ ?_) d
    induction z using TensorProduct.inductionOn with
    | tmul x y =>
      have h0 : extMap 0 (jordanBlock K c) x = x := by
        have hcomp : extMap 0 (jordanBlock K c) = LinearMap.id := by
          apply exteriorPower.linearMap_ext; apply AlternatingMap.ext; intro v
          simp only [LinearMap.compAlternatingMap_apply, LinearMap.id_apply, extMap,
            exteriorPower.map_apply_ιMulti]
          congr 1; funext i; exact Fin.elim0 i
        exact LinearMap.congr_fun hcomp x
      simp [e0, h0]
    | add u v hu hv => simp [map_add, hu, hv]
  have h20 : blockCount (TensorProduct.map (extMap 2 (jordanBlock K c))
        (extMap 0 (jordanBlock K c))) d =
      blockCount (extMap 2 (jordanBlock K c)) d := by
    rw [blockCount_tensor_comm, h02]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Nat.sub_zero, h02, h11, h20]
  omega

/-- **Barrier (`barrier_verP_TS_multiLayer_intermediate`)**:
for every odd prime `p ≥ 5`, every field `K` of characteristic `p`, and every intermediate block
`2 ≤ c ≤ p - 2`, `⋀^2(K^2 ⊠ J_c^P)` has **both** `F_1 ≠ 0` and `F_3 ≠ 0` simultaneously, breaking
the single-layer `(TS)` structure that held for all non-trivial blocks at `p = 3`. -/
theorem barrier_verP_TS_multiLayer_intermediate (p : ℕ) [Fact p.Prime] [CharP K p] (hp5 : 5 ≤ p)
    {c : ℕ} (hc2 : 2 ≤ c) (hcp2 : c ≤ p - 2) :
    1 ≤ finrank K (BottomLayer (extMap 2 (1 + LinearMap.lTensor (Fin 2 → K) (shift K c)) - 1) 1) ∧
    1 ≤ finrank K (BottomLayer (extMap 2 (1 + LinearMap.lTensor (Fin 2 → K) (shift K c)) - 1) 3) :=
  by
  have h13 := barrier_verP_nonpointed_intermediate (K := K) p hp5 hc2 hcp2
  rw [finrank_bottomLayer_eq_blockCount _ le_rfl,
    finrank_bottomLayer_eq_blockCount _ (by decide : 1 ≤ 3),
    blockCount_extMap_two_twoTensor c 1, blockCount_extMap_two_twoTensor c 3, h13.1, h13.2.1]
  omega

/-- **Exact `c = 2` `(TS)` Multi-Layer Witness (`p ≥ 5`)**:
for every odd prime `p ≥ 5` and every field `K` of characteristic `p`, `⋀^2(K^2 ⊠ J_2^P)` has
`dim F_1 = 3` and `dim F_3 = 1` (mixing `S^2(K^2)` in `F_1` with `⋀^2(K^2)` in `F_3`). -/
theorem barrier_verP_TS_multiLayer_J2_exact (p : ℕ) [Fact p.Prime] [CharP K p] (hp5 : 5 ≤ p) :
    finrank K (BottomLayer (extMap 2 (1 + LinearMap.lTensor (Fin 2 → K) (shift K 2)) - 1) 1) = 3 ∧
    finrank K (BottomLayer (extMap 2 (1 + LinearMap.lTensor (Fin 2 → K) (shift K 2)) - 1) 3) = 1 :=
  by
  have h13 := barrier_verP_nonpointed_intermediate (K := K) p hp5 le_rfl (by omega : 2 ≤ p - 2)
  have hdim1 : finrank K (⋀[K]^2 (Fin 2 → K)) = 1 := by
    rw [exteriorPower.finrank_eq, finrank_fin_fun]; decide
  have hunip : IsUnipotent (extMap 2 (jordanBlock K 2)) :=
    isUnipotent_extMap p (isUnipotent_jordanBlock K 2) 2
  have hbc_ext2 : ∀ d, blockCount (extMap 2 (jordanBlock K 2)) d = if d = 1 then 1 else 0 := by
    obtain ⟨m, hm⟩ := hunip
    have hsum := finrank_eq_sum_blockCount_of_pow_eq_zero hm
    rw [hdim1] at hsum
    have hge1 : 1 ≤ m := by
      by_contra h0
      have hm0 : m = 0 := by omega
      subst hm0
      have hI : Finset.Icc 1 0 = ∅ := by decide
      rw [hI, Finset.sum_empty] at hsum; omega
    have hbc_ge2 : ∀ d, 2 ≤ d → blockCount (extMap 2 (jordanBlock K 2)) d = 0 := fun d hd2 ↦ by
      by_cases hdm : d ≤ m
      · have hle : d * blockCount (extMap 2 (jordanBlock K 2)) d ≤
            ∑ j ∈ Finset.Icc 1 m, j * blockCount (extMap 2 (jordanBlock K 2)) j :=
          Finset.single_le_sum (f := fun j ↦ j * blockCount (extMap 2 (jordanBlock K 2)) j)
            (fun _ _ ↦ Nat.zero_le _) (Finset.mem_Icc.mpr ⟨by omega, hdm⟩)
        nlinarith
      · exact blockCount_eq_zero_of_sub_one_pow_eq_zero hm (by omega)
    have hbc1 : blockCount (extMap 2 (jordanBlock K 2)) 1 = 1 := by
      rw [Finset.sum_eq_single 1] at hsum
      · omega
      · intro j hj hj1
        have hj2 : 2 ≤ j := by have := (Finset.mem_Icc.mp hj).1; omega
        rw [hbc_ge2 j hj2, mul_zero]
      · intro hnot; exact absurd (Finset.mem_Icc.mpr ⟨le_rfl, hge1⟩) hnot
    intro d
    rcases eq_or_ne d 0 with rfl | hd0
    · simp [blockCount]
    · rcases eq_or_ne d 1 with rfl | hd1
      · simp [hbc1]
      · simp [hd1, hbc_ge2 d (by omega)]
  rw [finrank_bottomLayer_eq_blockCount _ le_rfl,
    finrank_bottomLayer_eq_blockCount _ (by decide : 1 ≤ 3),
    blockCount_extMap_two_twoTensor 2 1, blockCount_extMap_two_twoTensor 2 3,
    hbc_ext2 1, hbc_ext2 3, h13.1, h13.2.1]
  simp

end TSFailureIntermediate

/-! ### 4. General-`p` `T^p ≃ SymPModFrob` Bridge & Failure of `(TT)` Even at `c = p - 1` -/

section TTFailureAtPSubOne

variable {K : Type*} [Field K]

/-- Canonical `K`-algebra map `K[x_0, …, x_{w - 1}] →ₐ[K] TruncAlg K p (Fin w → K)`. -/
noncomputable def mvPolyToTruncAlg (p w : ℕ) :
    MvPolynomial (Fin w) K →ₐ[K] TruncAlg K p (Fin w → K) :=
  MvPolynomial.aeval fun i : Fin w ↦ TruncAlg.ι K p (Fin w → K) (Pi.single i 1)

lemma mvPolyToTruncAlg_polyAct (p w : ℕ) (u : Module.End K (Fin w → K))
    (f : MvPolynomial (Fin w) K) :
    mvPolyToTruncAlg (K := K) p w (polyAct K u f) =
      TruncAlg.map (p := p) u (mvPolyToTruncAlg p w f) := by
  have hcomp : (mvPolyToTruncAlg (K := K) p w).comp (polyAct K u) =
      (TruncAlg.map (p := p) u).comp (mvPolyToTruncAlg p w) := by
    apply MvPolynomial.algHom_ext; intro i
    simp only [AlgHom.comp_apply, mvPolyToTruncAlg, polyAct, MvPolynomial.aeval_X, map_sum,
      map_smul, TruncAlg.map_ι]
    simp_rw [← map_smul]
    rw [← map_sum]
    congr 1
    funext j
    simp [Finset.sum_apply, Pi.single_apply]
  exact AlgHom.congr_fun hcomp f

lemma mvPolyToTruncAlg_prod_X (p w : ℕ) (m : Fin w →₀ ℕ) :
    mvPolyToTruncAlg (K := K) p w (MvPolynomial.monomial m 1) =
      ∏ i : Fin w, TruncAlg.ι K p (Fin w → K) (Pi.single i 1) ^ m i := by
  rw [MvPolynomial.monomial_eq, map_one, one_mul, map_finsuppProd,
    Finsupp.prod_fintype _ _ (fun _ ↦ by simp)]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  simp [mvPolyToTruncAlg]

private lemma truncSym_pow_ι_mem (p : ℕ) {M : Type*} [AddCommGroup M] [Module K M]
    (v : M) (k : ℕ) : TruncAlg.ι K p M v ^ k ∈ TruncSym K p M k := by
  induction k with
  | zero => rw [pow_zero]; exact TruncSym.one_mem (K := K) (p := p) (M := M)
  | succ k ih =>
    rw [pow_succ, show k + 1 = k + 1 from rfl]
    exact TruncSym.mul_mem ih (TruncSym.ι_mem (p := p) v)

lemma mvPolyToTruncAlg_mem_truncSym (p w d : ℕ) (g : PolyDeg K w d) :
    mvPolyToTruncAlg (K := K) p w g.1 ∈ TruncSym K p (Fin w → K) d := by
  rw [g.1.as_sum, map_sum]
  refine Submodule.sum_mem _ fun m hm ↦ ?_
  have hdeg : Finsupp.weight 1 m = d := g.2 (MvPolynomial.mem_support_iff.mp hm)
  rw [show MvPolynomial.monomial m (g.1.coeff m) =
      g.1.coeff m • MvPolynomial.monomial m 1 by simp [MvPolynomial.smul_monomial],
    map_smul, mvPolyToTruncAlg_prod_X]
  refine Submodule.smul_mem _ _ ?_
  have hsum : ∑ i : Fin w, m i = d := by
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using hdeg
  rw [← hsum]
  have hprod : ∀ s : Finset (Fin w),
      (∏ i ∈ s, TruncAlg.ι K p (Fin w → K) (Pi.single i 1) ^ m i) ∈
        TruncSym K p (Fin w → K) (∑ i ∈ s, m i) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.prod_empty, Finset.sum_empty]
      exact TruncSym.one_mem
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha]
      exact TruncSym.mul_mem (truncSym_pow_ι_mem p _ (m a)) ih
  exact hprod Finset.univ

lemma mvPolyToTruncAlg_frobSub_eq_zero (p w : ℕ) (g : PolyDeg K w p)
    (hg : g ∈ frobSub K w p) :
    mvPolyToTruncAlg (K := K) p w g.1 = 0 := by
  rw [frobSub_eq_range_frobEmb] at hg
  obtain ⟨v, rfl⟩ := hg
  change mvPolyToTruncAlg p w (∑ i : Fin w, v i • (MvPolynomial.X i : MvPolynomial (Fin w) K) ^ p) =
    0
  rw [map_sum]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [map_smul, map_pow, mvPolyToTruncAlg, MvPolynomial.aeval_X, TruncAlg.ι_pow_p, smul_zero]

noncomputable def truncSymPrimeMap (p : ℕ) [Fact p.Prime] [CharP K p] (w : ℕ) :
    SymPModFrob K w p →ₗ[K] TruncSym K p (Fin w → K) p :=
  Submodule.liftQ (frobSub K w p)
    { toFun := fun g ↦ ⟨mvPolyToTruncAlg p w g.1, mvPolyToTruncAlg_mem_truncSym p w p g⟩
      map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _)
      map_smul' := fun _ _ ↦ Subtype.ext (map_smul _ _ _) }
    fun g hg ↦ LinearMap.mem_ker.mpr (Subtype.ext (mvPolyToTruncAlg_frobSub_eq_zero p w g hg))

lemma truncSymPrimeMap_bijective (p : ℕ) [Fact p.Prime] [CharP K p] (w : ℕ) :
    Function.Bijective (truncSymPrimeMap (K := K) p w) := by
  let b := Pi.basisFun K (Fin w)
  constructor
  · rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro z hz
    rcases Submodule.Quotient.mk_surjective _ z with ⟨g, rfl⟩
    rw [Submodule.Quotient.mk_eq_zero, frobSub_eq_range_frobEmb]
    have hg0 : mvPolyToTruncAlg p w g.1 = 0 := congrArg Subtype.val (LinearMap.mem_ker.mp hz)
    have hcoord : ∀ α : Fin w → Fin p,
        g.1.coeff (Finsupp.equivFunOnFinite.symm fun i ↦ (α i).1) = 0 := fun α ↦ by
      have h0 := congrArg (fun x ↦ truncAlgCoordEquiv p b x α) hg0
      rw [map_zero, Pi.zero_apply] at h0
      rw [g.1.as_sum, map_sum, map_sum, Finset.sum_apply] at h0
      have hterm : ∀ m ∈ g.1.support,
          truncAlgCoordEquiv p b (mvPolyToTruncAlg p w (MvPolynomial.monomial m (g.1.coeff m)))
            α =
            if m = Finsupp.equivFunOnFinite.symm (fun i ↦ (α i).1) then g.1.coeff m else 0 := by
        intro m _
        rw [show MvPolynomial.monomial m (g.1.coeff m) =
            g.1.coeff m • MvPolynomial.monomial m 1 by simp [MvPolynomial.smul_monomial],
          map_smul, map_smul, Pi.smul_apply, mvPolyToTruncAlg_prod_X]
        by_cases hlt : ∀ i : Fin w, m i < p
        · let β : Fin w → Fin p := fun i ↦ ⟨m i, hlt i⟩
          have hprod : (∏ i : Fin w, TruncAlg.ι K p (Fin w → K) (Pi.single i 1) ^ m i) =
              ∏ i : Fin w, TruncAlg.ι K p (Fin w → K) (b i) ^ (β i).1 :=
            Finset.prod_congr rfl fun i _ ↦ by simp [b, β]
          rw [hprod, truncAlgCoordEquiv_prod_ι, Pi.single_apply]
          have hiff : α = β ↔ m = Finsupp.equivFunOnFinite.symm (fun i ↦ (α i).1) := by
            constructor
            · rintro rfl; ext i; rfl
            · intro hm; funext i; apply Fin.ext
              have := DFunLike.congr_fun hm i; exact this.symm
          by_cases hEq : α = β
          · simp [hEq, hiff.mp hEq]
          · simp [hEq, mt hiff.mpr hEq]
        · push Not at hlt
          obtain ⟨i₀, hi₀⟩ := hlt
          have hprod0 : (∏ i : Fin w, TruncAlg.ι K p (Fin w → K) (Pi.single i 1) ^ m i) = 0 := by
            refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
            rw [show m i₀ = p + (m i₀ - p) by omega, pow_add, TruncAlg.ι_pow_p, zero_mul]
          have hne : m ≠ Finsupp.equivFunOnFinite.symm (fun i ↦ (α i).1) := fun hm ↦ by
            have hval := DFunLike.congr_fun hm i₀
            have : m i₀ = (α i₀).1 := hval
            have := (α i₀).2; omega
          rw [hprod0, map_zero, Pi.zero_apply, smul_zero]
          simp only [hne, ↓reduceIte]
      rw [Finset.sum_congr rfl hterm] at h0
      by_cases hmem : Finsupp.equivFunOnFinite.symm (fun i ↦ (α i).1) ∈ g.1.support
      · rw [Finset.sum_ite_eq' _ _ (fun _ ↦ g.1.coeff _)] at h0
        simpa [hmem] using h0
      · exact MvPolynomial.notMem_support_iff.mp hmem
    refine ⟨fun i ↦ g.1.coeff (Finsupp.single i p), Subtype.ext ?_⟩
    apply MvPolynomial.ext; intro m
    change (∑ i : Fin w, g.1.coeff (Finsupp.single i p) •
      (MvPolynomial.X i : MvPolynomial (Fin w) K) ^ p).coeff m = g.1.coeff m
    rw [MvPolynomial.coeff_sum]
    by_cases hmem : m ∈ g.1.support
    · have hdeg : ∑ i : Fin w, m i = p := by
        have := g.2 (MvPolynomial.mem_support_iff.mp hmem)
        simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using this
      by_cases hlt : ∀ i : Fin w, m i < p
      · have h0 := hcoord (fun i ↦ ⟨m i, hlt i⟩)
        have hmEq : Finsupp.equivFunOnFinite.symm (fun i ↦ m i) = m := by ext i; rfl
        rw [hmEq] at h0
        exact absurd h0 (MvPolynomial.mem_support_iff.mp hmem)
      · push Not at hlt
        obtain ⟨i₀, hi₀⟩ := hlt
        have hmi0 : m i₀ = p := by
          have hle : m i₀ ≤ ∑ i : Fin w, m i :=
            Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i₀)
          omega
        have hother : ∀ i : Fin w, i ≠ i₀ → m i = 0 := fun i hi ↦ by
          have h2 : m i + m i₀ ≤ ∑ j : Fin w, m j := by
            rw [← Finset.sum_pair hi]
            exact Finset.sum_le_sum_of_subset (fun _ _ ↦ Finset.mem_univ _)
          omega
        have hm_single : m = Finsupp.single i₀ p := by
          ext i
          by_cases hi : i = i₀
          · subst hi; simp [hmi0]
          · simp [hi, hother i hi]
        subst hm_single
        rw [Finset.sum_eq_single i₀]
        · rw [MvPolynomial.coeff_smul, MvPolynomial.X_pow_eq_monomial,
            MvPolynomial.coeff_monomial]
          simp
        · intro i _ hi
          have hne : Finsupp.single i p ≠ Finsupp.single i₀ p := fun hEq ↦ by
            have hp_pos : 0 < p := (Fact.out : p.Prime).pos
            have hval := DFunLike.congr_fun hEq i
            simp [hi, hp_pos.ne'] at hval
          rw [MvPolynomial.coeff_smul, MvPolynomial.X_pow_eq_monomial,
            MvPolynomial.coeff_monomial]
          simp only [hne, ↓reduceIte, smul_zero]
        · intro hnot; exact absurd (Finset.mem_univ i₀) hnot
    · have hgm0 : g.1.coeff m = 0 := MvPolynomial.notMem_support_iff.mp hmem
      rw [hgm0]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [MvPolynomial.coeff_smul, MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial]
      split_ifs with hEq
      · subst hEq; simp [hgm0]
      · simp
  · intro y
    let cFun : MonIdxTrunc (Fin w) p p → K := truncSymCoordEquiv p p b y
    let fPoly : MvPolynomial (Fin w) K :=
      ∑ α : MonIdxTrunc (Fin w) p p,
        cFun α • MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun i ↦ (α.1 i).1) 1
    have hf_hom : fPoly ∈ MvPolynomial.homogeneousSubmodule (Fin w) K p := by
      refine Submodule.sum_mem _ fun α _ ↦ Submodule.smul_mem _ _ ?_
      change (MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun i ↦ (α.1 i).1)
        (1 : K)).IsHomogeneous p
      refine MvPolynomial.isHomogeneous_monomial (1 : K) ?_
      rw [Finsupp.degree_apply,
        Finset.sum_subset (Finset.subset_univ _) (fun i _ hi ↦ Finsupp.notMem_support_iff.mp hi)]
      exact α.2
    refine ⟨Submodule.Quotient.mk ⟨fPoly, hf_hom⟩, ?_⟩
    apply (truncSymCoordEquiv p p b).injective
    funext α
    have hraw : truncSymPrimeMap p w (Submodule.Quotient.mk ⟨fPoly, hf_hom⟩) =
        ∑ β : MonIdxTrunc (Fin w) p p,
          cFun β • (truncSymCoordEquiv p p b).symm (Pi.single β 1) := by
      apply Subtype.ext
      change mvPolyToTruncAlg p w fPoly = _
      simp only [fPoly, map_sum, map_smul, mvPolyToTruncAlg_prod_X,
        AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, truncSymCoordEquiv_symm_single]
      refine Finset.sum_congr rfl fun β _ ↦ ?_
      congr 1
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      simp [b]
    rw [hraw, map_sum, Finset.sum_apply]
    rw [Finset.sum_eq_single α]
    · simp [cFun]
    · intro β _ hβα; simp [Pi.single_eq_of_ne (Ne.symm hβα)]
    · intro hnot; exact absurd (Finset.mem_univ α) hnot

/-- **General-`p` Bridge Isomorphism (`truncSymPrimeEquivSymPModFrob`)**:
for every prime `p`, field `K` with `[CharP K p]`, and `w : ℕ`, the degree-`p` truncated symmetric
power `TruncSym K p (Fin w → K) p` is canonically isomorphic to `SymPModFrob K w p = S^p / V^(1)`.
-/
noncomputable def truncSymPrimeEquivSymPModFrob (p : ℕ) [Fact p.Prime] [CharP K p] (w : ℕ) :
    SymPModFrob K w p ≃ₗ[K] TruncSym K p (Fin w → K) p :=
  LinearEquiv.ofBijective (truncSymPrimeMap p w) (truncSymPrimeMap_bijective p w)

lemma truncSymPrimeEquivSymPModFrob_map (p : ℕ) [Fact p.Prime] [CharP K p] (w : ℕ)
    (z : SymPModFrob K w p) :
    truncSymPrimeEquivSymPModFrob (K := K) p w (symPModFrobAct p w z) =
      truncSymMap p p (jordanBlock K w) (truncSymPrimeEquivSymPModFrob p w z) := by
  rcases Submodule.Quotient.mk_surjective _ z with ⟨g, rfl⟩
  apply Subtype.ext
  exact mvPolyToTruncAlg_polyAct p w (jordanBlock K w) g.1

/-- **General-`p` Degree-`p` Truncated Symmetric Power Jordan Type**:
for every odd prime `p`, field `K` of characteristic `p`, `1 ≤ w ≤ p`, and `1 ≤ c < p`,
`blockCount (truncSymMap p p (jordanBlock K w)) c = if c = p + 1 - w then 1 else 0`. -/
theorem blockCount_truncSym_prime_jordanBlock_le_prime (p : ℕ) [Fact p.Prime] [CharP K p]
    (hp_odd : Odd p) {w : ℕ} (hw1 : 1 ≤ w) (hwp : w ≤ p) {c : ℕ} (hc1 : 1 ≤ c) (hcp : c < p) :
    blockCount (truncSymMap p p (jordanBlock K w)) c = if c = p + 1 - w then 1 else 0 := by
  rw [← blockCount_conj' _ _ (truncSymPrimeEquivSymPModFrob (K := K) p w)
    (truncSymPrimeEquivSymPModFrob_map p w) c]
  exact symP_mod_frob_jordanBlock_le_prime p hp_odd hw1 hwp hc1 hcp

private lemma finrank_bottomLayer_truncSym_one_tensor (p : ℕ) [Fact p.Prime] [CharP K p]
    (c b k : ℕ) :
    finrank K (BottomLayer
        (truncSymMap (K := K) p b (1 + LinearMap.lTensor (Fin 1 → K) (shift K c)) - 1) k) =
      finrank K (BottomLayer (truncSymMap (K := K) p b (jordanBlock K c) - 1) k) := by
  let e1 : ((Fin 1 → K) ⊗[K] (Fin c → K)) ≃ₗ[K] (Fin c → K) :=
    (TensorProduct.congr (LinearEquiv.funUnique (Fin 1) K K) (LinearEquiv.refl K _)).trans
      (TensorProduct.lid K (Fin c → K))
  have he1_map : ∀ z, e1 ((1 + LinearMap.lTensor (Fin 1 → K) (shift K c)) z) =
      jordanBlock K c (e1 z) := fun z ↦ by
    induction z using TensorProduct.inductionOn with
    | tmul u v => simp [e1, jordanBlock, map_smul]
    | add x y hx hy => rw [map_add, map_add, hx, hy, ← map_add, ← map_add]
  have heT : ∀ z, truncSymMapLinearEquiv p b e1
      ((truncSymMap p b (1 + LinearMap.lTensor (Fin 1 → K) (shift K c)) - 1) z) =
      (truncSymMap p b (jordanBlock K c) - 1) (truncSymMapLinearEquiv p b e1 z) := fun z ↦ by
    apply Subtype.ext
    simp only [LinearMap.sub_apply, Module.End.one_apply, map_sub, truncSymMapLinearEquiv_coe,
      Submodule.coe_sub, truncSymMap_coe]
    congr 1
    rw [← AlgHom.comp_apply, ← TruncAlg.map_comp, ← AlgHom.comp_apply, ← TruncAlg.map_comp]
    congr 2; apply LinearMap.ext; exact he1_map
  exact (bottomLayerEquiv _ _ (truncSymMapLinearEquiv p b e1) heT k).finrank_eq

/-- **Barrier (`barrier_verP_TT_degree_p_wrong_layer`)**:
for every odd prime `p ≥ 5` and every field `K` of characteristic `p`, even at the invertible block
`c = p - 1`, `T^p(J_1 ⊠ J_{p - 1}^P)` has `dim F_2 = 1` and `dim F_{p - 1} = 0`:
the degree-`p` generator lands in the non-invertible Verlinde object `L_2` rather than `L_{p - 1}`
(only at `p = 3` does `2 = p - 1`, allowing `(TT)` to close onto exterior powers). -/
theorem barrier_verP_TT_degree_p_wrong_layer (p : ℕ) [Fact p.Prime] [CharP K p] (hp5 : 5 ≤ p) :
    finrank K (BottomLayer
        (truncSymMap (K := K) p p (1 + LinearMap.lTensor (Fin 1 → K) (shift K (p - 1))) - 1) 2) =
      1 ∧
    finrank K (BottomLayer
        (truncSymMap (K := K) p p (1 + LinearMap.lTensor (Fin 1 → K) (shift K (p - 1))) - 1)
        (p - 1)) = 0 := by
  have hp_odd : Odd p := (Fact.out : p.Prime).odd_of_ne_two (by omega)
  rw [finrank_bottomLayer_truncSym_one_tensor, finrank_bottomLayer_truncSym_one_tensor,
    finrank_bottomLayer_eq_blockCount _ (by decide : 1 ≤ 2),
    finrank_bottomLayer_eq_blockCount _ (by omega : 1 ≤ p - 1),
    blockCount_truncSym_prime_jordanBlock_le_prime p hp_odd (by omega) (by omega)
      (by decide) (by omega),
    blockCount_truncSym_prime_jordanBlock_le_prime p hp_odd (by omega) (by omega)
      (by omega) (by omega)]
  have h1 : p + 1 - (p - 1) = 2 := by omega
  have h2 : p - 1 ≠ 2 := by omega
  simp [h1, h2]

/-- **Barrier (`barrier_verP_TT_top_degree_exceeds_exterior`)**:
for every odd prime `p ≥ 5` and every field `K` of characteristic `p`, even at `w = 1, c = p - 1`:
1. `(p - 1) ^ 2 > p + 1` (contrasting `p = 3` where `(3 - 1)^2 = 4 = 3 + 1`),
2. `T^{(p - 1)^2}(J_1 ⊠ J_{p - 1}^P)` has `dim F_1 = 1` (non-free!),
3. every `(b₁, b₂)` with `b₁ + p * b₂ = (p - 1) ^ 2` has `⋀^{b₁}(J_1) ⊗ ⋀^{b₂}(J_1) = 0`,
so the char-`3` `(TT)` exterior-power decomposition fails completely for every odd prime `p ≥ 5`. -/
theorem barrier_verP_TT_top_degree_exceeds_exterior (p : ℕ) [Fact p.Prime] [CharP K p]
    (hp5 : 5 ≤ p) :
    p + 1 < (p - 1) ^ 2 ∧
    finrank K (BottomLayer
        (truncSymMap (K := K) p ((p - 1) ^ 2)
          (1 + LinearMap.lTensor (Fin 1 → K) (shift K (p - 1))) - 1) 1) = 1 ∧
    ∀ b₁ b₂ : ℕ, b₁ + p * b₂ = (p - 1) ^ 2 →
      finrank K ((⋀[K]^b₁ (Fin 1 → K)) ⊗[K] (⋀[K]^b₂ (Fin 1 → K))) = 0 := by
  have hp : p.Prime := Fact.out
  have hdeg_gt : p + 1 < (p - 1) ^ 2 := by
    have h4 : 4 ≤ p - 1 := by omega
    have hmul : 4 * (p - 1) ≤ (p - 1) * (p - 1) := Nat.mul_le_mul_right (p - 1) h4
    rw [sq]; omega
  have hdim1 : finrank K (TruncSym K p (Fin (p - 1) → K) ((p - 1) ^ 2)) = 1 := by
    rw [finrank_truncSym_eq p ((p - 1) ^ 2) (Pi.basisFun K (Fin (p - 1)))]
    let αTop : MonIdxTrunc (Fin (p - 1)) p ((p - 1) ^ 2) :=
      ⟨fun _ ↦ ⟨p - 1, by omega⟩, by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, sq]⟩
    refine Fintype.card_eq_one_iff.mpr ⟨αTop, fun α ↦ ?_⟩
    apply Subtype.ext; funext i; apply Fin.ext
    have hle : ∀ j : Fin (p - 1), (α.1 j).1 ≤ p - 1 := fun j ↦ by have := (α.1 j).2; omega
    have hsum : ∑ j : Fin (p - 1), (α.1 j).1 = ∑ _j : Fin (p - 1), (p - 1) := by
      rw [α.2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, sq]
    by_contra hne
    have hlt : (α.1 i).1 < p - 1 := lt_of_le_of_ne (hle i) hne
    have hstrict := Finset.sum_lt_sum (fun j _ ↦ hle j) ⟨i, Finset.mem_univ i, hlt⟩
    omega
  have hF1 : finrank K (BottomLayer
      (truncSymMap (K := K) p ((p - 1) ^ 2)
        (1 + LinearMap.lTensor (Fin 1 → K) (shift K (p - 1))) - 1) 1) = 1 := by
    rw [finrank_bottomLayer_truncSym_one_tensor, finrank_bottomLayer_eq_blockCount _ le_rfl]
    obtain ⟨m, hm⟩ := isUnipotent_truncSymMap (K := K) p (isUnipotent_jordanBlock K (p - 1))
      ((p - 1) ^ 2)
    have hsum := finrank_eq_sum_blockCount_of_pow_eq_zero hm
    rw [hdim1] at hsum
    have hge1 : 1 ≤ m := by
      by_contra h0
      have hm0 : m = 0 := by omega
      subst hm0
      have hI : Finset.Icc 1 0 = ∅ := by decide
      rw [hI, Finset.sum_empty] at hsum; omega
    have hbc_ge2 : ∀ d, 2 ≤ d →
        blockCount (truncSymMap (K := K) p ((p - 1) ^ 2) (jordanBlock K (p - 1))) d = 0 := by
      intro d hd2
      by_cases hdm : d ≤ m
      · have hle : d * blockCount (truncSymMap (K := K) p ((p - 1) ^ 2) (jordanBlock K (p - 1))) d ≤
            ∑ j ∈ Finset.Icc 1 m,
              j * blockCount (truncSymMap (K := K) p ((p - 1) ^ 2) (jordanBlock K (p - 1))) j :=
          Finset.single_le_sum
            (f := fun j ↦ j * blockCount (truncSymMap p ((p - 1) ^ 2) (jordanBlock K (p - 1))) j)
            (fun _ _ ↦ Nat.zero_le _) (Finset.mem_Icc.mpr ⟨by omega, hdm⟩)
        nlinarith
      · exact blockCount_eq_zero_of_sub_one_pow_eq_zero hm (by omega)
    rw [Finset.sum_eq_single 1] at hsum
    · omega
    · intro j hj hj1
      have hj2 : 2 ≤ j := by have := (Finset.mem_Icc.mp hj).1; omega
      rw [hbc_ge2 j hj2, mul_zero]
    · intro hnot; exact absurd (Finset.mem_Icc.mpr ⟨le_rfl, hge1⟩) hnot
  refine ⟨hdeg_gt, hF1, fun b₁ b₂ hb ↦ ?_⟩
  rw [Module.finrank_tensorProduct, exteriorPower.finrank_eq, exteriorPower.finrank_eq,
    finrank_fin_fun]
  have hgt1 : 1 < b₁ ∨ 1 < b₂ := by
    by_contra h
    push Not at h
    nlinarith
  rcases hgt1 with h1 | h2
  · rw [Nat.choose_eq_zero_of_lt h1, zero_mul]
  · rw [Nat.choose_eq_zero_of_lt h2, mul_zero]

end TTFailureAtPSubOne

end OddPJordan
