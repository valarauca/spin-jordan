module

public import JordanCore.Defs
public import JordanCore.PolySym
public import Mathlib.Algebra.MvPolynomial.Derivation
public import Mathlib.Algebra.Polynomial.Basic
import JordanCore.Basic
import JordanCore.KrullSchmidt
import JordanCore.Layers
import JordanCore.TensorJordan
import OddPJordan.Engine.TruncSym
import OddPBarriers.VerlindeObstruction
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.NumberTheory.Wilson
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

set_option linter.style.header false

/-!
# Two-Layer Symmetry Behind Odd-`p` Parity & Universal `N = 1` Height Barriers

Formalizes the structural "two-layer symmetry" theorems behind odd-`p` parity
(`results/half-spin-oddp-two-layer-symmetry.md`) directly on `JordanCore.{Defs, TensorJordan,
Layers, PolySym}`, `OddPJordan.Engine.TruncSym`, and `OddPBarriers.VerlindeObstruction` (using
`JordanCore.UnipMod` in place of `FDVec`):

1. **Layer 1: `K_p` Evenness & `sVec` Factorization on `A(C_{p^N})/I_p`**:
   `IsKpGenerator`, `odd_of_isKpGenerator`, `ceo_eq54_step_factorization`,
   `sVec_verPPlus_factorization_level1`, `tensorChainMod`, `twoLayer_sVec_greenRing_factorization`.
2. **Layer 2: Legendre `p`-adic Valuation & Height-`∞` Frobenius Collapse (`F_{G_∞} = 0`)**:
   `pow_factorial_dvd_mul_factorial`, `padicValNat_prime_mul_factorial_div_pow`,
   `DividedPowerTrunc`, `dividedPower_basis_pow_prime_eq_zero`.
3. **Universal `N = 1` Foil on `T^p(J_p)` (`h = 1` vs. `h = ∞`)**:
   `symDeriv`, `truncAlgDeriv`, `truncSymDeriv`, `truncAlgDeriv_pow_prime_eq_zero`,
   `truncSymDeriv_pow_prime_eq_zero`, `blockCount_pos_of_witness`,
   `mvPoly_shiftUpDeriv_pow_sub_one_eq_neg_X1_pow`, `truncSym_prime_lie_has_even_block`,
   `barrier_N1_truncSym_prime_height1_vs_lie`.
4. **Formal-Group Height `h ≥ 2` Hopf Collapse at `N = 1`**:
   `pow_mul_pow_eq_zero_of_add_ge`, `formalGroup_height_ge_two_eval_eq_add`,
   `barrier_N1_height_ge_two_collapse`.
5. **Graded `q`-Binomial Trace Collapse for `e_1` on `Λ^*(J_d)`**:
   `qInt`, `qInt_eq_zero_of_dvd`, `gradedTraceLambdaPoly`, `gradedTraceLambdaPoly_eq_prod`,
   `gradedTraceLambdaPoly_mul_prime_of_pow_eq_one`,
   `gradedTraceLambdaPoly_mul_prime_of_pow_eq_neg_one`.
-/

namespace OddPBarriers

open Module JordanCore OddPJordan Polynomial
open scoped TensorProduct

section PrivateHelpers

variable {K M : Type*} [Field K] [AddCommGroup M] [Module K M]

private lemma sameModIp_tensor_right (p : ℕ) [Fact p.Prime] [CharP K p]
    {V W₁ W₂ : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddCommGroup W₁] [Module K W₁] [FiniteDimensional K W₁]
    [AddCommGroup W₂] [Module K W₂] [FiniteDimensional K W₂]
    {f : Module.End K V} {g₁ : Module.End K W₁} {g₂ : Module.End K W₂}
    (hf : IsUnipotent f) (hg₁ : IsUnipotent g₁) (hg₂ : IsUnipotent g₂) (h : SameModIp p g₁ g₂) :
    SameModIp p (TensorProduct.map f g₁) (TensorProduct.map f g₂) := by
  classical
  have hside : ∀ {W : Type*} [AddCommGroup W] [Module K W] [FiniteDimensional K W]
      {g : Module.End K W} (hg : IsUnipotent g) (B : ℕ) (hB : finrank K W ≤ B) (c : ℕ) (hc : ¬ p ∣ c),
      blockCount (TensorProduct.map f g) c =
        ∑ d ∈ (Finset.Icc 1 B).filter (fun d ↦ ¬ p ∣ d),
          blockCount g d * blockCount (TensorProduct.map f (jordanBlock K d)) c := by
    intro W _ _ _ g hg B hB c hc
    obtain ⟨r, m, e, hm_pos, he, hm_card⟩ := exists_piMap_jordanBlock hg
    have hle : ∀ j : Fin r, m j ≤ B := fun j ↦ by
      have hpos : 0 < blockCount g (m j) := by
        rw [hm_card (m j) (hm_pos j)]; exact Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, rfl⟩⟩
      by_contra hgt; push_neg at hgt
      exact hpos.ne' (blockCount_eq_zero_of_isUnipotent hg (lt_of_le_of_lt hB hgt))
    rw [blockCount_tensor_conj (LinearEquiv.refl K V) (fun _ ↦ rfl) e he c, blockCount_tensor_piMap_right,
      ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin r ↦ ¬ p ∣ m j),
      Finset.sum_eq_zero fun j hj ↦ inIp_tensor_right p hf (isUnipotent_jordanBlock K (m j))
        (fun d hd ↦ by rw [blockCount_jordanBlock K (hm_pos j) d, if_neg fun heq ↦ hd (heq ▸ not_not.mp (Finset.mem_filter.mp hj).2)]) c hc,
      add_zero, ← Finset.sum_fiberwise_of_maps_to (t := (Finset.Icc 1 B).filter (fun d ↦ ¬ p ∣ d)) (g := m)
        (fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hm_pos j, hle j⟩, (Finset.mem_filter.mp hj).2⟩)]
    refine Finset.sum_congr rfl fun d hd ↦ ?_; have hd' := Finset.mem_filter.mp hd
    rw [Finset.sum_congr rfl fun j hj ↦ by rw [(Finset.mem_filter.mp hj).2], Finset.sum_const, smul_eq_mul,
      hm_card d (Finset.mem_Icc.mp hd'.1).1]
    congr 2; ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨_, hmj⟩ ↦ hmj, fun hmj ↦ ⟨hmj ▸ hd'.2, hmj⟩⟩
  intro c hc
  rw [hside hg₁ (max (finrank K W₁) (finrank K W₂)) (le_max_left _ _) c hc,
    hside hg₂ (max (finrank K W₁) (finrank K W₂)) (le_max_right _ _) c hc]
  exact Finset.sum_congr rfl fun d hd ↦ by rw [h d (Finset.mem_filter.mp hd).2]

private lemma trivSqZeroExt_add_pow {A : Type*} [CommRing A] (a b : A) (n : ℕ) :
    (TrivSqZeroExt.inl a + TrivSqZeroExt.inr b : TrivSqZeroExt A A) ^ n =
      TrivSqZeroExt.inl (a ^ n) + TrivSqZeroExt.inr (n • (a ^ (n - 1) * b)) := by
  induction n with
  | zero => simp [TrivSqZeroExt.inl_one]
  | succ n ih =>
    rw [pow_succ, ih]; ext
    · simp [pow_succ]
    · simp only [TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr,
        add_zero, TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, zero_add,
        Nat.add_sub_cancel, smul_eq_mul, op_smul_eq_mul]
      cases n with | zero => simp | succ m => simp only [Nat.add_sub_cancel, pow_succ, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]; ring

private lemma derivation_pow_mul {R A : Type*} [CommRing R] [CommRing A] [Algebra R A] (δ : Derivation R A A) :
    ∀ (n : ℕ) (u v : A), (δ.toLinearMap ^ n) (u * v) =
      ∑ k ∈ Finset.range (n + 1), (Nat.choose n k) • ((δ.toLinearMap ^ k) u * (δ.toLinearMap ^ (n - k)) v) := by
  intro n; induction n with
  | zero => intro _ _; simp
  | succ n ih =>
    intro u v; rw [pow_succ', Module.End.mul_apply, ih u v, map_sum]
    have hstep : ∀ k ∈ Finset.range (n + 1),
        δ.toLinearMap ((Nat.choose n k) • ((δ.toLinearMap ^ k) u * (δ.toLinearMap ^ (n - k)) v)) =
          (Nat.choose n k) • ((δ.toLinearMap ^ (k + 1)) u * (δ.toLinearMap ^ (n - k)) v) +
          (Nat.choose n k) • ((δ.toLinearMap ^ k) u * (δ.toLinearMap ^ (n - k + 1)) v) := fun k _ ↦ by
      rw [map_nsmul]; change (Nat.choose n k) • δ _ = _
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, smul_add, add_comm]
      congr 2 <;> [rw [pow_succ', Module.End.mul_apply, mul_comm]; rw [pow_succ', Module.End.mul_apply]] <;> rfl
    rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib,
      show ∑ k ∈ Finset.range (n + 1), (Nat.choose n k) • ((δ.toLinearMap ^ (k + 1)) u * (δ.toLinearMap ^ (n - k)) v) =
        ∑ k ∈ Finset.range (n + 2), (if 0 < k then Nat.choose n (k - 1) else 0) • ((δ.toLinearMap ^ k) u * (δ.toLinearMap ^ (n + 1 - k)) v) by
          symm; rw [Finset.sum_range_succ']; simp,
      show ∑ k ∈ Finset.range (n + 1), (Nat.choose n k) • ((δ.toLinearMap ^ k) u * (δ.toLinearMap ^ (n - k + 1)) v) =
        ∑ k ∈ Finset.range (n + 2), (if k ≤ n then Nat.choose n k else 0) • ((δ.toLinearMap ^ k) u * (δ.toLinearMap ^ (n + 1 - k)) v) by
          symm; rw [Finset.sum_range_succ]; simp only [show ¬ n + 1 ≤ n by omega, ↓reduceIte, zero_smul, add_zero]
          exact Finset.sum_congr rfl fun k hk ↦ by have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk); simp only [hkn, ↓reduceIte, show n + 1 - k = n - k + 1 by omega],
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_; rw [← add_smul]; congr 1
    have hkle : k ≤ n + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    cases k with
    | zero => simp
    | succ k' =>
      by_cases hkn : k' + 1 ≤ n
      · simp only [Nat.succ_pos, ↓reduceIte, Nat.add_sub_cancel, hkn]; rw [Nat.choose_succ_succ]
      · have : k' = n := by omega; subst this; simp [Nat.choose_self]

private lemma prod_factorial_dvd_sum_factorial :
    ∀ (l : ℕ) (f : Fin l → ℕ), (∏ t : Fin l, (f t).factorial) ∣ (∑ t : Fin l, f t).factorial
  | 0, _ => by simp
  | l + 1, f => by
    rw [Fin.prod_univ_succ, Fin.sum_univ_succ]
    exact dvd_trans (Nat.mul_dvd_mul_left _ (prod_factorial_dvd_sum_factorial l _))
      (Nat.factorial_mul_factorial_dvd_factorial_add _ _)

private lemma derivation_pow_self_pow {R A : Type*} [CommRing R] [CommRing A] [Algebra R A] (δ : Derivation R A A) :
    ∀ (m n : ℕ) (x : A), (δ.toLinearMap ^ n) (x ^ m) =
      ∑ a ∈ (Fintype.piFinset (fun _ : Fin m ↦ Finset.range (n + 1))).filter (fun a ↦ ∑ t : Fin m, a t = n),
        (n.factorial / ∏ t : Fin m, (a t).factorial) • ∏ t : Fin m, (δ.toLinearMap ^ (a t)) x := by
  intro m; induction m with
  | zero =>
    intro n x; cases n with
    | zero =>
      rw [show (Fintype.piFinset (fun _ : Fin 0 ↦ Finset.range 1)).filter (fun a ↦ ∑ t : Fin 0, a t = 0) = {Fin.elim0} by
        ext a; simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_singleton]
        exact ⟨fun _ ↦ funext Fin.elim0, by rintro rfl; exact ⟨Fin.elim0, rfl⟩⟩]; simp
    | succ n =>
      rw [show (Fintype.piFinset (fun _ : Fin 0 ↦ Finset.range (n + 2))).filter (fun a ↦ ∑ t : Fin 0, a t = n + 1) = ∅ by ext a; simp,
        Finset.sum_empty, pow_zero, pow_succ, Module.End.mul_apply]
      change (δ.toLinearMap ^ n) (δ 1) = 0; rw [Derivation.map_one_eq_zero, map_zero]
  | succ m ih =>
    intro n x; rw [pow_succ', derivation_pow_mul δ n x (x ^ m)]
    have hsplit : ∀ k ∈ Finset.range (n + 1),
        (Nat.choose n k) • ((δ.toLinearMap ^ k) x * (δ.toLinearMap ^ (n - k)) (x ^ m)) =
        ∑ b ∈ (Fintype.piFinset (fun _ : Fin m ↦ Finset.range (n - k + 1))).filter (fun b ↦ ∑ t : Fin m, b t = n - k),
          (n.factorial / (k.factorial * ∏ t : Fin m, (b t).factorial)) •
            ((δ.toLinearMap ^ k) x * ∏ t : Fin m, (δ.toLinearMap ^ (b t)) x) := fun k hk ↦ by
      have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [ih (n - k) x, Finset.mul_sum, Finset.smul_sum]; refine Finset.sum_congr rfl fun b hb ↦ ?_
      rw [mul_smul_comm, smul_smul]; congr 1
      have hdvd_b : (∏ t : Fin m, (b t).factorial) ∣ (n - k).factorial := (Finset.mem_filter.mp hb).2 ▸ prod_factorial_dvd_sum_factorial m b
      have hch := Nat.choose_mul_factorial_mul_factorial hkn
      have hdvd_all : (k.factorial * ∏ t : Fin m, (b t).factorial) ∣ n.factorial :=
        hch ▸ dvd_trans (Nat.mul_dvd_mul_left k.factorial hdvd_b) (by rw [mul_assoc]; exact dvd_mul_left _ _)
      apply Nat.eq_of_mul_eq_mul_right (Nat.mul_pos (Nat.factorial_pos k) (Finset.prod_pos fun _ _ ↦ Nat.factorial_pos _))
      rw [Nat.div_mul_cancel hdvd_all]
      calc Nat.choose n k * ((n - k).factorial / ∏ t : Fin m, (b t).factorial) * (k.factorial * ∏ t : Fin m, (b t).factorial)
          = Nat.choose n k * k.factorial * (((n - k).factorial / ∏ t : Fin m, (b t).factorial) * ∏ t : Fin m, (b t).factorial) := by ring
        _ = n.factorial := by rw [Nat.div_mul_cancel hdvd_b, hch]
    rw [Finset.sum_congr rfl hsplit, ← Finset.sum_fiberwise_of_maps_to
      (s := (Fintype.piFinset (fun _ : Fin (m + 1) ↦ Finset.range (n + 1))).filter (fun a ↦ ∑ t : Fin (m + 1), a t = n))
      (t := Finset.range (n + 1)) (g := fun a ↦ a 0) (fun a ha ↦ (Fintype.mem_piFinset.mp (Finset.mem_filter.mp ha).1) 0)]
    refine Finset.sum_congr rfl fun k hk ↦ ?_; have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    refine Finset.sum_bij (fun b _ ↦ Fin.cons k b)
      (fun b hb ↦ by
        rw [Finset.mem_filter, Finset.mem_filter]
        exact ⟨⟨Fintype.mem_piFinset.mpr fun t ↦ Fin.cases hk (fun j ↦ Finset.mem_range.mpr
            (by have := Finset.mem_range.mp ((Fintype.mem_piFinset.mp (Finset.mem_filter.mp hb).1) j); omega)) t,
          by rw [Fin.sum_univ_succ, Fin.cons_zero]; simp only [Fin.cons_succ]; have := (Finset.mem_filter.mp hb).2; omega⟩, rfl⟩)
      (fun _ _ _ _ h ↦ funext fun j ↦ by simpa using congrFun h j.succ)
      (fun a ha ↦ by
        rw [Finset.mem_filter, Finset.mem_filter] at ha; have hsum := ha.1.2; rw [Fin.sum_univ_succ, ha.2] at hsum
        exact ⟨Fin.tail a, Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun j ↦ Finset.mem_range.mpr
          (by have := Finset.single_le_sum (f := fun t : Fin m ↦ a t.succ) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j); dsimp [Fin.tail]; omega),
          by dsimp [Fin.tail]; omega⟩, funext fun t ↦ Fin.cases (by simp [ha.2]) (fun _ ↦ rfl) t⟩)
      (fun b _ ↦ by rw [Fin.prod_univ_succ, Fin.prod_univ_succ]; simp)

private lemma zmod_free_orbit_sum_zero {α A : Type*} [DecidableEq α] [AddCommGroup A] [Module K A]
    (p : ℕ) [Fact p.Prime] [CharP K p] (rot : ZMod p → α → α) (f : α → A) (S : Finset α)
    (hrot0 : ∀ a, rot 0 a = a) (hrot_add : ∀ k₁ k₂ a, rot k₁ (rot k₂ a) = rot (k₁ + k₂) a)
    (hclosed : ∀ a ∈ S, ∀ k, rot k a ∈ S) (hinv : ∀ k a, f (rot k a) = f a)
    (hfree : ∀ a ∈ S, ∀ k, rot k a = a → k = 0) : ∑ a ∈ S, f a = 0 := by
  haveI : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have horb : ∀ a ∈ S, ∑ b ∈ Finset.univ.image (fun k : ZMod p ↦ rot k a), f b = 0 := fun a ha ↦ by
    have hinj : Function.Injective (fun k : ZMod p ↦ rot k a) := fun k₁ k₂ h ↦ sub_eq_zero.mp <| hfree a ha (k₁ - k₂) <| by
      rw [sub_eq_add_neg, add_comm, ← hrot_add, h, hrot_add, neg_add_cancel, hrot0]
    rw [Finset.sum_image (fun _ _ _ _ h ↦ hinj h)]
    simp only [hinv, Finset.sum_const, Finset.card_univ, ZMod.card, ← Nat.cast_smul_eq_nsmul K, CharP.cast_eq_zero, zero_smul]
  induction S using Finset.strongInduction with
  | H s ih =>
    by_cases hs : s = ∅
    · rw [hs, Finset.sum_empty]
    · obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.mpr hs
      let O := Finset.univ.image (fun k : ZMod p ↦ rot k a)
      have hO_sub : O ⊆ s := fun b hb ↦ by obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hb; exact hclosed a ha k
      rw [← Finset.sum_sdiff hO_sub, horb a ha, add_zero]
      exact ih (s \ O) (Finset.sdiff_ssubset hO_sub ⟨a, Finset.mem_image.mpr ⟨0, Finset.mem_univ _, hrot0 a⟩⟩)
        (fun b hb k ↦ Finset.mem_sdiff.mpr ⟨hclosed b (Finset.mem_sdiff.mp hb).1 k, fun hm ↦ (Finset.mem_sdiff.mp hb).2 <| by
          obtain ⟨k', _, hk'⟩ := Finset.mem_image.mp hm
          exact Finset.mem_image.mpr ⟨k' - k, Finset.mem_univ _, by rw [sub_eq_add_neg, add_comm, ← hrot_add, hk', hrot_add, neg_add_cancel, hrot0]⟩⟩)
        (fun b hb k hk ↦ hfree b (Finset.mem_sdiff.mp hb).1 k hk) (fun b hb ↦ horb b (Finset.mem_sdiff.mp hb).1)

private lemma mkDeriv_shiftUp_weight_rel (p : ℕ) (rel : ℕ → ℕ → Prop)
    (hrel : ∀ a b, rel a b → rel (a + 1) (b + 1)) {w : ℕ} {f : MvPolynomial (Fin p) K}
    (hf : ∀ m, f.coeff m ≠ 0 → rel (∑ i : Fin p, i.1 * m i) w) :
    ∀ m, (MvPolynomial.mkDerivation K (fun i : Fin p ↦ if h : i.1 + 1 < p then MvPolynomial.X ⟨i.1 + 1, h⟩ else 0) f).coeff m ≠ 0 →
      rel (∑ i : Fin p, i.1 * m i) (w + 1) := by
  intro m hm; rw [f.as_sum, map_sum, MvPolynomial.coeff_sum] at hm
  obtain ⟨s, hs, hms⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
  have hsw := hf s (MvPolynomial.mem_support_iff.mp hs)
  rw [MvPolynomial.mkDerivation_monomial, Finsupp.sum, MvPolynomial.smul_eq_C_mul, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_sum] at hms
  obtain ⟨i, hi, hmi⟩ := Finset.exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul hms)
  split_ifs at hmi with hlt
  · rw [smul_eq_mul, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one, MvPolynomial.coeff_monomial] at hmi
    split_ifs at hmi with hEq
    · subst hEq
      have hle : Finsupp.single i 1 ≤ s := fun j ↦ by
        by_cases hj : j = i <;> [subst hj; skip] <;> simp [Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)]
      have hsum_sub := congrArg (fun d : Fin p →₀ ℕ ↦ ∑ j : Fin p, j.1 * d j) (tsub_add_cancel_of_le hle)
      simp_rw [Finsupp.add_apply, mul_add, Finset.sum_add_distrib] at hsum_sub ⊢
      have hs1 : ∑ j : Fin p, j.1 * (Finsupp.single i 1) j = i.1 := by
        rw [Finset.sum_eq_single i (fun j _ hj ↦ by simp [Finsupp.single_eq_of_ne hj]) (fun h ↦ absurd (Finset.mem_univ _) h)]; simp
      have hs2 : ∑ j : Fin p, j.1 * (Finsupp.single ⟨i.1 + 1, hlt⟩ 1) j = i.1 + 1 := by
        rw [Finset.sum_eq_single ⟨i.1 + 1, hlt⟩ (fun j _ hj ↦ by simp [Finsupp.single_eq_of_ne hj]) (fun h ↦ absurd (Finset.mem_univ _) h)]; simp
      rw [hs1] at hsum_sub; rw [hs2, show (∑ j : Fin p, j.1 * (s - Finsupp.single i 1) j) + (i.1 + 1) = (∑ j : Fin p, j.1 * s j) + 1 by omega]
      exact hrel _ _ hsw
    · exact absurd rfl hmi
  · simp at hmi

private lemma mkDeriv_shiftUp_isHomogeneous (p : ℕ) {f : MvPolynomial (Fin p) K} (hf : f.IsHomogeneous p) :
    (MvPolynomial.mkDerivation K (fun i : Fin p ↦ if h : i.1 + 1 < p then MvPolynomial.X ⟨i.1 + 1, h⟩ else 0) f).IsHomogeneous p := by
  rw [f.as_sum, map_sum]; refine MvPolynomial.IsHomogeneous.sum _ _ _ fun s hs ↦ ?_
  have hsd : Finsupp.degree s = p := by simpa [Finsupp.weight_apply, Finsupp.degree, Finsupp.sum] using hf (MvPolynomial.mem_support_iff.mp hs)
  rw [MvPolynomial.mkDerivation_monomial, MvPolynomial.smul_eq_C_mul, Finsupp.sum]
  refine (MvPolynomial.isHomogeneous_C (Fin p) (f.coeff s)).mul (MvPolynomial.IsHomogeneous.sum _ _ _ fun i hi ↦ ?_)
  split_ifs with hlt
  · rw [smul_eq_mul, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one]
    refine MvPolynomial.isHomogeneous_monomial _ ?_
    have hle : Finsupp.single i 1 ≤ s := fun j ↦ by
      by_cases hj : j = i <;> [subst hj; skip] <;> simp [Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)]
    have := congrArg Finsupp.degree (tsub_add_cancel_of_le hle)
    simp only [map_add, Finsupp.degree_single, hsd] at this ⊢; omega
  · simp [MvPolynomial.isHomogeneous_zero]

private lemma prod_one_add_root_pow {L : Type*} [Field L] (p : ℕ) [Fact p.Prime] (hp_odd : Odd p)
    {ζ : L} (hζp : ζ ^ p = 1) (hζ1 : ζ ≠ 1) (u : L) :
    ∏ r : Fin p, (1 + C (u * ζ ^ r.1) * X) = 1 + C (u ^ p) * X ^ p := by
  classical; have hp : p.Prime := Fact.out
  by_cases hu : u = 0; · subst hu; simp [zero_pow hp.ne_zero]
  have hζ_ne : ζ ≠ 0 := fun h0 ↦ by rw [h0, zero_pow hp.ne_zero] at hζp; exact zero_ne_one hζp
  have hprim : ∀ m : ℕ, 1 ≤ m → m < p → ζ ^ m ≠ 1 := fun m hm1 hmp hm_eq ↦ by
    have hcop := (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hm1 hmp)).symm
    have hbez : (1 : ℤ) = (m : ℤ) * Nat.gcdA m p + (p : ℤ) * Nat.gcdB m p := by
      have := Nat.gcd_eq_gcd_ab m p; rwa [hcop.gcd_eq_one, Nat.cast_one] at this
    exact hζ1 <| by
      calc ζ = ζ ^ (1 : ℤ) := (zpow_one ζ).symm
        _ = (ζ ^ m) ^ Nat.gcdA m p * (ζ ^ p) ^ Nat.gcdB m p := by rw [hbez, zpow_add₀ hζ_ne, zpow_mul, zpow_mul, zpow_natCast, zpow_natCast]
        _ = 1 := by rw [hm_eq, hζp, one_zpow, one_zpow, mul_one]
  have hinj_ζ : Function.Injective (fun r : Fin p ↦ ζ ^ r.1) := fun r₁ r₂ hEq ↦ by
    by_contra hne; rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · exact hprim (r₂.1 - r₁.1) (by omega) (by omega) <| mul_left_cancel₀ (pow_ne_zero r₁.1 hζ_ne) (by rw [← pow_add, Nat.add_sub_cancel' hlt.le, mul_one, hEq])
    · exact hprim (r₁.1 - r₂.1) (by omega) (by omega) <| mul_left_cancel₀ (pow_ne_zero r₂.1 hζ_ne) (by rw [← pow_add, Nat.add_sub_cancel' hgt.le, mul_one, ← hEq])
  let P : L[X] := 1 + C (u ^ p) * X ^ p; let Q : L[X] := ∏ r : Fin p, (1 + C (u * ζ ^ r.1) * X); let h : L[X] := P - Q
  suffices hh : h = 0 from (sub_eq_zero.mp hh).symm
  by_contra hne
  have hh_deg : h.natDegree ≤ p := le_trans (Polynomial.natDegree_sub_le P Q) (max_le
    (le_trans (Polynomial.natDegree_add_le _ _) (max_le (by simp) (Polynomial.natDegree_C_mul_X_pow_le _ _)))
    (le_trans (Polynomial.natDegree_prod_le _ _) <| by
      calc ∑ r : Fin p, (1 + C (u * ζ ^ r.1) * X).natDegree ≤ ∑ _r : Fin p, 1 :=
            Finset.sum_le_sum fun _ _ ↦ le_trans (Polynomial.natDegree_add_le _ _) (max_le (by simp) (le_trans (Polynomial.natDegree_C_mul_le _ _) Polynomial.natDegree_X_le))
        _ = p := by simp))
  let α : Fin p → L := fun r ↦ -(u * ζ ^ r.1)⁻¹
  have hα_inj : Function.Injective α := fun _ _ hEq ↦ hinj_ζ (mul_left_cancel₀ hu (inv_inj.mp (neg_inj.mp hEq)))
  have h0_not : (0 : L) ∉ Finset.univ.image α := by rintro hm; obtain ⟨r, _, hr⟩ := Finset.mem_image.mp hm; exact neg_ne_zero.mpr (inv_ne_zero (mul_ne_zero hu (pow_ne_zero r.1 hζ_ne))) hr
  let S : Finset L := insert 0 (Finset.univ.image α)
  have hS_sub : S ⊆ h.roots.toFinset := fun x hx ↦ by
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hne, Polynomial.IsRoot.def]
    rcases Finset.mem_insert.mp hx with rfl | hx_im
    · simp [h, P, Q, zero_pow hp.ne_zero]
    · obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hx_im
      have hP0 : P.eval (α r) = 0 := by
        simp only [P, α, Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
        rw [hp_odd.neg_pow, inv_pow, mul_pow, ← pow_mul, mul_comm r.1 p, pow_mul, hζp, one_pow, mul_one, mul_neg, mul_inv_cancel₀ (pow_ne_zero p hu), add_neg_cancel]
      have hQ0 : Q.eval (α r) = 0 := by
        simp only [Q, Polynomial.eval_prod]; refine Finset.prod_eq_zero (Finset.mem_univ r) ?_
        simp only [α, Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
        rw [mul_neg, mul_inv_cancel₀ (mul_ne_zero hu (pow_ne_zero r.1 hζ_ne)), add_neg_cancel]
      rw [Polynomial.eval_sub, hP0, hQ0, sub_self]
  have hS_card : S.card = p + 1 := by rw [Finset.card_insert_of_notMem h0_not, Finset.card_image_of_injective _ hα_inj, Finset.card_univ, Fintype.card_fin]
  have := le_trans (Finset.card_le_card hS_sub) (le_trans (Multiset.toFinset_card_le _) (Polynomial.card_roots' h)); omega

end PrivateHelpers

public section

/-! ### 1. Layer 1: `K_p` Evenness & `sVec` Factorization on `A(C_{p^N})/I_p` -/

section Layer1KpAndSVec

variable {K : Type*} [Field K]

/-- CEO's level-`i` `K_p` simple basis `{1} ∪ {2 m p^i ± 1 | 1 ≤ m, 2 m < p}`. -/
@[expose] def IsKpGenerator (p i x : ℕ) : Prop :=
  x = 1 ∨ ∃ m : ℕ, 1 ≤ m ∧ 2 * m < p ∧ (x = 2 * m * p ^ i - 1 ∨ x = 2 * m * p ^ i + 1)

/-- Every `K_p`-generator has odd dimension. -/
theorem odd_of_isKpGenerator {p i x : ℕ} (hp_odd : Odd p) (hx : IsKpGenerator p i x) : Odd x := by
  rcases hx with rfl | ⟨m, hm1, _, rfl | rfl⟩
  · exact ⟨0, rfl⟩
  · have hpos : 1 ≤ m * p ^ i := Nat.mul_pos hm1 (pow_pos (by obtain ⟨t, ht⟩ := hp_odd; omega) i)
    exact ⟨m * p ^ i - 1, by have : 2 * m * p ^ i = 2 * (m * p ^ i) := by ring; omega⟩
  · exact ⟨m * p ^ i, by ring⟩

/-- **One-step CEO Eq. (5.4) level factorization**: for `1 ≤ d < p^(i + 1)` with `p ∤ d`,
`J_d ≡ J_x ⊗ J_r (mod I_p)` for an odd `K_p`-generator `x` and `1 ≤ r < p^i` of the same parity. -/
theorem ceo_eq54_step_factorization (p : ℕ) [Fact p.Prime] [CharP K p] (hp_odd : Odd p)
    {i d : ℕ} (hi : 1 ≤ i) (hd1 : 1 ≤ d) (hdlt : d < p ^ (i + 1)) (hndvd : ¬ p ∣ d) :
    ∃ x r : ℕ, IsKpGenerator p i x ∧ 1 ≤ r ∧ r < p ^ i ∧ ¬ p ∣ r ∧ (d : ZMod 2) = (r : ZMod 2) ∧
      SameModIp p (jordanBlock K d) (TensorProduct.map (jordanBlock K x) (jordanBlock K r)) := by
  have hp : p.Prime := Fact.out; set s := p ^ i
  have hs_pos : 1 ≤ s := pow_pos hp.pos i; have hs_dvd : p ∣ s := dvd_pow_self p (by omega)
  let a := d / s; let b := d % s
  have hdb : d = a * s + b := by rw [mul_comm]; exact (Nat.div_add_mod d s).symm
  have ha_lt : a < p := by rw [Nat.div_lt_iff_lt_mul hs_pos]; simpa [pow_succ'] using hdlt
  have hb_lt : b < s := Nat.mod_lt d hs_pos
  have hb_ndvd : ¬ p ∣ b := fun hb ↦ hndvd (hdb ▸ dvd_add (dvd_mul_of_dvd_right hs_dvd a) hb)
  have hb1 : 1 ≤ b := Nat.pos_of_ne_zero fun h0 ↦ hb_ndvd (h0 ▸ dvd_zero p)
  by_cases ha_ev : Even a
  · obtain ⟨m, hm⟩ := ha_ev; have ha_eq : a = 2 * m := by omega
    by_cases hm0 : m = 0
    · have hdb' : d = b := by rw [hdb, ha_eq, hm0]; simp
      exact ⟨1, b, Or.inl rfl, hb1, hb_lt, hb_ndvd, by rw [hdb'], fun c _ ↦ by rw [hdb', blockCount_tensor_jordanBlock_one_left]⟩
    · exact ⟨2 * m * s + 1, b, Or.inr ⟨m, by omega, by omega, Or.inr rfl⟩, hb1, hb_lt, hb_ndvd,
        by rw [hdb, ha_eq]; push_cast; simp, fun c hc ↦ by
          rw [hdb, ha_eq]; exact (sameModIp_tensor_jordanBlock_mul_add_one p hi (by omega : 1 ≤ 2 * m) hb1 hb_lt c hc).symm⟩
  · obtain ⟨m, hm⟩ := Nat.not_even_iff_odd.mp ha_ev; obtain ⟨t, ht⟩ := hp_odd; set r := s - b
    have hr_ndvd : ¬ p ∣ r := fun hr ↦ hb_ndvd (by have := Nat.dvd_sub hs_dvd hr; rwa [Nat.sub_sub_self hb_lt.le] at this)
    have hdm : d = 2 * (m + 1) * s - r := by have : 2 * (m + 1) * s = (2 * m + 1) * s + s := by ring; rw [hdb, hm]; omega
    have hle : r ≤ 2 * (m + 1) * s := by have := Nat.mul_le_mul_right s (by omega : 1 ≤ 2 * (m + 1)); omega
    refine ⟨2 * (m + 1) * s - 1, r, Or.inr ⟨m + 1, by omega, by omega, Or.inl rfl⟩, by omega, by omega, hr_ndvd, ?_, fun c hc ↦ ?_⟩
    · rw [hdm, Nat.cast_sub hle]; push_cast; have hneg : ∀ z : ZMod 2, -z = z := fun z ↦ by fin_cases z <;> rfl; simp [hneg]
    · rw [hdm]; exact (sameModIp_tensor_jordanBlock_mul_sub_one p hi (by omega : 1 ≤ 2 * (m + 1)) (by omega) (by omega) c hc).symm

/-- **Level-1 `sVec ⊠ Ver_p^+` factorization**: `J_{p-1}^2 ≡ J_1 (mod I_p)`, and every `1 ≤ r < p`
factors mod `I_p` as `J_{p-1}^ε ⊗ J_{r_0}` with `Odd r_0`. -/
theorem sVec_verPPlus_factorization_level1 (p : ℕ) [Fact p.Prime] [CharP K p] (hp_odd : Odd p) :
    SameModIp p (TensorProduct.map (jordanBlock K (p - 1)) (jordanBlock K (p - 1))) (jordanBlock K 1) ∧
    ∀ r : ℕ, 1 ≤ r → r < p → ∃ (ε : Bool) (r0 : ℕ), 1 ≤ r0 ∧ r0 ≤ p - 2 ∧ Odd r0 ∧
      (if ε then (1 : ZMod 2) else 0) = ((r - 1 : ℕ) : ZMod 2) ∧
      SameModIp p (jordanBlock K r) (TensorProduct.map (jordanBlock K (if ε then p - 1 else 1)) (jordanBlock K r0)) := by
  have hp : p.Prime := Fact.out; obtain ⟨t, ht⟩ := hp_odd
  refine ⟨fun d hd ↦ by
    have h1 := blockCount_tensor_jordanBlock_sub_one (K := K) p (i := 1) (b := p - 1) le_rfl (by omega) (by rw [pow_one]; omega) d
    rw [pow_one, show p - (p - 1) = 1 by omega] at h1
    rw [h1, blockCount_jordanBlock K one_pos d]; simp [show d ≠ p from fun h ↦ hd (h ▸ dvd_rfl), show p - 1 < p by omega],
    fun r hr1 hrp ↦ ?_⟩
  by_cases hrodd : Odd r
  · obtain ⟨u, hu⟩ := hrodd
    exact ⟨false, r, hr1, by omega, ⟨u, hu⟩, by rw [show r - 1 = 2 * u by omega]; push_cast; simp,
      fun d _ ↦ by change _ = blockCount (TensorProduct.map (jordanBlock K 1) _) d; rw [blockCount_tensor_jordanBlock_one_left]⟩
  · obtain ⟨u, hu⟩ := Nat.not_odd_iff_even.mp hrodd
    refine ⟨true, p - r, by omega, by omega, ⟨t - u, by omega⟩, by rw [show r - 1 = 2 * (u - 1) + 1 by omega]; push_cast; simp, fun d hd ↦ ?_⟩
    have h1 := blockCount_tensor_jordanBlock_sub_one (K := K) p (i := 1) (b := p - r) le_rfl (by omega) (by rw [pow_one]; omega) d
    rw [pow_one, show p - (p - r) = r by omega] at h1
    change blockCount (jordanBlock K r) d = blockCount (TensorProduct.map (jordanBlock K (p - 1)) (jordanBlock K (p - r))) d
    rw [h1, blockCount_jordanBlock K hr1 d]; simp [show d ≠ p from fun h ↦ hd (h ▸ dvd_rfl), show p - r < p by omega]

universe u

/-- Iterated tensor product of Jordan blocks `⨂_{k : Fin m} J_{x k}` bundled directly as a
`JordanCore.UnipMod K` (replacing legacy `FDVec`). -/
@[expose] noncomputable def tensorChainMod (K : Type u) [Field K] : {m : ℕ} → (Fin m → ℕ) → UnipMod.{u, u} K
  | 0, _ => ⟨Fin 1 → K, jordanBlock K 1, isUnipotent_jordanBlock K 1⟩
  | m + 1, x =>
      let prev := tensorChainMod K (Fin.init x)
      ⟨(Fin (x (Fin.last m)) → K) ⊗[K] prev.carrier,
        TensorProduct.map (jordanBlock K (x (Fin.last m))) prev.op,
        isUnipotent_tensorMap (isUnipotent_jordanBlock K _) prev.unip⟩

/-- **Multi-level Green-ring `sVec ⊠ Ver_p^+ ⊠ 𝒟^(⊠(N-1))` factorization**:
every `1 ≤ d < p^N` (`p ∤ d`) factors mod `I_p` into `J_{p-1}^ε`, an odd `Ver_p^+` simple
`J_{r_0}`, and odd higher-level `K_p`-generators `tensorChainMod K x`. -/
theorem twoLayer_sVec_greenRing_factorization {K : Type u} [Field K] (p : ℕ) [Fact p.Prime] [CharP K p] (hp_odd : Odd p) :
    ∀ (N : ℕ), 1 ≤ N → ∀ d : ℕ, 1 ≤ d → d < p ^ N → ¬ p ∣ d →
      ∃ (ε : Bool) (r0 : ℕ) (x : Fin (N - 1) → ℕ), 1 ≤ r0 ∧ r0 ≤ p - 2 ∧ Odd r0 ∧
        (∀ k : Fin (N - 1), IsKpGenerator p (k.1 + 1) (x k) ∧ Odd (x k)) ∧
        (if ε then (1 : ZMod 2) else 0) = ((d - 1 : ℕ) : ZMod 2) ∧
        SameModIp p (jordanBlock K d)
          (TensorProduct.map (jordanBlock K (if ε then p - 1 else 1))
            (TensorProduct.map (jordanBlock K r0) (tensorChainMod K x).op)) := by
  intro N; induction N with
  | zero => intro h; omega
  | succ n ih =>
    intro _ d hd1 hdlt hndvd; by_cases hn0 : n = 0
    · subst hn0; rw [pow_one] at hdlt
      obtain ⟨ε, r0, hr01, hr0p, hr0odd, hε, hsame⟩ := (sVec_verPPlus_factorization_level1 (K := K) p hp_odd).2 d hd1 hdlt
      exact ⟨ε, r0, Fin.elim0, hr01, hr0p, hr0odd, fun k ↦ Fin.elim0 k, hε, fun c hc ↦ by
        rw [hsame c hc]; exact sameModIp_tensor_right p (isUnipotent_jordanBlock K _) (isUnipotent_jordanBlock K r0)
          (isUnipotent_tensorMap (isUnipotent_jordanBlock K r0) (isUnipotent_jordanBlock K 1))
          (fun e _ ↦ (blockCount_tensor_jordanBlock_one_right (jordanBlock K r0) e).symm) c hc⟩
    · have hn1 : 1 ≤ n := by omega
      obtain ⟨xtop, r, hxtop, hr1, hrlt, hrndvd, hdr_par, hstep⟩ := ceo_eq54_step_factorization (K := K) p hp_odd hn1 hd1 hdlt hndvd
      obtain ⟨ε, r0, xlo, hr01, hr0p, hr0odd, hxlo, hεr, hlo⟩ := ih hn1 r hr1 hrlt hrndvd
      let m := n - 1; have hnm : m + 1 = n := Nat.sub_add_cancel hn1
      let x' : Fin (m + 1) → ℕ := Fin.snoc xlo xtop; let x : Fin n → ℕ := x' ∘ finCongr hnm.symm
      have hx_prop : ∀ k : Fin n, IsKpGenerator p (k.1 + 1) (x k) ∧ Odd (x k) := fun k ↦ by
        by_cases hkm : k.1 < m
        · have : x k = xlo ⟨k.1, hkm⟩ := by
            dsimp [x, x', finCongr]; rw [show Fin.cast hnm.symm k = Fin.castSucc (⟨k.1, hkm⟩ : Fin m) from Fin.ext rfl, Fin.snoc_castSucc]
          rw [this]; exact hxlo ⟨k.1, hkm⟩
        · have hkeq : k.1 = m := by omega
          have : x k = xtop := by dsimp [x, x', finCongr]; rw [show Fin.cast hnm.symm k = Fin.last m from Fin.ext hkeq, Fin.snoc_last]
          rw [this, hkeq, hnm]; exact ⟨hxtop, odd_of_isKpGenerator hp_odd hxtop⟩
      refine ⟨ε, r0, x, hr01, hr0p, hr0odd, hx_prop, by rw [hεr, Nat.cast_sub hr1, Nat.cast_sub hd1, hdr_par], fun c hc ↦ ?_⟩
      let fε := jordanBlock K (if ε then p - 1 else 1)
      rw [hstep c hc, sameModIp_tensor_right p (isUnipotent_jordanBlock K xtop) (isUnipotent_jordanBlock K r)
        (isUnipotent_tensorMap (isUnipotent_jordanBlock K _) (isUnipotent_tensorMap (isUnipotent_jordanBlock K r0) (tensorChainMod K xlo).unip)) hlo c hc]
      have hreassoc : blockCount (TensorProduct.map (jordanBlock K xtop) (TensorProduct.map fε (TensorProduct.map (jordanBlock K r0) (tensorChainMod K xlo).op))) c =
          blockCount (TensorProduct.map fε (TensorProduct.map (jordanBlock K r0) (TensorProduct.map (jordanBlock K xtop) (tensorChainMod K xlo).op))) c := by
        rw [blockCount_tensor_assoc, blockCount_tensor_congr (isUnipotent_tensorMap (isUnipotent_jordanBlock K xtop) (isUnipotent_jordanBlock K _))
            (isUnipotent_tensorMap (isUnipotent_jordanBlock K _) (isUnipotent_jordanBlock K xtop))
            (isUnipotent_tensorMap (isUnipotent_jordanBlock K r0) (tensorChainMod K xlo).unip)
            (isUnipotent_tensorMap (isUnipotent_jordanBlock K r0) (tensorChainMod K xlo).unip) (blockCount_tensor_comm _ _) (fun _ ↦ rfl) c,
          ← blockCount_tensor_assoc]
        exact blockCount_tensor_congr (isUnipotent_jordanBlock K _) (isUnipotent_jordanBlock K _)
          (isUnipotent_tensorMap (isUnipotent_jordanBlock K xtop) (isUnipotent_tensorMap (isUnipotent_jordanBlock K r0) (tensorChainMod K xlo).unip))
          (isUnipotent_tensorMap (isUnipotent_jordanBlock K r0) (isUnipotent_tensorMap (isUnipotent_jordanBlock K xtop) (tensorChainMod K xlo).unip))
          (fun _ ↦ rfl) (fun e ↦ by
            rw [blockCount_tensor_assoc, blockCount_tensor_congr (isUnipotent_tensorMap (isUnipotent_jordanBlock K xtop) (isUnipotent_jordanBlock K r0))
                (isUnipotent_tensorMap (isUnipotent_jordanBlock K r0) (isUnipotent_jordanBlock K xtop))
                (tensorChainMod K xlo).unip (tensorChainMod K xlo).unip (blockCount_tensor_comm _ _) (fun _ ↦ rfl) e, ← blockCount_tensor_assoc]) c
      have hchain : ∀ {k₁ k₂ : ℕ} (hk : k₁ = k₂) (y : Fin k₁ → ℕ),
          blockCount (TensorProduct.map fε (TensorProduct.map (jordanBlock K r0) (tensorChainMod K y).op)) c =
          blockCount (TensorProduct.map fε (TensorProduct.map (jordanBlock K r0) (tensorChainMod K (y ∘ finCongr hk.symm)).op)) c := by rintro _ _ rfl _; rfl
      rw [hreassoc, ← hchain hnm x']
      change blockCount (TensorProduct.map fε (TensorProduct.map (jordanBlock K r0) (TensorProduct.map (jordanBlock K xtop) (tensorChainMod K xlo).op))) c =
        blockCount (TensorProduct.map fε (TensorProduct.map (jordanBlock K r0) (TensorProduct.map (jordanBlock K (x' (Fin.last m))) (tensorChainMod K (Fin.init x')).op))) c
      rw [show x' (Fin.last m) = xtop from Fin.snoc_last _ _, show Fin.init x' = xlo from Fin.init_snoc _ _]

end Layer1KpAndSVec

/-! ### 2. Layer 2: Legendre `p`-adic Valuation & Height-`∞` Frobenius Collapse (`F_{G_∞} = 0`) -/

section Layer2HeightInftyLegendre

/-- For all `k, n : ℕ`, `(n !)^k ∣ (k * n)!`. -/
theorem pow_factorial_dvd_mul_factorial (k n : ℕ) : n.factorial ^ k ∣ (k * n).factorial := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, Nat.succ_mul]; exact dvd_trans (Nat.mul_dvd_mul_right ih n.factorial) (Nat.factorial_mul_factorial_dvd_factorial_add (k * n) n)

/-- **Legendre `p`-adic valuation identity**: `v_p((p * n)! / (n !)^p) = s_p(n)`. -/
theorem padicValNat_prime_mul_factorial_div_pow (p : ℕ) [Fact p.Prime] (n : ℕ) :
    padicValNat p ((p * n).factorial / n.factorial ^ p) = (Nat.digits p n).sum ∧
    (1 ≤ n → 1 ≤ padicValNat p ((p * n).factorial / n.factorial ^ p) ∧ p ∣ (p * n).factorial / n.factorial ^ p) := by
  have hp : p.Prime := Fact.out; have hdvd := pow_factorial_dvd_mul_factorial p n
  have hq_ne : (p * n).factorial / n.factorial ^ p ≠ 0 :=
    Nat.ne_of_gt (Nat.div_pos (Nat.le_of_dvd (Nat.factorial_pos _) hdvd) (pow_pos (Nat.factorial_pos n) p))
  have hmul : padicValNat p ((p * n).factorial / n.factorial ^ p) + p * padicValNat p n.factorial = padicValNat p n.factorial + n := by
    rw [← padicValNat.pow, ← padicValNat.mul hq_ne (pow_ne_zero p (Nat.factorial_ne_zero n)), Nat.div_mul_cancel hdvd, padicValNat_factorial_mul n]
  have hleg := sub_one_mul_padicValNat_factorial (p := p) n; have hdig_le := Nat.digit_sum_le p n
  have hval : padicValNat p ((p * n).factorial / n.factorial ^ p) = (Nat.digits p n).sum := by
    have : p * padicValNat p n.factorial = padicValNat p n.factorial + (p - 1) * padicValNat p n.factorial := by
      calc p * padicValNat p n.factorial = (1 + (p - 1)) * padicValNat p n.factorial := by rw [Nat.add_sub_of_le hp.one_le]
        _ = _ := by ring
    omega
  refine ⟨hval, fun hn1 ↦ ?_⟩
  have hne : Nat.digits p n ≠ [] := by rw [Nat.digits_ne_nil_iff_ne_zero]; omega
  have := Nat.getLast_digit_ne_zero p (by omega : n ≠ 0); have := List.le_sum_of_mem (List.getLast_mem hne)
  exact ⟨by omega, by simpa [pow_one] using (padicValNat_dvd_iff_le hq_ne).mpr (by omega : 1 ≤ padicValNat p _)⟩

/-- Truncated divided-power dual algebra `Γ_K(y) / (y^[q])` on `Fin q → K`. -/
@[ext] structure DividedPowerTrunc (K : Type u) (q : ℕ) where coeff : Fin q → K

namespace DividedPowerTrunc

variable {K : Type u} [Field K] {q : ℕ}

instance : Zero (DividedPowerTrunc K q) := ⟨⟨0⟩⟩
instance : One (DividedPowerTrunc K q) := ⟨⟨fun k ↦ if k.1 = 0 then 1 else 0⟩⟩
instance : Add (DividedPowerTrunc K q) := ⟨fun a b ↦ ⟨a.coeff + b.coeff⟩⟩
instance : Neg (DividedPowerTrunc K q) := ⟨fun a ↦ ⟨-a.coeff⟩⟩
instance : Sub (DividedPowerTrunc K q) := ⟨fun a b ↦ ⟨a.coeff - b.coeff⟩⟩
instance : SMul K (DividedPowerTrunc K q) := ⟨fun c a ↦ ⟨c • a.coeff⟩⟩
instance : Mul (DividedPowerTrunc K q) :=
  ⟨fun a b ↦ ⟨fun k ↦ ∑ i : Fin (k.1 + 1), (Nat.choose k.1 i.1 : K) * a.coeff ⟨i.1, by omega⟩ * b.coeff ⟨k.1 - i.1, by omega⟩⟩⟩

instance : CommRing (DividedPowerTrunc K q) where
  add_assoc _ _ _ := by ext k; exact add_assoc _ _ _
  zero_add _ := by ext k; exact zero_add _
  add_zero _ := by ext k; exact add_zero _
  nsmul := nsmulRec; zsmul := zsmulRec
  neg_add_cancel _ := by ext k; exact neg_add_cancel _
  add_comm _ _ := by ext k; exact add_comm _ _
  sub_eq_add_neg _ _ := by ext k; exact sub_eq_add_neg _ _
  left_distrib _ _ _ := by ext k; change ∑ i : Fin (k.1 + 1), _ * (_ + _) = _; simp_rw [mul_add, Finset.sum_add_distrib]; rfl
  right_distrib _ _ _ := by ext k; change ∑ i : Fin (k.1 + 1), _ * (_ + _) * _ = _; simp_rw [mul_add, add_mul, Finset.sum_add_distrib]; rfl
  zero_mul _ := by ext k; change ∑ i : Fin (k.1 + 1), _ * (0 : K) * _ = 0; simp
  mul_zero _ := by ext k; change ∑ i : Fin (k.1 + 1), _ * _ * (0 : K) = 0; simp
  mul_comm a b := by
    ext k; refine Fintype.sum_equiv ⟨fun i ↦ ⟨k.1 - i.1, by omega⟩, fun i ↦ ⟨k.1 - i.1, by omega⟩,
      fun i ↦ Fin.ext (by dsimp; omega), fun i ↦ Fin.ext (by dsimp; omega)⟩ _ _ fun i ↦ ?_
    dsimp; rw [Nat.choose_symm (Nat.lt_succ_iff.mp i.2), show (⟨k.1 - (k.1 - i.1), by omega⟩ : Fin q) = ⟨i.1, by omega⟩ from Fin.ext (Nat.sub_sub_self (Nat.lt_succ_iff.mp i.2))]; ring
  mul_assoc a b c := by
    ext k; change ∑ m : Fin (k.1 + 1), _ = ∑ i : Fin (k.1 + 1), _; simp_rw [Finset.mul_sum, Finset.sum_mul]
    rw [← Fintype.sum_sigma, ← Fintype.sum_sigma]
    refine Fintype.sum_equiv
      ⟨fun ⟨m, i⟩ ↦ ⟨⟨i.1, by have := m.2; have := i.2; omega⟩, ⟨m.1 - i.1, by dsimp; have := m.2; have := i.2; omega⟩⟩,
       fun ⟨i, j⟩ ↦ ⟨⟨i.1 + j.1, by have := i.2; have := j.2; omega⟩, ⟨i.1, by dsimp; have := i.2; have := j.2; omega⟩⟩,
       fun ⟨m, i⟩ ↦ Sigma.ext (Fin.ext (by dsimp; have := i.2; omega)) ((Fin.heq_ext_iff (by dsimp; have := i.2; omega)).mpr rfl),
       fun ⟨i, j⟩ ↦ Sigma.ext (Fin.ext rfl) ((Fin.heq_ext_iff rfl).mpr (by dsimp; omega))⟩ _ _ fun ⟨m, i⟩ ↦ ?_
    dsimp; have hchK : (Nat.choose k.1 m.1 : K) * (Nat.choose m.1 i.1 : K) = (Nat.choose k.1 i.1 : K) * (Nat.choose (k.1 - i.1) (m.1 - i.1) : K) := by
      rw [← Nat.cast_mul, ← Nat.cast_mul, Nat.choose_mul (Nat.lt_succ_iff.mp i.2)]
    rw [show (⟨k.1 - i.1 - (m.1 - i.1), by have := k.2; omega⟩ : Fin q) = ⟨k.1 - m.1, by have := k.2; omega⟩ from Fin.ext (by dsimp; have := m.2; have := i.2; omega)]
    calc (Nat.choose k.1 m.1 : K) * ((Nat.choose m.1 i.1 : K) * a.coeff _ * b.coeff _) * c.coeff _
        = ((Nat.choose k.1 m.1 : K) * (Nat.choose m.1 i.1 : K)) * a.coeff _ * b.coeff _ * c.coeff _ := by ring
      _ = _ := by rw [hchK]; ring
  one_mul a := by
    ext k; change ∑ i : Fin (k.1 + 1), _ * (if i.1 = 0 then (1 : K) else 0) * a.coeff _ = a.coeff k
    rw [Finset.sum_eq_single ⟨0, Nat.zero_lt_succ k.1⟩ (fun i _ hi ↦ by simp [show i.1 ≠ 0 from fun h ↦ hi (Fin.ext h)]) (fun h ↦ absurd (Finset.mem_univ _) h)]; simp
  mul_one a := by
    ext k; change ∑ i : Fin (k.1 + 1), _ * a.coeff _ * (if k.1 - i.1 = 0 then (1 : K) else 0) = a.coeff k
    rw [Finset.sum_eq_single ⟨k.1, Nat.lt_succ_self k.1⟩ (fun i _ hi ↦ by simp [show k.1 - i.1 ≠ 0 by have := i.2; have : i.1 ≠ k.1 := fun h ↦ hi (Fin.ext h); omega]) (fun h ↦ absurd (Finset.mem_univ _) h)]; simp

/-- Standard divided-power basis element `e_i` of `Γ_K(y) / (y^[q])`. -/
@[expose] def dpBasis (K : Type u) [Field K] (q : ℕ) (i : Fin q) : DividedPowerTrunc K q := ⟨fun k ↦ if k = i then 1 else 0⟩

theorem dpBasis_mul (i j : Fin q) :
    dpBasis K q i * dpBasis K q j =
      if h : i.1 + j.1 < q then ((Nat.choose (i.1 + j.1) i.1 : ℕ) : K) • dpBasis K q ⟨i.1 + j.1, h⟩ else 0 := by
  ext k; change ∑ t : Fin (k.1 + 1), (Nat.choose k.1 t.1 : K) * (if (⟨t.1, by omega⟩ : Fin q) = i then 1 else 0) * (if (⟨k.1 - t.1, by omega⟩ : Fin q) = j then 1 else 0) = _
  split_ifs with hlt
  · by_cases hki : k.1 = i.1 + j.1
    · rw [Finset.sum_eq_single (⟨i.1, by omega⟩ : Fin (k.1 + 1)) (fun t _ hti ↦ by simp [show (⟨t.1, by omega⟩ : Fin q) ≠ i from fun h ↦ hti (Fin.ext (by simpa using congrArg Fin.val h))]) (fun h ↦ absurd (Finset.mem_univ _) h)]
      rw [show (⟨i.1, by omega⟩ : Fin q) = i from Fin.ext rfl, show (⟨k.1 - i.1, by omega⟩ : Fin q) = j from Fin.ext (by dsimp; omega), show k = ⟨i.1 + j.1, hlt⟩ from Fin.ext hki]
      change _ = (Nat.choose (i.1 + j.1) i.1 : K) * (if (⟨i.1 + j.1, hlt⟩ : Fin q) = ⟨i.1 + j.1, hlt⟩ then 1 else 0); simp
    · rw [Finset.sum_eq_zero fun t _ ↦ by
        by_cases ht : (⟨t.1, by omega⟩ : Fin q) = i
        · have hv : t.1 = i.1 := by simpa using congrArg Fin.val ht
          simp [show (⟨k.1 - t.1, by omega⟩ : Fin q) ≠ j from fun h ↦ by have := congrArg Fin.val h; dsimp at this; have := t.2; omega]
        · simp [ht]]
      change (0 : K) = _ * (if k = ⟨i.1 + j.1, hlt⟩ then 1 else 0); simp [show k ≠ ⟨i.1 + j.1, hlt⟩ from fun h ↦ hki (congrArg Fin.val h)]
  · refine Finset.sum_eq_zero fun t _ ↦ ?_; by_cases ht : (⟨t.1, by omega⟩ : Fin q) = i
    · have hv : t.1 = i.1 := by simpa using congrArg Fin.val ht
      simp [show (⟨k.1 - t.1, by omega⟩ : Fin q) ≠ j from fun h ↦ by have := congrArg Fin.val h; dsimp at this; have := t.2; have := k.2; omega]
    · simp [ht]

theorem dpBasis_pow (i : Fin q) (k : ℕ) :
    dpBasis K q i ^ k =
      if h : k * i.1 < q then (((k * i.1).factorial / i.1.factorial ^ k : ℕ) : K) • dpBasis K q ⟨k * i.1, h⟩ else 0 := by
  induction k with
  | zero =>
    have h0q : 0 < q := Nat.lt_of_le_of_lt (Nat.zero_le i.1) i.2
    rw [pow_zero]; simp only [zero_mul, h0q, ↓reduceDIte, Nat.factorial_zero, pow_zero, Nat.div_one, Nat.cast_one]
    ext t; change (if t.1 = 0 then (1 : K) else 0) = 1 * (if t = ⟨0, h0q⟩ then (1 : K) else 0)
    by_cases ht : t.1 = 0 <;> simp [ht, Fin.ext_iff]
  | succ k ih =>
    rw [pow_succ, ih]; by_cases hk : k * i.1 < q
    · simp only [hk, ↓reduceDIte]
      have hsmul : ∀ (c : K) (a b : DividedPowerTrunc K q), (c • a) * b = c • (a * b) := fun c a b ↦ by
        ext t; change ∑ r : Fin (t.1 + 1), _ * (c * _) * _ = c * ∑ r : Fin (t.1 + 1), _; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hsmul, dpBasis_mul]; by_cases hk1 : (k + 1) * i.1 < q
      · have hlt : k * i.1 + i.1 < q := by linarith
        simp only [hlt, hk1, ↓reduceDIte, show (⟨k * i.1 + i.1, hlt⟩ : Fin q) = ⟨(k + 1) * i.1, hk1⟩ from Fin.ext (by ring)]
        rw [show ∀ (c₁ c₂ : K) (a : DividedPowerTrunc K q), c₁ • (c₂ • a) = (c₁ * c₂) • a from fun _ _ _ ↦ by ext _; exact (mul_smul _ _ _).symm]
        congr 1; rw [← Nat.cast_mul]; congr 1
        have hd1 := pow_factorial_dvd_mul_factorial k i.1; have hd2 := pow_factorial_dvd_mul_factorial (k + 1) i.1
        have hch := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right (k * i.1) i.1); rw [Nat.add_sub_cancel_left] at hch
        apply Nat.eq_of_mul_eq_mul_right (pow_pos (Nat.factorial_pos i.1) (k + 1)); rw [Nat.div_mul_cancel hd2]
        calc ((k * i.1).factorial / i.1.factorial ^ k) * Nat.choose (k * i.1 + i.1) (k * i.1) * i.1.factorial ^ (k + 1)
            = (((k * i.1).factorial / i.1.factorial ^ k) * i.1.factorial ^ k) * (Nat.choose (k * i.1 + i.1) (k * i.1) * i.1.factorial) := by rw [pow_succ]; ring
          _ = ((k + 1) * i.1).factorial := by rw [Nat.div_mul_cancel hd1, show _ = Nat.choose (k * i.1 + i.1) (k * i.1) * (k * i.1).factorial * i.1.factorial by ring, hch, show k * i.1 + i.1 = (k + 1) * i.1 by ring]
      · simp only [show ¬ k * i.1 + i.1 < q by linarith, hk1, ↓reduceDIte]; ext t; change _ * (0 : K) = 0; simp
    · simp only [hk, show ¬ (k + 1) * i.1 < q by nlinarith, ↓reduceDIte, zero_mul]

/-- **Height-`∞` Frobenius collapse (`F_{G_∞} = 0`)**: every positive-degree generator satisfies `e_n ^ p = 0`. -/
theorem dividedPower_basis_pow_prime_eq_zero (p : ℕ) [Fact p.Prime] [CharP K p] {q : ℕ} (i : Fin q) (hi : 1 ≤ i.1) :
    dpBasis K q i ^ p = 0 := by
  rw [dpBasis_pow]; split_ifs with hlt
  · rw [(CharP.cast_eq_zero_iff K p _).mpr ((padicValNat_prime_mul_factorial_div_pow p i.1).2 hi).2]; ext t; change (0 : K) * _ = 0; simp
  · rfl

end DividedPowerTrunc

end Layer2HeightInftyLegendre

/-! ### 3. Universal `N = 1` Foil on `T^p(J_p)`: Lie Derivation Parity Failure -/

section UniversalN1TruncSymLieFoil

variable {K M : Type*} [Field K] [AddCommGroup M] [Module K M]

/-- Coordinate-free Lie derivation on `SymmetricAlgebra K M` induced by `D : Module.End K M`. -/
noncomputable def symDeriv (D : Module.End K M) : Derivation K (SymmetricAlgebra K M) (SymmetricAlgebra K M) :=
  let A := SymmetricAlgebra K M
  let liftF : A →ₐ[K] TrivSqZeroExt A A := SymmetricAlgebra.lift (R := K)
    (((TrivSqZeroExt.inlAlgHom K A A).toLinearMap.comp (SymmetricAlgebra.ι K M)) +
      (((TrivSqZeroExt.inrHom A A).restrictScalars K).comp ((SymmetricAlgebra.ι K M).comp D)))
  have hfst : ∀ x : A, TrivSqZeroExt.fst (liftF x) = x := AlgHom.congr_fun (SymmetricAlgebra.algHom_ext <| LinearMap.ext fun _ ↦ by simp [liftF]; rfl)
  { toLinearMap := ((TrivSqZeroExt.sndHom A A).restrictScalars K).comp liftF.toLinearMap
    map_one_eq_zero' := by simp
    leibniz' := fun _ _ ↦ by simp only [LinearMap.comp_apply, LinearMap.coe_restrictScalars, AlgHom.toLinearMap_apply, map_mul, TrivSqZeroExt.sndHom_apply, TrivSqZeroExt.snd_mul, hfst, smul_eq_mul, op_smul_eq_mul, mul_comm] }

/-- Coordinate-free Lie derivation on `TruncAlg K p M` induced by `D : Module.End K M`. -/
noncomputable def truncAlgDeriv (p : ℕ) [Fact p.Prime] [CharP K p] (D : Module.End K M) :
    Derivation K (TruncAlg K p M) (TruncAlg K p M) :=
  let A := TruncAlg K p M
  let f : M →ₗ[K] TrivSqZeroExt A A :=
    ((TrivSqZeroExt.inlAlgHom K A A).toLinearMap.comp (TruncAlg.ι K p M)) +
      (((TrivSqZeroExt.inrHom A A).restrictScalars K).comp ((TruncAlg.ι K p M).comp D))
  have hf : ∀ v : M, f v ^ p = 0 := fun v ↦ by
    change (TrivSqZeroExt.inl (TruncAlg.ι K p M v) + TrivSqZeroExt.inr (TruncAlg.ι K p M (D v))) ^ p = 0
    rw [trivSqZeroExt_add_pow, TruncAlg.ι_pow_p, show p • (TruncAlg.ι K p M v ^ (p - 1) * TruncAlg.ι K p M (D v)) = 0 by
      rw [nsmul_eq_mul, ← map_natCast (algebraMap K A), CharP.cast_eq_zero K p, map_zero, zero_mul]]; simp
  let liftF : A →ₐ[K] TrivSqZeroExt A A := TruncAlg.lift f hf
  have hfst : ∀ x : A, TrivSqZeroExt.fst (liftF x) = x := AlgHom.congr_fun (TruncAlg.algHom_ext fun _ ↦ by simp [liftF, f]; rfl)
  { toLinearMap := ((TrivSqZeroExt.sndHom A A).restrictScalars K).comp liftF.toLinearMap
    map_one_eq_zero' := by simp
    leibniz' := fun _ _ ↦ by simp only [LinearMap.comp_apply, LinearMap.coe_restrictScalars, AlgHom.toLinearMap_apply, map_mul, TrivSqZeroExt.sndHom_apply, TrivSqZeroExt.snd_mul, hfst, smul_eq_mul, op_smul_eq_mul, mul_comm] }

/-- Degree-`a` Lie derivation `truncSymDeriv p a D : Module.End K (TruncSym K p M a)`. -/
noncomputable def truncSymDeriv (p a : ℕ) [Fact p.Prime] [CharP K p] (D : Module.End K M) :
    Module.End K (TruncSym K p M a) where
  toFun x := ⟨truncAlgDeriv p D x.1, by
    induction x.2 using Submodule.pow_induction_on_left' with
    | algebraMap r => rw [Derivation.map_algebraMap]; exact Submodule.zero_mem _
    | add _ _ _ _ _ ih1 ih2 => rw [map_add]; exact Submodule.add_mem _ ih1 ih2
    | mem_mul _ hm _ _ hy ih =>
      obtain ⟨v, rfl⟩ := hm
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, show truncAlgDeriv p D (TruncAlg.ι K p M v) = TruncAlg.ι K p M (D v) by simp [truncAlgDeriv]]
      exact Submodule.add_mem _ (by rw [Nat.succ_eq_add_one, add_comm]; exact TruncSym.mul_mem (TruncSym.ι_mem v) ih)
        (by rw [Nat.succ_eq_add_one, add_comm, mul_comm]; exact TruncSym.mul_mem (TruncSym.ι_mem (D v)) hy)⟩
  map_add' _ _ := Subtype.ext (map_add _ _ _); map_smul' c x := Subtype.ext ((truncAlgDeriv p D).toLinearMap.map_smul c x.1)

/-- In characteristic `p`, `D ^ p = 0` implies `(truncAlgDeriv p D) ^ p = 0`. -/
theorem truncAlgDeriv_pow_prime_eq_zero (p : ℕ) [Fact p.Prime] [CharP K p] {D : Module.End K M} (hD : D ^ p = 0) :
    (truncAlgDeriv p D).toLinearMap ^ p = 0 := by
  have hp : p.Prime := Fact.out
  have hι : ∀ (k : ℕ) (v : M), ((truncAlgDeriv p D).toLinearMap ^ k) (TruncAlg.ι K p M v) = TruncAlg.ι K p M ((D ^ k) v) := fun k ↦ by
    induction k with | zero => intro _; rfl | succ k ih => intro v; rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, ih]; simp [truncAlgDeriv]
  have hmul : ∀ u v : TruncAlg K p M, ((truncAlgDeriv p D).toLinearMap ^ p) (u * v) =
      ((truncAlgDeriv p D).toLinearMap ^ p) u * v + u * ((truncAlgDeriv p D).toLinearMap ^ p) v := fun u v ↦ by
    rw [derivation_pow_mul (truncAlgDeriv p D) p u v, Finset.sum_range_succ, show p = (p - 1) + 1 from (Nat.sub_add_cancel hp.one_le).symm, Finset.sum_range_succ']
    have hmid : ∑ k ∈ Finset.range (p - 1), (Nat.choose p (k + 1)) • (((truncAlgDeriv p D).toLinearMap ^ (k + 1)) u * ((truncAlgDeriv p D).toLinearMap ^ (p - (k + 1))) v) = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by rw [nsmul_eq_mul, ← map_natCast (algebraMap K _), (CharP.cast_eq_zero_iff K p _).mpr (prime_dvd_choose_self hp (by omega) (by have := Finset.mem_range.mp hk; omega)), map_zero, zero_mul]
    simp [hmid, Nat.choose_self, Nat.sub_add_cancel hp.one_le, add_comm]
  apply LinearMap.ext; intro z
  induction z using TruncAlg.induction with
  | algebraMap r => rw [← Nat.sub_add_cancel hp.one_le, pow_succ, Module.End.mul_apply]; change ((truncAlgDeriv p D).toLinearMap ^ (p - 1)) (truncAlgDeriv p D (algebraMap K _ r)) = 0; rw [Derivation.map_algebraMap, map_zero]
  | ι v => rw [hι p v, hD]; simp
  | mul _ _ ha hb => rw [hmul, ha, hb]; simp
  | add _ _ ha hb => rw [map_add, ha, hb]; simp

theorem truncSymDeriv_pow_prime_eq_zero (p a : ℕ) [Fact p.Prime] [CharP K p] {D : Module.End K M} (hD : D ^ p = 0) :
    truncSymDeriv p a D ^ p = 0 := by
  have hpow : ∀ (k : ℕ) (x : TruncSym K p M a), ((truncSymDeriv p a D ^ k) x : TruncAlg K p M) = ((truncAlgDeriv p D).toLinearMap ^ k) x.1 := fun k ↦ by
    induction k with | zero => intro _; rfl | succ k ih => intro x; rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply]; change truncAlgDeriv p D ((truncSymDeriv p a D ^ k) x).1 = _; rw [ih]; rfl
  exact LinearMap.ext fun x ↦ Subtype.ext <| by rw [hpow p x, truncAlgDeriv_pow_prime_eq_zero p hD]; rfl

/-- **Bottom-layer witness lemma**: `(N ^ k) v = 0` and `(N ^ (k - 1)) v ∉ range (N ^ k)` imply `1 ≤ blockCount (1 + N) k`. -/
theorem blockCount_pos_of_witness {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {N : Module.End K V} {k : ℕ} (hk : 1 ≤ k) {v : V} (hkill : (N ^ k) v = 0) (hnot : (N ^ (k - 1)) v ∉ LinearMap.range (N ^ k)) :
    1 ≤ blockCount (1 + N) k := by
  have hmem : (N ^ (k - 1)) v ∈ layerNum N k :=
    ⟨by rw [SetLike.mem_coe, LinearMap.mem_ker, ← Module.End.mul_apply, ← pow_succ', Nat.sub_add_cancel hk, hkill], ⟨v, rfl⟩⟩
  haveI : Nontrivial (BottomLayer N k) := ⟨⟨Submodule.Quotient.mk ⟨_, hmem⟩, 0, fun h0 ↦ hnot (Submodule.Quotient.mk_eq_zero _ |>.mp h0).2⟩⟩
  have hbl := finrank_bottomLayer_eq_blockCount (1 + N) hk; rw [add_sub_cancel_left] at hbl
  have := Module.finrank_pos (R := K) (M := BottomLayer N k); omega

/-- Forward Jordan shift `e_i ↦ e_{i + 1}` (`e_{p - 1} ↦ 0`) on `Fin p → K`. -/
@[expose] def shiftUp (K : Type*) [Field K] (p : ℕ) : Module.End K (Fin p → K) where
  toFun v i := if h : 0 < i.1 then v ⟨i.1 - 1, by omega⟩ else 0
  map_add' _ _ := by funext i; dsimp; split_ifs <;> simp
  map_smul' _ _ := by funext i; dsimp; split_ifs <;> simp

/-- Polynomial shift derivation `δ(X_i) = X_{i + 1}` (`δ(X_{p - 1}) = 0`) on `MvPolynomial (Fin p) R`. -/
@[expose] noncomputable def shiftUpDeriv (R : Type*) [CommRing R] (p : ℕ) :
    Derivation R (MvPolynomial (Fin p) R) (MvPolynomial (Fin p) R) :=
  MvPolynomial.mkDerivation R fun i : Fin p ↦ if h : i.1 + 1 < p then MvPolynomial.X ⟨i.1 + 1, h⟩ else 0

/-- **Exact derivation identity in `S^p(J_p)`**: `δ^(p - 1)(X_0^(p - 1) * X_1) = -X_1 ^ p`. -/
theorem mvPoly_shiftUpDeriv_pow_sub_one_eq_neg_X1_pow (p : ℕ) [Fact p.Prime] [CharP K p] :
    ((shiftUpDeriv K p).toLinearMap ^ (p - 1))
      (MvPolynomial.X ⟨0, (Fact.out : p.Prime).pos⟩ ^ (p - 1) * MvPolynomial.X ⟨1, (Fact.out : p.Prime).one_lt⟩) =
      -MvPolynomial.X ⟨1, (Fact.out : p.Prime).one_lt⟩ ^ p := by
  have hp : p.Prime := Fact.out; have hp_pos : 0 < p := hp.pos; have hp_gt1 : 1 < p := hp.one_lt; haveI : NeZero p := ⟨hp.ne_zero⟩
  have hX0 : ∀ {R : Type*} [CommRing R] (k : ℕ), ((shiftUpDeriv R p).toLinearMap ^ k) (MvPolynomial.X ⟨0, hp_pos⟩) =
      if h : k < p then MvPolynomial.X ⟨k, h⟩ else 0 := fun k ↦ by
    induction k with
    | zero => simp [hp_pos]
    | succ k ih =>
      rw [pow_succ', Module.End.mul_apply, ih]; split_ifs with h1 h2
      · change shiftUpDeriv _ p (MvPolynomial.X ⟨k, h1⟩) = _; simp [shiftUpDeriv, h2]
      · change shiftUpDeriv _ p (MvPolynomial.X ⟨k, h1⟩) = _; simp [shiftUpDeriv, h2]
      · omega
      · simp
  let Slt := (Fintype.piFinset (fun _ : Fin p ↦ Finset.range p)).filter (fun a ↦ ∑ t : Fin p, a t = p)
  have hZ_eq : ((shiftUpDeriv ℤ p).toLinearMap ^ (p - 1)) (MvPolynomial.X ⟨0, hp_pos⟩ ^ (p - 1) * MvPolynomial.X ⟨1, hp_gt1⟩) =
      ∑ a ∈ Slt, ((p - 1).factorial / ∏ t : Fin p, (a t).factorial) •
        ∏ t : Fin p, ((shiftUpDeriv ℤ p).toLinearMap ^ (a t)) (MvPolynomial.X ⟨0, hp_pos⟩) := by
    have hmul : p • ((shiftUpDeriv ℤ p).toLinearMap ^ (p - 1)) (MvPolynomial.X ⟨0, hp_pos⟩ ^ (p - 1) * MvPolynomial.X ⟨1, hp_gt1⟩) =
        p • ∑ a ∈ Slt, ((p - 1).factorial / ∏ t : Fin p, (a t).factorial) •
          ∏ t : Fin p, ((shiftUpDeriv ℤ p).toLinearMap ^ (a t)) (MvPolynomial.X ⟨0, hp_pos⟩) := by
      have hL : ((shiftUpDeriv ℤ p).toLinearMap ^ p) (MvPolynomial.X ⟨0, hp_pos⟩ ^ p) =
          p • ((shiftUpDeriv ℤ p).toLinearMap ^ (p - 1)) (MvPolynomial.X ⟨0, hp_pos⟩ ^ (p - 1) * MvPolynomial.X ⟨1, hp_gt1⟩) := by
        rw [← Nat.sub_add_cancel hp.one_le, pow_succ, Module.End.mul_apply]
        change ((shiftUpDeriv ℤ p).toLinearMap ^ (p - 1)) (shiftUpDeriv ℤ p _) = _
        rw [Derivation.leibniz_pow, smul_eq_mul, map_nsmul]; congr 2; simp [shiftUpDeriv, hp_gt1]
      rw [← hL, derivation_pow_self_pow (shiftUpDeriv ℤ p) p p (MvPolynomial.X ⟨0, hp_pos⟩),
        ← Finset.sum_subset (s₁ := Slt) (fun a ha ↦ Finset.mem_filter.mpr
          ⟨Fintype.mem_piFinset.mpr fun t ↦ Finset.mem_range.mpr (by have := Finset.mem_range.mp ((Fintype.mem_piFinset.mp (Finset.mem_filter.mp ha).1) t); omega), (Finset.mem_filter.mp ha).2⟩)
          (fun a ha hnot ↦ by
            obtain ⟨t, ht⟩ : ∃ t : Fin p, p ≤ a t := by
              by_contra hall; push_neg at hall
              exact hnot (Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun t ↦ Finset.mem_range.mpr (hall t), (Finset.mem_filter.mp ha).2⟩)
            rw [Finset.prod_eq_zero (Finset.mem_univ t) (by rw [hX0]; simp [show ¬ a t < p by omega]), smul_zero]),
        Finset.smul_sum]
      refine Finset.sum_congr rfl fun a ha ↦ ?_; rw [smul_smul]; congr 1
      have hcop := Nat.Coprime.prod_right fun t (_ : t ∈ Finset.univ) ↦ hp.coprime_iff_not_dvd.mpr
        (prime_not_dvd_factorial hp (Finset.mem_range.mp ((Fintype.mem_piFinset.mp (Finset.mem_filter.mp ha).1) t)))
      have hdvd_p : (∏ t : Fin p, (a t).factorial) ∣ p.factorial := (Finset.mem_filter.mp ha).2 ▸ prod_factorial_dvd_sum_factorial p a
      have hdvd_pm1 : (∏ t : Fin p, (a t).factorial) ∣ (p - 1).factorial := hcop.symm.dvd_of_dvd_mul_left ((Nat.mul_factorial_pred hp.ne_zero).symm ▸ hdvd_p)
      apply Nat.eq_of_mul_eq_mul_right (Finset.prod_pos fun _ _ ↦ Nat.factorial_pos _)
      rw [Nat.div_mul_cancel hdvd_p, mul_assoc, Nat.div_mul_cancel hdvd_pm1, Nat.mul_factorial_pred hp.ne_zero]
    ext d; have hd := congrArg (fun f : MvPolynomial (Fin p) ℤ ↦ f.coeff d) hmul
    rw [nsmul_eq_mul, nsmul_eq_mul, ← map_natCast (MvPolynomial.C : ℤ →+* _), MvPolynomial.coeff_C_mul, MvPolynomial.coeff_C_mul] at hd
    exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr hp.ne_zero) hd
  have hmap : ∀ (k : ℕ) (f : MvPolynomial (Fin p) ℤ),
      MvPolynomial.map (Int.castRingHom K) (((shiftUpDeriv ℤ p).toLinearMap ^ k) f) =
        ((shiftUpDeriv K p).toLinearMap ^ k) (MvPolynomial.map (Int.castRingHom K) f) := fun k ↦ by
    have h1 : ∀ g : MvPolynomial (Fin p) ℤ, MvPolynomial.map (Int.castRingHom K) (shiftUpDeriv ℤ p g) = shiftUpDeriv K p (MvPolynomial.map (Int.castRingHom K) g) := fun g ↦ by
      induction g using MvPolynomial.induction_on with
      | C _ => rw [MvPolynomial.map_C, ← MvPolynomial.algebraMap_eq, ← MvPolynomial.algebraMap_eq, Derivation.map_algebraMap, Derivation.map_algebraMap, map_zero]
      | add _ _ ha hb => simp [map_add, ha, hb]
      | mul_X _ _ ha => rw [Derivation.leibniz, map_add, smul_eq_mul, smul_eq_mul, map_mul, map_mul, map_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul, MvPolynomial.map_X, ha]; congr 2; simp only [shiftUpDeriv, MvPolynomial.mkDerivation_X]; split_ifs <;> simp
    induction k with | zero => intro _; rfl | succ k ih => intro f; rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply]; exact (h1 _).trans (congrArg _ (ih f))
  have hK := congrArg (MvPolynomial.map (Int.castRingHom K)) hZ_eq; rw [hmap] at hK
  simp only [map_mul, map_pow, MvPolynomial.map_X, map_sum, map_nsmul, map_prod] at hK; rw [hK]
  let eZ : Fin p ≃ ZMod p := (ZMod.finEquiv p).toEquiv
  let Sfin : Finset (ZMod p → Fin p) := Finset.univ.filter fun a ↦ ∑ t : ZMod p, (a t).1 = p
  let term : (ZMod p → Fin p) → MvPolynomial (Fin p) K := fun a ↦
    (((p - 1).factorial / ∏ t : ZMod p, (a t).1.factorial : ℕ) : K) • ∏ t : ZMod p, MvPolynomial.X (a t)
  rw [show ∑ a ∈ Slt, ((p - 1).factorial / ∏ t : Fin p, (a t).factorial) •
        ∏ t : Fin p, MvPolynomial.map (Int.castRingHom K) (((shiftUpDeriv ℤ p).toLinearMap ^ (a t)) (MvPolynomial.X ⟨0, hp_pos⟩)) =
      ∑ a ∈ Sfin, term a from
    Finset.sum_bij (fun a ha z ↦ ⟨a (eZ.symm z), Finset.mem_range.mp ((Fintype.mem_piFinset.mp (Finset.mem_filter.mp ha).1) (eZ.symm z))⟩)
      (fun a ha ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Fintype.sum_equiv eZ.symm _ _ fun _ ↦ rfl).trans (Finset.mem_filter.mp ha).2⟩)
      (fun _ _ _ _ h ↦ funext fun t ↦ by simpa using congrArg Fin.val (congrFun h (eZ t)))
      (fun b hb ↦ ⟨fun t ↦ (b (eZ t)).1, Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun t ↦ Finset.mem_range.mpr (b (eZ t)).2,
        (Fintype.sum_equiv eZ _ _ fun _ ↦ rfl).trans (Finset.mem_filter.mp hb).2⟩, funext fun z ↦ Fin.ext (by simp)⟩)
      fun a ha ↦ by
        rw [← Nat.cast_smul_eq_nsmul K]; dsimp only [term]; rw [(Fintype.prod_equiv eZ.symm _ _ fun _ ↦ rfl).symm]; congr 1
        rw [Finset.prod_congr rfl fun t _ ↦ by rw [hmap, MvPolynomial.map_X, hX0]; simp [Finset.mem_range.mp ((Fintype.mem_piFinset.mp (Finset.mem_filter.mp ha).1) t)]]
        exact (Fintype.prod_equiv eZ.symm _ _ fun _ ↦ rfl).symm]
  let a1 : ZMod p → Fin p := fun _ ↦ ⟨1, hp_gt1⟩
  rw [← Finset.add_sum_erase Sfin term (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [a1, ZMod.card]⟩)]
  have h1 : term a1 = -MvPolynomial.X ⟨1, hp_gt1⟩ ^ p := by
    simp only [term, a1, Nat.factorial_one, Finset.prod_const_one, Nat.div_one, Finset.prod_const, Finset.card_univ, ZMod.card]
    rw [show ((p - 1).factorial : K) = -1 by simpa using congrArg (ZMod.castHom dvd_rfl K) (ZMod.wilsons_lemma p), neg_one_smul]
  have hrest : ∑ a ∈ Sfin.erase a1, term a = 0 :=
    zmod_free_orbit_sum_zero (K := K) p (fun k a t ↦ a (t + k)) term (Sfin.erase a1)
      (fun _ ↦ funext fun _ ↦ by simp) (fun _ _ _ ↦ funext fun _ ↦ by simp [add_assoc])
      (fun a ha k ↦ Finset.mem_erase.mpr ⟨fun hEq ↦ (Finset.mem_erase.mp ha).1 (funext fun t ↦ by simpa [a1] using congrFun hEq (t - k)),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Fintype.sum_equiv (Equiv.addRight k) _ _ fun _ ↦ rfl).trans (Finset.mem_filter.mp (Finset.mem_erase.mp ha).2).2⟩⟩)
      (fun k a ↦ by dsimp only [term]; congr 1 <;> [congr 2; skip] <;> exact Fintype.prod_equiv (Equiv.addRight k) _ _ fun _ ↦ rfl)
      fun a ha k hk ↦ by
        by_contra hk0
        have hstep : ∀ m : ℕ, a ((m : ZMod p) * k) = a 0 := fun m ↦ by induction m with | zero => simp | succ m ihm => rw [Nat.cast_succ, add_mul, one_mul]; simpa [ihm] using congrFun hk _
        have hconst : ∀ t, a t = a 0 := fun t ↦ by have := hstep (t * k⁻¹).val; rwa [ZMod.natCast_zmod_val, mul_assoc, inv_mul_cancel₀ hk0, mul_one] at this
        have hsum_a := (Finset.mem_filter.mp (Finset.mem_erase.mp ha).2).2
        rw [show ∑ t : ZMod p, (a t).1 = p * (a 0).1 by simp [fun t ↦ congrArg Fin.val (hconst t), ZMod.card]] at hsum_a
        exact (Finset.mem_erase.mp ha).1 (funext fun t ↦ Fin.ext <| by rw [congrArg Fin.val (hconst t)]; nlinarith [hp.pos])
  rw [h1, hrest, add_zero]

/-- **Universal `N = 1` Lie-derivation parity failure on `T^p(J_p)`**: for every odd prime `p`,
`1 ≤ blockCount (1 + truncSymDeriv p p (shift K p)) (p - 1)` and odd-`p` parity fails. -/
theorem truncSym_prime_lie_has_even_block (p : ℕ) [Fact p.Prime] [CharP K p] (hp_odd : Odd p) :
    1 ≤ blockCount (1 + truncSymDeriv p p (shift K p)) (p - 1) ∧
    ¬ HasParity p (1 + truncSymDeriv p p (shift K p)) ((p * (p - 1) + 1 : ℕ) : ZMod 2) := by
  have hp : p.Prime := Fact.out; have hp_pos : 0 < p := hp.pos; have hp_gt1 : 1 < p := hp.one_lt; obtain ⟨t, ht⟩ := hp_odd
  let b := Pi.basisFun K (Fin p); let eAlg := truncAlgEquivTruncPoly (K := K) p b
  have heAlg_ι : ∀ i : Fin p, eAlg (TruncAlg.ι K p (Fin p → K) (b i)) = truncMk K (Fin p) p (MvPolynomial.X i) := fun i ↦ by
    change TruncAlg.lift _ _ (TruncAlg.ι K p (Fin p → K) (b i)) = _
    rw [TruncAlg.lift_ι, Finset.sum_eq_single i (fun j _ hji ↦ by simp [Basis.repr_self, Finsupp.single_eq_of_ne hji]) (fun h ↦ absurd (Finset.mem_univ i) h)]; simp [Basis.repr_self]
  have heAlg_deriv : ∀ f : MvPolynomial (Fin p) K,
      eAlg (truncAlgDeriv p (shiftUp K p) (eAlg.symm (truncMk K (Fin p) p f))) = truncMk K (Fin p) p (shiftUpDeriv K p f) := fun f ↦ by
    have hss : ∀ i : Fin p, shiftUp K p (b i) = if h : i.1 + 1 < p then b ⟨i.1 + 1, h⟩ else 0 := fun i ↦ funext fun j ↦ by
      dsimp [shiftUp, b, Pi.basisFun_apply]; split_ifs with h1 h2
      · simp only [Pi.single_apply, Fin.ext_iff]; exact ⟨fun h ↦ by omega, fun h ↦ by omega⟩
      · simp [Pi.single_apply, show (⟨j.1 - 1, by omega⟩ : Fin p) ≠ i from fun h ↦ by have := congrArg Fin.val h; have := j.2; dsimp at this; omega]
      · simp [Pi.single_apply, show j ≠ ⟨i.1 + 1, by assumption⟩ from fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega]
      · rfl
    induction f using MvPolynomial.induction_on with
    | C _ => rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, AlgEquiv.commutes, Derivation.map_algebraMap, map_zero, Derivation.map_algebraMap, map_zero]
    | add _ _ ha hb => simp [map_add, ha, hb]
    | mul_X _ i ha =>
      have hXi : eAlg.symm (truncMk K (Fin p) p (MvPolynomial.X i)) = TruncAlg.ι K p (Fin p → K) (b i) := eAlg.injective (by rw [AlgEquiv.apply_symm_apply, heAlg_ι])
      rw [map_mul, map_mul, Derivation.leibniz, map_add, smul_eq_mul, smul_eq_mul, map_mul, map_mul, AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply,
        ha, hXi, show truncAlgDeriv p (shiftUp K p) (TruncAlg.ι K p (Fin p → K) (b i)) = TruncAlg.ι K p (Fin p → K) (shiftUp K p (b i)) by simp [truncAlgDeriv],
        hss, Derivation.leibniz, map_add, smul_eq_mul, smul_eq_mul, map_mul, map_mul]
      congr 2; simp only [shiftUpDeriv, MvPolynomial.mkDerivation_X]; split_ifs <;> simp [heAlg_ι]
  have heAlg_pow : ∀ (k : ℕ) (f : MvPolynomial (Fin p) K),
      eAlg (((truncAlgDeriv p (shiftUp K p)).toLinearMap ^ k) (eAlg.symm (truncMk K (Fin p) p f))) =
        truncMk K (Fin p) p (((shiftUpDeriv K p).toLinearMap ^ k) f) := fun k ↦ by
    induction k with
    | zero => intro _; simp
    | succ k ih => intro f; rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply]; have := congrArg eAlg.symm (ih f); rw [AlgEquiv.symm_apply_apply] at this; rw [this]; exact heAlg_deriv _
  have hDpow_val : ∀ (k : ℕ) (x : TruncSym K p (Fin p → K) p), ((truncSymDeriv p p (shiftUp K p) ^ k) x).1 = ((truncAlgDeriv p (shiftUp K p)).toLinearMap ^ k) x.1 := fun k ↦ by
    induction k with | zero => intro _; rfl | succ k ih => intro x; rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply]; change truncAlgDeriv p _ ((truncSymDeriv p p _ ^ k) x).1 = _; rw [ih]; rfl
  let v1P : MvPolynomial (Fin p) K := MvPolynomial.X ⟨0, hp_pos⟩ ^ (p - 1) * MvPolynomial.X ⟨1, hp_gt1⟩
  let v1 : TruncSym K p (Fin p → K) p := ⟨TruncAlg.ι K p (Fin p → K) (b ⟨0, hp_pos⟩) ^ (p - 1) * TruncAlg.ι K p (Fin p → K) (b ⟨1, hp_gt1⟩),
    by have := TruncSym.mul_mem (by simpa using TruncSym.pow_mem (TruncSym.ι_mem (p := p) (b ⟨0, hp_pos⟩)) (p - 1)) (TruncSym.ι_mem (p := p) (b ⟨1, hp_gt1⟩)); rwa [Nat.sub_add_cancel hp.one_le] at this⟩
  have hv1_eq : v1.1 = eAlg.symm (truncMk K (Fin p) p v1P) := eAlg.injective (by simp [v1, v1P, heAlg_ι])
  have hkill : (truncSymDeriv p p (shiftUp K p) ^ (p - 1)) v1 = 0 := Subtype.ext <| eAlg.injective <| by
    rw [hDpow_val, hv1_eq, heAlg_pow, mvPoly_shiftUpDeriv_pow_sub_one_eq_neg_X1_pow p, map_neg, map_pow, truncMk_X_pow, neg_zero, map_zero]
  let yP : MvPolynomial (Fin p) K := ((shiftUpDeriv K p).toLinearMap ^ (p - 2)) v1P
  have hy_ne : truncMk K (Fin p) p yP ≠ 0 := by
    intro h0
    have hyP_hom : yP.IsHomogeneous p := by
      have hind : ∀ k, (((shiftUpDeriv K p).toLinearMap ^ k) v1P).IsHomogeneous p := fun k ↦ by
        induction k with
        | zero => have h1 := ((MvPolynomial.isHomogeneous_X K (⟨0, hp_pos⟩ : Fin p)).pow (p - 1)).mul (MvPolynomial.isHomogeneous_X K (⟨1, hp_gt1⟩ : Fin p)); rwa [one_mul, Nat.sub_add_cancel hp.one_le] at h1
        | succ k ih => rw [pow_succ', Module.End.mul_apply]; exact mkDeriv_shiftUp_isHomogeneous p ih
      exact hind (p - 2)
    have hcoeff0 : ∀ α : Fin p → Fin p, yP.coeff (Finsupp.equivFunOnFinite.symm fun i ↦ (α i).1) = 0 := fun α ↦ by
      simpa [truncPolyEquivFun_truncMk] using congrFun (congrArg (truncPolyEquivFun K (Fin p) p) h0) α
    have hy_pure : yP = ∑ i : Fin p, MvPolynomial.C (yP.coeff (Finsupp.single i p)) * MvPolynomial.X i ^ p := by
      ext m; rw [MvPolynomial.coeff_sum]
      by_cases hm : yP.coeff m = 0
      · rw [hm]; symm; refine Finset.sum_eq_zero fun i _ ↦ ?_; rw [MvPolynomial.coeff_C_mul, MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial]; split_ifs with hEq <;> [subst hEq; skip] <;> simp [hm]
      · have hdeg : ∑ i : Fin p, m i = p := by simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using hyP_hom hm
        by_cases hlt : ∀ i : Fin p, m i < p
        · exact absurd (hcoeff0 fun i ↦ ⟨m i, hlt i⟩) (by have : Finsupp.equivFunOnFinite.symm (fun i ↦ m i) = m := by ext i; rfl; rwa [this])
        · push_neg at hlt; obtain ⟨i₀, hi₀⟩ := hlt
          have hmi0 : m i₀ = p := le_antisymm (hdeg ▸ Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i₀)) hi₀
          have hms : m = Finsupp.single i₀ p := by
            ext i; by_cases hi : i = i₀ <;> [subst hi; skip]
            · simp [hmi0]
            · simp only [Finsupp.single_eq_of_ne hi]; have hle : m i + m i₀ ≤ ∑ j : Fin p, m j := by rw [← Finset.sum_pair hi]; exact Finset.sum_le_sum_of_subset (fun _ _ ↦ Finset.mem_univ _); omega
          subst hms; rw [Finset.sum_eq_single i₀ (fun i _ hi ↦ by
            have hne : Finsupp.single i p ≠ Finsupp.single i₀ p := fun h ↦ by have := congrArg (fun d : Fin p →₀ ℕ ↦ d i) h; simp [hi, hp.ne_zero] at this
            simp [MvPolynomial.X_pow_eq_monomial, hne]) (fun h ↦ absurd (Finset.mem_univ i₀) h)]; simp [MvPolynomial.X_pow_eq_monomial]
    have hd0 : shiftUpDeriv K p yP = 0 := by
      rw [hy_pure, map_sum]; refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, MvPolynomial.derivation_C, mul_zero, add_zero, Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul,
        show (p : MvPolynomial (Fin p) K) = 0 by rw [← map_natCast (algebraMap K _), CharP.cast_eq_zero K p, map_zero], zero_mul, mul_zero]
    have hd_neg : shiftUpDeriv K p yP = -MvPolynomial.X ⟨1, hp_gt1⟩ ^ p := by
      have : shiftUpDeriv K p yP = ((shiftUpDeriv K p).toLinearMap ^ (p - 1)) v1P := by rw [show p - 1 = (p - 2) + 1 by omega, pow_succ', Module.End.mul_apply]; rfl
      rw [this]; exact mvPoly_shiftUpDeriv_pow_sub_one_eq_neg_X1_pow p
    have := congrArg (fun g : MvPolynomial (Fin p) K ↦ g.coeff (Finsupp.single ⟨1, hp_gt1⟩ p)) (hd0.symm.trans hd_neg)
    simp [MvPolynomial.X_pow_eq_monomial] at this
  have hnot_range : (truncSymDeriv p p (shiftUp K p) ^ (p - 2)) v1 ∉ LinearMap.range (truncSymDeriv p p (shiftUp K p) ^ (p - 1)) := by
    rintro ⟨z, hz⟩
    obtain ⟨α, hα_ne⟩ : ∃ α : Fin p → Fin p, truncPolyEquivFun K (Fin p) p (truncMk K (Fin p) p yP) α ≠ 0 := by
      by_contra hall; push_neg at hall; exact hy_ne ((truncPolyEquivFun K (Fin p) p).injective (by rw [map_zero]; exact funext hall))
    have hyP_wt : ∀ k m, (((shiftUpDeriv K p).toLinearMap ^ k) v1P).coeff m ≠ 0 → ∑ i : Fin p, i.1 * m i = 1 + k := fun k ↦ by
      induction k with
      | zero =>
        intro m hm
        have hv1m : v1P = MvPolynomial.monomial (Finsupp.single ⟨0, hp_pos⟩ (p - 1) + Finsupp.single ⟨1, hp_gt1⟩ 1) 1 := by
          simp [v1P, MvPolynomial.X_pow_eq_monomial, MvPolynomial.X, MvPolynomial.monomial_mul_monomial]
        rw [hv1m, MvPolynomial.coeff_monomial] at hm; split_ifs at hm with hEq
        · subst hEq; simp_rw [Finsupp.add_apply, mul_add, Finset.sum_add_distrib]
          rw [Finset.sum_eq_single ⟨0, hp_pos⟩ (fun j _ hj ↦ by simp [Finsupp.single_eq_of_ne hj]) (fun h ↦ absurd (Finset.mem_univ _) h),
            Finset.sum_eq_single ⟨1, hp_gt1⟩ (fun j _ hj ↦ by simp [Finsupp.single_eq_of_ne hj]) (fun h ↦ absurd (Finset.mem_univ _) h)]; simp
        · exact absurd rfl hm
      | succ k ih => intro m hm; rw [pow_succ', Module.End.mul_apply] at hm; exact mkDeriv_shiftUp_weight_rel p Eq (fun _ _ h ↦ by omega) ih m hm
    have hα_wt : ∑ i : Fin p, i.1 * (α i).1 = p - 1 := by
      have := hyP_wt (p - 2) (Finsupp.equivFunOnFinite.symm fun i ↦ (α i).1) (by simpa [truncPolyEquivFun_truncMk] using hα_ne)
      simp only [Finsupp.equivFunOnFinite_symm_apply_apply] at this; omega
    let cFun := truncSymCoordEquiv (K := K) p p b z
    let zP : MvPolynomial (Fin p) K := ∑ β : MonIdxTrunc (Fin p) p p, cFun β • MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun i ↦ (β.1 i).1) 1
    have hz_eq : z.1 = eAlg.symm (truncMk K (Fin p) p zP) := eAlg.injective <| (truncPolyEquivFun K (Fin p) p).injective <| funext fun γ ↦ by
      rw [AlgEquiv.apply_symm_apply, truncPolyEquivFun_truncMk, MvPolynomial.coeff_sum]
      by_cases hsum : ∑ i : Fin p, (γ i).1 = p
      · rw [Finset.sum_eq_single (⟨γ, hsum⟩ : MonIdxTrunc (Fin p) p p) (fun β _ hβγ ↦ by
          have hne : Finsupp.equivFunOnFinite.symm (fun i ↦ (β.1 i).1) ≠ Finsupp.equivFunOnFinite.symm (fun i ↦ (γ i).1) := fun h ↦
            hβγ (Subtype.ext <| funext fun i ↦ Fin.ext (by simpa using congrArg (fun d : Fin p →₀ ℕ ↦ d i) h))
          simp [MvPolynomial.coeff_smul, MvPolynomial.coeff_monomial, hne]) (fun h ↦ absurd (Finset.mem_univ _) h)]
        simp [cFun, MvPolynomial.coeff_smul, MvPolynomial.coeff_monomial]; rfl
      · rw [Finset.sum_eq_zero fun β _ ↦ by
          have hne : Finsupp.equivFunOnFinite.symm (fun i ↦ (β.1 i).1) ≠ Finsupp.equivFunOnFinite.symm (fun i ↦ (γ i).1) := fun h ↦
            hsum <| by have := congrArg (fun d : Fin p →₀ ℕ ↦ ∑ i : Fin p, d i) h; simpa using this.symm.trans β.2
          simp [MvPolynomial.coeff_smul, MvPolynomial.coeff_monomial, hne]]
        change truncPolyEquivFun K (Fin p) p (eAlg ((truncSymCoordEquiv (K := K) p p b).symm cFun).1) γ = 0
        rw [show cFun = ∑ β, cFun β • Pi.single β (1 : K) by funext β; simp [Finset.sum_apply, Pi.single_apply],
          map_sum, Submodule.coe_sum, map_sum, map_sum, Finset.sum_apply]
        refine Finset.sum_eq_zero fun β _ ↦ ?_; rw [map_smul, SetLike.val_smul, map_smul, map_smul, Pi.smul_apply, smul_eq_mul]
        have hbasis : eAlg ((truncSymCoordEquiv (K := K) p p b).symm (Pi.single β 1)).1 = ∏ i : Fin p, truncMk K (Fin p) p (MvPolynomial.X i) ^ (β.1 i).1 := by
          have h1 : ((truncSymCoordEquiv (K := K) p p b).symm (Pi.single β 1)).1 = ∏ i : Fin p, TruncAlg.ι K p (Fin p → K) (b i) ^ (β.1 i).1 := by
            change ((Pi.basisFun K _).constr K _ (Pi.basisFun K _ β)).1 = _; simp [Basis.constr_basis]
          rw [h1, map_prod]; exact Finset.prod_congr rfl fun i _ ↦ by rw [map_pow, heAlg_ι]
        rw [hbasis, truncPolyEquivFun_prod_X, if_neg fun hEq ↦ hsum (hEq ▸ β.2), mul_zero]
    have hzP_wt : ∀ k m, (((shiftUpDeriv K p).toLinearMap ^ k) zP).coeff m ≠ 0 → 1 + k ≤ ∑ i : Fin p, i.1 * m i := fun k ↦ by
      induction k with
      | zero =>
        intro m hm; rw [MvPolynomial.coeff_sum] at hm; obtain ⟨β, _, hβ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
        rw [MvPolynomial.coeff_smul, MvPolynomial.coeff_monomial] at hβ; split_ifs at hβ with hEq
        · subst hEq; by_contra h0; push_neg at h0
          have hs0 : ∑ i : Fin p, i.1 * (β.1 i).1 = 0 := by simpa using Nat.eq_zero_of_le_zero (by omega)
          have htot := β.2; rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, hp_pos⟩ : Fin p)),
            Finset.sum_eq_zero fun i hi ↦ (Nat.mul_eq_zero.mp (Finset.sum_eq_zero_iff.mp hs0 i (Finset.mem_univ i))).resolve_left
              (fun h ↦ (Finset.mem_erase.mp hi).1 (Fin.ext h)), add_zero] at htot
          have := (β.1 ⟨0, hp_pos⟩).2; omega
        · simp at hβ
      | succ k ih => intro m hm; rw [pow_succ', Module.End.mul_apply] at hm; exact mkDeriv_shiftUp_weight_rel p (fun a b ↦ b ≤ a) (fun _ _ h ↦ by omega) ih m hm
    have hEq_mk : truncMk K (Fin p) p (((shiftUpDeriv K p).toLinearMap ^ (p - 1)) zP) = truncMk K (Fin p) p yP := by
      have hz' := congrArg (fun x : TruncSym K p (Fin p → K) p ↦ eAlg x.1) hz
      rwa [hDpow_val, hDpow_val, hz_eq, hv1_eq, heAlg_pow, heAlg_pow] at hz'
    have hnz : (((shiftUpDeriv K p).toLinearMap ^ (p - 1)) zP).coeff (Finsupp.equivFunOnFinite.symm fun i ↦ (α i).1) ≠ 0 := by
      rw [← truncPolyEquivFun_truncMk, hEq_mk]; exact hα_ne
    have hge := hzP_wt (p - 1) _ hnz; simp only [Finsupp.equivFunOnFinite_symm_apply_apply] at hge; omega
  have hbc_up : 1 ≤ blockCount (1 + truncSymDeriv p p (shiftUp K p)) (p - 1) :=
    blockCount_pos_of_witness (by omega : 1 ≤ p - 1) hkill (by rwa [show p - 1 - 1 = p - 2 by omega])
  let eRev : (Fin p → K) ≃ₗ[K] (Fin p → K) := LinearEquiv.funCongrLeft K K ⟨Fin.rev, Fin.rev, Fin.rev_rev, Fin.rev_rev⟩
  have heRev_shift : ∀ v : Fin p → K, eRev (shift K p v) = shiftUp K p (eRev v) := fun v ↦ funext fun i ↦ by
    dsimp [eRev, shift, shiftUp]; split_ifs <;> [rw [LinearMap.proj_apply]; omega; omega; rfl]; congr 1; exact Fin.ext (by dsimp [Fin.rev]; omega)
  have hbc : 1 ≤ blockCount (1 + truncSymDeriv p p (shift K p)) (p - 1) := by
    rwa [blockCount_conj _ _ (truncSymMapLinearEquiv p p eRev) (fun x ↦ by
      simp only [LinearMap.add_apply, Module.End.one_apply, map_add]; congr 1; apply Subtype.ext
      change TruncAlg.map (p := p) eRev.toLinearMap (truncAlgDeriv p (shift K p) x.1) = truncAlgDeriv p (shiftUp K p) (TruncAlg.map (p := p) eRev.toLinearMap x.1)
      induction x.1 using TruncAlg.induction with
      | algebraMap _ => rw [Derivation.map_algebraMap, map_zero, AlgHom.commutes, Derivation.map_algebraMap]
      | ι v => simp only [show ∀ D w, truncAlgDeriv p D (TruncAlg.ι K p (Fin p → K) w) = TruncAlg.ι K p (Fin p → K) (D w) from fun _ _ ↦ by simp [truncAlgDeriv], TruncAlg.map_ι]; exact congrArg _ (heRev_shift v)
      | mul _ _ h₁ h₂ => rw [Derivation.leibniz, map_add, smul_eq_mul, smul_eq_mul, map_mul, map_mul, map_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul, h₁, h₂]
      | add _ _ h₁ h₂ => simp [map_add, h₁, h₂]) (p - 1)]
  refine ⟨hbc, fun hP ↦ ?_⟩
  have hpar := hP (p - 1) (Nat.not_dvd_of_pos_of_lt (by omega) (by omega)) (by omega)
  have hpm1 : ((p - 1 : ℕ) : ZMod 2) = 0 := by rw [show p - 1 = 2 * t by omega]; push_cast; simp
  rw [hpm1, Nat.cast_add, Nat.cast_mul, hpm1, mul_zero, zero_add, Nat.cast_one] at hpar; exact zero_ne_one hpar

/-- **Universal `N = 1` Height-1 vs. Height-`∞` Separation on `T^p(J_p)`**: height-1 `C_p` satisfies
parity on `T^p(J_p)`, while height-`∞` Lie derivation has an even block `J_{p - 1}` and fails parity. -/
theorem barrier_N1_truncSym_prime_height1_vs_lie (p : ℕ) [Fact p.Prime] [CharP K p] (hp_odd : Odd p) :
    HasParity p (truncSymMap p p (jordanBlock K p)) ((p * (p - 1) + 1 : ℕ) : ZMod 2) ∧
    (1 ≤ blockCount (1 + truncSymDeriv p p (shift K p)) (p - 1) ∧
      ¬ HasParity p (1 + truncSymDeriv p p (shift K p)) ((p * (p - 1) + 1 : ℕ) : ZMod 2)) := by
  have hp : p.Prime := Fact.out; obtain ⟨t, ht⟩ := hp_odd
  have hpm1 : ((p - 1 : ℕ) : ZMod 2) = 0 := by rw [show p - 1 = 2 * t by omega]; push_cast; simp
  refine ⟨?_, truncSym_prime_lie_has_even_block p ⟨t, ht⟩⟩
  rw [Nat.cast_add, Nat.cast_mul, hpm1, mul_zero, zero_add, Nat.cast_one]
  intro c hc hne
  have hc1 : 1 ≤ c := Nat.pos_of_ne_zero fun h0 ↦ hc (h0 ▸ dvd_zero p)
  have hcp : c < p := by
    by_contra hge
    have hpow := truncSymMap_one_add_sub_one_pow_prime (K := K) p (shift_pow_self K p) p
    exact hne (blockCount_eq_zero_of_sub_one_pow_eq_zero hpow (by have : c ≠ p := fun h ↦ hc (h ▸ dvd_rfl); omega))
  have hbc := blockCount_truncSym_prime_jordanBlock_le_prime (K := K) p ⟨t, ht⟩ hp.one_le le_rfl hc1 hcp
  rw [show p + 1 - p = 1 by omega] at hbc; rw [hbc] at hne
  have : c = 1 := by by_contra h; simp [h] at hne
  rw [this, Nat.cast_one]

end UniversalN1TruncSymLieFoil

/-! ### 4. Formal-Group Height `h ≥ 2` Hopf Collapse at `N = 1` -/

section FormalGroupHeightGeTwoCollapse

/-- For `x ^ p = 0` and `y ^ p = 0`, every monomial `x ^ i * y ^ j` with `i + j ≥ 2p - 1` vanishes. -/
theorem pow_mul_pow_eq_zero_of_add_ge {R : Type*} [Ring R] {p i j : ℕ} {x y : R}
    (hx : x ^ p = 0) (hy : y ^ p = 0) (hdeg : 2 * p - 1 ≤ i + j) : x ^ i * y ^ j = 0 := by
  by_cases hi : p ≤ i
  · rw [show i = p + (i - p) by omega, pow_add, hx, zero_mul, zero_mul]
  · rw [show j = p + (j - p) by omega, pow_add, hy, zero_mul, mul_zero]

/-- **Formal-group height `h ≥ 2` collapse at `N = 1`**: any bivariate polynomial agreeing with
`X_0 + X_1` below degree `p^2` evaluates identically to `x + y` whenever `x ^ p = 0, y ^ p = 0`. -/
theorem formalGroup_height_ge_two_eval_eq_add {K R : Type*} [Field K] [CommRing R] [Algebra K R]
    {p : ℕ} (hp2 : 2 ≤ p) (F : MvPolynomial (Fin 2) K)
    (hF : ∀ m ∈ (F - (MvPolynomial.X 0 + MvPolynomial.X 1)).support, p ^ 2 ≤ m 0 + m 1)
    {x y : R} (hx : x ^ p = 0) (hy : y ^ p = 0) : MvPolynomial.aeval ![x, y] F = x + y := by
  set G := F - (MvPolynomial.X 0 + MvPolynomial.X 1)
  have hG0 : MvPolynomial.aeval ![x, y] G = 0 := by
    rw [G.as_sum, map_sum]; refine Finset.sum_eq_zero fun m hm ↦ ?_
    rw [MvPolynomial.aeval_monomial, Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _), Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have := hF m hm; have : 2 * p ≤ p ^ 2 := by nlinarith
    rw [pow_mul_pow_eq_zero_of_add_ge hx hy (by omega), mul_zero]
  rw [show F = MvPolynomial.X 0 + MvPolynomial.X 1 + G by simp [G], map_add, map_add, MvPolynomial.aeval_X, MvPolynomial.aeval_X, hG0, add_zero]; simp

/-- Packaged `N = 1` height `h ≥ 2` Hopf collapse + `T^p(J_p)` parity failure barrier. -/
theorem barrier_N1_height_ge_two_collapse {K : Type*} [Field K] (p : ℕ) [Fact p.Prime] [CharP K p] (hp_odd : Odd p)
    (F : MvPolynomial (Fin 2) K) (hF : ∀ m ∈ (F - (MvPolynomial.X 0 + MvPolynomial.X 1)).support, p ^ 2 ≤ m 0 + m 1) :
    (∀ {R : Type*} [CommRing R] [Algebra K R] {x y : R}, x ^ p = 0 → y ^ p = 0 → MvPolynomial.aeval ![x, y] F = x + y) ∧
    (1 ≤ blockCount (1 + truncSymDeriv p p (shift K p)) (p - 1) ∧
      ¬ HasParity p (1 + truncSymDeriv p p (shift K p)) ((p * (p - 1) + 1 : ℕ) : ZMod 2)) :=
  ⟨fun hx hy ↦ formalGroup_height_ge_two_eval_eq_add (Fact.out : p.Prime).two_le F hF hx hy,
    truncSym_prime_lie_has_even_block p hp_odd⟩

end FormalGroupHeightGeTwoCollapse

/-! ### 5. Graded `q`-Binomial Trace Collapse for `e_1` on `Λ^*(J_d)` -/

section GradedQBinomialTraceCollapse

variable {L : Type*} [Field L]

/-- Quantum integer `[c]_s = ∑_{t=0}^{c-1} s^(2t - (c - 1))`. -/
@[expose] def qInt (s : L) (c : ℕ) : L := ∑ t ∈ Finset.range c, s ^ (2 * (t : ℤ) - ((c : ℤ) - 1))

/-- **Annihilation of `I_p`**: for `s ≠ 0` with `s^(2p) = 1` and `s^2 ≠ 1`, `[c]_s = 0` when `p ∣ c`. -/
theorem qInt_eq_zero_of_dvd {p c : ℕ} {s : L} (hs : s ≠ 0) (hs2p : s ^ (2 * p) = 1) (hs2 : s ^ 2 ≠ 1) (hdvd : p ∣ c) :
    qInt s c = 0 := by
  have hmul : (s - s⁻¹) * qInt s c = s ^ (c : ℤ) - s ^ (-(c : ℤ)) := by
    have htele : ∀ n : ℕ, ∑ t ∈ Finset.range n, (s ^ (2 * ((t + 1 : ℕ) : ℤ) - (n : ℤ)) - s ^ (2 * (t : ℤ) - (n : ℤ))) =
        s ^ (n : ℤ) - s ^ (-(n : ℤ)) := fun n ↦ by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ, show ∑ t ∈ Finset.range n, (s ^ (2 * ((t + 1 : ℕ) : ℤ) - ((n + 1 : ℕ) : ℤ)) - s ^ (2 * (t : ℤ) - ((n + 1 : ℕ) : ℤ))) =
            s⁻¹ * ∑ t ∈ Finset.range n, (s ^ (2 * ((t + 1 : ℕ) : ℤ) - (n : ℤ)) - s ^ (2 * (t : ℤ) - (n : ℤ))) by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ ?_; rw [mul_sub, ← zpow_neg_one s, ← zpow_add₀ hs, ← zpow_add₀ hs]; congr 2 <;> push_cast <;> ring,
          ih, mul_sub, ← zpow_neg_one s, ← zpow_add₀ hs, ← zpow_add₀ hs,
          show (-1 : ℤ) + (n : ℤ) = 2 * (n : ℤ) - ((n + 1 : ℕ) : ℤ) by push_cast; ring,
          show 2 * ((n + 1 : ℕ) : ℤ) - ((n + 1 : ℕ) : ℤ) = ((n + 1 : ℕ) : ℤ) by push_cast; ring,
          show (-1 : ℤ) + -(n : ℤ) = -((n + 1 : ℕ) : ℤ) by push_cast; ring]; ring
    dsimp [qInt]; rw [Finset.mul_sum, ← htele c]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [sub_mul, ← zpow_one_add₀ hs, ← zpow_neg_one s, ← zpow_add₀ hs]; congr 2 <;> push_cast <;> ring
  have hdiff_ne : s - s⁻¹ ≠ 0 := fun h0 ↦ hs2 <| by rw [sq]; conv_rhs => rw [← mul_inv_cancel₀ hs, ← sub_eq_zero.mp h0]
  obtain ⟨k, rfl⟩ := hdvd
  have hsc : s ^ (2 * (p * k)) = 1 := by rw [show 2 * (p * k) = (2 * p) * k by ring, pow_mul, hs2p, one_pow]
  have hrhs : s ^ ((p * k : ℕ) : ℤ) - s ^ (-((p * k : ℕ) : ℤ)) = 0 := sub_eq_zero.mpr <|
    mul_left_cancel₀ (zpow_ne_zero ((p * k : ℕ) : ℤ) hs) <| by
      rw [← zpow_add₀ hs, ← zpow_add₀ hs, add_neg_cancel, zpow_zero,
        show ((p * k : ℕ) : ℤ) + ((p * k : ℕ) : ℤ) = ((2 * (p * k) : ℕ) : ℤ) by push_cast; ring, zpow_natCast, hsc]
  rw [hrhs] at hmul; exact (mul_eq_zero.mp hmul).resolve_left hdiff_ne

/-- Offset-weighted graded trace generating polynomial of `Λ^*(J_d)`. -/
@[expose] noncomputable def gradedTraceLambdaPoly (s : L) (d : ℕ) : L[X] :=
  ∑ a ∈ Finset.range (d + 1), C (∑ S ∈ (Finset.univ : Finset (Fin d)).powersetCard a, ∏ j ∈ S, s ^ (2 * (j.1 : ℤ) - ((d : ℤ) - 1))) * X ^ a

/-- Elementary symmetric factorization `gradedTraceLambdaPoly s d = ∏_{j=0}^{d-1} (1 + s^(2j-(d-1)) X)`. -/
theorem gradedTraceLambdaPoly_eq_prod (s : L) (d : ℕ) :
    gradedTraceLambdaPoly s d = ∏ j : Fin d, (1 + C (s ^ (2 * (j.1 : ℤ) - ((d : ℤ) - 1))) * X) := by
  rw [Finset.prod_one_add, ← Finset.sum_fiberwise_of_maps_to (t := Finset.range (d + 1)) (g := Finset.card)
    fun S _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (by simpa using Finset.card_le_univ S))]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [show (Finset.univ : Finset (Fin d)).powerset.filter (fun S ↦ S.card = a) = (Finset.univ : Finset (Fin d)).powersetCard a by ext S; simp [Finset.mem_powersetCard],
    map_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun S hS ↦ by rw [Finset.prod_mul_distrib, Finset.prod_const, (Finset.mem_powersetCard.mp hS).2, map_prod]

/-- Common `p * k` factorization of `gradedTraceLambdaPoly s (p * k)` for `2p`-th roots of unity. -/
theorem gradedTraceLambdaPoly_mul_prime (p : ℕ) [Fact p.Prime] (hp_odd : Odd p) (k : ℕ)
    {s : L} (hs_ne : s ≠ 0) (hs2p : s ^ (2 * p) = 1) (hs2 : s ^ 2 ≠ 1) :
    gradedTraceLambdaPoly s (p * k) = (1 + C ((s ^ (p : ℕ)) ^ (1 - ((p * k : ℕ) : ℤ))) * X ^ p) ^ k := by
  have hp : p.Prime := Fact.out; rw [gradedTraceLambdaPoly_eq_prod]
  let e : Fin k × Fin p ≃ Fin (p * k) :=
    ⟨fun qr ↦ ⟨qr.1.1 * p + qr.2.1, by nlinarith [qr.1.2, qr.2.2]⟩,
     fun j ↦ (⟨j.1 / p, Nat.div_lt_of_lt_mul (by linarith [j.2])⟩, ⟨j.1 % p, Nat.mod_lt _ hp.pos⟩),
     fun ⟨⟨q, _⟩, ⟨r, hr⟩⟩ ↦ by apply Prod.ext <;> apply Fin.ext <;> dsimp; · rw [mul_comm q p, Nat.mul_add_div hp.pos, Nat.div_eq_of_lt hr, add_zero]; · rw [mul_comm q p, Nat.mul_add_mod, Nat.mod_eq_of_lt hr],
     fun ⟨_, _⟩ ↦ Fin.ext (by dsimp; rw [mul_comm, Nat.div_add_mod])⟩
  rw [← Fintype.prod_equiv e (fun qr ↦ 1 + C (s ^ (2 * ((e qr).1 : ℤ) - (((p * k : ℕ) : ℤ) - 1))) * X) _ (fun _ ↦ rfl), Fintype.prod_prod_type]
  let u : L := s ^ (1 - ((p * k : ℕ) : ℤ))
  have hinner : ∀ q : Fin k, ∏ r : Fin p, (1 + C (s ^ (2 * ((e (q, r)).1 : ℤ) - (((p * k : ℕ) : ℤ) - 1))) * X) = 1 + C (u ^ p) * X ^ p := fun q ↦ by
    rw [← prod_one_add_root_pow p hp_odd (by rw [← pow_mul]; exact hs2p) hs2 u]; refine Finset.prod_congr rfl fun r _ ↦ ?_; congr 2
    rw [show 2 * ((e (q, r)).1 : ℤ) - (((p * k : ℕ) : ℤ) - 1) = ((2 * p : ℕ) : ℤ) * (q.1 : ℤ) + (1 - ((p * k : ℕ) : ℤ)) + ((2 * r.1 : ℕ) : ℤ) by dsimp [e]; ring,
      zpow_add₀ hs_ne, zpow_add₀ hs_ne, zpow_mul]; simp only [zpow_natCast, hs2p, one_pow, one_mul, pow_mul, u]
  simp_rw [hinner]; rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    show u ^ p = (s ^ p) ^ (1 - ((p * k : ℕ) : ℤ)) by dsimp [u]; rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast]]

/-- **Graded trace collapse (`s ^ p = +1`)**: `gradedTraceLambdaPoly s (p * k) = (1 + X ^ p) ^ k`. -/
theorem gradedTraceLambdaPoly_mul_prime_of_pow_eq_one (p : ℕ) [Fact p.Prime] (hp_odd : Odd p)
    (k : ℕ) {s : L} (hsp : s ^ p = 1) (hs2 : s ^ 2 ≠ 1) :
    gradedTraceLambdaPoly s (p * k) = (1 + X ^ p) ^ k := by
  have hs_ne : s ≠ 0 := fun h0 ↦ by rw [h0, zero_pow (Fact.out : p.Prime).ne_zero] at hsp; exact zero_ne_one hsp
  rw [gradedTraceLambdaPoly_mul_prime p hp_odd k hs_ne (by rw [mul_comm, pow_mul, hsp, one_pow]) hs2, hsp, one_zpow, map_one, one_mul]

/-- **Graded trace collapse (`s ^ p = -1`)**: `gradedTraceLambdaPoly s (p * k) = (1 + C ((-1)^(k + 1)) * X ^ p) ^ k`. -/
theorem gradedTraceLambdaPoly_mul_prime_of_pow_eq_neg_one (p : ℕ) [Fact p.Prime] (hp_odd : Odd p)
    (k : ℕ) {s : L} (hsp : s ^ p = -1) (hs2 : s ^ 2 ≠ 1) :
    gradedTraceLambdaPoly s (p * k) = (1 + C ((-1 : L) ^ (k + 1)) * X ^ p) ^ k := by
  have hneg1 : (-1 : L) ≠ 0 := neg_ne_zero.mpr one_ne_zero
  have hs_ne : s ≠ 0 := fun h0 ↦ by rw [h0, zero_pow (Fact.out : p.Prime).ne_zero] at hsp; exact hneg1 hsp.symm
  rw [gradedTraceLambdaPoly_mul_prime p hp_odd k hs_ne (by rw [mul_comm, pow_mul, hsp]; norm_num) hs2, hsp]
  obtain ⟨t, ht⟩ := hp_odd
  rw [show (1 : ℤ) - ((p * k : ℕ) : ℤ) = ((k + 1 : ℕ) : ℤ) + 2 * (-(((t + 1) * k : ℕ) : ℤ)) by rw [ht]; push_cast; ring,
    zpow_add₀ hneg1, zpow_natCast, zpow_mul, show (-1 : L) ^ (2 : ℤ) = 1 by norm_num, one_zpow, mul_one]

end GradedQBinomialTraceCollapse

end

end OddPBarriers
