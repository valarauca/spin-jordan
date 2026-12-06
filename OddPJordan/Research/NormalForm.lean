module

public import JordanCore.Exterior
public import JordanCore.PolySym
public import Mathlib.LinearAlgebra.ExteriorPower.Basis
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
import JordanCore.Basic
import JordanCore.KrullSchmidt
import JordanCore.MatrixRank
import OddPJordan.Engine.VerP
import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.NumberTheory.Wilson
import Mathlib.RingTheory.MvPolynomial.Symmetric.FundamentalTheorem
import Mathlib.RingTheory.MvPolynomial.Symmetric.NewtonIdentities
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.ExteriorPower.Basic
import TauCeti.LinearAlgebra.ExteriorPower.WedgePairing

set_option linter.style.header false

/-!
# Normal Form for Symmetric Operators on `Λ^a(J_d)` and Lefschetz Reductions

Formalizes the normal-form theory for symmetric operators on `Alt_d ≅ Λ^a(J_d)` and Lefschetz
reductions on top of `JordanCore.PolySym` (`TruncPoly`), `JordanCore.Exterior`,
`JordanCore.MatrixRank`, and `OddPJordan.Engine.VerP`:

* `lefschetz_sec1_pieri_dictionary`: Pieri dictionary `⋀^a(J_d) ≃ₗ[K] AltSpace K a d`
  intertwining `derivationExt a (shift K d)` with `e_1` and `extMap a (jordanBlock K d) - 1`
  with `H_m = ∏ (1 + y_i) - 1`.
* `normal_form_lemma1_unit_and_subst`: symmetric units and `S_a`-equivariant substitutions
  preserve full Jordan type on `Alt_d`.
* `normal_form_lemma2_powerSumIdeal`: in char `p`, `powerSumIdeal = nonPrimeEsymmIdeal` and
  `Sym / J ≃ₐ[K] K[e_{mp}]`.
* `normal_form_lemma3_order_reduction`: order-by-order removal of terms in `J` and `e_p · Sym`.
* `normal_form_theorem4_a_lt_p`, `normal_form_theorem4_p_le_a_lt_2p`: normal form `f ~ e_1` for
  `a < p` and `f ~ e_1 + λ e_p + O(p + 1)` (`~ e_1 + λ e_p` when `λ ≠ 0`) for `p ≤ a < 2p`.
* `normal_form_proposition5_group_lambda_one`: `H_m ~ e_1 + e_p + O(p + 1)` (`λ = 1`) via the
  Wilson polynomial.
* `normal_form_corollary6_a_lt_p`, `normal_form_corollary6_group_eq_e1_add_ep`: full Jordan-type
  normal forms for `extMap a (jordanBlock K d)` (`a < p` and `p ≤ a < 2p`).
* `lefschetz_sec3_mcninch_schur`: McNinch's theorem for every `K[S_a]`-idempotent on `TruncPoly`.
* `lefschetz_sec3_cor2_lambda_p_diff_additive`: additivity of `Λ^p_m - Λ^p_a` over direct sums.
* `lefschetz_sec5_AB_implies_parity`: Conjectures A and B imply the parity law `P(d)` at `(a, d)`.
-/

namespace OddPJordan

open Module JordanCore MvPolynomial
open scoped TensorProduct

/-! ### Private Algebraic, Polynomial, Matrix-Rank, and Exterior Helpers -/

section PrivateHelpers

private def ordGe {K : Type*} [CommSemiring K] {a : ℕ} (f : MvPolynomial (Fin a) K) (N : ℕ) : Prop :=
  ∀ m ∈ f.support, N ≤ ∑ i : Fin a, m i

private abbrev nonPrimeSpan (K : Type*) [Field K] (p a : ℕ) :
    Ideal (MvPolynomial.symmetricSubalgebra (Fin a) K) :=
  Ideal.span {x : MvPolynomial.symmetricSubalgebra (Fin a) K |
    ∃ k : ℕ, 1 ≤ k ∧ ¬ p ∣ k ∧ x.1 = MvPolynomial.esymm (Fin a) K k}

section PolyOrderHelpers
variable {K : Type*} [Field K]

private lemma ordGe_zero {a : ℕ} (N : ℕ) : ordGe (0 : MvPolynomial (Fin a) K) N := fun _ h ↦ by simp at h
private lemma ordGe_mono {a M N : ℕ} {f : MvPolynomial (Fin a) K} (hMN : M ≤ N) (hf : ordGe f N) : ordGe f M :=
  fun m hm ↦ le_trans hMN (hf m hm)
private lemma ordGe_add {a N : ℕ} {f g : MvPolynomial (Fin a) K} (hf : ordGe f N) (hg : ordGe g N) : ordGe (f + g) N := fun m hm ↦ by
  rw [MvPolynomial.mem_support_iff, AddMonoidAlgebra.coeff_add, Finsupp.add_apply] at hm
  by_cases h1 : f.coeff m ≠ 0
  · exact hf m (MvPolynomial.mem_support_iff.mpr h1)
  · push Not at h1; rw [h1, zero_add] at hm; exact hg m (MvPolynomial.mem_support_iff.mpr hm)
private lemma ordGe_neg {a N : ℕ} {f : MvPolynomial (Fin a) K} (hf : ordGe f N) : ordGe (-f) N := fun m hm ↦ by
  rw [MvPolynomial.mem_support_iff, AddMonoidAlgebra.coeff_neg, Finsupp.neg_apply, neg_ne_zero] at hm
  exact hf m (MvPolynomial.mem_support_iff.mpr hm)
private lemma ordGe_sub {a N : ℕ} {f g : MvPolynomial (Fin a) K} (hf : ordGe f N) (hg : ordGe g N) : ordGe (f - g) N := by
  rw [sub_eq_add_neg]; exact ordGe_add hf (ordGe_neg hg)
private lemma ordGe_sum {ι : Type*} {a N : ℕ} {s : Finset ι} {f : ι → MvPolynomial (Fin a) K}
    (hf : ∀ i ∈ s, ordGe (f i) N) : ordGe (∑ i ∈ s, f i) N := by
  classical; induction s using Finset.induction_on with
  | empty => simp [ordGe_zero]
  | insert i t hit ih => rw [Finset.sum_insert hit]; exact ordGe_add (hf i (Finset.mem_insert_self i t)) (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))
private lemma ordGe_mul {a M N : ℕ} {f g : MvPolynomial (Fin a) K} (hf : ordGe f M) (hg : ordGe g N) : ordGe (f * g) (M + N) := fun m hm ↦ by
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_mul] at hm
  obtain ⟨uv, huv, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
  have h1 := hf uv.1 (MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hne))
  have h2 := hg uv.2 (MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul hne))
  have hsum : ∑ i : Fin a, m i = (∑ i : Fin a, uv.1 i) + (∑ i : Fin a, uv.2 i) := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by rw [← Finset.mem_antidiagonal.mp huv, Finsupp.add_apply]
  omega
private lemma ordGe_pow {a N : ℕ} {f : MvPolynomial (Fin a) K} (hf : ordGe f N) (k : ℕ) : ordGe (f ^ k) (k * N) := by
  induction k with | zero => intro _ _; omega | succ k ih => rw [pow_succ, Nat.succ_mul]; exact ordGe_mul ih hf
private lemma ordGe_one_of_coeff0 {a : ℕ} {f : MvPolynomial (Fin a) K} (hf0 : f.coeff 0 = 0) : ordGe f 1 := fun m hm ↦ by
  by_contra hlt
  have h0 : m = 0 := Finsupp.ext fun i ↦ by
    have := Finset.single_le_sum (f := fun j ↦ m j) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i); simp; omega
  exact (MvPolynomial.mem_support_iff.mp (h0 ▸ hm)) hf0
private lemma ordGe_of_hom {a N : ℕ} {f : MvPolynomial (Fin a) K} (hf : f.IsHomogeneous N) : ordGe f N := fun m hm ↦ by
  have hw := hf (MvPolynomial.mem_support_iff.mp hm)
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp)] at hw; simp at hw; omega

private lemma prod_X_pow_eq_monomial (K : Type*) [Field K] {a : ℕ} (α : Fin a → ℕ) :
    (∏ i : Fin a, (MvPolynomial.X i : MvPolynomial (Fin a) K) ^ α i) =
      MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm α) 1 := by
  have haux : ∀ s : Finset (Fin a), (∏ i ∈ s, (MvPolynomial.X i : MvPolynomial (Fin a) K) ^ α i) =
      MvPolynomial.monomial (∑ i ∈ s, Finsupp.single i (α i)) 1 := fun s ↦ by
    induction s using Finset.cons_induction with
    | empty => simp
    | cons j t hjt ih => rw [Finset.prod_cons, Finset.sum_cons, ih, MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, one_mul]
  rw [haux Finset.univ]; congr 1; ext i; simp [Finsupp.finsetSum_apply, Finsupp.single_apply]

private lemma monomial_eq_C_mul_prod {a : ℕ} (m : Fin a →₀ ℕ) (r : K) :
    MvPolynomial.monomial m r = MvPolynomial.C r * ∏ i : Fin a, MvPolynomial.X i ^ m i := by
  rw [prod_X_pow_eq_monomial K (fun i ↦ m i), show (Finsupp.equivFunOnFinite.symm fun i ↦ m i) = m from Finsupp.ext fun _ ↦ rfl, MvPolynomial.C_mul_monomial, mul_one]

private lemma isHomogeneous_esymm_fin (a k : ℕ) : (MvPolynomial.esymm (Fin a) K k).IsHomogeneous k := by
  rw [MvPolynomial.esymm]; refine MvPolynomial.IsHomogeneous.sum _ _ _ fun s hs ↦ ?_
  simpa [(Finset.mem_powersetCard.mp hs).2] using MvPolynomial.IsHomogeneous.prod s (fun i ↦ (MvPolynomial.X i : MvPolynomial (Fin a) K)) (fun _ ↦ 1) fun i _ ↦ MvPolynomial.isHomogeneous_X K i

private lemma isHomogeneous_psum_fin (a k : ℕ) : (MvPolynomial.psum (Fin a) K k).IsHomogeneous k := by
  rw [MvPolynomial.psum]; exact MvPolynomial.IsHomogeneous.sum _ _ _ fun i _ ↦ by simpa using (MvPolynomial.isHomogeneous_X K i).pow k

private lemma finsupp_degree_eq_sum {a : ℕ} (m : Fin a →₀ ℕ) : m.degree = ∑ i : Fin a, m i := by
  rw [Finsupp.degree_apply, Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ Finsupp.notMem_support_iff.mp hi]

private lemma homogeneousComponent_isSymmetric {a : ℕ} (N : ℕ) {g : MvPolynomial (Fin a) K} (hg : g.IsSymmetric) :
    (MvPolynomial.homogeneousComponent N g).IsSymmetric := fun σ ↦ by
  have hcomm : MvPolynomial.rename σ (MvPolynomial.homogeneousComponent N g) = MvPolynomial.homogeneousComponent N (MvPolynomial.rename σ g) := by
    rw [g.as_sum, map_sum, map_sum, map_sum, map_sum]; refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hd : (Finsupp.mapDomain σ m).degree = m.degree := by
      rw [finsupp_degree_eq_sum, finsupp_degree_eq_sum]
      exact (Fintype.sum_equiv σ _ _ fun i ↦ by rw [Finsupp.mapDomain_equiv_apply, Equiv.symm_apply_apply]).symm
    rw [MvPolynomial.rename_monomial, MvPolynomial.homogeneousComponent_of_mem (MvPolynomial.isHomogeneous_monomial (R := K) rfl),
      MvPolynomial.homogeneousComponent_of_mem (MvPolynomial.isHomogeneous_monomial (R := K) hd)]
    split_ifs <;> simp [MvPolynomial.rename_monomial]
  rw [hcomm, hg σ]

private lemma homogeneousComponent_eq_zero_of_ordGe_succ {a N : ℕ} {g : MvPolynomial (Fin a) K} (hg : ordGe g (N + 1)) :
    MvPolynomial.homogeneousComponent N g = 0 :=
  MvPolynomial.homogeneousComponent_eq_zero' N g fun m hm ↦ by have := hg m hm; rw [finsupp_degree_eq_sum]; omega

private lemma ordGe_succ_of_homogeneousComponent_eq_zero {a N : ℕ} {g : MvPolynomial (Fin a) K}
    (hg : ordGe g N) (h0 : MvPolynomial.homogeneousComponent N g = 0) : ordGe g (N + 1) := fun m hm ↦ by
  have := hg m hm; by_contra hlt
  have hdeg : m.degree = N := by rw [finsupp_degree_eq_sum]; omega
  have hc : (MvPolynomial.homogeneousComponent N g).coeff m = g.coeff m := by rw [MvPolynomial.coeff_homogeneousComponent, if_pos hdeg]
  rw [h0, MvPolynomial.coeff_zero] at hc; exact (MvPolynomial.mem_support_iff.mp hm) hc.symm

private lemma aeval_X_mul_const_of_hom {a m : ℕ} (s : MvPolynomial (Fin a) K) {h : MvPolynomial (Fin a) K} (hh : h.IsHomogeneous m) :
    MvPolynomial.aeval (fun i ↦ MvPolynomial.X i * s) h = s ^ m * h := by
  rw [h.as_sum, map_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun α hα ↦ ?_
  have hw := hh (MvPolynomial.mem_support_iff.mp hα)
  have hsum : ∑ i : Fin a, α i = m := by rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp)] at hw; simpa using hw
  rw [monomial_eq_C_mul_prod α, map_mul, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, map_prod]
  simp only [map_pow, MvPolynomial.aeval_X, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hsum]; ring

private lemma ordGe_aeval_X_mul_sub {a D M : ℕ} (U : Fin a → MvPolynomial (Fin a) K) (hU : ∀ i, ordGe (U i - 1) M)
    {g : MvPolynomial (Fin a) K} (hg : ordGe g D) :
    ordGe (MvPolynomial.aeval (fun i ↦ MvPolynomial.X i * U i) g - g) (D + M) := by
  have hmul1 : ∀ {A B : MvPolynomial (Fin a) K}, ordGe (A - 1) M → ordGe (B - 1) M → ordGe (A * B - 1) M := fun hA hB ↦ by
    rw [show _ = (_ - 1) * _ + (_ - 1) by ring]; exact ordGe_add (by simpa using ordGe_mul hA (fun _ _ ↦ Nat.zero_le _)) hB
  have hpow1 : ∀ (i : Fin a) (k : ℕ), ordGe (U i ^ k - 1) M := fun i k ↦ by
    induction k with | zero => simp [ordGe_zero] | succ k ih => rw [pow_succ]; exact hmul1 ih (hU i)
  have hprod1 : ∀ (α : Fin a →₀ ℕ), ordGe ((∏ i : Fin a, U i ^ α i) - 1) M := fun α ↦ by
    have haux : ∀ s : Finset (Fin a), ordGe ((∏ i ∈ s, U i ^ α i) - 1) M := fun s ↦ by
      classical; induction s using Finset.induction_on with
      | empty => simp [ordGe_zero] | insert i t hit ih => rw [Finset.prod_insert hit]; exact hmul1 (hpow1 i (α i)) ih
    exact haux Finset.univ
  have hdiff : MvPolynomial.aeval (fun i ↦ MvPolynomial.X i * U i) g - g =
      ∑ α ∈ g.support, MvPolynomial.monomial α (g.coeff α) * ((∏ i : Fin a, U i ^ α i) - 1) := by
    conv_lhs => rw [g.as_sum, map_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    conv_lhs => rw [monomial_eq_C_mul_prod α, map_mul, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, map_prod]
    simp only [map_pow, MvPolynomial.aeval_X, mul_pow, Finset.prod_mul_distrib]; rw [monomial_eq_C_mul_prod α]; ring
  rw [hdiff]; refine ordGe_sum fun α hα ↦ ordGe_mul (fun β hβ ↦ ?_) (hprod1 α)
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_monomial] at hβ; split_ifs at hβ with h; · exact h ▸ hg α hα; · exact (hβ rfl).elim

private lemma homogeneousComponent_mul_of_hom {a N d : ℕ} {g q : MvPolynomial (Fin a) K} (hq : q.IsHomogeneous d) :
    MvPolynomial.homogeneousComponent N (g * q) = if d ≤ N then MvPolynomial.homogeneousComponent (N - d) g * q else 0 := by
  conv_lhs => rw [← MvPolynomial.sum_homogeneousComponent g, Finset.sum_mul, map_sum]
  split_ifs with hdN
  · by_cases hle : N - d ≤ g.totalDegree
    · rw [Finset.sum_eq_single (N - d)]
      · exact MvPolynomial.homogeneousComponent_eq_self (by simpa [Nat.sub_add_cancel hdN] using (MvPolynomial.homogeneousComponent_isHomogeneous (N - d) g).mul hq)
      · intro j _ hj; rw [MvPolynomial.homogeneousComponent_of_mem ((MvPolynomial.homogeneousComponent_isHomogeneous j g).mul hq), if_neg (by omega)]
      · intro h; exact (h (Finset.mem_range.mpr (Nat.lt_succ_of_le hle))).elim
    · rw [MvPolynomial.homogeneousComponent_eq_zero (N - d) g (by omega), zero_mul]
      exact Finset.sum_eq_zero fun j hj ↦ by
        rw [MvPolynomial.homogeneousComponent_of_mem ((MvPolynomial.homogeneousComponent_isHomogeneous j g).mul hq), if_neg (by have := Finset.mem_range.mp hj; omega)]
  · exact Finset.sum_eq_zero fun j _ ↦ by
      rw [MvPolynomial.homogeneousComponent_of_mem ((MvPolynomial.homogeneousComponent_isHomogeneous j g).mul hq), if_neg (by omega)]

private lemma truncMk_eq_zero_of_ordGe (K : Type*) [Field K] {a d : ℕ} {f : MvPolynomial (Fin a) K}
    (hf : ordGe f (a * (d - 1) + 1)) : truncMk K (Fin a) d f = 0 := by
  apply (truncPolyEquivFun K (Fin a) d).injective; funext α
  rw [truncPolyEquivFun_truncMk, map_zero, Pi.zero_apply]; by_contra hne
  have hge := hf _ (MvPolynomial.mem_support_iff.mpr hne)
  have hle : ∑ i : Fin a, (Finsupp.equivFunOnFinite.symm fun j ↦ (α j).1) i ≤ a * (d - 1) := by
    calc ∑ i : Fin a, (α i).1 ≤ ∑ _ : Fin a, (d - 1) := Finset.sum_le_sum fun i _ ↦ Nat.le_sub_one_of_lt (α i).2
      _ = a * (d - 1) := by simp
  omega

private noncomputable def truncSubstEquiv {a d : ℕ} (U : Fin a → MvPolynomial (Fin a) K) (hU0 : ∀ i, (U i).coeff 0 ≠ 0) :
    TruncPoly K (Fin a) d ≃ₐ[K] TruncPoly K (Fin a) d := by
  let Φ0 : MvPolynomial (Fin a) K →ₐ[K] MvPolynomial (Fin a) K := MvPolynomial.aeval fun i ↦ MvPolynomial.X i * U i
  let Φ : TruncPoly K (Fin a) d →ₐ[K] TruncPoly K (Fin a) d :=
    truncPolyLift K d (fun i ↦ truncMk K (Fin a) d (MvPolynomial.X i * U i)) (fun i ↦ by rw [map_mul, mul_pow, truncMk_X_pow, zero_mul])
  have hΦ_mk : ∀ g, Φ (truncMk K (Fin a) d g) = truncMk K (Fin a) d (Φ0 g) := fun g ↦
    AlgHom.congr_fun (MvPolynomial.algHom_ext (f := Φ.comp (truncMk K (Fin a) d)) (g := (truncMk K (Fin a) d).comp Φ0) fun i ↦ by simp [Φ, Φ0]) g
  let M : ℕ := a * (d - 1) + 1
  have hord_range : ∀ t g, ordGe g (M - t) → truncMk K (Fin a) d g ∈ LinearMap.range Φ.toLinearMap := fun t ↦ by
    induction t with
    | zero => intro g hg; rw [Nat.sub_zero] at hg; rw [truncMk_eq_zero_of_ordGe K hg]; exact Submodule.zero_mem _
    | succ t ih =>
      intro g hg; by_cases htM : M ≤ t; · exact ih g (ordGe_mono (by omega) hg)
      let m := M - (t + 1); rw [g.as_sum, map_sum]; refine Submodule.sum_mem _ fun α hα ↦ ?_
      have hα_ge := hg α hα
      by_cases hgt : m + 1 ≤ ∑ i : Fin a, α i
      · refine ih (MvPolynomial.monomial α (g.coeff α)) fun β hβ ↦ ?_
        rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_monomial] at hβ; split_ifs at hβ with h; · rw [← h]; omega; · exact (hβ rfl).elim
      · have hdeg_eq : ∑ i : Fin a, α i = m := by omega
        let mon : MvPolynomial (Fin a) K := ∏ i : Fin a, MvPolynomial.X i ^ α i
        rw [show MvPolynomial.monomial α (g.coeff α) = g.coeff α • mon by rw [prod_X_pow_eq_monomial K (fun i ↦ α i), show (Finsupp.equivFunOnFinite.symm fun i ↦ α i) = α from Finsupp.ext fun _ ↦ rfl, MvPolynomial.smul_monomial, smul_eq_mul, mul_one], map_smul]
        refine Submodule.smul_mem _ _ ?_
        let P : MvPolynomial (Fin a) K := ∏ i : Fin a, U i ^ α i; let cα : K := ∏ i : Fin a, (U i).coeff 0 ^ α i
        have hΦ0_mon : Φ0 mon = mon * P := by simp only [mon, P, map_prod, map_pow, Φ0, MvPolynomial.aeval_X, mul_pow, Finset.prod_mul_distrib]
        have hP0 : P.coeff 0 = cα := by have hcc : MvPolynomial.constantCoeff P = cα := by simp [P, cα, map_prod, map_pow, MvPolynomial.constantCoeff_eq]; rwa [MvPolynomial.constantCoeff_eq] at hcc
        let W := P - MvPolynomial.C cα
        have hW_ord : ordGe W 1 := ordGe_one_of_coeff0 (by simp [W, sub_eq_add_neg, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_neg, hP0])
        have hmon_ord : ordGe mon m := fun β hβ ↦ by
          rw [show mon = MvPolynomial.monomial α 1 by simpa [mon] using prod_X_pow_eq_monomial K (fun i ↦ α i), MvPolynomial.mem_support_iff, MvPolynomial.coeff_monomial] at hβ
          split_ifs at hβ with h; · rw [← h, hdeg_eq]; · exact (hβ rfl).elim
        have hrem : truncMk K (Fin a) d (mon * W) ∈ LinearMap.range Φ.toLinearMap := ih (mon * W) (ordGe_mono (by omega) (ordGe_mul hmon_ord hW_ord))
        have hdiff : cα • truncMk K (Fin a) d mon = truncMk K (Fin a) d (Φ0 mon) - truncMk K (Fin a) d (mon * W) := by
          rw [hΦ0_mon, ← map_sub, show mon * P - mon * W = MvPolynomial.C cα * mon by simp only [W]; ring, map_mul]; exact (Algebra.smul_def cα _).symm
        have hcα_ne : cα ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ ↦ pow_ne_zero (α i) (hU0 i)
        have hscaled := Submodule.smul_mem _ cα⁻¹ (hdiff ▸ Submodule.sub_mem _ ⟨truncMk K (Fin a) d mon, hΦ_mk mon⟩ hrem)
        rwa [smul_smul, inv_mul_cancel₀ hcα_ne, one_smul] at hscaled
  have hsurj : Function.Surjective Φ := fun x ↦ let ⟨g, hg⟩ := truncMk_surjective K (Fin a) d x; hg ▸ hord_range M g (by rw [Nat.sub_self]; intro _ _; exact Nat.zero_le _)
  exact AlgEquiv.ofBijective Φ ⟨(LinearMap.injective_iff_surjective (f := Φ.toLinearMap)).mpr hsurj, hsurj⟩

private lemma truncSubstEquiv_truncMk {a d : ℕ} (U : Fin a → MvPolynomial (Fin a) K) (hU0 : ∀ i, (U i).coeff 0 ≠ 0) (g : MvPolynomial (Fin a) K) :
    truncSubstEquiv (d := d) U hU0 (truncMk K (Fin a) d g) = truncMk K (Fin a) d (MvPolynomial.aeval (fun i ↦ MvPolynomial.X i * U i) g) :=
  AlgHom.congr_fun (MvPolynomial.algHom_ext (f := (truncSubstEquiv (d := d) U hU0).toAlgHom.comp (truncMk K (Fin a) d)) (g := (truncMk K (Fin a) d).comp (MvPolynomial.aeval fun i ↦ MvPolynomial.X i * U i)) fun i ↦ by simp [truncSubstEquiv]) g

end PolyOrderHelpers

section PieriHelpers
variable (K : Type*) [Field K]

private lemma groupOpPoly_eq_sum_nonempty (a : ℕ) :
    ((∏ i : Fin a, (1 + MvPolynomial.X i)) - 1 : MvPolynomial (Fin a) K) =
      ∑ s ∈ (Finset.univ : Finset (Fin a)).powerset.erase ∅, ∏ i ∈ s, (MvPolynomial.X i : MvPolynomial (Fin a) K) := by
  rw [Finset.prod_one_add, ← Finset.add_sum_erase _ _ (Finset.empty_mem_powerset _)]; simp

private lemma groupOpPoly_eq_sum_esymm (a : ℕ) :
    ((∏ i : Fin a, (1 + MvPolynomial.X i)) - 1 : MvPolynomial (Fin a) K) =
      ∑ r ∈ Finset.Icc 1 a, MvPolynomial.esymm (Fin a) K r := by
  rw [groupOpPoly_eq_sum_nonempty]
  rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := Finset.Icc 1 a) fun s hs ↦
    Finset.mem_Icc.mpr ⟨Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp hs).1), by simpa using Finset.card_le_univ s⟩]
  refine Finset.sum_congr rfl fun r hr ↦ ?_; rw [MvPolynomial.esymm]; refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext s; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_powerset, Finset.subset_univ, and_true, Finset.mem_powersetCard]
  have hr1 := (Finset.mem_Icc.mp hr).1
  exact ⟨fun ⟨_, hc⟩ ↦ ⟨trivial, hc⟩, fun ⟨_, hc⟩ ↦ ⟨fun h ↦ by rw [h, Finset.card_empty] at hc; omega, hc⟩⟩

private lemma ordGe_groupOpPoly_sub_e1 (a : ℕ) :
    ordGe (((∏ i : Fin a, (1 + MvPolynomial.X i)) - 1 : MvPolynomial (Fin a) K) - MvPolynomial.esymm (Fin a) K 1) 2 := by
  have hsub : ((∏ i : Fin a, (1 + MvPolynomial.X i)) - 1 : MvPolynomial (Fin a) K) - MvPolynomial.esymm (Fin a) K 1 =
      ∑ s ∈ (Finset.univ : Finset (Fin a)).powerset.filter (fun s ↦ 2 ≤ s.card), ∏ i ∈ s, (MvPolynomial.X i : MvPolynomial (Fin a) K) := by
    rw [groupOpPoly_eq_sum_nonempty, MvPolynomial.esymm]
    have hdisj : Disjoint ((Finset.univ : Finset (Fin a)).powersetCard 1) ((Finset.univ : Finset (Fin a)).powerset.filter (fun s ↦ 2 ≤ s.card)) :=
      Finset.disjoint_left.mpr fun s h1 h2 ↦ by have := (Finset.mem_powersetCard.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
    have hunion : (Finset.univ : Finset (Fin a)).powerset.erase ∅ =
        (Finset.univ : Finset (Fin a)).powersetCard 1 ∪ (Finset.univ : Finset (Fin a)).powerset.filter (fun s ↦ 2 ≤ s.card) := by
      ext s; simp only [Finset.mem_erase, Finset.mem_powerset, Finset.subset_univ, and_true, Finset.mem_union, Finset.mem_powersetCard, Finset.mem_filter, true_and]
      exact ⟨fun hne ↦ by have := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hne); omega, fun h h0 ↦ by subst h0; rcases h with h1 | h2 <;> simp at h1 h2⟩
    rw [hunion, Finset.sum_union hdisj, add_sub_cancel_left]
  rw [hsub]; refine ordGe_sum fun s hs ↦ ?_
  have hhom : (∏ i ∈ s, (MvPolynomial.X i : MvPolynomial (Fin a) K)).IsHomogeneous s.card := by
    simpa using MvPolynomial.IsHomogeneous.prod s (fun i ↦ (MvPolynomial.X i : MvPolynomial (Fin a) K)) (fun _ ↦ 1) fun i _ ↦ MvPolynomial.isHomogeneous_X K i
  exact ordGe_mono (Finset.mem_filter.mp hs).2 (ordGe_of_hom hhom)

private lemma ofFinEmbEquiv_symm_eq_of_strictMono {a d : ℕ} {S : Set.powersetCard (Fin d) a} {α : Fin a → Fin d}
    (hstrict : StrictMono α) (hmem : ∀ i, α i ∈ S.1) (i : Fin a) : Set.powersetCard.ofFinEmbEquiv.symm S i = α i := by
  have heq : Set.powersetCard.ofFinEmbEquiv.symm S = OrderEmbedding.ofStrictMono α hstrict := by
    rw [Set.powersetCard.ofFinEmbEquiv_symm_apply]; exact (Finset.orderEmbOfFin_unique' S.2 hmem).symm
  rw [heq]; rfl

private def revSubset (a d : ℕ) : Set.powersetCard (Fin d) a ≃ Set.powersetCard (Fin d) a where
  toFun S := ⟨S.1.map Fin.revPerm.toEmbedding, by simp⟩
  invFun S := ⟨S.1.map Fin.revPerm.toEmbedding, by simp⟩
  left_inv S := Subtype.ext <| Finset.ext fun x ↦ by
    simp only [Finset.mem_map, Equiv.coe_toEmbedding, Fin.revPerm_apply]
    exact ⟨fun ⟨_, ⟨z, hz, rfl⟩, h⟩ ↦ by simpa [← h] using hz, fun hx ↦ ⟨Fin.rev x, ⟨x, hx, rfl⟩, Fin.rev_rev x⟩⟩
  right_inv S := Subtype.ext <| Finset.ext fun x ↦ by
    simp only [Finset.mem_map, Equiv.coe_toEmbedding, Fin.revPerm_apply]
    exact ⟨fun ⟨_, ⟨z, hz, rfl⟩, h⟩ ↦ by simpa [← h] using hz, fun hx ↦ ⟨Fin.rev x, ⟨x, hx, rfl⟩, Fin.rev_rev x⟩⟩

private lemma ofFinEmbEquiv_symm_revSubset (a d : ℕ) (S : Set.powersetCard (Fin d) a) (i : Fin a) :
    Set.powersetCard.ofFinEmbEquiv.symm (revSubset a d S) i = Fin.rev (Set.powersetCard.ofFinEmbEquiv.symm S (Fin.rev i)) :=
  ofFinEmbEquiv_symm_eq_of_strictMono (fun _ _ h ↦ Fin.rev_lt_rev.mpr ((Set.powersetCard.ofFinEmbEquiv.symm S).strictMono (Fin.rev_lt_rev.mpr h)))
    (fun j ↦ by simp only [revSubset, Equiv.coe_fn_mk, Finset.mem_map, Equiv.coe_toEmbedding, Fin.revPerm_apply]; exact ⟨_, (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem S _).mp ⟨Fin.rev j, rfl⟩, rfl⟩) i

private lemma shift_basisFun (d : ℕ) (k : Fin d) :
    shift K d (Pi.basisFun K (Fin d) k) = if hk : 0 < k.1 then Pi.basisFun K (Fin d) ⟨k.1 - 1, by omega⟩ else 0 := by
  ext i; simp only [shift, LinearMap.pi_apply, Pi.basisFun_apply]
  split_ifs with hi hk
  · simp only [LinearMap.proj_apply, Pi.single_apply]
    have hiff : (⟨i.1 + 1, hi⟩ : Fin d) = k ↔ i = ⟨k.1 - 1, by omega⟩ := ⟨fun h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega), fun h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)⟩
    by_cases h : i = ⟨k.1 - 1, by omega⟩ <;> simp [h, hiff]
  · simp [show (⟨i.1 + 1, hi⟩ : Fin d) ≠ k from fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega]
  · simp [show i ≠ ⟨k.1 - 1, by omega⟩ from fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega]
  · simp

private lemma alt_eq_zero_of_swap_fixed {a d : ℕ} (A : Module.End K (TruncPoly K (Fin a) d))
    (hA : ∀ g, A (truncMk K (Fin a) d g) = ∑ σ : Equiv.Perm (Fin a), (Equiv.Perm.sign σ : K) • truncMk K (Fin a) d (MvPolynomial.rename σ g))
    {i j : Fin a} (hij : i ≠ j) {g : MvPolynomial (Fin a) K} (hg : MvPolynomial.rename (Equiv.swap i j) g = g) :
    A (truncMk K (Fin a) d g) = 0 := by
  let τ : Equiv.Perm (Fin a) := Equiv.swap i j; have hτ : Equiv.Perm.sign τ = -1 := Equiv.Perm.sign_swap hij
  let Sp := Finset.univ.filter fun σ : Equiv.Perm (Fin a) ↦ Equiv.Perm.sign σ = 1
  let Sn := Finset.univ.filter fun σ : Equiv.Perm (Fin a) ↦ Equiv.Perm.sign σ = -1
  have hd : Disjoint Sp Sn := Finset.disjoint_left.mpr fun σ h1 h2 ↦ by rw [(Finset.mem_filter.mp h1).2] at h2; exact absurd (Finset.mem_filter.mp h2).2 (by decide)
  have hu : (Finset.univ : Finset (Equiv.Perm (Fin a))) = Sp ∪ Sn := Finset.ext fun σ ↦ by simp [Sp, Sn, Int.units_eq_one_or]
  rw [hA, hu, Finset.sum_union hd]
  have h1 : ∑ σ ∈ Sp, (Equiv.Perm.sign σ : K) • truncMk K (Fin a) d (MvPolynomial.rename σ g) = ∑ σ ∈ Sp, truncMk K (Fin a) d (MvPolynomial.rename σ g) :=
    Finset.sum_congr rfl fun σ hσ ↦ by rw [(Finset.mem_filter.mp hσ).2]; simp
  have h2 : ∑ σ ∈ Sn, (Equiv.Perm.sign σ : K) • truncMk K (Fin a) d (MvPolynomial.rename σ g) = ∑ σ ∈ Sp, - truncMk K (Fin a) d (MvPolynomial.rename σ g) :=
    Finset.sum_bij (fun σ _ ↦ σ * τ) (fun σ hσ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [map_mul, (Finset.mem_filter.mp hσ).2, hτ]; decide⟩)
      (fun _ _ _ _ h ↦ mul_right_cancel h) (fun σ hσ ↦ ⟨σ * τ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [map_mul, (Finset.mem_filter.mp hσ).2, hτ]; decide⟩, by simp [τ, mul_assoc]⟩)
      (fun σ hσ ↦ by rw [(Finset.mem_filter.mp hσ).2, show MvPolynomial.rename (σ * τ) g = MvPolynomial.rename σ (MvPolynomial.rename τ g) from MvPolynomial.rename_rename _ _ g, hg]; simp)
  rw [h1, h2, ← Finset.sum_add_distrib]; exact Finset.sum_eq_zero fun _ _ ↦ add_neg_cancel _

private lemma alt_monomial_zero_of_not_inj {a d : ℕ} (A : Module.End K (TruncPoly K (Fin a) d))
    (hA : ∀ g, A (truncMk K (Fin a) d g) = ∑ σ : Equiv.Perm (Fin a), (Equiv.Perm.sign σ : K) • truncMk K (Fin a) d (MvPolynomial.rename σ g))
    {α : Fin a → ℕ} (hni : ¬ Function.Injective α) :
    A (truncMk K (Fin a) d (∏ i : Fin a, MvPolynomial.X i ^ α i)) = 0 := by
  unfold Function.Injective at hni; push Not at hni; obtain ⟨i, j, hα, hij⟩ := hni
  refine alt_eq_zero_of_swap_fixed K A hA hij ?_; rw [map_prod]
  refine Fintype.prod_equiv (Equiv.swap i j) _ _ fun r ↦ ?_; rw [map_pow, MvPolynomial.rename_X]; congr 1
  by_cases hri : r = i; · subst hri; simp [hα]
  · by_cases hrj : r = j; · subst hrj; simp [hα]
    · simp [Equiv.swap_apply_of_ne_of_ne hri hrj]

private lemma alt_rename {a d : ℕ} (A : Module.End K (TruncPoly K (Fin a) d))
    (hA : ∀ g, A (truncMk K (Fin a) d g) = ∑ σ : Equiv.Perm (Fin a), (Equiv.Perm.sign σ : K) • truncMk K (Fin a) d (MvPolynomial.rename σ g))
    (π : Equiv.Perm (Fin a)) (g : MvPolynomial (Fin a) K) :
    A (truncMk K (Fin a) d (MvPolynomial.rename π g)) = (Equiv.Perm.sign π : K) • A (truncMk K (Fin a) d g) := by
  rw [hA, hA, Finset.smul_sum]; refine Fintype.sum_equiv (Equiv.mulRight π) _ _ fun σ ↦ ?_
  rw [smul_smul, show MvPolynomial.rename (σ * π) g = MvPolynomial.rename σ (MvPolynomial.rename π g) from MvPolynomial.rename_rename _ _ g, map_mul, Units.val_mul, Int.cast_mul]
  have hsq : ((Equiv.Perm.sign π : ℤ) : K) * ((Equiv.Perm.sign π : ℤ) : K) = 1 := by rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h <;> simp [h]
  congr 1; linear_combination -(((Equiv.Perm.sign σ : ℤ) : K) * hsq)

private noncomputable def altBasisAux (a d : ℕ) (A : Module.End K (TruncPoly K (Fin a) d))
    (hA : ∀ g, A (truncMk K (Fin a) d g) = ∑ σ : Equiv.Perm (Fin a), (Equiv.Perm.sign σ : K) • truncMk K (Fin a) d (MvPolynomial.rename σ g)) :
    Basis (Set.powersetCard (Fin d) a) K (LinearMap.range A) := by
  let vec (S : Set.powersetCard (Fin d) a) : LinearMap.range A :=
    ⟨A (truncMk K (Fin a) d (∏ i : Fin a, MvPolynomial.X i ^ (Set.powersetCard.ofFinEmbEquiv.symm S i).1)), ⟨_, rfl⟩⟩
  have heval : ∀ S T, truncPolyEquivFun K (Fin a) d (vec T).1 (fun i ↦ Set.powersetCard.ofFinEmbEquiv.symm S i) = if T = S then 1 else 0 := fun S T ↦ by
    let fS := Set.powersetCard.ofFinEmbEquiv.symm S; let fT := Set.powersetCard.ofFinEmbEquiv.symm T
    change truncPolyEquivFun K (Fin a) d (A (truncMk K (Fin a) d _)) (fun i ↦ fS i) = _
    rw [hA, map_sum]; simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul, truncPolyEquivFun_truncMk]
    have hterm : ∀ σ : Equiv.Perm (Fin a), (MvPolynomial.rename σ (∏ i : Fin a, (MvPolynomial.X i : MvPolynomial (Fin a) K) ^ (fT i).1)).coeff (Finsupp.equivFunOnFinite.symm fun i ↦ (fS i).1) =
        if (fun i ↦ fT (σ.symm i)) = (fun i ↦ fS i) then 1 else 0 := fun σ ↦ by
      rw [show MvPolynomial.rename σ (∏ i : Fin a, (MvPolynomial.X i : MvPolynomial (Fin a) K) ^ (fT i).1) = ∏ i : Fin a, MvPolynomial.X i ^ (fT (σ.symm i)).1 by
        rw [map_prod]; exact Fintype.prod_equiv σ _ _ fun i ↦ by rw [map_pow, MvPolynomial.rename_X, Equiv.symm_apply_apply], prod_X_pow_eq_monomial K, MvPolynomial.coeff_monomial]
      have hiff : (Finsupp.equivFunOnFinite.symm fun i ↦ (fT (σ.symm i)).1) = (Finsupp.equivFunOnFinite.symm fun i ↦ (fS i).1) ↔ (fun i ↦ fT (σ.symm i)) = (fun i ↦ fS i) :=
        ⟨fun h ↦ funext fun i ↦ Fin.ext (by simpa using congrArg (fun g : Fin a →₀ ℕ ↦ g i) h), fun h ↦ by ext i; exact congrArg (fun g : Fin a → Fin d ↦ (g i).1) h⟩
      by_cases h : (fun i ↦ fT (σ.symm i)) = (fun i ↦ fS i) <;> simp [h, hiff]
    simp_rw [hterm]; by_cases hTS : T = S
    · subst hTS; rw [if_pos rfl, Finset.sum_eq_single (1 : Equiv.Perm (Fin a))]
      · simp
      · intro σ _ hσ; rw [if_neg fun h ↦ hσ (Equiv.ext fun i ↦ ((Equiv.symm_apply_eq σ).mp (fT.injective (congrFun h i))).symm), mul_zero]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · rw [if_neg hTS]; refine Finset.sum_eq_zero fun σ _ ↦ ?_
      rw [if_neg fun h ↦ hTS (Subtype.ext <| Finset.ext fun x ↦ by
        change x ∈ T ↔ x ∈ S; rw [← Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem T, ← Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem S]
        exact ⟨fun ⟨i, hi⟩ ↦ ⟨σ i, by simpa [← hi] using (congrFun h (σ i)).symm⟩, fun ⟨i, hi⟩ ↦ ⟨σ.symm i, (congrFun h i).trans hi⟩⟩), mul_zero]
  refine Basis.mk (v := vec) (Fintype.linearIndependent_iff.mpr fun g hg S ↦ by
    have hv := congrArg (fun x : LinearMap.range A ↦ truncPolyEquivFun K (Fin a) d x.1 (fun i ↦ Set.powersetCard.ofFinEmbEquiv.symm S i)) hg
    simp only [Submodule.coe_sum, Submodule.coe_smul, map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Submodule.coe_zero, map_zero, Pi.zero_apply, heval] at hv; simpa using hv) ?_
  rintro ⟨_, ⟨y, rfl⟩⟩ _
  have hy : y = ∑ α : Fin a → Fin d, (truncPolyEquivFun K (Fin a) d y α) • truncMk K (Fin a) d (∏ i : Fin a, MvPolynomial.X i ^ (α i).1) := by
    conv_lhs => rw [← (truncPolyEquivFun K (Fin a) d).symm_apply_apply y, truncPolyEquivFun_symm_apply]
    exact Finset.sum_congr rfl fun α _ ↦ by rw [map_prod]; congr 1; exact Finset.prod_congr rfl fun _ _ ↦ (map_pow _ _ _).symm
  have hx : (⟨A y, ⟨y, rfl⟩⟩ : LinearMap.range A) = ∑ α : Fin a → Fin d, (truncPolyEquivFun K (Fin a) d y α) • ⟨A (truncMk K (Fin a) d (∏ i : Fin a, MvPolynomial.X i ^ (α i).1)), ⟨_, rfl⟩⟩ :=
    Subtype.ext <| by change A y = _; conv_lhs => rw [hy]; simp [map_sum, map_smul]
  rw [hx]; refine Submodule.sum_mem _ fun α _ ↦ Submodule.smul_mem _ _ ?_
  by_cases hinj : Function.Injective α
  · let S : Set.powersetCard (Fin d) a := ⟨Finset.univ.image α, by change (Finset.univ.image α).card = a; rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]⟩
    let fS := Set.powersetCard.ofFinEmbEquiv.symm S
    have hbij : ∀ i, ∃! j, α j = fS i := fun i ↦ let ⟨j, _, hj⟩ := Finset.mem_image.mp ((Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem S _).mp ⟨i, rfl⟩); ⟨j, hj, fun _ h' ↦ hinj (h'.trans hj.symm)⟩
    let π : Equiv.Perm (Fin a) := Equiv.ofBijective (fun i ↦ Classical.choose (hbij i))
      (Finite.injective_iff_bijective.mp fun i j h ↦ fS.injective (by rw [← (Classical.choose_spec (hbij i)).1, ← (Classical.choose_spec (hbij j)).1, h]))
    have hren : (∏ i : Fin a, (MvPolynomial.X i : MvPolynomial (Fin a) K) ^ (α i).1) = MvPolynomial.rename π (∏ i : Fin a, MvPolynomial.X i ^ (fS i).1) := by
      rw [map_prod]; exact (Fintype.prod_equiv π _ _ fun i ↦ by rw [map_pow, MvPolynomial.rename_X, show α (π i) = fS i from (Classical.choose_spec (hbij i)).1]).symm
    have hvec : (⟨A (truncMk K (Fin a) d (∏ i : Fin a, MvPolynomial.X i ^ (α i).1)), ⟨_, rfl⟩⟩ : LinearMap.range A) = (Equiv.Perm.sign π : K) • vec S :=
      Subtype.ext <| by change A (truncMk K (Fin a) d _) = _; rw [hren, alt_rename K A hA]
    rw [hvec]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨S, rfl⟩)
  · rw [show (⟨A (truncMk K (Fin a) d (∏ i : Fin a, MvPolynomial.X i ^ (α i).1)), ⟨_, rfl⟩⟩ : LinearMap.range A) = 0 from
      Subtype.ext (alt_monomial_zero_of_not_inj K A hA fun h ↦ hinj fun i j hij ↦ h (congrArg Fin.val hij))]; exact Submodule.zero_mem _

private lemma pieri_term_alt {a d : ℕ} (A : Module.End K (TruncPoly K (Fin a) d))
    (hA : ∀ g, A (truncMk K (Fin a) d g) = ∑ σ : Equiv.Perm (Fin a), (Equiv.Perm.sign σ : K) • truncMk K (Fin a) d (MvPolynomial.rename σ g))
    (S : Set.powersetCard (Fin d) a) (T : Finset (Fin a)) :
    (⟨A (truncMk K (Fin a) d (∏ i : Fin a, MvPolynomial.X i ^ ((Set.powersetCard.ofFinEmbEquiv.symm S i : Fin d).1 + if i ∈ T then 1 else 0))), ⟨_, rfl⟩⟩ : LinearMap.range A) =
      if h : ∀ i : Fin a, ((Set.powersetCard.ofFinEmbEquiv.symm S i : Fin d).1 + if i ∈ T then 1 else 0) < d then
        let α : Fin a → Fin d := fun i ↦ ⟨(Set.powersetCard.ofFinEmbEquiv.symm S i : Fin d).1 + if i ∈ T then 1 else 0, h i⟩
        if hinj : Function.Injective α then
          ⟨A (truncMk K (Fin a) d (∏ i : Fin a, MvPolynomial.X i ^ (Set.powersetCard.ofFinEmbEquiv.symm ⟨Finset.univ.image α, by change (Finset.univ.image α).card = a; rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]⟩ i : Fin d).1)), ⟨_, rfl⟩⟩
        else 0
      else 0 := by
  let fS := Set.powersetCard.ofFinEmbEquiv.symm S; split_ifs with h
  · dsimp only; let α : Fin a → Fin d := fun i ↦ ⟨(fS i).1 + if i ∈ T then 1 else 0, h i⟩
    change _ = if hinj : Function.Injective α then _ else 0; split_ifs with hinj
    · have hmono : Monotone α := fun i j hij ↦ by
        rcases eq_or_lt_of_le hij with rfl | hlt; · exact le_rfl
        · have : (fS i).1 + 1 ≤ (fS j).1 := fS.strictMono hlt; change (fS i).1 + _ ≤ (fS j).1 + _; split_ifs <;> omega
      have henum := ofFinEmbEquiv_symm_eq_of_strictMono (S := ⟨Finset.univ.image α, by change (Finset.univ.image α).card = a; rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]⟩) (hmono.strictMono_of_injective hinj) (fun i ↦ Finset.mem_image_of_mem α (Finset.mem_univ i))
      exact Subtype.ext <| congrArg (fun g ↦ A (truncMk K (Fin a) d g)) (Finset.prod_congr rfl fun i _ ↦ by rw [henum i])
    · exact Subtype.ext (alt_monomial_zero_of_not_inj K A hA fun h' ↦ hinj fun i j hij ↦ h' (congrArg Fin.val hij))
  · apply Subtype.ext; change A (truncMk K (Fin a) d _) = 0
    have h0 : truncMk K (Fin a) d (∏ i : Fin a, MvPolynomial.X i ^ ((fS i).1 + if i ∈ T then 1 else 0)) = 0 := by
      apply (truncPolyEquivFun K (Fin a) d).injective; funext β; rw [truncPolyEquivFun_truncMk, map_zero, Pi.zero_apply, prod_X_pow_eq_monomial K, MvPolynomial.coeff_monomial]
      rw [if_neg fun heq ↦ h fun i ↦ by have hi := congrArg (fun g : Fin a →₀ ℕ ↦ g i) heq; simp at hi; rw [hi]; exact (β i).2]
    rw [h0, map_zero]

private lemma pieri_term_ext (a d : ℕ) (A : Module.End K (TruncPoly K (Fin a) d))
    (hA : ∀ g, A (truncMk K (Fin a) d g) = ∑ σ : Equiv.Perm (Fin a), (Equiv.Perm.sign σ : K) • truncMk K (Fin a) d (MvPolynomial.rename σ g))
    (S : Set.powersetCard (Fin d) a) (T : Finset (Fin a)) :
    let e : (⋀[K]^a (Fin d → K)) ≃ₗ[K] LinearMap.range A := ((Pi.basisFun K (Fin d)).exteriorPower a).equiv (altBasisAux K a d A hA) (revSubset a d)
    let fS := Set.powersetCard.ofFinEmbEquiv.symm S
    let fS' := Set.powersetCard.ofFinEmbEquiv.symm (revSubset a d S)
    let T' := T.map Fin.revPerm.toEmbedding
    e (exteriorPower.ιMulti K a fun i ↦ if i ∈ T then shift K d (Pi.basisFun K (Fin d) (fS i)) else Pi.basisFun K (Fin d) (fS i)) =
      ⟨A (truncMk K (Fin a) d (∏ i : Fin a, MvPolynomial.X i ^ ((fS' i).1 + if i ∈ T' then 1 else 0))), ⟨_, rfl⟩⟩ := by
  intro e fS fS' T'; rw [pieri_term_alt K A hA (revSubset a d S) T']
  have hrv : ∀ i : Fin a, (fS' i).1 = d - 1 - (fS (Fin.rev i)).1 := fun i ↦ by
    have := ofFinEmbEquiv_symm_revSubset a d S i; change (fS' i).1 = _; rw [this, Fin.val_rev]; omega
  have hmemT' : ∀ i : Fin a, i ∈ T' ↔ Fin.rev i ∈ T := fun i ↦ by
    simp only [T', Finset.mem_map, Equiv.coe_toEmbedding, Fin.revPerm_apply]
    exact ⟨fun ⟨j, hj, h⟩ ↦ by simpa [← h] using hj, fun h ↦ ⟨Fin.rev i, h, Fin.rev_rev i⟩⟩
  have hcond : (∀ i : Fin a, ((fS' i).1 + if i ∈ T' then 1 else 0) < d) ↔ (∀ j ∈ T, 0 < (fS j).1) :=
    ⟨fun h j hj ↦ by have hi := h (Fin.rev j); rw [hrv, Fin.rev_rev, if_pos ((hmemT' _).mpr (by simpa using hj))] at hi; have := (fS j).2; omega,
     fun h i ↦ by rw [hrv]; by_cases hi : i ∈ T' <;> [have := h _ ((hmemT' i).mp hi); skip] <;> have := (fS (Fin.rev i)).2 <;> simp [hi] <;> omega⟩
  split_ifs with hgood
  · dsimp only; have hposT := hcond.mp hgood
    let β : Fin a → Fin d := fun j ↦ if hj : j ∈ T then ⟨(fS j).1 - 1, by have := (fS j).2; omega⟩ else fS j
    let α : Fin a → Fin d := fun i ↦ ⟨(fS' i).1 + if i ∈ T' then 1 else 0, hgood i⟩
    have hαβ : ∀ i : Fin a, α i = Fin.rev (β (Fin.rev i)) := fun i ↦ Fin.ext <| by
      simp only [α, β, Fin.val_rev, hrv]; by_cases hi : i ∈ T'
      · have hj := (hmemT' i).mp hi; have := hposT _ hj; have := (fS (Fin.rev i)).2; simp [hi, hj]; omega
      · have hj : Fin.rev i ∉ T := fun h ↦ hi ((hmemT' i).mpr h); have := (fS (Fin.rev i)).2; simp [hi, hj]; omega
    rw [show (fun j : Fin a ↦ if j ∈ T then shift K d (Pi.basisFun K (Fin d) (fS j)) else Pi.basisFun K (Fin d) (fS j)) = fun j ↦ Pi.basisFun K (Fin d) (β j) from
      funext fun j ↦ by by_cases hj : j ∈ T <;> simp [hj, shift_basisFun, hposT, β]]
    change _ = if hinj : Function.Injective α then _ else 0; split_ifs with hinj
    · have hinjβ : Function.Injective β := fun j₁ j₂ hβ ↦ Fin.rev_injective (hinj (by rw [hαβ, hαβ, Fin.rev_rev, Fin.rev_rev, hβ]))
      have hmonoβ : Monotone β := fun j₁ j₂ hj ↦ by
        rcases eq_or_lt_of_le hj with rfl | hlt; · exact le_rfl
        · have : (fS j₁).1 + 1 ≤ (fS j₂).1 := fS.strictMono hlt; change (β j₁).1 ≤ (β j₂).1; by_cases h1 : j₁ ∈ T <;> by_cases h2 : j₂ ∈ T <;> simp only [β, h1, h2, ↓reduceDIte] <;> omega
      let Sβ : Set.powersetCard (Fin d) a := ⟨Finset.univ.image β, by change (Finset.univ.image β).card = a; rw [Finset.card_image_of_injective _ hinjβ, Finset.card_fin]⟩
      have henumβ := ofFinEmbEquiv_symm_eq_of_strictMono (S := Sβ) (hmonoβ.strictMono_of_injective hinjβ) (fun j ↦ Finset.mem_image_of_mem β (Finset.mem_univ j))
      rw [show exteriorPower.ιMulti K a (fun j ↦ Pi.basisFun K (Fin d) (β j)) = ((Pi.basisFun K (Fin d)).exteriorPower a) Sβ by rw [exteriorPower.basis_apply, exteriorPower.ιMulti_family]; congr 1; funext j; simp [henumβ j]]
      have hset : revSubset a d Sβ = ⟨Finset.univ.image α, by change (Finset.univ.image α).card = a; rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]⟩ :=
        Subtype.ext <| Finset.ext fun x ↦ by
          simp only [revSubset, Sβ, Equiv.coe_fn_mk, Finset.mem_map, Equiv.coe_toEmbedding, Fin.revPerm_apply, Finset.mem_image, Finset.mem_univ, true_and]
          exact ⟨fun ⟨_, ⟨j, rfl⟩, rfl⟩ ↦ ⟨Fin.rev j, by rw [hαβ, Fin.rev_rev]⟩, fun ⟨i, rfl⟩ ↦ ⟨β (Fin.rev i), ⟨Fin.rev i, rfl⟩, (hαβ i).symm⟩⟩
      simp only [e, Basis.equiv_apply, altBasisAux, Basis.coe_mk, hset]
    · have hniβ : ¬ Function.Injective β := fun hβ ↦ hinj fun i₁ i₂ hα ↦ by rw [hαβ, hαβ] at hα; exact Fin.rev_injective (hβ (Fin.rev_injective hα))
      unfold Function.Injective at hniβ; push Not at hniβ; obtain ⟨j₁, j₂, hβeq, hjne⟩ := hniβ
      rw [AlternatingMap.map_eq_zero_of_eq _ _ (by rw [hβeq]) hjne, map_zero]
  · have hbad : ¬ ∀ j ∈ T, 0 < (fS j).1 := fun h ↦ hgood (hcond.mpr h); push Not at hbad; obtain ⟨j, hjT, hj0⟩ := hbad
    rw [AlternatingMap.map_coord_zero _ j (by simp [hjT, shift_basisFun, show ¬ 0 < (fS j).1 by omega]), map_zero]

end PieriHelpers

section SymmetricIdealHelpers
variable {K : Type*} [Field K]

private lemma isHomogeneous_esymmAlgEquiv_monomial {a : ℕ} (m : Fin a →₀ ℕ) (r : K) :
    ((MvPolynomial.esymmAlgEquiv (Fin a) K (Fintype.card_fin a) (MvPolynomial.monomial m r)).1).IsHomogeneous (∑ i : Fin a, (i.1 + 1) * m i) := by
  rw [monomial_eq_C_mul_prod m, map_mul, map_prod]
  have hev : (MvPolynomial.esymmAlgEquiv (Fin a) K (Fintype.card_fin a) (MvPolynomial.C r) * ∏ i : Fin a, MvPolynomial.esymmAlgEquiv (Fin a) K (Fintype.card_fin a) (MvPolynomial.X i ^ m i)).1 =
      MvPolynomial.C r * ∏ i : Fin a, (MvPolynomial.esymm (Fin a) K (i.1 + 1)) ^ m i := by simp [MvPolynomial.esymmAlgEquiv_apply, MvPolynomial.esymmAlgHom]
  rw [hev]; refine MvPolynomial.IsHomogeneous.C_mul (MvPolynomial.IsHomogeneous.prod _ _ _ fun i _ ↦ ?_) r
  simpa [Nat.mul_comm] using (isHomogeneous_esymm_fin (K := K) a (i.1 + 1)).pow (m i)

private lemma esymmAlgEquiv_symm_support_weightedDeg {a N : ℕ} (z : MvPolynomial.symmetricSubalgebra (Fin a) K) (hz : z.1.IsHomogeneous N) :
    ∀ m ∈ ((MvPolynomial.esymmAlgEquiv (Fin a) K (Fintype.card_fin a)).symm z).support, ∑ i : Fin a, (i.1 + 1) * m i = N := by
  let eAlg := MvPolynomial.esymmAlgEquiv (Fin a) K (Fintype.card_fin a); let P := eAlg.symm z
  let wdeg (m : Fin a →₀ ℕ) := ∑ i : Fin a, (i.1 + 1) * m i
  let piece (d : ℕ) := ∑ m ∈ P.support with wdeg m = d, MvPolynomial.monomial m (P.coeff m)
  have hph : ∀ d, ((eAlg (piece d)).1).IsHomogeneous d := fun d ↦ by
    simp only [piece, map_sum, AddSubmonoidClass.coe_finsetSum]
    exact MvPolynomial.IsHomogeneous.sum _ _ _ fun m hm ↦ (Finset.mem_filter.mp hm).2 ▸ isHomogeneous_esymmAlgEquiv_monomial m (P.coeff m)
  let D := P.support.sup wdeg
  have hP : P = ∑ d ∈ Finset.range (D + 1), piece d := by
    rw [P.as_sum]; exact (Finset.sum_fiberwise_of_maps_to (fun m hm ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := wdeg) hm))) _).symm
  have hz_sum : z.1 = ∑ d ∈ Finset.range (D + 1), (eAlg (piece d)).1 := by
    rw [show z = eAlg P from (eAlg.apply_symm_apply z).symm, hP, map_sum, AddSubmonoidClass.coe_finsetSum]
  intro m hm; by_contra hne
  have hL : MvPolynomial.homogeneousComponent (wdeg m) z.1 = 0 := by rw [MvPolynomial.homogeneousComponent_of_mem hz, if_neg hne]
  have hR : MvPolynomial.homogeneousComponent (wdeg m) z.1 = (eAlg (piece (wdeg m))).1 := by
    rw [hz_sum, map_sum, Finset.sum_eq_single (wdeg m) (fun d _ hd ↦ by rw [MvPolynomial.homogeneousComponent_of_mem (hph d), if_neg (Ne.symm hd)])
      (fun h ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := wdeg) hm))) h)]
    exact MvPolynomial.homogeneousComponent_eq_self (hph (wdeg m))
  have hp0 : piece (wdeg m) = 0 := eAlg.injective <| Subtype.ext <| by rw [map_zero, ZeroMemClass.coe_zero, ← hR, hL]
  have hc : (piece (wdeg m)).coeff m = P.coeff m := by
    simp only [piece, MvPolynomial.coeff_sum]; rw [Finset.sum_eq_single m (fun _ _ hm' ↦ by rw [MvPolynomial.coeff_monomial, if_neg hm']) (fun h ↦ absurd (Finset.mem_filter.mpr ⟨hm, rfl⟩) h)]; simp
  rw [hp0, MvPolynomial.coeff_zero] at hc; exact (MvPolynomial.mem_support_iff.mp hm) hc.symm

private noncomputable def primeEsymmProj (p a : ℕ) :
    MvPolynomial.symmetricSubalgebra (Fin a) K →ₐ[K] MvPolynomial {i : Fin a // p ∣ i.1 + 1} K :=
  (MvPolynomial.aeval fun i : Fin a ↦ if h : p ∣ i.1 + 1 then (MvPolynomial.X ⟨i, h⟩ : MvPolynomial {i : Fin a // p ∣ i.1 + 1} K) else 0).comp
    (MvPolynomial.esymmAlgEquiv (Fin a) K (Fintype.card_fin a)).symm.toAlgHom

private lemma esymmAlgEquiv_monomial_mem_nonPrimeSpan (p a : ℕ) (m : Fin a →₀ ℕ) (r : K) {i : Fin a}
    (hi_mem : i ∈ m.support) (hndvd : ¬ p ∣ i.1 + 1) :
    MvPolynomial.esymmAlgEquiv (Fin a) K (Fintype.card_fin a) (MvPolynomial.monomial m r) ∈ nonPrimeSpan K p a := by
  have hpos : 1 ≤ m i := Nat.succ_le_of_lt (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi_mem))
  have hsplit : m = (m - Finsupp.single i 1) + Finsupp.single i 1 := Finsupp.ext fun j ↦ by
    simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]; by_cases hj : i = j <;> [(subst hj; simp; omega); simp [hj]]
  rw [show MvPolynomial.monomial m r = MvPolynomial.monomial (m - Finsupp.single i 1) r * MvPolynomial.X i by rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one, ← hsplit], map_mul]
  exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i.1 + 1, Nat.succ_pos _, hndvd, by simp [MvPolynomial.esymmAlgHom]⟩)

private lemma ker_primeEsymmProj_eq (p a : ℕ) :
    RingHom.ker (primeEsymmProj (K := K) p a).toRingHom = nonPrimeSpan K p a := by
  let eAlg := MvPolynomial.esymmAlgEquiv (Fin a) K (Fintype.card_fin a)
  let π0 : MvPolynomial (Fin a) K →ₐ[K] MvPolynomial {i : Fin a // p ∣ i.1 + 1} K :=
    MvPolynomial.aeval fun i : Fin a ↦ if h : p ∣ i.1 + 1 then (MvPolynomial.X ⟨i, h⟩ : MvPolynomial {i : Fin a // p ∣ i.1 + 1} K) else 0
  refine le_antisymm (fun z hz ↦ ?_) (Ideal.span_le.mpr ?_)
  · rw [RingHom.mem_ker] at hz; let P := eAlg.symm z; have hπP : π0 P = 0 := hz
    have hP_div : ∀ m ∈ P.support, ∃ i ∈ m.support, ¬ p ∣ i.1 + 1 := fun m hm ↦ by
      by_contra hall; push Not at hall
      let m' : {i : Fin a // p ∣ i.1 + 1} →₀ ℕ := Finsupp.equivFunOnFinite.symm fun j ↦ m j.1
      have hterm : ∀ n ∈ P.support, (π0 (MvPolynomial.monomial n (P.coeff n))).coeff m' = if n = m then P.coeff m else 0 := fun n _ ↦ by
        by_cases hndiv : ∀ i ∈ n.support, p ∣ i.1 + 1
        · have hπn : π0 (MvPolynomial.monomial n (P.coeff n)) = MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun j : {i : Fin a // p ∣ i.1 + 1} ↦ n j.1) (P.coeff n) := by
            rw [monomial_eq_C_mul_prod n, map_mul, map_prod, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
            have hpe : (∏ i : Fin a, π0 (MvPolynomial.X i ^ n i)) = ∏ j : {i : Fin a // p ∣ i.1 + 1}, MvPolynomial.X j ^ n j.1 := by
              rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin a ↦ p ∣ i.1 + 1),
                Finset.prod_eq_one fun i hi ↦ by have hni0 : n i = 0 := by by_contra hne; exact (Finset.mem_filter.mp hi).2 (hndiv i (Finsupp.mem_support_iff.mpr hne)); rw [hni0, pow_zero, map_one], mul_one]
              exact Finset.prod_bij (fun i hi ↦ ⟨i, (Finset.mem_filter.mp hi).2⟩) (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
                (fun j _ ↦ ⟨j.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩, rfl⟩) (fun i hi ↦ by simp [π0, (Finset.mem_filter.mp hi).2])
            have hmon2 : (∏ j : {i : Fin a // p ∣ i.1 + 1}, (MvPolynomial.X j : MvPolynomial {i : Fin a // p ∣ i.1 + 1} K) ^ n j.1) =
                MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun j ↦ n j.1) 1 := by
              have haux : ∀ s : Finset {i : Fin a // p ∣ i.1 + 1}, (∏ j ∈ s, (MvPolynomial.X j : MvPolynomial {i : Fin a // p ∣ i.1 + 1} K) ^ n j.1) =
                  MvPolynomial.monomial (∑ j ∈ s, Finsupp.single j (n j.1)) 1 := fun s ↦ by
                induction s using Finset.cons_induction with | empty => simp | cons j t hjt ih => rw [Finset.prod_cons, Finset.sum_cons, ih, MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, one_mul]
              rw [haux Finset.univ]; congr 1; ext j; simp [Finsupp.finsetSum_apply, Finsupp.single_apply]
            rw [hpe, hmon2, MvPolynomial.C_mul_monomial, mul_one]
          rw [hπn, MvPolynomial.coeff_monomial]; by_cases hnm : n = m
          · subst hnm; simp [m']
          · have hne' : (Finsupp.equivFunOnFinite.symm fun j : {i : Fin a // p ∣ i.1 + 1} ↦ n j.1) ≠ m' := fun heq ↦ hnm <| Finsupp.ext fun i ↦ by
              by_cases hd : p ∣ i.1 + 1
              · simpa [m'] using congrArg (fun f : {i : Fin a // p ∣ i.1 + 1} →₀ ℕ ↦ f ⟨i, hd⟩) heq
              · have hn0 : n i = 0 := by by_contra hne; exact hd (hndiv i (Finsupp.mem_support_iff.mpr hne))
                have hm0 : m i = 0 := by by_contra hne; exact hd (hall i (Finsupp.mem_support_iff.mpr hne))
                rw [hn0, hm0]
            simp [hnm, hne']
        · push Not at hndiv; obtain ⟨i, hi_supp, hi_nd⟩ := hndiv
          have hpos : 1 ≤ n i := Nat.succ_le_of_lt (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi_supp))
          have hsplit : n = (n - Finsupp.single i 1) + Finsupp.single i 1 := Finsupp.ext fun j ↦ by
            simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]; by_cases hj : i = j <;> [(subst hj; simp; omega); simp [hj]]
          have hπ0 : π0 (MvPolynomial.monomial n (P.coeff n)) = 0 := by
            rw [show MvPolynomial.monomial n (P.coeff n) = MvPolynomial.monomial (n - Finsupp.single i 1) (P.coeff n) * MvPolynomial.X i by rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one, ← hsplit], map_mul]; simp [π0, hi_nd]
          rw [hπ0, MvPolynomial.coeff_zero, if_neg fun h ↦ hi_nd (hall i (h ▸ hi_supp))]
      have h0 : (π0 P).coeff m' = 0 := by rw [hπP, MvPolynomial.coeff_zero]
      rw [P.as_sum, map_sum, MvPolynomial.coeff_sum, Finset.sum_congr rfl hterm, Finset.sum_ite_eq', if_pos hm] at h0
      exact (MvPolynomial.mem_support_iff.mp hm) h0
    rw [show z = eAlg P from (eAlg.apply_symm_apply z).symm, P.as_sum, map_sum]
    exact Ideal.sum_mem _ fun m hm ↦ let ⟨i, hi_s, hi_nd⟩ := hP_div m hm; esymmAlgEquiv_monomial_mem_nonPrimeSpan p a m (P.coeff m) hi_s hi_nd
  · rintro x ⟨k, hk1, hndvd, hxk⟩; rw [SetLike.mem_coe, RingHom.mem_ker]; change π0 (eAlg.symm x) = 0
    by_cases hka : k ≤ a
    · let i : Fin a := ⟨k - 1, by omega⟩; have hi1 : i.1 + 1 = k := by simp [i]; omega
      rw [show x = ⟨MvPolynomial.esymm (Fin a) K (i.1 + 1), MvPolynomial.esymm_isSymmetric _ _ _⟩ from Subtype.ext (hxk.trans hi1.symm),
        MvPolynomial.esymmAlgEquiv_symm_apply]; simp [π0, show ¬ p ∣ i.1 + 1 by rwa [hi1]]
    · rw [show x = 0 from Subtype.ext (by rw [hxk, ZeroMemClass.coe_zero, MvPolynomial.esymm, Finset.powersetCard_eq_empty.mpr (by simp; omega), Finset.sum_empty]), map_zero, map_zero]

private lemma mem_nonPrimeSpan_of_hom_lt_prime (p : ℕ) [Fact p.Prime] (a N : ℕ) (hN1 : 1 ≤ N) (hNp : N < p)
    {r : MvPolynomial (Fin a) K} (hr : r.IsSymmetric) (hhom : r.IsHomogeneous N) :
    (⟨r, hr⟩ : MvPolynomial.symmetricSubalgebra (Fin a) K) ∈ nonPrimeSpan K p a := by
  let eAlg := MvPolynomial.esymmAlgEquiv (Fin a) K (Fintype.card_fin a); let z : MvPolynomial.symmetricSubalgebra (Fin a) K := ⟨r, hr⟩; let P := eAlg.symm z
  change z ∈ nonPrimeSpan K p a; rw [show z = eAlg P from (eAlg.apply_symm_apply z).symm, P.as_sum, map_sum]
  refine Ideal.sum_mem _ fun m hm ↦ ?_; have hw := esymmAlgEquiv_symm_support_weightedDeg z hhom m hm
  have hex : ∃ i ∈ m.support, ¬ p ∣ i.1 + 1 := by
    by_contra hall; push Not at hall
    have hdvd : p ∣ N := hw ▸ Finset.dvd_sum fun i _ ↦ by by_cases h0 : m i = 0; · simp [h0]; · exact dvd_mul_of_dvd_left (hall i (Finsupp.mem_support_iff.mpr h0)) _
    have := Nat.le_of_dvd (by omega) hdvd; omega
  obtain ⟨i, hi_s, hi_nd⟩ := hex; exact esymmAlgEquiv_monomial_mem_nonPrimeSpan p a m (P.coeff m) hi_s hi_nd

private lemma mem_nonPrimeSpan_of_a_lt_prime (p : ℕ) [Fact p.Prime] {a : ℕ} (hap : a < p) (N : ℕ) (hN1 : 1 ≤ N)
    {r : MvPolynomial (Fin a) K} (hr : r.IsSymmetric) (hhom : r.IsHomogeneous N) :
    (⟨r, hr⟩ : MvPolynomial.symmetricSubalgebra (Fin a) K) ∈ nonPrimeSpan K p a := by
  let eAlg := MvPolynomial.esymmAlgEquiv (Fin a) K (Fintype.card_fin a); let z : MvPolynomial.symmetricSubalgebra (Fin a) K := ⟨r, hr⟩; let P := eAlg.symm z
  change z ∈ nonPrimeSpan K p a; rw [show z = eAlg P from (eAlg.apply_symm_apply z).symm, P.as_sum, map_sum]
  refine Ideal.sum_mem _ fun m hm ↦ ?_; have hw := esymmAlgEquiv_symm_support_weightedDeg z hhom m hm
  obtain ⟨i, hi_s⟩ := Finsupp.support_nonempty_iff.mpr (show m ≠ 0 from fun h ↦ by subst h; simp at hw; omega)
  exact esymmAlgEquiv_monomial_mem_nonPrimeSpan p a m (P.coeff m) hi_s fun hdvd ↦ by have := Nat.le_of_dvd (Nat.succ_pos _) hdvd; have := i.2; omega

private lemma sym_deg_p_decomp_aux (p : ℕ) [Fact p.Prime] {a : ℕ} (hpa : p ≤ a) (ha2p : a < 2 * p)
    {r : MvPolynomial (Fin a) K} (hr : r.IsSymmetric) (hhom : r.IsHomogeneous p) :
    ∃ (lam : K) (j : MvPolynomial (Fin a) K) (hj : j.IsSymmetric),
      r = MvPolynomial.C lam * MvPolynomial.esymm (Fin a) K p + j ∧ (⟨j, hj⟩ : MvPolynomial.symmetricSubalgebra (Fin a) K) ∈ nonPrimeSpan K p a := by
  have hp : p.Prime := Fact.out; let eAlg := MvPolynomial.esymmAlgEquiv (Fin a) K (Fintype.card_fin a)
  let z : MvPolynomial.symmetricSubalgebra (Fin a) K := ⟨r, hr⟩; let P := eAlg.symm z
  let ip : Fin a := ⟨p - 1, by have := hp.pos; omega⟩; have hip1 : ip.1 + 1 = p := by simp [ip]; have := hp.pos; omega
  let m0 : Fin a →₀ ℕ := Finsupp.single ip 1; let lam : K := P.coeff m0; let Q := P - MvPolynomial.monomial m0 lam; let jSym := eAlg Q
  have hmon0 : (eAlg (MvPolynomial.monomial m0 lam)).1 = MvPolynomial.C lam * MvPolynomial.esymm (Fin a) K p := by
    rw [show MvPolynomial.monomial m0 lam = MvPolynomial.C lam * MvPolynomial.X ip by rw [MvPolynomial.X, MvPolynomial.C_mul_monomial, mul_one], map_mul]; simp [eAlg, MvPolynomial.esymmAlgHom, hip1]
  refine ⟨lam, jSym.1, jSym.2, by have h := congrArg Subtype.val ((eAlg.apply_symm_apply z).symm.trans (by simp only [jSym, Q, ← map_add, add_sub_cancel] : eAlg P = eAlg (MvPolynomial.monomial m0 lam) + jSym)); simpa [z, hmon0] using h, ?_⟩
  change eAlg Q ∈ nonPrimeSpan K p a; rw [Q.as_sum, map_sum]; refine Ideal.sum_mem _ fun m hm ↦ ?_
  have hm_ne : m ≠ m0 := fun h ↦ by subst h; exact (MvPolynomial.mem_support_iff.mp hm) (by simp [Q, lam, sub_eq_add_neg, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_neg])
  have hm_P : m ∈ P.support := MvPolynomial.mem_support_iff.mpr fun h0 ↦ (MvPolynomial.mem_support_iff.mp hm) (by simp [Q, sub_eq_add_neg, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_neg, h0, MvPolynomial.coeff_monomial, Ne.symm hm_ne])
  have hw := esymmAlgEquiv_symm_support_weightedDeg z hhom m hm_P
  have hex : ∃ i ∈ m.support, ¬ p ∣ i.1 + 1 := by
    by_contra hall; push Not at hall
    have hsub : ∀ i ∈ m.support, i = ip := fun i hi ↦ by
      obtain ⟨q, hq⟩ := hall i hi; have hq1 : q = 1 := by have := i.2; rcases q with _ | _ | q'; · simp at hq; · rfl; · nlinarith
      subst hq1; exact Fin.ext (by simp [ip]; omega)
    have hs : ∑ i : Fin a, (i.1 + 1) * m i = p * m ip := by
      rw [Finset.sum_eq_single ip (fun i _ hi ↦ by have : m i = 0 := by by_contra hne; exact hi (hsub i (Finsupp.mem_support_iff.mpr hne)); simp [this]) (fun h ↦ absurd (Finset.mem_univ ip) h), hip1]
    rw [hs] at hw; have hmip : m ip = 1 := by nlinarith [hp.pos]
    exact hm_ne <| Finsupp.ext fun i ↦ by by_cases hi : i = ip; · subst hi; simp [m0, hmip]; · have : m i = 0 := by by_contra hne; exact hi (hsub i (Finsupp.mem_support_iff.mpr hne)); simp [m0, this, Ne.symm hi]
  obtain ⟨i, hi_s, hi_nd⟩ := hex; exact esymmAlgEquiv_monomial_mem_nonPrimeSpan p a m (Q.coeff m) hi_s hi_nd

private lemma sym_deg_gt_p_decomp_aux (p : ℕ) [Fact p.Prime] {a : ℕ} (hpa : p ≤ a) (ha2p : a < 2 * p) {N : ℕ} (hN : p + 1 ≤ N)
    {r : MvPolynomial (Fin a) K} (hr : r.IsSymmetric) (hhom : r.IsHomogeneous N) :
    ∃ (j τ : MvPolynomial (Fin a) K) (hj : j.IsSymmetric),
      r = j + τ * MvPolynomial.esymm (Fin a) K p ∧ j.IsHomogeneous N ∧
      (⟨j, hj⟩ : MvPolynomial.symmetricSubalgebra (Fin a) K) ∈ nonPrimeSpan K p a ∧ τ.IsSymmetric ∧ τ.IsHomogeneous (N - p) := by
  have hp : p.Prime := Fact.out; let eAlg := MvPolynomial.esymmAlgEquiv (Fin a) K (Fintype.card_fin a)
  let z : MvPolynomial.symmetricSubalgebra (Fin a) K := ⟨r, hr⟩; let P := eAlg.symm z
  let ip : Fin a := ⟨p - 1, by have := hp.pos; omega⟩; have hip1 : ip.1 + 1 = p := by simp [ip]; have := hp.pos; omega
  let Sdiv := P.support.filter fun m ↦ ∀ i ∈ m.support, p ∣ i.1 + 1; let Sndiv := P.support.filter fun m ↦ ¬ ∀ i ∈ m.support, p ∣ i.1 + 1
  let Pdiv := ∑ m ∈ Sdiv, MvPolynomial.monomial m (P.coeff m); let Pndiv := ∑ m ∈ Sndiv, MvPolynomial.monomial m (P.coeff m)
  have hP_sp : P = Pndiv + Pdiv := by rw [P.as_sum, add_comm]; exact (Finset.sum_filter_add_sum_filter_not P.support _ _).symm
  have hmip : ∀ m ∈ Sdiv, 1 ≤ m ip := fun m hm ↦ by
    have hw := esymmAlgEquiv_symm_support_weightedDeg z hhom m (Finset.mem_filter.mp hm).1
    have hsub : ∀ i ∈ m.support, i = ip := fun i hi ↦ by
      obtain ⟨q, hq⟩ := (Finset.mem_filter.mp hm).2 i hi; have hq1 : q = 1 := by have := i.2; rcases q with _ | _ | q'; · simp at hq; · rfl; · nlinarith
      subst hq1; exact Fin.ext (by simp [ip]; omega)
    have hs : ∑ i : Fin a, (i.1 + 1) * m i = p * m ip := by
      rw [Finset.sum_eq_single ip (fun i _ hi ↦ by have : m i = 0 := by by_contra hne; exact hi (hsub i (Finsupp.mem_support_iff.mpr hne)); simp [this]) (fun h ↦ absurd (Finset.mem_univ ip) h), hip1]
    rw [hs] at hw; by_contra hlt; have h0 : m ip = 0 := by omega; rw [h0, mul_zero] at hw; omega
  let Q := ∑ m ∈ Sdiv, MvPolynomial.monomial (m - Finsupp.single ip 1) (P.coeff m)
  have hPdiv : Pdiv = Q * MvPolynomial.X ip := by
    simp only [Pdiv, Q, Finset.sum_mul]; refine Finset.sum_congr rfl fun m hm ↦ ?_; have h1 := hmip m hm
    have hsp : m = (m - Finsupp.single ip 1) + Finsupp.single ip 1 := Finsupp.ext fun j ↦ by
      simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]; by_cases hj : ip = j <;> [(subst hj; simp; omega); simp [hj]]
    rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one, ← hsp]
  let jSym := eAlg Pndiv; let τSym := eAlg Q
  refine ⟨jSym.1, τSym.1, jSym.2, ?_, ?_, ?_, τSym.2, ?_⟩
  · have h := congrArg Subtype.val ((eAlg.apply_symm_apply z).symm.trans (by rw [hP_sp, hPdiv, map_add, map_mul])); simpa [z, jSym, τSym, eAlg, MvPolynomial.esymmAlgHom, hip1] using h
  · simp only [jSym, Pndiv, map_sum, AddSubmonoidClass.coe_finsetSum]
    exact MvPolynomial.IsHomogeneous.sum _ _ _ fun m hm ↦ (esymmAlgEquiv_symm_support_weightedDeg z hhom m (Finset.mem_filter.mp hm).1) ▸ isHomogeneous_esymmAlgEquiv_monomial m (P.coeff m)
  · simp only [jSym, Pndiv, map_sum]; refine Ideal.sum_mem _ fun m hm ↦ ?_
    have hnot := (Finset.mem_filter.mp hm).2; push Not at hnot; obtain ⟨i, hi_s, hi_nd⟩ := hnot
    exact esymmAlgEquiv_monomial_mem_nonPrimeSpan p a m (P.coeff m) hi_s hi_nd
  · simp only [τSym, Q, map_sum, AddSubmonoidClass.coe_finsetSum]; refine MvPolynomial.IsHomogeneous.sum _ _ _ fun m hm ↦ ?_
    have hw := esymmAlgEquiv_symm_support_weightedDeg z hhom m (Finset.mem_filter.mp hm).1; have h1 := hmip m hm
    let m' := m - Finsupp.single ip 1
    have hw' : ∑ i : Fin a, (i.1 + 1) * m' i = N - p := by
      have hdiff : (∑ i : Fin a, (i.1 + 1) * m' i) + p = ∑ i : Fin a, (i.1 + 1) * m i := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ip), ← Finset.add_sum_erase (f := fun i : Fin a ↦ (i.1 + 1) * m i) _ (Finset.mem_univ ip),
          Finset.sum_congr rfl fun i hi ↦ by simp [m', Finsupp.tsub_apply, (Finset.mem_erase.mp hi).1.symm]]
        simp only [m', Finsupp.tsub_apply, Finsupp.single_eq_same, hip1]
        have : p * (m ip - 1) + p = p * m ip := by calc p * (m ip - 1) + p = p * (m ip - 1 + 1) := by ring _ = p * m ip := by rw [Nat.sub_add_cancel h1]
        omega
      omega
    exact hw' ▸ isHomogeneous_esymmAlgEquiv_monomial m' (P.coeff m)

end SymmetricIdealHelpers

section OrderReductionPolyHelpers
variable {K : Type*} [Field K]

private lemma sub_ep_poly (p : ℕ) [Fact p.Prime] [CharP K p] (a : ℕ) {lam : K} (hlam : lam ≠ 0)
    {f : MvPolynomial (Fin a) K} (hf : f.IsSymmetric) {N : ℕ} (hNp : p + 1 ≤ N)
    (hord : ordGe (f - (MvPolynomial.esymm (Fin a) K 1 + MvPolynomial.C lam * MvPolynomial.esymm (Fin a) K p)) N)
    {τ : MvPolynomial (Fin a) K} (hτ_sym : τ.IsSymmetric) (hτ_hom : τ.IsHomogeneous (N - p)) :
    let f0 := MvPolynomial.esymm (Fin a) K 1 + MvPolynomial.C lam * MvPolynomial.esymm (Fin a) K p
    ∃ (u s : MvPolynomial (Fin a) K), u.IsSymmetric ∧ u.coeff 0 = 1 ∧ s.IsSymmetric ∧ s.coeff 0 = 1 ∧
      let f' := u * MvPolynomial.aeval (fun i ↦ MvPolynomial.X i * s) f
      ordGe (f' - f0) N ∧ MvPolynomial.homogeneousComponent N (f' - f0) = MvPolynomial.homogeneousComponent N (f - f0) - τ * MvPolynomial.esymm (Fin a) K p := by
  have hp : p.Prime := Fact.out; intro f0; let r := f - f0; let τ' := MvPolynomial.C (-lam⁻¹) * τ
  have hτ'_sym : τ'.IsSymmetric := fun σ ↦ by simp [τ', hτ_sym σ]
  have hτ'_ord : ordGe τ' (N - p) := ordGe_of_hom (hτ_hom.C_mul (-lam⁻¹))
  have hτ'_ord1 : ordGe τ' 1 := ordGe_mono (by omega) hτ'_ord
  have hτ'0 : τ'.coeff 0 = 0 := by by_contra hne; have := hτ'_ord1 0 (MvPolynomial.mem_support_iff.mpr hne); simp at this
  let s := 1 - τ'; let u := ∑ j ∈ Finset.range (N + 1), τ' ^ j
  have hs_sym : s.IsSymmetric := fun σ ↦ by simp [s, hτ'_sym σ]
  have hs0 : s.coeff 0 = 1 := by simp [s, sub_eq_add_neg, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_neg, hτ'0]
  have hu_sym : u.IsSymmetric := fun σ ↦ by simp [u, map_sum, map_pow, hτ'_sym σ]
  have hu0 : u.coeff 0 = 1 := by
    simp only [u, MvPolynomial.coeff_sum]
    rw [Finset.sum_eq_single 0 (fun j _ hj0 ↦ by by_contra hne; have := (ordGe_pow hτ'_ord1 j) 0 (MvPolynomial.mem_support_iff.mpr hne); simp at this; omega)
      (fun h ↦ absurd (Finset.mem_range.mpr (Nat.succ_pos N)) h)]; simp
  refine ⟨u, s, hu_sym, hu0, hs_sym, hs0, ?_⟩; dsimp only
  let Φ : MvPolynomial (Fin a) K →ₐ[K] MvPolynomial (Fin a) K := MvPolynomial.aeval fun i ↦ MvPolynomial.X i * s
  let f' := u * Φ f
  have hus : u * s = 1 - τ' ^ (N + 1) := by simpa [u, s, mul_comm] using geom_sum_mul_neg τ' (N + 1)
  have hs_pm1 : ordGe (s ^ (p - 1) - (1 + τ')) (2 * (N - p)) := by
    have hbin : s ^ (p - 1) = ∑ j ∈ Finset.range p, ((Nat.choose (p - 1) j : ℕ) : MvPolynomial (Fin a) K) * (-τ') ^ j := by
      rw [show s = (-τ') + 1 by simp [s, sub_eq_add_neg, add_comm], add_pow, Nat.sub_add_cancel hp.pos]; exact Finset.sum_congr rfl fun _ _ ↦ by simp [mul_comm]
    have h0m : 0 ∈ Finset.range p := Finset.mem_range.mpr hp.pos
    have h1m : 1 ∈ (Finset.range p).erase 0 := Finset.mem_erase.mpr ⟨one_ne_zero, Finset.mem_range.mpr hp.one_lt⟩
    rw [hbin, ← Finset.add_sum_erase _ _ h0m, ← Finset.add_sum_erase _ _ h1m]
    have hpm1 : ((p - 1 : ℕ) : K) = -1 := eq_neg_of_add_eq_zero_left <| by have : ((p - 1 + 1 : ℕ) : K) = 0 := by rw [Nat.sub_add_cancel hp.pos, CharP.cast_eq_zero K p]; simpa using this
    have ht1 : ((Nat.choose (p - 1) 1 : ℕ) : MvPolynomial (Fin a) K) * (-τ') ^ 1 = τ' := by
      rw [Nat.choose_one_right, pow_one, ← map_natCast MvPolynomial.C (p - 1), hpm1, map_neg, map_one]; ring
    rw [Nat.choose_zero_right, pow_zero, Nat.cast_one, mul_one, ht1, show 1 + (τ' + ∑ x ∈ ((Finset.range p).erase 0).erase 1, _) - (1 + τ') = ∑ x ∈ ((Finset.range p).erase 0).erase 1, _ by ring]
    refine ordGe_sum fun j hj ↦ ?_
    have hj2 : 2 ≤ j := by have := (Finset.mem_erase.mp hj).1; have := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1; omega
    simpa using ordGe_mul (M := 0) (fun _ _ ↦ Nat.zero_le _) (ordGe_mono (Nat.mul_le_mul_right (N - p) hj2) (ordGe_pow (ordGe_neg hτ'_ord) j))
  have hΦf : Φ f = s * MvPolynomial.esymm (Fin a) K 1 + MvPolynomial.C lam * (s ^ p * MvPolynomial.esymm (Fin a) K p) + Φ r := by
    rw [show f = MvPolynomial.esymm (Fin a) K 1 + MvPolynomial.C lam * MvPolynomial.esymm (Fin a) K p + r by simp [r, f0],
      map_add, map_add, map_mul, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq,
      aeval_X_mul_const_of_hom s (isHomogeneous_esymm_fin a 1), pow_one, aeval_X_mul_const_of_hom s (isHomogeneous_esymm_fin a p)]
  have hlamτ : MvPolynomial.C lam * τ' = -τ := by simp only [τ', ← mul_assoc, ← map_mul, mul_neg, mul_inv_cancel₀ hlam, map_neg, map_one, neg_one_mul]
  have hsp : u * s ^ p = (1 - τ' ^ (N + 1)) * s ^ (p - 1) := by conv_lhs => rw [show p = 1 + (p - 1) from (Nat.add_sub_of_le hp.one_le).symm, pow_add, pow_one, ← mul_assoc, hus]
  have hdiff : (f' - f0) - (r - τ * MvPolynomial.esymm (Fin a) K p) =
      (- τ' ^ (N + 1)) * MvPolynomial.esymm (Fin a) K 1 + MvPolynomial.C lam * (s ^ (p - 1) - (1 + τ')) * MvPolynomial.esymm (Fin a) K p +
      MvPolynomial.C lam * (- τ' ^ (N + 1) * s ^ (p - 1)) * MvPolynomial.esymm (Fin a) K p + (u - 1) * Φ r + (Φ r - r) := by
    have h1 : f' = (1 - τ' ^ (N + 1)) * MvPolynomial.esymm (Fin a) K 1 + MvPolynomial.C lam * ((1 - τ' ^ (N + 1)) * s ^ (p - 1)) * MvPolynomial.esymm (Fin a) K p + u * Φ r := by
      change u * Φ f = _; rw [hΦf, show u * (s * _ + MvPolynomial.C lam * (s ^ p * _) + Φ r) = (u * s) * _ + MvPolynomial.C lam * (u * s ^ p) * _ + u * Φ r by ring, hus, hsp]
    rw [h1, show τ = -(MvPolynomial.C lam * τ') by rw [hlamτ, neg_neg]]; simp only [f0]; ring
  have hord_diff : ordGe ((f' - f0) - (r - τ * MvPolynomial.esymm (Fin a) K p)) (N + 1) := by
    rw [hdiff]
    have hτp : ordGe (τ' ^ (N + 1)) (N + 1) := by simpa using ordGe_pow hτ'_ord1 (N + 1)
    have hΦr_sub : ordGe (Φ r - r) (N + 1) := ordGe_aeval_X_mul_sub (fun _ ↦ s) (fun _ ↦ by rw [show s - 1 = -τ' by simp [s]]; exact ordGe_neg hτ'_ord1) hord
    have hΦr : ordGe (Φ r) N := by rw [show Φ r = r + (Φ r - r) by ring]; exact ordGe_add hord (ordGe_mono (by omega) hΦr_sub)
    have hu1 : ordGe (u - 1) 1 := ordGe_one_of_coeff0 (by simp [sub_eq_add_neg, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_neg, hu0])
    exact ordGe_add (ordGe_add (ordGe_add (ordGe_add
      (ordGe_mono (by omega) (ordGe_mul (ordGe_neg hτp) (ordGe_of_hom (isHomogeneous_esymm_fin a 1))))
      (ordGe_mono (by omega) (ordGe_mul (ordGe_mul (M := 0) (fun _ _ ↦ Nat.zero_le _) hs_pm1) (ordGe_of_hom (isHomogeneous_esymm_fin a p)))))
      (ordGe_mono (by omega) (ordGe_mul (ordGe_mul (M := 0) (fun _ _ ↦ Nat.zero_le _) (ordGe_mul (ordGe_neg hτp) (N := 0) (fun _ _ ↦ Nat.zero_le _))) (ordGe_of_hom (isHomogeneous_esymm_fin a p)))))
      (ordGe_mono (by omega) (ordGe_mul hu1 hΦr))) hΦr_sub
  have hτep_hom : (τ * MvPolynomial.esymm (Fin a) K p).IsHomogeneous N := by simpa [Nat.sub_add_cancel (by omega : p ≤ N)] using hτ_hom.mul (isHomogeneous_esymm_fin (K := K) a p)
  refine ⟨by rw [show f' - f0 = (r - τ * MvPolynomial.esymm (Fin a) K p) + ((f' - f0) - (r - τ * MvPolynomial.esymm (Fin a) K p)) by ring]; exact ordGe_add (ordGe_sub hord (ordGe_of_hom hτep_hom)) (ordGe_mono (by omega) hord_diff), ?_⟩
  have h0 := homogeneousComponent_eq_zero_of_ordGe_succ hord_diff
  rw [map_sub, map_sub (MvPolynomial.homogeneousComponent N) r, MvPolynomial.homogeneousComponent_eq_self hτep_hom] at h0; exact sub_eq_zero.mp h0

private lemma sub_psum_poly (p : ℕ) [Fact p.Prime] [CharP K p] (a : ℕ) (lam : K)
    {f : MvPolynomial (Fin a) K} (hf : f.IsSymmetric) {N k : ℕ} (hN : 2 ≤ N) (hk1 : 1 ≤ k) (hkN : k ≤ N)
    (hord : ordGe (f - (MvPolynomial.esymm (Fin a) K 1 + MvPolynomial.C lam * MvPolynomial.esymm (Fin a) K p)) N)
    {σ : MvPolynomial (Fin a) K} (hσ_sym : σ.IsSymmetric) (hσ_hom : σ.IsHomogeneous (N - k)) :
    let f0 := MvPolynomial.esymm (Fin a) K 1 + MvPolynomial.C lam * MvPolynomial.esymm (Fin a) K p
    ∃ (u : MvPolynomial (Fin a) K) (U : Fin a → MvPolynomial (Fin a) K),
      u.IsSymmetric ∧ u.coeff 0 = 1 ∧ (∀ i, (U i).coeff 0 = 1) ∧ (∀ (τ : Equiv.Perm (Fin a)) i, MvPolynomial.rename τ (U i) = U (τ i)) ∧
      let f' := u * MvPolynomial.aeval (fun i ↦ MvPolynomial.X i * U i) f
      ordGe (f' - f0) N ∧ MvPolynomial.homogeneousComponent N (f' - f0) = MvPolynomial.homogeneousComponent N (f - f0) - σ * MvPolynomial.psum (Fin a) K k := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le; intro f0; let r := f - f0
  have hσpk_hom : (σ * MvPolynomial.psum (Fin a) K k).IsHomogeneous N := by simpa [Nat.sub_add_cancel hkN] using hσ_hom.mul (isHomogeneous_psum_fin (K := K) a k)
  by_cases hk : k = 1
  · subst hk; have hσ_ord := ordGe_of_hom hσ_hom; have hσ_ord1 : ordGe σ 1 := ordGe_mono (by omega) hσ_ord
    have hσ0 : σ.coeff 0 = 0 := by by_contra hne; have := hσ_ord1 0 (MvPolynomial.mem_support_iff.mpr hne); simp at this
    let u := 1 - σ
    refine ⟨u, fun _ ↦ 1, fun τ ↦ by simp [u, hσ_sym τ], by simp [u, sub_eq_add_neg, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_neg, hσ0], fun _ ↦ by simp, fun _ _ ↦ by simp, ?_⟩
    dsimp only; have haev : MvPolynomial.aeval (fun i : Fin a ↦ MvPolynomial.X i * (1 : MvPolynomial (Fin a) K)) f = f := by
      simpa [mul_one] using AlgHom.congr_fun (MvPolynomial.algHom_ext (R := K) (f := MvPolynomial.aeval fun i : Fin a ↦ MvPolynomial.X i * 1) (g := AlgHom.id K _) fun i ↦ by simp) f
    rw [haev]; have hp1 : MvPolynomial.psum (Fin a) K 1 = MvPolynomial.esymm (Fin a) K 1 := by rw [MvPolynomial.psum, MvPolynomial.esymm, Finset.powersetCard_one]; simp
    have hdiff : (u * f - f0) - (r - σ * MvPolynomial.psum (Fin a) K 1) = -(σ * (MvPolynomial.C lam * MvPolynomial.esymm (Fin a) K p)) - σ * r := by
      rw [show f = MvPolynomial.esymm (Fin a) K 1 + MvPolynomial.C lam * MvPolynomial.esymm (Fin a) K p + r by simp [r, f0]]; simp only [u, hp1, f0]; ring
    have hord_diff : ordGe ((u * f - f0) - (r - σ * MvPolynomial.psum (Fin a) K 1)) (N + 1) := by
      rw [hdiff]; exact ordGe_sub (ordGe_neg (ordGe_mono (by omega) (ordGe_mul hσ_ord (ordGe_mul (M := 0) (fun _ _ ↦ Nat.zero_le _) (ordGe_of_hom (isHomogeneous_esymm_fin a p)))))) (ordGe_mono (by omega) (ordGe_mul hσ_ord hord))
    refine ⟨by rw [show u * f - f0 = (r - σ * MvPolynomial.psum (Fin a) K 1) + ((u * f - f0) - (r - σ * MvPolynomial.psum (Fin a) K 1)) by ring]; exact ordGe_add (ordGe_sub hord (ordGe_of_hom hσpk_hom)) (ordGe_mono (by omega) hord_diff), ?_⟩
    have h0 := homogeneousComponent_eq_zero_of_ordGe_succ hord_diff
    rw [map_sub, map_sub (MvPolynomial.homogeneousComponent N) r, MvPolynomial.homogeneousComponent_eq_self hσpk_hom] at h0; exact sub_eq_zero.mp h0
  · let U : Fin a → MvPolynomial (Fin a) K := fun i ↦ 1 - σ * MvPolynomial.X i ^ (k - 1)
    have hUsub : ∀ i, ordGe (U i - 1) (N - 1) := fun i ↦ by
      rw [show U i - 1 = -(σ * MvPolynomial.X i ^ (k - 1)) by simp [U]]
      exact ordGe_neg (ordGe_of_hom (by convert hσ_hom.mul ((MvPolynomial.isHomogeneous_X K i).pow (k - 1)) using 1; omega))
    have hU0 : ∀ i, (U i).coeff 0 = 1 := fun i ↦ by
      have h0 : (U i - 1).coeff 0 = 0 := by by_contra hne; have := (hUsub i) 0 (MvPolynomial.mem_support_iff.mpr hne); simp at this; omega
      simpa [sub_eq_add_neg, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_neg] using sub_eq_zero.mp (by simpa [sub_eq_add_neg, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_neg] using h0 : (U i).coeff 0 - (1 : MvPolynomial (Fin a) K).coeff 0 = 0)
    refine ⟨1, U, MvPolynomial.IsSymmetric.one, by simp, hU0, fun τ i ↦ by simp [U, hσ_sym τ], ?_⟩
    dsimp only; rw [one_mul]; let Φ : MvPolynomial (Fin a) K →ₐ[K] MvPolynomial (Fin a) K := MvPolynomial.aeval fun i ↦ MvPolynomial.X i * U i
    have hΦe1 : Φ (MvPolynomial.esymm (Fin a) K 1) = MvPolynomial.esymm (Fin a) K 1 - σ * MvPolynomial.psum (Fin a) K k := by
      have he1 : MvPolynomial.esymm (Fin a) K 1 = ∑ i : Fin a, MvPolynomial.X i := by rw [MvPolynomial.esymm, Finset.powersetCard_one]; simp
      rw [he1, map_sum, MvPolynomial.psum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_; simp only [Φ, MvPolynomial.aeval_X, U, mul_sub, mul_one]
      rw [show MvPolynomial.X i * (σ * MvPolynomial.X i ^ (k - 1)) = σ * MvPolynomial.X i ^ k by conv_rhs => rw [show k = (k - 1) + 1 from (Nat.sub_add_cancel hk1).symm, pow_succ]; ring]
    have hdiff : (Φ f - f0) - (r - σ * MvPolynomial.psum (Fin a) K k) = MvPolynomial.C lam * (Φ (MvPolynomial.esymm (Fin a) K p) - MvPolynomial.esymm (Fin a) K p) + (Φ r - r) := by
      rw [show f = MvPolynomial.esymm (Fin a) K 1 + MvPolynomial.C lam * MvPolynomial.esymm (Fin a) K p + r by simp [r, f0], map_add, map_add, map_mul, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, hΦe1]; simp only [f0]; ring
    have hord_diff : ordGe ((Φ f - f0) - (r - σ * MvPolynomial.psum (Fin a) K k)) (N + 1) := by
      rw [hdiff]; exact ordGe_add (ordGe_mono (by omega) (ordGe_mul (M := 0) (fun _ _ ↦ Nat.zero_le _) (ordGe_aeval_X_mul_sub U hUsub (ordGe_of_hom (isHomogeneous_esymm_fin a p))))) (ordGe_mono (by omega) (ordGe_aeval_X_mul_sub U hUsub hord))
    refine ⟨by rw [show Φ f - f0 = (r - σ * MvPolynomial.psum (Fin a) K k) + ((Φ f - f0) - (r - σ * MvPolynomial.psum (Fin a) K k)) by ring]; exact ordGe_add (ordGe_sub hord (ordGe_of_hom hσpk_hom)) (ordGe_mono (by omega) hord_diff), ?_⟩
    have h0 := homogeneousComponent_eq_zero_of_ordGe_succ hord_diff
    rw [map_sub, map_sub (MvPolynomial.homogeneousComponent N) r, MvPolynomial.homogeneousComponent_eq_self hσpk_hom] at h0; exact sub_eq_zero.mp h0

end OrderReductionPolyHelpers

section WilsonHelpers
variable {K : Type*} [Field K]

private noncomputable def expTruncQ {a : ℕ} (p : ℕ) (t : MvPolynomial (Fin a) ℚ) : MvPolynomial (Fin a) ℚ :=
  ∑ k ∈ Finset.range (p + 1), MvPolynomial.C ((k.factorial : ℚ)⁻¹) * t ^ k

private lemma ordGe_expTruncQ_mul_sub {a : ℕ} (p : ℕ) {A B : MvPolynomial (Fin a) ℚ} (hA : ordGe A 1) (hB : ordGe B 1) :
    ordGe (expTruncQ p A * expTruncQ p B - expTruncQ p (A + B)) (p + 1) := by
  let S := Finset.range (p + 1) ×ˢ Finset.range (p + 1)
  have hprod : expTruncQ p A * expTruncQ p B = ∑ kl ∈ S, MvPolynomial.C ((kl.1.factorial : ℚ)⁻¹ * (kl.2.factorial : ℚ)⁻¹) * (A ^ kl.1 * B ^ kl.2) := by
    rw [expTruncQ, expTruncQ, Finset.sum_mul]; simp_rw [Finset.mul_sum]; rw [Finset.sum_product]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by rw [map_mul]; ring
  rw [hprod, ← Finset.sum_filter_add_sum_filter_not S (fun kl ↦ kl.1 + kl.2 ≤ p)]
  have hlow : (∑ kl ∈ S with kl.1 + kl.2 ≤ p, MvPolynomial.C ((kl.1.factorial : ℚ)⁻¹ * (kl.2.factorial : ℚ)⁻¹) * (A ^ kl.1 * B ^ kl.2)) = expTruncQ p (A + B) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun kl : ℕ × ℕ ↦ kl.1 + kl.2) (t := Finset.range (p + 1)) (fun kl hkl ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hkl).2)), expTruncQ]
    refine Finset.sum_congr rfl fun n hn ↦ ?_; have hnp := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn); rw [add_pow, Finset.mul_sum]
    refine Finset.sum_bij (fun kl _ ↦ kl.1) (fun kl hkl ↦ Finset.mem_range.mpr (by have := (Finset.mem_filter.mp hkl).2; omega))
      (fun kl₁ h1 kl₂ h2 h ↦ Prod.ext h (by have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega))
      (fun k hk ↦ ⟨(k, n - k), by simp only [Finset.mem_filter, S, Finset.mem_product, Finset.mem_range]; have := Finset.mem_range.mp hk; omega, rfl⟩) fun kl hkl ↦ ?_
    have hs : kl.1 + kl.2 = n := (Finset.mem_filter.mp hkl).2; have hk2 : n - kl.1 = kl.2 := by omega; rw [hk2]
    have hfac : ((kl.1.factorial : ℚ)⁻¹ * (kl.2.factorial : ℚ)⁻¹) = ((n.factorial : ℚ)⁻¹ * (n.choose kl.1 : ℚ)) := by
      have hch := Nat.choose_mul_factorial_mul_factorial (show kl.1 ≤ n by omega); rw [hk2] at hch
      have hq : (n.choose kl.1 : ℚ) * (kl.1.factorial : ℚ) * (kl.2.factorial : ℚ) = (n.factorial : ℚ) := by exact_mod_cast hch
      have h1 : (kl.1.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have h2 : (kl.2.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have h3 : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      field_simp; linarith
    rw [hfac, map_mul, ← map_natCast MvPolynomial.C (n.choose kl.1)]; ring
  rw [hlow, add_sub_cancel_left]; refine ordGe_sum fun kl hkl ↦ ordGe_mono (by have := (Finset.mem_filter.mp hkl).2; omega)
    (ordGe_mul (M := 0) (fun _ _ ↦ Nat.zero_le _) (ordGe_mul (by simpa using ordGe_pow hA kl.1) (by simpa using ordGe_pow hB kl.2)))

private noncomputable def wilsonPoly {R : Type*} [CommRing R] (p : ℕ) (t : R) : R :=
  (∑ k ∈ Finset.range p, (((p - 1).factorial / k.factorial : ℕ) : R) * t ^ k) + ((((p - 1).factorial + 1) / p : ℕ) : R) * t ^ p

private lemma wilsonPoly_Q_identities {a : ℕ} (p : ℕ) [Fact p.Prime] :
    (∀ t : MvPolynomial (Fin a) ℚ, wilsonPoly p t = MvPolynomial.C ((p - 1).factorial : ℚ) * (expTruncQ p t + MvPolynomial.C ((p : ℚ)⁻¹) * t ^ p)) ∧
    ordGe ((∏ i : Fin a, (expTruncQ p (MvPolynomial.X i) + MvPolynomial.C ((p : ℚ)⁻¹) * MvPolynomial.X i ^ p)) -
      (expTruncQ p (MvPolynomial.esymm (Fin a) ℚ 1) + MvPolynomial.C ((p : ℚ)⁻¹) * (MvPolynomial.esymm (Fin a) ℚ 1) ^ p) -
      MvPolynomial.C ((p : ℚ)⁻¹) * (MvPolynomial.psum (Fin a) ℚ p - (MvPolynomial.esymm (Fin a) ℚ 1) ^ p)) (p + 1) := by
  have hp : p.Prime := Fact.out
  have hwd : p ∣ (p - 1).factorial + 1 := by rw [← ZMod.natCast_eq_zero_iff]; push_cast; rw [ZMod.wilsons_lemma p, neg_add_cancel]
  let w := ((p - 1).factorial + 1) / p; have hpw : p * w = (p - 1).factorial + 1 := Nat.mul_div_cancel' hwd
  let PQ (t : MvPolynomial (Fin a) ℚ) := expTruncQ p t + MvPolynomial.C ((p : ℚ)⁻¹) * t ^ p
  refine ⟨fun t ↦ ?_, ?_⟩
  · simp only [wilsonPoly, expTruncQ, Finset.sum_range_succ, mul_add, Finset.mul_sum]
    have hlow : ∑ k ∈ Finset.range p, (((p - 1).factorial / k.factorial : ℕ) : MvPolynomial (Fin a) ℚ) * t ^ k =
        ∑ k ∈ Finset.range p, MvPolynomial.C ((p - 1).factorial : ℚ) * (MvPolynomial.C ((k.factorial : ℚ)⁻¹) * t ^ k) :=
      Finset.sum_congr rfl fun k hk ↦ by
        have hdvd := Nat.factorial_dvd_factorial (show k ≤ p - 1 by have := Finset.mem_range.mp hk; omega)
        have hdiv : (((p - 1).factorial / k.factorial : ℕ) : ℚ) = ((p - 1).factorial : ℚ) * (k.factorial : ℚ)⁻¹ := by
          have hmul : (((p - 1).factorial / k.factorial : ℕ) : ℚ) * (k.factorial : ℚ) = ((p - 1).factorial : ℚ) := by exact_mod_cast Nat.div_mul_cancel hdvd
          have hkne : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k); field_simp; exact hmul
        rw [← map_natCast (MvPolynomial.C (σ := Fin a) (R := ℚ)), hdiv, map_mul, mul_assoc]
    rw [hlow, add_assoc]; congr 1
    have hwq : (w : ℚ) = ((p - 1).factorial : ℚ) * ((p.factorial : ℚ)⁻¹ + (p : ℚ)⁻¹) := by
      have hp_ne : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero; have hpm1_ne : ((p - 1).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hpf : (p.factorial : ℚ) = (p : ℚ) * ((p - 1).factorial : ℚ) := by exact_mod_cast (Nat.mul_factorial_pred hp.ne_zero).symm
      have hpwq : (p : ℚ) * (w : ℚ) = ((p - 1).factorial : ℚ) + 1 := by exact_mod_cast hpw
      rw [hpf]; field_simp; linarith
    rw [← map_natCast (MvPolynomial.C (σ := Fin a) (R := ℚ))]; change MvPolynomial.C (w : ℚ) * t ^ p = _; rw [hwq, map_mul, map_add]; ring
  · have hQexp : ∀ s : Finset (Fin a), ordGe ((∏ i ∈ s, expTruncQ p (MvPolynomial.X i)) - expTruncQ p (∑ i ∈ s, MvPolynomial.X i)) (p + 1) := fun s ↦ by
      classical; induction s using Finset.induction_on with
      | empty =>
        simp only [Finset.prod_empty, Finset.sum_empty, expTruncQ]
        rw [Finset.sum_eq_single 0 (fun k _ hk0 ↦ by rw [zero_pow hk0, mul_zero]) (fun h ↦ absurd (Finset.mem_range.mpr (Nat.succ_pos p)) h)]; simp [ordGe_zero]
      | insert j t hjt ih =>
        rw [Finset.prod_insert hjt, Finset.sum_insert hjt, show expTruncQ p (MvPolynomial.X j) * (∏ i ∈ t, expTruncQ p (MvPolynomial.X i)) - expTruncQ p (MvPolynomial.X j + ∑ i ∈ t, MvPolynomial.X i) =
          expTruncQ p (MvPolynomial.X j) * ((∏ i ∈ t, expTruncQ p (MvPolynomial.X i)) - expTruncQ p (∑ i ∈ t, MvPolynomial.X i)) +
          (expTruncQ p (MvPolynomial.X j) * expTruncQ p (∑ i ∈ t, MvPolynomial.X i) - expTruncQ p (MvPolynomial.X j + ∑ i ∈ t, MvPolynomial.X i)) by ring]
        exact ordGe_add (by simpa using ordGe_mul (M := 0) (fun _ _ ↦ Nat.zero_le _) ih)
          (ordGe_expTruncQ_mul_sub p (ordGe_of_hom (MvPolynomial.isHomogeneous_X ℚ j)) (ordGe_sum fun i _ ↦ ordGe_of_hom (MvPolynomial.isHomogeneous_X ℚ i)))
    have hexp1 : ∀ t : MvPolynomial (Fin a) ℚ, ordGe t 1 → ordGe (expTruncQ p t - 1) 1 := fun t ht ↦ ordGe_one_of_coeff0 <| by
      have he0 : (expTruncQ p t).coeff 0 = 1 := by
        simp only [expTruncQ, MvPolynomial.coeff_sum]
        rw [Finset.sum_eq_single 0 (fun k _ hk0 ↦ by rw [MvPolynomial.coeff_C_mul]; have : (t ^ k).coeff 0 = 0 := by by_contra hne; have := (ordGe_pow ht k) 0 (MvPolynomial.mem_support_iff.mpr hne); simp at this; omega; rw [this, mul_zero]) (fun h ↦ absurd (Finset.mem_range.mpr (Nat.succ_pos p)) h)]; simp
      simp [sub_eq_add_neg, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_neg, he0]
    have hprod1 : ∀ s : Finset (Fin a), ordGe ((∏ i ∈ s, expTruncQ p (MvPolynomial.X i)) - 1) 1 := fun s ↦ by
      classical; induction s using Finset.induction_on with
      | empty => simp [ordGe_zero]
      | insert j t hjt ih =>
        rw [Finset.prod_insert hjt, show expTruncQ p (MvPolynomial.X j) * _ - 1 = (expTruncQ p (MvPolynomial.X j) - 1) * _ + (_ - 1) by ring]
        exact ordGe_add (by simpa using ordGe_mul (hexp1 _ (ordGe_of_hom (MvPolynomial.isHomogeneous_X ℚ j))) (N := 0) (fun _ _ ↦ Nat.zero_le _)) ih
    have hPQ : ∀ s : Finset (Fin a), ordGe ((∏ i ∈ s, PQ (MvPolynomial.X i)) - (∏ i ∈ s, expTruncQ p (MvPolynomial.X i)) - MvPolynomial.C ((p : ℚ)⁻¹) * ∑ i ∈ s, (MvPolynomial.X i : MvPolynomial (Fin a) ℚ) ^ p) (p + 1) := fun s ↦ by
      classical; induction s using Finset.induction_on with
      | empty => simp [ordGe_zero]
      | insert j t hjt ih =>
        rw [Finset.prod_insert hjt, Finset.prod_insert hjt, Finset.sum_insert hjt]
        let cp : MvPolynomial (Fin a) ℚ := MvPolynomial.C ((p : ℚ)⁻¹); let St := ∑ i ∈ t, (MvPolynomial.X i : MvPolynomial (Fin a) ℚ) ^ p
        rw [show PQ (MvPolynomial.X j) * (∏ i ∈ t, PQ (MvPolynomial.X i)) - expTruncQ p (MvPolynomial.X j) * (∏ i ∈ t, expTruncQ p (MvPolynomial.X i)) - cp * (MvPolynomial.X j ^ p + St) =
          PQ (MvPolynomial.X j) * ((∏ i ∈ t, PQ (MvPolynomial.X i)) - (∏ i ∈ t, expTruncQ p (MvPolynomial.X i)) - cp * St) + (expTruncQ p (MvPolynomial.X j) - 1) * (cp * St) +
          (cp * MvPolynomial.X j ^ p) * ((∏ i ∈ t, expTruncQ p (MvPolynomial.X i)) - 1) + (cp * MvPolynomial.X j ^ p) * (cp * St) by dsimp only [PQ, cp, St]; ring]
        have hcXjp : ordGe (cp * (MvPolynomial.X j : MvPolynomial (Fin a) ℚ) ^ p) p := by simpa using ordGe_mul (M := 0) (fun _ _ ↦ Nat.zero_le _) (by simpa using ordGe_pow (ordGe_of_hom (MvPolynomial.isHomogeneous_X ℚ j)) p)
        have hcSt : ordGe (cp * St) p := by simpa using ordGe_mul (M := 0) (fun _ _ ↦ Nat.zero_le _) (ordGe_sum fun i _ ↦ by simpa using ordGe_pow (ordGe_of_hom (MvPolynomial.isHomogeneous_X ℚ i)) p)
        exact ordGe_add (ordGe_add (ordGe_add (by simpa using ordGe_mul (M := 0) (fun _ _ ↦ Nat.zero_le _) ih)
          (ordGe_mono (by omega) (ordGe_mul (hexp1 _ (ordGe_of_hom (MvPolynomial.isHomogeneous_X ℚ j))) hcSt)))
          (ordGe_mono (by omega) (ordGe_mul hcXjp (hprod1 t)))) (ordGe_mono (by have := hp.two_le; omega) (ordGe_mul hcXjp hcSt))
    have he1 : MvPolynomial.esymm (Fin a) ℚ 1 = ∑ i : Fin a, MvPolynomial.X i := by rw [MvPolynomial.esymm, Finset.powersetCard_one]; simp
    change ordGe ((∏ i : Fin a, PQ (MvPolynomial.X i)) - PQ (MvPolynomial.esymm (Fin a) ℚ 1) - MvPolynomial.C ((p : ℚ)⁻¹) * (MvPolynomial.psum (Fin a) ℚ p - (MvPolynomial.esymm (Fin a) ℚ 1) ^ p)) (p + 1)
    rw [show (∏ i : Fin a, PQ (MvPolynomial.X i)) - PQ (MvPolynomial.esymm (Fin a) ℚ 1) - MvPolynomial.C ((p : ℚ)⁻¹) * (MvPolynomial.psum (Fin a) ℚ p - (MvPolynomial.esymm (Fin a) ℚ 1) ^ p) =
      ((∏ i : Fin a, PQ (MvPolynomial.X i)) - (∏ i : Fin a, expTruncQ p (MvPolynomial.X i)) - MvPolynomial.C ((p : ℚ)⁻¹) * ∑ i : Fin a, (MvPolynomial.X i : MvPolynomial (Fin a) ℚ) ^ p) +
      ((∏ i : Fin a, expTruncQ p (MvPolynomial.X i)) - expTruncQ p (∑ i : Fin a, MvPolynomial.X i)) by simp only [PQ, MvPolynomial.psum, he1]; ring]
    exact ordGe_add (hPQ Finset.univ) (hQexp Finset.univ)

private lemma w1Z_exists_and_decomp (p : ℕ) [Fact p.Prime] [CharP K p] {a : ℕ} (hpa : p ≤ a) (ha2p : a < 2 * p) :
    ∃ (W1Z : MvPolynomial (Fin a) ℤ) (j : MvPolynomial (Fin a) K) (hj : j.IsSymmetric),
      ((p : ℤ) : MvPolynomial (Fin a) ℤ) * W1Z = MvPolynomial.psum (Fin a) ℤ p - (MvPolynomial.esymm (Fin a) ℤ 1) ^ p ∧
      MvPolynomial.map (Int.castRingHom K) W1Z = MvPolynomial.esymm (Fin a) K p + j ∧ j.IsHomogeneous p ∧
      (⟨j, hj⟩ : MvPolynomial.symmetricSubalgebra (Fin a) K) ∈ nonPrimeSpan K p a := by
  have hp : p.Prime := Fact.out
  let diffZ : MvPolynomial (Fin a) ℤ := MvPolynomial.psum (Fin a) ℤ p - (MvPolynomial.esymm (Fin a) ℤ 1) ^ p
  have hdvd : ∀ m : Fin a →₀ ℕ, (p : ℤ) ∣ diffZ.coeff m := fun m ↦ by
    have hmod : MvPolynomial.map (Int.castRingHom (ZMod p)) diffZ = 0 := by
      simp only [diffZ, map_sub, map_pow, MvPolynomial.psum, MvPolynomial.esymm, Finset.powersetCard_one, map_sum, map_prod, Finset.sum_map, Function.Embedding.coeFn_mk, Finset.prod_singleton, MvPolynomial.map_X]
      have hf := map_sum (frobenius (MvPolynomial (Fin a) (ZMod p)) p) (fun i : Fin a ↦ (MvPolynomial.X i : MvPolynomial (Fin a) (ZMod p))) Finset.univ
      simp only [frobenius_def] at hf; rw [hf, sub_self]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp (by simpa [MvPolynomial.coeff_map] using congrArg (fun f : MvPolynomial (Fin a) (ZMod p) ↦ f.coeff m) hmod)
  let W1Z : MvPolynomial (Fin a) ℤ := ∑ m ∈ diffZ.support, MvPolynomial.monomial m (diffZ.coeff m / (p : ℤ))
  have hpC : ((p : ℤ) : MvPolynomial (Fin a) ℤ) = MvPolynomial.C (p : ℤ) := (map_intCast (MvPolynomial.C (σ := Fin a) (R := ℤ)) (p : ℤ)).symm
  have hpW1Z : ((p : ℤ) : MvPolynomial (Fin a) ℤ) * W1Z = diffZ := MvPolynomial.ext _ _ fun m ↦ by
    rw [hpC, MvPolynomial.coeff_C_mul]; simp only [W1Z, MvPolynomial.coeff_sum]
    by_cases hm : m ∈ diffZ.support
    · rw [Finset.sum_eq_single m (fun _ _ hne ↦ by rw [MvPolynomial.coeff_monomial, if_neg hne]) (fun h ↦ absurd hm h), MvPolynomial.coeff_monomial, if_pos rfl, Int.mul_ediv_cancel' (hdvd m)]
    · rw [Finset.sum_eq_zero fun m' hm' ↦ by rw [MvPolynomial.coeff_monomial, if_neg fun h ↦ hm (h ▸ hm')], mul_zero, MvPolynomial.notMem_support_iff.mp hm]
  have hW1Z_sym : W1Z.IsSymmetric := fun σ ↦ MvPolynomial.ext _ _ fun m ↦ by
    have hmul : MvPolynomial.C (p : ℤ) * MvPolynomial.rename σ W1Z = MvPolynomial.C (p : ℤ) * W1Z := by
      rw [← MvPolynomial.rename_C σ (p : ℤ), ← map_mul, ← hpC, hpW1Z, show diffZ.IsSymmetric from fun τ ↦ by simp [diffZ, MvPolynomial.psum_isSymmetric _ _ _ τ, MvPolynomial.esymm_isSymmetric _ _ _ τ], ← hpW1Z, hpC, MvPolynomial.rename_C]
    exact mul_left_cancel₀ (Int.natCast_ne_zero.mpr hp.ne_zero) (by simpa [MvPolynomial.coeff_C_mul] using congrArg (fun f : MvPolynomial (Fin a) ℤ ↦ f.coeff m) hmul)
  have hW1Z_hom : W1Z.IsHomogeneous p := by
    have hdh : diffZ.IsHomogeneous p := (MvPolynomial.IsHomogeneous.sum _ _ _ fun i _ ↦ by simpa using (MvPolynomial.isHomogeneous_X ℤ i).pow p).sub
      (by simpa using (show (MvPolynomial.esymm (Fin a) ℤ 1).IsHomogeneous 1 by rw [MvPolynomial.esymm, Finset.powersetCard_one]; simp only [Finset.sum_map, Function.Embedding.coeFn_mk, Finset.prod_singleton]; exact MvPolynomial.IsHomogeneous.sum _ _ _ fun i _ ↦ MvPolynomial.isHomogeneous_X ℤ i).pow p)
    exact MvPolynomial.IsHomogeneous.sum _ _ _ fun m hm ↦ MvPolynomial.isHomogeneous_monomial (R := ℤ) (by rw [Finsupp.degree_eq_weight_one]; exact hdh (MvPolynomial.mem_support_iff.mp hm))
  let W1K : MvPolynomial (Fin a) K := MvPolynomial.map (Int.castRingHom K) W1Z
  have hW1K_sym : W1K.IsSymmetric := fun σ ↦ by simp [W1K, ← MvPolynomial.map_rename, hW1Z_sym σ]
  have hW1K_hom : W1K.IsHomogeneous p := fun m hm ↦ hW1Z_hom fun h0 ↦ by rw [MvPolynomial.coeff_map, h0, map_zero] at hm; exact hm rfl
  obtain ⟨lam, j, hj_sym, hdecomp, hj_mem⟩ := sym_deg_p_decomp_aux (K := K) p hpa ha2p hW1K_sym hW1K_hom
  have hlam1 : lam = 1 := by
    let ip : Fin a := ⟨p - 1, by have := hp.pos; omega⟩; have hip1 : ip.1 + 1 = p := by simp [ip]; have := hp.pos; omega
    let evalZ : MvPolynomial.symmetricSubalgebra (Fin a) ℤ →ₐ[ℤ] Polynomial ℤ :=
      (MvPolynomial.aeval fun i : Fin a ↦ if i = ip then (Polynomial.X : Polynomial ℤ) else 0).comp (MvPolynomial.esymmAlgEquiv (Fin a) ℤ (Fintype.card_fin a)).symm.toAlgHom
    let evalK : MvPolynomial.symmetricSubalgebra (Fin a) K →ₐ[K] Polynomial K :=
      (MvPolynomial.aeval fun i : Fin a ↦ if i = ip then (Polynomial.X : Polynomial K) else 0).comp (MvPolynomial.esymmAlgEquiv (Fin a) K (Fintype.card_fin a)).symm.toAlgHom
    have hevZ : ∀ k, 1 ≤ k → k ≤ a → evalZ ⟨MvPolynomial.esymm (Fin a) ℤ k, MvPolynomial.esymm_isSymmetric _ _ _⟩ = if k = p then Polynomial.X else 0 := fun k hk1 hka ↦ by
      let ik : Fin a := ⟨k - 1, by omega⟩; have hik : ik.1 + 1 = k := by simp [ik]; omega
      rw [show (⟨MvPolynomial.esymm (Fin a) ℤ k, MvPolynomial.esymm_isSymmetric _ _ _⟩ : MvPolynomial.symmetricSubalgebra (Fin a) ℤ) = ⟨MvPolynomial.esymm (Fin a) ℤ (ik.1 + 1), MvPolynomial.esymm_isSymmetric _ _ _⟩ from Subtype.ext hik.symm]
      change (MvPolynomial.aeval fun i : Fin a ↦ if i = ip then (Polynomial.X : Polynomial ℤ) else 0) ((MvPolynomial.esymmAlgEquiv (Fin a) ℤ (Fintype.card_fin a)).symm ⟨MvPolynomial.esymm (Fin a) ℤ (ik + 1), _⟩) = _
      rw [MvPolynomial.esymmAlgEquiv_symm_apply, MvPolynomial.aeval_X]
      have hiff : ik = ip ↔ k = p := ⟨fun h ↦ by have := congrArg Fin.val h; simp [ik, ip] at this; omega, fun h ↦ Fin.ext (by simp [ik, ip, h])⟩
      by_cases h : k = p <;> simp [h, hiff]
    have hevZ_W1 : evalZ ⟨W1Z, hW1Z_sym⟩ = (-1 : Polynomial ℤ) ^ (p + 1) * Polynomial.X := by
      have hnewt := MvPolynomial.psum_eq_mul_esymm_sub_sum (Fin a) ℤ p hp.pos
      have hsym : ((p : ℤ) : MvPolynomial.symmetricSubalgebra (Fin a) ℤ) * ⟨W1Z, hW1Z_sym⟩ =
          ((-1 : MvPolynomial.symmetricSubalgebra (Fin a) ℤ) ^ (p + 1)) * ((p : ℕ) : MvPolynomial.symmetricSubalgebra (Fin a) ℤ) * ⟨MvPolynomial.esymm (Fin a) ℤ p, MvPolynomial.esymm_isSymmetric _ _ _⟩ -
          (∑ ab ∈ Finset.antidiagonal p with ab.1 ∈ Set.Ioo 0 p, ((-1 : MvPolynomial.symmetricSubalgebra (Fin a) ℤ) ^ ab.1) * ⟨MvPolynomial.esymm (Fin a) ℤ ab.1, MvPolynomial.esymm_isSymmetric _ _ _⟩ * ⟨MvPolynomial.psum (Fin a) ℤ ab.2, MvPolynomial.psum_isSymmetric _ _ _⟩) -
          ⟨MvPolynomial.esymm (Fin a) ℤ 1, MvPolynomial.esymm_isSymmetric _ _ _⟩ ^ p := Subtype.ext <| by simpa [diffZ, AddSubmonoidClass.coe_finsetSum, hnewt] using hpW1Z
      have hap := congrArg evalZ hsym; simp only [map_mul, map_sub, map_pow, map_sum, map_neg, map_one, map_intCast, map_natCast] at hap
      rw [Finset.sum_eq_zero fun ab hab ↦ by have hioo := (Finset.mem_filter.mp hab).2; rw [hevZ ab.1 (by omega) (by omega), if_neg (by omega), mul_zero, zero_mul],
        hevZ p hp.pos hpa, hevZ 1 le_rfl (by have := hp.pos; omega), if_pos rfl, if_neg hp.ne_one.symm, zero_pow hp.ne_zero, sub_zero, sub_zero] at hap
      exact mul_left_cancel₀ (by rw [← Polynomial.C_eq_natCast]; exact Polynomial.C_ne_zero.mpr (Nat.cast_ne_zero.mpr hp.ne_zero) : (p : Polynomial ℤ) ≠ 0) (by linear_combination hap)
    have hcomm : evalK ⟨W1K, hW1K_sym⟩ = Polynomial.map (Int.castRingHom K) (evalZ ⟨W1Z, hW1Z_sym⟩) := by
      let mS : MvPolynomial.symmetricSubalgebra (Fin a) ℤ →+* MvPolynomial.symmetricSubalgebra (Fin a) K :=
        { toFun := fun z ↦ ⟨MvPolynomial.map (Int.castRingHom K) z.1, fun σ ↦ by simp [← MvPolynomial.map_rename, z.2 σ]⟩
          map_one' := Subtype.ext (by simp), map_mul' := fun _ _ ↦ Subtype.ext (by simp), map_zero' := Subtype.ext (by simp), map_add' := fun _ _ ↦ Subtype.ext (by simp) }
      have hLR : evalK.toRingHom.comp (mS.comp (MvPolynomial.esymmAlgEquiv (Fin a) ℤ (Fintype.card_fin a)).toRingHom) =
          (Polynomial.mapRingHom (Int.castRingHom K)).comp (evalZ.toRingHom.comp (MvPolynomial.esymmAlgEquiv (Fin a) ℤ (Fintype.card_fin a)).toRingHom) :=
        MvPolynomial.ringHom_ext (fun _ ↦ by simp) fun i ↦ by
          have hem : mS (MvPolynomial.esymmAlgEquiv (Fin a) ℤ (Fintype.card_fin a) (MvPolynomial.X i)) = ⟨MvPolynomial.esymm (Fin a) K (i.1 + 1), MvPolynomial.esymm_isSymmetric _ _ _⟩ :=
            Subtype.ext <| by simp [mS, MvPolynomial.esymmAlgHom, MvPolynomial.esymm, map_sum, map_prod]
          change evalK (mS _) = Polynomial.map _ (evalZ _); rw [hem]
          change (MvPolynomial.aeval fun j : Fin a ↦ if j = ip then (Polynomial.X : Polynomial K) else 0) ((MvPolynomial.esymmAlgEquiv (Fin a) K (Fintype.card_fin a)).symm ⟨MvPolynomial.esymm (Fin a) K (i + 1), _⟩) =
            Polynomial.map _ ((MvPolynomial.aeval fun j : Fin a ↦ if j = ip then (Polynomial.X : Polynomial ℤ) else 0) ((MvPolynomial.esymmAlgEquiv (Fin a) ℤ (Fintype.card_fin a)).symm ((MvPolynomial.esymmAlgEquiv (Fin a) ℤ (Fintype.card_fin a)) (MvPolynomial.X i))))
          rw [MvPolynomial.esymmAlgEquiv_symm_apply, AlgEquiv.symm_apply_apply, MvPolynomial.aeval_X, MvPolynomial.aeval_X]; split_ifs <;> simp
      simpa [mS, W1K] using RingHom.congr_fun hLR ((MvPolynomial.esymmAlgEquiv (Fin a) ℤ (Fintype.card_fin a)).symm ⟨W1Z, hW1Z_sym⟩)
    have hevK_j : evalK ⟨j, hj_sym⟩ = 0 := (Ideal.span_le.mpr (by
      rintro x ⟨k, hk1, hndvd, hxk⟩; rw [SetLike.mem_coe, RingHom.mem_ker]
      by_cases hka : k ≤ a
      · let ik : Fin a := ⟨k - 1, by omega⟩; have hik : ik.1 + 1 = k := by simp [ik]; omega
        rw [show x = ⟨MvPolynomial.esymm (Fin a) K (ik.1 + 1), MvPolynomial.esymm_isSymmetric _ _ _⟩ from Subtype.ext (hxk.trans hik.symm)]
        change (MvPolynomial.aeval fun j : Fin a ↦ if j = ip then (Polynomial.X : Polynomial K) else 0) ((MvPolynomial.esymmAlgEquiv (Fin a) K (Fintype.card_fin a)).symm ⟨MvPolynomial.esymm (Fin a) K (ik + 1), _⟩) = 0
        rw [MvPolynomial.esymmAlgEquiv_symm_apply, MvPolynomial.aeval_X, if_neg fun h ↦ hndvd (by have := congrArg Fin.val h; simp [ik, ip] at this; rw [show k = p by omega])]
      · rw [show x = 0 from Subtype.ext (by rw [hxk, ZeroMemClass.coe_zero, MvPolynomial.esymm, Finset.powersetCard_eq_empty.mpr (by simp; omega), Finset.sum_empty]), map_zero]) : nonPrimeSpan K p a ≤ RingHom.ker evalK.toRingHom) hj_mem
    have hevK_W1 : evalK ⟨W1K, hW1K_sym⟩ = Polynomial.C lam * Polynomial.X := by
      rw [show (⟨W1K, hW1K_sym⟩ : MvPolynomial.symmetricSubalgebra (Fin a) K) = algebraMap K _ lam * ⟨MvPolynomial.esymm (Fin a) K (ip.1 + 1), MvPolynomial.esymm_isSymmetric _ _ _⟩ + ⟨j, hj_sym⟩ from Subtype.ext (by rw [hip1]; exact hdecomp),
        map_add, map_mul, AlgHom.commutes, hevK_j, add_zero]
      change Polynomial.C lam * (MvPolynomial.aeval fun j : Fin a ↦ if j = ip then (Polynomial.X : Polynomial K) else 0) ((MvPolynomial.esymmAlgEquiv (Fin a) K (Fintype.card_fin a)).symm ⟨MvPolynomial.esymm (Fin a) K (ip + 1), _⟩) = _
      rw [MvPolynomial.esymmAlgEquiv_symm_apply, MvPolynomial.aeval_X]; simp
    have hsignK : (-1 : K) ^ (p + 1) = 1 := hp.eq_two_or_odd.elim (fun h2 ↦ by subst h2; have : (-1 : K) = 1 := (eq_neg_of_add_eq_zero_left (by simpa [one_add_one_eq_two] using CharP.cast_eq_zero K 2)).symm; simp [this]) fun ho ↦ (show Even (p + 1) by rw [Nat.even_iff]; obtain ⟨t, ht⟩ := ho; omega).neg_one_pow
    rw [hcomm, hevZ_W1, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_neg, Polynomial.map_one, Polynomial.map_X,
      show (-1 : Polynomial K) ^ (p + 1) = 1 by rw [← Polynomial.C_1, ← Polynomial.C_neg, ← map_pow, hsignK, map_one], one_mul] at hevK_W1
    simpa using (congrArg (fun q : Polynomial K ↦ q.coeff 1) hevK_W1).symm
  have hW1K_eq : W1K = MvPolynomial.esymm (Fin a) K p + j := by simpa [hlam1] using hdecomp
  exact ⟨W1Z, j, hj_sym, hpW1Z, hW1K_eq, (show j = W1K - MvPolynomial.esymm (Fin a) K p by rw [hW1K_eq]; ring) ▸ hW1K_hom.sub (isHomogeneous_esymm_fin a p), hj_mem⟩

end WilsonHelpers

section MatrixAndExtHelpers
variable {K : Type*} [Field K]

private lemma telescoping_prod_sub_one {R : Type*} [CommRing R] : ∀ (a : ℕ) (x : Fin a → R),
    ∑ r : Fin a, x r * ∏ j ∈ Finset.univ.filter (· < r), (1 + x j) = (∏ r : Fin a, (1 + x r)) - 1
  | 0, _ => by simp
  | a + 1, x => by
    rw [Fin.sum_univ_castSucc, Fin.prod_univ_castSucc]
    have hprev : ∀ i : Fin a, (∏ j ∈ Finset.univ.filter (· < i.castSucc), (1 + x j)) = ∏ j ∈ Finset.univ.filter (· < i), (1 + x j.castSucc) := fun i ↦
      Finset.prod_bij (fun j hj ↦ ⟨j.1, by have : j.1 < i.1 := (Finset.mem_filter.mp hj).2; omega⟩) (fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩)
        (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h)) (fun j hj ↦ ⟨j.castSucc, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩, Fin.ext rfl⟩) fun _ _ ↦ rfl
    have hlast : (∏ j ∈ Finset.univ.filter (· < Fin.last a), (1 + x j)) = ∏ j : Fin a, (1 + x j.castSucc) :=
      Finset.prod_bij (fun j hj ↦ ⟨j.1, (Finset.mem_filter.mp hj).2⟩) (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
        (fun j _ ↦ ⟨j.castSucc, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩, Fin.ext rfl⟩) fun _ _ ↦ rfl
    rw [Finset.sum_congr rfl fun i _ ↦ by rw [hprev i], telescoping_prod_sub_one a (fun i ↦ x i.castSucc), hlast]; ring

private lemma matrix_rank_map_fieldHom {L F : Type*} [Field L] [Field F] {ι : Type*} [Fintype ι] (φ : L →+* F) (M : Matrix ι ι L) :
    (M.map φ).rank = M.rank := by
  classical; let e := Fintype.equivFin ι; let A : Matrix (Fin (Fintype.card ι)) (Fin (Fintype.card ι)) L := M.submatrix e.symm e.symm
  have h1A : (1 + A).map φ = 1 + A.map φ := Matrix.ext fun i j ↦ by simp [Matrix.one_apply]; split_ifs <;> simp
  have hr : (A.map φ).rank = A.rank := by
    have hL := rankSeq_one_add_toLin' A 1; have hF := rankSeq_one_add_toLin' (A.map φ) 1
    simp only [pow_one] at hL hF; rw [← hF, ← hL]
    rw [show 1 + Matrix.toLin' (A.map φ) = Matrix.toLin' ((1 + A).map φ) by rw [h1A, map_add, Matrix.toLin'_one],
      show 1 + Matrix.toLin' A = Matrix.toLin' (1 + A) by rw [map_add, Matrix.toLin'_one]]
    exact rankSeq_mapMatrix φ (1 + A) 1
  rw [← Matrix.rank_submatrix (M.map φ) e.symm e.symm, ← Matrix.rank_submatrix M e.symm e.symm]; exact hr

private lemma matrix_rank_eval_zero_le_ratFunc {ι : Type*} [Fintype ι] (M : Matrix ι ι (Polynomial K)) :
    (M.map (Polynomial.eval 0)).rank ≤ (M.map (algebraMap (Polynomial K) (RatFunc K))).rank := by
  classical; let M₀ := M.map (Polynomial.eval 0); obtain ⟨V, U, e, hV, hU, hVU⟩ := Matrix.exists_rank_normal_form M₀
  let N : Matrix ι ι (Polynomial K) := V.map Polynomial.C * M * U.map Polynomial.C
  let idx : Fin M₀.rank → ι := fun i ↦ e.symm (Sum.inl i); let S := N.submatrix idx idx
  have hNeval : N.map (Polynomial.eval 0) = V * M₀ * U := by
    change (Polynomial.evalRingHom (0 : K)).mapMatrix N = V * M₀ * U
    simp only [N, map_mul]; rw [show (Polynomial.evalRingHom (0 : K)).mapMatrix (V.map Polynomial.C) = V by ext; simp, show (Polynomial.evalRingHom (0 : K)).mapMatrix (U.map Polynomial.C) = U by ext; simp]; rfl
  have hSeval : S.map (Polynomial.eval 0) = 1 := Matrix.ext fun i j ↦ by
    change (N.map (Polynomial.eval 0)) (e.symm (Sum.inl i)) (e.symm (Sum.inl j)) = _; rw [hNeval, hVU]; simp [Matrix.submatrix_apply, Matrix.one_apply]
  have hdet_ne : S.det ≠ 0 := fun h0 ↦ one_ne_zero <| by
    have := congrArg (Polynomial.eval (0 : K)) h0; rwa [RingHom.map_det (Polynomial.evalRingHom (0 : K)) S, hSeval, Matrix.det_one, Polynomial.eval_zero] at this
  let ιF := algebraMap (Polynomial K) (RatFunc K); let φ := algebraMap K (RatFunc K)
  have hSdetF : ((N.map ιF).submatrix idx idx).det ≠ 0 := by
    rw [show (N.map ιF).submatrix idx idx = ιF.mapMatrix S from rfl, ← RingHom.map_det ιF S]
    exact fun h0 ↦ hdet_ne (RatFunc.algebraMap_injective K (by rwa [map_zero]))
  have hle_N : M₀.rank ≤ (N.map ιF).rank := (Fintype.card_fin M₀.rank).symm.trans_le ((Matrix.rank_of_det_ne_zero hSdetF).symm.trans_le (Matrix.rank_submatrix_le _ idx idx))
  have hNmap : N.map ιF = V.map φ * M.map ιF * U.map φ := by
    change ιF.mapMatrix N = _; simp only [N, map_mul]
    have hcomp : ∀ x : K, ιF (Polynomial.C x) = φ x := fun x ↦ (IsScalarTower.algebraMap_apply K (Polynomial K) (RatFunc K) x).symm
    rw [show ιF.mapMatrix (V.map Polynomial.C) = V.map φ by ext; exact hcomp _, show ιF.mapMatrix (U.map Polynomial.C) = U.map φ by ext; exact hcomp _]; rfl
  have hVd : IsUnit (V.map φ).det := (RingHom.map_det φ V).symm ▸ ((Matrix.isUnit_iff_isUnit_det V).mp hV).map φ
  have hUd : IsUnit (U.map φ).det := (RingHom.map_det φ U).symm ▸ ((Matrix.isUnit_iff_isUnit_det U).mp hU).map φ
  rwa [hNmap, Matrix.rank_mul_eq_left_of_isUnit_det _ _ hUd, Matrix.rank_mul_eq_right_of_isUnit_det _ _ hVd] at hle_N

private noncomputable def truncToMat {L : Type*} [Field L] {a d : ℕ} (T : Module.End L (TruncPoly L (Fin a) d)) :
    Matrix (Fin a → Fin d) (Fin a → Fin d) L :=
  LinearMap.toMatrix' ((truncPolyEquivFun L (Fin a) d).toLinearMap.comp (T.comp (truncPolyEquivFun L (Fin a) d).symm.toLinearMap))

private lemma truncToMat_rank {L : Type*} [Field L] {a d : ℕ} (T : Module.End L (TruncPoly L (Fin a) d)) :
    (truncToMat T).rank = finrank L (LinearMap.range T) := by
  rw [truncToMat, Matrix.rank, ← Matrix.toLin'_apply', Matrix.toLin'_toMatrix', LinearMap.range_comp,
    LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr (truncPolyEquivFun L (Fin a) d).symm.surjective)]
  exact (Submodule.equivMapOfInjective (truncPolyEquivFun L (Fin a) d).toLinearMap (truncPolyEquivFun L (Fin a) d).injective _).finrank_eq.symm

private lemma truncToMat_comp {L : Type*} [Field L] {a d : ℕ} (T₁ T₂ : Module.End L (TruncPoly L (Fin a) d)) :
    truncToMat (T₁.comp T₂) = truncToMat T₁ * truncToMat T₂ :=
  Matrix.toLin'.injective <| by rw [truncToMat, truncToMat, truncToMat, Matrix.toLin'_mul, Matrix.toLin'_toMatrix', Matrix.toLin'_toMatrix', Matrix.toLin'_toMatrix']; ext v; simp

private lemma truncToMat_pow {L : Type*} [Field L] {a d : ℕ} (T : Module.End L (TruncPoly L (Fin a) d)) (n : ℕ) :
    truncToMat (T ^ n) = (truncToMat T) ^ n := by
  induction n with | zero => exact Matrix.toLin'.injective (by rw [pow_zero, pow_zero, Matrix.toLin'_one, truncToMat, Matrix.toLin'_toMatrix']; ext v; simp) | succ n ih => rw [pow_succ, pow_succ, ← ih]; exact truncToMat_comp _ _

private lemma truncToMat_sum {L : Type*} [Field L] {a d : ℕ} {ι' : Type*} (s : Finset ι') (T : ι' → Module.End L (TruncPoly L (Fin a) d)) :
    truncToMat (∑ i ∈ s, T i) = ∑ i ∈ s, truncToMat (T i) := by
  classical; induction s using Finset.induction_on with
  | empty => exact Matrix.toLin'.injective (by rw [truncToMat, Finset.sum_empty, Finset.sum_empty, map_zero, Matrix.toLin'_toMatrix']; ext v; simp)
  | insert i s his ih => rw [Finset.sum_insert his, Finset.sum_insert his, ← ih]; exact Matrix.toLin'.injective (by rw [truncToMat, truncToMat, truncToMat, map_add, Matrix.toLin'_toMatrix', Matrix.toLin'_toMatrix', Matrix.toLin'_toMatrix']; ext v; simp)

private lemma truncPolyEquivFun_symm_single {L : Type*} [Field L] {a d : ℕ} (β : Fin a → Fin d) :
    (truncPolyEquivFun L (Fin a) d).symm (Pi.single (M := fun _ ↦ L) β (1 : L)) =
      truncMk L (Fin a) d (MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun i ↦ (β i).1) 1) := by
  rw [truncPolyEquivFun_symm_apply, Finset.sum_eq_single β (fun _ _ h ↦ by simp [Pi.single_eq_of_ne h]) (fun h ↦ absurd (Finset.mem_univ β) h), Pi.single_eq_same, one_smul, ← prod_X_pow_eq_monomial L, map_prod]
  exact Finset.prod_congr rfl fun _ _ ↦ (map_pow _ _ _).symm

private lemma finrank_range_e1_pow_comp_permSum_le (a d : ℕ) (c' : Equiv.Perm (Fin a) → K) (j : ℕ)
    (P : Module.End K (TruncPoly K (Fin a) d))
    (hP : ∀ g, P (truncMk K (Fin a) d g) = ∑ σ : Equiv.Perm (Fin a), c' σ • truncMk K (Fin a) d (MvPolynomial.rename σ g)) :
    finrank K (LinearMap.range (((LinearMap.mulLeft K (truncMk K (Fin a) d (MvPolynomial.esymm (Fin a) K 1))) ^ j).comp P)) ≤
    finrank K (LinearMap.range (((LinearMap.mulLeft K (truncMk K (Fin a) d ((∏ i : Fin a, (1 + MvPolynomial.X i)) - 1))) ^ j).comp P)) := by
  classical; by_cases ha0 : a = 0
  · subst ha0; rw [show MvPolynomial.esymm (Fin 0) K 1 = (∏ i : Fin 0, (1 + MvPolynomial.X i)) - 1 by rw [MvPolynomial.esymm, Finset.powersetCard_eq_empty.mpr (by simp)]; simp]
  have ha1 : 1 ≤ a := Nat.pos_of_ne_zero ha0
  let F := RatFunc K; let φ : K →+* F := algebraMap K F; let ιF : Polynomial K →+* F := algebraMap (Polynomial K) F
  let PF : Module.End F (TruncPoly F (Fin a) d) := ∑ σ : Equiv.Perm (Fin a), φ (c' σ) • (truncPolyLift F d (fun i ↦ truncMk F (Fin a) d (MvPolynomial.X (σ i))) (fun i ↦ truncMk_X_pow F (Fin a) d (σ i))).toLinearMap
  have hPF : ∀ g, PF (truncMk F (Fin a) d g) = ∑ σ : Equiv.Perm (Fin a), φ (c' σ) • truncMk F (Fin a) d (MvPolynomial.rename σ g) := fun g ↦ by
    simp only [PF, LinearMap.sum_apply, LinearMap.smul_apply, AlgHom.toLinearMap_apply]
    exact Finset.sum_congr rfl fun σ _ ↦ congrArg (φ (c' σ) • ·) (AlgHom.congr_fun (MvPolynomial.algHom_ext (f := (truncPolyLift F d _ _).comp (truncMk F (Fin a) d)) (g := (truncMk F (Fin a) d).comp (MvPolynomial.rename σ)) fun i ↦ by simp) g)
  have htoMat_mul : ∀ f, truncToMat (LinearMap.mulLeft F (truncMk F (Fin a) d (MvPolynomial.map φ f))) = (truncToMat (LinearMap.mulLeft K (truncMk K (Fin a) d f))).map φ := fun f ↦ Matrix.ext fun α β ↦ by
    simp only [truncToMat, Matrix.map_apply, LinearMap.toMatrix'_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.mulLeft_apply]
    rw [truncPolyEquivFun_symm_single (L := F) β, truncPolyEquivFun_symm_single (L := K) β, ← map_mul, ← map_mul, truncPolyEquivFun_truncMk, truncPolyEquivFun_truncMk,
      show MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun i ↦ (β i).1) (1 : F) = MvPolynomial.map φ (MvPolynomial.monomial _ 1) by simp [MvPolynomial.map_monomial], ← map_mul, MvPolynomial.coeff_map]
  have htoMat_P : truncToMat PF = (truncToMat P).map φ := Matrix.ext fun α β ↦ by
    simp only [truncToMat, Matrix.map_apply, LinearMap.toMatrix'_apply, LinearMap.comp_apply, LinearEquiv.coe_coe]
    rw [truncPolyEquivFun_symm_single (L := F) β, truncPolyEquivFun_symm_single (L := K) β, hPF, hP, map_sum, map_sum, Finset.sum_apply, Finset.sum_apply, map_sum]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    simp only [map_smul, Pi.smul_apply, smul_eq_mul, map_mul, truncPolyEquivFun_truncMk, MvPolynomial.rename_monomial, MvPolynomial.coeff_monomial]; split_ifs <;> simp
  let B (r : ℕ) := truncToMat (LinearMap.mulLeft K (truncMk K (Fin a) d (MvPolynomial.esymm (Fin a) K r)))
  let Q := truncToMat P; let M : Matrix (Fin a → Fin d) (Fin a → Fin d) (Polynomial K) := (∑ r ∈ Finset.Icc 1 a, ((Polynomial.X : Polynomial K) ^ (r - 1)) • (B r).map Polynomial.C) ^ j * Q.map Polynomial.C
  have hMeval : M.map (Polynomial.eval 0) = (B 1) ^ j * Q := by
    change (Polynomial.evalRingHom (0 : K)).mapMatrix M = _; simp only [M, map_mul, map_pow]
    have hs : (Polynomial.evalRingHom (0 : K)).mapMatrix (∑ r ∈ Finset.Icc 1 a, ((Polynomial.X : Polynomial K) ^ (r - 1)) • (B r).map Polynomial.C) = B 1 := by
      rw [map_sum, Finset.sum_eq_single 1 (fun r hr hne ↦ Matrix.ext fun _ _ ↦ by have := (Finset.mem_Icc.mp hr).1; simp [Polynomial.eval_pow, zero_pow (by omega : r - 1 ≠ 0)]) (fun h ↦ absurd (Finset.mem_Icc.mpr ⟨le_rfl, ha1⟩) h)]; ext; simp
    rw [hs]; congr 1; ext; simp
  let t : F := ιF Polynomial.X; have ht_ne : t ≠ 0 := fun h0 ↦ Polynomial.X_ne_zero (RatFunc.algebraMap_injective K (by rwa [map_zero]))
  let Xt_poly : MvPolynomial (Fin a) F := ∑ r ∈ Finset.Icc 1 a, MvPolynomial.C (t ^ (r - 1)) * MvPolynomial.esymm (Fin a) F r
  let Xt_op : Module.End F (TruncPoly F (Fin a) d) := LinearMap.mulLeft F (truncMk F (Fin a) d Xt_poly)
  have hMmap : M.map ιF = truncToMat ((Xt_op ^ j).comp PF) := by
    rw [truncToMat_comp, truncToMat_pow, htoMat_P]; change ιF.mapMatrix M = _; simp only [M, map_mul, map_pow]
    rw [show ιF.mapMatrix (Q.map Polynomial.C) = Q.map φ from Matrix.ext fun _ _ ↦ (IsScalarTower.algebraMap_apply K (Polynomial K) F _).symm]; congr 2
    have hXt : Xt_op = ∑ r ∈ Finset.Icc 1 a, (t ^ (r - 1)) • LinearMap.mulLeft F (truncMk F (Fin a) d (MvPolynomial.esymm (Fin a) F r)) := LinearMap.ext fun x ↦ by
      simp only [Xt_op, Xt_poly, LinearMap.mulLeft_apply, map_sum, map_mul, Finset.sum_mul, LinearMap.sum_apply, LinearMap.smul_apply]
      exact Finset.sum_congr rfl fun r _ ↦ by change algebraMap F _ _ * _ * x = _; rw [mul_assoc, Algebra.smul_def]
    rw [hXt, truncToMat_sum, map_sum]; refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [show truncToMat ((t ^ (r - 1)) • LinearMap.mulLeft F (truncMk F (Fin a) d (MvPolynomial.esymm (Fin a) F r))) = (t ^ (r - 1)) • truncToMat _ from Matrix.toLin'.injective (by rw [truncToMat, truncToMat, map_smul, Matrix.toLin'_toMatrix', Matrix.toLin'_toMatrix']; ext; simp),
      show MvPolynomial.esymm (Fin a) F r = MvPolynomial.map φ (MvPolynomial.esymm (Fin a) K r) by simp [MvPolynomial.esymm, map_sum, map_prod], htoMat_mul]
    ext α β; change ιF (Polynomial.X ^ (r - 1) * Polynomial.C (B r α β)) = t ^ (r - 1) * φ (B r α β); rw [map_mul, map_pow]; rfl
  let Dt := truncSubstEquiv (K := F) (a := a) (d := d) (fun _ ↦ MvPolynomial.C t) (fun _ ↦ by simpa using ht_ne)
  have hDt_P : ∀ x, Dt (PF x) = PF (Dt x) := fun x ↦ by
    obtain ⟨g, rfl⟩ := truncMk_surjective F (Fin a) d x; rw [hPF, map_sum, truncSubstEquiv_truncMk, hPF]
    refine Finset.sum_congr rfl fun σ _ ↦ by
      rw [map_smul, truncSubstEquiv_truncMk]; congr 2
      exact AlgHom.congr_fun (MvPolynomial.algHom_ext (f := (MvPolynomial.aeval fun i : Fin a ↦ MvPolynomial.X i * MvPolynomial.C t).comp (MvPolynomial.rename σ)) (g := (MvPolynomial.rename σ).comp (MvPolynomial.aeval fun i : Fin a ↦ MvPolynomial.X i * MvPolynomial.C t)) fun i ↦ by simp) g
  have hDt_Hm : Dt (truncMk F (Fin a) d ((∏ i : Fin a, (1 + MvPolynomial.X i)) - 1)) = t • truncMk F (Fin a) d Xt_poly := by
    rw [truncSubstEquiv_truncMk, groupOpPoly_eq_sum_esymm, map_sum]
    have ht : ∀ r ∈ Finset.Icc 1 a, MvPolynomial.aeval (fun i : Fin a ↦ MvPolynomial.X i * MvPolynomial.C t) (MvPolynomial.esymm (Fin a) F r) = MvPolynomial.C t * (MvPolynomial.C (t ^ (r - 1)) * MvPolynomial.esymm (Fin a) F r) := fun r hr ↦ by
      rw [aeval_X_mul_const_of_hom (MvPolynomial.C t) (isHomogeneous_esymm_fin a r), ← map_pow, ← mul_assoc, ← map_mul, ← pow_succ', Nat.sub_add_cancel (Finset.mem_Icc.mp hr).1]
    rw [Finset.sum_congr rfl ht, ← Finset.mul_sum, map_mul]; exact (Algebra.smul_def t _).symm
  have hpow_mul : ∀ (n : ℕ) (u y : TruncPoly F (Fin a) d), ((LinearMap.mulLeft F u) ^ n) y = u ^ n * y := fun n u y ↦ by
    induction n with | zero => simp | succ n ih => rw [pow_succ', Module.End.mul_apply, ih, LinearMap.mulLeft_apply, pow_succ', mul_assoc]
  have hDt_conj : ∀ x, Dt (((LinearMap.mulLeft F (truncMk F (Fin a) d ((∏ i : Fin a, (1 + MvPolynomial.X i)) - 1))) ^ j).comp PF x) = (t ^ j) • ((Xt_op ^ j).comp PF (Dt x)) := fun x ↦ by
    simp only [LinearMap.comp_apply, hpow_mul, map_mul, map_pow, hDt_Hm, hDt_P, smul_pow, smul_mul_assoc]; exact congrArg (t ^ j • ·) (hpow_mul j _ _).symm
  have hrank_Xt : finrank F (LinearMap.range ((Xt_op ^ j).comp PF)) = finrank F (LinearMap.range (((LinearMap.mulLeft F (truncMk F (Fin a) d ((∏ i : Fin a, (1 + MvPolynomial.X i)) - 1))) ^ j).comp PF)) := by
    have hsm : LinearMap.range ((t ^ j) • ((Xt_op ^ j).comp PF)) = LinearMap.range ((Xt_op ^ j).comp PF) := Submodule.ext fun y ↦
      ⟨fun ⟨x, hx⟩ ↦ ⟨(t ^ j) • x, by simpa using hx⟩, fun ⟨x, hx⟩ ↦ ⟨(t ^ j)⁻¹ • x, by simp [← hx, smul_smul, inv_mul_cancel₀ (pow_ne_zero j ht_ne)]⟩⟩
    have hcg : Submodule.map Dt.toLinearMap (LinearMap.range (((LinearMap.mulLeft F (truncMk F (Fin a) d ((∏ i : Fin a, (1 + MvPolynomial.X i)) - 1))) ^ j).comp PF)) = LinearMap.range ((t ^ j) • ((Xt_op ^ j).comp PF)) :=
      Submodule.ext fun y ↦ ⟨fun ⟨_, ⟨x, rfl⟩, rfl⟩ ↦ ⟨Dt x, (hDt_conj x).symm⟩, fun ⟨x, rfl⟩ ↦ ⟨_, ⟨Dt.symm x, rfl⟩, by rw [AlgEquiv.toLinearMap_apply, hDt_conj, Dt.apply_symm_apply]; rfl⟩⟩
    rw [← hsm, ← hcg]; exact (Submodule.equivMapOfInjective Dt.toLinearMap Dt.injective _).finrank_eq.symm
  have hHm_map : MvPolynomial.map φ (((∏ i : Fin a, (1 + MvPolynomial.X i)) - 1 : MvPolynomial (Fin a) K)) = (∏ i : Fin a, (1 + MvPolynomial.X i)) - 1 := by simp [map_sub, map_prod, map_add, map_one]
  calc finrank K (LinearMap.range (((LinearMap.mulLeft K (truncMk K (Fin a) d (MvPolynomial.esymm (Fin a) K 1))) ^ j).comp P))
      = ((B 1) ^ j * Q).rank := by rw [← truncToMat_rank, truncToMat_comp, truncToMat_pow]
    _ = (M.map (Polynomial.eval 0)).rank := by rw [hMeval]
    _ ≤ (M.map ιF).rank := matrix_rank_eval_zero_le_ratFunc M
    _ = finrank F (LinearMap.range ((Xt_op ^ j).comp PF)) := by rw [hMmap, truncToMat_rank]
    _ = finrank F (LinearMap.range (((LinearMap.mulLeft F (truncMk F (Fin a) d ((∏ i : Fin a, (1 + MvPolynomial.X i)) - 1))) ^ j).comp PF)) := hrank_Xt
    _ = ((truncToMat (((LinearMap.mulLeft K (truncMk K (Fin a) d ((∏ i : Fin a, (1 + MvPolynomial.X i)) - 1))) ^ j).comp P)).map φ).rank := by
        rw [← truncToMat_rank, truncToMat_comp, truncToMat_pow, ← hHm_map, htoMat_mul, htoMat_P, truncToMat_comp, truncToMat_pow]; congr 1; change _ = φ.mapMatrix _; simp [map_mul, map_pow]; rfl
    _ = finrank K (LinearMap.range (((LinearMap.mulLeft K (truncMk K (Fin a) d ((∏ i : Fin a, (1 + MvPolynomial.X i)) - 1))) ^ j).comp P)) := by rw [matrix_rank_map_fieldHom φ, truncToMat_rank]

private lemma derivationExt_zero_eq_zero {V : Type*} [AddCommGroup V] [Module K V] (N : Module.End K V) : derivationExt 0 N = 0 := by
  apply exteriorPower.linearMap_ext; apply AlternatingMap.ext; intro v; simp

private lemma isNilpotent_derivationExt {V : Type*} [AddCommGroup V] [Module K V] (r : ℕ) {N : Module.End K V} (hN : IsNilpotent N) :
    IsNilpotent (derivationExt r N) := by
  rcases hN with ⟨m, hm⟩; rcases Nat.eq_zero_or_pos r with rfl | hr0; · exact ⟨1, by rw [pow_one, derivationExt_zero_eq_zero]⟩
  refine ⟨r * m + 1, ?_⟩
  let T (k : ℕ) : Set (⋀[K]^r V) := {y | ∃ (w : Fin r → V) (α : Fin r → ℕ), (∑ i, α i) = k ∧ y = exteriorPower.ιMulti K r fun i ↦ (N ^ α i) (w i)}
  have hstep : ∀ k, Submodule.map (derivationExt r N) (Submodule.span K (T k)) ≤ Submodule.span K (T (k + 1)) := fun k ↦ Submodule.map_span_le.mpr <| by
    rintro _ ⟨w, α, hs, rfl⟩; rw [derivationExt_ιMulti]; refine Submodule.sum_mem _ fun j _ ↦ Submodule.subset_span ⟨w, Function.update α j (α j + 1), ?_, ?_⟩
    · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), ← Finset.add_sum_erase (f := α) _ (Finset.mem_univ j), Function.update_self, Finset.sum_congr rfl fun i hi ↦ Function.update_of_ne (Finset.ne_of_mem_erase hi) _ _]; omega
    · congr 1; funext i; by_cases hij : i = j <;> [(subst hij; simp [pow_succ']); simp [Function.update_of_ne hij]]
  have hpow : ∀ k (v : Fin r → V), ((derivationExt r N) ^ k) (exteriorPower.ιMulti K r v) ∈ Submodule.span K (T k) := fun k ↦ by
    induction k with | zero => intro v; exact Submodule.subset_span ⟨v, fun _ ↦ 0, by simp, by simp⟩ | succ k ih => intro v; rw [pow_succ', Module.End.mul_apply]; exact hstep k (Submodule.mem_map_of_mem (ih v))
  have hTz : T (r * m + 1) ⊆ {(0 : ⋀[K]^r V)} := by
    rintro _ ⟨w, α, hs, rfl⟩; rw [Set.mem_singleton_iff]
    have hex : ∃ i : Fin r, m ≤ α i := by by_contra hall; push Not at hall; have hle := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hall i; rw [Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, smul_eq_mul, mul_one, hs] at hle; omega
    obtain ⟨i, hi⟩ := hex; exact (exteriorPower.ιMulti K r).map_coord_zero i (by rw [show α i = (α i - m) + m from (Nat.sub_add_cancel hi).symm, pow_add, hm, mul_zero, LinearMap.zero_apply])
  apply exteriorPower.linearMap_ext; apply AlternatingMap.ext; intro v
  exact (Submodule.mem_bot K).mp ((Submodule.span_le.mpr hTz) (hpow (r * m + 1) v))

private lemma blockCount_one_add_derivationExt_congr {M₁ M₂ : Type*} [AddCommGroup M₁] [Module K M₁] [FiniteDimensional K M₁] [AddCommGroup M₂] [Module K M₂] [FiniteDimensional K M₂]
    (r : ℕ) {N₁ : Module.End K M₁} {N₂ : Module.End K M₂} (e : M₁ ≃ₗ[K] M₂) (he : ∀ x, e (N₁ x) = N₂ (e x)) (c : ℕ) :
    blockCount (1 + derivationExt r N₁) c = blockCount (1 + derivationExt r N₂) c := by
  refine blockCount_conj _ _ (extMapLinearEquiv r e) (fun z ↦ ?_) c
  have hder : (extMapLinearEquiv r e).toLinearMap.comp (derivationExt r N₁) = (derivationExt r N₂).comp (extMapLinearEquiv r e).toLinearMap := by
    apply exteriorPower.linearMap_ext; apply AlternatingMap.ext; intro v
    have hm : ∀ u, extMapLinearEquiv r e (exteriorPower.ιMulti K r u) = exteriorPower.ιMulti K r (e ∘ u) := fun u ↦ exteriorPower.map_apply_ιMulti e.toLinearMap u
    change extMapLinearEquiv r e (derivationExt r N₁ (exteriorPower.ιMulti K r v)) = derivationExt r N₂ (extMapLinearEquiv r e (exteriorPower.ιMulti K r v))
    rw [derivationExt_ιMulti, map_sum, hm, derivationExt_ιMulti]; refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [hm]; congr 1; funext j; by_cases hji : j = i <;> [(subst hji; simp [he]); simp [Function.update_of_ne hji]]
  change extMapLinearEquiv r e (z + derivationExt r N₁ z) = extMapLinearEquiv r e z + derivationExt r N₂ (extMapLinearEquiv r e z); rw [map_add]; exact congrArg _ (LinearMap.congr_fun hder z)

private lemma blockCount_tensor_group_eq_lie_jordanBlock {M₁ : Type*} [AddCommGroup M₁] [Module K M₁] [FiniteDimensional K M₁]
    {f₁ : Module.End K M₁} (hf₁ : IsUnipotent f₁) (n c : ℕ) :
    blockCount (TensorProduct.map f₁ (jordanBlock K n)) c =
      blockCount (1 + (LinearMap.rTensor (Fin n → K) (f₁ - 1) + LinearMap.lTensor M₁ (shift K n))) c := by
  obtain ⟨U, hU⟩ := isUnit_of_isUnipotent hf₁; let f₁_inv : Module.End K M₁ := (U⁻¹ : (Module.End K M₁)ˣ)
  have hmul : f₁ * f₁_inv = 1 := by rw [← hU]; exact U.mul_inv
  have hinv : f₁_inv * f₁ = 1 := by rw [← hU]; exact U.inv_mul
  have hcomm : Commute f₁ f₁_inv := by rw [Commute, SemiconjBy, hmul, hinv]
  let ePi : (M₁ ⊗[K] (Fin n → K)) ≃ₗ[K] (Fin n → M₁) := TensorProduct.piScalarRight K K M₁ (Fin n)
  let φ : (Fin n → M₁) ≃ₗ[K] (Fin n → M₁) := LinearEquiv.ofLinearMap
    { toFun := fun w j ↦ (f₁ ^ (n - 1 - j.1)) (w j), map_add' := fun _ _ ↦ funext fun _ ↦ by simp, map_smul' := fun _ _ ↦ funext fun _ ↦ by simp }
    { toFun := fun w j ↦ (f₁_inv ^ (n - 1 - j.1)) (w j), map_add' := fun _ _ ↦ funext fun _ ↦ by simp, map_smul' := fun _ _ ↦ funext fun _ ↦ by simp }
    (LinearMap.ext fun w ↦ funext fun j ↦ by change ((f₁ ^ (n - 1 - j.1)) * (f₁_inv ^ (n - 1 - j.1))) (w j) = w j; rw [← hcomm.mul_pow, hmul, one_pow]; rfl)
    (LinearMap.ext fun w ↦ funext fun j ↦ by change ((f₁_inv ^ (n - 1 - j.1)) * (f₁ ^ (n - 1 - j.1))) (w j) = w j; rw [← hcomm.symm.mul_pow, hinv, one_pow]; rfl)
  let e := (ePi.trans φ).trans ePi.symm; let Lop := 1 + (LinearMap.rTensor (Fin n → K) (f₁ - 1) + LinearMap.lTensor M₁ (shift K n))
  refine (blockCount_conj Lop (TensorProduct.map f₁ (jordanBlock K n)) e (fun z ↦ ePi.injective ?_) c).symm
  have he_pi : ∀ t, ePi (e t) = φ (ePi t) := fun t ↦ by simp [e]
  have hGw : ∀ t j, ePi (TensorProduct.map f₁ (jordanBlock K n) t) j = f₁ (ePi t j) + if h : j.1 + 1 < n then f₁ (ePi t ⟨j.1 + 1, h⟩) else 0 := fun t j ↦ by
    induction t using TensorProduct.inductionOn with
    | tmul y u => simp only [TensorProduct.map_tmul, ePi, TensorProduct.piScalarRight_apply, TensorProduct.piScalarRightHom_tmul, jordanBlock, LinearMap.add_apply, Module.End.one_apply, shift, LinearMap.pi_apply, Pi.add_apply, map_smul]; split_ifs <;> simp [add_smul]
    | add _ _ h1 h2 => rw [map_add, map_add, Pi.add_apply, h1, h2, map_add, Pi.add_apply, map_add]; split_ifs <;> (simp only [Pi.add_apply, map_add, add_zero]; try abel)
  rw [he_pi]; induction z using TensorProduct.inductionOn with
  | tmul x v =>
    funext j; rw [hGw (e (x ⊗ₜ v)) j, he_pi]; change (f₁ ^ (n - 1 - j.1)) (ePi (Lop (x ⊗ₜ v)) j) = _
    have heL : ePi (Lop (x ⊗ₜ v)) j = v j • f₁ x + if h : j.1 + 1 < n then v ⟨j.1 + 1, h⟩ • x else 0 := by
      simp only [Lop, LinearMap.add_apply, Module.End.one_apply, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, map_add, ePi, TensorProduct.piScalarRight_apply, TensorProduct.piScalarRightHom_tmul, Pi.add_apply, LinearMap.sub_apply, shift, LinearMap.pi_apply, smul_sub]
      split_ifs <;> [abel; simp]
    have hφx : ∀ k : Fin n, φ (ePi (x ⊗ₜ v)) k = v k • (f₁ ^ (n - 1 - k.1)) x := fun k ↦ by change (f₁ ^ (n - 1 - k.1)) (v k • x) = _; rw [map_smul]
    rw [heL, map_add, map_smul, hφx j, map_smul]; congr 1
    · change v j • ((f₁ ^ (n - 1 - j.1)) * f₁) x = v j • (f₁ * (f₁ ^ (n - 1 - j.1))) x; rw [Commute.pow_left (Commute.refl f₁)]
    · split_ifs with h
      · rw [hφx ⟨j.1 + 1, h⟩, map_smul, map_smul, show n - 1 - j.1 = (n - 1 - (j.1 + 1)) + 1 by omega, pow_succ', Module.End.mul_apply]
      · simp
  | add _ _ hu hw => simp [map_add, hu, hw]

private lemma blockCount_tensor_group_eq_lie {M₁ M₂ : Type*} [AddCommGroup M₁] [Module K M₁] [FiniteDimensional K M₁]
    [AddCommGroup M₂] [Module K M₂] [FiniteDimensional K M₂] {f₁ : Module.End K M₁} {f₂ : Module.End K M₂} (hf₁ : IsUnipotent f₁) (hf₂ : IsUnipotent f₂) (c : ℕ) :
    blockCount (TensorProduct.map f₁ f₂) c = blockCount (1 + (LinearMap.rTensor M₂ (f₁ - 1) + LinearMap.lTensor M₁ (f₂ - 1))) c := by
  obtain ⟨k, d, e₂, _, he₂, _⟩ := exists_piMap_jordanBlock hf₂
  let eAll := (TensorProduct.congr (LinearEquiv.refl K M₁) e₂).trans (TensorProduct.piRight K K M₁ fun i : Fin k ↦ Fin (d i) → K)
  have he₂s : ∀ y i, e₂ ((f₂ - 1) y) i = shift K (d i) (e₂ y i) := fun y i ↦ by
    have h1 := congrFun (he₂ y) i; simp only [LinearMap.sub_apply, Module.End.one_apply, map_sub, Pi.sub_apply]
    rw [h1, jordanBlock, LinearMap.add_apply, Module.End.one_apply, add_sub_cancel_left]
  rw [blockCount_conj _ (LinearMap.piMap fun i ↦ TensorProduct.map f₁ (jordanBlock K (d i))) eAll (fun z ↦ by
      induction z using TensorProduct.inductionOn with
      | tmul x y => funext i; simp only [eAll, LinearEquiv.trans_apply, TensorProduct.congr_tmul, LinearEquiv.refl_apply, TensorProduct.map_tmul, TensorProduct.piRight_apply, TensorProduct.piRightHom_tmul, he₂ y]; rfl
      | add _ _ hu hw => simp [map_add, hu, hw]) c,
    blockCount_conj _ (LinearMap.piMap fun i ↦ 1 + (LinearMap.rTensor (Fin (d i) → K) (f₁ - 1) + LinearMap.lTensor M₁ (shift K (d i)))) eAll (fun z ↦ by
      induction z using TensorProduct.inductionOn with
      | tmul x y => funext i; simp only [eAll, LinearEquiv.trans_apply, LinearMap.add_apply, Module.End.one_apply, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, map_add, TensorProduct.congr_tmul, LinearEquiv.refl_apply, TensorProduct.piRight_apply, TensorProduct.piRightHom_tmul, Pi.add_apply, he₂s y i]; rfl
      | add _ _ hu hw => simp [map_add, hu, hw]) c, blockCount_piMap, blockCount_piMap]
  exact Finset.sum_congr rfl fun i _ ↦ blockCount_tensor_group_eq_lie_jordanBlock hf₁ (d i) c

private noncomputable def extProdSummand' (M₁ M₂ : Type*) [AddCommGroup M₁] [Module K M₁] [AddCommGroup M₂] [Module K M₂] (r : ℕ) (i : Fin (r + 1)) :
    (⋀[K]^i.1 M₁) ⊗[K] (⋀[K]^(r - i.1) M₂) →ₗ[K] (⋀[K]^r (M₁ × M₂)) :=
  TensorProduct.lift <| ((exteriorPower.wedge K (M₁ × M₂) i.1 (r - i.1)).compl₁₂
    (exteriorPower.map i.1 (LinearMap.inl K M₁ M₂)) (exteriorPower.map (r - i.1) (LinearMap.inr K M₁ M₂))).compr₂
      (LinearEquiv.ofEq _ _ (congrArg (fun d ↦ ⋀[K]^d (M₁ × M₂)) (by have := i.2; omega))).toLinearMap

private lemma blockCount_one_add_derivationExt_prodMap {M₁ M₂ : Type*} [AddCommGroup M₁] [Module K M₁] [FiniteDimensional K M₁]
    [AddCommGroup M₂] [Module K M₂] [FiniteDimensional K M₂] (r : ℕ) (N₁ : Module.End K M₁) (N₂ : Module.End K M₂) (c : ℕ) :
    blockCount (1 + derivationExt r (LinearMap.prodMap N₁ N₂)) c =
      ∑ i : Fin (r + 1), blockCount (1 + (LinearMap.rTensor (⋀[K]^(r - i.1) M₂) (derivationExt i.1 N₁) + LinearMap.lTensor (⋀[K]^i.1 M₁) (derivationExt (r - i.1) N₂))) c := by
  classical
  let toF : (∀ i : Fin (r + 1), (⋀[K]^i.1 M₁) ⊗[K] (⋀[K]^(r - i.1) M₂)) →ₗ[K] (⋀[K]^r (M₁ × M₂)) := ∑ i : Fin (r + 1), (extProdSummand' M₁ M₂ r i).comp (LinearMap.proj i)
  have hsurj : Function.Surjective toF := by
    rw [← LinearMap.range_eq_top, eq_top_iff, ← exteriorPower.ιMulti_span K r (M₁ × M₂), Submodule.span_le]; rintro _ ⟨v, rfl⟩
    rw [show v = (fun k ↦ LinearMap.inl K M₁ M₂ (v k).1) + (fun k ↦ LinearMap.inr K M₁ M₂ (v k).2) from funext fun k ↦ by ext <;> simp]
    change (exteriorPower.ιMulti K r (M := M₁ × M₂)).toMultilinearMap _ ∈ _; rw [(exteriorPower.ιMulti K r (M := M₁ × M₂)).toMultilinearMap.map_add_univ]
    refine Submodule.sum_mem _ fun s _ ↦ ?_; set i := s.card; have hi : i ≤ r := (Finset.card_le_univ s).trans (by simp)
    have hsc : sᶜ.card = r - i := by simpa [Fintype.card_fin] using Finset.card_compl s
    have hsum : i + (r - i) = r := Nat.add_sub_of_le hi
    let e₁ : Fin i ≃ {k : Fin r // k ∈ s} := s.equivFin.symm
    let e₂ : Fin (r - i) ≃ {k : Fin r // k ∉ s} := ((finCongr hsc.symm).trans (sᶜ).equivFin.symm).trans (Equiv.subtypeEquivRight fun _ ↦ Finset.mem_compl)
    let σ : Equiv.Perm (Fin r) := ((finCongr hsum.symm).trans finSumFinEquiv.symm).trans ((Equiv.sumCongr e₁ e₂).trans (Equiv.sumCompl (· ∈ s)))
    let u : Fin i → M₁ := fun j ↦ (v (e₁ j).1).1; let w : Fin (r - i) → M₂ := fun j ↦ (v (e₂ j).1).2
    have hfun : (s.piecewise (fun k ↦ LinearMap.inl K M₁ M₂ (v k).1) (fun k ↦ LinearMap.inr K M₁ M₂ (v k).2)) ∘ σ =
        Fin.append (LinearMap.inl K M₁ M₂ ∘ u) (LinearMap.inr K M₁ M₂ ∘ w) ∘ Fin.cast hsum.symm := funext fun k ↦ by
      simp only [Function.comp_apply, σ, Equiv.trans_apply, finCongr_apply]; generalize Fin.cast hsum.symm k = k'
      refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) k'
      · rw [Fin.append_left, show finSumFinEquiv.symm (Fin.castAdd (r - i) j) = Sum.inl j from finSumFinEquiv.injective (by simp)]; simpa using Finset.piecewise_eq_of_mem _ _ _ (e₁ j).2
      · rw [Fin.append_right, show finSumFinEquiv.symm (Fin.natAdd i j) = Sum.inr j from finSumFinEquiv.injective (by simp)]; simpa using Finset.piecewise_eq_of_notMem _ _ _ (e₂ j).2
    have hmem : extProdSummand' M₁ M₂ r ⟨i, by omega⟩ (exteriorPower.ιMulti K i u ⊗ₜ exteriorPower.ιMulti K (r - i) w) ∈ LinearMap.range toF :=
      ⟨Pi.single ⟨i, by omega⟩ _, by simp only [toF, LinearMap.coe_sum, Finset.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply]; rw [Finset.sum_eq_single (⟨i, by omega⟩ : Fin (r + 1)) (fun _ _ hj ↦ by simp [Pi.single_eq_of_ne hj]) (fun h ↦ absurd (Finset.mem_univ _) h)]; simp⟩
    have hperm := (exteriorPower.ιMulti K r (M := M₁ × M₂)).map_perm (s.piecewise (fun k ↦ LinearMap.inl K M₁ M₂ (v k).1) (fun k ↦ LinearMap.inr K M₁ M₂ (v k).2)) σ
    rw [hfun, (fun {a b : ℕ} (h : a = b) (f : Fin a → M₁ × M₂) ↦ by subst h; rfl : ∀ {a b} (h : a = b) f, exteriorPower.ιMulti K b (f ∘ Fin.cast h.symm) = LinearEquiv.ofEq _ _ (congrArg (fun d ↦ ⋀[K]^d (M₁ × M₂)) h) (exteriorPower.ιMulti K a f)) hsum] at hperm
    have h1 : (Equiv.Perm.sign σ) • exteriorPower.ιMulti K r _ = extProdSummand' M₁ M₂ r ⟨i, by omega⟩ (exteriorPower.ιMulti K i u ⊗ₜ exteriorPower.ιMulti K (r - i) w) := by rw [← hperm]; simp [extProdSummand', exteriorPower.wedge_ιMulti]
    change exteriorPower.ιMulti K r _ ∈ _; rw [show exteriorPower.ιMulti K r _ = (Equiv.Perm.sign σ) • _ by rw [← h1, ← mul_smul, Int.units_mul_self, one_smul], Units.smul_def]; exact Submodule.smul_of_tower_mem _ _ hmem
  have hfin : finrank K (∀ i : Fin (r + 1), (⋀[K]^i.1 M₁) ⊗[K] (⋀[K]^(r - i.1) M₂)) = finrank K (⋀[K]^r (M₁ × M₂)) := by
    rw [Module.finrank_pi_fintype, exteriorPower.finrank_eq, Module.finrank_prod, Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp only [Module.finrank_tensorProduct, exteriorPower.finrank_eq]; rw [Fin.sum_univ_eq_sum_range (fun i ↦ (finrank K M₁).choose i * (finrank K M₂).choose (r - i))]
  let eP := LinearEquiv.ofBijective toF ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mpr hsurj, hsurj⟩
  have hnat : ∀ i : Fin (r + 1), (derivationExt r (LinearMap.prodMap N₁ N₂)).comp (extProdSummand' M₁ M₂ r i) =
      (extProdSummand' M₁ M₂ r i).comp (LinearMap.rTensor (⋀[K]^(r - i.1) M₂) (derivationExt i.1 N₁) + LinearMap.lTensor (⋀[K]^i.1 M₁) (derivationExt (r - i.1) N₂)) := fun i ↦ by
    have hofEq : ∀ {a b : ℕ} (h : a = b) (x : ⋀[K]^a (M₁ × M₂)), derivationExt b (LinearMap.prodMap N₁ N₂) (LinearEquiv.ofEq _ _ (congrArg (fun d ↦ ⋀[K]^d (M₁ × M₂)) h) x) = LinearEquiv.ofEq _ _ (congrArg (fun d ↦ ⋀[K]^d (M₁ × M₂)) h) (derivationExt a (LinearMap.prodMap N₁ N₂) x) := fun h x ↦ by subst h; rfl
    apply TensorProduct.ext'; intro x y
    let L₁ : (⋀[K]^i.1 M₁) →ₗ[K] (⋀[K]^(r - i.1) M₂) →ₗ[K] (⋀[K]^r (M₁ × M₂)) := LinearMap.mk₂ K (fun a b ↦ derivationExt r (LinearMap.prodMap N₁ N₂) (extProdSummand' M₁ M₂ r i (a ⊗ₜ b)))
      (fun _ _ _ ↦ by rw [TensorProduct.add_tmul, map_add, map_add]) (fun _ _ _ ↦ by rw [← TensorProduct.smul_tmul', map_smul, map_smul])
      (fun _ _ _ ↦ by rw [TensorProduct.tmul_add, map_add, map_add]) (fun _ _ _ ↦ by rw [TensorProduct.tmul_smul, map_smul, map_smul])
    let L₂ : (⋀[K]^i.1 M₁) →ₗ[K] (⋀[K]^(r - i.1) M₂) →ₗ[K] (⋀[K]^r (M₁ × M₂)) := LinearMap.mk₂ K (fun a b ↦ extProdSummand' M₁ M₂ r i (derivationExt i.1 N₁ a ⊗ₜ b + a ⊗ₜ derivationExt (r - i.1) N₂ b))
      (fun _ _ _ ↦ by rw [map_add, TensorProduct.add_tmul, TensorProduct.add_tmul, map_add, map_add, map_add, map_add, map_add]; abel)
      (fun _ _ _ ↦ by rw [map_smul, ← TensorProduct.smul_tmul', ← TensorProduct.smul_tmul', ← smul_add, map_smul])
      (fun _ _ _ ↦ by rw [map_add, TensorProduct.tmul_add, TensorProduct.tmul_add, map_add, map_add, map_add, map_add, map_add]; abel)
      (fun _ _ _ ↦ by rw [map_smul, TensorProduct.tmul_smul, TensorProduct.tmul_smul, ← smul_add, map_smul])
    have heq : L₁ = L₂ := by
      apply exteriorPower.linearMap_ext; apply AlternatingMap.ext; intro u; apply exteriorPower.linearMap_ext; apply AlternatingMap.ext; intro v
      change derivationExt r (LinearMap.prodMap N₁ N₂) (extProdSummand' M₁ M₂ r i (exteriorPower.ιMulti K i.1 u ⊗ₜ exteriorPower.ιMulti K (r - i.1) v)) = _
      simp only [extProdSummand', TensorProduct.lift.tmul, LinearMap.compr₂_apply, LinearMap.compl₁₂_apply, LinearEquiv.coe_coe, exteriorPower.map_apply_ιMulti, exteriorPower.wedge_ιMulti]
      rw [hofEq, derivationExt_ιMulti, Fin.sum_univ_add, map_add, map_sum, map_sum, derivationExt_ιMulti, derivationExt_ιMulti, TensorProduct.sum_tmul, TensorProduct.tmul_sum, map_add, map_sum, map_sum]
      refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun j _ ↦ ?_) (Finset.sum_congr rfl fun j _ ↦ ?_)
      · simp only [exteriorPower.map_apply_ιMulti, exteriorPower.wedge_ιMulti]; congr 2; funext k; refine Fin.addCases (fun l ↦ ?_) (fun l ↦ ?_) k
        · by_cases h : l = j <;> [(subst h; simp [Fin.append_left]); simp [Fin.append_left, Function.update_of_ne h, Function.update_of_ne (show Fin.castAdd (r - i.1) l ≠ Fin.castAdd (r - i.1) j from fun e ↦ h (Fin.ext (by simpa using congrArg Fin.val e)))]]
        · simp [Fin.append_right, Function.update_of_ne (show Fin.natAdd i.1 l ≠ Fin.castAdd (r - i.1) j from fun e ↦ by have := congrArg Fin.val e; simp at this; omega)]
      · simp only [exteriorPower.map_apply_ιMulti, exteriorPower.wedge_ιMulti]; congr 2; funext k; refine Fin.addCases (fun l ↦ ?_) (fun l ↦ ?_) k
        · simp [Fin.append_left, Function.update_of_ne (show Fin.castAdd (r - i.1) l ≠ Fin.natAdd i.1 j from fun e ↦ by have := congrArg Fin.val e; simp at this; omega)]
        · by_cases h : l = j <;> [(subst h; simp [Fin.append_right]); simp [Fin.append_right, Function.update_of_ne h, Function.update_of_ne (show Fin.natAdd i.1 l ≠ Fin.natAdd i.1 j from fun e ↦ h (Fin.ext (by simpa using congrArg Fin.val e)))]]
    exact LinearMap.congr_fun (LinearMap.congr_fun heq x) y
  rw [← blockCount_piMap]
  refine (blockCount_conj (LinearMap.piMap fun i : Fin (r + 1) ↦ 1 + (LinearMap.rTensor (⋀[K]^(r - i.1) M₂) (derivationExt i.1 N₁) + LinearMap.lTensor (⋀[K]^i.1 M₁) (derivationExt (r - i.1) N₂)))
    (1 + derivationExt r (LinearMap.prodMap N₁ N₂)) eP (fun x ↦ ?_) c).symm
  change toF (x + LinearMap.piMap _ x) = toF x + derivationExt r (LinearMap.prodMap N₁ N₂) (toF x)
  rw [map_add]; congr 1; simp only [toF, LinearMap.coe_sum, Finset.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ (LinearMap.congr_fun (hnat i) (x i)).symm

private lemma blockCount_tensor_extZero_left {M V : Type*} [AddCommGroup M] [Module K M] [FiniteDimensional K M] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (g : Module.End K V) (c : ℕ) : blockCount (TensorProduct.map (1 : Module.End K (⋀[K]^0 M)) g) c = blockCount g c :=
  blockCount_conj _ g ((TensorProduct.congr (exteriorPower.zeroEquiv K M) (LinearEquiv.refl K V)).trans (TensorProduct.lid K V))
    (fun z ↦ by induction z using TensorProduct.inductionOn with | tmul _ _ => simp | add _ _ h1 h2 => simp [map_add, h1, h2]) c

private lemma blockCount_tensor_extZero_right {M V : Type*} [AddCommGroup M] [Module K M] [FiniteDimensional K M] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (g : Module.End K V) (c : ℕ) : blockCount (TensorProduct.map g (1 : Module.End K (⋀[K]^0 M))) c = blockCount g c :=
  blockCount_conj _ g ((TensorProduct.congr (LinearEquiv.refl K V) (exteriorPower.zeroEquiv K M)).trans (TensorProduct.rid K V))
    (fun z ↦ by induction z using TensorProduct.inductionOn with | tmul _ _ => simp | add _ _ h1 h2 => simp [map_add, h1, h2]) c

end MatrixAndExtHelpers

end PrivateHelpers

/-! ### Public Normal-Form & Lefschetz API -/

public section

section TruncPolySetting
variable (K : Type*) [Field K]

/-- Endomorphism of `TruncPoly K (Fin a) d` induced by permuting variables via `σ`. -/
noncomputable def permTruncHom (a d : ℕ) (σ : Equiv.Perm (Fin a)) :
    TruncPoly K (Fin a) d →ₐ[K] TruncPoly K (Fin a) d :=
  truncPolyLift K d (fun i ↦ truncMk K (Fin a) d (MvPolynomial.X (σ i))) (fun i ↦ truncMk_X_pow K (Fin a) d (σ i))

/-- `S_a` acts on `TruncPoly K (Fin a) d` by permuting the variables `y_1, …, y_a`. -/
noncomputable def permTrunc (a d : ℕ) (σ : Equiv.Perm (Fin a)) :
    TruncPoly K (Fin a) d ≃ₐ[K] TruncPoly K (Fin a) d :=
  AlgEquiv.ofAlgHom (permTruncHom K a d σ) (permTruncHom K a d σ⁻¹)
    (truncPoly_algHom_ext K fun i ↦ by simp [permTruncHom, Equiv.Perm.apply_inv_self])
    (truncPoly_algHom_ext K fun i ↦ by simp [permTruncHom, Equiv.Perm.inv_apply_self])

/-- The group-algebra operator `∑ σ, c σ • permTrunc σ` on `TruncPoly K (Fin a) d`. -/
@[expose] noncomputable def permAlgOp (a d : ℕ) (c : Equiv.Perm (Fin a) → K) :
    Module.End K (TruncPoly K (Fin a) d) :=
  ∑ σ : Equiv.Perm (Fin a), c σ • (permTrunc K a d σ).toLinearMap

/-- The alternation operator `∑ σ ∈ S_a, sgn(σ) • σ` on `TruncPoly K (Fin a) d`. -/
@[expose] noncomputable def altOp (a d : ℕ) : Module.End K (TruncPoly K (Fin a) d) :=
  permAlgOp K a d (fun σ ↦ (Equiv.Perm.sign σ : K))

/-- The alternant subspace `Alt_d = im(altOp) ⊆ TruncPoly K (Fin a) d`. -/
@[expose] noncomputable def AltSpace (a d : ℕ) : Submodule K (TruncPoly K (Fin a) d) :=
  LinearMap.range (altOp K a d)

/-- An element `f ∈ K[y_1, …, y_a]` has order `≥ N` if every monomial in its support has total degree `≥ N`. -/
@[expose] def HasOrderGe {K : Type*} [CommSemiring K] {a : ℕ} (f : MvPolynomial (Fin a) K) (N : ℕ) : Prop :=
  ∀ m ∈ f.support, N ≤ ∑ i : Fin a, m i

/-- The group operator polynomial `H_m = ∏_{i=1}^a (1 + y_i) - 1 = ∑_{k=1}^a e_k`. -/
@[expose] noncomputable def groupOpPoly (a : ℕ) : MvPolynomial (Fin a) K :=
  (∏ i : Fin a, (1 + MvPolynomial.X i)) - 1

/-- Symmetry of `groupOpPoly K a`. -/
lemma groupOpPoly_isSymmetric (a : ℕ) : (groupOpPoly K a).IsSymmetric := fun σ ↦ by
  simp only [groupOpPoly, map_sub, map_one, map_prod, map_add, rename_X]; congr 1; exact Fintype.prod_equiv σ _ _ fun _ ↦ rfl

/-- `LinearMap.range (permAlgOp K a d c)` is invariant under multiplication by any symmetric polynomial. -/
lemma mulLeft_truncMk_mem_range_permAlgOp {K : Type*} [Field K] {a d : ℕ} {f : MvPolynomial (Fin a) K}
    (hf : f.IsSymmetric) (c : Equiv.Perm (Fin a) → K) :
    ∀ x ∈ LinearMap.range (permAlgOp K a d c), truncMk K (Fin a) d f * x ∈ LinearMap.range (permAlgOp K a d c) := by
  have hpt : ∀ (σ : Equiv.Perm (Fin a)) g, permTrunc K a d σ (truncMk K (Fin a) d g) = truncMk K (Fin a) d (MvPolynomial.rename σ g) := fun σ g ↦
    AlgHom.congr_fun (MvPolynomial.algHom_ext (f := (permTrunc K a d σ).toAlgHom.comp (truncMk K (Fin a) d)) (g := (truncMk K (Fin a) d).comp (MvPolynomial.rename σ)) fun i ↦ by simp [permTrunc, permTruncHom]) g
  rintro _ ⟨y, rfl⟩; refine ⟨truncMk K (Fin a) d f * y, ?_⟩
  simp only [permAlgOp, LinearMap.sum_apply, LinearMap.smul_apply, AlgEquiv.toLinearMap_apply, Finset.mul_sum, mul_smul_comm]
  exact Finset.sum_congr rfl fun σ _ ↦ by rw [map_mul, hpt, hf σ]

/-- Multiplication by a symmetric polynomial `f` preserves `AltSpace K a d`. -/
lemma truncMk_mul_mem_altSpace {a d : ℕ} {f : MvPolynomial (Fin a) K} (hf : f.IsSymmetric)
    {x : TruncPoly K (Fin a) d} (hx : x ∈ AltSpace K a d) :
    truncMk K (Fin a) d f * x ∈ AltSpace K a d :=
  mulLeft_truncMk_mem_range_permAlgOp hf (fun σ ↦ (Equiv.Perm.sign σ : K)) x hx

/-- Multiplication by a symmetric polynomial `f` restricted to `AltSpace K a d`. -/
@[expose] noncomputable def altMulOp (a d : ℕ) {f : MvPolynomial (Fin a) K} (hf : f.IsSymmetric) :
    Module.End K (AltSpace K a d) :=
  (LinearMap.mulLeft K (truncMk K (Fin a) d f)).restrict fun _ hx ↦ truncMk_mul_mem_altSpace K hf hx

/-- Two symmetric polynomials `f, g` have the same full Jordan type on `Alt_d`. -/
@[expose] def SameJTOnAlt {K : Type*} [Field K] {a : ℕ} {f g : MvPolynomial (Fin a) K}
    (hf : f.IsSymmetric) (hg : g.IsSymmetric) (d : ℕ) : Prop :=
  ∀ c : ℕ, blockCount (1 + altMulOp K a d hf) c = blockCount (1 + altMulOp K a d hg) c

lemma SameJTOnAlt.refl {K : Type*} [Field K] {a : ℕ} {f : MvPolynomial (Fin a) K} (hf : f.IsSymmetric) (d : ℕ) : SameJTOnAlt hf hf d := fun _ ↦ rfl
lemma SameJTOnAlt.symm {K : Type*} [Field K] {a : ℕ} {f g : MvPolynomial (Fin a) K} {hf : f.IsSymmetric} {hg : g.IsSymmetric} {d : ℕ} (h : SameJTOnAlt hf hg d) : SameJTOnAlt hg hf d := fun c ↦ (h c).symm
lemma SameJTOnAlt.trans {K : Type*} [Field K] {a : ℕ} {f g h : MvPolynomial (Fin a) K} {hf : f.IsSymmetric} {hg : g.IsSymmetric} {hh : h.IsSymmetric} {d : ℕ} (h1 : SameJTOnAlt hf hg d) (h2 : SameJTOnAlt hg hh d) : SameJTOnAlt hf hh d := fun c ↦ (h1 c).trans (h2 c)

/-- Every polynomial of order `> a * (d - 1)` vanishes in `TruncPoly K (Fin a) d`. -/
lemma truncMk_eq_zero_of_hasOrderGe {a d : ℕ} {f : MvPolynomial (Fin a) K} (hf : HasOrderGe f (a * (d - 1) + 1)) :
    truncMk K (Fin a) d f = 0 := truncMk_eq_zero_of_ordGe K hf

/-- If `f - g` has order `> a * (d - 1)`, then `altMulOp f = altMulOp g` on `Alt_d`. -/
lemma sameJTOnAlt_of_sub_hasOrderGe {a d : ℕ} {f g : MvPolynomial (Fin a) K} (hf : f.IsSymmetric) (hg : g.IsSymmetric)
    (hord : HasOrderGe (f - g) (a * (d - 1) + 1)) : SameJTOnAlt hf hg d := fun c ↦ by
  have heq : truncMk K (Fin a) d f = truncMk K (Fin a) d g := sub_eq_zero.mp (by rw [← map_sub]; exact truncMk_eq_zero_of_hasOrderGe K hord)
  rw [show altMulOp K a d hf = altMulOp K a d hg from LinearMap.ext fun x ↦ Subtype.ext <| by change truncMk K (Fin a) d f * x.1 = truncMk K (Fin a) d g * x.1; rw [heq]]

/-- The alternant basis element `a_S = altOp (truncMk (∏ i, X i ^ (f_S i)))` for `S ⊂ Fin d` of size `a`. -/
noncomputable def altBasisVec (a d : ℕ) (S : Set.powersetCard (Fin d) a) : AltSpace K a d :=
  ⟨altOp K a d (truncMk K (Fin a) d (∏ i : Fin a, MvPolynomial.X i ^ ((Set.powersetCard.ofFinEmbEquiv.symm S i : Fin d).1))), ⟨_, rfl⟩⟩

/-- **Grassmannian / Pieri Dictionary** (`§1`): `⋀^a(J_d) ≃ₗ[K] AltSpace K a d` intertwining
`derivationExt a (shift K d)` with `e_1`, `extMap a (jordanBlock K d) - 1` with `H_m`, and
the vertical-strip Pieri rule for every `e_k`. -/
theorem lefschetz_sec1_pieri_dictionary (a d : ℕ) :
    ∃ (e : (⋀[K]^a (Fin d → K)) ≃ₗ[K] AltSpace K a d),
      (∀ z, e (derivationExt a (shift K d) z) = altMulOp K a d (esymm_isSymmetric (Fin a) K 1) (e z)) ∧
      (∀ z, e ((extMap a (jordanBlock K d) - 1) z) = altMulOp K a d (groupOpPoly_isSymmetric K a) (e z)) ∧
      (∀ (k : ℕ) (S : Set.powersetCard (Fin d) a),
        altMulOp K a d (esymm_isSymmetric (Fin a) K k) (altBasisVec K a d S) =
          ∑ T ∈ (Finset.univ : Finset (Fin a)).powersetCard k,
            if h : ∀ i : Fin a, ((Set.powersetCard.ofFinEmbEquiv.symm S i : Fin d).1 + if i ∈ T then 1 else 0) < d then
              let α : Fin a → Fin d := fun i ↦ ⟨(Set.powersetCard.ofFinEmbEquiv.symm S i : Fin d).1 + if i ∈ T then 1 else 0, h i⟩
              if hinj : Function.Injective α then
                altBasisVec K a d ⟨Finset.univ.image α, by change (Finset.univ.image α).card = a; rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]⟩
              else 0
            else 0) := by
  have hpt : ∀ (σ : Equiv.Perm (Fin a)) g, permTrunc K a d σ (truncMk K (Fin a) d g) = truncMk K (Fin a) d (MvPolynomial.rename σ g) := fun σ g ↦
    AlgHom.congr_fun (MvPolynomial.algHom_ext (f := (permTrunc K a d σ).toAlgHom.comp (truncMk K (Fin a) d)) (g := (truncMk K (Fin a) d).comp (MvPolynomial.rename σ)) fun i ↦ by simp [permTrunc, permTruncHom]) g
  have hA : ∀ g, altOp K a d (truncMk K (Fin a) d g) = ∑ σ : Equiv.Perm (Fin a), (Equiv.Perm.sign σ : K) • truncMk K (Fin a) d (MvPolynomial.rename σ g) := fun g ↦ by
    simp only [altOp, permAlgOp, LinearMap.sum_apply, LinearMap.smul_apply, AlgEquiv.toLinearMap_apply, hpt]
  have halt_mul : ∀ {f : MvPolynomial (Fin a) K}, f.IsSymmetric → ∀ y, altOp K a d (truncMk K (Fin a) d f * y) = truncMk K (Fin a) d f * altOp K a d y := fun hf y ↦ by
    simp only [altOp, permAlgOp, LinearMap.sum_apply, LinearMap.smul_apply, AlgEquiv.toLinearMap_apply, Finset.mul_sum, mul_smul_comm]
    exact Finset.sum_congr rfl fun σ _ ↦ by rw [map_mul, hpt, hf σ]
  let Bext := (Pi.basisFun K (Fin d)).exteriorPower a; let e : (⋀[K]^a (Fin d → K)) ≃ₗ[K] AltSpace K a d := Bext.equiv (altBasisAux K a d (altOp K a d) hA) (revSubset a d)
  have hmul_sum : ∀ (S : Set.powersetCard (Fin d) a) (U : Finset (Finset (Fin a))) (f : MvPolynomial (Fin a) K) (hf : f.IsSymmetric),
      f = ∑ T ∈ U, ∏ i ∈ T, MvPolynomial.X i → altMulOp K a d hf (altBasisVec K a d S) =
        ∑ T ∈ U, (⟨altOp K a d (truncMk K (Fin a) d (∏ i : Fin a, MvPolynomial.X i ^ ((Set.powersetCard.ofFinEmbEquiv.symm S i : Fin d).1 + if i ∈ T then 1 else 0))), ⟨_, rfl⟩⟩ : AltSpace K a d) := fun S U f hf hfeq ↦ Subtype.ext <| by
    simp only [altBasisVec, Submodule.coe_sum]; change truncMk K (Fin a) d f * altOp K a d (truncMk K (Fin a) d _) = _
    rw [← halt_mul hf, ← map_mul, hfeq, Finset.sum_mul, map_sum, map_sum]; refine Finset.sum_congr rfl fun T _ ↦ congrArg (fun g ↦ altOp K a d (truncMk K (Fin a) d g)) ?_
    have hT : (∏ i ∈ T, (MvPolynomial.X i : MvPolynomial (Fin a) K)) = ∏ i : Fin a, MvPolynomial.X i ^ (if i ∈ T then 1 else 0) := by
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (· ∈ T), show Finset.univ.filter (· ∈ T) = T by ext; simp, Finset.prod_eq_one fun i hi ↦ by simp [(Finset.mem_filter.mp hi).2], mul_one]
      exact Finset.prod_congr rfl fun i hi ↦ by simp [hi]
    rw [hT, ← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl fun i _ ↦ by rw [← pow_add, add_comm]
  refine ⟨e, fun z ↦ LinearMap.congr_fun (Bext.ext fun S ↦ ?_) z, fun z ↦ LinearMap.congr_fun (Bext.ext fun S ↦ ?_) z, fun k S ↦ ?_⟩
  · simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, show e (Bext S) = altBasisVec K a d (revSubset a d S) by simp [e, altBasisAux, altBasisVec]]
    rw [hmul_sum _ _ _ _ rfl, exteriorPower.basis_apply, exteriorPower.ιMulti_family, derivationExt_ιMulti, map_sum]
    refine Finset.sum_bij (fun j _ ↦ ({Fin.rev j} : Finset (Fin a))) (fun _ _ ↦ by simp) (fun _ _ _ _ h ↦ Fin.rev_injective (Finset.singleton_injective h))
      (fun T hT ↦ let ⟨j, hj⟩ := Finset.card_eq_one.mp (Finset.mem_powersetCard.mp hT).2; ⟨Fin.rev j, Finset.mem_univ _, by simp [hj]⟩) fun j _ ↦ ?_
    rw [show ({Fin.rev j} : Finset (Fin a)) = ({j} : Finset (Fin a)).map Fin.revPerm.toEmbedding by simp, ← pieri_term_ext K a d (altOp K a d) hA S {j}]
    congr 2; funext i; by_cases h : i = j <;> [(subst h; simp); simp [h]]
  · simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, show e (Bext S) = altBasisVec K a d (revSubset a d S) by simp [e, altBasisAux, altBasisVec]]
    rw [hmul_sum _ _ _ _ (groupOpPoly_eq_sum_nonempty K a), LinearMap.sub_apply, Module.End.one_apply, map_sub]
    have hext : extMap a (jordanBlock K d) (Bext S) = ∑ T : Finset (Fin a), exteriorPower.ιMulti K a fun i ↦
        if i ∈ T then shift K d (Pi.basisFun K (Fin d) (Set.powersetCard.ofFinEmbEquiv.symm S i)) else Pi.basisFun K (Fin d) (Set.powersetCard.ofFinEmbEquiv.symm S i) := by
      rw [exteriorPower.basis_apply, exteriorPower.ιMulti_family, extMap, exteriorPower.map_apply_ιMulti,
        show (jordanBlock K d ∘ (Pi.basisFun K (Fin d) ∘ Set.powersetCard.ofFinEmbEquiv.symm S)) = (fun i ↦ shift K d _) + (fun i ↦ Pi.basisFun K (Fin d) _) from funext fun _ ↦ by simp [jordanBlock, add_comm],
        AlternatingMap.map_add_univ]
    rw [hext, map_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ (∅ : Finset (Fin a))),
      show exteriorPower.ιMulti K a (fun i ↦ if i ∈ (∅ : Finset (Fin a)) then _ else Pi.basisFun K (Fin d) (Set.powersetCard.ofFinEmbEquiv.symm S i)) = Bext S by rw [exteriorPower.basis_apply, exteriorPower.ιMulti_family]; simp [Function.comp_def], add_sub_cancel_left]
    refine Finset.sum_bij (fun T _ ↦ T.map Fin.revPerm.toEmbedding)
      (fun T hT ↦ Finset.mem_erase.mpr ⟨fun h ↦ (Finset.mem_erase.mp hT).1 (by simpa using h), Finset.mem_powerset.mpr (Finset.subset_univ _)⟩)
      (fun _ _ _ _ h ↦ Finset.ext fun i ↦ by simpa using Finset.ext_iff.mp h (Fin.rev i))
      (fun T' hT' ↦ ⟨T'.map Fin.revPerm.toEmbedding, Finset.mem_erase.mpr ⟨fun h ↦ (Finset.mem_erase.mp hT').1 (by simpa using h), Finset.mem_univ _⟩, Finset.ext fun i ↦ by simp only [Finset.mem_map, Equiv.coe_toEmbedding, Fin.revPerm_apply]; exact ⟨fun ⟨_, ⟨j, hj, rfl⟩, h⟩ ↦ by simpa [← h] using hj, fun hi ↦ ⟨Fin.rev i, ⟨i, hi, rfl⟩, Fin.rev_rev i⟩⟩⟩)
      fun T _ ↦ pieri_term_ext K a d (altOp K a d) hA S T
  · rw [hmul_sum S _ _ _ rfl]; exact Finset.sum_congr rfl fun T _ ↦ pieri_term_alt K (altOp K a d) hA S T

end TruncPolySetting

section NormalFormResults
variable {K : Type*} [Field K]

/-- Symmetry of `aeval (fun i ↦ X i * U i) f` when `U` is `S_a`-equivariant and `f` is symmetric. -/
lemma aeval_mul_equivariant_isSymmetric {a : ℕ} (U : Fin a → MvPolynomial (Fin a) K)
    (hUeq : ∀ (σ : Equiv.Perm (Fin a)) (i : Fin a), rename σ (U i) = U (σ i)) {f : MvPolynomial (Fin a) K} (hf : f.IsSymmetric) :
    (aeval (fun i ↦ MvPolynomial.X i * U i) f).IsSymmetric := fun σ ↦ by
  have hc := AlgHom.congr_fun (MvPolynomial.algHom_ext (f := (rename σ).comp (aeval fun i ↦ MvPolynomial.X i * U i)) (g := (aeval fun i ↦ MvPolynomial.X i * U i).comp (rename σ)) fun i ↦ by simp [hUeq σ i]) f
  simp only [AlgHom.comp_apply] at hc; rw [hc, hf σ]

/-- **Normal Form Lemma 1**: symmetric units and `S_a`-equivariant substitutions `y_i ↦ y_i · U_i`
preserve the full Jordan type of every symmetric `f` on `Alt_d`. -/
theorem normal_form_lemma1_unit_and_subst {a : ℕ} :
    (∀ {u f : MvPolynomial (Fin a) K} (hu : u.IsSymmetric) (hf : f.IsSymmetric), u.coeff 0 ≠ 0 → ∀ d : ℕ, SameJTOnAlt (hu.mul hf) hf d) ∧
    (∀ (U : Fin a → MvPolynomial (Fin a) K) (c : K) (_hc : c ≠ 0) (_hU0 : ∀ i, (U i).coeff 0 = c)
      (hUeq : ∀ (σ : Equiv.Perm (Fin a)) (i : Fin a), rename σ (U i) = U (σ i))
      {f : MvPolynomial (Fin a) K} (hf : f.IsSymmetric) (d : ℕ), SameJTOnAlt (aeval_mul_equivariant_isSymmetric U hUeq hf) hf d) := by
  refine ⟨fun {u f} hu hf hu0 d k ↦ ?_, fun U c hc hU0 hUeq {f} hf d k ↦ ?_⟩
  · let M := a * (d - 1) + 1; let c0 := u.coeff 0; let r := -(MvPolynomial.C c0⁻¹ * (u - MvPolynomial.C c0))
    have hr_ord : ordGe r 1 := ordGe_one_of_coeff0 (by simp [r, sub_eq_add_neg, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_neg, c0])
    have hr_sym : r.IsSymmetric := fun σ ↦ by simp [r, hu σ]
    let uInv := MvPolynomial.C c0⁻¹ * ∑ j ∈ Finset.range M, r ^ j
    have huInv_sym : uInv.IsSymmetric := fun σ ↦ by simp [uInv, map_sum, map_pow, hr_sym σ]
    have hprod : u * uInv = 1 - r ^ M := by
      rw [show u = MvPolynomial.C c0 * (1 - r) by simp [r, sub_neg_eq_add, mul_add, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hu0],
        show MvPolynomial.C c0 * (1 - r) * (MvPolynomial.C c0⁻¹ * ∑ j ∈ Finset.range M, r ^ j) = (MvPolynomial.C c0 * MvPolynomial.C c0⁻¹) * ((1 - r) * ∑ j ∈ Finset.range M, r ^ j) by ring,
        ← map_mul, mul_inv_cancel₀ hu0, map_one, one_mul, show (1 - r) * ∑ j ∈ Finset.range M, r ^ j = 1 - r ^ M by simpa [mul_comm] using geom_sum_mul_neg r M]
    have hinv : truncMk K (Fin a) d u * truncMk K (Fin a) d uInv = 1 := by rw [← map_mul, hprod, map_sub, map_one, truncMk_eq_zero_of_ordGe K (by simpa using ordGe_pow hr_ord M), sub_zero]
    let Uop := altMulOp K a d hu; let Uinv := altMulOp K a d huInv_sym; let Fop := altMulOp K a d hf
    have hUF : altMulOp K a d (hu.mul hf) = Uop * Fop := LinearMap.ext fun x ↦ Subtype.ext <| by change truncMk K (Fin a) d (u * f) * x.1 = _; rw [map_mul, mul_assoc]
    have hcomm : Commute Uop Fop := LinearMap.ext fun x ↦ Subtype.ext <| by change truncMk K (Fin a) d u * (truncMk K (Fin a) d f * x.1) = _; ring
    have hci : Commute Uop Uinv := LinearMap.ext fun x ↦ Subtype.ext <| by change truncMk K (Fin a) d u * (truncMk K (Fin a) d uInv * x.1) = _; ring
    have hUinv : Uop * Uinv = 1 := LinearMap.ext fun x ↦ Subtype.ext <| by change truncMk K (Fin a) d u * (truncMk K (Fin a) d uInv * x.1) = x.1; rw [← mul_assoc, hinv, one_mul]
    have hrank : ∀ j, rankSeq (1 + altMulOp K a d (hu.mul hf)) j = rankSeq (1 + altMulOp K a d hf) j := fun j ↦ by
      rw [rankSeq, rankSeq, add_sub_cancel_left, add_sub_cancel_left, hUF]; change finrank K (LinearMap.range ((Uop * Fop) ^ j)) = finrank K (LinearMap.range (Fop ^ j))
      rw [hcomm.mul_pow, Commute.pow_pow hcomm j j, LinearMap.range_comp_of_range_eq_top (Fop ^ j) (LinearMap.range_eq_top.mpr fun y ↦ ⟨(Uinv ^ j) y, by change (Uop ^ j * Uinv ^ j) y = y; rw [← hci.mul_pow, hUinv, one_pow]; rfl⟩)]
    simp only [blockCount, hrank]
  · let Φ0 := MvPolynomial.aeval fun i ↦ MvPolynomial.X i * U i
    let Φ := truncSubstEquiv (K := K) (d := d) U fun i ↦ by rw [hU0 i]; exact hc
    have hpt : ∀ (σ : Equiv.Perm (Fin a)) g, permTrunc K a d σ (truncMk K (Fin a) d g) = truncMk K (Fin a) d (MvPolynomial.rename σ g) := fun σ g ↦
      AlgHom.congr_fun (MvPolynomial.algHom_ext (f := (permTrunc K a d σ).toAlgHom.comp (truncMk K (Fin a) d)) (g := (truncMk K (Fin a) d).comp (MvPolynomial.rename σ)) fun i ↦ by simp [permTrunc, permTruncHom]) g
    have hΦ_perm : ∀ σ x, Φ (permTrunc K a d σ x) = permTrunc K a d σ (Φ x) := fun σ x ↦ by
      obtain ⟨g, rfl⟩ := truncMk_surjective K (Fin a) d x; rw [hpt, truncSubstEquiv_truncMk, truncSubstEquiv_truncMk, hpt]
      exact congrArg (truncMk K (Fin a) d) (AlgHom.congr_fun (MvPolynomial.algHom_ext (f := Φ0.comp (MvPolynomial.rename σ)) (g := (MvPolynomial.rename σ).comp Φ0) fun i ↦ by simp [Φ0, hUeq σ i]) g)
    have hΦ_alt : ∀ x, Φ (altOp K a d x) = altOp K a d (Φ x) := fun x ↦ by
      simp only [altOp, permAlgOp, LinearMap.sum_apply, LinearMap.smul_apply, AlgEquiv.toLinearMap_apply, map_sum, map_smul]; exact Finset.sum_congr rfl fun σ _ ↦ by rw [hΦ_perm]
    let Φlin : Module.End K (AltSpace K a d) := Φ.toLinearMap.restrict fun _ ⟨y, hy⟩ ↦ ⟨Φ y, by rw [← hΦ_alt, hy]⟩
    let Φalt : AltSpace K a d ≃ₗ[K] AltSpace K a d := LinearEquiv.ofBijective Φlin
      ⟨fun _ _ h ↦ Subtype.ext (Φ.injective (congrArg Subtype.val h)), fun ⟨_, ⟨y, rfl⟩⟩ ↦ let ⟨z, hz⟩ := Φ.surjective y; ⟨⟨altOp K a d z, ⟨z, rfl⟩⟩, Subtype.ext (by rw [← hz]; exact hΦ_alt z)⟩⟩
    exact (blockCount_conj _ _ Φalt (fun x ↦ Subtype.ext <| by change Φ (x.1 + truncMk K (Fin a) d f * x.1) = Φ x.1 + truncMk K (Fin a) d (Φ0 f) * Φ x.1; rw [map_add, map_mul, truncSubstEquiv_truncMk]) k).symm

/-- The ideal `J ⊂ Sym` generated by the power sums `p_k` (`k ≥ 1`). -/
@[expose] noncomputable def powerSumIdeal (K : Type*) [Field K] (a : ℕ) :
    Ideal (MvPolynomial.symmetricSubalgebra (Fin a) K) :=
  Ideal.span (Set.range fun k : ℕ ↦ (⟨MvPolynomial.psum (Fin a) K (k + 1), MvPolynomial.psum_isSymmetric (Fin a) K (k + 1)⟩ : MvPolynomial.symmetricSubalgebra (Fin a) K))

/-- The ideal `J_e ⊂ Sym` generated by the elementary symmetric polynomials `e_k` with `p ∤ k`. -/
@[expose] noncomputable def nonPrimeEsymmIdeal (K : Type*) [Field K] (p a : ℕ) :
    Ideal (MvPolynomial.symmetricSubalgebra (Fin a) K) :=
  Ideal.span {x : MvPolynomial.symmetricSubalgebra (Fin a) K | ∃ k : ℕ, 1 ≤ k ∧ ¬ p ∣ k ∧ x.1 = MvPolynomial.esymm (Fin a) K k}

/-- **Normal Form Lemma 2**: over any field `K` of characteristic `p`, `powerSumIdeal = nonPrimeEsymmIdeal`,
and `Sym ⧸ J ≃ₐ[K] K[e_{mp} : 1 ≤ mp ≤ a]`. -/
theorem normal_form_lemma2_powerSumIdeal (p : ℕ) [Fact p.Prime] [CharP K p] (a : ℕ) :
    powerSumIdeal K a = nonPrimeEsymmIdeal K p a ∧
    Nonempty ((MvPolynomial.symmetricSubalgebra (Fin a) K ⧸ powerSumIdeal K a) ≃ₐ[K] MvPolynomial {i : Fin a // p ∣ i.1 + 1} K) := by
  have hp : p.Prime := Fact.out; let π := primeEsymmProj (K := K) p a
  have hker : RingHom.ker π.toRingHom = nonPrimeEsymmIdeal K p a := ker_primeEsymmProj_eq p a
  have hsurj : Function.Surjective π := by
    let ι : MvPolynomial {i : Fin a // p ∣ i.1 + 1} K →ₐ[K] MvPolynomial.symmetricSubalgebra (Fin a) K :=
      MvPolynomial.aeval fun j ↦ ⟨MvPolynomial.esymm (Fin a) K (j.1.1 + 1), MvPolynomial.esymm_isSymmetric _ _ _⟩
    have hc : π.comp ι = AlgHom.id K _ := MvPolynomial.algHom_ext fun j ↦ by
      simp only [AlgHom.comp_apply, AlgHom.id_apply, ι, MvPolynomial.aeval_X, π, primeEsymmProj]
      change (MvPolynomial.aeval fun i : Fin a ↦ if h : p ∣ i.1 + 1 then (MvPolynomial.X ⟨i, h⟩ : MvPolynomial {i : Fin a // p ∣ i.1 + 1} K) else 0)
        ((MvPolynomial.esymmAlgEquiv (Fin a) K (Fintype.card_fin a)).symm ⟨MvPolynomial.esymm (Fin a) K (j.1 + 1), _⟩) = MvPolynomial.X j
      rw [MvPolynomial.esymmAlgEquiv_symm_apply, MvPolynomial.aeval_X]; simp [j.2]
    exact fun y ↦ ⟨ι y, AlgHom.congr_fun hc y⟩
  have hJe_le : nonPrimeEsymmIdeal K p a ≤ powerSumIdeal K a := Ideal.span_le.mpr <| by
    rintro x ⟨k, hk1, hndvd, hxk⟩
    have hks : ((k : ℕ) : MvPolynomial.symmetricSubalgebra (Fin a) K) * x ∈ powerSumIdeal K a := by
      rw [show ((k : ℕ) : MvPolynomial.symmetricSubalgebra (Fin a) K) * x = ((-1 : MvPolynomial.symmetricSubalgebra (Fin a) K) ^ (k + 1)) *
          ∑ ab ∈ Finset.antidiagonal k with ab.1 < k, ((-1 : MvPolynomial.symmetricSubalgebra (Fin a) K) ^ ab.1) *
            ⟨MvPolynomial.esymm (Fin a) K ab.1, MvPolynomial.esymm_isSymmetric _ _ _⟩ * ⟨MvPolynomial.psum (Fin a) K ab.2, MvPolynomial.psum_isSymmetric _ _ _⟩ from
        Subtype.ext <| by simpa [hxk, AddSubmonoidClass.coe_finsetSum] using MvPolynomial.mul_esymm_eq_sum (Fin a) K k]
      refine Ideal.mul_mem_left _ _ (Ideal.sum_mem _ fun ab hab ↦ Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨ab.2 - 1, Subtype.ext ?_⟩))
      have := Finset.mem_antidiagonal.mp (Finset.mem_filter.mp hab).1; have := (Finset.mem_filter.mp hab).2
      change MvPolynomial.psum (Fin a) K (ab.2 - 1 + 1) = MvPolynomial.psum (Fin a) K ab.2; rw [Nat.sub_add_cancel (by omega)]
    have hk_ne : (k : K) ≠ 0 := fun h0 ↦ hndvd ((CharP.cast_eq_zero_iff K p k).mp h0)
    rw [← show algebraMap K (MvPolynomial.symmetricSubalgebra (Fin a) K) (k : K)⁻¹ * (((k : ℕ) : MvPolynomial.symmetricSubalgebra (Fin a) K) * x) = x from
      Subtype.ext <| by change MvPolynomial.C (k : K)⁻¹ * (((k : ℕ) : MvPolynomial (Fin a) K) * x.1) = x.1; rw [← map_natCast MvPolynomial.C k, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hk_ne, map_one, one_mul]]
    exact Ideal.mul_mem_left _ _ hks
  have hpsum_mem : ∀ k, 1 ≤ k → (⟨MvPolynomial.psum (Fin a) K k, MvPolynomial.psum_isSymmetric (Fin a) K k⟩ : MvPolynomial.symmetricSubalgebra (Fin a) K) ∈ nonPrimeEsymmIdeal K p a := fun k ↦
    Nat.strongRecOn k fun k ih hk1 ↦ by
      rw [← hker, RingHom.mem_ker]; by_cases hpk : p ∣ k
      · obtain ⟨m, rfl⟩ := hpk; have hm1 : 1 ≤ m := Nat.pos_of_ne_zero fun h ↦ by simp [h] at hk1
        have hpow : (⟨MvPolynomial.psum (Fin a) K (p * m), MvPolynomial.psum_isSymmetric _ _ _⟩ : MvPolynomial.symmetricSubalgebra (Fin a) K) =
            (⟨MvPolynomial.psum (Fin a) K m, MvPolynomial.psum_isSymmetric _ _ _⟩ : MvPolynomial.symmetricSubalgebra (Fin a) K) ^ p := Subtype.ext <| by
          change MvPolynomial.psum (Fin a) K (p * m) = MvPolynomial.psum (Fin a) K m ^ p; rw [MvPolynomial.psum, MvPolynomial.psum]
          have hf := map_sum (frobenius (MvPolynomial (Fin a) K) p) (fun i : Fin a ↦ (MvPolynomial.X i : MvPolynomial (Fin a) K) ^ m) Finset.univ
          simp only [frobenius_def] at hf; rw [hf]; exact Finset.sum_congr rfl fun _ _ ↦ by rw [← pow_mul, mul_comm]
        rw [hpow, map_pow, show π ⟨MvPolynomial.psum (Fin a) K m, MvPolynomial.psum_isSymmetric _ _ _⟩ = 0 from (RingHom.mem_ker.mp (hker.symm ▸ ih m (lt_mul_of_one_lt_left hm1 hp.one_lt) hm1)), zero_pow hp.ne_zero]
      · rw [← RingHom.mem_ker, hker]; let eAlg := MvPolynomial.esymmAlgEquiv (Fin a) K (Fintype.card_fin a)
        let z : MvPolynomial.symmetricSubalgebra (Fin a) K := ⟨MvPolynomial.psum (Fin a) K k, MvPolynomial.psum_isSymmetric _ _ _⟩; let P := eAlg.symm z
        change z ∈ nonPrimeSpan K p a; rw [show z = eAlg P from (eAlg.apply_symm_apply z).symm, P.as_sum, map_sum]
        refine Ideal.sum_mem _ fun m hm ↦ ?_; have hw := esymmAlgEquiv_symm_support_weightedDeg z (isHomogeneous_psum_fin a k) m hm
        have hex : ∃ i ∈ m.support, ¬ p ∣ i.1 + 1 := by
          by_contra hall; push Not at hall
          exact hpk (hw ▸ Finset.dvd_sum fun i _ ↦ by by_cases h0 : m i = 0; · simp [h0]; · exact dvd_mul_of_dvd_left (hall i (Finsupp.mem_support_iff.mpr h0)) _)
        obtain ⟨i, hi_s, hi_nd⟩ := hex; exact esymmAlgEquiv_monomial_mem_nonPrimeSpan p a m (P.coeff m) hi_s hi_nd
  have hEq : powerSumIdeal K a = nonPrimeEsymmIdeal K p a := le_antisymm (Ideal.span_le.mpr <| by rintro _ ⟨k, rfl⟩; exact hpsum_mem (k + 1) (Nat.succ_pos k)) hJe_le
  exact ⟨hEq, ⟨(Ideal.quotientEquivAlgOfEq K (hker.trans hEq.symm).symm).trans (Ideal.quotientKerAlgEquivOfSurjective hsurj)⟩⟩

/-- **Normal Form Lemma 3**: order-by-order removal of terms in `J` (part 1) and `e_p · Sym` when `λ ≠ 0`, `N ≥ p + 1` (part 2). -/
theorem normal_form_lemma3_order_reduction (p : ℕ) [Fact p.Prime] [CharP K p] (a : ℕ)
    (lam : K) {f : MvPolynomial (Fin a) K} (hf : f.IsSymmetric) {N : ℕ} (hN : 2 ≤ N)
    (hord : HasOrderGe (f - (MvPolynomial.esymm (Fin a) K 1 + MvPolynomial.C lam * MvPolynomial.esymm (Fin a) K p)) N) :
    let f0 := MvPolynomial.esymm (Fin a) K 1 + MvPolynomial.C lam * MvPolynomial.esymm (Fin a) K p
    let rN := MvPolynomial.homogeneousComponent N (f - f0)
    ((∃ hsym : rN.IsSymmetric, (⟨rN, hsym⟩ : MvPolynomial.symmetricSubalgebra (Fin a) K) ∈ powerSumIdeal K a) →
      ∃ (f' : MvPolynomial (Fin a) K) (hf' : f'.IsSymmetric), HasOrderGe (f' - f0) (N + 1) ∧ ∀ d : ℕ, SameJTOnAlt hf' hf d) ∧
    ((lam ≠ 0 ∧ p + 1 ≤ N ∧ ∃ (τ : MvPolynomial (Fin a) K), τ.IsSymmetric ∧ τ.IsHomogeneous (N - p) ∧ rN = τ * MvPolynomial.esymm (Fin a) K p) →
      ∃ (f' : MvPolynomial (Fin a) K) (hf' : f'.IsSymmetric), HasOrderGe (f' - f0) (N + 1) ∧ ∀ d : ℕ, SameJTOnAlt hf' hf d) := by
  intro f0 rN; constructor
  · rintro ⟨_, hmem⟩; rw [powerSumIdeal, Finsupp.mem_span_range_iff_exists_finsupp] at hmem; obtain ⟨c, hc⟩ := hmem
    have hrN_val : rN = ∑ k ∈ c.support, (c k).1 * MvPolynomial.psum (Fin a) K (k + 1) := by
      simpa [Finsupp.sum, smul_eq_mul, AddSubmonoidClass.coe_finsetSum] using (congrArg Subtype.val hc).symm
    have hrN_hom : rN = ∑ k ∈ c.support with k + 1 ≤ N, MvPolynomial.homogeneousComponent (N - (k + 1)) (c k).1 * MvPolynomial.psum (Fin a) K (k + 1) := by
      rw [← MvPolynomial.homogeneousComponent_eq_self (MvPolynomial.homogeneousComponent_isHomogeneous N (f - f0)), hrN_val, map_sum, Finset.sum_filter]
      exact Finset.sum_congr rfl fun k _ ↦ homogeneousComponent_mul_of_hom (isHomogeneous_psum_fin a (k + 1))
    have hstep : ∀ (s : Finset ℕ), (∀ k ∈ s, k + 1 ≤ N) → ∃ (f' : MvPolynomial (Fin a) K) (hf' : f'.IsSymmetric),
        ordGe (f' - f0) N ∧ MvPolynomial.homogeneousComponent N (f' - f0) = rN - ∑ k ∈ s, MvPolynomial.homogeneousComponent (N - (k + 1)) (c k).1 * MvPolynomial.psum (Fin a) K (k + 1) ∧ ∀ d, SameJTOnAlt hf' hf d := fun s ↦ by
      classical; induction s using Finset.induction_on with
      | empty => intro _; exact ⟨f, hf, hord, by simp [rN], fun d ↦ SameJTOnAlt.refl hf d⟩
      | insert k t hkt ih =>
        intro hs; obtain ⟨f1, hf1, hord1, hcomp1, hJT1⟩ := ih fun j hj ↦ hs j (Finset.mem_insert_of_mem hj)
        obtain ⟨u, U, hu, hu0, hU0, hUeq, hord2, hcomp2⟩ := sub_psum_poly p a lam hf1 hN (Nat.succ_pos k) (hs k (Finset.mem_insert_self k t)) hord1
          (homogeneousComponent_isSymmetric _ (c k).2) (MvPolynomial.homogeneousComponent_isHomogeneous _ _)
        let hf2 : (u * MvPolynomial.aeval (fun i ↦ MvPolynomial.X i * U i) f1).IsSymmetric := hu.mul (aeval_mul_equivariant_isSymmetric U hUeq hf1)
        refine ⟨_, hf2, hord2, by rw [hcomp2, hcomp1, Finset.sum_insert hkt]; ring, fun d ↦ ?_⟩
        have h1 := (normal_form_lemma1_unit_and_subst (K := K)).1 hu (aeval_mul_equivariant_isSymmetric U hUeq hf1) (by rw [hu0]; exact one_ne_zero) d
        have h2 := (normal_form_lemma1_unit_and_subst (K := K)).2 U 1 one_ne_zero hU0 hUeq hf1 d
        exact (h1.trans h2).trans (hJT1 d)
    obtain ⟨f', hf', hord', hcomp', hJT'⟩ := hstep (c.support.filter fun k ↦ k + 1 ≤ N) fun _ hk ↦ (Finset.mem_filter.mp hk).2
    rw [← hrN_hom, sub_self] at hcomp'; exact ⟨f', hf', ordGe_succ_of_homogeneousComponent_eq_zero hord' hcomp', hJT'⟩
  · rintro ⟨hlam, hNp, τ, hτ_sym, hτ_hom, hrN_eq⟩
    obtain ⟨u, s, hu, hu0, hs, hs0, hord', hcomp'⟩ := sub_ep_poly p a hlam hf hNp hord hτ_sym hτ_hom
    have hUeq : ∀ (σ : Equiv.Perm (Fin a)) (_ : Fin a), MvPolynomial.rename σ s = s := fun σ _ ↦ hs σ
    let hf' := hu.mul (aeval_mul_equivariant_isSymmetric (fun _ ↦ s) hUeq hf)
    have h0 : MvPolynomial.homogeneousComponent N (u * MvPolynomial.aeval (fun i ↦ MvPolynomial.X i * s) f - f0) = 0 := by rw [hcomp']; change rN - τ * MvPolynomial.esymm (Fin a) K p = 0; rw [hrN_eq, sub_self]
    refine ⟨_, hf', ordGe_succ_of_homogeneousComponent_eq_zero hord' h0, fun d ↦ ?_⟩
    exact ((normal_form_lemma1_unit_and_subst (K := K)).1 hu (aeval_mul_equivariant_isSymmetric (fun _ ↦ s) hUeq hf) (by rw [hu0]; exact one_ne_zero) d).trans
      ((normal_form_lemma1_unit_and_subst (K := K)).2 (fun _ ↦ s) 1 one_ne_zero (fun _ ↦ hs0) hUeq hf d)

/-- `e_1 + C lam * e_p` is symmetric. -/
lemma e1_add_C_mul_ep_isSymmetric (a p : ℕ) (lam : K) :
    (MvPolynomial.esymm (Fin a) K 1 + MvPolynomial.C lam * MvPolynomial.esymm (Fin a) K p).IsSymmetric :=
  (esymm_isSymmetric (Fin a) K 1).add ((MvPolynomial.IsSymmetric.C lam).mul (esymm_isSymmetric (Fin a) K p))

/-- **Normal Form Theorem 4(a)**: for `a < p` and symmetric `f = e_1 + O(2)`, `f ~ e_1` on `Alt_d` for every `d`. -/
theorem normal_form_theorem4_a_lt_p (p : ℕ) [Fact p.Prime] [CharP K p] {a : ℕ} (hap : a < p)
    {f : MvPolynomial (Fin a) K} (hf : f.IsSymmetric) (hord : HasOrderGe (f - MvPolynomial.esymm (Fin a) K 1) 2) :
    ∀ d : ℕ, SameJTOnAlt hf (esymm_isSymmetric (Fin a) K 1) d := by
  have he1 : MvPolynomial.esymm (Fin a) K 1 + MvPolynomial.C (0 : K) * MvPolynomial.esymm (Fin a) K p = MvPolynomial.esymm (Fin a) K 1 := by simp
  have hstep : ∀ k : ℕ, ∃ (g : MvPolynomial (Fin a) K) (hg : g.IsSymmetric), HasOrderGe (g - MvPolynomial.esymm (Fin a) K 1) (k + 2) ∧ ∀ d, SameJTOnAlt hg hf d := fun k ↦ by
    induction k with
    | zero => exact ⟨f, hf, hord, fun d ↦ SameJTOnAlt.refl hf d⟩
    | succ k ih =>
      obtain ⟨g, hg, hgo, hgj⟩ := ih
      have hs : (g - (MvPolynomial.esymm (Fin a) K 1 + MvPolynomial.C (0 : K) * MvPolynomial.esymm (Fin a) K p)).IsSymmetric := by rw [he1]; exact hg.sub (esymm_isSymmetric (Fin a) K 1)
      have hrm : (⟨MvPolynomial.homogeneousComponent (k + 2) _, homogeneousComponent_isSymmetric (k + 2) hs⟩ : MvPolynomial.symmetricSubalgebra (Fin a) K) ∈ powerSumIdeal K a := by
        rw [(normal_form_lemma2_powerSumIdeal p a).1]; exact mem_nonPrimeSpan_of_a_lt_prime p hap (k + 2) (by omega) _ (MvPolynomial.homogeneousComponent_isHomogeneous _ _)
      obtain ⟨g', hg', hg'o, hg'j⟩ := (normal_form_lemma3_order_reduction p a 0 hg (by omega) (by rwa [he1])).1 ⟨_, hrm⟩
      rw [he1] at hg'o; exact ⟨g', hg', hg'o, fun d ↦ (hg'j d).trans (hgj d)⟩
  intro d; obtain ⟨g, hg, hgo, hgj⟩ := hstep (a * (d - 1))
  exact (hgj d).symm.trans (sameJTOnAlt_of_sub_hasOrderGe K hg (esymm_isSymmetric (Fin a) K 1) (ordGe_mono (by omega) hgo))

/-- **Normal Form Theorem 4(b)**: for `p ≤ a < 2p` and symmetric `f = e_1 + O(2)`:
1. `f ~ e_1 + λ e_p + O(p + 1)`,
2. when `λ ≠ 0`, `f ~ e_1 + λ e_p`, and
3. when `∃ c, c ^ (p - 1) = λ⁻¹`, `f ~ e_1 + e_p`. -/
theorem normal_form_theorem4_p_le_a_lt_2p (p : ℕ) [Fact p.Prime] [CharP K p] {a : ℕ} (hpa : p ≤ a) (ha2p : a < 2 * p)
    {f : MvPolynomial (Fin a) K} (hf : f.IsSymmetric) (hord : HasOrderGe (f - MvPolynomial.esymm (Fin a) K 1) 2) :
    ∃ (lam : K) (g : MvPolynomial (Fin a) K) (hg : g.IsSymmetric), HasOrderGe g (p + 1) ∧
      (∀ d : ℕ, SameJTOnAlt hf ((e1_add_C_mul_ep_isSymmetric a p lam).add hg) d) ∧
      (lam ≠ 0 → ∀ d : ℕ, SameJTOnAlt hf (e1_add_C_mul_ep_isSymmetric a p lam) d) ∧
      (lam ≠ 0 → (∃ c : K, c ^ (p - 1) = lam⁻¹) → ∀ d : ℕ, SameJTOnAlt hf ((esymm_isSymmetric (Fin a) K 1).add (esymm_isSymmetric (Fin a) K p)) d) := by
  have hp : p.Prime := Fact.out; have he1 : MvPolynomial.esymm (Fin a) K 1 + MvPolynomial.C (0 : K) * MvPolynomial.esymm (Fin a) K p = MvPolynomial.esymm (Fin a) K 1 := by simp
  have hlt_p : ∀ k, k + 2 ≤ p → ∃ (h : MvPolynomial (Fin a) K) (hh : h.IsSymmetric), HasOrderGe (h - MvPolynomial.esymm (Fin a) K 1) (k + 2) ∧ ∀ d, SameJTOnAlt hh hf d := fun k ↦ by
    induction k with
    | zero => intro _; exact ⟨f, hf, hord, fun d ↦ SameJTOnAlt.refl hf d⟩
    | succ k ih =>
      intro hk; obtain ⟨h, hh, hho, hhj⟩ := ih (by omega)
      have hs : (h - (MvPolynomial.esymm (Fin a) K 1 + MvPolynomial.C (0 : K) * MvPolynomial.esymm (Fin a) K p)).IsSymmetric := by rw [he1]; exact hh.sub (esymm_isSymmetric (Fin a) K 1)
      have hrm : (⟨MvPolynomial.homogeneousComponent (k + 2) _, homogeneousComponent_isSymmetric (k + 2) hs⟩ : MvPolynomial.symmetricSubalgebra (Fin a) K) ∈ powerSumIdeal K a := by
        rw [(normal_form_lemma2_powerSumIdeal p a).1]; exact mem_nonPrimeSpan_of_hom_lt_prime p a (k + 2) (by omega) (by omega) _ (MvPolynomial.homogeneousComponent_isHomogeneous _ _)
      obtain ⟨h', hh', hh'o, hh'j⟩ := (normal_form_lemma3_order_reduction p a 0 hh (by omega) (by rwa [he1])).1 ⟨_, hrm⟩
      rw [he1] at hh'o; exact ⟨h', hh', hh'o, fun d ↦ (hh'j d).trans (hhj d)⟩
  obtain ⟨h, hh, hho, hhj⟩ := hlt_p (p - 2) (by have := hp.two_le; omega)
  have hhop : ordGe (h - MvPolynomial.esymm (Fin a) K 1) p := by rwa [show p - 2 + 2 = p by have := hp.two_le; omega] at hho
  obtain ⟨lam, j, hj, hrp_eq, hj_mem⟩ := sym_deg_p_decomp_aux (K := K) p hpa ha2p (homogeneousComponent_isSymmetric p (hh.sub (esymm_isSymmetric _ K 1))) (MvPolynomial.homogeneousComponent_isHomogeneous p _)
  let f0 := MvPolynomial.esymm (Fin a) K 1 + MvPolynomial.C lam * MvPolynomial.esymm (Fin a) K p
  have hf0 : f0.IsSymmetric := e1_add_C_mul_ep_isSymmetric a p lam
  have hholam : HasOrderGe (h - f0) p := by
    rw [show h - f0 = (h - MvPolynomial.esymm (Fin a) K 1) - MvPolynomial.C lam * MvPolynomial.esymm (Fin a) K p by simp only [f0]; ring]
    exact ordGe_sub hhop (ordGe_of_hom ((isHomogeneous_esymm_fin a p).C_mul lam))
  have hrp_lam : MvPolynomial.homogeneousComponent p (h - f0) = j := by
    rw [show h - f0 = (h - MvPolynomial.esymm (Fin a) K 1) - MvPolynomial.C lam * MvPolynomial.esymm (Fin a) K p by simp only [f0]; ring,
      map_sub, hrp_eq, MvPolynomial.homogeneousComponent_eq_self ((isHomogeneous_esymm_fin a p).C_mul lam)]; ring
  have hrp_mem : (⟨MvPolynomial.homogeneousComponent p (h - f0), by rw [hrp_lam]; exact hj⟩ : MvPolynomial.symmetricSubalgebra (Fin a) K) ∈ powerSumIdeal K a := by
    rw [(normal_form_lemma2_powerSumIdeal p a).1]; exact (Subtype.ext hrp_lam : (⟨_, _⟩ : MvPolynomial.symmetricSubalgebra (Fin a) K) = ⟨j, hj⟩).symm ▸ hj_mem
  obtain ⟨h', hh', hh'o, hh'j⟩ := (normal_form_lemma3_order_reduction p a lam hh hp.two_le hholam).1 ⟨_, hrp_mem⟩
  let g := h' - f0; have hg : g.IsSymmetric := hh'.sub hf0
  have hrem : lam ≠ 0 → ∀ d, SameJTOnAlt hh' hf0 d := fun hlam d ↦ by
    have hloop : ∀ k : ℕ, ∃ (q : MvPolynomial (Fin a) K) (hq : q.IsSymmetric), HasOrderGe (q - f0) (p + 1 + k) ∧ ∀ d', SameJTOnAlt hq hh' d' := fun k ↦ by
      induction k with
      | zero => exact ⟨h', hh', hh'o, fun d' ↦ SameJTOnAlt.refl hh' d'⟩
      | succ k ih =>
        obtain ⟨q, hq, hqo, hqj⟩ := ih
        obtain ⟨j', τ, hj', hr_eq, _, hj'_m, hτ_s, hτ_h⟩ := sym_deg_gt_p_decomp_aux (K := K) p hpa ha2p (by omega) (homogeneousComponent_isSymmetric (p + 1 + k) (hq.sub hf0)) (MvPolynomial.homogeneousComponent_isHomogeneous _ _)
        obtain ⟨u, s, hu, hu0, hs, hs0, hq1o, hq1r⟩ := sub_ep_poly p a hlam hq (by omega) hqo hτ_s hτ_h
        have hUe : ∀ (σ : Equiv.Perm (Fin a)) (_ : Fin a), MvPolynomial.rename σ s = s := fun σ _ ↦ hs σ
        let q1 := u * MvPolynomial.aeval (fun i ↦ MvPolynomial.X i * s) q; let hq1 := hu.mul (aeval_mul_equivariant_isSymmetric (fun _ ↦ s) hUe hq)
        have hq1j : ∀ d', SameJTOnAlt hq1 hq d' := fun d' ↦ ((normal_form_lemma1_unit_and_subst (K := K)).1 hu _ (by rw [hu0]; exact one_ne_zero) d').trans ((normal_form_lemma1_unit_and_subst (K := K)).2 (fun _ ↦ s) 1 one_ne_zero (fun _ ↦ hs0) hUe hq d')
        have hq1_eq : MvPolynomial.homogeneousComponent (p + 1 + k) (q1 - f0) = j' := by rw [hq1r, hr_eq]; ring
        have hq1_mem : (⟨MvPolynomial.homogeneousComponent (p + 1 + k) (q1 - f0), by rw [hq1_eq]; exact hj'⟩ : MvPolynomial.symmetricSubalgebra (Fin a) K) ∈ powerSumIdeal K a := by
          rw [(normal_form_lemma2_powerSumIdeal p a).1]; exact (Subtype.ext hq1_eq : (⟨_, _⟩ : MvPolynomial.symmetricSubalgebra (Fin a) K) = ⟨j', hj'⟩).symm ▸ hj'_m
        obtain ⟨q2, hq2, hq2o, hq2j⟩ := (normal_form_lemma3_order_reduction p a lam hq1 (by have := hp.two_le; omega) hq1o).1 ⟨_, hq1_mem⟩
        exact ⟨q2, hq2, hq2o, fun d' ↦ (hq2j d').trans ((hq1j d').trans (hqj d'))⟩
    obtain ⟨q, hq, hqo, hqj⟩ := hloop (a * (d - 1))
    exact (hqj d).symm.trans (sameJTOnAlt_of_sub_hasOrderGe K hq hf0 (ordGe_mono (by omega) hqo))
  refine ⟨lam, g, hg, hh'o, fun d ↦ ?_, fun hlam d ↦ (hhj d).symm.trans ((hh'j d).symm.trans (hrem hlam d)), fun hlam ⟨c, hc⟩ d ↦ ?_⟩
  · have hjt : SameJTOnAlt hh' (hf0.add hg) d := fun m ↦ by congr 2; exact LinearMap.ext fun x ↦ Subtype.ext <| by change truncMk K (Fin a) d h' * x.1 = truncMk K (Fin a) d (f0 + g) * x.1; simp [g]
    exact (hhj d).symm.trans ((hh'j d).symm.trans hjt)
  · have hc0 : c ≠ 0 := fun h0 ↦ by subst h0; rw [zero_pow (by have := hp.two_le; omega)] at hc; exact inv_ne_zero hlam hc.symm
    have hUe : ∀ (σ : Equiv.Perm (Fin a)) (_ : Fin a), rename σ (MvPolynomial.C c : MvPolynomial (Fin a) K) = MvPolynomial.C c := fun _ _ ↦ by simp
    have hsub := (normal_form_lemma1_unit_and_subst (K := K)).2 (fun _ ↦ MvPolynomial.C c) c hc0 (fun _ ↦ by simp) hUe hf0 d
    have hunit := (normal_form_lemma1_unit_and_subst (K := K)).1 (u := MvPolynomial.C c⁻¹) (MvPolynomial.IsSymmetric.C c⁻¹) (aeval_mul_equivariant_isSymmetric _ hUe hf0) (by simp [hc0]) d
    have hsc : MvPolynomial.C c⁻¹ * aeval (fun i : Fin a ↦ MvPolynomial.X i * MvPolynomial.C c) f0 = MvPolynomial.esymm (Fin a) K 1 + MvPolynomial.esymm (Fin a) K p := by
      simp only [f0, map_add, map_mul, aeval_C, algebraMap_eq, aeval_X_mul_const_of_hom (MvPolynomial.C c) (isHomogeneous_esymm_fin a 1), aeval_X_mul_const_of_hom (MvPolynomial.C c) (isHomogeneous_esymm_fin a p), pow_one, mul_add]
      rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hc0, map_one, one_mul]; congr 1
      have hpow : c⁻¹ * (lam * c ^ p) = 1 := by rw [show p = (p - 1) + 1 by have := hp.two_le; omega, pow_succ, hc]; field_simp [hc0, hlam]
      rw [← map_pow, ← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul, mul_comm c⁻¹ lam, mul_assoc, mul_comm lam _, ← mul_assoc, show c⁻¹ * (lam * c ^ p) = 1 from hpow]; simp
    have hje : SameJTOnAlt ((MvPolynomial.IsSymmetric.C c⁻¹).mul (aeval_mul_equivariant_isSymmetric _ hUe hf0)) ((esymm_isSymmetric (Fin a) K 1).add (esymm_isSymmetric (Fin a) K p)) d := fun m ↦ by
      congr 2; exact LinearMap.ext fun x ↦ Subtype.ext <| by change truncMk K (Fin a) d _ * x.1 = truncMk K (Fin a) d _ * x.1; rw [hsc]
    exact ((hhj d).symm.trans ((hh'j d).symm.trans (hrem hlam d))).trans (hsub.symm.trans (hunit.symm.trans hje))

/-- **Normal Form Proposition 5**: for every prime `p` and `p ≤ a < 2p`, `H_m` reduces to `e_1 + e_p + O(p + 1)` (`λ = 1`). -/
theorem normal_form_proposition5_group_lambda_one (p : ℕ) [Fact p.Prime] [CharP K p] {a : ℕ} (hpa : p ≤ a) (ha2p : a < 2 * p) :
    ∃ (g : MvPolynomial (Fin a) K) (hg : g.IsSymmetric), HasOrderGe g (p + 1) ∧
      ∀ d : ℕ, SameJTOnAlt (groupOpPoly_isSymmetric K a) (((esymm_isSymmetric (Fin a) K 1).add (esymm_isSymmetric (Fin a) K p)).add hg) d := by
  have hp : p.Prime := Fact.out; have hp2 := hp.two_le
  have hwd : p ∣ (p - 1).factorial + 1 := by rw [← ZMod.natCast_eq_zero_iff]; push_cast; rw [ZMod.wilsons_lemma p, neg_add_cancel]
  have hwK : (((p - 1).factorial : ℕ) : K) = -1 := eq_neg_of_add_eq_zero_left <| by
    obtain ⟨w, hw⟩ := hwd; have h0 : (((p - 1).factorial + 1 : ℕ) : K) = 0 := by rw [hw, Nat.cast_mul, CharP.cast_eq_zero K p, zero_mul]; simpa using h0
  obtain ⟨hwQ, hQm⟩ := wilsonPoly_Q_identities (a := a) p
  obtain ⟨W1Z, j, hj_sym, hpW1Z, hW1K_eq, hj_hom, hj_mem⟩ := w1Z_exists_and_decomp (K := K) p hpa ha2p
  let W1K := MvPolynomial.map (Int.castRingHom K) W1Z
  have hW1K_hom : W1K.IsHomogeneous p := by change (MvPolynomial.map _ W1Z).IsHomogeneous p; rw [hW1K_eq]; exact (isHomogeneous_esymm_fin a p).add hj_hom
  let ΔZ : MvPolynomial (Fin a) ℤ := (∏ i : Fin a, wilsonPoly p (MvPolynomial.X i : MvPolynomial (Fin a) ℤ)) -
    MvPolynomial.C ((((p - 1).factorial : ℤ)) ^ (a - 1)) * wilsonPoly p (MvPolynomial.esymm (Fin a) ℤ 1) - MvPolynomial.C ((((p - 1).factorial : ℤ)) ^ a) * W1Z
  have hΔZ_ord : ordGe ΔZ (p + 1) := by
    have hW1Q : MvPolynomial.map (Int.castRingHom ℚ) W1Z = MvPolynomial.C ((p : ℚ)⁻¹) * (MvPolynomial.psum (Fin a) ℚ p - (MvPolynomial.esymm (Fin a) ℚ 1) ^ p) := by
      have h1 := congrArg (MvPolynomial.map (Int.castRingHom ℚ)) hpW1Z
      rw [map_mul, map_intCast, show MvPolynomial.map (Int.castRingHom ℚ) (MvPolynomial.psum (Fin a) ℤ p - (MvPolynomial.esymm (Fin a) ℤ 1) ^ p) = MvPolynomial.psum (Fin a) ℚ p - (MvPolynomial.esymm (Fin a) ℚ 1) ^ p by simp [MvPolynomial.psum, MvPolynomial.esymm, map_sub, map_pow, map_sum, map_prod]] at h1
      have hpne : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
      rw [← h1, show ((p : ℤ) : MvPolynomial (Fin a) ℚ) = MvPolynomial.C (p : ℚ) by rw [← map_intCast (MvPolynomial.C (σ := Fin a) (R := ℚ))]; simp, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hpne, map_one, one_mul]
    have hmapQ : MvPolynomial.map (Int.castRingHom ℚ) ΔZ = MvPolynomial.C ((((p - 1).factorial : ℚ)) ^ a) *
        ((∏ i : Fin a, (expTruncQ p (MvPolynomial.X i) + MvPolynomial.C ((p : ℚ)⁻¹) * MvPolynomial.X i ^ p)) -
         (expTruncQ p (MvPolynomial.esymm (Fin a) ℚ 1) + MvPolynomial.C ((p : ℚ)⁻¹) * (MvPolynomial.esymm (Fin a) ℚ 1) ^ p) -
         MvPolynomial.C ((p : ℚ)⁻¹) * (MvPolynomial.psum (Fin a) ℚ p - (MvPolynomial.esymm (Fin a) ℚ 1) ^ p)) := by
      have hwm : ∀ t, MvPolynomial.map (Int.castRingHom ℚ) (wilsonPoly p t) = wilsonPoly p (MvPolynomial.map (Int.castRingHom ℚ) t) := fun t ↦ by simp [wilsonPoly, map_add, map_sum, map_mul, map_pow]
      have hpa' : ((((p - 1).factorial : ℚ)) ^ (a - 1)) * ((p - 1).factorial : ℚ) = (((p - 1).factorial : ℚ)) ^ a := by conv_rhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ a), pow_succ]
      simp only [ΔZ, map_sub, map_mul, map_prod, MvPolynomial.map_C, hwm, MvPolynomial.map_X, show MvPolynomial.map (Int.castRingHom ℚ) (MvPolynomial.esymm (Fin a) ℤ 1) = MvPolynomial.esymm (Fin a) ℚ 1 by simp [MvPolynomial.esymm, map_sum, map_prod], hW1Q, hwQ, eq_intCast, Int.cast_pow, Int.cast_natCast]
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← map_pow, ← mul_assoc, ← map_mul, hpa']; ring
    have hQo : ordGe (MvPolynomial.map (Int.castRingHom ℚ) ΔZ) (p + 1) := hmapQ ▸ by simpa using ordGe_mul (M := 0) (fun _ _ ↦ Nat.zero_le _) hQm
    exact fun m hm ↦ hQo m (by rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_map]; exact Int.cast_ne_zero.mpr (MvPolynomial.mem_support_iff.mp hm))
  let Qbar (t : MvPolynomial (Fin a) K) := MvPolynomial.C (-1 : K) * wilsonPoly p t
  have hΔK_ord : ordGe ((∏ i : Fin a, Qbar (MvPolynomial.X i)) - Qbar (MvPolynomial.esymm (Fin a) K 1) - W1K) (p + 1) := by
    have hmK : ordGe (MvPolynomial.map (Int.castRingHom K) ΔZ) (p + 1) := fun m hm ↦ hΔZ_ord m (MvPolynomial.mem_support_iff.mpr fun h0 ↦ by rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_map, h0, map_zero] at hm; exact hm rfl)
    have hEq : MvPolynomial.C ((-1 : K) ^ a) * MvPolynomial.map (Int.castRingHom K) ΔZ = (∏ i : Fin a, Qbar (MvPolynomial.X i)) - Qbar (MvPolynomial.esymm (Fin a) K 1) - W1K := by
      have hwm : ∀ t, MvPolynomial.map (Int.castRingHom K) (wilsonPoly p t) = wilsonPoly p (MvPolynomial.map (Int.castRingHom K) t) := fun t ↦ by simp [wilsonPoly, map_add, map_sum, map_mul, map_pow]
      have hs1 : (-1 : K) ^ a * (-1 : K) ^ (a - 1) = -1 := by conv_lhs => rw [show a = (a - 1) + 1 from (Nat.sub_add_cancel (by omega : 1 ≤ a)).symm, pow_succ]; calc (-1 : K) ^ (a - 1) * (-1) * (-1 : K) ^ (a - 1) = ((-1 : K) * (-1)) ^ (a - 1) * (-1) := by rw [mul_pow]; ring _ = -1 := by simp
      have hs2 : (-1 : K) ^ a * (-1 : K) ^ a = 1 := by rw [← mul_pow]; simp
      simp only [ΔZ, map_sub, map_mul, map_prod, MvPolynomial.map_C, hwm, MvPolynomial.map_X, show MvPolynomial.map (Int.castRingHom K) (MvPolynomial.esymm (Fin a) ℤ 1) = MvPolynomial.esymm (Fin a) K 1 by simp [MvPolynomial.esymm, map_sum, map_prod], eq_intCast, Int.cast_pow, Int.cast_natCast, hwK, mul_sub]
      congr 1; · congr 1; · simp only [Qbar, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, map_pow]; · rw [← mul_assoc, ← map_mul, hs1]
      · rw [← mul_assoc, ← map_mul, hs2, map_one, one_mul]
    rw [← hEq]; simpa using ordGe_mul (M := 0) (fun _ _ ↦ Nat.zero_le _) hmK
  let w := ((p - 1).factorial + 1) / p
  let U0 (t : MvPolynomial (Fin a) K) := 1 + (∑ k ∈ Finset.range (p - 2), MvPolynomial.C (-(((p - 1).factorial / (k + 2).factorial : ℕ) : K)) * t ^ (k + 1)) + MvPolynomial.C (-(w : K)) * t ^ (p - 1)
  have hQf : ∀ t, Qbar t = 1 + t * U0 t := fun t ↦ by
    have hrg : ∑ k ∈ Finset.range p, (((p - 1).factorial / k.factorial : ℕ) : MvPolynomial (Fin a) K) * t ^ k =
        (((p - 1).factorial : ℕ) : MvPolynomial (Fin a) K) + (((p - 1).factorial : ℕ) : MvPolynomial (Fin a) K) * t + ∑ k ∈ Finset.range (p - 2), (((p - 1).factorial / (k + 2).factorial : ℕ) : MvPolynomial (Fin a) K) * t ^ (k + 2) := by
      rw [show Finset.range p = Finset.range (2 + (p - 2)) by congr 1; omega, Finset.sum_range_add, Finset.sum_range_succ, Finset.sum_range_one]
      simp only [Nat.factorial_zero, Nat.factorial_one, Nat.div_one, pow_zero, pow_one, mul_one]; congr 1; exact Finset.sum_congr rfl fun k _ ↦ by rw [add_comm 2 k]
    simp only [Qbar, wilsonPoly, hrg, U0, show (((p - 1).factorial : ℕ) : MvPolynomial (Fin a) K) = -1 by rw [← map_natCast (MvPolynomial.C (σ := Fin a) (R := K)), hwK, map_neg, map_one]]
    rw [mul_add, mul_add, mul_add, show MvPolynomial.C (-1 : K) * ∑ k ∈ Finset.range (p - 2), (((p - 1).factorial / (k + 2).factorial : ℕ) : MvPolynomial (Fin a) K) * t ^ (k + 2) = t * ∑ k ∈ Finset.range (p - 2), MvPolynomial.C (-(((p - 1).factorial / (k + 2).factorial : ℕ) : K)) * t ^ (k + 1) by
        rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by rw [← map_natCast (MvPolynomial.C (σ := Fin a) (R := K)), map_neg, map_neg, map_one, pow_succ']; ring,
      show MvPolynomial.C (-1 : K) * (((((p - 1).factorial + 1) / p : ℕ) : MvPolynomial (Fin a) K) * t ^ p) = t * (MvPolynomial.C (-(w : K)) * t ^ (p - 1)) by
        conv_lhs => rw [show p = (p - 1) + 1 from (Nat.sub_add_cancel hp.pos).symm, pow_succ']
        rw [← map_natCast (MvPolynomial.C (σ := Fin a) (R := K)), map_neg, map_neg, map_one]; change (-1) * (MvPolynomial.C (w : K) * (t * t ^ (p - 1))) = _; ring]
    simp only [map_neg, map_one]; ring
  have hU0c : ∀ t, ordGe t 1 → (U0 t).coeff 0 = 1 := fun t ht ↦ by
    have hsub : ordGe (U0 t - 1) 1 := by
      rw [show U0 t - 1 = (∑ k ∈ Finset.range (p - 2), MvPolynomial.C (-(((p - 1).factorial / (k + 2).factorial : ℕ) : K)) * t ^ (k + 1)) + MvPolynomial.C (-(w : K)) * t ^ (p - 1) by simp [U0]; ring]
      exact ordGe_add (ordGe_sum fun k _ ↦ ordGe_mono (by omega) (ordGe_mul (M := 0) (fun _ _ ↦ Nat.zero_le _) (ordGe_pow ht (k + 1)))) (ordGe_mono (by omega) (ordGe_mul (M := 0) (fun _ _ ↦ Nat.zero_le _) (ordGe_pow ht (p - 1))))
    have h0 : (U0 t - 1).coeff 0 = 0 := by by_contra hne; have := hsub 0 (MvPolynomial.mem_support_iff.mpr hne); simp at this
    simpa [sub_eq_add_neg, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_neg] using sub_eq_zero.mp (by simpa [sub_eq_add_neg, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_neg] using h0 : (U0 t).coeff 0 - (1 : MvPolynomial (Fin a) K).coeff 0 = 0)
  let U : Fin a → MvPolynomial (Fin a) K := fun i ↦ U0 (MvPolynomial.X i)
  have hUe : ∀ (σ : Equiv.Perm (Fin a)) i, rename σ (U i) = U (σ i) := fun σ i ↦ by simp [U, U0, map_sum, map_pow]
  let f1 := MvPolynomial.aeval (fun i ↦ MvPolynomial.X i * U i) (groupOpPoly K a); have hf1s := aeval_mul_equivariant_isSymmetric U hUe (groupOpPoly_isSymmetric K a)
  have hf1_eq : f1 = (∏ i : Fin a, Qbar (MvPolynomial.X i)) - 1 := by simp only [f1, groupOpPoly, map_sub, map_one, map_prod, map_add, MvPolynomial.aeval_X]; congr 1; exact Finset.prod_congr rfl fun i _ ↦ (hQf (MvPolynomial.X i)).symm
  let s1 := 1 - U0 (MvPolynomial.esymm (Fin a) K 1); have hs1s : s1.IsSymmetric := fun σ ↦ by simp [s1, U0, map_sum, map_pow, esymm_isSymmetric (Fin a) K 1 σ]
  have hs1o : ordGe s1 1 := ordGe_one_of_coeff0 (by simp [s1, sub_eq_add_neg, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_neg, hU0c _ (ordGe_of_hom (isHomogeneous_esymm_fin a 1))])
  let u1 := ∑ k ∈ Finset.range (p + 1), s1 ^ k; have hu1s : u1.IsSymmetric := fun σ ↦ by simp [u1, map_sum, map_pow, hs1s σ]
  have hu1c : u1.coeff 0 = 1 := by
    simp only [u1, MvPolynomial.coeff_sum]
    rw [Finset.sum_eq_single 0 (fun k _ hk0 ↦ by by_contra hne; have := (ordGe_pow hs1o k) 0 (MvPolynomial.mem_support_iff.mpr hne); simp at this; omega) (fun h ↦ absurd (Finset.mem_range.mpr (Nat.succ_pos p)) h)]; simp
  let f2 := u1 * f1; have hf2s := hu1s.mul hf1s
  have hf2o : ordGe (f2 - (MvPolynomial.esymm (Fin a) K 1 + W1K)) (p + 1) := by
    have huU : u1 * U0 (MvPolynomial.esymm (Fin a) K 1) = 1 - s1 ^ (p + 1) := by rw [show U0 (MvPolynomial.esymm (Fin a) K 1) = 1 - s1 from (sub_sub_cancel 1 _).symm]; exact geom_sum_mul_neg s1 (p + 1)
    have hsp : f2 - (MvPolynomial.esymm (Fin a) K 1 + W1K) = u1 * ((∏ i : Fin a, Qbar (MvPolynomial.X i)) - Qbar (MvPolynomial.esymm (Fin a) K 1) - W1K) + (u1 - 1) * W1K - s1 ^ (p + 1) * MvPolynomial.esymm (Fin a) K 1 := by
      have h1 : u1 * (MvPolynomial.esymm (Fin a) K 1 * U0 (MvPolynomial.esymm (Fin a) K 1)) = (1 - s1 ^ (p + 1)) * MvPolynomial.esymm (Fin a) K 1 := by rw [← huU]; ring
      change u1 * f1 - _ = _; rw [hf1_eq, hQf (MvPolynomial.esymm (Fin a) K 1)]; linear_combination h1
    rw [hsp]; exact ordGe_sub (ordGe_add (by simpa using ordGe_mul (M := 0) (fun _ _ ↦ Nat.zero_le _) hΔK_ord)
      (ordGe_mono (by omega) (ordGe_mul (ordGe_one_of_coeff0 (by simp [sub_eq_add_neg, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_neg, hu1c])) (ordGe_of_hom hW1K_hom))))
      (ordGe_mono (by omega) (ordGe_mul (by simpa using ordGe_pow hs1o (p + 1)) (ordGe_of_hom (isHomogeneous_esymm_fin a 1))))
  let f0 := MvPolynomial.esymm (Fin a) K 1 + MvPolynomial.C (1 : K) * MvPolynomial.esymm (Fin a) K p
  have hsp2 : f2 - f0 = (f2 - (MvPolynomial.esymm (Fin a) K 1 + W1K)) + j := by simp only [f0, map_one, one_mul]; rw [show W1K = MvPolynomial.esymm (Fin a) K p + j from hW1K_eq]; ring
  have hf2op : HasOrderGe (f2 - f0) p := hsp2 ▸ ordGe_add (ordGe_mono (by omega) hf2o) (ordGe_of_hom hj_hom)
  have hf2cp : MvPolynomial.homogeneousComponent p (f2 - f0) = j := by rw [hsp2, map_add, homogeneousComponent_eq_zero_of_ordGe_succ hf2o, zero_add, MvPolynomial.homogeneousComponent_eq_self hj_hom]
  have hf2m : (⟨MvPolynomial.homogeneousComponent p (f2 - f0), by rw [hf2cp]; exact hj_sym⟩ : MvPolynomial.symmetricSubalgebra (Fin a) K) ∈ powerSumIdeal K a := by
    rw [(normal_form_lemma2_powerSumIdeal p a).1]; exact (Subtype.ext hf2cp : (⟨_, _⟩ : MvPolynomial.symmetricSubalgebra (Fin a) K) = ⟨j, hj_sym⟩).symm ▸ hj_mem
  obtain ⟨f3, hf3s, hf3o, hJT3⟩ := (normal_form_lemma3_order_reduction p a 1 hf2s hp2 hf2op).1 ⟨_, hf2m⟩
  let g := f3 - (MvPolynomial.esymm (Fin a) K 1 + MvPolynomial.esymm (Fin a) K p)
  have hgs : g.IsSymmetric := hf3s.sub ((esymm_isSymmetric (Fin a) K 1).add (esymm_isSymmetric (Fin a) K p))
  refine ⟨g, hgs, by simpa [g, f0] using hf3o, fun d ↦ ?_⟩
  have hJT1 := (normal_form_lemma1_unit_and_subst (K := K)).2 U 1 one_ne_zero (fun i ↦ hU0c _ (ordGe_of_hom (MvPolynomial.isHomogeneous_X K i))) hUe (groupOpPoly_isSymmetric K a) d
  have hJT2 := (normal_form_lemma1_unit_and_subst (K := K)).1 hu1s hf1s (by rw [hu1c]; exact one_ne_zero) d
  have hJTeq : SameJTOnAlt hf3s (((esymm_isSymmetric (Fin a) K 1).add (esymm_isSymmetric (Fin a) K p)).add hgs) d := fun m ↦ by
    congr 2; exact LinearMap.ext fun x ↦ Subtype.ext <| by change truncMk K (Fin a) d f3 * x.1 = truncMk K (Fin a) d _ * x.1; simp [g]
  exact ((hJT3 d).trans (hJT2.trans hJT1)).symm.trans hJTeq

/-- **Normal Form Corollary 6 (`a < p`)**: for `a < p`, `extMap a (jordanBlock K d)` and
`1 + derivationExt a (shift K d)` have the exact same full Jordan type on `Λ^a(J_d)`. -/
theorem normal_form_corollary6_a_lt_p (p : ℕ) [Fact p.Prime] [CharP K p] {a : ℕ} (hap : a < p) (d c : ℕ) :
    blockCount (extMap a (jordanBlock K d)) c = blockCount (1 + derivationExt a (shift K d)) c := by
  obtain ⟨e, he1, hHm, _⟩ := lefschetz_sec1_pieri_dictionary K a d
  rw [blockCount_conj _ (1 + altMulOp K a d (groupOpPoly_isSymmetric K a)) e (fun z ↦ by rw [LinearMap.add_apply, Module.End.one_apply, ← hHm z, LinearMap.sub_apply, Module.End.one_apply, map_sub, add_sub_cancel]) c,
    blockCount_conj _ (1 + altMulOp K a d (esymm_isSymmetric (Fin a) K 1)) e (fun z ↦ by simp [he1]) c]
  exact normal_form_theorem4_a_lt_p p hap (groupOpPoly_isSymmetric K a) (ordGe_groupOpPoly_sub_e1 K a) d c

/-- **Normal Form Corollary 6 (`p ≤ a < 2p`)**: for every prime `p`, `p ≤ a < 2p`, and every `d`,
`extMap a (jordanBlock K d)` has the exact same full Jordan type on `Λ^a(J_d)` as `1 + (e_1 + e_p)` on `Alt_d`. -/
theorem normal_form_corollary6_group_eq_e1_add_ep (p : ℕ) [Fact p.Prime] [CharP K p] {a : ℕ} (hpa : p ≤ a) (ha2p : a < 2 * p) (d c : ℕ) :
    blockCount (extMap a (jordanBlock K d)) c = blockCount (1 + altMulOp K a d ((esymm_isSymmetric (Fin a) K 1).add (esymm_isSymmetric (Fin a) K p))) c := by
  obtain ⟨e, _, hHm, _⟩ := lefschetz_sec1_pieri_dictionary K a d
  rw [blockCount_conj _ (1 + altMulOp K a d (groupOpPoly_isSymmetric K a)) e (fun z ↦ by rw [LinearMap.add_apply, Module.End.one_apply, ← hHm z, LinearMap.sub_apply, Module.End.one_apply, map_sub, add_sub_cancel]) c]
  obtain ⟨g, hg, hgo, hjt⟩ := normal_form_proposition5_group_lambda_one (K := K) p hpa ha2p
  let f0 := MvPolynomial.esymm (Fin a) K 1 + MvPolynomial.C (1 : K) * MvPolynomial.esymm (Fin a) K p
  have hf0 : f0.IsSymmetric := e1_add_C_mul_ep_isSymmetric a p 1
  let f := (MvPolynomial.esymm (Fin a) K 1 + MvPolynomial.esymm (Fin a) K p) + g
  have hf : f.IsSymmetric := ((esymm_isSymmetric (Fin a) K 1).add (esymm_isSymmetric (Fin a) K p)).add hg
  have hloop : ∀ k : ℕ, ∃ (q : MvPolynomial (Fin a) K) (hq : q.IsSymmetric), HasOrderGe (q - f0) (p + 1 + k) ∧ ∀ d', SameJTOnAlt hq hf d' := fun k ↦ by
    induction k with
    | zero => exact ⟨f, hf, by simpa [f, f0] using hgo, fun d' ↦ SameJTOnAlt.refl hf d'⟩
    | succ k ih =>
      obtain ⟨q, hq, hqo, hqj⟩ := ih
      obtain ⟨j', τ, hj', hr_eq, _, hj'_m, hτ_s, hτ_h⟩ := sym_deg_gt_p_decomp_aux (K := K) p hpa ha2p (by omega) (homogeneousComponent_isSymmetric (p + 1 + k) (hq.sub hf0)) (MvPolynomial.homogeneousComponent_isHomogeneous _ _)
      obtain ⟨u, s, hu, hu0, hs, hs0, hq1o, hq1r⟩ := sub_ep_poly p a (one_ne_zero (α := K)) hq (by omega) hqo hτ_s hτ_h
      have hUe : ∀ (σ : Equiv.Perm (Fin a)) (_ : Fin a), MvPolynomial.rename σ s = s := fun σ _ ↦ hs σ
      let q1 := u * MvPolynomial.aeval (fun i ↦ MvPolynomial.X i * s) q; let hq1 := hu.mul (aeval_mul_equivariant_isSymmetric (fun _ ↦ s) hUe hq)
      have hq1j : ∀ d', SameJTOnAlt hq1 hq d' := fun d' ↦ ((normal_form_lemma1_unit_and_subst (K := K)).1 hu _ (by rw [hu0]; exact one_ne_zero) d').trans ((normal_form_lemma1_unit_and_subst (K := K)).2 (fun _ ↦ s) 1 one_ne_zero (fun _ ↦ hs0) hUe hq d')
      have hq1_eq : MvPolynomial.homogeneousComponent (p + 1 + k) (q1 - f0) = j' := by rw [hq1r, hr_eq]; ring
      have hq1_mem : (⟨MvPolynomial.homogeneousComponent (p + 1 + k) (q1 - f0), by rw [hq1_eq]; exact hj'⟩ : MvPolynomial.symmetricSubalgebra (Fin a) K) ∈ powerSumIdeal K a := by
        rw [(normal_form_lemma2_powerSumIdeal p a).1]; exact (Subtype.ext hq1_eq : (⟨_, _⟩ : MvPolynomial.symmetricSubalgebra (Fin a) K) = ⟨j', hj'⟩).symm ▸ hj'_m
      obtain ⟨q2, hq2, hq2o, hq2j⟩ := (normal_form_lemma3_order_reduction p a 1 hq1 (by have := (Fact.out : p.Prime).two_le; omega) hq1o).1 ⟨_, hq1_mem⟩
      exact ⟨q2, hq2, hq2o, fun d' ↦ (hq2j d').trans ((hq1j d').trans (hqj d'))⟩
  obtain ⟨q, hq, hqo, hqj⟩ := hloop (a * (d - 1))
  have h1eq : altMulOp K a d hf0 = altMulOp K a d ((esymm_isSymmetric (Fin a) K 1).add (esymm_isSymmetric (Fin a) K p)) :=
    LinearMap.ext fun x ↦ Subtype.ext <| by change truncMk K (Fin a) d f0 * x.1 = truncMk K (Fin a) d _ * x.1; simp [f0]
  rw [hjt d c, (hqj d c).symm, sameJTOnAlt_of_sub_hasOrderGe K hq hf0 (ordGe_mono (by omega) hqo) c, h1eq]

end NormalFormResults

section LefschetzSection3And5
variable {K : Type*} [Field K]

/-- **Lefschetz §3 Theorem (McNinch's theorem for every `K[S_a]`-idempotent / Schur functor)**:
for any idempotent `e = permAlgOp K a d c` (`e ∘ e = e`) in `K[S_a]`, multiplication by `H_m`
and multiplication by `e_1` restricted to `LinearMap.range e` have the exact same full Jordan type. -/
theorem lefschetz_sec3_mcninch_schur (a d : ℕ) (c : Equiv.Perm (Fin a) → K)
    (hidem : permAlgOp K a d c ∘ₗ permAlgOp K a d c = permAlgOp K a d c) :
    have hHm_inv : ∀ x ∈ LinearMap.range (permAlgOp K a d c), truncMk K (Fin a) d (groupOpPoly K a) * x ∈ LinearMap.range (permAlgOp K a d c) :=
      mulLeft_truncMk_mem_range_permAlgOp (groupOpPoly_isSymmetric K a) c
    have hHa_inv : ∀ x ∈ LinearMap.range (permAlgOp K a d c), truncMk K (Fin a) d (MvPolynomial.esymm (Fin a) K 1) * x ∈ LinearMap.range (permAlgOp K a d c) :=
      mulLeft_truncMk_mem_range_permAlgOp (MvPolynomial.esymm_isSymmetric (Fin a) K 1) c
    ∀ k : ℕ,
      blockCount (1 + (LinearMap.mulLeft K (truncMk K (Fin a) d (groupOpPoly K a))).restrict hHm_inv) k =
      blockCount (1 + (LinearMap.mulLeft K (truncMk K (Fin a) d (MvPolynomial.esymm (Fin a) K 1))).restrict hHa_inv) k := by
  classical; dsimp only
  have hpt : ∀ (σ : Equiv.Perm (Fin a)) g, permTrunc K a d σ (truncMk K (Fin a) d g) = truncMk K (Fin a) d (MvPolynomial.rename σ g) := fun σ g ↦
    AlgHom.congr_fun (MvPolynomial.algHom_ext (f := (permTrunc K a d σ).toAlgHom.comp (truncMk K (Fin a) d)) (g := (truncMk K (Fin a) d).comp (MvPolynomial.rename σ)) fun i ↦ by simp [permTrunc, permTruncHom]) g
  have hPA : ∀ (c' : Equiv.Perm (Fin a) → K) g, permAlgOp K a d c' (truncMk K (Fin a) d g) = ∑ σ : Equiv.Perm (Fin a), c' σ • truncMk K (Fin a) d (MvPolynomial.rename σ g) := fun c' g ↦ by
    simp only [permAlgOp, LinearMap.sum_apply, LinearMap.smul_apply, AlgEquiv.toLinearMap_apply, hpt]
  let E := permAlgOp K a d c; let cComp : Equiv.Perm (Fin a) → K := fun σ ↦ (if σ = 1 then (1 : K) else 0) - c σ
  have hEcomp : permAlgOp K a d cComp = 1 - E := LinearMap.ext fun x ↦ by
    obtain ⟨g, rfl⟩ := truncMk_surjective K (Fin a) d x
    simp only [permAlgOp, cComp, E, LinearMap.sum_apply, LinearMap.smul_apply, AlgEquiv.toLinearMap_apply, sub_smul, Finset.sum_sub_distrib, LinearMap.sub_apply, Module.End.one_apply]
    congr 1; rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin a)) (fun _ _ hne ↦ by simp [hne]) (fun h ↦ absurd (Finset.mem_univ _) h)]; simp [hpt]
  have hcompl : IsCompl (LinearMap.range E) (LinearMap.ker E) := isCompl_iff.mpr
    ⟨disjoint_iff.mpr (eq_bot_iff.mpr fun _ ⟨⟨y, hy⟩, hker⟩ ↦ Submodule.mem_bot.mpr (by rw [SetLike.mem_coe, LinearMap.mem_ker, ← hy] at hker; have hid := LinearMap.congr_fun hidem y; simpa [E, LinearMap.comp_apply, hker] using hid.symm)),
     codisjoint_iff.mpr (eq_top_iff.mpr fun x _ ↦ by rw [show x = E x + (x - E x) by abel]; exact Submodule.add_mem_sup ⟨x, rfl⟩ (by rw [LinearMap.mem_ker, map_sub]; have hid := LinearMap.congr_fun hidem x; simp [LinearMap.comp_apply] at hid; rw [hid, sub_self]))⟩
  have hsplit : ∀ (f : MvPolynomial (Fin a) K) (hf : f.IsSymmetric) (j : ℕ),
      let H := LinearMap.mulLeft K (truncMk K (Fin a) d f)
      finrank K (LinearMap.range ((H.restrict (mulLeft_truncMk_mem_range_permAlgOp hf c)) ^ j)) = finrank K (LinearMap.range ((H ^ j).comp E)) ∧
      finrank K (LinearMap.range ((H ^ j).comp E)) + finrank K (LinearMap.range ((H ^ j).comp (permAlgOp K a d cComp))) = finrank K (LinearMap.range (H ^ j)) := fun f hf j ↦ by
    dsimp only; let H := LinearMap.mulLeft K (truncMk K (Fin a) d f)
    have hcomm1 : ∀ x, H (E x) = E (H x) := fun x ↦ by
      simp only [H, E, permAlgOp, LinearMap.mulLeft_apply, LinearMap.sum_apply, LinearMap.smul_apply, AlgEquiv.toLinearMap_apply, Finset.mul_sum, mul_smul_comm]
      exact Finset.sum_congr rfl fun σ _ ↦ by rw [map_mul, hpt, hf σ]
    have hcomm : ∀ n x, (H ^ n) (E x) = E ((H ^ n) x) := fun n ↦ by induction n with | zero => intro _; rfl | succ n ih => intro x; simp [pow_succ', Module.End.mul_apply, ih, hcomm1]
    have hsub : ∀ x : LinearMap.range E, (((H.restrict (mulLeft_truncMk_mem_range_permAlgOp hf c)) ^ j) x).1 = (H ^ j) x.1 := fun x ↦ by
      induction j with | zero => rfl | succ n ih => rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply]; change H (((H.restrict _) ^ n) x).1 = _; rw [ih]
    have hrest : finrank K (LinearMap.range ((H.restrict (mulLeft_truncMk_mem_range_permAlgOp hf c)) ^ j)) = finrank K (LinearMap.range ((H ^ j).comp E)) := by
      have hm : Submodule.map (LinearMap.range E).subtype (LinearMap.range ((H.restrict (mulLeft_truncMk_mem_range_permAlgOp hf c)) ^ j)) = LinearMap.range ((H ^ j).comp E) :=
        Submodule.ext fun y ↦ ⟨fun ⟨_, ⟨⟨_, ⟨z, rfl⟩⟩, rfl⟩, rfl⟩ ↦ ⟨z, (hsub ⟨E z, ⟨z, rfl⟩⟩).symm⟩, fun ⟨z, rfl⟩ ↦ ⟨_, ⟨⟨E z, ⟨z, rfl⟩⟩, rfl⟩, hsub ⟨E z, ⟨z, rfl⟩⟩⟩⟩
      rw [← hm]; exact (Submodule.equivMapOfInjective (LinearMap.range E).subtype Subtype.val_injective _).finrank_eq
    refine ⟨hrest, ?_⟩
    have hHr : ∀ x ∈ LinearMap.range E, (H ^ j) x ∈ LinearMap.range E := fun _ ⟨z, hz⟩ ↦ ⟨(H ^ j) z, by rw [← hz, hcomm]⟩
    have hHk : ∀ x ∈ LinearMap.ker E, (H ^ j) x ∈ LinearMap.ker E := fun x hx ↦ by rw [LinearMap.mem_ker] at hx ⊢; rw [← hcomm, hx, map_zero]
    have hrng : LinearMap.range ((H ^ j).comp E) = Submodule.map (LinearMap.range E).subtype (LinearMap.range ((H ^ j).restrict hHr)) :=
      Submodule.ext fun y ↦ ⟨fun ⟨z, rfl⟩ ↦ ⟨_, ⟨⟨E z, ⟨z, rfl⟩⟩, rfl⟩, rfl⟩, fun ⟨_, ⟨⟨_, ⟨z, rfl⟩⟩, rfl⟩, rfl⟩ ↦ ⟨z, rfl⟩⟩
    have hker : LinearMap.range ((H ^ j).comp (permAlgOp K a d cComp)) = Submodule.map (LinearMap.ker E).subtype (LinearMap.range ((H ^ j).restrict hHk)) := by
      rw [hEcomp]; refine Submodule.ext fun y ↦ ⟨fun ⟨z, rfl⟩ ↦ ?_, fun ⟨_, ⟨⟨z, hz⟩, rfl⟩, rfl⟩ ↦ ⟨z, by rw [LinearMap.mem_ker] at hz; simp [hz]⟩⟩
      have hm : (1 - E) z ∈ LinearMap.ker E := by rw [LinearMap.mem_ker, LinearMap.sub_apply, Module.End.one_apply, map_sub]; have hid := LinearMap.congr_fun hidem z; simp [LinearMap.comp_apply] at hid; rw [hid, sub_self]
      exact ⟨_, ⟨⟨(1 - E) z, hm⟩, rfl⟩, rfl⟩
    let eP := Submodule.prodEquivOfIsCompl (LinearMap.range E) (LinearMap.ker E) hcompl
    have hmAll : Submodule.map eP.toLinearMap (LinearMap.range (LinearMap.prodMap ((H ^ j).restrict hHr) ((H ^ j).restrict hHk))) = LinearMap.range (H ^ j) :=
      Submodule.ext fun y ↦ ⟨fun ⟨_, ⟨p, rfl⟩, rfl⟩ ↦ ⟨eP p, by change (H ^ j) p.1.1 + (H ^ j) p.2.1 = (H ^ j) (p.1.1 + p.2.1); rw [map_add]⟩,
        fun ⟨z, rfl⟩ ↦ ⟨_, ⟨eP.symm z, rfl⟩, by have h := eP.apply_symm_apply z; change (H ^ j) (eP.symm z).1.1 + (H ^ j) (eP.symm z).2.1 = (H ^ j) z; rw [← map_add]; exact congrArg (H ^ j) h⟩⟩
    have htot : finrank K (LinearMap.range ((H ^ j).restrict hHr)) + finrank K (LinearMap.range ((H ^ j).restrict hHk)) = finrank K (LinearMap.range (H ^ j)) := by
      let eS : ((LinearMap.range ((H ^ j).restrict hHr)).prod (LinearMap.range ((H ^ j).restrict hHk))) ≃ₗ[K] (LinearMap.range ((H ^ j).restrict hHr) × LinearMap.range ((H ^ j).restrict hHk)) :=
        { toFun := fun x ↦ (⟨x.1.1, x.2.1⟩, ⟨x.1.2, x.2.2⟩), invFun := fun p ↦ ⟨(p.1.1, p.2.1), p.1.2, p.2.2⟩, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
      rw [← hmAll, ← (Submodule.equivMapOfInjective eP.toLinearMap eP.injective _).finrank_eq, LinearMap.range_prodMap, eS.finrank_eq, Module.finrank_prod]
    rw [hrng, hker, ← (Submodule.equivMapOfInjective (LinearMap.range E).subtype Subtype.val_injective _).finrank_eq,
      ← (Submodule.equivMapOfInjective (LinearMap.ker E).subtype Subtype.val_injective _).finrank_eq, htot]
  have htot_eq : ∀ j, finrank K (LinearMap.range ((LinearMap.mulLeft K (truncMk K (Fin a) d (groupOpPoly K a))) ^ j)) =
      finrank K (LinearMap.range ((LinearMap.mulLeft K (truncMk K (Fin a) d (MvPolynomial.esymm (Fin a) K 1))) ^ j)) := fun j ↦ by
    let Utele : Fin a → MvPolynomial (Fin a) K := fun r ↦ ∏ l ∈ Finset.univ.filter (· < r), (1 + MvPolynomial.X l)
    let Φt := truncSubstEquiv (K := K) (d := d) Utele fun r ↦ by have hcc : MvPolynomial.constantCoeff (Utele r) = 1 := by simp [Utele, map_prod, map_add]; rw [MvPolynomial.constantCoeff_eq] at hcc; rw [hcc]; exact one_ne_zero
    have hΦe1 : Φt (truncMk K (Fin a) d (MvPolynomial.esymm (Fin a) K 1)) = truncMk K (Fin a) d (groupOpPoly K a) := by
      rw [truncSubstEquiv_truncMk]; congr 1
      rw [show MvPolynomial.esymm (Fin a) K 1 = ∑ r : Fin a, MvPolynomial.X r by rw [MvPolynomial.esymm, Finset.powersetCard_one, Finset.sum_map]; simp, map_sum]
      simpa [MvPolynomial.aeval_X, Utele, groupOpPoly] using telescoping_prod_sub_one a (fun r : Fin a ↦ (MvPolynomial.X r : MvPolynomial (Fin a) K))
    have hpm : ∀ (u y : TruncPoly K (Fin a) d), ((LinearMap.mulLeft K u) ^ j) y = u ^ j * y := fun u y ↦ by induction j with | zero => simp | succ n ih => rw [pow_succ', Module.End.mul_apply, ih, LinearMap.mulLeft_apply, pow_succ', mul_assoc]
    have hmp : Submodule.map Φt.toLinearMap (LinearMap.range ((LinearMap.mulLeft K (truncMk K (Fin a) d (MvPolynomial.esymm (Fin a) K 1))) ^ j)) = LinearMap.range ((LinearMap.mulLeft K (truncMk K (Fin a) d (groupOpPoly K a))) ^ j) :=
      Submodule.ext fun y ↦ ⟨fun ⟨_, ⟨x, rfl⟩, rfl⟩ ↦ ⟨Φt x, by rw [AlgEquiv.toLinearMap_apply, hpm, hpm, map_mul, map_pow, hΦe1]⟩,
        fun ⟨x, rfl⟩ ↦ ⟨_, ⟨Φt.symm x, rfl⟩, by rw [AlgEquiv.toLinearMap_apply, hpm, hpm, map_mul, map_pow, hΦe1, Φt.apply_symm_apply]⟩⟩
    rw [← hmp]; exact (Submodule.equivMapOfInjective Φt.toLinearMap Φt.injective _).finrank_eq
  have hrank : ∀ j, rankSeq (1 + (LinearMap.mulLeft K (truncMk K (Fin a) d (groupOpPoly K a))).restrict (mulLeft_truncMk_mem_range_permAlgOp (groupOpPoly_isSymmetric K a) c)) j =
      rankSeq (1 + (LinearMap.mulLeft K (truncMk K (Fin a) d (MvPolynomial.esymm (Fin a) K 1))).restrict (mulLeft_truncMk_mem_range_permAlgOp (esymm_isSymmetric (Fin a) K 1) c)) j := fun j ↦ by
    rw [rankSeq, rankSeq, add_sub_cancel_left, add_sub_cancel_left]
    obtain ⟨hm1, hms⟩ := hsplit (groupOpPoly K a) (groupOpPoly_isSymmetric K a) j
    obtain ⟨ha1, has⟩ := hsplit (MvPolynomial.esymm (Fin a) K 1) (esymm_isSymmetric (Fin a) K 1) j
    have h1 := finrank_range_e1_pow_comp_permSum_le a d c j E (hPA c)
    have h2 := finrank_range_e1_pow_comp_permSum_le a d cComp j (permAlgOp K a d cComp) (hPA cComp)
    have ht := htot_eq j; rw [hm1, ha1]; dsimp only [groupOpPoly] at *; omega
  intro k; simp only [blockCount, hrank]

/-- **Lefschetz §3 Corollary 2 (Additivity of `Λ^p_m - Λ^p_a` in full Jordan type)**:
for any unipotent operators `f₁, f₂` on finite-dimensional spaces `M₁, M₂` in char `p`,
`(blockCount (Λ^p_m(f₁ ⊕ f₂)) c : ℤ) - blockCount (Λ^p_a(f₁ ⊕ f₂)) c` splits additively. -/
theorem lefschetz_sec3_cor2_lambda_p_diff_additive {M₁ M₂ : Type*}
    [AddCommGroup M₁] [Module K M₁] [FiniteDimensional K M₁] [AddCommGroup M₂] [Module K M₂] [FiniteDimensional K M₂]
    (p : ℕ) [Fact p.Prime] [CharP K p] {f₁ : Module.End K M₁} {f₂ : Module.End K M₂} (hf₁ : IsUnipotent f₁) (hf₂ : IsUnipotent f₂) (c : ℕ) :
    ((blockCount (extMap p (LinearMap.prodMap f₁ f₂)) c : ℤ) - (blockCount (1 + derivationExt p (LinearMap.prodMap (f₁ - 1) (f₂ - 1))) c : ℤ)) =
    ((blockCount (extMap p f₁) c : ℤ) - (blockCount (1 + derivationExt p (f₁ - 1)) c : ℤ)) +
    ((blockCount (extMap p f₂) c : ℤ) - (blockCount (1 + derivationExt p (f₂ - 1)) c : ℤ)) := by
  have hp : p.Prime := Fact.out
  have hpi_eq : ∀ (k : ℕ) (d : Fin k → ℕ) (r : ℕ), r < p → ∀ m, blockCount (extMap r (LinearMap.piMap fun i : Fin k ↦ jordanBlock K (d i))) m = blockCount (1 + derivationExt r (LinearMap.piMap fun i : Fin k ↦ shift K (d i))) m := fun k ↦ by
    induction k with
    | zero =>
      intro d r _ m; cases r with
      | zero => rw [extMap_zero, derivationExt_zero_eq_zero, add_zero]
      | succ r' =>
        haveI : Subsingleton (⋀[K]^(r' + 1) (∀ i : Fin 0, Fin (d i) → K)) := Module.finrank_zero_iff.mp (by rw [exteriorPower.finrank_eq, Module.finrank_pi_fintype]; simp [Nat.choose_zero_succ])
        rw [blockCount_of_subsingleton, blockCount_of_subsingleton]
    | succ k ih =>
      intro d r hr m
      let eS : (∀ i : Fin (k + 1), Fin (d i) → K) ≃ₗ[K] ((Fin (d 0) → K) × (∀ i : Fin k, Fin (d i.succ) → K)) :=
        { toFun := fun v ↦ (v 0, fun i ↦ v i.succ), invFun := fun q ↦ Fin.cons q.1 q.2, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
          left_inv := fun v ↦ funext fun i ↦ Fin.cases (by simp) (fun _ ↦ by simp) i, right_inv := fun q ↦ Prod.ext (by simp) (by simp) }
      rw [blockCount_extMap_conj eS (fun _ ↦ rfl) r m, blockCount_one_add_derivationExt_congr r eS (fun _ ↦ rfl) m, blockCount_extMap_prodMap _ _ r m, blockCount_one_add_derivationExt_prodMap r _ _ m]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hU1 : IsUnipotent (1 + derivationExt i.1 (shift K (d 0))) := by simpa [IsUnipotent] using isNilpotent_derivationExt i.1 (isNilpotent_shift K (d 0))
      have hU2 : IsUnipotent (1 + derivationExt (r - i.1) (LinearMap.piMap fun j : Fin k ↦ shift K (d j.succ))) := by
        simpa [IsUnipotent] using isNilpotent_derivationExt (r - i.1) (show IsNilpotent (LinearMap.piMap fun j : Fin k ↦ shift K (d j.succ)) from by
          simpa [IsUnipotent, show (LinearMap.piMap fun j : Fin k ↦ jordanBlock K (d j.succ)) - 1 = LinearMap.piMap fun j : Fin k ↦ shift K (d j.succ) from LinearMap.ext fun _ ↦ funext fun _ ↦ by simp [jordanBlock]] using isUnipotent_piMap fun j : Fin k ↦ isUnipotent_jordanBlock K (d j.succ))
      rw [blockCount_tensor_congr (isUnipotent_extMap (isUnipotent_jordanBlock K (d 0)) i.1) hU1 (isUnipotent_extMap (isUnipotent_piMap fun j ↦ isUnipotent_jordanBlock K (d j.succ)) (r - i.1)) hU2
        (normal_form_corollary6_a_lt_p p (by have := i.2; omega) (d 0)) (ih (fun j ↦ d j.succ) (r - i.1) (by omega)) m]
      simpa [add_sub_cancel_left] using blockCount_tensor_group_eq_lie hU1 hU2 m
  have hlt_eq : ∀ {M : Type*} [AddCommGroup M] [Module K M] [FiniteDimensional K M] {r : ℕ}, r < p → ∀ {f : Module.End K M}, IsUnipotent f → ∀ m, blockCount (extMap r f) m = blockCount (1 + derivationExt r (f - 1)) m := fun hrp hf m ↦ by
    obtain ⟨k, d, e, _, he, _⟩ := exists_piMap_jordanBlock hf
    have hN : ∀ x, e ((f - 1) x) = (LinearMap.piMap fun i : Fin k ↦ shift K (d i)) (e x) := fun x ↦ funext fun i ↦ by
      have h1 := congrFun (he x) i; simp only [LinearMap.sub_apply, Module.End.one_apply, map_sub, Pi.sub_apply]; rw [h1, jordanBlock, LinearMap.add_apply, Module.End.one_apply, add_sub_cancel_left]; rfl
    rw [blockCount_extMap_conj e he _ m, blockCount_one_add_derivationExt_congr _ e hN m]; exact hpi_eq k d _ hrp m
  rw [blockCount_extMap_prodMap f₁ f₂ p c, blockCount_one_add_derivationExt_prodMap p (f₁ - 1) (f₂ - 1) c, Nat.cast_sum, Nat.cast_sum, ← Finset.sum_sub_distrib]
  have h0ne : (0 : Fin (p + 1)) ≠ Fin.last p := fun h ↦ hp.ne_zero (by simpa using congrArg Fin.val h).symm
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (p + 1))), ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨h0ne.symm, Finset.mem_univ (Fin.last p)⟩)]
  have hmid : ∑ i ∈ (Finset.univ.erase (0 : Fin (p + 1))).erase (Fin.last p), ((blockCount (TensorProduct.map (extMap i.1 f₁) (extMap (p - i.1) f₂)) c : ℤ) -
      (blockCount (1 + (LinearMap.rTensor (⋀[K]^(p - i.1) M₂) (derivationExt i.1 (f₁ - 1)) + LinearMap.lTensor (⋀[K]^i.1 M₁) (derivationExt (p - i.1) (f₂ - 1)))) c : ℤ)) = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by
      have hip : i.1 ≠ p := fun h ↦ (Finset.mem_erase.mp hi).1 (Fin.ext h)
      have hi0 : i.1 ≠ 0 := fun h ↦ (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1 (Fin.ext h)
      have hU1 : IsUnipotent (1 + derivationExt i.1 (f₁ - 1)) := by simpa [IsUnipotent] using isNilpotent_derivationExt i.1 hf₁
      have hU2 : IsUnipotent (1 + derivationExt (p - i.1) (f₂ - 1)) := by simpa [IsUnipotent] using isNilpotent_derivationExt (p - i.1) hf₂
      rw [blockCount_tensor_congr (isUnipotent_extMap hf₁ i.1) hU1 (isUnipotent_extMap hf₂ (p - i.1)) hU2 (hlt_eq (by have := i.2; omega) hf₁) (hlt_eq (by omega) hf₂) c,
        by simpa [add_sub_cancel_left] using blockCount_tensor_group_eq_lie hU1 hU2 c, sub_self]
  have h0g : ∀ q r, q = 0 → r = p → blockCount (TensorProduct.map (extMap q f₁) (extMap r f₂)) c = blockCount (extMap p f₂) c := fun q r hq hr ↦ by subst hq; subst hr; rw [extMap_zero]; exact blockCount_tensor_extZero_left _ c
  have hpg : ∀ q r, q = p → r = 0 → blockCount (TensorProduct.map (extMap q f₁) (extMap r f₂)) c = blockCount (extMap p f₁) c := fun q r hq hr ↦ by subst hq; subst hr; rw [extMap_zero]; exact blockCount_tensor_extZero_right _ c
  have h0l : ∀ q r, q = 0 → r = p → blockCount (1 + (LinearMap.rTensor (⋀[K]^r M₂) (derivationExt q (f₁ - 1)) + LinearMap.lTensor (⋀[K]^q M₁) (derivationExt r (f₂ - 1)))) c = blockCount (1 + derivationExt p (f₂ - 1)) c := fun q r hq hr ↦ by
    subst hq; subst hr; rw [derivationExt_zero_eq_zero, LinearMap.rTensor_zero, zero_add, show (1 : Module.End K ((⋀[K]^0 M₁) ⊗[K] (⋀[K]^p M₂))) + LinearMap.lTensor _ (derivationExt p (f₂ - 1)) = TensorProduct.map 1 (1 + derivationExt p (f₂ - 1)) from TensorProduct.ext' fun _ _ ↦ by simp [TensorProduct.tmul_add]]; exact blockCount_tensor_extZero_left _ c
  have hpl : ∀ q r, q = p → r = 0 → blockCount (1 + (LinearMap.rTensor (⋀[K]^r M₂) (derivationExt q (f₁ - 1)) + LinearMap.lTensor (⋀[K]^q M₁) (derivationExt r (f₂ - 1)))) c = blockCount (1 + derivationExt p (f₁ - 1)) c := fun q r hq hr ↦ by
    subst hq; subst hr; rw [derivationExt_zero_eq_zero, LinearMap.lTensor_zero, add_zero, show (1 : Module.End K ((⋀[K]^p M₁) ⊗[K] (⋀[K]^0 M₂))) + LinearMap.rTensor _ (derivationExt p (f₁ - 1)) = TensorProduct.map (1 + derivationExt p (f₁ - 1)) 1 from TensorProduct.ext' fun _ _ ↦ by simp [TensorProduct.add_tmul]]; exact blockCount_tensor_extZero_right _ c
  rw [hmid, add_zero, h0g _ _ (Fin.val_zero _) (by simp), h0l _ _ (Fin.val_zero _) (by simp), hpg _ _ (Fin.val_last _) (by simp), hpl _ _ (Fin.val_last _) (by simp)]; ring

/-- **Lefschetz §5 Reduction**: Conjectures A and B at `(a, d)` imply the parity law `P(d)` at degree `a`. -/
theorem lefschetz_sec5_AB_implies_parity (p : ℕ) [Fact p.Prime] [CharP K p] (hp_odd : Odd p)
    (a d : ℕ) (hd : 1 ≤ d) (unchanged : Multiset (ℤ × ℕ)) (progressions : Multiset (ℤ × ℕ × ℕ))
    (hA_centered : ∀ u ∈ unchanged, gradedOffset u.1 (u.2 : ℤ) (a : ℤ) (d : ℤ) = 0)
    (hA_prog : ∀ q ∈ progressions, 0 < q.2.1 ∧ 0 < q.2.2 ∧ gradedOffset q.1 (q.2.1 : ℤ) (a : ℤ) (d : ℤ) = -(((q.2.2 : ℤ) - 1) * (p : ℤ)))
    (hB : ∀ m : ℕ, 1 ≤ m → ¬ p ∣ m → blockCount (extMap a (jordanBlock K d)) m =
      (unchanged.filter fun u ↦ u.2 = m).card + (progressions.map fun q ↦ blockCount (TensorProduct.map (jordanBlock K q.2.1) (jordanBlock K q.2.2)) m).sum) :
    HasParity p (extMap a (jordanBlock K d)) ((a * (d - 1) + 1 : ℕ) : ZMod 2) := by
  intro m hndvd hne
  have hm1 : 1 ≤ m := Nat.pos_of_ne_zero fun h0 ↦ hne (by subst h0; simp)
  have hpos : 0 < blockCount (extMap a (jordanBlock K d)) m := Nat.pos_of_ne_zero hne
  rw [hB m hm1 hndvd] at hpos
  have hcast : ((a * (d - 1) + 1 : ℕ) : ZMod 2) = (((a : ℤ) * ((d : ℤ) - 1) + 1 : ℤ) : ZMod 2) := by cases d with | zero => omega | succ d' => push_cast; simp
  rcases (show 0 < (unchanged.filter fun u ↦ u.2 = m).card ∨ 0 < (progressions.map fun q ↦ blockCount (TensorProduct.map (jordanBlock K q.2.1) (jordanBlock K q.2.2)) m).sum by by_cases h : (unchanged.filter fun u ↦ u.2 = m).card ≠ 0 <;> [exact Or.inl (Nat.pos_of_ne_zero h); exact Or.inr (by omega)]) with h1 | h2
  · obtain ⟨u, hu⟩ := Multiset.card_pos_iff_exists_mem.mp h1
    have hoff := (graded_block_offset_parity u.1 (u.2 : ℤ) (a : ℤ) (d : ℤ)).1
    rw [hA_centered u (Multiset.mem_filter.mp hu).1, (Multiset.mem_filter.mp hu).2] at hoff
    have hzm : ((m : ℤ) : ZMod 2) = (((a : ℤ) * ((d : ℤ) - 1) + 1 : ℤ) : ZMod 2) := by rw [← sub_eq_zero, ← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd]; simpa using Int.modEq_iff_dvd.mp hoff
    simpa [hcast] using hzm
  · have hex : ∀ (S : Multiset (ℤ × ℕ × ℕ)) (f : ℤ × ℕ × ℕ → ℕ), 0 < (S.map f).sum → ∃ q ∈ S, f q ≠ 0 := fun S f hS ↦ by
      induction S using Multiset.induction with | empty => simp at hS | cons x s ih =>
        rw [Multiset.map_cons, Multiset.sum_cons] at hS
        by_cases hx : f x = 0; · rw [hx, zero_add] at hS; obtain ⟨q, hq, hf⟩ := ih hS; exact ⟨q, Multiset.mem_cons_of_mem hq, hf⟩; · exact ⟨x, Multiset.mem_cons_self x s, hx⟩
    obtain ⟨q, hq_mem, hq_pos⟩ := hex progressions _ h2; obtain ⟨hk_pos, hr_pos, hq_off⟩ := hA_prog q hq_mem
    have hpar_jb : ∀ n, 0 < n → HasParity p (jordanBlock K n) (n : ZMod 2) := fun n hn k _ hkne ↦ by
      rw [blockCount_jordanBlock K hn k] at hkne; have : k = n := by by_contra h; exact hkne (if_neg h); rw [this]
    have hpar_m : (m : ZMod 2) = (q.2.1 : ZMod 2) + (q.2.2 : ZMod 2) + 1 :=
      hasParity_tensor_unconditional p (by obtain ⟨t, ht⟩ := hp_odd; omega) (isUnipotent_jordanBlock K q.2.1) (isUnipotent_jordanBlock K q.2.2) (hpar_jb q.2.1 hk_pos) (hpar_jb q.2.2 hr_pos) m hndvd hq_pos
    have hoff := (graded_block_offset_parity q.1 (q.2.1 : ℤ) (a : ℤ) (d : ℤ)).1; rw [hq_off] at hoff
    have hoff_zm : (((-(((q.2.2 : ℤ) - 1) * (p : ℤ)) : ℤ)) : ZMod 2) = (((q.2.1 : ℤ) - ((a : ℤ) * ((d : ℤ) - 1) + 1) : ℤ) : ZMod 2) := by
      rw [← sub_eq_zero, ← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd]; exact Int.modEq_iff_dvd.mp hoff.symm
    rw [hpar_m, hcast]; push_cast at hoff_zm ⊢; rw [zmod2_cast_odd hp_odd, mul_one] at hoff_zm
    generalize (q.2.1 : ZMod 2) = x at hoff_zm ⊢; generalize (q.2.2 : ZMod 2) = y at hoff_zm ⊢; generalize ((a : ZMod 2) * ((d : ZMod 2) - 1) + 1) = z at hoff_zm ⊢
    revert x y z hoff_zm; decide

end LefschetzSection3And5

end

end OddPJordan
