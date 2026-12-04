module

public import Mathlib.FieldTheory.RatFunc.Basic
public import Mathlib.LinearAlgebra.ExteriorPower.Basis
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.NumberTheory.Wilson
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.MvPolynomial.Symmetric.FundamentalTheorem
public import Mathlib.RingTheory.MvPolynomial.Symmetric.NewtonIdentities
public import OddPBarrier.LieFilter
public import OddPJordan.CommutingCC

set_option linter.style.header false

/-!
# Normal Form for Symmetric Operators on `Λ^a(J_d)` and Lefschetz Reductions

Formalizes the verified results from:
1. `results/half-spin-oddp-normal-form-note.md` (`fbd0a2b`):
   * **Lemma 1** (`normal_form_lemma1_unit_and_subst`): symmetric unit multiplication and
     `S_a`-equivariant substitutions `y_i ↦ y_i · U_i` preserve Jordan type on `Alt_d`.
   * **Lemma 2** (`normal_form_lemma2_powerSumIdeal`): modulo `p`, the power-sum ideal
     `J = (p_k : k ≥ 1)` equals `(e_k : p ∤ k)` in `Sym`, with `Sym / J ≅ K[e_p, e_{2p}, …]`.
   * **Lemma 3** (`normal_form_lemma3_order_reduction`): order-by-order removal of terms in `J`
     and (when `λ ≠ 0`, `N ≥ p + 1`) terms in `e_p · Sym_{N - p}`.
   * **Theorem 4** (`normal_form_theorem4_a_lt_p`, `normal_form_theorem4_p_le_a_lt_2p`):
     normal form `f ~ e_1` for `a < p`, and `f ~ e_1 + λ e_p + O(p + 1)` (with `f ~ e_1 + λ e_p`,
     and `f ~ e_1 + e_p` after scaling) for `p ≤ a < 2p`.
   * **Proposition 5** (`normal_form_proposition5_group_lambda_one`): for `p ≤ a < 2p`, the group
     operator `H_m = ∏ (1 + y_i) - 1` reduces to `e_1 + e_p + O(p + 1)` (`λ = 1`), proved via the
     degree-`p` Wilson polynomial `P_p(t) = ∑_{k=0}^{p-1} t^k / k! + ((1 + (p - 1)!) / p!) t^p`.
   * **Corollary 6** (`normal_form_corollary6_a_lt_p`,
     `normal_form_corollary6_group_eq_e1_add_ep`): for every prime `p` (including `p = 2`), every
     `d`, and `p ≤ a < 2p`, `extMap a (jordanBlock K d) - 1` has the same full Jordan type as
     `e_1 + e_p` on `Alt_d ≅ Λ^a(J_d)`; for `a < p`, it has the same full Jordan type as
     `derivationExt a (shift K d)` (`e_1`).
2. `results/half-spin-oddp-lefschetz-note.md` (`55b3c39`):
   * **§1** (`lefschetz_sec1_pieri_dictionary`): Grassmannian / vertical-strip Pieri dictionary on
     `Alt_d ≅ Λ^a(J_d)` intertwining `e_1` with `derivationExt a (shift K d)` and `H_m` with
     `extMap a (jordanBlock K d) - 1`.
   * **§3 Theorem** (`lefschetz_sec3_mcninch_schur`): for every prime `p`, every `d`, and every
     idempotent in `K[S_a]` (covering every Schur functor `𝕊_μ(J_d)` for `a < p`), `H_m` and `H_a`
     have the same full Jordan type.
   * **§3 Corollary 2** (`lefschetz_sec3_cor2_lambda_p_diff_additive`): for `V = V_1 ⊕ V_2`, the
     Jordan-type difference `Λ^p_m - Λ^p_a` is additive over direct sums.
   * **§5** (`lefschetz_sec5_AB_implies_parity`): Conjectures A and B at `(a, d)` imply the parity
     law `P(d)` at degree `a`.
-/

@[expose] public section

namespace OddPJordan

open Module SpinJordan OddPBarrier MvPolynomial
open scoped TensorProduct

section TruncPolySetting

variable (K : Type*) [Field K]

/-- The truncation ideal `(y_1^d, …, y_a^d)` in `K[y_1, …, y_a]`. -/
noncomputable def truncIdeal (a d : ℕ) : Ideal (MvPolynomial (Fin a) K) :=
  Ideal.span (Set.range fun i : Fin a ↦ (MvPolynomial.X i : MvPolynomial (Fin a) K) ^ d)

/-- The truncated polynomial algebra `R_d = K[y_1, …, y_a] / (y_1^d, …, y_a^d)`. -/
abbrev TruncPoly (a d : ℕ) : Type _ :=
  MvPolynomial (Fin a) K ⧸ truncIdeal K a d

/-- The canonical quotient algebra homomorphism `K[y_1, …, y_a] →ₐ[K] R_d`. -/
noncomputable def truncMk (a d : ℕ) : MvPolynomial (Fin a) K →ₐ[K] TruncPoly K a d :=
  Ideal.Quotient.mkₐ K (truncIdeal K a d)

/-- Membership in `truncIdeal K a d` is equivalent to vanishing of all monomial coefficients with
every exponent strictly below `d`. -/
private lemma mem_truncIdeal_iff {a d : ℕ} {g : MvPolynomial (Fin a) K} :
    g ∈ truncIdeal K a d ↔ ∀ m : Fin a →₀ ℕ, (∀ i, m i < d) → g.coeff m = 0 := by
  let I' : Ideal (MvPolynomial (Fin a) K) :=
    { carrier := {f | ∀ m : Fin a →₀ ℕ, (∀ i, m i < d) → f.coeff m = 0}
      zero_mem' := by intro m _; simp
      add_mem' := by
        intro x y hx hy m hm
        rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hx m hm, hy m hm, add_zero]
      smul_mem' := by
        intro p x hx m hm
        rw [smul_eq_mul, MvPolynomial.coeff_mul]
        refine Finset.sum_eq_zero fun uv huv ↦ ?_
        have huv_eq : uv.1 + uv.2 = m := Finset.mem_antidiagonal.mp huv
        have hlt : ∀ i, uv.2 i < d := fun i ↦ by
          have hle : uv.2 i ≤ m i := by
            rw [← huv_eq, Finsupp.add_apply]; omega
          exact lt_of_le_of_lt hle (hm i)
        rw [hx uv.2 hlt, mul_zero] }
  have hle : truncIdeal K a d ≤ I' := by
    rw [truncIdeal, Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    intro m hm
    dsimp only
    rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial]
    split_ifs with h
    · exfalso
      have hi : m i = d := by rw [← h, Finsupp.single_eq_same]
      exact (hm i).ne hi
    · rfl
  have hge : I' ≤ truncIdeal K a d := by
    intro f hf
    rw [f.as_sum]
    refine Ideal.sum_mem _ fun m _ ↦ ?_
    by_cases hlt : ∀ i, m i < d
    · rw [hf m hlt, MvPolynomial.monomial_zero]
      exact Ideal.zero_mem _
    · push Not at hlt
      obtain ⟨i, hi⟩ := hlt
      have hsplit : m = (m - Finsupp.single i d) + Finsupp.single i d := by
        ext j
        simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
        by_cases hj : i = j
        · subst hj; simp only [↓reduceIte]; omega
        · simp [hj]
      have hmul : MvPolynomial.monomial m (f.coeff m) =
          MvPolynomial.monomial (m - Finsupp.single i d) (f.coeff m) *
            (MvPolynomial.X i : MvPolynomial (Fin a) K) ^ d := by
        rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, mul_one, ← hsplit]
      rw [hmul]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)
  have heq : truncIdeal K a d = I' := le_antisymm hle hge
  rw [heq]; rfl

/-- Explicit `K`-linear equivalence `R_d ≃ₗ[K] ((Fin a → Fin d) → K)`. -/
noncomputable def truncPolyEquivFun (a d : ℕ) :
    TruncPoly K a d ≃ₗ[K] ((Fin a → Fin d) → K) :=
  LinearEquiv.ofLinearMap
    (Submodule.liftQ ((truncIdeal K a d).restrictScalars K)
      { toFun := fun f α ↦
          f.coeff (Finsupp.equivFunOnFinite.symm fun i ↦ (α i).1)
        map_add' := fun f g ↦ by ext α; simp [AddMonoidAlgebra.coeff_add]
        map_smul' := fun c f ↦ by ext α; exact MvPolynomial.coeff_smul _ c f }
      (by
        intro f hf
        rw [LinearMap.mem_ker]
        ext α
        exact (mem_truncIdeal_iff K).mp hf _ (fun i ↦ (α i).2)))
    { toFun := fun v ↦ truncMk K a d (∑ α : Fin a → Fin d,
        MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun i ↦ (α i).1) (v α))
      map_add' := fun v w ↦ by
        simp only [Pi.add_apply, map_add, Finset.sum_add_distrib]
      map_smul' := fun c v ↦ by
        simp only [RingHom.id_apply]
        rw [← map_smul, Finset.smul_sum]
        congr 1
        refine Finset.sum_congr rfl fun α _ ↦ ?_
        rw [MvPolynomial.smul_monomial, smul_eq_mul, Pi.smul_apply, smul_eq_mul] }
    (by
      apply LinearMap.ext; intro v; ext β
      simp only [LinearMap.id_apply, truncMk, Ideal.Quotient.mkₐ_eq_mk]
      change (∑ α : Fin a → Fin d,
          MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun i ↦ (α i).1) (v α)).coeff
        (Finsupp.equivFunOnFinite.symm fun i ↦ (β i).1) = v β
      rw [MvPolynomial.coeff_sum]
      rw [Finset.sum_eq_single β]
      · simp
      · intro α _ hne
        rw [MvPolynomial.coeff_monomial]
        have hne' : (Finsupp.equivFunOnFinite.symm fun i ↦ (α i).1) ≠
            (Finsupp.equivFunOnFinite.symm fun i ↦ (β i).1) := by
          intro heq; apply hne; ext i
          have hi := congrArg (fun f : Fin a →₀ ℕ ↦ f i) heq
          simpa using hi
        simp [hne']
      · intro h; exact (h (Finset.mem_univ β)).elim)
    (by
      apply LinearMap.ext; intro x
      obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
      simp only [LinearMap.id_apply, truncMk, Ideal.Quotient.mkₐ_eq_mk]
      change Ideal.Quotient.mk (truncIdeal K a d) (∑ α : Fin a → Fin d,
        MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun i ↦ (α i).1)
          (f.coeff (Finsupp.equivFunOnFinite.symm fun i ↦ (α i).1))) =
        Ideal.Quotient.mk (truncIdeal K a d) f
      rw [Ideal.Quotient.eq]
      rw [mem_truncIdeal_iff]
      intro m hm
      rw [sub_eq_add_neg, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
        AddMonoidAlgebra.coeff_neg, Finsupp.neg_apply, MvPolynomial.coeff_sum]
      let β : Fin a → Fin d := fun i ↦ ⟨m i, hm i⟩
      have hmβ : (Finsupp.equivFunOnFinite.symm fun i ↦ (β i).1) = m := by
        ext i; rfl
      rw [Finset.sum_eq_single β]
      · rw [hmβ, MvPolynomial.coeff_monomial]; simp
      · intro α _ hne
        rw [MvPolynomial.coeff_monomial]
        have hne' : (Finsupp.equivFunOnFinite.symm fun i ↦ (α i).1) ≠ m := by
          intro heq; apply hne; ext i
          have hi := congrArg (fun g : Fin a →₀ ℕ ↦ g i) heq
          simpa [β] using hi
        simp [hne']
      · intro h; exact (h (Finset.mem_univ β)).elim)

/-- Evaluating `truncPolyEquivFun` on `truncMk K a d f` reads off the monomial coefficient. -/
private lemma truncPolyEquivFun_truncMk {a d : ℕ} (f : MvPolynomial (Fin a) K)
    (α : Fin a → Fin d) :
    truncPolyEquivFun K a d (truncMk K a d f) α =
      f.coeff (Finsupp.equivFunOnFinite.symm fun i ↦ (α i).1) :=
  rfl

/-- `R_d = TruncPoly K a d` is finite-dimensional over `K`. -/
noncomputable instance instFiniteDimensionalTruncPoly (a d : ℕ) :
    FiniteDimensional K (TruncPoly K a d) :=
  Module.Finite.equiv (truncPolyEquivFun K a d).symm

/-- Endomorphism of `R_d` induced by permuting variables via `σ`. -/
noncomputable def permTruncHom (a d : ℕ) (σ : Equiv.Perm (Fin a)) :
    TruncPoly K a d →ₐ[K] TruncPoly K a d :=
  Ideal.Quotient.liftₐ (truncIdeal K a d)
    ((truncMk K a d).comp (MvPolynomial.rename σ))
    (by
      intro f hf
      have hker : truncIdeal K a d ≤ RingHom.ker
          ((truncMk K a d).comp (MvPolynomial.rename σ)).toRingHom := by
        change Ideal.span _ ≤ _
        rw [Ideal.span_le]
        rintro _ ⟨i, rfl⟩
        rw [SetLike.mem_coe, RingHom.mem_ker]
        change truncMk K a d (MvPolynomial.rename σ (MvPolynomial.X i ^ d)) = 0
        rw [map_pow, MvPolynomial.rename_X, truncMk, Ideal.Quotient.mkₐ_eq_mk,
          Ideal.Quotient.eq_zero_iff_mem]
        exact Ideal.subset_span ⟨σ i, rfl⟩
      exact hker hf)

/-- `S_a` acts on `R_d` by permuting the variables `y_1, …, y_a`. -/
noncomputable def permTrunc (a d : ℕ) (σ : Equiv.Perm (Fin a)) :
    TruncPoly K a d ≃ₐ[K] TruncPoly K a d :=
  AlgEquiv.ofAlgHom (permTruncHom K a d σ) (permTruncHom K a d σ⁻¹)
    (by
      apply Ideal.Quotient.algHom_ext
      apply MvPolynomial.algHom_ext; intro i
      change truncMk K a d (MvPolynomial.rename σ
        (MvPolynomial.rename (σ⁻¹ : Equiv.Perm (Fin a)) (MvPolynomial.X i))) =
        truncMk K a d (MvPolynomial.X i)
      simp)
    (by
      apply Ideal.Quotient.algHom_ext
      apply MvPolynomial.algHom_ext; intro i
      change truncMk K a d (MvPolynomial.rename (σ⁻¹ : Equiv.Perm (Fin a))
        (MvPolynomial.rename σ (MvPolynomial.X i))) =
        truncMk K a d (MvPolynomial.X i)
      simp)

/-- Action of `permTrunc` on a quotient class `truncMk K a d f`. -/
private lemma permTrunc_truncMk {a d : ℕ} (σ : Equiv.Perm (Fin a)) (f : MvPolynomial (Fin a) K) :
    permTrunc K a d σ (truncMk K a d f) = truncMk K a d (MvPolynomial.rename σ f) :=
  rfl

/-- `permTrunc` is a group action of `Equiv.Perm (Fin a)` on `TruncPoly K a d`. -/
private lemma permTrunc_mul {a d : ℕ} (σ τ : Equiv.Perm (Fin a)) (x : TruncPoly K a d) :
    permTrunc K a d (σ * τ) x = permTrunc K a d σ (permTrunc K a d τ x) := by
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
  change truncMk K a d (MvPolynomial.rename (σ * τ : Equiv.Perm (Fin a)) f) =
    truncMk K a d (MvPolynomial.rename σ (MvPolynomial.rename τ f))
  rw [MvPolynomial.rename_rename]
  rfl

/-- The group-algebra operator `∑ σ, c σ • permTrunc σ` on `R_d`. -/
noncomputable def permAlgOp (a d : ℕ) (c : Equiv.Perm (Fin a) → K) :
    Module.End K (TruncPoly K a d) :=
  ∑ σ : Equiv.Perm (Fin a), c σ • (permTrunc K a d σ).toLinearMap

/-- The alternation operator `∑ σ ∈ S_a, sgn(σ) • σ` on `R_d`. -/
noncomputable def altOp (a d : ℕ) : Module.End K (TruncPoly K a d) :=
  permAlgOp K a d (fun σ ↦ (Equiv.Perm.sign σ : K))

/-- The alternant subspace `Alt_d = im(altOp) ⊆ R_d`. -/
noncomputable def AltSpace (a d : ℕ) : Submodule K (TruncPoly K a d) :=
  LinearMap.range (altOp K a d)

/-- An element `f ∈ K[y_1, …, y_a]` has order `≥ N` if every monomial in its support has total
degree at least `N`. -/
def HasOrderGe {K : Type*} [CommSemiring K] {a : ℕ} (f : MvPolynomial (Fin a) K) (N : ℕ) : Prop :=
  ∀ m ∈ f.support, N ≤ ∑ i : Fin a, m i

/-- The group operator polynomial `H_m = ∏_{i=1}^a (1 + y_i) - 1 = ∑_{k=1}^a e_k`. -/
noncomputable def groupOpPoly (a : ℕ) : MvPolynomial (Fin a) K :=
  (∏ i : Fin a, (1 + MvPolynomial.X i)) - 1

/-- Symmetry of `groupOpPoly K a`. -/
lemma groupOpPoly_isSymmetric (a : ℕ) : (groupOpPoly K a).IsSymmetric := by
  intro σ
  simp only [groupOpPoly, map_sub, map_one, map_prod, map_add, rename_X]
  congr 1
  exact Fintype.prod_equiv σ _ _ (fun _ ↦ rfl)

/-- `altOp` commutes with multiplication by any symmetric polynomial. -/
private lemma altOp_mul_left_symm {a d : ℕ} {f : MvPolynomial (Fin a) K}
    (hf : f.IsSymmetric) (y : TruncPoly K a d) :
    altOp K a d (truncMk K a d f * y) = truncMk K a d f * altOp K a d y := by
  simp only [altOp, permAlgOp, LinearMap.sum_apply, LinearMap.smul_apply,
    AlgEquiv.toLinearMap_apply, Finset.mul_sum, mul_smul_comm]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [map_mul, permTrunc_truncMk, hf σ]

/-- Multiplication by a symmetric polynomial `f` preserves `AltSpace K a d`. -/
lemma truncMk_mul_mem_altSpace {a d : ℕ} {f : MvPolynomial (Fin a) K}
    (hf : f.IsSymmetric) {x : TruncPoly K a d} (hx : x ∈ AltSpace K a d) :
    truncMk K a d f * x ∈ AltSpace K a d := by
  obtain ⟨y, rfl⟩ := hx
  exact ⟨truncMk K a d f * y, altOp_mul_left_symm K hf y⟩

/-- Multiplication by a symmetric polynomial `f` restricted to `AltSpace K a d`. -/
noncomputable def altMulOp (a d : ℕ) {f : MvPolynomial (Fin a) K} (hf : f.IsSymmetric) :
    Module.End K (AltSpace K a d) :=
  (LinearMap.mulLeft K (truncMk K a d f)).restrict fun _ hx ↦
    truncMk_mul_mem_altSpace K hf hx

/-- Two symmetric polynomials `f, g` have the same Jordan type on `Alt_d` (meaning `1 + altMulOp f`
and `1 + altMulOp g` have identical Jordan block counts of every size `c`). -/
def SameJTOnAlt {K : Type*} [Field K] {a : ℕ} {f g : MvPolynomial (Fin a) K}
    (hf : f.IsSymmetric) (hg : g.IsSymmetric) (d : ℕ) : Prop :=
  ∀ c : ℕ, blockCount (1 + altMulOp K a d hf) c = blockCount (1 + altMulOp K a d hg) c

lemma SameJTOnAlt.refl {K : Type*} [Field K] {a : ℕ} {f : MvPolynomial (Fin a) K}
    (hf : f.IsSymmetric) (d : ℕ) :
    SameJTOnAlt hf hf d :=
  fun _ ↦ rfl

lemma SameJTOnAlt.symm {K : Type*} [Field K] {a : ℕ} {f g : MvPolynomial (Fin a) K}
    {hf : f.IsSymmetric} {hg : g.IsSymmetric} {d : ℕ} (h : SameJTOnAlt hf hg d) :
    SameJTOnAlt hg hf d :=
  fun c ↦ (h c).symm

lemma SameJTOnAlt.trans {K : Type*} [Field K] {a : ℕ} {f g h : MvPolynomial (Fin a) K}
    {hf : f.IsSymmetric} {hg : g.IsSymmetric} {hh : h.IsSymmetric} {d : ℕ}
    (h1 : SameJTOnAlt hf hg d) (h2 : SameJTOnAlt hg hh d) :
    SameJTOnAlt hf hh d :=
  fun c ↦ (h1 c).trans (h2 c)

/-- Every polynomial of order `> a * (d - 1)` vanishes in `TruncPoly K a d`. -/
lemma truncMk_eq_zero_of_hasOrderGe {a d : ℕ} {f : MvPolynomial (Fin a) K}
    (hf : HasOrderGe f (a * (d - 1) + 1)) :
    truncMk K a d f = 0 := by
  rw [truncMk, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem, mem_truncIdeal_iff]
  intro m hm
  by_contra hne
  have hmem : m ∈ f.support := MvPolynomial.mem_support_iff.mpr hne
  have hge := hf m hmem
  have hle : ∑ i : Fin a, m i ≤ a * (d - 1) := by
    calc ∑ i : Fin a, m i ≤ ∑ _i : Fin a, (d - 1) :=
          Finset.sum_le_sum fun i _ ↦ Nat.le_sub_one_of_lt (hm i)
      _ = a * (d - 1) := by simp
  omega

/-- If `f - g` has order `> a * (d - 1)`, then `altMulOp f = altMulOp g` on `Alt_d`. -/
lemma sameJTOnAlt_of_sub_hasOrderGe {a d : ℕ} {f g : MvPolynomial (Fin a) K}
    (hf : f.IsSymmetric) (hg : g.IsSymmetric)
    (hord : HasOrderGe (f - g) (a * (d - 1) + 1)) :
    SameJTOnAlt hf hg d := by
  intro c
  have hsub : truncMk K a d (f - g) = 0 := truncMk_eq_zero_of_hasOrderGe K hord
  have heq : truncMk K a d f = truncMk K a d g := sub_eq_zero.mp (by rwa [map_sub] at hsub)
  have hop : altMulOp K a d hf = altMulOp K a d hg := by
    apply LinearMap.ext; intro x; apply Subtype.ext
    change truncMk K a d f * x.1 = truncMk K a d g * x.1
    rw [heq]
  rw [hop]

/-- The alternant basis element `a_S = altOp (truncMk (∏ i, X i ^ (f_S i)))` for `S ⊂ Fin d` of
size `a`. -/
noncomputable def altBasisVec (a d : ℕ) (S : Set.powersetCard (Fin d) a) : AltSpace K a d :=
  ⟨altOp K a d (truncMk K a d (∏ i : Fin a,
      MvPolynomial.X i ^ ((Set.powersetCard.ofFinEmbEquiv.symm S i : Fin d).1))),
    ⟨_, rfl⟩⟩

/-- `groupOpPoly K a` expands as the sum of square-free monomials over all nonempty subsets. -/
private lemma groupOpPoly_eq_sum_nonempty (a : ℕ) :
    groupOpPoly K a =
      ∑ s ∈ (Finset.univ : Finset (Fin a)).powerset.erase ∅,
        ∏ i ∈ s, (MvPolynomial.X i : MvPolynomial (Fin a) K) := by
  rw [groupOpPoly, Finset.prod_one_add,
    ← Finset.add_sum_erase _ _ (Finset.empty_mem_powerset _)]
  simp

/-- `groupOpPoly K a - e_1` has order at least `2`. -/
private lemma hasOrderGe_groupOpPoly_sub_e1 (a : ℕ) :
    HasOrderGe (groupOpPoly K a - MvPolynomial.esymm (Fin a) K 1) 2 := by
  have hsub : groupOpPoly K a - MvPolynomial.esymm (Fin a) K 1 =
      ∑ s ∈ (Finset.univ : Finset (Fin a)).powerset.filter (fun s ↦ 2 ≤ s.card),
        ∏ i ∈ s, (MvPolynomial.X i : MvPolynomial (Fin a) K) := by
    rw [groupOpPoly_eq_sum_nonempty, MvPolynomial.esymm]
    have hdisj : Disjoint
        ((Finset.univ : Finset (Fin a)).powersetCard 1)
        ((Finset.univ : Finset (Fin a)).powerset.filter (fun s ↦ 2 ≤ s.card)) := by
      rw [Finset.disjoint_left]
      intro s hs1 hs2
      have hc1 : s.card = 1 := (Finset.mem_powersetCard.mp hs1).2
      have hc2 : 2 ≤ s.card := (Finset.mem_filter.mp hs2).2
      omega
    have hunion : (Finset.univ : Finset (Fin a)).powerset.erase ∅ =
        (Finset.univ : Finset (Fin a)).powersetCard 1 ∪
          (Finset.univ : Finset (Fin a)).powerset.filter (fun s ↦ 2 ≤ s.card) := by
      ext s
      simp only [Finset.mem_erase, Finset.mem_powerset, Finset.subset_univ, and_true,
        Finset.mem_union, Finset.mem_powersetCard, Finset.mem_filter, true_and]
      constructor
      · intro hne
        have hpos : 0 < s.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hne)
        omega
      · rintro (h1 | h2) h0
        · subst h0; simp at h1
        · subst h0; simp at h2
    rw [hunion, Finset.sum_union hdisj, add_sub_cancel_left]
  rw [hsub]
  intro m hm
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_sum] at hm
  obtain ⟨s, hs, hcs⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
  have hcard : 2 ≤ s.card := (Finset.mem_filter.mp hs).2
  have hprod : ∀ t : Finset (Fin a),
      (∏ i ∈ t, (MvPolynomial.X i : MvPolynomial (Fin a) K)) =
        MvPolynomial.monomial (∑ i ∈ t, Finsupp.single i 1) 1 := fun t ↦ by
    induction t using Finset.cons_induction with
    | empty => simp
    | cons j u hju ih =>
      rw [Finset.prod_cons, Finset.sum_cons, ih, MvPolynomial.X,
        MvPolynomial.monomial_mul_monomial, one_mul]
  rw [hprod s, MvPolynomial.coeff_monomial] at hcs
  split_ifs at hcs with heq
  · rw [← heq]
    have hdeg : ∑ i : Fin a, (∑ j ∈ s, Finsupp.single j (1 : ℕ)) i = s.card := by
      simp only [Finsupp.finsetSum_apply, Finsupp.single_apply]
      rw [Finset.sum_comm]
      simp
    omega
  · exact (hcs rfl).elim

/-- `altOp` transforms under `permTrunc π` by multiplication by `sign π`. -/
private lemma altOp_permTrunc {a d : ℕ} (π : Equiv.Perm (Fin a)) (z : TruncPoly K a d) :
    altOp K a d (permTrunc K a d π z) = (Equiv.Perm.sign π : K) • altOp K a d z := by
  simp only [altOp, permAlgOp, LinearMap.sum_apply, LinearMap.smul_apply,
    AlgEquiv.toLinearMap_apply, Finset.smul_sum, smul_smul]
  refine Fintype.sum_equiv (Equiv.mulRight π) _ _ fun σ ↦ ?_
  change ((Equiv.Perm.sign σ : ℤ) : K) • permTrunc K a d σ (permTrunc K a d π z) =
    (((Equiv.Perm.sign π : ℤ) : K) * ((Equiv.Perm.sign (σ * π) : ℤ) : K)) •
      permTrunc K a d (σ * π) z
  rw [permTrunc_mul, map_mul, Units.val_mul, Int.cast_mul]
  have hinv : ((Equiv.Perm.sign π : ℤ) : K) * ((Equiv.Perm.sign π : ℤ) : K) = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h <;> simp [h]
  congr 1
  calc ((Equiv.Perm.sign σ : ℤ) : K)
      = ((Equiv.Perm.sign σ : ℤ) : K) *
          (((Equiv.Perm.sign π : ℤ) : K) * ((Equiv.Perm.sign π : ℤ) : K)) := by
          rw [hinv, mul_one]
    _ = ((Equiv.Perm.sign π : ℤ) : K) *
          (((Equiv.Perm.sign σ : ℤ) : K) * ((Equiv.Perm.sign π : ℤ) : K)) := by ring

/-- If a transposition fixes `z`, then `altOp z = 0` in every characteristic (including char 2). -/
private lemma altOp_eq_zero_of_swap_fixed {a d : ℕ} {i j : Fin a} (hij : i ≠ j)
    {z : TruncPoly K a d} (hz : permTrunc K a d (Equiv.swap i j) z = z) :
    altOp K a d z = 0 := by
  let τ : Equiv.Perm (Fin a) := Equiv.swap i j
  have hτ_sign : Equiv.Perm.sign τ = -1 := Equiv.Perm.sign_swap hij
  let Spos : Finset (Equiv.Perm (Fin a)) := Finset.univ.filter fun σ ↦ Equiv.Perm.sign σ = 1
  let Sneg : Finset (Equiv.Perm (Fin a)) := Finset.univ.filter fun σ ↦ Equiv.Perm.sign σ = -1
  have hdisj : Disjoint Spos Sneg := by
    rw [Finset.disjoint_left]
    intro σ h1 h2
    have e1 : Equiv.Perm.sign σ = 1 := (Finset.mem_filter.mp h1).2
    have e2 : Equiv.Perm.sign σ = -1 := (Finset.mem_filter.mp h2).2
    rw [e1] at e2; exact absurd e2 (by decide)
  have hunion : (Finset.univ : Finset (Equiv.Perm (Fin a))) = Spos ∪ Sneg := by
    ext σ
    simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff, Spos,
      Sneg]
    exact Int.units_eq_one_or (Equiv.Perm.sign σ)
  simp only [altOp, permAlgOp, LinearMap.sum_apply, LinearMap.smul_apply,
    AlgEquiv.toLinearMap_apply]
  rw [hunion, Finset.sum_union hdisj]
  have hpos : ∑ σ ∈ Spos, ((Equiv.Perm.sign σ : ℤ) : K) • permTrunc K a d σ z =
      ∑ σ ∈ Spos, permTrunc K a d σ z := by
    refine Finset.sum_congr rfl fun σ hσ ↦ ?_
    rw [(Finset.mem_filter.mp hσ).2]; simp
  have hneg : ∑ σ ∈ Sneg, ((Equiv.Perm.sign σ : ℤ) : K) • permTrunc K a d σ z =
      ∑ σ ∈ Spos, - permTrunc K a d σ z := by
    refine Finset.sum_bij (fun σ _ ↦ σ * τ) ?_ ?_ ?_ ?_
    · intro σ hσ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Spos]
      rw [map_mul, (Finset.mem_filter.mp hσ).2, hτ_sign]; decide
    · intro σ₁ _ σ₂ _ h
      exact mul_right_cancel h
    · intro σ hσ
      refine ⟨σ * τ, ?_, by simp [τ, mul_assoc]⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Sneg]
      rw [map_mul, (Finset.mem_filter.mp hσ).2, hτ_sign]; decide
    · intro σ hσ
      rw [(Finset.mem_filter.mp hσ).2, permTrunc_mul, hz]
      simp
  rw [hpos, hneg, ← Finset.sum_add_distrib]
  exact Finset.sum_eq_zero fun σ _ ↦ add_neg_cancel _

/-- Any monomial with a repeated exponent is killed by `altOp` in every characteristic. -/
private lemma altOp_monomial_eq_zero_of_not_injective {a d : ℕ} {α : Fin a → ℕ}
    (hni : ¬ Function.Injective α) :
    altOp K a d (truncMk K a d (∏ i : Fin a, MvPolynomial.X i ^ α i)) = 0 := by
  unfold Function.Injective at hni
  push Not at hni
  obtain ⟨i, j, hα, hij⟩ := hni
  refine altOp_eq_zero_of_swap_fixed K hij ?_
  rw [permTrunc_truncMk]
  congr 1
  rw [map_prod]
  refine Fintype.prod_equiv (Equiv.swap i j) _ _ fun r ↦ ?_
  rw [map_pow, MvPolynomial.rename_X]
  congr 1
  by_cases hri : r = i
  · subst hri; simp [hα]
  · by_cases hrj : r = j
    · subst hrj; simp [hα]
    · simp [Equiv.swap_apply_of_ne_of_ne hri hrj]

/-- Uniqueness of the strictly increasing enumeration of a `Set.powersetCard` subset. -/
private lemma ofFinEmbEquiv_symm_eq_of_strictMono {a d : ℕ}
    {S : Set.powersetCard (Fin d) a} {α : Fin a → Fin d}
    (hstrict : StrictMono α) (hmem : ∀ i, α i ∈ S.1) :
    ∀ i, Set.powersetCard.ofFinEmbEquiv.symm S i = α i := by
  let eα : Fin a ↪o Fin d := OrderEmbedding.ofStrictMono α hstrict
  have heq : Set.powersetCard.ofFinEmbEquiv.symm S = eα := by
    rw [Set.powersetCard.ofFinEmbEquiv_symm_apply]
    exact (Finset.orderEmbOfFin_unique' S.2 (fun i ↦ hmem i)).symm
  intro i; rw [heq]; rfl

/-- Product of `X i ^ α i` equals `monomial (equivFunOnFinite.symm α) 1`. -/
private lemma prod_X_pow_eq_monomial {a : ℕ} (α : Fin a → ℕ) :
    (∏ i : Fin a, (MvPolynomial.X i : MvPolynomial (Fin a) K) ^ α i) =
      MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm α) 1 := by
  have hfin : (∏ i : Fin a, (MvPolynomial.X i : MvPolynomial (Fin a) K) ^ α i) =
      MvPolynomial.monomial (∑ i : Fin a, Finsupp.single i (α i)) 1 := by
    have haux : ∀ s : Finset (Fin a),
        (∏ i ∈ s, (MvPolynomial.X i : MvPolynomial (Fin a) K) ^ α i) =
          MvPolynomial.monomial (∑ i ∈ s, Finsupp.single i (α i)) 1 := fun s ↦ by
      induction s using Finset.cons_induction with
      | empty => simp
      | cons j t hjt ih =>
        rw [Finset.prod_cons, Finset.sum_cons, ih, MvPolynomial.X_pow_eq_monomial,
          MvPolynomial.monomial_mul_monomial, one_mul]
    exact haux Finset.univ
  rw [hfin]
  have hsum_eq : (∑ i : Fin a, Finsupp.single i (α i)) = Finsupp.equivFunOnFinite.symm α := by
    ext i
    simp [Finsupp.finsetSum_apply, Finsupp.single_apply]
  rw [hsum_eq]

/-- Evaluating `truncPolyEquivFun` on `altBasisVec T` at the increasing tuple of `S` gives
`δ_{T, S}`. -/
private lemma truncPolyEquivFun_altBasisVec (a d : ℕ) (S T : Set.powersetCard (Fin d) a) :
    truncPolyEquivFun K a d (altBasisVec K a d T).1
      (fun i ↦ Set.powersetCard.ofFinEmbEquiv.symm S i) = if T = S then 1 else 0 := by
  let fS : Fin a ↪o Fin d := Set.powersetCard.ofFinEmbEquiv.symm S
  let fT : Fin a ↪o Fin d := Set.powersetCard.ofFinEmbEquiv.symm T
  change truncPolyEquivFun K a d (altOp K a d (truncMk K a d
    (∏ i : Fin a, MvPolynomial.X i ^ (fT i).1))) (fun i ↦ fS i) = if T = S then 1 else 0
  simp only [altOp, permAlgOp, LinearMap.sum_apply, LinearMap.smul_apply,
    AlgEquiv.toLinearMap_apply, map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    permTrunc_truncMk, truncPolyEquivFun_truncMk]
  have hterm : ∀ σ : Equiv.Perm (Fin a),
      (MvPolynomial.rename σ (∏ i : Fin a, (MvPolynomial.X i : MvPolynomial (Fin a) K) ^
          (fT i).1)).coeff (Finsupp.equivFunOnFinite.symm fun i ↦ (fS i).1) =
      if (fun i ↦ fT (σ.symm i)) = (fun i ↦ fS i) then 1 else 0 := fun σ ↦ by
    have hren : MvPolynomial.rename σ
        (∏ i : Fin a, (MvPolynomial.X i : MvPolynomial (Fin a) K) ^ (fT i).1) =
        ∏ i : Fin a, (MvPolynomial.X i : MvPolynomial (Fin a) K) ^ (fT (σ.symm i)).1 := by
      rw [map_prod]
      refine Fintype.prod_equiv σ _ _ fun i ↦ ?_
      rw [map_pow, MvPolynomial.rename_X, Equiv.symm_apply_apply]
    rw [hren, prod_X_pow_eq_monomial K, MvPolynomial.coeff_monomial]
    by_cases h : (fun i ↦ fT (σ.symm i)) = (fun i ↦ fS i)
    · have h' : (Finsupp.equivFunOnFinite.symm fun i ↦ (fT (σ.symm i)).1) =
          (Finsupp.equivFunOnFinite.symm fun i ↦ (fS i).1) := by
        ext i; exact congrArg (fun g : Fin a → Fin d ↦ (g i).1) h
      simp only [h, h', ↓reduceIte]
    · have h' : (Finsupp.equivFunOnFinite.symm fun i ↦ (fT (σ.symm i)).1) ≠
          (Finsupp.equivFunOnFinite.symm fun i ↦ (fS i).1) := by
        intro heq; apply h; ext i
        have hi := congrArg (fun g : Fin a →₀ ℕ ↦ g i) heq
        simpa using hi
      simp only [h, h', ↓reduceIte]
  simp_rw [hterm]
  by_cases hTS : T = S
  · subst hTS
    simp only [↓reduceIte]
    rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin a))]
    · have h1 : (fun i ↦ fT ((1 : Equiv.Perm (Fin a)).symm i)) = (fun i ↦ fS i) := rfl
      simp [h1]
    · intro σ _ hσ
      have hne : (fun i ↦ fT (σ.symm i)) ≠ (fun i ↦ fS i) := by
        intro heq; apply hσ; ext i
        have hi : fT (σ.symm i) = fT i := congrFun heq i
        have hinv : σ.symm i = i := fT.injective hi
        exact congrArg Fin.val ((Equiv.symm_apply_eq σ).mp hinv).symm
      simp only [hne, ↓reduceIte, mul_zero]
    · intro h; exact (h (Finset.mem_univ 1)).elim
  · simp only [hTS, ↓reduceIte]
    refine Finset.sum_eq_zero fun σ _ ↦ ?_
    have hne : (fun i ↦ fT (σ.symm i)) ≠ (fun i ↦ fS i) := by
      intro heq
      apply hTS; apply Subtype.ext; ext x
      change x ∈ T ↔ x ∈ S
      rw [← Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem T,
        ← Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem S]
      change x ∈ Set.range fT ↔ x ∈ Set.range fS
      constructor
      · rintro ⟨i, rfl⟩
        exact ⟨σ i, by simpa using (congrFun heq (σ i)).symm⟩
      · rintro ⟨i, rfl⟩
        exact ⟨σ.symm i, congrFun heq i⟩
    simp only [hne, ↓reduceIte, mul_zero]

/-- `{altBasisVec K a d S}` is a `K`-basis of `AltSpace K a d` in every characteristic. -/
private noncomputable def altBasis (a d : ℕ) :
    Basis (Set.powersetCard (Fin d) a) K (AltSpace K a d) :=
  Basis.mk (v := altBasisVec K a d)
    (by
      rw [Fintype.linearIndependent_iff]
      intro g hg S
      have hval := congrArg
        (fun x : AltSpace K a d ↦ truncPolyEquivFun K a d x.1
          (fun i ↦ Set.powersetCard.ofFinEmbEquiv.symm S i)) hg
      simp only [Submodule.coe_sum, Submodule.coe_smul, map_sum, map_smul, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul, Submodule.coe_zero, map_zero, Pi.zero_apply,
        truncPolyEquivFun_altBasisVec] at hval
      simpa using hval)
    (by
      rintro ⟨x, ⟨y, rfl⟩⟩ _
      have hy : y = ∑ α : Fin a → Fin d, (truncPolyEquivFun K a d y α) •
          truncMk K a d (∏ i : Fin a, MvPolynomial.X i ^ (α i).1) := by
        have h1 := (truncPolyEquivFun K a d).symm_apply_apply y
        conv_lhs => rw [← h1]
        change truncMk K a d (∑ α : Fin a → Fin d,
          MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun i ↦ (α i).1)
            (truncPolyEquivFun K a d y α)) = _
        rw [map_sum]
        refine Finset.sum_congr rfl fun α _ ↦ ?_
        rw [prod_X_pow_eq_monomial K, ← map_smul, MvPolynomial.smul_monomial, smul_eq_mul,
          mul_one]
      have hx : (⟨altOp K a d y, ⟨y, rfl⟩⟩ : AltSpace K a d) =
          ∑ α : Fin a → Fin d, (truncPolyEquivFun K a d y α) •
            ⟨altOp K a d (truncMk K a d (∏ i : Fin a, MvPolynomial.X i ^ (α i).1)), ⟨_, rfl⟩⟩ := by
        apply Subtype.ext
        change altOp K a d y = _
        conv_lhs => rw [hy]
        rw [map_sum]
        simp [map_smul]
      rw [hx]
      refine Submodule.sum_mem _ fun α _ ↦ Submodule.smul_mem _ _ ?_
      by_cases hinj : Function.Injective α
      · let S : Set.powersetCard (Fin d) a :=
          ⟨Finset.univ.image α, by
            change (Finset.univ.image α).card = a
            rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]⟩
        let fS : Fin a ↪o Fin d := Set.powersetCard.ofFinEmbEquiv.symm S
        have hmem_range : ∀ i, fS i ∈ Set.range α := fun i ↦ by
          have h1 : fS i ∈ S.1 := (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem S _).mp
            ⟨i, rfl⟩
          obtain ⟨j, _, hj⟩ := Finset.mem_image.mp h1
          exact ⟨j, hj⟩
        have hπ_fun : ∀ i, ∃! j, α j = fS i := fun i ↦ by
          obtain ⟨j, hj⟩ := hmem_range i
          exact ⟨j, hj, fun j' hj' ↦ hinj (hj'.trans hj.symm)⟩
        let πfun : Fin a → Fin a := fun i ↦ Classical.choose (hπ_fun i)
        have hπ_spec : ∀ i, α (πfun i) = fS i := fun i ↦ (Classical.choose_spec (hπ_fun i)).1
        have hπ_inj : Function.Injective πfun := fun i j h ↦ by
          apply fS.injective
          rw [← hπ_spec i, ← hπ_spec j, h]
        let π : Equiv.Perm (Fin a) := Equiv.ofBijective πfun
          ((Finite.injective_iff_bijective).mp hπ_inj)
        have hren : truncMk K a d (∏ i : Fin a, MvPolynomial.X i ^ (α i).1) =
            permTrunc K a d π (truncMk K a d (∏ i : Fin a, MvPolynomial.X i ^ (fS i).1)) := by
          rw [permTrunc_truncMk]
          congr 1
          rw [map_prod]
          refine (Fintype.prod_equiv π _ _ fun i ↦ ?_).symm
          rw [map_pow, MvPolynomial.rename_X]
          have hαπ : α (π i) = fS i := hπ_spec i
          rw [hαπ]
        have hvec : (⟨altOp K a d (truncMk K a d (∏ i : Fin a, MvPolynomial.X i ^ (α i).1)),
            ⟨_, rfl⟩⟩ : AltSpace K a d) =
            ((Equiv.Perm.sign π : ℤ) : K) • altBasisVec K a d S := by
          apply Subtype.ext
          change altOp K a d (truncMk K a d _) =
            ((Equiv.Perm.sign π : ℤ) : K) • altOp K a d (truncMk K a d _)
          rw [hren, altOp_permTrunc]
        rw [hvec]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨S, rfl⟩)
      · have hni : ¬ Function.Injective (fun i ↦ (α i).1) := fun h ↦
          hinj fun i j hij ↦ h (congrArg Fin.val hij)
        have h0 : (⟨altOp K a d (truncMk K a d (∏ i : Fin a, MvPolynomial.X i ^ (α i).1)),
            ⟨_, rfl⟩⟩ : AltSpace K a d) = 0 := by
          apply Subtype.ext
          exact altOp_monomial_eq_zero_of_not_injective K hni
        rw [h0]
        exact Submodule.zero_mem _)

/-- Reversing `Fin d` induces an involution on `Set.powersetCard (Fin d) a`. -/
private def revSubset (a d : ℕ) :
    Set.powersetCard (Fin d) a ≃ Set.powersetCard (Fin d) a where
  toFun S := ⟨S.1.map Fin.revPerm.toEmbedding, by simp⟩
  invFun S := ⟨S.1.map Fin.revPerm.toEmbedding, by simp⟩
  left_inv S := by
    apply Subtype.ext; ext x
    simp only [Finset.mem_map, Equiv.coe_toEmbedding, Fin.revPerm_apply]
    constructor
    · rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩; simpa using hz
    · intro hx; exact ⟨Fin.rev x, ⟨x, hx, rfl⟩, Fin.rev_rev x⟩
  right_inv S := by
    apply Subtype.ext; ext x
    simp only [Finset.mem_map, Equiv.coe_toEmbedding, Fin.revPerm_apply]
    constructor
    · rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩; simpa using hz
    · intro hx; exact ⟨Fin.rev x, ⟨x, hx, rfl⟩, Fin.rev_rev x⟩

/-- Strictly increasing enumeration of `revSubset a d S` is `i ↦ Fin.rev (fS (Fin.rev i))`. -/
private lemma ofFinEmbEquiv_symm_revSubset (a d : ℕ) (S : Set.powersetCard (Fin d) a) (i : Fin a) :
    Set.powersetCard.ofFinEmbEquiv.symm (revSubset a d S) i =
      Fin.rev (Set.powersetCard.ofFinEmbEquiv.symm S (Fin.rev i)) := by
  let fS : Fin a ↪o Fin d := Set.powersetCard.ofFinEmbEquiv.symm S
  refine ofFinEmbEquiv_symm_eq_of_strictMono
    (S := revSubset a d S) (α := fun j ↦ Fin.rev (fS (Fin.rev j))) ?_ ?_ i
  · intro j₁ j₂ hj
    exact Fin.rev_lt_rev.mpr (fS.strictMono (Fin.rev_lt_rev.mpr hj))
  · intro j
    simp only [revSubset, Equiv.coe_fn_mk, Finset.mem_map, Equiv.coe_toEmbedding,
      Fin.revPerm_apply]
    exact ⟨fS (Fin.rev j),
      (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem S _).mp ⟨Fin.rev j, rfl⟩, rfl⟩

/-- Single subset term in the Pieri expansion on `AltSpace K a d`. -/
private lemma pieri_term_altOp (a d : ℕ) (S : Set.powersetCard (Fin d) a) (T : Finset (Fin a)) :
    (⟨altOp K a d (truncMk K a d (∏ i : Fin a,
        MvPolynomial.X i ^ ((Set.powersetCard.ofFinEmbEquiv.symm S i : Fin d).1 +
          if i ∈ T then 1 else 0))), ⟨_, rfl⟩⟩ : AltSpace K a d) =
      if h : ∀ i : Fin a,
          ((Set.powersetCard.ofFinEmbEquiv.symm S i : Fin d).1 + if i ∈ T then 1 else 0) < d
      then
        let α : Fin a → Fin d := fun i ↦
          ⟨(Set.powersetCard.ofFinEmbEquiv.symm S i : Fin d).1 + if i ∈ T then 1 else 0, h i⟩
        if hinj : Function.Injective α then
          altBasisVec K a d ⟨Finset.univ.image α, by
            change (Finset.univ.image α).card = a
            rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]⟩
        else 0
      else 0 := by
  let fS : Fin a ↪o Fin d := Set.powersetCard.ofFinEmbEquiv.symm S
  split_ifs with h
  · dsimp only
    let α : Fin a → Fin d := fun i ↦ ⟨(fS i).1 + if i ∈ T then 1 else 0, h i⟩
    change _ = if hinj : Function.Injective α then _ else 0
    split_ifs with hinj
    · have hmono : Monotone α := fun i j hij ↦ by
        rcases eq_or_lt_of_le hij with rfl | hlt
        · exact le_rfl
        · have hstep : (fS i).1 + 1 ≤ (fS j).1 := fS.strictMono hlt
          change (fS i).1 + (if i ∈ T then 1 else 0) ≤ (fS j).1 + (if j ∈ T then 1 else 0)
          split_ifs <;> omega
      have hstrict : StrictMono α := hmono.strictMono_of_injective hinj
      let Sα : Set.powersetCard (Fin d) a := ⟨Finset.univ.image α, by
        change (Finset.univ.image α).card = a
        rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]⟩
      have henum : ∀ i, Set.powersetCard.ofFinEmbEquiv.symm Sα i = α i :=
        ofFinEmbEquiv_symm_eq_of_strictMono hstrict
          (fun i ↦ Finset.mem_image_of_mem α (Finset.mem_univ i))
      apply Subtype.ext
      change altOp K a d (truncMk K a d _) = altOp K a d (truncMk K a d _)
      congr 2; refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [henum i]
    · apply Subtype.ext
      have hni : ¬ Function.Injective (fun i : Fin a ↦ (fS i).1 + if i ∈ T then 1 else 0) :=
        fun h' ↦ hinj fun i j hij ↦ h' (congrArg Fin.val hij)
      exact altOp_monomial_eq_zero_of_not_injective K hni
  · apply Subtype.ext
    change altOp K a d (truncMk K a d _) = 0
    have hzero : truncMk K a d (∏ i : Fin a,
        MvPolynomial.X i ^ ((fS i).1 + if i ∈ T then 1 else 0)) = 0 := by
      rw [truncMk, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem, mem_truncIdeal_iff]
      intro m hm
      rw [prod_X_pow_eq_monomial K, MvPolynomial.coeff_monomial]
      have hne : (Finsupp.equivFunOnFinite.symm
          fun i : Fin a ↦ (fS i).1 + if i ∈ T then 1 else 0) ≠ m := by
        intro heq
        apply h; intro i
        have hi : ((fS i).1 + if i ∈ T then 1 else 0) = m i := by
          simpa using congrArg (fun g : Fin a →₀ ℕ ↦ g i) heq
        rw [hi]; exact hm i
      simp [hne]
    rw [hzero, map_zero]

/-- Action of `shift K d` on a standard basis vector `Pi.basisFun K (Fin d) k`. -/
private lemma shift_basisFun (d : ℕ) (k : Fin d) :
    shift K d (Pi.basisFun K (Fin d) k) =
      if hk : 0 < k.1 then Pi.basisFun K (Fin d) ⟨k.1 - 1, by omega⟩ else 0 := by
  ext i
  simp only [shift, LinearMap.pi_apply, Pi.basisFun_apply]
  split_ifs with hi hk
  · simp only [LinearMap.proj_apply, Pi.single_apply]
    by_cases h1 : (⟨i.1 + 1, hi⟩ : Fin d) = k
    · have h2 : i = ⟨k.1 - 1, by omega⟩ := by
        ext; have hv := congrArg Fin.val h1; simp only at hv ⊢; omega
      simp only [h1, ↓reduceIte]
      simp [h2]
    · have h2 : i ≠ ⟨k.1 - 1, by omega⟩ := fun h ↦ h1 (by
        ext; have hv := congrArg Fin.val h; simp only at hv ⊢; omega)
      simp [h1, h2]
  · simp only [LinearMap.proj_apply, Pi.single_apply, Pi.zero_apply]
    have h1 : (⟨i.1 + 1, hi⟩ : Fin d) ≠ k := fun h ↦ by
      have hv := congrArg Fin.val h; simp only at hv; omega
    simp [h1]
  · simp only [LinearMap.zero_apply, Pi.single_apply]
    have h2 : i ≠ ⟨k.1 - 1, by omega⟩ := fun h ↦ by
      have hv := congrArg Fin.val h; simp only at hv; omega
    simp [h2]
  · simp

/-- Per-subset intertwining between `ιMulti` with `shift` on `T` and `altOp` with `+1` on
`T.image Fin.rev`. -/
private lemma pieri_term_ext (a d : ℕ) (S : Set.powersetCard (Fin d) a) (T : Finset (Fin a)) :
    let e : (⋀[K]^a (Fin d → K)) ≃ₗ[K] AltSpace K a d :=
      ((Pi.basisFun K (Fin d)).exteriorPower a).equiv (altBasis K a d) (revSubset a d)
    let fS : Fin a ↪o Fin d := Set.powersetCard.ofFinEmbEquiv.symm S
    let fS' : Fin a ↪o Fin d := Set.powersetCard.ofFinEmbEquiv.symm (revSubset a d S)
    let T' : Finset (Fin a) := T.map Fin.revPerm.toEmbedding
    e (exteriorPower.ιMulti K a (fun i ↦
        if i ∈ T then shift K d (Pi.basisFun K (Fin d) (fS i))
        else Pi.basisFun K (Fin d) (fS i))) =
      ⟨altOp K a d (truncMk K a d (∏ i : Fin a,
        MvPolynomial.X i ^ ((fS' i).1 + if i ∈ T' then 1 else 0))), ⟨_, rfl⟩⟩ := by
  intro e fS fS' T'
  rw [pieri_term_altOp K a d (revSubset a d S) T']
  have hrev_val : ∀ i : Fin a, (fS' i).1 = d - 1 - (fS (Fin.rev i)).1 := fun i ↦ by
    have h1 := ofFinEmbEquiv_symm_revSubset a d S i
    change (fS' i).1 = d - 1 - (fS (Fin.rev i)).1
    rw [h1, Fin.val_rev]
    change d - ((fS (Fin.rev i)).1 + 1) = d - 1 - (fS (Fin.rev i)).1
    omega
  have hmemT' : ∀ i : Fin a, i ∈ T' ↔ Fin.rev i ∈ T := fun i ↦ by
    simp only [T', Finset.mem_map, Equiv.coe_toEmbedding, Fin.revPerm_apply]
    constructor
    · rintro ⟨j, hj, rfl⟩; simpa using hj
    · intro h; exact ⟨Fin.rev i, h, Fin.rev_rev i⟩
  have hcond_iff : (∀ i : Fin a, ((fS' i).1 + if i ∈ T' then 1 else 0) < d) ↔
      (∀ j ∈ T, 0 < (fS j).1) := by
    constructor
    · intro h j hj
      have hi := h (Fin.rev j)
      have hj' : Fin.rev j ∈ T' := (hmemT' (Fin.rev j)).mpr (by simpa using hj)
      rw [hrev_val (Fin.rev j), Fin.rev_rev] at hi
      simp only [hj', ↓reduceIte] at hi
      have hlt : (fS j).1 < d := (fS j).2
      omega
    · intro h i
      rw [hrev_val i]
      by_cases hiT : i ∈ T'
      · simp only [hiT, ↓reduceIte]
        have hpos := h (Fin.rev i) ((hmemT' i).mp hiT)
        have hlt : (fS (Fin.rev i)).1 < d := (fS (Fin.rev i)).2
        omega
      · simp only [hiT, ↓reduceIte]
        have hlt : (fS (Fin.rev i)).1 < d := (fS (Fin.rev i)).2
        omega
  split_ifs with hgood
  · dsimp only
    have hposT : ∀ j ∈ T, 0 < (fS j).1 := hcond_iff.mp hgood
    let β : Fin a → Fin d := fun j ↦
      if hj : j ∈ T then ⟨(fS j).1 - 1, by have := (fS j).2; omega⟩ else fS j
    let α : Fin a → Fin d := fun i ↦ ⟨(fS' i).1 + if i ∈ T' then 1 else 0, hgood i⟩
    have hαβ : ∀ i : Fin a, α i = Fin.rev (β (Fin.rev i)) := fun i ↦ by
      ext
      simp only [α, β, Fin.val_rev, hrev_val i]
      by_cases hi : i ∈ T'
      · have hj : Fin.rev i ∈ T := (hmemT' i).mp hi
        have hpos := hposT (Fin.rev i) hj
        have hlt : (fS (Fin.rev i)).1 < d := (fS (Fin.rev i)).2
        simp only [hi, hj, ↓reduceIte, ↓reduceDIte]
        omega
      · have hj : Fin.rev i ∉ T := fun h ↦ hi ((hmemT' i).mpr h)
        simp only [hi, hj, ↓reduceIte, ↓reduceDIte, add_zero]
        omega
    have hfun_eq : (fun j : Fin a ↦
        if j ∈ T then shift K d (Pi.basisFun K (Fin d) (fS j))
        else Pi.basisFun K (Fin d) (fS j)) =
        (fun j : Fin a ↦ Pi.basisFun K (Fin d) (β j)) := by
      funext j
      by_cases hj : j ∈ T
      · simp only [hj, ↓reduceIte, shift_basisFun, hposT j hj, ↓reduceDIte, β]
      · simp only [hj, ↓reduceIte, ↓reduceDIte, β]
    rw [hfun_eq]
    change _ = if hinj : Function.Injective α then _ else 0
    split_ifs with hinj
    · have hinjβ : Function.Injective β := fun j₁ j₂ hβ ↦ by
        have h1 : α (Fin.rev j₁) = α (Fin.rev j₂) := by
          rw [hαβ, hαβ, Fin.rev_rev, Fin.rev_rev, hβ]
        exact Fin.rev_injective (hinj h1)
      have hmonoβ : Monotone β := fun j₁ j₂ hj ↦ by
        rcases eq_or_lt_of_le hj with rfl | hlt
        · exact le_rfl
        · have hstep : (fS j₁).1 + 1 ≤ (fS j₂).1 := fS.strictMono hlt
          change (β j₁).1 ≤ (β j₂).1
          by_cases hj1 : j₁ ∈ T <;> by_cases hj2 : j₂ ∈ T <;>
            simp only [β, hj1, hj2, ↓reduceDIte] <;> omega
      have hstrictβ : StrictMono β := hmonoβ.strictMono_of_injective hinjβ
      let Sβ : Set.powersetCard (Fin d) a := ⟨Finset.univ.image β, by
        change (Finset.univ.image β).card = a
        rw [Finset.card_image_of_injective _ hinjβ, Finset.card_fin]⟩
      have henumβ : ∀ j, Set.powersetCard.ofFinEmbEquiv.symm Sβ j = β j :=
        ofFinEmbEquiv_symm_eq_of_strictMono hstrictβ
          (fun j ↦ Finset.mem_image_of_mem β (Finset.mem_univ j))
      have hι_eq : exteriorPower.ιMulti K a (fun j ↦ Pi.basisFun K (Fin d) (β j)) =
          ((Pi.basisFun K (Fin d)).exteriorPower a) Sβ := by
        rw [exteriorPower.basis_apply, exteriorPower.ιMulti_family]
        congr 1; funext j; simp [henumβ j]
      rw [hι_eq]
      have he_apply : e (((Pi.basisFun K (Fin d)).exteriorPower a) Sβ) =
          altBasisVec K a d (revSubset a d Sβ) := by
        simp only [e, Basis.equiv_apply, altBasis, Basis.coe_mk]
      rw [he_apply]
      congr 1
      apply Subtype.ext; ext x
      simp only [revSubset, Sβ, Equiv.coe_fn_mk, Finset.mem_map, Equiv.coe_toEmbedding,
        Fin.revPerm_apply, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨_, ⟨j, rfl⟩, rfl⟩
        exact ⟨Fin.rev j, by change α (Fin.rev j) = _; rw [hαβ, Fin.rev_rev]⟩
      · rintro ⟨i, rfl⟩
        exact ⟨β (Fin.rev i), ⟨Fin.rev i, rfl⟩, (hαβ i).symm⟩
    · have hniβ : ¬ Function.Injective β := fun hβ ↦ hinj fun i₁ i₂ hα ↦ by
        rw [hαβ, hαβ] at hα
        exact Fin.rev_injective (hβ (Fin.rev_injective hα))
      unfold Function.Injective at hniβ
      push Not at hniβ
      obtain ⟨j₁, j₂, hβeq, hjne⟩ := hniβ
      have h0 : exteriorPower.ιMulti K a (fun j ↦ Pi.basisFun K (Fin d) (β j)) = 0 :=
        AlternatingMap.map_eq_zero_of_eq _ _ (by rw [hβeq]) hjne
      rw [h0, map_zero]
  · have hbad : ¬ ∀ j ∈ T, 0 < (fS j).1 := fun h ↦ hgood (hcond_iff.mpr h)
    push Not at hbad
    obtain ⟨j, hjT, hj0⟩ := hbad
    have h0 : exteriorPower.ιMulti K a (fun i ↦
        if i ∈ T then shift K d (Pi.basisFun K (Fin d) (fS i))
        else Pi.basisFun K (Fin d) (fS i)) = 0 := by
      refine AlternatingMap.map_coord_zero _ j ?_
      simp only [hjT, ↓reduceIte, shift_basisFun]
      have hnot : ¬ 0 < (fS j).1 := by omega
      simp [hnot]
    rw [h0, map_zero]

/-- **Grassmannian / Pieri Dictionary** (`results/half-spin-oddp-lefschetz-note.md` §1, `55b3c39`;
`results/half-spin-oddp-normal-form-note.md` Setting, `fbd0a2b`):
in every characteristic (including `char = 2`), there is a `K`-linear isomorphism
`⋀^a (Fin d → K) ≃ₗ[K] AltSpace K a d` that intertwines:
1. the Lie derivation `derivationExt a (shift K d)` with multiplication by `e_1`,
2. the group operator `extMap a (jordanBlock K d) - 1` with multiplication by
   `H_m = ∏ (1 + y_i) - 1 = ∑_{k=1}^a e_k`, and
3. the Pieri rule for every `e_k` on the alternant basis `altBasisVec` (every valid vertical strip
   appears with coefficient `+1`, and colliding/out-of-bounds strips vanish). -/
theorem lefschetz_sec1_pieri_dictionary (a d : ℕ) :
    ∃ (e : (⋀[K]^a (Fin d → K)) ≃ₗ[K] AltSpace K a d),
      (∀ z, e (derivationExt a (shift K d) z) =
        altMulOp K a d (esymm_isSymmetric (Fin a) K 1) (e z)) ∧
      (∀ z, e ((extMap a (jordanBlock K d) - 1) z) =
        altMulOp K a d (groupOpPoly_isSymmetric K a) (e z)) ∧
      (∀ (k : ℕ) (S : Set.powersetCard (Fin d) a),
        altMulOp K a d (esymm_isSymmetric (Fin a) K k) (altBasisVec K a d S) =
          ∑ T ∈ (Finset.univ : Finset (Fin a)).powersetCard k,
            if h : ∀ i : Fin a,
                ((Set.powersetCard.ofFinEmbEquiv.symm S i : Fin d).1 + if i ∈ T then 1 else 0) < d
            then
              let α : Fin a → Fin d := fun i ↦
                ⟨(Set.powersetCard.ofFinEmbEquiv.symm S i : Fin d).1 + if i ∈ T then 1 else 0,
                  h i⟩
              if hinj : Function.Injective α then
                altBasisVec K a d ⟨Finset.univ.image α, by
                  change (Finset.univ.image α).card = a
                  rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]⟩
              else 0
            else 0) := by
  let Bext := (Pi.basisFun K (Fin d)).exteriorPower a
  let e : (⋀[K]^a (Fin d → K)) ≃ₗ[K] AltSpace K a d :=
    Bext.equiv (altBasis K a d) (revSubset a d)
  have hmul_sum : ∀ (S : Set.powersetCard (Fin d) a) (U : Finset (Finset (Fin a)))
      (f : MvPolynomial (Fin a) K) (hf : f.IsSymmetric),
      f = ∑ T ∈ U, ∏ i ∈ T, MvPolynomial.X i →
      altMulOp K a d hf (altBasisVec K a d S) =
        ∑ T ∈ U, (⟨altOp K a d (truncMk K a d (∏ i : Fin a,
          MvPolynomial.X i ^ ((Set.powersetCard.ofFinEmbEquiv.symm S i : Fin d).1 +
            if i ∈ T then 1 else 0))), ⟨_, rfl⟩⟩ : AltSpace K a d) := by
    intro S U f hf hfeq
    apply Subtype.ext
    simp only [altBasisVec, Submodule.coe_sum]
    change truncMk K a d f * altOp K a d (truncMk K a d _) = _
    rw [← altOp_mul_left_symm K hf, ← map_mul, hfeq, Finset.sum_mul, map_sum, map_sum]
    refine Finset.sum_congr rfl fun T _ ↦ ?_
    congr 2
    have hT : (∏ i ∈ T, (MvPolynomial.X i : MvPolynomial (Fin a) K)) =
        ∏ i : Fin a, (MvPolynomial.X i : MvPolynomial (Fin a) K) ^ (if i ∈ T then 1 else 0) := by
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (· ∈ T)]
      have h1 : (Finset.univ.filter fun i : Fin a ↦ i ∈ T) = T := by ext i; simp
      rw [h1]
      have h2 : (∏ i ∈ Finset.univ.filter (fun i : Fin a ↦ i ∉ T),
          (MvPolynomial.X i : MvPolynomial (Fin a) K) ^ (if i ∈ T then 1 else 0)) = 1 :=
        Finset.prod_eq_one fun i hi ↦ by
          have hni : i ∉ T := (Finset.mem_filter.mp hi).2
          simp [hni]
      rw [h2, mul_one]
      refine Finset.prod_congr rfl fun i hi ↦ by simp [hi]
    rw [hT, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ by rw [← pow_add, add_comm]
  refine ⟨e, ?_, ?_, ?_⟩
  · -- (1) Lie derivation `derivationExt a (shift K d)` ↔ `e_1`.
    have hlin : e.toLinearMap.comp (derivationExt a (shift K d)) =
        (altMulOp K a d (esymm_isSymmetric (Fin a) K 1)).comp e.toLinearMap := by
      refine Bext.ext fun S ↦ ?_
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
      have heS : e (Bext S) = altBasisVec K a d (revSubset a d S) := by
        simp [e, altBasis]
      rw [heS, hmul_sum (revSubset a d S) ((Finset.univ : Finset (Fin a)).powersetCard 1)
        (MvPolynomial.esymm (Fin a) K 1) (esymm_isSymmetric (Fin a) K 1) rfl]
      rw [exteriorPower.basis_apply, exteriorPower.ιMulti_family, derivationExt_ιMulti, map_sum]
      refine Finset.sum_bij (fun j _ ↦ ({Fin.rev j} : Finset (Fin a))) ?_ ?_ ?_ ?_
      · intro j _; simp
      · intro j₁ _ j₂ _ h
        exact Fin.rev_injective (Finset.singleton_injective h)
      · intro T hT
        obtain ⟨j, rfl⟩ := Finset.card_eq_one.mp (Finset.mem_powersetCard.mp hT).2
        exact ⟨Fin.rev j, Finset.mem_univ _, by simp⟩
      · intro j _
        have hsing : ({Fin.rev j} : Finset (Fin a)) =
            ({j} : Finset (Fin a)).map Fin.revPerm.toEmbedding := by simp
        rw [hsing, ← pieri_term_ext K a d S {j}]
        congr 2; funext i
        by_cases hij : i = j
        · subst hij; simp
        · simp [hij]
    intro z
    exact LinearMap.congr_fun hlin z
  · -- (2) Group operator `extMap a (jordanBlock K d) - 1` ↔ `groupOpPoly K a`.
    have hlin : e.toLinearMap.comp (extMap a (jordanBlock K d) - 1) =
        (altMulOp K a d (groupOpPoly_isSymmetric K a)).comp e.toLinearMap := by
      refine Bext.ext fun S ↦ ?_
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
      have heS : e (Bext S) = altBasisVec K a d (revSubset a d S) := by
        simp [e, altBasis]
      rw [heS, hmul_sum (revSubset a d S) ((Finset.univ : Finset (Fin a)).powerset.erase ∅)
        (groupOpPoly K a) (groupOpPoly_isSymmetric K a) (groupOpPoly_eq_sum_nonempty K a)]
      rw [LinearMap.sub_apply, Module.End.one_apply, map_sub]
      have hext : extMap a (jordanBlock K d) (Bext S) =
          ∑ T : Finset (Fin a), exteriorPower.ιMulti K a (fun i ↦
            if i ∈ T then shift K d (Pi.basisFun K (Fin d)
              (Set.powersetCard.ofFinEmbEquiv.symm S i))
            else Pi.basisFun K (Fin d) (Set.powersetCard.ofFinEmbEquiv.symm S i)) := by
        rw [exteriorPower.basis_apply, exteriorPower.ιMulti_family, extMap,
          exteriorPower.map_apply_ιMulti]
        have hsum : (jordanBlock K d ∘ (Pi.basisFun K (Fin d) ∘
              Set.powersetCard.ofFinEmbEquiv.symm S)) =
            (fun i ↦ shift K d (Pi.basisFun K (Fin d)
              (Set.powersetCard.ofFinEmbEquiv.symm S i))) +
            (fun i ↦ Pi.basisFun K (Fin d) (Set.powersetCard.ofFinEmbEquiv.symm S i)) := by
          funext i
          simp [jordanBlock, add_comm]
        rw [hsum, AlternatingMap.map_add_univ]
        refine Finset.sum_congr rfl fun T _ ↦ ?_
        congr 1
      rw [hext, map_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ (∅ : Finset (Fin a)))]
      have h0 : exteriorPower.ιMulti K a (fun i ↦
          if i ∈ (∅ : Finset (Fin a)) then
            shift K d (Pi.basisFun K (Fin d) (Set.powersetCard.ofFinEmbEquiv.symm S i))
          else Pi.basisFun K (Fin d) (Set.powersetCard.ofFinEmbEquiv.symm S i)) = Bext S := by
        rw [exteriorPower.basis_apply, exteriorPower.ιMulti_family]
        simp [Function.comp_def]
      rw [h0, add_sub_cancel_left]
      refine Finset.sum_bij (fun T _ ↦ T.map Fin.revPerm.toEmbedding) ?_ ?_ ?_ ?_
      · intro T hT
        rw [Finset.mem_erase, Finset.mem_powerset]
        refine ⟨?_, Finset.subset_univ _⟩
        intro hemp
        apply (Finset.mem_erase.mp hT).1
        simpa using hemp
      · intro T₁ _ T₂ _ h
        ext i
        have hi := Finset.ext_iff.mp h (Fin.rev i)
        simpa using hi
      · intro T' hT'
        refine ⟨T'.map Fin.revPerm.toEmbedding, ?_, ?_⟩
        · rw [Finset.mem_erase]
          refine ⟨?_, Finset.mem_univ _⟩
          intro hemp
          apply (Finset.mem_erase.mp hT').1
          simpa using hemp
        · ext i
          simp only [Finset.mem_map, Equiv.coe_toEmbedding, Fin.revPerm_apply]
          constructor
          · rintro ⟨_, ⟨j, hj, rfl⟩, rfl⟩; simpa using hj
          · intro hi; exact ⟨Fin.rev i, ⟨i, hi, rfl⟩, Fin.rev_rev i⟩
      · intro T _
        exact pieri_term_ext K a d S T
    intro z
    exact LinearMap.congr_fun hlin z
  · -- (3) Pieri rule for `e_k` on `altBasisVec`.
    intro k S
    rw [hmul_sum S ((Finset.univ : Finset (Fin a)).powersetCard k)
      (MvPolynomial.esymm (Fin a) K k) (esymm_isSymmetric (Fin a) K k) rfl]
    refine Finset.sum_congr rfl fun T _ ↦ pieri_term_altOp K a d S T

end TruncPolySetting

section NormalFormMoves

variable {K : Type*} [Field K]

/-- Symmetry of `aeval (fun i ↦ X i * U i) f` when `U` is `S_a`-equivariant and `f` is symmetric. -/
lemma aeval_mul_equivariant_isSymmetric {a : ℕ}
    (U : Fin a → MvPolynomial (Fin a) K)
    (hUeq : ∀ (σ : Equiv.Perm (Fin a)) (i : Fin a), rename σ (U i) = U (σ i))
    {f : MvPolynomial (Fin a) K} (hf : f.IsSymmetric) :
    (aeval (fun i ↦ MvPolynomial.X i * U i) f).IsSymmetric := by
  intro σ
  have hcomp : (rename σ).comp (aeval fun i ↦ MvPolynomial.X i * U i) =
      (aeval fun i ↦ MvPolynomial.X i * U i).comp (rename σ) := by
    apply MvPolynomial.algHom_ext; intro i
    simp [hUeq σ i]
  have h1 := AlgHom.congr_fun hcomp f
  simp only [AlgHom.comp_apply] at h1
  rw [h1, hf σ]

/-- `esymm (Fin a) K k` is homogeneous of degree `k`. -/
private lemma isHomogeneous_esymm_fin (a k : ℕ) :
    (MvPolynomial.esymm (Fin a) K k).IsHomogeneous k := by
  rw [MvPolynomial.esymm]
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun s hs ↦ ?_
  have hcard : s.card = k := (Finset.mem_powersetCard.mp hs).2
  have hprod : (∏ i ∈ s, (MvPolynomial.X i : MvPolynomial (Fin a) K)).IsHomogeneous
      (∑ _i ∈ s, 1) :=
    MvPolynomial.IsHomogeneous.prod _ _ _ fun i _ ↦ MvPolynomial.isHomogeneous_X K i
  simpa [hcard] using hprod

/-- `psum (Fin a) K k` is homogeneous of degree `k`. -/
private lemma isHomogeneous_psum_fin (a k : ℕ) :
    (MvPolynomial.psum (Fin a) K k).IsHomogeneous k := by
  rw [MvPolynomial.psum]
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun i _ ↦ ?_
  simpa using (MvPolynomial.isHomogeneous_X K i).pow k

private lemma hasOrderGe_zero {a : ℕ} (N : ℕ) :
    HasOrderGe (0 : MvPolynomial (Fin a) K) N := by
  intro m hm; simp at hm

private lemma hasOrderGe_mono {a : ℕ} {f : MvPolynomial (Fin a) K} {M N : ℕ}
    (hMN : M ≤ N) (hf : HasOrderGe f N) : HasOrderGe f M :=
  fun m hm ↦ le_trans hMN (hf m hm)

private lemma hasOrderGe_add {a : ℕ} {f g : MvPolynomial (Fin a) K} {N : ℕ}
    (hf : HasOrderGe f N) (hg : HasOrderGe g N) : HasOrderGe (f + g) N := by
  intro m hm
  rw [MvPolynomial.mem_support_iff, AddMonoidAlgebra.coeff_add, Finsupp.add_apply] at hm
  by_cases h1 : f.coeff m ≠ 0
  · exact hf m (MvPolynomial.mem_support_iff.mpr h1)
  · push Not at h1
    rw [h1, zero_add] at hm
    exact hg m (MvPolynomial.mem_support_iff.mpr hm)

private lemma hasOrderGe_neg {a : ℕ} {f : MvPolynomial (Fin a) K} {N : ℕ}
    (hf : HasOrderGe f N) : HasOrderGe (-f) N := by
  intro m hm
  rw [MvPolynomial.mem_support_iff, AddMonoidAlgebra.coeff_neg, Finsupp.neg_apply,
    neg_ne_zero] at hm
  exact hf m (MvPolynomial.mem_support_iff.mpr hm)

private lemma hasOrderGe_sub {a : ℕ} {f g : MvPolynomial (Fin a) K} {N : ℕ}
    (hf : HasOrderGe f N) (hg : HasOrderGe g N) : HasOrderGe (f - g) N := by
  rw [sub_eq_add_neg]; exact hasOrderGe_add hf (hasOrderGe_neg hg)

private lemma hasOrderGe_sum {ι : Type*} {a : ℕ} {s : Finset ι} {f : ι → MvPolynomial (Fin a) K}
    {N : ℕ} (hf : ∀ i ∈ s, HasOrderGe (f i) N) : HasOrderGe (∑ i ∈ s, f i) N := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hasOrderGe_zero]
  | insert i t hit ih =>
    rw [Finset.sum_insert hit]
    exact hasOrderGe_add (hf i (Finset.mem_insert_self i t))
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma hasOrderGe_mul {a : ℕ} {f g : MvPolynomial (Fin a) K} {M N : ℕ}
    (hf : HasOrderGe f M) (hg : HasOrderGe g N) : HasOrderGe (f * g) (M + N) := by
  intro m hm
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_mul] at hm
  obtain ⟨uv, huv, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
  have huv_eq : uv.1 + uv.2 = m := Finset.mem_antidiagonal.mp huv
  have h1 : f.coeff uv.1 ≠ 0 := left_ne_zero_of_mul hne
  have h2 : g.coeff uv.2 ≠ 0 := right_ne_zero_of_mul hne
  have hm1 := hf uv.1 (MvPolynomial.mem_support_iff.mpr h1)
  have hm2 := hg uv.2 (MvPolynomial.mem_support_iff.mpr h2)
  have hsum : ∑ i : Fin a, m i = (∑ i : Fin a, uv.1 i) + (∑ i : Fin a, uv.2 i) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← huv_eq, Finsupp.add_apply]
  omega

private lemma hasOrderGe_pow {a : ℕ} {f : MvPolynomial (Fin a) K} {N : ℕ}
    (hf : HasOrderGe f N) (k : ℕ) : HasOrderGe (f ^ k) (k * N) := by
  induction k with
  | zero =>
    intro m _; omega
  | succ k ih =>
    rw [pow_succ, Nat.succ_mul]
    exact hasOrderGe_mul ih hf

private lemma hasOrderGe_one_of_coeff_zero {a : ℕ} {f : MvPolynomial (Fin a) K}
    (hf0 : f.coeff 0 = 0) : HasOrderGe f 1 := by
  intro m hm
  by_contra hlt
  have h0 : m = 0 := by
    ext i
    have hi : m i ≤ ∑ j : Fin a, m j :=
      Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
    simp only [Finsupp.zero_apply]
    omega
  subst h0
  exact (MvPolynomial.mem_support_iff.mp hm) hf0

private lemma hasOrderGe_of_isHomogeneous {a : ℕ} {f : MvPolynomial (Fin a) K} {N : ℕ}
    (hf : f.IsHomogeneous N) : HasOrderGe f N := by
  intro m hm
  have hw : Finsupp.weight 1 m = N := hf (MvPolynomial.mem_support_iff.mp hm)
  have hsum : Finsupp.weight 1 m = ∑ i : Fin a, m i := by
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
    simp
  omega

/-- Substitution `y_i ↦ y_i · U_i` on `TruncPoly K a d` is an algebra automorphism whenever every
`U_i` has nonzero constant term `(U_i).coeff 0 ≠ 0`. -/
private noncomputable def truncSubstEquiv {a d : ℕ}
    (U : Fin a → MvPolynomial (Fin a) K) (hU0 : ∀ i, (U i).coeff 0 ≠ 0) :
    TruncPoly K a d ≃ₐ[K] TruncPoly K a d := by
  let Φ0 : MvPolynomial (Fin a) K →ₐ[K] MvPolynomial (Fin a) K :=
    MvPolynomial.aeval fun i ↦ MvPolynomial.X i * U i
  let Φ : TruncPoly K a d →ₐ[K] TruncPoly K a d :=
    Ideal.Quotient.liftₐ (truncIdeal K a d) ((truncMk K a d).comp Φ0)
      (by
        intro g hg
        have hker : truncIdeal K a d ≤ RingHom.ker ((truncMk K a d).comp Φ0).toRingHom := by
          change Ideal.span _ ≤ _
          rw [Ideal.span_le]
          rintro _ ⟨i, rfl⟩
          rw [SetLike.mem_coe, RingHom.mem_ker]
          change truncMk K a d (Φ0 (MvPolynomial.X i ^ d)) = 0
          rw [map_pow]
          have hXi : Φ0 (MvPolynomial.X i) = MvPolynomial.X i * U i := by simp [Φ0]
          rw [hXi, mul_pow, map_mul]
          have hXd : truncMk K a d ((MvPolynomial.X i : MvPolynomial (Fin a) K) ^ d) = 0 := by
            rw [truncMk, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
            exact Ideal.subset_span ⟨i, rfl⟩
          rw [hXd, zero_mul]
        exact hker hg)
  let M : ℕ := a * (d - 1) + 1
  have hord_range : ∀ t : ℕ, ∀ g : MvPolynomial (Fin a) K,
      HasOrderGe g (M - t) → truncMk K a d g ∈ LinearMap.range Φ.toLinearMap := by
    intro t
    induction t with
    | zero =>
      intro g hg
      rw [Nat.sub_zero] at hg
      rw [truncMk_eq_zero_of_hasOrderGe K hg]
      exact Submodule.zero_mem _
    | succ t ih =>
      intro g hg
      by_cases htM : M ≤ t
      · exact ih g (hasOrderGe_mono (by omega) hg)
      · let m : ℕ := M - (t + 1)
        have hm1 : m + 1 = M - t := by omega
        rw [g.as_sum, map_sum]
        refine Submodule.sum_mem _ fun α hα ↦ ?_
        have hα_ge : m ≤ ∑ i : Fin a, α i := hg α hα
        by_cases hgt : m + 1 ≤ ∑ i : Fin a, α i
        · refine ih (MvPolynomial.monomial α (g.coeff α)) ?_
          intro β hβ
          have hβα : β = α := by
            rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_monomial] at hβ
            split_ifs at hβ with heq
            · exact heq.symm
            · exact (hβ rfl).elim
          subst hβα; omega
        · have hdeg_eq : ∑ i : Fin a, α i = m := by omega
          let mon : MvPolynomial (Fin a) K := ∏ i : Fin a, MvPolynomial.X i ^ α i
          have hmon_eq : MvPolynomial.monomial α (g.coeff α) = g.coeff α • mon := by
            rw [show mon = MvPolynomial.monomial α 1 by
              simpa [mon] using prod_X_pow_eq_monomial K (fun i ↦ α i)]
            rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
          rw [hmon_eq, map_smul]
          refine Submodule.smul_mem _ _ ?_
          let P : MvPolynomial (Fin a) K := ∏ i : Fin a, U i ^ α i
          let cα : K := ∏ i : Fin a, (U i).coeff 0 ^ α i
          have hΦ0_mon : Φ0 mon = mon * P := by
            simp only [mon, P, map_prod, map_pow, Φ0, MvPolynomial.aeval_X, mul_pow,
              Finset.prod_mul_distrib]
          have hP0 : P.coeff 0 = cα := by
            have hcc : MvPolynomial.constantCoeff P = cα := by
              simp only [P, cα, map_prod, map_pow, MvPolynomial.constantCoeff_eq]
            rwa [MvPolynomial.constantCoeff_eq] at hcc
          let W : MvPolynomial (Fin a) K := P - MvPolynomial.C cα
          have hW0 : W.coeff 0 = 0 := by
            simp only [W, sub_eq_add_neg, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
              AddMonoidAlgebra.coeff_neg, Finsupp.neg_apply, MvPolynomial.coeff_C, hP0]
            simp
          have hW_ord : HasOrderGe W 1 := hasOrderGe_one_of_coeff_zero hW0
          have hmon_ord : HasOrderGe mon m := by
            intro β hβ
            rw [show mon = MvPolynomial.monomial α 1 by
              simpa [mon] using prod_X_pow_eq_monomial K (fun i ↦ α i),
              MvPolynomial.mem_support_iff, MvPolynomial.coeff_monomial] at hβ
            split_ifs at hβ with heq
            · rw [← heq, hdeg_eq]
            · exact (hβ rfl).elim
          have hrem_ord : HasOrderGe (mon * W) (M - t) := by
            rw [← hm1]; exact hasOrderGe_mul hmon_ord hW_ord
          have hrem_mem : truncMk K a d (mon * W) ∈ LinearMap.range Φ.toLinearMap :=
            ih (mon * W) hrem_ord
          have him_mem : truncMk K a d (Φ0 mon) ∈ LinearMap.range Φ.toLinearMap :=
            ⟨truncMk K a d mon, rfl⟩
          have hdiff : cα • truncMk K a d mon =
              truncMk K a d (Φ0 mon) - truncMk K a d (mon * W) := by
            rw [hΦ0_mon, ← map_sub]
            have halg : mon * P - mon * W = MvPolynomial.C cα * mon := by
              simp only [W]; ring
            rw [halg, map_mul]
            change cα • truncMk K a d mon =
              algebraMap K (TruncPoly K a d) cα * truncMk K a d mon
            rw [Algebra.smul_def]
          have hcα_mem : cα • truncMk K a d mon ∈ LinearMap.range Φ.toLinearMap := by
            rw [hdiff]; exact Submodule.sub_mem _ him_mem hrem_mem
          have hcα_ne : cα ≠ 0 :=
            Finset.prod_ne_zero_iff.mpr fun i _ ↦ pow_ne_zero (α i) (hU0 i)
          have hscaled := Submodule.smul_mem _ cα⁻¹ hcα_mem
          rwa [smul_smul, inv_mul_cancel₀ hcα_ne, one_smul] at hscaled
  have hΦ_surj : Function.Surjective Φ := by
    intro x
    obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective x
    have h0 : HasOrderGe g (M - M) := by rw [Nat.sub_self]; intro _ _; exact Nat.zero_le _
    exact hord_range M g h0
  have hΦ_bij : Function.Bijective Φ :=
    ⟨(LinearMap.injective_iff_surjective (f := Φ.toLinearMap)).mpr hΦ_surj, hΦ_surj⟩
  exact AlgEquiv.ofBijective Φ hΦ_bij

private lemma truncSubstEquiv_truncMk {a d : ℕ}
    (U : Fin a → MvPolynomial (Fin a) K) (hU0 : ∀ i, (U i).coeff 0 ≠ 0)
    (g : MvPolynomial (Fin a) K) :
    truncSubstEquiv (d := d) U hU0 (truncMk K a d g) =
      truncMk K a d (MvPolynomial.aeval (fun i ↦ MvPolynomial.X i * U i) g) :=
  rfl

/-- **Normal Form Lemma 1** (`results/half-spin-oddp-normal-form-note.md` §1, `fbd0a2b`):
1. Multiplying a symmetric operator `f` by any symmetric unit `u` (`u.coeff 0 ≠ 0`) preserves
   its full Jordan type on `Alt_d` for every `d`.
2. Applying an `S_a`-equivariant substitution `y_i ↦ y_i · U_i` (`U_i` having common nonzero
   constant term `c ≠ 0`) preserves the full Jordan type of every symmetric `f` on `Alt_d` for
   every `d`. -/
theorem normal_form_lemma1_unit_and_subst {a : ℕ} :
    (∀ {u f : MvPolynomial (Fin a) K} (hu : u.IsSymmetric) (hf : f.IsSymmetric),
      u.coeff 0 ≠ 0 → ∀ d : ℕ, SameJTOnAlt (hu.mul hf) hf d) ∧
    (∀ (U : Fin a → MvPolynomial (Fin a) K) (c : K) (_hc : c ≠ 0)
      (_hU0 : ∀ i, (U i).coeff 0 = c)
      (hUeq : ∀ (σ : Equiv.Perm (Fin a)) (i : Fin a), rename σ (U i) = U (σ i))
      {f : MvPolynomial (Fin a) K} (hf : f.IsSymmetric) (d : ℕ),
      SameJTOnAlt (aeval_mul_equivariant_isSymmetric U hUeq hf) hf d) := by
  constructor
  · -- Part (1): multiplication by a symmetric unit `u` (`u.coeff 0 ≠ 0`).
    intro u f hu hf hu0 d c
    let M : ℕ := a * (d - 1) + 1
    let c0 : K := u.coeff 0
    let r : MvPolynomial (Fin a) K := -(MvPolynomial.C c0⁻¹ * (u - MvPolynomial.C c0))
    have hr0 : r.coeff 0 = 0 := by
      simp only [r, AddMonoidAlgebra.coeff_neg, Finsupp.neg_apply, MvPolynomial.coeff_C_mul]
      rw [sub_eq_add_neg, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, AddMonoidAlgebra.coeff_neg,
        Finsupp.neg_apply, MvPolynomial.coeff_C]
      simp [c0]
    have hr_ord : HasOrderGe r 1 := hasOrderGe_one_of_coeff_zero hr0
    have hr_sym : r.IsSymmetric := by
      intro σ
      simp only [r, map_neg, map_mul, map_sub, MvPolynomial.rename_C, hu σ]
    let uInv : MvPolynomial (Fin a) K :=
      MvPolynomial.C c0⁻¹ * ∑ k ∈ Finset.range M, r ^ k
    have huInv_sym : uInv.IsSymmetric := by
      intro σ
      simp only [uInv, map_mul, MvPolynomial.rename_C, map_sum, map_pow, hr_sym σ]
    have hu_eq : u = MvPolynomial.C c0 * (1 - r) := by
      have hc0 : c0 ≠ 0 := hu0
      simp only [r, sub_neg_eq_add, mul_add, mul_one, ← mul_assoc, ← map_mul,
        mul_inv_cancel₀ hc0, map_one, one_mul, add_sub_cancel]
    have hprod_eq : u * uInv = 1 - r ^ M := by
      have hc0 : c0 ≠ 0 := hu0
      have hgeom : (1 - r) * (∑ k ∈ Finset.range M, r ^ k) = 1 - r ^ M := by
        simpa [mul_comm] using geom_sum_mul_neg r M
      calc u * uInv
          = MvPolynomial.C c0 * (1 - r) * (MvPolynomial.C c0⁻¹ * ∑ k ∈ Finset.range M, r ^ k) := by
              rw [hu_eq]
        _ = (MvPolynomial.C c0 * MvPolynomial.C c0⁻¹) *
              ((1 - r) * ∑ k ∈ Finset.range M, r ^ k) := by
              ring
        _ = 1 - r ^ M := by rw [← map_mul, mul_inv_cancel₀ hc0, map_one, one_mul, hgeom]
    have htrunc_inv : truncMk K a d u * truncMk K a d uInv = 1 := by
      rw [← map_mul, hprod_eq, map_sub, map_one]
      have hordM : HasOrderGe (r ^ M) M := by
        simpa [Nat.mul_one] using hasOrderGe_pow hr_ord M
      rw [truncMk_eq_zero_of_hasOrderGe K hordM, sub_zero]
    let Uop : Module.End K (AltSpace K a d) := altMulOp K a d hu
    let Uinv : Module.End K (AltSpace K a d) := altMulOp K a d huInv_sym
    let Fop : Module.End K (AltSpace K a d) := altMulOp K a d hf
    have hUF_eq : altMulOp K a d (hu.mul hf) = Uop * Fop := by
      apply LinearMap.ext; intro x; apply Subtype.ext
      change truncMk K a d (u * f) * x.1 = truncMk K a d u * (truncMk K a d f * x.1)
      rw [map_mul, mul_assoc]
    have hcomm : Commute Uop Fop := by
      apply LinearMap.ext; intro x; apply Subtype.ext
      change truncMk K a d u * (truncMk K a d f * x.1) =
        truncMk K a d f * (truncMk K a d u * x.1)
      ring
    have hUinv_mul : Uop * Uinv = 1 := by
      apply LinearMap.ext; intro x; apply Subtype.ext
      change truncMk K a d u * (truncMk K a d uInv * x.1) = x.1
      rw [← mul_assoc, htrunc_inv, one_mul]
    have hrank : ∀ j : ℕ, rankSeq (1 + altMulOp K a d (hu.mul hf)) j =
        rankSeq (1 + altMulOp K a d hf) j := fun j ↦ by
      rw [rankSeq, rankSeq, add_sub_cancel_left, add_sub_cancel_left, hUF_eq]
      change finrank K (LinearMap.range ((Uop * Fop) ^ j)) =
        finrank K (LinearMap.range (Fop ^ j))
      rw [hcomm.mul_pow, Commute.pow_pow hcomm j j]
      have hsurj : LinearMap.range (Uop ^ j) = ⊤ := by
        rw [LinearMap.range_eq_top]
        intro y
        refine ⟨(Uinv ^ j) y, ?_⟩
        have hpow : Uop ^ j * Uinv ^ j = 1 := by
          have hcomm_inv : Commute Uop Uinv := by
            apply LinearMap.ext; intro x; apply Subtype.ext
            change truncMk K a d u * (truncMk K a d uInv * x.1) =
              truncMk K a d uInv * (truncMk K a d u * x.1)
            ring
          rw [← hcomm_inv.mul_pow, hUinv_mul, one_pow]
        change (Uop ^ j * Uinv ^ j) y = y
        rw [hpow]; rfl
      have hrange : LinearMap.range (Fop ^ j * Uop ^ j) = LinearMap.range (Fop ^ j) :=
        LinearMap.range_comp_of_range_eq_top (Fop ^ j) hsurj
      rw [hrange]
    simp only [blockCount, hrank]
  · -- Part (2): `S_a`-equivariant substitution `y_i ↦ y_i · U_i`.
    intro U c hc hU0 hUeq f hf d
    let Φ0 : MvPolynomial (Fin a) K →ₐ[K] MvPolynomial (Fin a) K :=
      MvPolynomial.aeval fun i ↦ MvPolynomial.X i * U i
    let Φ : TruncPoly K a d ≃ₐ[K] TruncPoly K a d :=
      truncSubstEquiv (d := d) U (fun i ↦ by rw [hU0 i]; exact hc)
    have hΦ_mk : ∀ g : MvPolynomial (Fin a) K, Φ (truncMk K a d g) = truncMk K a d (Φ0 g) :=
      fun g ↦ truncSubstEquiv_truncMk U _ g
    have hΦ_perm : ∀ (σ : Equiv.Perm (Fin a)) (x : TruncPoly K a d),
        Φ (permTrunc K a d σ x) = permTrunc K a d σ (Φ x) := by
      intro σ x
      obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective x
      change Φ (truncMk K a d (MvPolynomial.rename σ g)) =
        truncMk K a d (MvPolynomial.rename σ (Φ0 g))
      rw [hΦ_mk]
      congr 1
      have hcomp : Φ0.comp (MvPolynomial.rename σ) = (MvPolynomial.rename σ).comp Φ0 := by
        apply MvPolynomial.algHom_ext; intro i
        simp [Φ0, hUeq σ i]
      exact (AlgHom.congr_fun hcomp g)
    have hΦ_alt : ∀ x : TruncPoly K a d, Φ (altOp K a d x) = altOp K a d (Φ x) := fun x ↦ by
      simp only [altOp, permAlgOp, LinearMap.sum_apply, LinearMap.smul_apply,
        AlgEquiv.toLinearMap_apply, map_sum, map_smul]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      rw [hΦ_perm σ x]
    let Φalt_lin : Module.End K (AltSpace K a d) :=
      Φ.toLinearMap.restrict fun x hx ↦ by
        obtain ⟨y, rfl⟩ := hx
        exact ⟨Φ y, (hΦ_alt y).symm⟩
    have hΦalt_inj : Function.Injective Φalt_lin := fun x y hxy ↦ by
      apply Subtype.ext
      exact Φ.injective (congrArg Subtype.val hxy)
    have hΦalt_surj : Function.Surjective Φalt_lin := by
      rintro ⟨x, ⟨y, rfl⟩⟩
      obtain ⟨z, rfl⟩ := Φ.surjective y
      refine ⟨⟨altOp K a d z, ⟨z, rfl⟩⟩, ?_⟩
      apply Subtype.ext
      exact hΦ_alt z
    let Φalt : AltSpace K a d ≃ₗ[K] AltSpace K a d :=
      LinearEquiv.ofBijective Φalt_lin ⟨hΦalt_inj, hΦalt_surj⟩
    intro k
    refine (OddPBarrier.blockCount_conj' _ _ Φalt (fun x ↦ ?_) k).symm
    apply Subtype.ext
    change Φ (x.1 + truncMk K a d f * x.1) = Φ x.1 + truncMk K a d (Φ0 f) * Φ x.1
    rw [map_add, map_mul, hΦ_mk f]

/-- The ideal `J ⊂ Sym` generated by the power sums `p_k` (`k ≥ 1`). -/
noncomputable def powerSumIdeal (K : Type*) [Field K] (a : ℕ) :
    Ideal (MvPolynomial.symmetricSubalgebra (Fin a) K) :=
  Ideal.span (Set.range fun k : ℕ ↦
    (⟨MvPolynomial.psum (Fin a) K (k + 1), MvPolynomial.psum_isSymmetric (Fin a) K (k + 1)⟩ :
      MvPolynomial.symmetricSubalgebra (Fin a) K))

/-- The ideal `J_e ⊂ Sym` generated by the elementary symmetric polynomials `e_k` with `p ∤ k`. -/
noncomputable def nonPrimeEsymmIdeal (K : Type*) [Field K] (p a : ℕ) :
    Ideal (MvPolynomial.symmetricSubalgebra (Fin a) K) :=
  Ideal.span {x : MvPolynomial.symmetricSubalgebra (Fin a) K |
    ∃ k : ℕ, 1 ≤ k ∧ ¬ p ∣ k ∧ x.1 = MvPolynomial.esymm (Fin a) K k}

/-- Every monomial `monomial m r` in the `e_1, …, e_a` coordinates maps under `esymmAlgEquiv` to a
homogeneous polynomial of weighted degree `∑ i : Fin a, (i.1 + 1) * m i`. -/
private lemma isHomogeneous_esymmAlgEquiv_monomial {a : ℕ} (m : Fin a →₀ ℕ) (r : K) :
    ((MvPolynomial.esymmAlgEquiv (Fin a) K (Fintype.card_fin a)
      (MvPolynomial.monomial m r)).1).IsHomogeneous (∑ i : Fin a, (i.1 + 1) * m i) := by
  have hmon : MvPolynomial.monomial m r =
      MvPolynomial.C r * ∏ i : Fin a, MvPolynomial.X i ^ m i := by
    rw [prod_X_pow_eq_monomial K (fun i ↦ m i)]
    have hfun : (Finsupp.equivFunOnFinite.symm fun i ↦ m i) = m := by ext i; rfl
    rw [hfun, MvPolynomial.C_mul_monomial, mul_one]
  rw [hmon, map_mul, map_prod]
  have heval : (MvPolynomial.esymmAlgEquiv (Fin a) K (Fintype.card_fin a) (MvPolynomial.C r) *
      ∏ i : Fin a, MvPolynomial.esymmAlgEquiv (Fin a) K (Fintype.card_fin a)
        (MvPolynomial.X i ^ m i)).1 =
      MvPolynomial.C r * ∏ i : Fin a, (MvPolynomial.esymm (Fin a) K (i.1 + 1)) ^ m i := by
    simp [MvPolynomial.esymmAlgEquiv_apply, MvPolynomial.esymmAlgHom]
  rw [heval]
  refine MvPolynomial.IsHomogeneous.C_mul ?_ r
  refine MvPolynomial.IsHomogeneous.prod _ _ _ fun i _ ↦ ?_
  simpa [Nat.mul_comm] using (isHomogeneous_esymm_fin (K := K) a (i.1 + 1)).pow (m i)

/-- **Master weighted-degree lemma**: if `z ∈ Sym` is homogeneous of degree `N`, then every monomial
`m` in the support of `(esymmAlgEquiv.symm z)` has weighted degree `∑ i, (i.1 + 1) * m i = N`. -/
private lemma esymmAlgEquiv_symm_support_weightedDeg {a N : ℕ}
    (z : MvPolynomial.symmetricSubalgebra (Fin a) K) (hz : z.1.IsHomogeneous N) :
    ∀ m ∈ ((MvPolynomial.esymmAlgEquiv (Fin a) K (Fintype.card_fin a)).symm z).support,
      ∑ i : Fin a, (i.1 + 1) * m i = N := by
  let eAlg := MvPolynomial.esymmAlgEquiv (Fin a) K (Fintype.card_fin a)
  let P : MvPolynomial (Fin a) K := eAlg.symm z
  let wdeg : (Fin a →₀ ℕ) → ℕ := fun m ↦ ∑ i : Fin a, (i.1 + 1) * m i
  let piece (d : ℕ) : MvPolynomial (Fin a) K :=
    ∑ m ∈ P.support with wdeg m = d, MvPolynomial.monomial m (P.coeff m)
  have hpiece_hom : ∀ d : ℕ, ((eAlg (piece d)).1).IsHomogeneous d := fun d ↦ by
    simp only [piece, map_sum, AddSubmonoidClass.coe_finsetSum]
    refine MvPolynomial.IsHomogeneous.sum _ _ _ fun m hm ↦ ?_
    have hw : wdeg m = d := (Finset.mem_filter.mp hm).2
    rw [← hw]
    exact isHomogeneous_esymmAlgEquiv_monomial m (P.coeff m)
  let D : ℕ := P.support.sup wdeg
  have hP_sum : P = ∑ d ∈ Finset.range (D + 1), piece d := by
    rw [P.as_sum]
    symm
    refine Finset.sum_fiberwise_of_maps_to (fun m hm ↦ ?_) _
    rw [Finset.mem_range]
    exact Nat.lt_succ_of_le (Finset.le_sup (f := wdeg) hm)
  have hz_sum : z.1 = ∑ d ∈ Finset.range (D + 1), (eAlg (piece d)).1 := by
    have h1 : z = eAlg P := (eAlg.apply_symm_apply z).symm
    rw [h1, hP_sum, map_sum, AddSubmonoidClass.coe_finsetSum]
  intro m hm
  by_contra hne
  have hne' : wdeg m ≠ N := hne
  have hle : wdeg m ≤ D := Finset.le_sup (f := wdeg) hm
  have hcomp_lhs : MvPolynomial.homogeneousComponent (wdeg m) z.1 = 0 := by
    rw [MvPolynomial.homogeneousComponent_of_mem hz]
    simp [hne']
  have hcomp_rhs : MvPolynomial.homogeneousComponent (wdeg m) z.1 = (eAlg (piece (wdeg m))).1 := by
    rw [hz_sum, map_sum, Finset.sum_eq_single (wdeg m)]
    · exact MvPolynomial.homogeneousComponent_eq_self (hpiece_hom (wdeg m))
    · intro d _ hd
      rw [MvPolynomial.homogeneousComponent_of_mem (hpiece_hom d)]
      simp [Ne.symm hd]
    · intro hnot
      exact (hnot (Finset.mem_range.mpr (Nat.lt_succ_of_le hle))).elim
  have hpiece_zero : piece (wdeg m) = 0 := by
    apply eAlg.injective
    apply Subtype.ext
    rw [map_zero, ZeroMemClass.coe_zero, ← hcomp_rhs, hcomp_lhs]
  have hcoeff : (piece (wdeg m)).coeff m = P.coeff m := by
    simp only [piece, MvPolynomial.coeff_sum]
    rw [Finset.sum_eq_single m]
    · simp
    · intro m' _ hm'
      rw [MvPolynomial.coeff_monomial]; simp [hm']
    · intro hnot
      exact (hnot (Finset.mem_filter.mpr ⟨hm, rfl⟩)).elim
  rw [hpiece_zero, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hcoeff
  exact (MvPolynomial.mem_support_iff.mp hm) hcoeff.symm

/-- The projection `Sym →ₐ[K] K[e_{mp}]` killing every `e_k` with `p ∤ k`. -/
private noncomputable def primeEsymmProj (p a : ℕ) :
    MvPolynomial.symmetricSubalgebra (Fin a) K →ₐ[K]
      MvPolynomial {i : Fin a // p ∣ i.1 + 1} K :=
  (MvPolynomial.aeval fun i : Fin a ↦
    if h : p ∣ i.1 + 1 then (MvPolynomial.X ⟨i, h⟩ : MvPolynomial {i : Fin a // p ∣ i.1 + 1} K)
    else 0).comp (MvPolynomial.esymmAlgEquiv (Fin a) K (Fintype.card_fin a)).symm.toAlgHom

/-- Every monomial in `MvPolynomial (Fin a) K` containing a variable `i` with `p ∤ i + 1` maps into
`nonPrimeEsymmIdeal K p a` under `esymmAlgEquiv`. -/
private lemma esymmAlgEquiv_monomial_mem_nonPrimeEsymmIdeal (p a : ℕ) (m : Fin a →₀ ℕ) (r : K)
    {i : Fin a} (hi_mem : i ∈ m.support) (hndvd : ¬ p ∣ i.1 + 1) :
    MvPolynomial.esymmAlgEquiv (Fin a) K (Fintype.card_fin a) (MvPolynomial.monomial m r) ∈
      nonPrimeEsymmIdeal K p a := by
  have hpos : 1 ≤ m i := Nat.succ_le_of_lt (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi_mem))
  have hsplit : m = (m - Finsupp.single i 1) + Finsupp.single i 1 := by
    ext j
    simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
    by_cases hj : i = j
    · subst hj; simp only [↓reduceIte]; omega
    · simp [hj]
  have hmul : MvPolynomial.monomial m r =
      MvPolynomial.monomial (m - Finsupp.single i 1) r * MvPolynomial.X i := by
    rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one, ← hsplit]
  rw [hmul, map_mul]
  refine Ideal.mul_mem_left _ _ (Ideal.subset_span ?_)
  exact ⟨i.1 + 1, Nat.succ_le_succ (Nat.zero_le _), hndvd, by simp [MvPolynomial.esymmAlgHom]⟩

/-- The kernel of `primeEsymmProj` equals `nonPrimeEsymmIdeal K p a`. -/
private lemma ker_primeEsymmProj_eq (p a : ℕ) :
    RingHom.ker (primeEsymmProj (K := K) p a).toRingHom = nonPrimeEsymmIdeal K p a := by
  let eAlg := MvPolynomial.esymmAlgEquiv (Fin a) K (Fintype.card_fin a)
  let π0 : MvPolynomial (Fin a) K →ₐ[K] MvPolynomial {i : Fin a // p ∣ i.1 + 1} K :=
    MvPolynomial.aeval fun i : Fin a ↦
      if h : p ∣ i.1 + 1 then (MvPolynomial.X ⟨i, h⟩ : MvPolynomial {i : Fin a // p ∣ i.1 + 1} K)
      else 0
  apply le_antisymm
  · intro z hz
    rw [RingHom.mem_ker] at hz
    let P : MvPolynomial (Fin a) K := eAlg.symm z
    have hπP : π0 P = 0 := hz
    have hP_div : ∀ m ∈ P.support, ∃ i ∈ m.support, ¬ p ∣ i.1 + 1 := by
      intro m hm
      by_contra hall
      push Not at hall
      let m' : {i : Fin a // p ∣ i.1 + 1} →₀ ℕ :=
        Finsupp.equivFunOnFinite.symm fun j ↦ m j.1
      have hterm : ∀ n ∈ P.support,
          (π0 (MvPolynomial.monomial n (P.coeff n))).coeff m' =
            if n = m then P.coeff m else 0 := fun n _ ↦ by
        by_cases hndiv : ∀ i ∈ n.support, p ∣ i.1 + 1
        · have hmon : MvPolynomial.monomial n (P.coeff n) =
              MvPolynomial.C (P.coeff n) * ∏ i : Fin a, MvPolynomial.X i ^ n i := by
            rw [prod_X_pow_eq_monomial K (fun i ↦ n i)]
            have hfun : (Finsupp.equivFunOnFinite.symm fun i ↦ n i) = n := by ext i; rfl
            rw [hfun, MvPolynomial.C_mul_monomial, mul_one]
          have hπn : π0 (MvPolynomial.monomial n (P.coeff n)) =
              MvPolynomial.monomial
                (Finsupp.equivFunOnFinite.symm fun j : {i : Fin a // p ∣ i.1 + 1} ↦ n j.1)
                (P.coeff n) := by
            rw [hmon, map_mul, map_prod, MvPolynomial.aeval_C]
            have hprod_eq : (∏ i : Fin a, π0 (MvPolynomial.X i ^ n i)) =
                ∏ j : {i : Fin a // p ∣ i.1 + 1}, MvPolynomial.X j ^ n j.1 := by
              rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ
                (fun i : Fin a ↦ p ∣ i.1 + 1)]
              have hrest : (∏ i ∈ Finset.univ.filter (fun i : Fin a ↦ ¬ p ∣ i.1 + 1),
                  π0 (MvPolynomial.X i ^ n i)) = 1 :=
                Finset.prod_eq_one fun i hi ↦ by
                  have hnd : ¬ p ∣ i.1 + 1 := (Finset.mem_filter.mp hi).2
                  have hni0 : n i = 0 := by
                    by_contra hne
                    exact hnd (hndiv i (Finsupp.mem_support_iff.mpr hne))
                  rw [hni0, pow_zero, map_one]
              rw [hrest, mul_one]
              refine Finset.prod_bij (fun i hi ↦ ⟨i, (Finset.mem_filter.mp hi).2⟩)
                (fun _ _ ↦ Finset.mem_univ _)
                (fun _ _ _ _ h ↦ congrArg Subtype.val h)
                (fun j _ ↦ ⟨j.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩, rfl⟩)
                (fun i hi ↦ by
                  have hd : p ∣ i.1 + 1 := (Finset.mem_filter.mp hi).2
                  simp [π0, hd])
            rw [hprod_eq]
            have hmon2 : (∏ j : {i : Fin a // p ∣ i.1 + 1},
                (MvPolynomial.X j : MvPolynomial {i : Fin a // p ∣ i.1 + 1} K) ^ n j.1) =
                MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun j ↦ n j.1) 1 := by
              have haux : ∀ s : Finset {i : Fin a // p ∣ i.1 + 1},
                  (∏ j ∈ s,
                      (MvPolynomial.X j : MvPolynomial {i : Fin a // p ∣ i.1 + 1} K) ^ n j.1) =
                    MvPolynomial.monomial (∑ j ∈ s, Finsupp.single j (n j.1)) 1 := fun s ↦ by
                induction s using Finset.cons_induction with
                | empty => simp
                | cons j t hjt ih =>
                  rw [Finset.prod_cons, Finset.sum_cons, ih, MvPolynomial.X_pow_eq_monomial,
                    MvPolynomial.monomial_mul_monomial, one_mul]
              rw [haux Finset.univ]
              have hsum : (∑ j : {i : Fin a // p ∣ i.1 + 1}, Finsupp.single j (n j.1)) =
                  Finsupp.equivFunOnFinite.symm fun j ↦ n j.1 := by
                ext j; simp [Finsupp.finsetSum_apply, Finsupp.single_apply]
              rw [hsum]
            rw [hmon2, MvPolynomial.algebraMap_eq, MvPolynomial.C_mul_monomial, mul_one]
          rw [hπn, MvPolynomial.coeff_monomial]
          by_cases hnm : n = m
          · subst hnm; simp [m']
          · have hne' : (Finsupp.equivFunOnFinite.symm fun j : {i : Fin a // p ∣ i.1 + 1} ↦
                n j.1) ≠ m' := by
              intro heq; apply hnm; ext i
              by_cases hd : p ∣ i.1 + 1
              · have := congrArg (fun f : {i : Fin a // p ∣ i.1 + 1} →₀ ℕ ↦ f ⟨i, hd⟩) heq
                simpa [m'] using this
              · have hn0 : n i = 0 := by
                  by_contra hne; exact hd (hndiv i (Finsupp.mem_support_iff.mpr hne))
                have hm0 : m i = 0 := by
                  by_contra hne; exact hd (hall i (Finsupp.mem_support_iff.mpr hne))
                rw [hn0, hm0]
            simp [hnm, hne']
        · push Not at hndiv
          obtain ⟨i, hi_supp, hi_nd⟩ := hndiv
          have hpos : 1 ≤ n i :=
            Nat.succ_le_of_lt (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi_supp))
          have hsplit : n = (n - Finsupp.single i 1) + Finsupp.single i 1 := by
            ext j; simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
            by_cases hj : i = j
            · subst hj; simp only [↓reduceIte]; omega
            · simp [hj]
          have hmul : MvPolynomial.monomial n (P.coeff n) =
              MvPolynomial.monomial (n - Finsupp.single i 1) (P.coeff n) * MvPolynomial.X i := by
            rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one, ← hsplit]
          have hπ0 : π0 (MvPolynomial.monomial n (P.coeff n)) = 0 := by
            rw [hmul, map_mul]; simp [π0, hi_nd]
          have hnm : n ≠ m := fun h ↦ hi_nd (hall i (h ▸ hi_supp))
          rw [hπ0, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]; simp [hnm]
      have h0 : (π0 P).coeff m' = 0 := by
        rw [hπP, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
      rw [P.as_sum, map_sum, MvPolynomial.coeff_sum] at h0
      rw [Finset.sum_congr rfl hterm] at h0
      simp only [Finset.sum_ite_eq', hm, ↓reduceIte] at h0
      exact (MvPolynomial.mem_support_iff.mp hm) h0
    have hz_eq : z = eAlg P := (eAlg.apply_symm_apply z).symm
    rw [hz_eq, P.as_sum, map_sum]
    refine Ideal.sum_mem _ fun m hm ↦ ?_
    obtain ⟨i, hi_supp, hi_nd⟩ := hP_div m hm
    exact esymmAlgEquiv_monomial_mem_nonPrimeEsymmIdeal p a m (P.coeff m) hi_supp hi_nd
  · rw [nonPrimeEsymmIdeal, Ideal.span_le]
    rintro x ⟨k, hk1, hndvd, hxk⟩
    rw [SetLike.mem_coe, RingHom.mem_ker]
    change π0 (eAlg.symm x) = 0
    by_cases hka : k ≤ a
    · let i : Fin a := ⟨k - 1, by omega⟩
      have hi1 : i.1 + 1 = k := by simp [i]; omega
      have hx_eq : x = ⟨MvPolynomial.esymm (Fin a) K (i.1 + 1),
          MvPolynomial.esymm_isSymmetric (Fin a) K (i.1 + 1)⟩ := by
        apply Subtype.ext; rw [hxk, hi1]
      rw [hx_eq, MvPolynomial.esymmAlgEquiv_symm_apply]
      have hnd' : ¬ p ∣ i.1 + 1 := by rwa [hi1]
      simp [π0, hnd']
    · have hx0 : x = 0 := by
        apply Subtype.ext
        rw [hxk, ZeroMemClass.coe_zero, MvPolynomial.esymm]
        have hemp : (Finset.univ : Finset (Fin a)).powersetCard k = ∅ := by
          rw [Finset.powersetCard_eq_empty]
          simp; omega
        rw [hemp, Finset.sum_empty]
      rw [hx0, map_zero, map_zero]

/-- **Normal Form Lemma 2** (`results/half-spin-oddp-normal-form-note.md` §1, `fbd0a2b`):
over any field `K` of characteristic `p` (`p` prime), the power-sum ideal `J` equals
`(e_k : p ∤ k)`, and `Sym ⧸ J` is isomorphic to the polynomial ring on `{e_{mp} : 1 ≤ mp ≤ a}`. -/
theorem normal_form_lemma2_powerSumIdeal (p : ℕ) [Fact p.Prime] [CharP K p] (a : ℕ) :
    powerSumIdeal K a = nonPrimeEsymmIdeal K p a ∧
    Nonempty ((MvPolynomial.symmetricSubalgebra (Fin a) K ⧸ powerSumIdeal K a) ≃ₐ[K]
      MvPolynomial {i : Fin a // p ∣ i.1 + 1} K) := by
  have hp : p.Prime := Fact.out
  let π := primeEsymmProj (K := K) p a
  have hker : RingHom.ker π.toRingHom = nonPrimeEsymmIdeal K p a := ker_primeEsymmProj_eq p a
  have hsurj : Function.Surjective π := by
    let ι : MvPolynomial {i : Fin a // p ∣ i.1 + 1} K →ₐ[K]
        MvPolynomial.symmetricSubalgebra (Fin a) K :=
      MvPolynomial.aeval fun j ↦
        ⟨MvPolynomial.esymm (Fin a) K (j.1.1 + 1),
          MvPolynomial.esymm_isSymmetric (Fin a) K (j.1.1 + 1)⟩
    have hcomp : π.comp ι = AlgHom.id K _ := by
      apply MvPolynomial.algHom_ext; intro j
      simp only [AlgHom.comp_apply, AlgHom.id_apply, ι, MvPolynomial.aeval_X, π, primeEsymmProj]
      have hsym := MvPolynomial.esymmAlgEquiv_symm_apply (R := K) (Fintype.card_fin a) j.1
      change (MvPolynomial.aeval fun i : Fin a ↦
        if h : p ∣ i.1 + 1 then (MvPolynomial.X ⟨i, h⟩ : MvPolynomial {i : Fin a // p ∣ i.1 + 1} K)
        else 0) ((MvPolynomial.esymmAlgEquiv (Fin a) K (Fintype.card_fin a)).symm
          ⟨MvPolynomial.esymm (Fin a) K (j.1 + 1), _⟩) = MvPolynomial.X j
      rw [hsym, MvPolynomial.aeval_X]
      simp [j.2]
    intro y
    exact ⟨ι y, AlgHom.congr_fun hcomp y⟩
  -- Step 1: `nonPrimeEsymmIdeal K p a ≤ powerSumIdeal K a` via Newton's identity.
  have hJe_le_J : nonPrimeEsymmIdeal K p a ≤ powerSumIdeal K a := by
    rw [nonPrimeEsymmIdeal, Ideal.span_le]
    rintro x ⟨k, hk1, hndvd, hxk⟩
    have hnewt := MvPolynomial.mul_esymm_eq_sum (Fin a) K k
    have hksym : ((k : ℕ) : MvPolynomial.symmetricSubalgebra (Fin a) K) * x ∈
        powerSumIdeal K a := by
      have hlhs : ((k : ℕ) : MvPolynomial.symmetricSubalgebra (Fin a) K) * x =
          ((-1 : MvPolynomial.symmetricSubalgebra (Fin a) K) ^ (k + 1)) *
            ∑ ab ∈ Finset.antidiagonal k with ab.1 < k,
              ((-1 : MvPolynomial.symmetricSubalgebra (Fin a) K) ^ ab.1) *
                ⟨MvPolynomial.esymm (Fin a) K ab.1, MvPolynomial.esymm_isSymmetric _ _ _⟩ *
                ⟨MvPolynomial.psum (Fin a) K ab.2, MvPolynomial.psum_isSymmetric _ _ _⟩ := by
        apply Subtype.ext
        simpa [hxk, AddSubmonoidClass.coe_finsetSum] using hnewt
      rw [hlhs]
      refine Ideal.mul_mem_left _ _ (Ideal.sum_mem _ fun ab hab ↦ ?_)
      have hab_eq : ab.1 + ab.2 = k := Finset.mem_antidiagonal.mp (Finset.mem_filter.mp hab).1
      have hab_lt : ab.1 < k := (Finset.mem_filter.mp hab).2
      have hab2_pos : 1 ≤ ab.2 := by omega
      refine Ideal.mul_mem_left _ _ (Ideal.subset_span ?_)
      refine ⟨ab.2 - 1, ?_⟩
      apply Subtype.ext
      change MvPolynomial.psum (Fin a) K (ab.2 - 1 + 1) = MvPolynomial.psum (Fin a) K ab.2
      rw [Nat.sub_add_cancel hab2_pos]
    have hk_ne : (k : K) ≠ 0 := by
      intro h0
      exact hndvd ((CharP.cast_eq_zero_iff K p k).mp h0)
    have hmul : algebraMap K (MvPolynomial.symmetricSubalgebra (Fin a) K) (k : K)⁻¹ *
        (((k : ℕ) : MvPolynomial.symmetricSubalgebra (Fin a) K) * x) = x := by
      apply Subtype.ext
      change MvPolynomial.C (k : K)⁻¹ *
          (((k : ℕ) : MvPolynomial (Fin a) K) * x.1) = x.1
      rw [← map_natCast MvPolynomial.C k, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hk_ne, map_one,
        one_mul]
    rw [← hmul]
    exact Ideal.mul_mem_left _ _ hksym
  -- Step 2: `powerSumIdeal K a ≤ nonPrimeEsymmIdeal K p a` via strong induction on `k`.
  have hpsum_mem : ∀ k : ℕ, 1 ≤ k →
      (⟨MvPolynomial.psum (Fin a) K k, MvPolynomial.psum_isSymmetric (Fin a) K k⟩ :
        MvPolynomial.symmetricSubalgebra (Fin a) K) ∈ nonPrimeEsymmIdeal K p a := by
    intro k
    refine Nat.strongRecOn k fun k ih hk1 ↦ ?_
    rw [← hker, RingHom.mem_ker]
    by_cases hpk : p ∣ k
    · obtain ⟨m, rfl⟩ := hpk
      have hm1 : 1 ≤ m := by
        rcases Nat.eq_zero_or_pos m with rfl | hpos
        · simp at hk1
        · exact hpos
      have hm_lt : m < p * m := lt_mul_of_one_lt_left hm1 hp.one_lt
      have hpow : (⟨MvPolynomial.psum (Fin a) K (p * m),
            MvPolynomial.psum_isSymmetric (Fin a) K (p * m)⟩ :
          MvPolynomial.symmetricSubalgebra (Fin a) K) =
          (⟨MvPolynomial.psum (Fin a) K m, MvPolynomial.psum_isSymmetric (Fin a) K m⟩ :
            MvPolynomial.symmetricSubalgebra (Fin a) K) ^ p := by
        apply Subtype.ext
        change MvPolynomial.psum (Fin a) K (p * m) = (MvPolynomial.psum (Fin a) K m) ^ p
        rw [MvPolynomial.psum, MvPolynomial.psum]
        have hfrob : (∑ i : Fin a, (MvPolynomial.X i : MvPolynomial (Fin a) K) ^ m) ^ p =
            ∑ i : Fin a, ((MvPolynomial.X i : MvPolynomial (Fin a) K) ^ m) ^ p := by
          have := map_sum (frobenius (MvPolynomial (Fin a) K) p)
            (fun i : Fin a ↦ (MvPolynomial.X i : MvPolynomial (Fin a) K) ^ m) Finset.univ
          simpa only [frobenius_def] using this
        rw [hfrob]
        refine Finset.sum_congr rfl fun i _ ↦ by rw [← pow_mul, mul_comm]
      rw [hpow, map_pow]
      have ihm : π ⟨MvPolynomial.psum (Fin a) K m, MvPolynomial.psum_isSymmetric (Fin a) K m⟩ = 0 :=
        by
          have hmem := ih m hm_lt hm1
          rw [← hker, RingHom.mem_ker] at hmem
          exact hmem
      change π ⟨MvPolynomial.psum (Fin a) K m, MvPolynomial.psum_isSymmetric (Fin a) K m⟩ ^ p = 0
      rw [ihm, zero_pow hp.ne_zero]
    · -- `¬ p ∣ k`: every monomial in `eAlg.symm p_k` has weighted degree `k`,
      -- so it contains a variable `i` with `p ∤ i + 1`.
      have hmem_Je : (⟨MvPolynomial.psum (Fin a) K k, MvPolynomial.psum_isSymmetric (Fin a) K k⟩ :
          MvPolynomial.symmetricSubalgebra (Fin a) K) ∈ nonPrimeEsymmIdeal K p a := by
        let eAlg := MvPolynomial.esymmAlgEquiv (Fin a) K (Fintype.card_fin a)
        let z : MvPolynomial.symmetricSubalgebra (Fin a) K :=
          ⟨MvPolynomial.psum (Fin a) K k, MvPolynomial.psum_isSymmetric (Fin a) K k⟩
        let P := eAlg.symm z
        have hz_eq : z = eAlg P := (eAlg.apply_symm_apply z).symm
        change z ∈ nonPrimeEsymmIdeal K p a
        rw [hz_eq, P.as_sum, map_sum]
        refine Ideal.sum_mem _ fun m hm ↦ ?_
        have hw := esymmAlgEquiv_symm_support_weightedDeg z (isHomogeneous_psum_fin a k) m hm
        have hex : ∃ i ∈ m.support, ¬ p ∣ i.1 + 1 := by
          by_contra hall
          push Not at hall
          apply hpk
          rw [← hw]
          refine Finset.dvd_sum fun i _ ↦ ?_
          by_cases hmi : m i = 0
          · simp [hmi]
          · exact dvd_mul_of_dvd_left (hall i (Finsupp.mem_support_iff.mpr hmi)) _
        obtain ⟨i, hi_supp, hi_nd⟩ := hex
        exact esymmAlgEquiv_monomial_mem_nonPrimeEsymmIdeal p a m (P.coeff m) hi_supp hi_nd
      rw [← hker, RingHom.mem_ker] at hmem_Je
      exact hmem_Je
  have hJ_le_Je : powerSumIdeal K a ≤ nonPrimeEsymmIdeal K p a := by
    rw [powerSumIdeal, Ideal.span_le]
    rintro _ ⟨k, rfl⟩
    exact hpsum_mem (k + 1) (Nat.succ_le_succ (Nat.zero_le _))
  have hEq : powerSumIdeal K a = nonPrimeEsymmIdeal K p a := le_antisymm hJ_le_Je hJe_le_J
  refine ⟨hEq, ?_⟩
  have hkerJ : RingHom.ker π.toRingHom = powerSumIdeal K a := hker.trans hEq.symm
  let e1 : (MvPolynomial.symmetricSubalgebra (Fin a) K ⧸ powerSumIdeal K a) ≃ₐ[K]
      (MvPolynomial.symmetricSubalgebra (Fin a) K ⧸ RingHom.ker π.toRingHom) :=
    Ideal.quotientEquivAlgOfEq K hkerJ.symm
  exact ⟨e1.trans (Ideal.quotientKerAlgEquivOfSurjective hsurj)⟩

/-- Helper: symmetry of `MvPolynomial.homogeneousComponent N g` when `g` is symmetric. -/
private lemma homogeneousComponent_isSymmetric {a : ℕ} (N : ℕ) {g : MvPolynomial (Fin a) K}
    (hg : g.IsSymmetric) : (MvPolynomial.homogeneousComponent N g).IsSymmetric := by
  have hcomm : ∀ (σ : Equiv.Perm (Fin a)) (f : MvPolynomial (Fin a) K),
      MvPolynomial.rename σ (MvPolynomial.homogeneousComponent N f) =
        MvPolynomial.homogeneousComponent N (MvPolynomial.rename σ f) := by
    intro σ f
    rw [f.as_sum, map_sum, map_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hdeg_map : (Finsupp.mapDomain σ m).degree = m.degree := by
      have h1 : ∀ f : Fin a →₀ ℕ, f.degree = ∑ i : Fin a, f i := fun f ↦ by
        rw [Finsupp.degree_apply, Finset.sum_subset (Finset.subset_univ _)]
        intro i _ hi; exact Finsupp.notMem_support_iff.mp hi
      rw [h1, h1]
      refine (Fintype.sum_equiv σ _ _ fun i ↦ ?_).symm
      rw [Finsupp.mapDomain_equiv_apply, Equiv.symm_apply_apply]
    have hhom1 : (MvPolynomial.monomial m (f.coeff m)).IsHomogeneous m.degree :=
      MvPolynomial.isHomogeneous_monomial (R := K) (r := f.coeff m) rfl
    have hhom2 : (MvPolynomial.monomial (Finsupp.mapDomain σ m) (f.coeff m)).IsHomogeneous
        m.degree :=
      MvPolynomial.isHomogeneous_monomial (R := K) (r := f.coeff m) hdeg_map
    rw [MvPolynomial.rename_monomial, MvPolynomial.homogeneousComponent_of_mem hhom1,
      MvPolynomial.homogeneousComponent_of_mem hhom2]
    split_ifs
    · rw [MvPolynomial.rename_monomial]
    · rw [map_zero]
  intro σ
  rw [hcomm σ g, hg σ]

/-- Every polynomial of order `≥ N + 1` has zero degree-`N` homogeneous component. -/
private lemma homogeneousComponent_eq_zero_of_hasOrderGe_succ {a N : ℕ}
    {g : MvPolynomial (Fin a) K} (hg : HasOrderGe g (N + 1)) :
    MvPolynomial.homogeneousComponent N g = 0 := by
  refine MvPolynomial.homogeneousComponent_eq_zero' N g fun m hm ↦ ?_
  have hge := hg m hm
  have hdeg : m.degree = ∑ i : Fin a, m i := by
    rw [Finsupp.degree_apply, Finset.sum_subset (Finset.subset_univ _)]
    intro i _ hi; exact Finsupp.notMem_support_iff.mp hi
  omega

/-- If `HasOrderGe g N` and `homogeneousComponent N g = 0`, then `HasOrderGe g (N + 1)`. -/
private lemma hasOrderGe_succ_of_homogeneousComponent_eq_zero {a N : ℕ}
    {g : MvPolynomial (Fin a) K} (hg : HasOrderGe g N)
    (h0 : MvPolynomial.homogeneousComponent N g = 0) :
    HasOrderGe g (N + 1) := by
  intro m hm
  have hge := hg m hm
  have hdeg : m.degree = ∑ i : Fin a, m i := by
    rw [Finsupp.degree_apply, Finset.sum_subset (Finset.subset_univ _)]
    intro i _ hi; exact Finsupp.notMem_support_iff.mp hi
  by_contra hlt
  have heq : m.degree = N := by omega
  have hcoeff : (MvPolynomial.homogeneousComponent N g).coeff m = g.coeff m := by
    rw [MvPolynomial.coeff_homogeneousComponent]; simp [heq]
  rw [h0, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hcoeff
  exact (MvPolynomial.mem_support_iff.mp hm) hcoeff.symm

/-- Scaling every variable `X i ↦ X i * s` multiplies a degree-`m` homogeneous polynomial
by `s ^ m`. -/
private lemma aeval_X_mul_const_of_isHomogeneous {a m : ℕ}
    (s : MvPolynomial (Fin a) K) {h : MvPolynomial (Fin a) K} (hh : h.IsHomogeneous m) :
    MvPolynomial.aeval (fun i ↦ MvPolynomial.X i * s) h = s ^ m * h := by
  rw [h.as_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α hα ↦ ?_
  have hw : Finsupp.weight 1 α = m := hh (MvPolynomial.mem_support_iff.mp hα)
  have hsum : ∑ i : Fin a, α i = m := by
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp)] at hw
    simpa using hw
  have hmon : MvPolynomial.monomial α (h.coeff α) =
      MvPolynomial.C (h.coeff α) * ∏ i : Fin a, MvPolynomial.X i ^ α i := by
    rw [prod_X_pow_eq_monomial K (fun i ↦ α i)]
    have hfun : (Finsupp.equivFunOnFinite.symm fun i ↦ α i) = α := by ext i; rfl
    rw [hfun, MvPolynomial.C_mul_monomial, mul_one]
  rw [hmon, map_mul, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, map_prod]
  simp only [map_pow, MvPolynomial.aeval_X, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, hsum]
  ring

/-- General order bound for `aeval (fun i ↦ X i * U i) g - g` when `U i - 1` has order `≥ M`. -/
private lemma hasOrderGe_aeval_X_mul_sub {a D M : ℕ}
    (U : Fin a → MvPolynomial (Fin a) K) (hU : ∀ i, HasOrderGe (U i - 1) M)
    {g : MvPolynomial (Fin a) K} (hg : HasOrderGe g D) :
    HasOrderGe (MvPolynomial.aeval (fun i ↦ MvPolynomial.X i * U i) g - g) (D + M) := by
  have hmul_one : ∀ {A B : MvPolynomial (Fin a) K},
      HasOrderGe (A - 1) M → HasOrderGe (B - 1) M → HasOrderGe (A * B - 1) M := by
    intro A B hA hB
    have hsplit : A * B - 1 = (A - 1) * B + (B - 1) := by ring
    rw [hsplit]
    have hB0 : HasOrderGe B 0 := fun _ _ ↦ Nat.zero_le _
    exact hasOrderGe_add (by simpa using hasOrderGe_mul hA hB0) hB
  have hpow_one : ∀ (i : Fin a) (k : ℕ), HasOrderGe (U i ^ k - 1) M := fun i k ↦ by
    induction k with
    | zero => simp [hasOrderGe_zero]
    | succ k ih =>
      rw [pow_succ]
      exact hmul_one ih (hU i)
  have hprod_one : ∀ (α : Fin a →₀ ℕ), HasOrderGe ((∏ i : Fin a, U i ^ α i) - 1) M := fun α ↦ by
    have haux : ∀ s : Finset (Fin a), HasOrderGe ((∏ i ∈ s, U i ^ α i) - 1) M := fun s ↦ by
      classical
      induction s using Finset.induction_on with
      | empty => simp [hasOrderGe_zero]
      | insert i t hit ih =>
        rw [Finset.prod_insert hit]
        exact hmul_one (hpow_one i (α i)) ih
    exact haux Finset.univ
  have hdiff : MvPolynomial.aeval (fun i ↦ MvPolynomial.X i * U i) g - g =
      ∑ α ∈ g.support, MvPolynomial.monomial α (g.coeff α) * ((∏ i : Fin a, U i ^ α i) - 1) := by
    conv_lhs => rw [g.as_sum, map_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    have hmon : MvPolynomial.monomial α (g.coeff α) =
        MvPolynomial.C (g.coeff α) * ∏ i : Fin a, MvPolynomial.X i ^ α i := by
      rw [prod_X_pow_eq_monomial K (fun i ↦ α i)]
      have hfun : (Finsupp.equivFunOnFinite.symm fun i ↦ α i) = α := by ext i; rfl
      rw [hfun, MvPolynomial.C_mul_monomial, mul_one]
    conv_lhs => rw [hmon, map_mul, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, map_prod]
    simp only [map_pow, MvPolynomial.aeval_X, mul_pow, Finset.prod_mul_distrib]
    rw [hmon]; ring
  rw [hdiff]
  refine hasOrderGe_sum fun α hα ↦ ?_
  have hmon_ord : HasOrderGe (MvPolynomial.monomial α (g.coeff α)) D := by
    intro β hβ
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_monomial] at hβ
    split_ifs at hβ with heq
    · rw [← heq]; exact hg α hα
    · exact (hβ rfl).elim
  exact hasOrderGe_mul hmon_ord (hprod_one α)

/-- Degree-`N` homogeneous component of `g * q` when `q` is homogeneous of degree `d`. -/
private lemma homogeneousComponent_mul_of_isHomogeneous {a N d : ℕ}
    {g q : MvPolynomial (Fin a) K} (hq : q.IsHomogeneous d) :
    MvPolynomial.homogeneousComponent N (g * q) =
      if d ≤ N then MvPolynomial.homogeneousComponent (N - d) g * q else 0 := by
  have hg_sum : g = ∑ j ∈ Finset.range (g.totalDegree + 1),
      MvPolynomial.homogeneousComponent j g :=
    (MvPolynomial.sum_homogeneousComponent g).symm
  conv_lhs => rw [hg_sum, Finset.sum_mul, map_sum]
  split_ifs with hdN
  · by_cases hle : N - d ≤ g.totalDegree
    · rw [Finset.sum_eq_single (N - d)]
      · have hhom : (MvPolynomial.homogeneousComponent (N - d) g * q).IsHomogeneous N := by
          have := (MvPolynomial.homogeneousComponent_isHomogeneous (N - d) g).mul hq
          rwa [Nat.sub_add_cancel hdN] at this
        exact MvPolynomial.homogeneousComponent_eq_self hhom
      · intro j _ hjne
        have hhom := (MvPolynomial.homogeneousComponent_isHomogeneous j g).mul hq
        rw [MvPolynomial.homogeneousComponent_of_mem hhom]
        have hne : N ≠ j + d := by omega
        simp [hne]
      · intro hnot
        exact (hnot (Finset.mem_range.mpr (Nat.lt_succ_of_le hle))).elim
    · have hzero_comp : MvPolynomial.homogeneousComponent (N - d) g = 0 :=
        MvPolynomial.homogeneousComponent_eq_zero (N - d) g (by omega)
      rw [hzero_comp, zero_mul]
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hj_le : j ≤ g.totalDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hhom := (MvPolynomial.homogeneousComponent_isHomogeneous j g).mul hq
      rw [MvPolynomial.homogeneousComponent_of_mem hhom]
      have hne : N ≠ j + d := by omega
      simp [hne]
  · refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hhom := (MvPolynomial.homogeneousComponent_isHomogeneous j g).mul hq
    rw [MvPolynomial.homogeneousComponent_of_mem hhom]
    have hne : N ≠ j + d := by omega
    simp [hne]

/-- Helper: subtracting a single `τ * e_p` term at degree `N ≥ p + 1` when `λ ≠ 0`. -/
private lemma normal_form_sub_ep_term (p : ℕ) [Fact p.Prime] [CharP K p] (a : ℕ)
    {lam : K} (hlam : lam ≠ 0) {f : MvPolynomial (Fin a) K} (hf : f.IsSymmetric)
    {N : ℕ} (hNp : p + 1 ≤ N)
    (hord : HasOrderGe (f - (MvPolynomial.esymm (Fin a) K 1 +
      MvPolynomial.C lam * MvPolynomial.esymm (Fin a) K p)) N)
    {τ : MvPolynomial (Fin a) K} (hτ_sym : τ.IsSymmetric) (hτ_hom : τ.IsHomogeneous (N - p)) :
    let f0 := MvPolynomial.esymm (Fin a) K 1 +
      MvPolynomial.C lam * MvPolynomial.esymm (Fin a) K p
    ∃ (f' : MvPolynomial (Fin a) K) (hf' : f'.IsSymmetric),
      HasOrderGe (f' - f0) N ∧
      MvPolynomial.homogeneousComponent N (f' - f0) =
        MvPolynomial.homogeneousComponent N (f - f0) - τ * MvPolynomial.esymm (Fin a) K p ∧
      ∀ d : ℕ, SameJTOnAlt hf' hf d := by
  have hp : p.Prime := Fact.out
  intro f0
  let r : MvPolynomial (Fin a) K := f - f0
  let τ' : MvPolynomial (Fin a) K := MvPolynomial.C (-lam⁻¹) * τ
  have hτ'_sym : τ'.IsSymmetric := by
    intro σ; simp only [τ', map_mul, MvPolynomial.rename_C, hτ_sym σ]
  have hτ'_hom : τ'.IsHomogeneous (N - p) := hτ_hom.C_mul (-lam⁻¹)
  have hτ'_ord : HasOrderGe τ' (N - p) := hasOrderGe_of_isHomogeneous hτ'_hom
  have hτ'_ord1 : HasOrderGe τ' 1 := hasOrderGe_mono (by omega) hτ'_ord
  have hτ'0 : τ'.coeff 0 = 0 := by
    by_contra hne
    have hge := hτ'_ord1 0 (MvPolynomial.mem_support_iff.mpr hne)
    simp at hge
  let s : MvPolynomial (Fin a) K := 1 - τ'
  have hs_sym : s.IsSymmetric := by
    intro σ; simp only [s, map_sub, map_one, hτ'_sym σ]
  have hs0 : s.coeff 0 = 1 := by
    simp [s, sub_eq_add_neg, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_neg, hτ'0]
  let u : MvPolynomial (Fin a) K := ∑ j ∈ Finset.range (N + 1), τ' ^ j
  have hu_sym : u.IsSymmetric := by
    intro σ; simp only [u, map_sum, map_pow, hτ'_sym σ]
  have hu0 : u.coeff 0 = 1 := by
    simp only [u, MvPolynomial.coeff_sum]
    rw [Finset.sum_eq_single 0]
    · simp
    · intro j _ hj0
      by_contra hne
      have hge := (hasOrderGe_pow hτ'_ord1 j) 0 (MvPolynomial.mem_support_iff.mpr hne)
      simp at hge; omega
    · intro h; exact (h (Finset.mem_range.mpr (Nat.succ_pos N))).elim
  have hu_sub1_ord : HasOrderGe (u - 1) 1 := hasOrderGe_one_of_coeff_zero (by
    simp [sub_eq_add_neg, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_neg, hu0])
  let U : Fin a → MvPolynomial (Fin a) K := fun _ ↦ s
  have hUeq : ∀ (σ : Equiv.Perm (Fin a)) (i : Fin a), MvPolynomial.rename σ (U i) = U (σ i) :=
    fun σ _ ↦ hs_sym σ
  let Φ : MvPolynomial (Fin a) K →ₐ[K] MvPolynomial (Fin a) K :=
    MvPolynomial.aeval fun i ↦ MvPolynomial.X i * U i
  let f' : MvPolynomial (Fin a) K := u * Φ f
  have hf'_sym : f'.IsSymmetric := hu_sym.mul (aeval_mul_equivariant_isSymmetric U hUeq hf)
  have hJT : ∀ d : ℕ, SameJTOnAlt hf'_sym hf d := fun d ↦ by
    have h1 := (normal_form_lemma1_unit_and_subst (K := K)).1 hu_sym
      (aeval_mul_equivariant_isSymmetric U hUeq hf) (by rw [hu0]; exact one_ne_zero) d
    have h2 := (normal_form_lemma1_unit_and_subst (K := K)).2 U 1 one_ne_zero (fun _ ↦ hs0)
      hUeq hf d
    exact h1.trans h2
  -- Key algebraic expansion of `f' - f0` modulo order `≥ N + 1`.
  have hus : u * s = 1 - τ' ^ (N + 1) := by
    simpa [u, s, mul_comm] using geom_sum_mul_neg τ' (N + 1)
  have hs_pm1_ord : HasOrderGe (s ^ (p - 1) - (1 + τ')) (2 * (N - p)) := by
    have hbin : s ^ (p - 1) = ∑ j ∈ Finset.range p,
        ((Nat.choose (p - 1) j : ℕ) : MvPolynomial (Fin a) K) * (-τ') ^ j := by
      have hp1 : p - 1 + 1 = p := Nat.sub_add_cancel hp.pos
      have h1 : s = (-τ') + 1 := by simp [s, sub_eq_add_neg, add_comm]
      rw [h1, add_pow, hp1]
      refine Finset.sum_congr rfl fun j _ ↦ by simp [mul_comm]
    have h0mem : 0 ∈ Finset.range p := Finset.mem_range.mpr hp.pos
    have h1mem : 1 ∈ (Finset.range p).erase 0 :=
      Finset.mem_erase.mpr ⟨one_ne_zero, Finset.mem_range.mpr hp.one_lt⟩
    rw [hbin, ← Finset.add_sum_erase _ _ h0mem, ← Finset.add_sum_erase _ _ h1mem]
    have hterm0 : ((Nat.choose (p - 1) 0 : ℕ) : MvPolynomial (Fin a) K) * (-τ') ^ 0 = 1 := by
      simp
    have hterm1 : ((Nat.choose (p - 1) 1 : ℕ) : MvPolynomial (Fin a) K) * (-τ') ^ 1 = τ' := by
      rw [Nat.choose_one_right, pow_one]
      have hpm1 : (((p - 1 : ℕ) : K)) = -1 := by
        have hsum : ((p - 1 : ℕ) : K) + 1 = 0 := by
          have : ((p - 1 + 1 : ℕ) : K) = 0 := by
            rw [Nat.sub_add_cancel hp.pos, CharP.cast_eq_zero K p]
          simpa using this
        exact eq_neg_of_add_eq_zero_left hsum
      rw [← map_natCast MvPolynomial.C (p - 1), hpm1, map_neg, map_one]; ring
    rw [hterm0, hterm1]
    have hcancel : 1 + (τ' + ∑ x ∈ ((Finset.range p).erase 0).erase 1,
        ((Nat.choose (p - 1) x : ℕ) : MvPolynomial (Fin a) K) * (-τ') ^ x) - (1 + τ') =
        ∑ x ∈ ((Finset.range p).erase 0).erase 1,
          ((Nat.choose (p - 1) x : ℕ) : MvPolynomial (Fin a) K) * (-τ') ^ x := by ring
    rw [hcancel]
    refine hasOrderGe_sum fun j hj ↦ ?_
    have hj1 : j ≠ 1 := (Finset.mem_erase.mp hj).1
    have hj0 : j ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
    have hj2 : 2 ≤ j := by omega
    have hneg_ord : HasOrderGe (-τ') (N - p) := hasOrderGe_neg hτ'_ord
    have hpow_ord : HasOrderGe ((-τ') ^ j) (2 * (N - p)) :=
      hasOrderGe_mono (Nat.mul_le_mul_right (N - p) hj2) (hasOrderGe_pow hneg_ord j)
    have hc0 : HasOrderGe ((Nat.choose (p - 1) j : ℕ) : MvPolynomial (Fin a) K) 0 :=
      fun _ _ ↦ Nat.zero_le _
    simpa using hasOrderGe_mul hc0 hpow_ord
  have hΦ_f : Φ f = s * MvPolynomial.esymm (Fin a) K 1 +
      MvPolynomial.C lam * (s ^ p * MvPolynomial.esymm (Fin a) K p) + Φ r := by
    have hf_eq : f = MvPolynomial.esymm (Fin a) K 1 +
        MvPolynomial.C lam * MvPolynomial.esymm (Fin a) K p + r := by
      simp [r, f0]
    rw [hf_eq, map_add, map_add, map_mul, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
    rw [aeval_X_mul_const_of_isHomogeneous s (isHomogeneous_esymm_fin a 1), pow_one]
    rw [aeval_X_mul_const_of_isHomogeneous s (isHomogeneous_esymm_fin a p)]
  have hlamτ' : MvPolynomial.C lam * τ' = -τ := by
    simp only [τ', ← mul_assoc, ← map_mul, mul_neg, mul_inv_cancel₀ hlam, map_neg, map_one,
      neg_one_mul]
  have hdiff_eq : (f' - f0) - (r - τ * MvPolynomial.esymm (Fin a) K p) =
      (- τ' ^ (N + 1)) * MvPolynomial.esymm (Fin a) K 1 +
      MvPolynomial.C lam * (s ^ (p - 1) - (1 + τ')) * MvPolynomial.esymm (Fin a) K p +
      MvPolynomial.C lam * (- τ' ^ (N + 1) * s ^ (p - 1)) * MvPolynomial.esymm (Fin a) K p +
      (u - 1) * Φ r + (Φ r - r) := by
    have hsp : u * s ^ p = (1 - τ' ^ (N + 1)) * s ^ (p - 1) := by
      have hp1 : p = 1 + (p - 1) := (Nat.add_sub_of_le hp.one_le).symm
      conv_lhs => rw [hp1, pow_add, pow_one, ← mul_assoc, hus]
    have h1 : f' = (1 - τ' ^ (N + 1)) * MvPolynomial.esymm (Fin a) K 1 +
        MvPolynomial.C lam * ((1 - τ' ^ (N + 1)) * s ^ (p - 1)) *
          MvPolynomial.esymm (Fin a) K p + u * Φ r := by
      change u * Φ f = _
      rw [hΦ_f]
      calc u * (s * MvPolynomial.esymm (Fin a) K 1 +
              MvPolynomial.C lam * (s ^ p * MvPolynomial.esymm (Fin a) K p) + Φ r)
          = (u * s) * MvPolynomial.esymm (Fin a) K 1 +
              MvPolynomial.C lam * (u * s ^ p) * MvPolynomial.esymm (Fin a) K p + u * Φ r := by
              ring
        _ = _ := by rw [hus, hsp]
    rw [h1]
    simp only [f0]
    have hτ_eq : τ = -(MvPolynomial.C lam * τ') := by rw [hlamτ', neg_neg]
    rw [hτ_eq]
    ring
  have hord_diff : HasOrderGe ((f' - f0) - (r - τ * MvPolynomial.esymm (Fin a) K p)) (N + 1) := by
    rw [hdiff_eq]
    have he1_ord : HasOrderGe (MvPolynomial.esymm (Fin a) K 1) 1 :=
      hasOrderGe_of_isHomogeneous (isHomogeneous_esymm_fin a 1)
    have hep_ord : HasOrderGe (MvPolynomial.esymm (Fin a) K p) p :=
      hasOrderGe_of_isHomogeneous (isHomogeneous_esymm_fin a p)
    have hτp_ord : HasOrderGe (τ' ^ (N + 1)) (N + 1) := by
      simpa [Nat.mul_one] using hasOrderGe_pow hτ'_ord1 (N + 1)
    have ht1 : HasOrderGe ((- τ' ^ (N + 1)) * MvPolynomial.esymm (Fin a) K 1) (N + 1) :=
      hasOrderGe_mono (by omega) (hasOrderGe_mul (hasOrderGe_neg hτp_ord) he1_ord)
    have hClam0 : HasOrderGe (MvPolynomial.C lam : MvPolynomial (Fin a) K) 0 :=
      fun _ _ ↦ Nat.zero_le _
    have ht2 : HasOrderGe (MvPolynomial.C lam * (s ^ (p - 1) - (1 + τ')) *
        MvPolynomial.esymm (Fin a) K p) (N + 1) := by
      have h1 := hasOrderGe_mul (hasOrderGe_mul hClam0 hs_pm1_ord) hep_ord
      exact hasOrderGe_mono (by omega) h1
    have ht3 : HasOrderGe (MvPolynomial.C lam * (- τ' ^ (N + 1) * s ^ (p - 1)) *
        MvPolynomial.esymm (Fin a) K p) (N + 1) := by
      have hs0' : HasOrderGe (s ^ (p - 1)) 0 := fun _ _ ↦ Nat.zero_le _
      have h1 := hasOrderGe_mul (hasOrderGe_mul hClam0
        (hasOrderGe_mul (hasOrderGe_neg hτp_ord) hs0')) hep_ord
      exact hasOrderGe_mono (by omega) h1
    have hUsub1 : ∀ i : Fin a, HasOrderGe (U i - 1) 1 := fun _ ↦ by
      have : s - 1 = -τ' := by simp [s]
      change HasOrderGe (s - 1) 1
      rw [this]; exact hasOrderGe_neg hτ'_ord1
    have hΦr_sub : HasOrderGe (Φ r - r) (N + 1) := hasOrderGe_aeval_X_mul_sub U hUsub1 hord
    have hΦr_ord : HasOrderGe (Φ r) N := by
      have : Φ r = r + (Φ r - r) := by ring
      rw [this]; exact hasOrderGe_add hord (hasOrderGe_mono (by omega) hΦr_sub)
    have ht4 : HasOrderGe ((u - 1) * Φ r) (N + 1) :=
      hasOrderGe_mono (by omega) (hasOrderGe_mul hu_sub1_ord hΦr_ord)
    exact hasOrderGe_add (hasOrderGe_add (hasOrderGe_add (hasOrderGe_add ht1 ht2) ht3) ht4) hΦr_sub
  have hτep_hom : (τ * MvPolynomial.esymm (Fin a) K p).IsHomogeneous N := by
    have := hτ_hom.mul (isHomogeneous_esymm_fin (K := K) a p)
    rwa [Nat.sub_add_cancel (by omega)] at this
  have hf'_ord : HasOrderGe (f' - f0) N := by
    have hsplit : f' - f0 = (r - τ * MvPolynomial.esymm (Fin a) K p) +
        ((f' - f0) - (r - τ * MvPolynomial.esymm (Fin a) K p)) := by ring
    rw [hsplit]
    exact hasOrderGe_add (hasOrderGe_sub hord (hasOrderGe_of_isHomogeneous hτep_hom))
      (hasOrderGe_mono (by omega) hord_diff)
  have hcomp : MvPolynomial.homogeneousComponent N (f' - f0) =
      MvPolynomial.homogeneousComponent N (f - f0) - τ * MvPolynomial.esymm (Fin a) K p := by
    have h0 := homogeneousComponent_eq_zero_of_hasOrderGe_succ hord_diff
    rw [map_sub, map_sub (MvPolynomial.homogeneousComponent N) r,
      MvPolynomial.homogeneousComponent_eq_self hτep_hom] at h0
    exact sub_eq_zero.mp h0
  exact ⟨f', hf'_sym, hf'_ord, hcomp, hJT⟩

/-- Helper: subtracting a single `σ * p_k` term (`1 ≤ k ≤ N`, `N ≥ 2`) from `f - f0`
at degree `N`. -/
private lemma normal_form_sub_psum_term (p : ℕ) [Fact p.Prime] [CharP K p] (a : ℕ)
    (lam : K) {f : MvPolynomial (Fin a) K} (hf : f.IsSymmetric) {N k : ℕ}
    (hN : 2 ≤ N) (hk1 : 1 ≤ k) (hkN : k ≤ N)
    (hord : HasOrderGe (f - (MvPolynomial.esymm (Fin a) K 1 +
      MvPolynomial.C lam * MvPolynomial.esymm (Fin a) K p)) N)
    {σ : MvPolynomial (Fin a) K} (hσ_sym : σ.IsSymmetric) (hσ_hom : σ.IsHomogeneous (N - k)) :
    let f0 := MvPolynomial.esymm (Fin a) K 1 +
      MvPolynomial.C lam * MvPolynomial.esymm (Fin a) K p
    ∃ (f' : MvPolynomial (Fin a) K) (hf' : f'.IsSymmetric),
      HasOrderGe (f' - f0) N ∧
      MvPolynomial.homogeneousComponent N (f' - f0) =
        MvPolynomial.homogeneousComponent N (f - f0) - σ * MvPolynomial.psum (Fin a) K k ∧
      ∀ d : ℕ, SameJTOnAlt hf' hf d := by
  have hp : p.Prime := Fact.out
  intro f0
  let r : MvPolynomial (Fin a) K := f - f0
  have hσpk_hom : (σ * MvPolynomial.psum (Fin a) K k).IsHomogeneous N := by
    have := hσ_hom.mul (isHomogeneous_psum_fin (K := K) a k)
    rwa [Nat.sub_add_cancel hkN] at this
  have hp2 : 2 ≤ p := hp.two_le
  by_cases hk : k = 1
  · subst hk
    have hσ_ord : HasOrderGe σ (N - 1) := hasOrderGe_of_isHomogeneous hσ_hom
    have hσ_ord1 : HasOrderGe σ 1 := hasOrderGe_mono (by omega) hσ_ord
    have hσ0 : σ.coeff 0 = 0 := by
      by_contra hne
      have hge := hσ_ord1 0 (MvPolynomial.mem_support_iff.mpr hne)
      simp at hge
    let u : MvPolynomial (Fin a) K := 1 - σ
    have hu_sym : u.IsSymmetric := fun τ ↦ by simp [u, hσ_sym τ]
    have hu0 : u.coeff 0 = 1 := by
      simp [u, sub_eq_add_neg, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_neg, hσ0]
    let f' : MvPolynomial (Fin a) K := u * f
    have hf'_sym : f'.IsSymmetric := hu_sym.mul hf
    have hJT : ∀ d : ℕ, SameJTOnAlt hf'_sym hf d := fun d ↦
      (normal_form_lemma1_unit_and_subst (K := K)).1 hu_sym hf (by rw [hu0]; exact one_ne_zero) d
    have hp1_eq : MvPolynomial.psum (Fin a) K 1 = MvPolynomial.esymm (Fin a) K 1 := by
      rw [MvPolynomial.psum, MvPolynomial.esymm, Finset.powersetCard_one]
      simp
    have hdiff_eq : (f' - f0) - (r - σ * MvPolynomial.psum (Fin a) K 1) =
        -(σ * (MvPolynomial.C lam * MvPolynomial.esymm (Fin a) K p)) - σ * r := by
      have hf_eq : f = MvPolynomial.esymm (Fin a) K 1 +
          MvPolynomial.C lam * MvPolynomial.esymm (Fin a) K p + r := by simp [r, f0]
      simp only [f', u, hp1_eq]
      rw [hf_eq]; simp only [f0]; ring
    have hord_diff : HasOrderGe ((f' - f0) - (r - σ * MvPolynomial.psum (Fin a) K 1)) (N + 1) := by
      rw [hdiff_eq]
      have hClam0 : HasOrderGe (MvPolynomial.C lam : MvPolynomial (Fin a) K) 0 :=
        fun _ _ ↦ Nat.zero_le _
      have hep_ord : HasOrderGe (MvPolynomial.esymm (Fin a) K p) p :=
        hasOrderGe_of_isHomogeneous (isHomogeneous_esymm_fin a p)
      have ht1 : HasOrderGe (σ * (MvPolynomial.C lam * MvPolynomial.esymm (Fin a) K p)) (N + 1) :=
        hasOrderGe_mono (by omega) (hasOrderGe_mul hσ_ord (hasOrderGe_mul hClam0 hep_ord))
      have ht2 : HasOrderGe (σ * r) (N + 1) :=
        hasOrderGe_mono (by omega) (hasOrderGe_mul hσ_ord hord)
      exact hasOrderGe_sub (hasOrderGe_neg ht1) ht2
    have hf'_ord : HasOrderGe (f' - f0) N := by
      have hsplit : f' - f0 = (r - σ * MvPolynomial.psum (Fin a) K 1) +
          ((f' - f0) - (r - σ * MvPolynomial.psum (Fin a) K 1)) := by ring
      rw [hsplit]
      exact hasOrderGe_add (hasOrderGe_sub hord (hasOrderGe_of_isHomogeneous hσpk_hom))
        (hasOrderGe_mono (by omega) hord_diff)
    have hcomp : MvPolynomial.homogeneousComponent N (f' - f0) =
        MvPolynomial.homogeneousComponent N (f - f0) - σ * MvPolynomial.psum (Fin a) K 1 := by
      have h0 := homogeneousComponent_eq_zero_of_hasOrderGe_succ hord_diff
      rw [map_sub, map_sub (MvPolynomial.homogeneousComponent N) r,
        MvPolynomial.homogeneousComponent_eq_self hσpk_hom] at h0
      exact sub_eq_zero.mp h0
    exact ⟨f', hf'_sym, hf'_ord, hcomp, hJT⟩
  · -- Case `2 ≤ k ≤ N`: substitution `y_i ↦ y_i * (1 - σ * y_i ^ (k - 1))`.
    have hk2 : 2 ≤ k := by omega
    let U : Fin a → MvPolynomial (Fin a) K := fun i ↦ 1 - σ * MvPolynomial.X i ^ (k - 1)
    have hUeq : ∀ (τ : Equiv.Perm (Fin a)) (i : Fin a), MvPolynomial.rename τ (U i) = U (τ i) :=
      fun τ i ↦ by simp [U, hσ_sym τ]
    have hUsub1_ord : ∀ i : Fin a, HasOrderGe (U i - 1) (N - 1) := fun i ↦ by
      have hsub : U i - 1 = -(σ * MvPolynomial.X i ^ (k - 1)) := by simp [U]
      rw [hsub]
      have hhom : (σ * MvPolynomial.X i ^ (k - 1)).IsHomogeneous (N - 1) := by
        have h1 := hσ_hom.mul ((MvPolynomial.isHomogeneous_X K i).pow (k - 1))
        have hdeg : N - k + 1 * (k - 1) = N - 1 := by omega
        rwa [hdeg] at h1
      exact hasOrderGe_neg (hasOrderGe_of_isHomogeneous hhom)
    have hU0 : ∀ i : Fin a, (U i).coeff 0 = 1 := fun i ↦ by
      have hsub0 : (U i - 1).coeff 0 = 0 := by
        by_contra hne
        have hge := (hUsub1_ord i) 0 (MvPolynomial.mem_support_iff.mpr hne)
        simp at hge; omega
      have hadd : (U i).coeff 0 - (1 : MvPolynomial (Fin a) K).coeff 0 = 0 := by
        simpa [sub_eq_add_neg, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_neg] using hsub0
      simpa using sub_eq_zero.mp hadd
    let Φ : MvPolynomial (Fin a) K →ₐ[K] MvPolynomial (Fin a) K :=
      MvPolynomial.aeval fun i ↦ MvPolynomial.X i * U i
    let f' : MvPolynomial (Fin a) K := Φ f
    have hf'_sym : f'.IsSymmetric := aeval_mul_equivariant_isSymmetric U hUeq hf
    have hJT : ∀ d : ℕ, SameJTOnAlt hf'_sym hf d := fun d ↦
      (normal_form_lemma1_unit_and_subst (K := K)).2 U 1 one_ne_zero hU0 hUeq hf d
    have hΦ_e1 : Φ (MvPolynomial.esymm (Fin a) K 1) =
        MvPolynomial.esymm (Fin a) K 1 - σ * MvPolynomial.psum (Fin a) K k := by
      have he1_sum : MvPolynomial.esymm (Fin a) K 1 = ∑ i : Fin a, MvPolynomial.X i := by
        rw [MvPolynomial.esymm, Finset.powersetCard_one]; simp
      rw [he1_sum, map_sum, MvPolynomial.psum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [Φ, MvPolynomial.aeval_X, U, mul_sub, mul_one]
      have hpow : MvPolynomial.X i * (σ * MvPolynomial.X i ^ (k - 1)) =
          σ * MvPolynomial.X i ^ k := by
        have hk_eq : k = (k - 1) + 1 := (Nat.sub_add_cancel hk1).symm
        conv_rhs => rw [hk_eq, pow_succ]
        ring
      rw [hpow]
    have hdiff_eq : (f' - f0) - (r - σ * MvPolynomial.psum (Fin a) K k) =
        MvPolynomial.C lam * (Φ (MvPolynomial.esymm (Fin a) K p) - MvPolynomial.esymm (Fin a) K p) +
        (Φ r - r) := by
      have hf_eq : f = MvPolynomial.esymm (Fin a) K 1 +
          MvPolynomial.C lam * MvPolynomial.esymm (Fin a) K p + r := by simp [r, f0]
      change Φ f - f0 - (r - σ * MvPolynomial.psum (Fin a) K k) = _
      rw [hf_eq, map_add, map_add, map_mul, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq,
        hΦ_e1]
      simp only [f0]; ring
    have hord_diff : HasOrderGe ((f' - f0) - (r - σ * MvPolynomial.psum (Fin a) K k)) (N + 1) := by
      rw [hdiff_eq]
      have hClam0 : HasOrderGe (MvPolynomial.C lam : MvPolynomial (Fin a) K) 0 :=
        fun _ _ ↦ Nat.zero_le _
      have hep_ord : HasOrderGe (MvPolynomial.esymm (Fin a) K p) p :=
        hasOrderGe_of_isHomogeneous (isHomogeneous_esymm_fin a p)
      have ht1 : HasOrderGe (MvPolynomial.C lam *
          (Φ (MvPolynomial.esymm (Fin a) K p) - MvPolynomial.esymm (Fin a) K p)) (N + 1) :=
        hasOrderGe_mono (by omega)
          (hasOrderGe_mul hClam0 (hasOrderGe_aeval_X_mul_sub U hUsub1_ord hep_ord))
      have ht2 : HasOrderGe (Φ r - r) (N + 1) :=
        hasOrderGe_mono (by omega) (hasOrderGe_aeval_X_mul_sub U hUsub1_ord hord)
      exact hasOrderGe_add ht1 ht2
    have hf'_ord : HasOrderGe (f' - f0) N := by
      have hsplit : f' - f0 = (r - σ * MvPolynomial.psum (Fin a) K k) +
          ((f' - f0) - (r - σ * MvPolynomial.psum (Fin a) K k)) := by ring
      rw [hsplit]
      exact hasOrderGe_add (hasOrderGe_sub hord (hasOrderGe_of_isHomogeneous hσpk_hom))
        (hasOrderGe_mono (by omega) hord_diff)
    have hcomp : MvPolynomial.homogeneousComponent N (f' - f0) =
        MvPolynomial.homogeneousComponent N (f - f0) - σ * MvPolynomial.psum (Fin a) K k := by
      have h0 := homogeneousComponent_eq_zero_of_hasOrderGe_succ hord_diff
      rw [map_sub, map_sub (MvPolynomial.homogeneousComponent N) r,
        MvPolynomial.homogeneousComponent_eq_self hσpk_hom] at h0
      exact sub_eq_zero.mp h0
    exact ⟨f', hf'_sym, hf'_ord, hcomp, hJT⟩

/-- **Normal Form Lemma 3** (`results/half-spin-oddp-normal-form-note.md` §1, `fbd0a2b`):
fix `λ ∈ K` and `f_0 = e_1 + λ e_p`. Let `f ∈ Sym` satisfy `HasOrderGe (f - f_0) N` with `N ≥ 2`,
and let `r_N = (f - f_0).homogeneousComponent N`.
1. If `r_N ∈ J`, then there exists `f' ∈ Sym` with `HasOrderGe (f' - f_0) (N + 1)` and
   `SameJTOnAlt f' f d` for every `d`.
2. If `λ ≠ 0`, `N ≥ p + 1`, and `r_N = τ * e_p` for some homogeneous symmetric `τ` of degree
   `N - p`, then the same conclusion holds. -/
theorem normal_form_lemma3_order_reduction (p : ℕ) [Fact p.Prime] [CharP K p] (a : ℕ)
    (lam : K) {f : MvPolynomial (Fin a) K} (hf : f.IsSymmetric) {N : ℕ} (hN : 2 ≤ N)
    (hord : HasOrderGe (f - (MvPolynomial.esymm (Fin a) K 1 +
      MvPolynomial.C lam * MvPolynomial.esymm (Fin a) K p)) N) :
    let f0 := MvPolynomial.esymm (Fin a) K 1 +
      MvPolynomial.C lam * MvPolynomial.esymm (Fin a) K p
    let rN := MvPolynomial.homogeneousComponent N (f - f0)
    ((∃ hsym : rN.IsSymmetric,
        (⟨rN, hsym⟩ : MvPolynomial.symmetricSubalgebra (Fin a) K) ∈ powerSumIdeal K a) →
      ∃ (f' : MvPolynomial (Fin a) K) (hf' : f'.IsSymmetric),
        HasOrderGe (f' - f0) (N + 1) ∧ ∀ d : ℕ, SameJTOnAlt hf' hf d) ∧
    ((lam ≠ 0 ∧ p + 1 ≤ N ∧
        ∃ (τ : MvPolynomial (Fin a) K), τ.IsSymmetric ∧ τ.IsHomogeneous (N - p) ∧
          rN = τ * MvPolynomial.esymm (Fin a) K p) →
      ∃ (f' : MvPolynomial (Fin a) K) (hf' : f'.IsSymmetric),
        HasOrderGe (f' - f0) (N + 1) ∧ ∀ d : ℕ, SameJTOnAlt hf' hf d) := by
  intro f0 rN
  constructor
  · rintro ⟨hsym, hmem⟩
    rw [powerSumIdeal, Finsupp.mem_span_range_iff_exists_finsupp] at hmem
    obtain ⟨c, hc⟩ := hmem
    have hrN_val : rN = ∑ k ∈ c.support, (c k).1 * MvPolynomial.psum (Fin a) K (k + 1) := by
      have h1 := congrArg Subtype.val hc
      simpa [Finsupp.sum, smul_eq_mul, AddSubmonoidClass.coe_finsetSum] using h1.symm
    have hrN_hom : rN = ∑ k ∈ c.support with k + 1 ≤ N,
        MvPolynomial.homogeneousComponent (N - (k + 1)) (c k).1 *
          MvPolynomial.psum (Fin a) K (k + 1) := by
      have hself : MvPolynomial.homogeneousComponent N rN = rN :=
        MvPolynomial.homogeneousComponent_eq_self
          (MvPolynomial.homogeneousComponent_isHomogeneous N (f - f0))
      rw [← hself, hrN_val, map_sum]
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      exact homogeneousComponent_mul_of_isHomogeneous (isHomogeneous_psum_fin a (k + 1))
    -- Remove the terms of the finite sum one by one.
    have hstep : ∀ (s : Finset ℕ), (∀ k ∈ s, k + 1 ≤ N) →
        ∃ (f' : MvPolynomial (Fin a) K) (hf' : f'.IsSymmetric),
          HasOrderGe (f' - f0) N ∧
          MvPolynomial.homogeneousComponent N (f' - f0) =
            rN - ∑ k ∈ s, MvPolynomial.homogeneousComponent (N - (k + 1)) (c k).1 *
              MvPolynomial.psum (Fin a) K (k + 1) ∧
          ∀ d : ℕ, SameJTOnAlt hf' hf d := by
      intro s
      classical
      induction s using Finset.induction_on with
      | empty =>
        intro _
        exact ⟨f, hf, hord, by simp [rN], fun d ↦ SameJTOnAlt.refl hf d⟩
      | insert k t hkt ih =>
        intro hs
        obtain ⟨f1, hf1, hord1, hcomp1, hJT1⟩ := ih fun j hj ↦ hs j (Finset.mem_insert_of_mem hj)
        have hkN : k + 1 ≤ N := hs k (Finset.mem_insert_self k t)
        let σ := MvPolynomial.homogeneousComponent (N - (k + 1)) (c k).1
        have hσ_sym : σ.IsSymmetric := homogeneousComponent_isSymmetric (N - (k + 1)) (c k).2
        have hσ_hom : σ.IsHomogeneous (N - (k + 1)) :=
          MvPolynomial.homogeneousComponent_isHomogeneous _ _
        obtain ⟨f2, hf2, hord2, hcomp2, hJT2⟩ :=
          normal_form_sub_psum_term p a lam hf1 hN (Nat.succ_le_succ (Nat.zero_le k)) hkN hord1
            hσ_sym hσ_hom
        refine ⟨f2, hf2, hord2, ?_, fun d ↦ (hJT2 d).trans (hJT1 d)⟩
        rw [hcomp2, hcomp1, Finset.sum_insert hkt]
        ring
    obtain ⟨f', hf', hord', hcomp', hJT'⟩ :=
      hstep (c.support.filter fun k ↦ k + 1 ≤ N) (fun k hk ↦ (Finset.mem_filter.mp hk).2)
    rw [← hrN_hom, sub_self] at hcomp'
    exact ⟨f', hf', hasOrderGe_succ_of_homogeneousComponent_eq_zero hord' hcomp', hJT'⟩
  · rintro ⟨hlam, hNp, τ, hτ_sym, hτ_hom, hrN_eq⟩
    obtain ⟨f', hf', hord', hcomp', hJT'⟩ :=
      normal_form_sub_ep_term p a hlam hf hNp hord hτ_sym hτ_hom
    have h0 : MvPolynomial.homogeneousComponent N (f' - f0) = 0 := by
      rw [hcomp']; change rN - τ * MvPolynomial.esymm (Fin a) K p = 0; rw [hrN_eq, sub_self]
    exact ⟨f', hf', hasOrderGe_succ_of_homogeneousComponent_eq_zero hord' h0, hJT'⟩

/-- Helper: every homogeneous symmetric polynomial of degree `N` with `1 ≤ N < p` lies in `J`. -/
private lemma mem_powerSumIdeal_of_homogeneous_lt_prime (p : ℕ) [Fact p.Prime] [CharP K p]
    (a N : ℕ) (hN1 : 1 ≤ N) (hNp : N < p) {r : MvPolynomial (Fin a) K}
    (hr : r.IsSymmetric) (hhom : r.IsHomogeneous N) :
    (⟨r, hr⟩ : MvPolynomial.symmetricSubalgebra (Fin a) K) ∈ powerSumIdeal K a := by
  rw [(normal_form_lemma2_powerSumIdeal p a).1]
  let eAlg := MvPolynomial.esymmAlgEquiv (Fin a) K (Fintype.card_fin a)
  let z : MvPolynomial.symmetricSubalgebra (Fin a) K := ⟨r, hr⟩
  let P := eAlg.symm z
  have hz_eq : z = eAlg P := (eAlg.apply_symm_apply z).symm
  change z ∈ nonPrimeEsymmIdeal K p a
  rw [hz_eq, P.as_sum, map_sum]
  refine Ideal.sum_mem _ fun m hm ↦ ?_
  have hw := esymmAlgEquiv_symm_support_weightedDeg z hhom m hm
  have hex : ∃ i ∈ m.support, ¬ p ∣ i.1 + 1 := by
    by_contra hall
    push Not at hall
    have hdvd : p ∣ N := by
      rw [← hw]
      refine Finset.dvd_sum fun i _ ↦ ?_
      by_cases hmi : m i = 0
      · simp [hmi]
      · exact dvd_mul_of_dvd_left (hall i (Finsupp.mem_support_iff.mpr hmi)) _
    have hle := Nat.le_of_dvd (by omega) hdvd
    omega
  obtain ⟨i, hi_supp, hi_nd⟩ := hex
  exact esymmAlgEquiv_monomial_mem_nonPrimeEsymmIdeal p a m (P.coeff m) hi_supp hi_nd

/-- Helper: when `a < p`, every homogeneous symmetric polynomial of degree `N ≥ 1` lies in `J`. -/
private lemma mem_powerSumIdeal_of_a_lt_prime (p : ℕ) [Fact p.Prime] [CharP K p]
    {a : ℕ} (hap : a < p) (N : ℕ) (hN1 : 1 ≤ N) {r : MvPolynomial (Fin a) K}
    (hr : r.IsSymmetric) (hhom : r.IsHomogeneous N) :
    (⟨r, hr⟩ : MvPolynomial.symmetricSubalgebra (Fin a) K) ∈ powerSumIdeal K a := by
  rw [(normal_form_lemma2_powerSumIdeal p a).1]
  let eAlg := MvPolynomial.esymmAlgEquiv (Fin a) K (Fintype.card_fin a)
  let z : MvPolynomial.symmetricSubalgebra (Fin a) K := ⟨r, hr⟩
  let P := eAlg.symm z
  have hz_eq : z = eAlg P := (eAlg.apply_symm_apply z).symm
  change z ∈ nonPrimeEsymmIdeal K p a
  rw [hz_eq, P.as_sum, map_sum]
  refine Ideal.sum_mem _ fun m hm ↦ ?_
  have hw := esymmAlgEquiv_symm_support_weightedDeg z hhom m hm
  have hne0 : m ≠ 0 := by
    intro h0; subst h0; simp at hw; omega
  obtain ⟨i, hi_supp⟩ := Finsupp.support_nonempty_iff.mpr hne0
  have hi_nd : ¬ p ∣ i.1 + 1 := fun hdvd ↦ by
    have hle := Nat.le_of_dvd (Nat.succ_pos _) hdvd
    have hi_lt : i.1 < a := i.2
    omega
  exact esymmAlgEquiv_monomial_mem_nonPrimeEsymmIdeal p a m (P.coeff m) hi_supp hi_nd

/-- Helper: when `p ≤ a < 2p`, any homogeneous symmetric `r` of degree `p` decomposes as
`λ • e_p + j` with `j ∈ J` homogeneous of degree `p`. -/
private lemma sym_deg_p_decomp (p : ℕ) [Fact p.Prime] [CharP K p]
    {a : ℕ} (hpa : p ≤ a) (ha2p : a < 2 * p) {r : MvPolynomial (Fin a) K}
    (hr : r.IsSymmetric) (hhom : r.IsHomogeneous p) :
    ∃ (lam : K) (j : MvPolynomial (Fin a) K) (hj : j.IsSymmetric),
      r = MvPolynomial.C lam * MvPolynomial.esymm (Fin a) K p + j ∧
      (⟨j, hj⟩ : MvPolynomial.symmetricSubalgebra (Fin a) K) ∈ powerSumIdeal K a := by
  have hp : p.Prime := Fact.out
  let eAlg := MvPolynomial.esymmAlgEquiv (Fin a) K (Fintype.card_fin a)
  let z : MvPolynomial.symmetricSubalgebra (Fin a) K := ⟨r, hr⟩
  let P := eAlg.symm z
  let ip : Fin a := ⟨p - 1, by have := hp.pos; omega⟩
  have hip1 : ip.1 + 1 = p := by simp [ip]; have := hp.pos; omega
  let m0 : Fin a →₀ ℕ := Finsupp.single ip 1
  let lam : K := P.coeff m0
  let jSym : MvPolynomial.symmetricSubalgebra (Fin a) K :=
    eAlg (P - MvPolynomial.monomial m0 lam)
  have hmon0 : (eAlg (MvPolynomial.monomial m0 lam)).1 =
      MvPolynomial.C lam * MvPolynomial.esymm (Fin a) K p := by
    have h1 : MvPolynomial.monomial m0 lam = MvPolynomial.C lam * MvPolynomial.X ip := by
      rw [MvPolynomial.X, MvPolynomial.C_mul_monomial, mul_one]
    rw [h1, map_mul]
    simp [eAlg, MvPolynomial.esymmAlgHom, hip1]
  have hreq : r = MvPolynomial.C lam * MvPolynomial.esymm (Fin a) K p + jSym.1 := by
    have hz_eq : z = eAlg (MvPolynomial.monomial m0 lam) + jSym := by
      simp only [jSym, ← map_add, add_sub_cancel]
      exact (eAlg.apply_symm_apply z).symm
    have := congrArg Subtype.val hz_eq
    simpa [z, hmon0] using this
  have hj_mem : jSym ∈ powerSumIdeal K a := by
    rw [(normal_form_lemma2_powerSumIdeal p a).1]
    let Q := P - MvPolynomial.monomial m0 lam
    change eAlg Q ∈ nonPrimeEsymmIdeal K p a
    rw [Q.as_sum, map_sum]
    refine Ideal.sum_mem _ fun m hm ↦ ?_
    have hm_ne : m ≠ m0 := by
      intro heq; subst heq
      have h0 : Q.coeff m0 = 0 := by
        simp [Q, lam, sub_eq_add_neg, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_neg]
      exact (MvPolynomial.mem_support_iff.mp hm) h0
    have hm_suppP : m ∈ P.support := by
      rw [MvPolynomial.mem_support_iff] at hm ⊢
      intro h0
      apply hm
      simp [Q, sub_eq_add_neg, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_neg, h0,
        MvPolynomial.coeff_monomial, Ne.symm hm_ne]
    have hw := esymmAlgEquiv_symm_support_weightedDeg z hhom m hm_suppP
    have hex : ∃ i ∈ m.support, ¬ p ∣ i.1 + 1 := by
      by_contra hall
      push Not at hall
      have hsupp_sub : ∀ i ∈ m.support, i = ip := fun i hi ↦ by
        have hdvd : p ∣ i.1 + 1 := hall i hi
        obtain ⟨q, hq⟩ := hdvd
        have hq1 : q = 1 := by
          have hi_lt : i.1 < a := i.2
          rcases q with _ | _ | q'
          · simp at hq
          · rfl
          · have : 2 * p ≤ p * (q' + 1 + 1) := by nlinarith
            omega
        subst hq1
        ext; simp [ip]; omega
      have hsum_single : ∑ i : Fin a, (i.1 + 1) * m i = p * m ip := by
        rw [Finset.sum_eq_single ip]
        · rw [hip1]
        · intro i _ hip_ne
          have hmi0 : m i = 0 := by
            by_contra hne
            exact hip_ne (hsupp_sub i (Finsupp.mem_support_iff.mpr hne))
          simp [hmi0]
        · intro h; exact (h (Finset.mem_univ ip)).elim
      rw [hsum_single] at hw
      have hmip : m ip = 1 := by nlinarith [hp.pos]
      apply hm_ne
      ext i
      by_cases hi : i = ip
      · subst hi; simp [m0, hmip]
      · have hmi0 : m i = 0 := by
          by_contra hne
          exact hi (hsupp_sub i (Finsupp.mem_support_iff.mpr hne))
        simp [m0, hmi0, Ne.symm hi]
    obtain ⟨i, hi_supp, hi_nd⟩ := hex
    exact esymmAlgEquiv_monomial_mem_nonPrimeEsymmIdeal p a m (Q.coeff m) hi_supp hi_nd
  exact ⟨lam, jSym.1, jSym.2, hreq, hj_mem⟩

/-- Helper: when `p ≤ a < 2p` and `N ≥ p + 1`, any homogeneous symmetric `r` of degree `N`
decomposes as `j + τ * e_p` with `j ∈ J` and `τ ∈ Sym` homogeneous of degree `N - p`. -/
private lemma sym_deg_gt_p_decomp (p : ℕ) [Fact p.Prime] [CharP K p]
    {a : ℕ} (hpa : p ≤ a) (ha2p : a < 2 * p) {N : ℕ} (hN : p + 1 ≤ N)
    {r : MvPolynomial (Fin a) K} (hr : r.IsSymmetric) (hhom : r.IsHomogeneous N) :
    ∃ (j τ : MvPolynomial (Fin a) K) (hj : j.IsSymmetric),
      r = j + τ * MvPolynomial.esymm (Fin a) K p ∧
      j.IsHomogeneous N ∧
      (⟨j, hj⟩ : MvPolynomial.symmetricSubalgebra (Fin a) K) ∈ powerSumIdeal K a ∧
      τ.IsSymmetric ∧ τ.IsHomogeneous (N - p) := by
  have hp : p.Prime := Fact.out
  let eAlg := MvPolynomial.esymmAlgEquiv (Fin a) K (Fintype.card_fin a)
  let z : MvPolynomial.symmetricSubalgebra (Fin a) K := ⟨r, hr⟩
  let P := eAlg.symm z
  let ip : Fin a := ⟨p - 1, by have := hp.pos; omega⟩
  have hip1 : ip.1 + 1 = p := by simp [ip]; have := hp.pos; omega
  let Sdiv := P.support.filter fun m ↦ ∀ i ∈ m.support, p ∣ i.1 + 1
  let Sndiv := P.support.filter fun m ↦ ¬ ∀ i ∈ m.support, p ∣ i.1 + 1
  let Pdiv : MvPolynomial (Fin a) K := ∑ m ∈ Sdiv, MvPolynomial.monomial m (P.coeff m)
  let Pndiv : MvPolynomial (Fin a) K := ∑ m ∈ Sndiv, MvPolynomial.monomial m (P.coeff m)
  have hP_split : P = Pndiv + Pdiv := by
    rw [P.as_sum, add_comm]
    exact (Finset.sum_filter_add_sum_filter_not P.support _ _).symm
  have hdiv_mip : ∀ m ∈ Sdiv, 1 ≤ m ip := fun m hm ↦ by
    have hm_supp : m ∈ P.support := (Finset.mem_filter.mp hm).1
    have hall : ∀ i ∈ m.support, p ∣ i.1 + 1 := (Finset.mem_filter.mp hm).2
    have hw := esymmAlgEquiv_symm_support_weightedDeg z hhom m hm_supp
    have hsupp_sub : ∀ i ∈ m.support, i = ip := fun i hi ↦ by
      obtain ⟨q, hq⟩ := hall i hi
      have hq1 : q = 1 := by
        have hi_lt : i.1 < a := i.2
        rcases q with _ | _ | q'
        · simp at hq
        · rfl
        · have : 2 * p ≤ p * (q' + 1 + 1) := by nlinarith
          omega
      subst hq1; ext; simp [ip]; omega
    have hsum_single : ∑ i : Fin a, (i.1 + 1) * m i = p * m ip := by
      rw [Finset.sum_eq_single ip]
      · rw [hip1]
      · intro i _ hip_ne
        have hmi0 : m i = 0 := by
          by_contra hne; exact hip_ne (hsupp_sub i (Finsupp.mem_support_iff.mpr hne))
        simp [hmi0]
      · intro h; exact (h (Finset.mem_univ ip)).elim
    rw [hsum_single] at hw
    by_contra hlt
    have h0 : m ip = 0 := by omega
    rw [h0, mul_zero] at hw; omega
  let Q : MvPolynomial (Fin a) K :=
    ∑ m ∈ Sdiv, MvPolynomial.monomial (m - Finsupp.single ip 1) (P.coeff m)
  have hPdiv_eq : Pdiv = Q * MvPolynomial.X ip := by
    simp only [Pdiv, Q, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have h1 := hdiv_mip m hm
    have hsplit : m = (m - Finsupp.single ip 1) + Finsupp.single ip 1 := by
      ext j; simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
      by_cases hj : ip = j
      · subst hj; simp only [↓reduceIte]; omega
      · simp [hj]
    rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one, ← hsplit]
  let jSym : MvPolynomial.symmetricSubalgebra (Fin a) K := eAlg Pndiv
  let τSym : MvPolynomial.symmetricSubalgebra (Fin a) K := eAlg Q
  refine ⟨jSym.1, τSym.1, jSym.2, ?_, ?_, ?_, τSym.2, ?_⟩
  · have hz_eq : z = jSym + τSym * eAlg (MvPolynomial.X ip) := by
      have h1 : z = eAlg P := (eAlg.apply_symm_apply z).symm
      rw [h1, hP_split, hPdiv_eq, map_add, map_mul]
    have := congrArg Subtype.val hz_eq
    simpa [z, eAlg, MvPolynomial.esymmAlgHom, hip1] using this
  · simp only [jSym, Pndiv, map_sum, AddSubmonoidClass.coe_finsetSum]
    refine MvPolynomial.IsHomogeneous.sum _ _ _ fun m hm ↦ ?_
    have hw := esymmAlgEquiv_symm_support_weightedDeg z hhom m (Finset.mem_filter.mp hm).1
    rw [← hw]
    exact isHomogeneous_esymmAlgEquiv_monomial m (P.coeff m)
  · rw [(normal_form_lemma2_powerSumIdeal p a).1]
    simp only [jSym, Pndiv, map_sum]
    refine Ideal.sum_mem _ fun m hm ↦ ?_
    have hnot := (Finset.mem_filter.mp hm).2
    push Not at hnot
    obtain ⟨i, hi_supp, hi_nd⟩ := hnot
    exact esymmAlgEquiv_monomial_mem_nonPrimeEsymmIdeal p a m (P.coeff m) hi_supp hi_nd
  · simp only [τSym, Q, map_sum, AddSubmonoidClass.coe_finsetSum]
    refine MvPolynomial.IsHomogeneous.sum _ _ _ fun m hm ↦ ?_
    have hw := esymmAlgEquiv_symm_support_weightedDeg z hhom m (Finset.mem_filter.mp hm).1
    have h1 := hdiv_mip m hm
    let m' : Fin a →₀ ℕ := m - Finsupp.single ip 1
    have hw' : ∑ i : Fin a, (i.1 + 1) * m' i = N - p := by
      have hdiff : (∑ i : Fin a, (i.1 + 1) * m' i) + p =
          ∑ i : Fin a, (i.1 + 1) * m i := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ip),
          ← Finset.add_sum_erase _ _ (Finset.mem_univ ip)]
        have herase : ∑ i ∈ Finset.univ.erase ip, (i.1 + 1) * m' i =
            ∑ i ∈ Finset.univ.erase ip, (i.1 + 1) * m i :=
          Finset.sum_congr rfl fun i hi ↦ by
            have hne : ip ≠ i := (Finset.mem_erase.mp hi).1.symm
            simp [m', Finsupp.tsub_apply, hne]
        rw [herase]
        simp only [m', Finsupp.tsub_apply, Finsupp.single_eq_same, hip1]
        have : p * (m ip - 1) + p = p * m ip := by
          calc p * (m ip - 1) + p = p * (m ip - 1 + 1) := by ring
            _ = p * m ip := by rw [Nat.sub_add_cancel h1]
        omega
      omega
    rw [← hw']
    exact isHomogeneous_esymmAlgEquiv_monomial m' (P.coeff m)

/-- `e_1 + C lam * e_p` is symmetric. -/
lemma e1_add_C_mul_ep_isSymmetric (a p : ℕ) (lam : K) :
    (MvPolynomial.esymm (Fin a) K 1 +
      MvPolynomial.C lam * MvPolynomial.esymm (Fin a) K p).IsSymmetric := by
  intro σ
  simp only [map_add, map_mul, rename_C, esymm_isSymmetric (Fin a) K 1 σ,
    esymm_isSymmetric (Fin a) K p σ]

/-- **Normal Form Theorem 4(a)** (`results/half-spin-oddp-normal-form-note.md` §2, `fbd0a2b`):
for every prime `p`, field `K` of characteristic `p`, `a < p`, and symmetric `f` with
`HasOrderGe (f - e_1) 2`, `f` has the same full Jordan type as `e_1` on `Alt_d` for every `d`. -/
theorem normal_form_theorem4_a_lt_p (p : ℕ) [Fact p.Prime] [CharP K p] {a : ℕ} (hap : a < p)
    {f : MvPolynomial (Fin a) K} (hf : f.IsSymmetric)
    (hord : HasOrderGe (f - MvPolynomial.esymm (Fin a) K 1) 2) :
    ∀ d : ℕ, SameJTOnAlt hf (esymm_isSymmetric (Fin a) K 1) d := by
  have he1_eq : MvPolynomial.esymm (Fin a) K 1 +
      MvPolynomial.C (0 : K) * MvPolynomial.esymm (Fin a) K p =
      MvPolynomial.esymm (Fin a) K 1 := by simp
  have hstep : ∀ k : ℕ, ∃ (g : MvPolynomial (Fin a) K) (hg : g.IsSymmetric),
      HasOrderGe (g - MvPolynomial.esymm (Fin a) K 1) (k + 2) ∧
      ∀ d : ℕ, SameJTOnAlt hg hf d := by
    intro k
    induction k with
    | zero => exact ⟨f, hf, hord, fun d ↦ SameJTOnAlt.refl hf d⟩
    | succ k ih =>
      obtain ⟨g, hg, hgord, hgjt⟩ := ih
      have hord0 : HasOrderGe (g - (MvPolynomial.esymm (Fin a) K 1 +
          MvPolynomial.C (0 : K) * MvPolynomial.esymm (Fin a) K p)) (k + 2) := by
        rwa [he1_eq]
      have hsym_sub : (g - (MvPolynomial.esymm (Fin a) K 1 +
          MvPolynomial.C (0 : K) * MvPolynomial.esymm (Fin a) K p)).IsSymmetric := by
        rw [he1_eq]; exact hg.sub (esymm_isSymmetric (Fin a) K 1)
      have hrN_sym := homogeneousComponent_isSymmetric (k + 2) hsym_sub
      have hrN_hom := MvPolynomial.homogeneousComponent_isHomogeneous (k + 2)
        (g - (MvPolynomial.esymm (Fin a) K 1 +
          MvPolynomial.C (0 : K) * MvPolynomial.esymm (Fin a) K p))
      have hrN_mem := mem_powerSumIdeal_of_a_lt_prime p hap (k + 2) (by omega) hrN_sym hrN_hom
      obtain ⟨g', hg', hg'ord, hg'jt⟩ :=
        (normal_form_lemma3_order_reduction p a 0 hg (by omega) hord0).1 ⟨hrN_sym, hrN_mem⟩
      rw [he1_eq] at hg'ord
      exact ⟨g', hg', hg'ord, fun d ↦ (hg'jt d).trans (hgjt d)⟩
  intro d
  obtain ⟨g, hg, hgord, hgjt⟩ := hstep (a * (d - 1))
  have hge : HasOrderGe (g - MvPolynomial.esymm (Fin a) K 1) (a * (d - 1) + 1) :=
    fun m hm ↦ by have := hgord m hm; omega
  exact (hgjt d).symm.trans (sameJTOnAlt_of_sub_hasOrderGe K hg (esymm_isSymmetric (Fin a) K 1) hge)

/-- Helper: removing all terms of order `≥ p + 1` from `e_1 + λ e_p + O(p + 1)` when `λ ≠ 0` and
`p ≤ a < 2p`. -/
private lemma normal_form_remove_above_p (p : ℕ) [Fact p.Prime] [CharP K p]
    {a : ℕ} (hpa : p ≤ a) (ha2p : a < 2 * p) {lam : K} (hlam : lam ≠ 0)
    {f : MvPolynomial (Fin a) K} (hf : f.IsSymmetric)
    (hord : HasOrderGe (f - (MvPolynomial.esymm (Fin a) K 1 +
      MvPolynomial.C lam * MvPolynomial.esymm (Fin a) K p)) (p + 1)) :
    ∀ d : ℕ, SameJTOnAlt hf (e1_add_C_mul_ep_isSymmetric a p lam) d := by
  have hp : p.Prime := Fact.out
  let f0 := MvPolynomial.esymm (Fin a) K 1 + MvPolynomial.C lam * MvPolynomial.esymm (Fin a) K p
  have hf0 : f0.IsSymmetric := e1_add_C_mul_ep_isSymmetric a p lam
  have hstep : ∀ k : ℕ, ∃ (g : MvPolynomial (Fin a) K) (hg : g.IsSymmetric),
      HasOrderGe (g - f0) (p + 1 + k) ∧ ∀ d : ℕ, SameJTOnAlt hg hf d := by
    intro k
    induction k with
    | zero => exact ⟨f, hf, hord, fun d ↦ SameJTOnAlt.refl hf d⟩
    | succ k ih =>
      obtain ⟨g, hg, hgord, hgjt⟩ := ih
      have hN2 : 2 ≤ p + 1 + k := by have := hp.two_le; omega
      have hNp : p + 1 ≤ p + 1 + k := by omega
      have hrN_sym := homogeneousComponent_isSymmetric (p + 1 + k) (hg.sub hf0)
      have hrN_hom := MvPolynomial.homogeneousComponent_isHomogeneous (p + 1 + k) (g - f0)
      obtain ⟨j, τ, hj, hr_eq, _, hj_mem, hτ_sym, hτ_hom⟩ :=
        sym_deg_gt_p_decomp p hpa ha2p hNp hrN_sym hrN_hom
      obtain ⟨g₁, hg₁, hg₁ord, hg₁rN, hg₁jt⟩ :=
        normal_form_sub_ep_term p a hlam hg hNp hgord hτ_sym hτ_hom
      have hg₁rN_eq : MvPolynomial.homogeneousComponent (p + 1 + k) (g₁ - f0) = j := by
        rw [hg₁rN, hr_eq]; ring
      have hg₁rN_sym : (MvPolynomial.homogeneousComponent (p + 1 + k) (g₁ - f0)).IsSymmetric := by
        rwa [hg₁rN_eq]
      have hg₁rN_mem : (⟨MvPolynomial.homogeneousComponent (p + 1 + k) (g₁ - f0), hg₁rN_sym⟩ :
          MvPolynomial.symmetricSubalgebra (Fin a) K) ∈ powerSumIdeal K a := by
        simpa only [hg₁rN_eq] using hj_mem
      obtain ⟨g₂, hg₂, hg₂ord, hg₂jt⟩ :=
        (normal_form_lemma3_order_reduction p a lam hg₁ hN2 hg₁ord).1 ⟨hg₁rN_sym, hg₁rN_mem⟩
      exact ⟨g₂, hg₂, hg₂ord, fun d ↦ (hg₂jt d).trans ((hg₁jt d).trans (hgjt d))⟩
  intro d
  obtain ⟨g, hg, hgord, hgjt⟩ := hstep (a * (d - 1))
  have hge : HasOrderGe (g - f0) (a * (d - 1) + 1) :=
    fun m hm ↦ by have := hgord m hm; omega
  exact (hgjt d).symm.trans (sameJTOnAlt_of_sub_hasOrderGe K hg hf0 hge)

/-- **Normal Form Theorem 4(b)** (`results/half-spin-oddp-normal-form-note.md` §2, `fbd0a2b`):
for every prime `p`, field `K` of characteristic `p`, `p ≤ a < 2p`, and symmetric `f` with
`HasOrderGe (f - e_1) 2`:
1. there exist `λ ∈ K` and `g ∈ Sym` with `HasOrderGe g (p + 1)` such that
   `f ~ e_1 + λ e_p + g` on `Alt_d` for every `d`;
2. whenever `λ ≠ 0`, `f ~ e_1 + λ e_p` on `Alt_d` for every `d`;
3. moreover, if `∃ c : K, c ^ (p - 1) = λ⁻¹` (in particular whenever `λ = 1` or `K` is
   algebraically closed), then `f ~ e_1 + e_p` on `Alt_d` for every `d`. -/
theorem normal_form_theorem4_p_le_a_lt_2p (p : ℕ) [Fact p.Prime] [CharP K p]
    {a : ℕ} (hpa : p ≤ a) (ha2p : a < 2 * p)
    {f : MvPolynomial (Fin a) K} (hf : f.IsSymmetric)
    (hord : HasOrderGe (f - MvPolynomial.esymm (Fin a) K 1) 2) :
    ∃ (lam : K) (g : MvPolynomial (Fin a) K) (hg : g.IsSymmetric),
      HasOrderGe g (p + 1) ∧
      (∀ d : ℕ, SameJTOnAlt hf ((e1_add_C_mul_ep_isSymmetric a p lam).add hg) d) ∧
      (lam ≠ 0 → ∀ d : ℕ, SameJTOnAlt hf (e1_add_C_mul_ep_isSymmetric a p lam) d) ∧
      (lam ≠ 0 → (∃ c : K, c ^ (p - 1) = lam⁻¹) →
        ∀ d : ℕ, SameJTOnAlt hf
          ((esymm_isSymmetric (Fin a) K 1).add (esymm_isSymmetric (Fin a) K p)) d) := by
  have hp : p.Prime := Fact.out
  have he1_eq : MvPolynomial.esymm (Fin a) K 1 +
      MvPolynomial.C (0 : K) * MvPolynomial.esymm (Fin a) K p =
      MvPolynomial.esymm (Fin a) K 1 := by simp
  -- Remove degrees `2 ≤ N < p` using Lemma 3(i) with `λ = 0`.
  have hlt_p : ∀ k : ℕ, k + 2 ≤ p → ∃ (h : MvPolynomial (Fin a) K) (hh : h.IsSymmetric),
      HasOrderGe (h - MvPolynomial.esymm (Fin a) K 1) (k + 2) ∧
      ∀ d : ℕ, SameJTOnAlt hh hf d := by
    intro k
    induction k with
    | zero => intro _; exact ⟨f, hf, hord, fun d ↦ SameJTOnAlt.refl hf d⟩
    | succ k ih =>
      intro hk
      obtain ⟨h, hh, hhord, hhjt⟩ := ih (by omega)
      have hord0 : HasOrderGe (h - (MvPolynomial.esymm (Fin a) K 1 +
          MvPolynomial.C (0 : K) * MvPolynomial.esymm (Fin a) K p)) (k + 2) := by
        rwa [he1_eq]
      have hrN_sym := homogeneousComponent_isSymmetric (k + 2) (hh.sub (esymm_isSymmetric _ K 1))
      have hrN_hom := MvPolynomial.homogeneousComponent_isHomogeneous (k + 2)
        (h - MvPolynomial.esymm (Fin a) K 1)
      have hrN_mem := mem_powerSumIdeal_of_homogeneous_lt_prime p a (k + 2) (by omega) (by omega)
        hrN_sym hrN_hom
      have hrN_sym' : (MvPolynomial.homogeneousComponent (k + 2)
          (h - (MvPolynomial.esymm (Fin a) K 1 +
            MvPolynomial.C (0 : K) * MvPolynomial.esymm (Fin a) K p))).IsSymmetric := by
        rwa [he1_eq]
      have hrN_mem' : (⟨MvPolynomial.homogeneousComponent (k + 2)
          (h - (MvPolynomial.esymm (Fin a) K 1 +
            MvPolynomial.C (0 : K) * MvPolynomial.esymm (Fin a) K p)), hrN_sym'⟩ :
          MvPolynomial.symmetricSubalgebra (Fin a) K) ∈ powerSumIdeal K a := by
        simpa only [he1_eq] using hrN_mem
      obtain ⟨h', hh', hh'ord, hh'jt⟩ :=
        (normal_form_lemma3_order_reduction p a 0 hh (by omega) hord0).1 ⟨hrN_sym', hrN_mem'⟩
      rw [he1_eq] at hh'ord
      exact ⟨h', hh', hh'ord, fun d ↦ (hh'jt d).trans (hhjt d)⟩
  obtain ⟨h, hh, hhord, hhjt⟩ := hlt_p (p - 2) (by have := hp.two_le; omega)
  have hhord_p : HasOrderGe (h - MvPolynomial.esymm (Fin a) K 1) p := by
    have h2 : p - 2 + 2 = p := by have := hp.two_le; omega
    rwa [h2] at hhord
  -- Split degree `p` into `lam * e_p + j` with `j ∈ J`, then remove `j` by Lemma 3(i).
  have hrp_sym := homogeneousComponent_isSymmetric p (hh.sub (esymm_isSymmetric (Fin a) K 1))
  have hrp_hom := MvPolynomial.homogeneousComponent_isHomogeneous p
    (h - MvPolynomial.esymm (Fin a) K 1)
  obtain ⟨lam, j, hj, hrp_eq, hj_mem⟩ := sym_deg_p_decomp p hpa ha2p hrp_sym hrp_hom
  have hhord_lam : HasOrderGe (h - (MvPolynomial.esymm (Fin a) K 1 +
      MvPolynomial.C lam * MvPolynomial.esymm (Fin a) K p)) p := by
    intro m hm
    by_contra hlt
    push Not at hlt
    have hsub : h - (MvPolynomial.esymm (Fin a) K 1 +
        MvPolynomial.C lam * MvPolynomial.esymm (Fin a) K p) =
        (h - MvPolynomial.esymm (Fin a) K 1) -
          MvPolynomial.C lam * MvPolynomial.esymm (Fin a) K p := by ring
    rw [hsub] at hm
    have h1 : m ∉ (h - MvPolynomial.esymm (Fin a) K 1).support := fun hmem ↦
      Nat.not_le_of_gt hlt (hhord_p m hmem)
    have h2 : m ∉ (MvPolynomial.C lam * MvPolynomial.esymm (Fin a) K p).support := by
      intro hmem
      have hhom_ep : (MvPolynomial.C lam * MvPolynomial.esymm (Fin a) K p).IsHomogeneous p := by
        simpa using (MvPolynomial.isHomogeneous_C (Fin a) lam).mul (isHomogeneous_esymm_fin a p)
      have hdeg := hhom_ep (MvPolynomial.mem_support_iff.mp hmem)
      rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp)] at hdeg
      simp only [smul_eq_mul, Pi.one_apply, mul_one] at hdeg
      omega
    have h3 := MvPolynomial.mem_support_iff.mp hm
    have hsub_c : ((h - MvPolynomial.esymm (Fin a) K 1) -
        MvPolynomial.C lam * MvPolynomial.esymm (Fin a) K p).coeff m =
        (h - MvPolynomial.esymm (Fin a) K 1).coeff m -
        (MvPolynomial.C lam * MvPolynomial.esymm (Fin a) K p).coeff m :=
      map_sub (MvPolynomial.lcoeff K m) _ _
    rw [hsub_c, MvPolynomial.notMem_support_iff.mp h1,
      MvPolynomial.notMem_support_iff.mp h2, sub_self] at h3
    exact h3 rfl
  have hrp_lam_eq : MvPolynomial.homogeneousComponent p
      (h - (MvPolynomial.esymm (Fin a) K 1 +
        MvPolynomial.C lam * MvPolynomial.esymm (Fin a) K p)) = j := by
    have hsub : h - (MvPolynomial.esymm (Fin a) K 1 +
        MvPolynomial.C lam * MvPolynomial.esymm (Fin a) K p) =
        (h - MvPolynomial.esymm (Fin a) K 1) -
          MvPolynomial.C lam * MvPolynomial.esymm (Fin a) K p := by ring
    rw [hsub, map_sub, hrp_eq]
    have hhom_ep : (MvPolynomial.C lam * MvPolynomial.esymm (Fin a) K p).IsHomogeneous p := by
      simpa using (MvPolynomial.isHomogeneous_C (Fin a) lam).mul (isHomogeneous_esymm_fin a p)
    rw [MvPolynomial.homogeneousComponent_eq_self hhom_ep]
    ring
  have hrp_lam_sym : (MvPolynomial.homogeneousComponent p
      (h - (MvPolynomial.esymm (Fin a) K 1 +
        MvPolynomial.C lam * MvPolynomial.esymm (Fin a) K p))).IsSymmetric := by
    rwa [hrp_lam_eq]
  have hrp_lam_mem : (⟨MvPolynomial.homogeneousComponent p
      (h - (MvPolynomial.esymm (Fin a) K 1 +
        MvPolynomial.C lam * MvPolynomial.esymm (Fin a) K p)), hrp_lam_sym⟩ :
      MvPolynomial.symmetricSubalgebra (Fin a) K) ∈ powerSumIdeal K a := by
    simpa only [hrp_lam_eq] using hj_mem
  obtain ⟨h', hh', hh'ord, hh'jt⟩ :=
    (normal_form_lemma3_order_reduction p a lam hh hp.two_le hhord_lam).1
      ⟨hrp_lam_sym, hrp_lam_mem⟩
  let g := h' - (MvPolynomial.esymm (Fin a) K 1 +
    MvPolynomial.C lam * MvPolynomial.esymm (Fin a) K p)
  have hg : g.IsSymmetric := hh'.sub (e1_add_C_mul_ep_isSymmetric a p lam)
  have hh'_eq : h' = (MvPolynomial.esymm (Fin a) K 1 +
      MvPolynomial.C lam * MvPolynomial.esymm (Fin a) K p) + g := by simp [g]
  refine ⟨lam, g, hg, hh'ord, fun d ↦ ?_, fun hlam d ↦ ?_, fun hlam ⟨c, hc⟩ d ↦ ?_⟩
  · have hjt : SameJTOnAlt hh' ((e1_add_C_mul_ep_isSymmetric a p lam).add hg) d := by
      intro m; congr 2
      apply LinearMap.ext; intro x; apply Subtype.ext
      change truncMk K a d h' * x.1 = truncMk K a d _ * x.1
      rw [hh'_eq]
    exact (hhjt d).symm.trans ((hh'jt d).symm.trans hjt)
  · exact (hhjt d).symm.trans ((hh'jt d).symm.trans
      (normal_form_remove_above_p p hpa ha2p hlam hh' hh'ord d))
  · -- Scale `y_i ↦ c • y_i` and multiply by `c⁻¹`.
    have hstep1 := (hhjt d).symm.trans ((hh'jt d).symm.trans
      (normal_form_remove_above_p p hpa ha2p hlam hh' hh'ord d))
    have hc0 : c ≠ 0 := by
      intro h0; subst h0
      have hp1 : 0 < p - 1 := by have := hp.two_le; omega
      rw [zero_pow (by omega)] at hc
      exact inv_ne_zero hlam hc.symm
    have hUeq : ∀ (σ : Equiv.Perm (Fin a)) (i : Fin a),
        rename σ (MvPolynomial.C c : MvPolynomial (Fin a) K) = MvPolynomial.C c :=
      fun _ _ ↦ by simp
    have hsubst := normal_form_lemma1_unit_and_subst.2
      (fun _ ↦ MvPolynomial.C c) c hc0 (fun _ ↦ by simp) hUeq
      (e1_add_C_mul_ep_isSymmetric a p lam) d
    have hunit := normal_form_lemma1_unit_and_subst.1
      (u := MvPolynomial.C c⁻¹)
      (f := aeval (fun i : Fin a ↦ MvPolynomial.X i * MvPolynomial.C c)
        (MvPolynomial.esymm (Fin a) K 1 + MvPolynomial.C lam * MvPolynomial.esymm (Fin a) K p))
      (fun _ ↦ by simp)
      (aeval_mul_equivariant_isSymmetric _ hUeq (e1_add_C_mul_ep_isSymmetric a p lam))
      (by simp [hc0]) d
    have hscale_eq : MvPolynomial.C c⁻¹ *
        aeval (fun i : Fin a ↦ MvPolynomial.X i * MvPolynomial.C c)
          (MvPolynomial.esymm (Fin a) K 1 + MvPolynomial.C lam * MvPolynomial.esymm (Fin a) K p) =
        MvPolynomial.esymm (Fin a) K 1 + MvPolynomial.esymm (Fin a) K p := by
      have haeval_hom : ∀ (k : ℕ) (q : MvPolynomial (Fin a) K), q.IsHomogeneous k →
          aeval (fun i : Fin a ↦ MvPolynomial.X i * MvPolynomial.C c) q =
            MvPolynomial.C (c ^ k) * q := by
        intro k q hq
        rw [q.as_sum, map_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun m hm ↦ ?_
        rw [aeval_monomial, algebraMap_eq]
        have hdeg := hq (MvPolynomial.mem_support_iff.mp hm)
        rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp)] at hdeg
        simp only [smul_eq_mul, Pi.one_apply, mul_one] at hdeg
        rw [Finsupp.prod_fintype _ _ (fun _ ↦ by simp),
          Finset.prod_congr rfl (fun i _ ↦ mul_pow (MvPolynomial.X i) (MvPolynomial.C c) (m i)),
          Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hdeg, ← map_pow,
          monomial_eq, Finsupp.prod_fintype _ _ (fun _ ↦ by simp)]
        ring
      rw [map_add, map_mul, aeval_C, algebraMap_eq,
        haeval_hom 1 _ (isHomogeneous_esymm_fin a 1),
        haeval_hom p _ (isHomogeneous_esymm_fin a p),
        pow_one, mul_add, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hc0, map_one, one_mul]
      congr 1
      have hpow : c⁻¹ * (lam * c ^ p) = 1 := by
        have hp1 : p = (p - 1) + 1 := by have := hp.two_le; omega
        rw [hp1, pow_succ, hc]
        field_simp [hc0, hlam]
      calc MvPolynomial.C c⁻¹ * (MvPolynomial.C lam * (MvPolynomial.C (c ^ p) *
            MvPolynomial.esymm (Fin a) K p))
          = MvPolynomial.C (c⁻¹ * (lam * c ^ p)) * MvPolynomial.esymm (Fin a) K p := by
              simp only [map_mul]; ring
        _ = MvPolynomial.esymm (Fin a) K p := by rw [hpow, map_one, one_mul]
    have hCinv : (MvPolynomial.C c⁻¹ : MvPolynomial (Fin a) K).IsSymmetric := fun _ ↦ by simp
    have hjt_eq : SameJTOnAlt
        (hCinv.mul (aeval_mul_equivariant_isSymmetric _ hUeq (e1_add_C_mul_ep_isSymmetric a p lam)))
        ((esymm_isSymmetric (Fin a) K 1).add (esymm_isSymmetric (Fin a) K p)) d := by
      intro m; congr 2
      apply LinearMap.ext; intro x; apply Subtype.ext
      change truncMk K a d _ * x.1 = truncMk K a d _ * x.1
      rw [hscale_eq]
    exact hstep1.trans (hsubst.symm.trans (hunit.symm.trans hjt_eq))

/-- Truncated exponential `∑_{k=0}^p t^k / k!` over `ℚ`. -/
private noncomputable def expTruncQ {a : ℕ} (p : ℕ) (t : MvPolynomial (Fin a) ℚ) :
    MvPolynomial (Fin a) ℚ :=
  ∑ k ∈ Finset.range (p + 1), MvPolynomial.C ((k.factorial : ℚ)⁻¹) * t ^ k

/-- Two-variable truncated exponential law `expTruncQ p A * expTruncQ p B ≡ expTruncQ p (A + B)`
modulo order `≥ p + 1`. -/
private lemma hasOrderGe_expTruncQ_mul_sub {a : ℕ} (p : ℕ) {A B : MvPolynomial (Fin a) ℚ}
    (hA : HasOrderGe A 1) (hB : HasOrderGe B 1) :
    HasOrderGe (expTruncQ p A * expTruncQ p B - expTruncQ p (A + B)) (p + 1) := by
  have hprod : expTruncQ p A * expTruncQ p B =
      ∑ kl ∈ Finset.range (p + 1) ×ˢ Finset.range (p + 1),
        MvPolynomial.C ((kl.1.factorial : ℚ)⁻¹ * (kl.2.factorial : ℚ)⁻¹) *
          (A ^ kl.1 * B ^ kl.2) := by
    rw [expTruncQ, expTruncQ, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    rw [map_mul]; ring
  let S := Finset.range (p + 1) ×ˢ Finset.range (p + 1)
  have hsplit : expTruncQ p A * expTruncQ p B =
      (∑ kl ∈ S with kl.1 + kl.2 ≤ p,
        MvPolynomial.C ((kl.1.factorial : ℚ)⁻¹ * (kl.2.factorial : ℚ)⁻¹) *
          (A ^ kl.1 * B ^ kl.2)) +
      (∑ kl ∈ S with ¬ kl.1 + kl.2 ≤ p,
        MvPolynomial.C ((kl.1.factorial : ℚ)⁻¹ * (kl.2.factorial : ℚ)⁻¹) *
          (A ^ kl.1 * B ^ kl.2)) := by
    rw [hprod]
    exact (Finset.sum_filter_add_sum_filter_not S (fun kl ↦ kl.1 + kl.2 ≤ p) _).symm
  have hlow : (∑ kl ∈ S with kl.1 + kl.2 ≤ p,
        MvPolynomial.C ((kl.1.factorial : ℚ)⁻¹ * (kl.2.factorial : ℚ)⁻¹) *
          (A ^ kl.1 * B ^ kl.2)) = expTruncQ p (A + B) := by
    have hfib := (Finset.sum_fiberwise_of_maps_to (s := S.filter fun kl ↦ kl.1 + kl.2 ≤ p)
      (t := Finset.range (p + 1)) (g := fun kl : ℕ × ℕ ↦ kl.1 + kl.2)
      (fun kl hkl ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hkl).2))
      (fun kl ↦ MvPolynomial.C ((kl.1.factorial : ℚ)⁻¹ * (kl.2.factorial : ℚ)⁻¹) *
        (A ^ kl.1 * B ^ kl.2))).symm
    rw [hfib, expTruncQ]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hnp : n ≤ p := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
    rw [add_pow, Finset.mul_sum]
    refine Finset.sum_bij (fun kl _ ↦ kl.1) ?_ ?_ ?_ ?_
    · intro kl hkl
      have hsum : kl.1 + kl.2 = n := (Finset.mem_filter.mp hkl).2
      exact Finset.mem_range.mpr (by omega)
    · intro kl₁ hkl₁ kl₂ hkl₂ h1
      have hs1 : kl₁.1 + kl₁.2 = n := (Finset.mem_filter.mp hkl₁).2
      have hs2 : kl₂.1 + kl₂.2 = n := (Finset.mem_filter.mp hkl₂).2
      exact Prod.ext h1 (by omega)
    · intro k hk
      have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      refine ⟨(k, n - k), ?_, rfl⟩
      simp only [Finset.mem_filter, S, Finset.mem_product, Finset.mem_range]
      omega
    · intro kl hkl
      have hsum : kl.1 + kl.2 = n := (Finset.mem_filter.mp hkl).2
      have hk2 : n - kl.1 = kl.2 := by omega
      rw [hk2]
      have hfac : ((kl.1.factorial : ℚ)⁻¹ * (kl.2.factorial : ℚ)⁻¹) =
          ((n.factorial : ℚ)⁻¹ * (n.choose kl.1 : ℚ)) := by
        have hch := Nat.choose_mul_factorial_mul_factorial (show kl.1 ≤ n by omega)
        rw [hk2] at hch
        have hq : (n.choose kl.1 : ℚ) * (kl.1.factorial : ℚ) * (kl.2.factorial : ℚ) =
            (n.factorial : ℚ) := by exact_mod_cast hch
        have h1 : (kl.1.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have h2 : (kl.2.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have hn0 : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        field_simp
        linarith
      rw [hfac, map_mul, ← map_natCast MvPolynomial.C (n.choose kl.1)]
      ring
  rw [hsplit, hlow, add_sub_cancel_left]
  refine hasOrderGe_sum fun kl hkl ↦ ?_
  have hgt : p + 1 ≤ kl.1 + kl.2 := by
    have := (Finset.mem_filter.mp hkl).2; omega
  have hC0 : HasOrderGe (MvPolynomial.C ((kl.1.factorial : ℚ)⁻¹ * (kl.2.factorial : ℚ)⁻¹) :
      MvPolynomial (Fin a) ℚ) 0 := fun _ _ ↦ Nat.zero_le _
  have h1 : HasOrderGe (A ^ kl.1) kl.1 := by simpa [Nat.mul_one] using hasOrderGe_pow hA kl.1
  have h2 : HasOrderGe (B ^ kl.2) kl.2 := by simpa [Nat.mul_one] using hasOrderGe_pow hB kl.2
  exact hasOrderGe_mono (by omega) (hasOrderGe_mul hC0 (hasOrderGe_mul h1 h2))

/-- Integer Wilson polynomial `Q_p(t) = ∑_{k=0}^{p-1} ((p-1)!/k!) t^k + w_p t^p` where
`w_p = ((p - 1)! + 1) / p`. -/
private noncomputable def wilsonPoly {R : Type*} [CommRing R] (p : ℕ) (t : R) : R :=
  (∑ k ∈ Finset.range p, (((p - 1).factorial / k.factorial : ℕ) : R) * t ^ k) +
    ((((p - 1).factorial + 1) / p : ℕ) : R) * t ^ p

/-- Over `ℚ`, `wilsonPoly p t = C (p-1)! * (expTruncQ p t + C (p⁻¹) * t^p)` and the product identity
holds modulo order `≥ p + 1`. -/
private lemma wilsonPoly_Q_identities {a : ℕ} (p : ℕ) [Fact p.Prime] :
    (∀ t : MvPolynomial (Fin a) ℚ,
      wilsonPoly p t = MvPolynomial.C ((p - 1).factorial : ℚ) *
        (expTruncQ p t + MvPolynomial.C ((p : ℚ)⁻¹) * t ^ p)) ∧
    HasOrderGe
      ((∏ i : Fin a, (expTruncQ p (MvPolynomial.X i) +
          MvPolynomial.C ((p : ℚ)⁻¹) * MvPolynomial.X i ^ p)) -
        (expTruncQ p (MvPolynomial.esymm (Fin a) ℚ 1) +
          MvPolynomial.C ((p : ℚ)⁻¹) * (MvPolynomial.esymm (Fin a) ℚ 1) ^ p) -
        MvPolynomial.C ((p : ℚ)⁻¹) *
          (MvPolynomial.psum (Fin a) ℚ p - (MvPolynomial.esymm (Fin a) ℚ 1) ^ p)) (p + 1) := by
  have hp : p.Prime := Fact.out
  have hwilson_dvd : p ∣ (p - 1).factorial + 1 := by
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    rw [ZMod.wilsons_lemma p, neg_add_cancel]
  let w : ℕ := ((p - 1).factorial + 1) / p
  have hpw : p * w = (p - 1).factorial + 1 := Nat.mul_div_cancel' hwilson_dvd
  let PQ (t : MvPolynomial (Fin a) ℚ) : MvPolynomial (Fin a) ℚ :=
    expTruncQ p t + MvPolynomial.C ((p : ℚ)⁻¹) * t ^ p
  constructor
  · intro t
    simp only [wilsonPoly, expTruncQ, Finset.sum_range_succ, mul_add, Finset.mul_sum]
    have hlow : ∑ k ∈ Finset.range p,
        (((p - 1).factorial / k.factorial : ℕ) : MvPolynomial (Fin a) ℚ) * t ^ k =
        ∑ k ∈ Finset.range p, MvPolynomial.C ((p - 1).factorial : ℚ) *
          (MvPolynomial.C ((k.factorial : ℚ)⁻¹) * t ^ k) := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkp : k ≤ p - 1 := by have := Finset.mem_range.mp hk; omega
      have hdvd : k.factorial ∣ (p - 1).factorial := Nat.factorial_dvd_factorial hkp
      have hdiv : (((p - 1).factorial / k.factorial : ℕ) : ℚ) =
          ((p - 1).factorial : ℚ) * (k.factorial : ℚ)⁻¹ := by
        have hmul : (((p - 1).factorial / k.factorial : ℕ) : ℚ) * (k.factorial : ℚ) =
            ((p - 1).factorial : ℚ) := by exact_mod_cast Nat.div_mul_cancel hdvd
        have hkne : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
        field_simp
        exact hmul
      rw [← map_natCast (MvPolynomial.C (σ := Fin a) (R := ℚ)), hdiv, map_mul, mul_assoc]
    rw [hlow, add_assoc]
    congr 1
    have hw_q : (w : ℚ) = ((p - 1).factorial : ℚ) * ((p.factorial : ℚ)⁻¹ + (p : ℚ)⁻¹) := by
      have hp_ne : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
      have hpf : (p.factorial : ℚ) = (p : ℚ) * ((p - 1).factorial : ℚ) := by
        have := Nat.mul_factorial_pred hp.ne_zero
        exact_mod_cast this.symm
      have hpm1_ne : ((p - 1).factorial : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hpw_q : (p : ℚ) * (w : ℚ) = ((p - 1).factorial : ℚ) + 1 := by exact_mod_cast hpw
      rw [hpf]
      field_simp
      linarith
    rw [← map_natCast (MvPolynomial.C (σ := Fin a) (R := ℚ))]
    change MvPolynomial.C (w : ℚ) * t ^ p = _
    rw [hw_q, map_mul, map_add]
    ring
  · have hQ_exp_prod : ∀ s : Finset (Fin a),
        HasOrderGe ((∏ i ∈ s, expTruncQ p (MvPolynomial.X i)) -
          expTruncQ p (∑ i ∈ s, MvPolynomial.X i)) (p + 1) := by
      intro s
      classical
      induction s using Finset.induction_on with
      | empty =>
        simp only [Finset.prod_empty, Finset.sum_empty, expTruncQ]
        have h0 : (∑ k ∈ Finset.range (p + 1),
            MvPolynomial.C ((k.factorial : ℚ)⁻¹) * (0 : MvPolynomial (Fin a) ℚ) ^ k) = 1 := by
          rw [Finset.sum_eq_single 0]
          · simp
          · intro k _ hk0; rw [zero_pow hk0, mul_zero]
          · intro h; exact (h (Finset.mem_range.mpr (Nat.succ_pos p))).elim
        rw [h0, sub_self]; exact hasOrderGe_zero (p + 1)
      | insert j t hjt ih =>
        rw [Finset.prod_insert hjt, Finset.sum_insert hjt]
        have hsplit : expTruncQ p (MvPolynomial.X j) * (∏ i ∈ t, expTruncQ p (MvPolynomial.X i)) -
            expTruncQ p (MvPolynomial.X j + ∑ i ∈ t, MvPolynomial.X i) =
            expTruncQ p (MvPolynomial.X j) *
              ((∏ i ∈ t, expTruncQ p (MvPolynomial.X i)) -
                expTruncQ p (∑ i ∈ t, MvPolynomial.X i)) +
            (expTruncQ p (MvPolynomial.X j) * expTruncQ p (∑ i ∈ t, MvPolynomial.X i) -
              expTruncQ p (MvPolynomial.X j + ∑ i ∈ t, MvPolynomial.X i)) := by ring
        rw [hsplit]
        have h0 : HasOrderGe (expTruncQ p (MvPolynomial.X j)) 0 := fun _ _ ↦ Nat.zero_le _
        have hXj : HasOrderGe (MvPolynomial.X j : MvPolynomial (Fin a) ℚ) 1 :=
          hasOrderGe_of_isHomogeneous (MvPolynomial.isHomogeneous_X ℚ j)
        have hSt : HasOrderGe (∑ i ∈ t, (MvPolynomial.X i : MvPolynomial (Fin a) ℚ)) 1 :=
          hasOrderGe_sum fun i _ ↦ hasOrderGe_of_isHomogeneous (MvPolynomial.isHomogeneous_X ℚ i)
        exact hasOrderGe_add (by simpa using hasOrderGe_mul h0 ih)
          (hasOrderGe_expTruncQ_mul_sub p hXj hSt)
    have hexp_sub1 : ∀ t : MvPolynomial (Fin a) ℚ, HasOrderGe t 1 →
        HasOrderGe (expTruncQ p t - 1) 1 := fun t ht ↦ by
      have he0 : (expTruncQ p t).coeff 0 = 1 := by
        simp only [expTruncQ, MvPolynomial.coeff_sum]
        rw [Finset.sum_eq_single 0]
        · simp
        · intro k _ hk0
          rw [MvPolynomial.coeff_C_mul]
          have ht0 : (t ^ k).coeff 0 = 0 := by
            by_contra hne
            have hge := (hasOrderGe_pow ht k) 0 (MvPolynomial.mem_support_iff.mpr hne)
            simp at hge; omega
          rw [ht0, mul_zero]
        · intro h; exact (h (Finset.mem_range.mpr (Nat.succ_pos p))).elim
      exact hasOrderGe_one_of_coeff_zero (by
        simp [sub_eq_add_neg, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_neg, he0])
    have hprod_sub1 : ∀ s : Finset (Fin a),
        HasOrderGe ((∏ i ∈ s, expTruncQ p (MvPolynomial.X i)) - 1) 1 := fun s ↦ by
      classical
      induction s using Finset.induction_on with
      | empty => simp [hasOrderGe_zero]
      | insert j t hjt ih =>
        rw [Finset.prod_insert hjt]
        have hsp : expTruncQ p (MvPolynomial.X j) * (∏ i ∈ t, expTruncQ p (MvPolynomial.X i)) - 1 =
            (expTruncQ p (MvPolynomial.X j) - 1) * (∏ i ∈ t, expTruncQ p (MvPolynomial.X i)) +
            ((∏ i ∈ t, expTruncQ p (MvPolynomial.X i)) - 1) := by ring
        rw [hsp]
        have hXj : HasOrderGe (MvPolynomial.X j : MvPolynomial (Fin a) ℚ) 1 :=
          hasOrderGe_of_isHomogeneous (MvPolynomial.isHomogeneous_X ℚ j)
        have h0 : HasOrderGe (∏ i ∈ t, expTruncQ p (MvPolynomial.X i)) 0 :=
          fun _ _ ↦ Nat.zero_le _
        have h1 : HasOrderGe ((expTruncQ p (MvPolynomial.X j) - 1) *
            (∏ i ∈ t, expTruncQ p (MvPolynomial.X i))) 1 := by
          simpa using hasOrderGe_mul (hexp_sub1 _ hXj) h0
        exact hasOrderGe_add h1 ih
    have hQ_PQ_prod : ∀ s : Finset (Fin a),
        HasOrderGe ((∏ i ∈ s, PQ (MvPolynomial.X i)) -
          (∏ i ∈ s, expTruncQ p (MvPolynomial.X i)) -
          MvPolynomial.C ((p : ℚ)⁻¹) * ∑ i ∈ s, (MvPolynomial.X i : MvPolynomial (Fin a) ℚ) ^ p)
          (p + 1) := by
      intro s
      classical
      induction s using Finset.induction_on with
      | empty => simp [hasOrderGe_zero]
      | insert j t hjt ih =>
        rw [Finset.prod_insert hjt, Finset.prod_insert hjt, Finset.sum_insert hjt]
        let E_j := expTruncQ p (MvPolynomial.X j)
        let P_t := ∏ i ∈ t, PQ (MvPolynomial.X i)
        let E_t := ∏ i ∈ t, expTruncQ p (MvPolynomial.X i)
        let S_t := ∑ i ∈ t, (MvPolynomial.X i : MvPolynomial (Fin a) ℚ) ^ p
        let c_p : MvPolynomial (Fin a) ℚ := MvPolynomial.C ((p : ℚ)⁻¹)
        have halg : PQ (MvPolynomial.X j) * P_t - E_j * E_t -
            c_p * ((MvPolynomial.X j : MvPolynomial (Fin a) ℚ) ^ p + S_t) =
            PQ (MvPolynomial.X j) * (P_t - E_t - c_p * S_t) +
            (E_j - 1) * (c_p * S_t) +
            (c_p * (MvPolynomial.X j : MvPolynomial (Fin a) ℚ) ^ p) * (E_t - 1) +
            (c_p * (MvPolynomial.X j : MvPolynomial (Fin a) ℚ) ^ p) * (c_p * S_t) := by
          change (E_j + c_p * MvPolynomial.X j ^ p) * P_t - E_j * E_t -
            c_p * (MvPolynomial.X j ^ p + S_t) = _
          ring
        change HasOrderGe (PQ (MvPolynomial.X j) * P_t - E_j * E_t -
            c_p * ((MvPolynomial.X j : MvPolynomial (Fin a) ℚ) ^ p + S_t)) (p + 1)
        rw [halg]
        have hXj : HasOrderGe (MvPolynomial.X j : MvPolynomial (Fin a) ℚ) 1 :=
          hasOrderGe_of_isHomogeneous (MvPolynomial.isHomogeneous_X ℚ j)
        have hXjp : HasOrderGe ((MvPolynomial.X j : MvPolynomial (Fin a) ℚ) ^ p) p := by
          simpa [Nat.mul_one] using hasOrderGe_pow hXj p
        have hStp : HasOrderGe S_t p := hasOrderGe_sum fun i _ ↦ by
          have hXi : HasOrderGe (MvPolynomial.X i : MvPolynomial (Fin a) ℚ) 1 :=
            hasOrderGe_of_isHomogeneous (MvPolynomial.isHomogeneous_X ℚ i)
          simpa [Nat.mul_one] using hasOrderGe_pow hXi p
        have hc0 : HasOrderGe c_p 0 := fun _ _ ↦ Nat.zero_le _
        have hcStp : HasOrderGe (c_p * S_t) p := by simpa using hasOrderGe_mul hc0 hStp
        have hcXjp : HasOrderGe (c_p * (MvPolynomial.X j : MvPolynomial (Fin a) ℚ) ^ p) p := by
          simpa using hasOrderGe_mul hc0 hXjp
        have ht1 : HasOrderGe (PQ (MvPolynomial.X j) * (P_t - E_t - c_p * S_t)) (p + 1) := by
          simpa using hasOrderGe_mul (M := 0) (fun _ _ ↦ Nat.zero_le _) ih
        have ht2 : HasOrderGe ((E_j - 1) * (c_p * S_t)) (p + 1) :=
          hasOrderGe_mono (by omega) (hasOrderGe_mul (hexp_sub1 _ hXj) hcStp)
        have ht3 : HasOrderGe ((c_p * (MvPolynomial.X j : MvPolynomial (Fin a) ℚ) ^ p) * (E_t - 1))
            (p + 1) :=
          hasOrderGe_mono (by omega) (hasOrderGe_mul hcXjp (hprod_sub1 t))
        have ht4 : HasOrderGe ((c_p * (MvPolynomial.X j : MvPolynomial (Fin a) ℚ) ^ p) *
            (c_p * S_t)) (p + 1) :=
          hasOrderGe_mono (by have := hp.two_le; omega) (hasOrderGe_mul hcXjp hcStp)
        exact hasOrderGe_add (hasOrderGe_add (hasOrderGe_add ht1 ht2) ht3) ht4
    have he1_sum : MvPolynomial.esymm (Fin a) ℚ 1 = ∑ i : Fin a, MvPolynomial.X i := by
      rw [MvPolynomial.esymm, Finset.powersetCard_one]; simp
    have hsplit : (∏ i : Fin a, PQ (MvPolynomial.X i)) -
        PQ (MvPolynomial.esymm (Fin a) ℚ 1) -
        MvPolynomial.C ((p : ℚ)⁻¹) *
          (MvPolynomial.psum (Fin a) ℚ p - (MvPolynomial.esymm (Fin a) ℚ 1) ^ p) =
        ((∏ i : Fin a, PQ (MvPolynomial.X i)) -
          (∏ i : Fin a, expTruncQ p (MvPolynomial.X i)) -
          MvPolynomial.C ((p : ℚ)⁻¹) *
            ∑ i : Fin a, (MvPolynomial.X i : MvPolynomial (Fin a) ℚ) ^ p) +
        ((∏ i : Fin a, expTruncQ p (MvPolynomial.X i)) -
          expTruncQ p (∑ i : Fin a, MvPolynomial.X i)) := by
      simp only [PQ, MvPolynomial.psum, he1_sum]; ring
    change HasOrderGe ((∏ i : Fin a, PQ (MvPolynomial.X i)) -
      PQ (MvPolynomial.esymm (Fin a) ℚ 1) -
      MvPolynomial.C ((p : ℚ)⁻¹) *
        (MvPolynomial.psum (Fin a) ℚ p - (MvPolynomial.esymm (Fin a) ℚ 1) ^ p)) (p + 1)
    rw [hsplit]
    exact hasOrderGe_add (hQ_PQ_prod Finset.univ) (hQ_exp_prod Finset.univ)

/-- Integer Witt quotient `W1Z ∈ ℤ[y]` satisfying `p * W1Z = p_p - e_1^p`, together with its
reduction mod `p` as `W1K = e_p + j` (`j ∈ J` homogeneous of degree `p`). -/
private lemma w1Z_exists_and_decomp (p : ℕ) [Fact p.Prime] [CharP K p]
    {a : ℕ} (hpa : p ≤ a) (ha2p : a < 2 * p) :
    ∃ (W1Z : MvPolynomial (Fin a) ℤ) (j : MvPolynomial (Fin a) K) (hj : j.IsSymmetric),
      ((p : ℤ) : MvPolynomial (Fin a) ℤ) * W1Z =
        MvPolynomial.psum (Fin a) ℤ p - (MvPolynomial.esymm (Fin a) ℤ 1) ^ p ∧
      MvPolynomial.map (Int.castRingHom K) W1Z = MvPolynomial.esymm (Fin a) K p + j ∧
      j.IsHomogeneous p ∧
      (⟨j, hj⟩ : MvPolynomial.symmetricSubalgebra (Fin a) K) ∈ powerSumIdeal K a := by
  have hp : p.Prime := Fact.out
  let diffZ : MvPolynomial (Fin a) ℤ :=
    MvPolynomial.psum (Fin a) ℤ p - (MvPolynomial.esymm (Fin a) ℤ 1) ^ p
  have hdiffZ_dvd : ∀ m : Fin a →₀ ℕ, (p : ℤ) ∣ diffZ.coeff m := fun m ↦ by
    have hmod : MvPolynomial.map (Int.castRingHom (ZMod p)) diffZ = 0 := by
      simp only [diffZ, map_sub, map_pow]
      have hp_map : MvPolynomial.map (Int.castRingHom (ZMod p)) (MvPolynomial.psum (Fin a) ℤ p) =
          MvPolynomial.psum (Fin a) (ZMod p) p := by
        simp [MvPolynomial.psum, map_sum, map_pow]
      have he1_map : MvPolynomial.map (Int.castRingHom (ZMod p)) (MvPolynomial.esymm (Fin a) ℤ 1) =
          MvPolynomial.esymm (Fin a) (ZMod p) 1 := by
        simp [MvPolynomial.esymm, map_sum, map_prod]
      rw [hp_map, he1_map, MvPolynomial.psum, MvPolynomial.esymm, Finset.powersetCard_one]
      simp only [Finset.sum_map, Function.Embedding.coeFn_mk, Finset.prod_singleton]
      have hfrob := map_sum (frobenius (MvPolynomial (Fin a) (ZMod p)) p)
        (fun i : Fin a ↦ (MvPolynomial.X i : MvPolynomial (Fin a) (ZMod p))) Finset.univ
      simp only [frobenius_def] at hfrob
      rw [hfrob, sub_self]
    have hc0 : (diffZ.coeff m : ZMod p) = 0 := by
      have := congrArg (fun f : MvPolynomial (Fin a) (ZMod p) ↦ f.coeff m) hmod
      simpa [MvPolynomial.coeff_map] using this
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd (diffZ.coeff m) p).mp hc0
  let W1Z : MvPolynomial (Fin a) ℤ :=
    ∑ m ∈ diffZ.support, MvPolynomial.monomial m (diffZ.coeff m / (p : ℤ))
  have hpC : ((p : ℤ) : MvPolynomial (Fin a) ℤ) = MvPolynomial.C (p : ℤ) :=
    (map_intCast (MvPolynomial.C (σ := Fin a) (R := ℤ)) (p : ℤ)).symm
  have hpW1Z : ((p : ℤ) : MvPolynomial (Fin a) ℤ) * W1Z = diffZ := by
    ext m
    rw [hpC, MvPolynomial.coeff_C_mul]
    simp only [W1Z, MvPolynomial.coeff_sum]
    by_cases hm : m ∈ diffZ.support
    · rw [Finset.sum_eq_single m]
      · rw [MvPolynomial.coeff_monomial]; simp [Int.mul_ediv_cancel' (hdiffZ_dvd m)]
      · intro m' _ hne; rw [MvPolynomial.coeff_monomial]; simp [hne]
      · intro h; exact (h hm).elim
    · have h0 : diffZ.coeff m = 0 := MvPolynomial.notMem_support_iff.mp hm
      rw [Finset.sum_eq_zero]
      · rw [mul_zero, h0]
      · intro m' hm'
        have hne : m' ≠ m := fun h ↦ hm (h ▸ hm')
        rw [MvPolynomial.coeff_monomial]; simp [hne]
  have hW1Z_sym : W1Z.IsSymmetric := by
    intro σ
    have hdiff_sym : diffZ.IsSymmetric := fun τ ↦ by
      simp only [diffZ, map_sub, map_pow, MvPolynomial.psum_isSymmetric (Fin a) ℤ p τ,
        MvPolynomial.esymm_isSymmetric (Fin a) ℤ 1 τ]
    have hmul : MvPolynomial.C (p : ℤ) * MvPolynomial.rename σ W1Z =
        MvPolynomial.C (p : ℤ) * W1Z := by
      rw [← MvPolynomial.rename_C σ (p : ℤ), ← map_mul, ← hpC, hpW1Z, hdiff_sym σ, ← hpW1Z, hpC,
        MvPolynomial.rename_C]
    ext m
    have := congrArg (fun f : MvPolynomial (Fin a) ℤ ↦ f.coeff m) hmul
    rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_C_mul] at this
    exact mul_left_cancel₀ (Int.natCast_ne_zero.mpr hp.ne_zero) this
  have hW1Z_hom : W1Z.IsHomogeneous p := by
    have hdiff_hom : diffZ.IsHomogeneous p := by
      have h1 : (MvPolynomial.psum (Fin a) ℤ p).IsHomogeneous p := by
        rw [MvPolynomial.psum]
        refine MvPolynomial.IsHomogeneous.sum _ _ _ fun i _ ↦ ?_
        simpa using (MvPolynomial.isHomogeneous_X ℤ i).pow p
      have h2 : ((MvPolynomial.esymm (Fin a) ℤ 1) ^ p).IsHomogeneous p := by
        have he1 : (MvPolynomial.esymm (Fin a) ℤ 1).IsHomogeneous 1 := by
          rw [MvPolynomial.esymm, Finset.powersetCard_one]
          simp only [Finset.sum_map, Function.Embedding.coeFn_mk, Finset.prod_singleton]
          exact MvPolynomial.IsHomogeneous.sum _ _ _ fun i _ ↦ MvPolynomial.isHomogeneous_X ℤ i
        simpa using he1.pow p
      exact h1.sub h2
    simp only [W1Z]
    refine MvPolynomial.IsHomogeneous.sum _ _ _ fun m hm ↦ ?_
    have hw : Finsupp.weight 1 m = p := hdiff_hom (MvPolynomial.mem_support_iff.mp hm)
    exact MvPolynomial.isHomogeneous_monomial (R := ℤ) (r := diffZ.coeff m / (p : ℤ))
      (by rwa [Finsupp.degree_eq_weight_one])
  let W1K : MvPolynomial (Fin a) K := MvPolynomial.map (Int.castRingHom K) W1Z
  have hW1K_sym : W1K.IsSymmetric := fun σ ↦ by
    simp only [W1K, ← MvPolynomial.map_rename, hW1Z_sym σ]
  have hW1K_hom : W1K.IsHomogeneous p := by
    intro m hm
    rw [MvPolynomial.coeff_map] at hm
    exact hW1Z_hom (fun h0 ↦ hm (by simp [h0]))
  obtain ⟨lam, j, hj_sym, hW1K_decomp, hj_mem⟩ := sym_deg_p_decomp p hpa ha2p hW1K_sym hW1K_hom
  have hlam_eq_one : lam = 1 := by
    let ip : Fin a := ⟨p - 1, by have := hp.pos; omega⟩
    have hip1 : ip.1 + 1 = p := by simp [ip]; have := hp.pos; omega
    let evalZ : MvPolynomial.symmetricSubalgebra (Fin a) ℤ →ₐ[ℤ] Polynomial ℤ :=
      (MvPolynomial.aeval fun i : Fin a ↦ if i = ip then (Polynomial.X : Polynomial ℤ) else 0).comp
        (MvPolynomial.esymmAlgEquiv (Fin a) ℤ (Fintype.card_fin a)).symm.toAlgHom
    let evalK : MvPolynomial.symmetricSubalgebra (Fin a) K →ₐ[K] Polynomial K :=
      (MvPolynomial.aeval fun i : Fin a ↦ if i = ip then (Polynomial.X : Polynomial K) else 0).comp
        (MvPolynomial.esymmAlgEquiv (Fin a) K (Fintype.card_fin a)).symm.toAlgHom
    have hevalZ_esymm : ∀ k : ℕ, 1 ≤ k → k ≤ a →
        evalZ ⟨MvPolynomial.esymm (Fin a) ℤ k, MvPolynomial.esymm_isSymmetric _ _ _⟩ =
          if k = p then Polynomial.X else 0 := fun k hk1 hka ↦ by
      let ik : Fin a := ⟨k - 1, by omega⟩
      have hik1 : ik.1 + 1 = k := by simp [ik]; omega
      have hsym := MvPolynomial.esymmAlgEquiv_symm_apply (R := ℤ) (Fintype.card_fin a) ik
      have h1 : (⟨MvPolynomial.esymm (Fin a) ℤ k, MvPolynomial.esymm_isSymmetric _ _ _⟩ :
          MvPolynomial.symmetricSubalgebra (Fin a) ℤ) =
          ⟨MvPolynomial.esymm (Fin a) ℤ (ik.1 + 1), MvPolynomial.esymm_isSymmetric _ _ _⟩ := by
        apply Subtype.ext; rw [hik1]
      rw [h1]
      change (MvPolynomial.aeval fun i : Fin a ↦
          if i = ip then (Polynomial.X : Polynomial ℤ) else 0)
        ((MvPolynomial.esymmAlgEquiv (Fin a) ℤ (Fintype.card_fin a)).symm
          ⟨MvPolynomial.esymm (Fin a) ℤ (ik + 1), _⟩) = _
      rw [hsym, MvPolynomial.aeval_X]
      have hiff : ik = ip ↔ k = p := by
        constructor
        · intro h; have := congrArg Fin.val h; simp [ik, ip] at this; omega
        · intro h; ext; simp [ik, ip, h]
      by_cases h : k = p
      · simp [h, hiff.mpr h]
      · have hne : ik ≠ ip := fun heq ↦ h (hiff.mp heq)
        simp [h, hne]
    have hevalZ_W1 : evalZ ⟨W1Z, hW1Z_sym⟩ = (-1 : Polynomial ℤ) ^ (p + 1) * Polynomial.X := by
      have hnewt := MvPolynomial.psum_eq_mul_esymm_sub_sum (Fin a) ℤ p hp.pos
      have hsym_eq : ((p : ℤ) : MvPolynomial.symmetricSubalgebra (Fin a) ℤ) * ⟨W1Z, hW1Z_sym⟩ =
          ((-1 : MvPolynomial.symmetricSubalgebra (Fin a) ℤ) ^ (p + 1)) *
            ((p : ℕ) : MvPolynomial.symmetricSubalgebra (Fin a) ℤ) *
            ⟨MvPolynomial.esymm (Fin a) ℤ p, MvPolynomial.esymm_isSymmetric _ _ _⟩ -
          (∑ ab ∈ Finset.antidiagonal p with ab.1 ∈ Set.Ioo 0 p,
            ((-1 : MvPolynomial.symmetricSubalgebra (Fin a) ℤ) ^ ab.1) *
              ⟨MvPolynomial.esymm (Fin a) ℤ ab.1, MvPolynomial.esymm_isSymmetric _ _ _⟩ *
              ⟨MvPolynomial.psum (Fin a) ℤ ab.2, MvPolynomial.psum_isSymmetric _ _ _⟩) -
          ⟨MvPolynomial.esymm (Fin a) ℤ 1, MvPolynomial.esymm_isSymmetric _ _ _⟩ ^ p := by
        apply Subtype.ext
        simpa [diffZ, AddSubmonoidClass.coe_finsetSum, hnewt] using hpW1Z
      have happly := congrArg evalZ hsym_eq
      simp only [map_mul, map_sub, map_pow, map_sum, map_neg, map_one, map_intCast,
        map_natCast] at happly
      have hsum0 : ∑ ab ∈ Finset.antidiagonal p with ab.1 ∈ Set.Ioo 0 p,
          ((-1 : Polynomial ℤ) ^ ab.1) *
            evalZ ⟨MvPolynomial.esymm (Fin a) ℤ ab.1, MvPolynomial.esymm_isSymmetric _ _ _⟩ *
            evalZ ⟨MvPolynomial.psum (Fin a) ℤ ab.2, MvPolynomial.psum_isSymmetric _ _ _⟩ = 0 := by
        refine Finset.sum_eq_zero fun ab hab ↦ ?_
        have hioo : ab.1 ∈ Set.Ioo 0 p := (Finset.mem_filter.mp hab).2
        have hab1 : 0 < ab.1 := hioo.1
        have hab2 : ab.1 < p := hioo.2
        rw [hevalZ_esymm ab.1 (by omega) (by omega)]
        have hne : ab.1 ≠ p := by omega
        simp [hne]
      rw [hevalZ_esymm p hp.pos hpa, hevalZ_esymm 1 le_rfl (by have := hp.pos; omega)] at happly
      have h1ne : (1 : ℕ) ≠ p := hp.ne_one.symm
      simp only [↓reduceIte, h1ne, zero_pow hp.ne_zero, hsum0, sub_zero] at happly
      have hmul_eq : (p : Polynomial ℤ) * evalZ ⟨W1Z, hW1Z_sym⟩ =
          (p : Polynomial ℤ) * ((-1 : Polynomial ℤ) ^ (p + 1) * Polynomial.X) := by
        calc (p : Polynomial ℤ) * evalZ ⟨W1Z, hW1Z_sym⟩
            = (-1 : Polynomial ℤ) ^ (p + 1) * (p : Polynomial ℤ) * Polynomial.X := happly
          _ = (p : Polynomial ℤ) * ((-1 : Polynomial ℤ) ^ (p + 1) * Polynomial.X) := by ring
      have hp_ne : (p : Polynomial ℤ) ≠ 0 := by
        rw [← Polynomial.C_eq_natCast]
        exact Polynomial.C_ne_zero.mpr (Nat.cast_ne_zero.mpr hp.ne_zero)
      exact mul_left_cancel₀ hp_ne hmul_eq
    have heval_comm : evalK ⟨W1K, hW1K_sym⟩ =
        Polynomial.map (Int.castRingHom K) (evalZ ⟨W1Z, hW1Z_sym⟩) := by
      let mapSym : MvPolynomial.symmetricSubalgebra (Fin a) ℤ →+*
          MvPolynomial.symmetricSubalgebra (Fin a) K :=
        { toFun := fun z ↦ ⟨MvPolynomial.map (Int.castRingHom K) z.1, fun σ ↦ by
            simp [← MvPolynomial.map_rename, z.2 σ]⟩
          map_one' := by apply Subtype.ext; simp
          map_mul' := fun x y ↦ by apply Subtype.ext; simp
          map_zero' := by apply Subtype.ext; simp
          map_add' := fun x y ↦ by apply Subtype.ext; simp }
      have hcomm_eAlg : ∀ P : MvPolynomial (Fin a) ℤ,
          evalK (mapSym (MvPolynomial.esymmAlgEquiv (Fin a) ℤ (Fintype.card_fin a) P)) =
            Polynomial.map (Int.castRingHom K)
              (evalZ (MvPolynomial.esymmAlgEquiv (Fin a) ℤ (Fintype.card_fin a) P)) := by
        intro P
        let L : MvPolynomial (Fin a) ℤ →+* Polynomial K :=
          evalK.toRingHom.comp (mapSym.comp
            (MvPolynomial.esymmAlgEquiv (Fin a) ℤ (Fintype.card_fin a)).toRingHom)
        let R : MvPolynomial (Fin a) ℤ →+* Polynomial K :=
          (Polynomial.mapRingHom (Int.castRingHom K)).comp (evalZ.toRingHom.comp
            (MvPolynomial.esymmAlgEquiv (Fin a) ℤ (Fintype.card_fin a)).toRingHom)
        change L P = R P
        have hLR : L = R := by
          apply MvPolynomial.ringHom_ext
          · intro n; simp [L, R]
          · intro i
            have he_map : mapSym (MvPolynomial.esymmAlgEquiv (Fin a) ℤ (Fintype.card_fin a)
                (MvPolynomial.X i)) =
                ⟨MvPolynomial.esymm (Fin a) K (i.1 + 1), MvPolynomial.esymm_isSymmetric _ _ _⟩ := by
              apply Subtype.ext
              simp [mapSym, MvPolynomial.esymmAlgHom, MvPolynomial.esymm, map_sum, map_prod]
            change evalK (mapSym ((MvPolynomial.esymmAlgEquiv (Fin a) ℤ (Fintype.card_fin a))
                (MvPolynomial.X i))) =
              Polynomial.map (Int.castRingHom K)
                (evalZ ((MvPolynomial.esymmAlgEquiv (Fin a) ℤ (Fintype.card_fin a))
                  (MvPolynomial.X i)))
            rw [he_map]
            have hsymK := MvPolynomial.esymmAlgEquiv_symm_apply (R := K) (Fintype.card_fin a) i
            change (MvPolynomial.aeval fun j : Fin a ↦
                if j = ip then (Polynomial.X : Polynomial K) else 0)
              ((MvPolynomial.esymmAlgEquiv (Fin a) K (Fintype.card_fin a)).symm
                ⟨MvPolynomial.esymm (Fin a) K (i + 1), _⟩) =
              Polynomial.map (Int.castRingHom K)
                ((MvPolynomial.aeval fun j : Fin a ↦
                    if j = ip then (Polynomial.X : Polynomial ℤ) else 0)
                  ((MvPolynomial.esymmAlgEquiv (Fin a) ℤ (Fintype.card_fin a)).symm
                    ((MvPolynomial.esymmAlgEquiv (Fin a) ℤ (Fintype.card_fin a))
                      (MvPolynomial.X i))))
            rw [hsymK, AlgEquiv.symm_apply_apply, MvPolynomial.aeval_X, MvPolynomial.aeval_X]
            split_ifs <;> simp
        rw [hLR]
      have h1 := hcomm_eAlg ((MvPolynomial.esymmAlgEquiv (Fin a) ℤ (Fintype.card_fin a)).symm
        ⟨W1Z, hW1Z_sym⟩)
      simpa [mapSym, W1K] using h1
    have hevalK_j : evalK ⟨j, hj_sym⟩ = 0 := by
      rw [(normal_form_lemma2_powerSumIdeal p a).1] at hj_mem
      have hle : nonPrimeEsymmIdeal K p a ≤ RingHom.ker evalK.toRingHom := by
        rw [nonPrimeEsymmIdeal, Ideal.span_le]
        rintro x ⟨k, hk1, hndvd, hxk⟩
        rw [SetLike.mem_coe, RingHom.mem_ker]
        by_cases hka : k ≤ a
        · let ik : Fin a := ⟨k - 1, by omega⟩
          have hik1 : ik.1 + 1 = k := by simp [ik]; omega
          have hx_eq : x = ⟨MvPolynomial.esymm (Fin a) K (ik.1 + 1),
              MvPolynomial.esymm_isSymmetric _ _ _⟩ := by apply Subtype.ext; rw [hxk, hik1]
          rw [hx_eq]
          have hsymK := MvPolynomial.esymmAlgEquiv_symm_apply (R := K) (Fintype.card_fin a) ik
          change (MvPolynomial.aeval fun j : Fin a ↦
              if j = ip then (Polynomial.X : Polynomial K) else 0)
            ((MvPolynomial.esymmAlgEquiv (Fin a) K (Fintype.card_fin a)).symm
              ⟨MvPolynomial.esymm (Fin a) K (ik + 1), _⟩) = 0
          rw [hsymK, MvPolynomial.aeval_X]
          have hkp : k ≠ p := fun hEq ↦ hndvd (by rw [hEq])
          have hne : ik ≠ ip := fun h ↦ hkp (by
            have := congrArg Fin.val h; simp [ik, ip] at this; omega)
          simp [hne]
        · have hx0 : x = 0 := by
            apply Subtype.ext
            rw [hxk, ZeroMemClass.coe_zero, MvPolynomial.esymm]
            have hemp : (Finset.univ : Finset (Fin a)).powersetCard k = ∅ := by
              rw [Finset.powersetCard_eq_empty]; simp; omega
            rw [hemp, Finset.sum_empty]
          rw [hx0, map_zero]
      exact hle hj_mem
    have hevalK_W1 : evalK ⟨W1K, hW1K_sym⟩ = Polynomial.C lam * Polynomial.X := by
      have hW1_eq : (⟨W1K, hW1K_sym⟩ : MvPolynomial.symmetricSubalgebra (Fin a) K) =
          algebraMap K _ lam *
            ⟨MvPolynomial.esymm (Fin a) K p, MvPolynomial.esymm_isSymmetric _ _ _⟩ +
            ⟨j, hj_sym⟩ := by
        apply Subtype.ext; exact hW1K_decomp
      rw [hW1_eq, map_add, map_mul, AlgHom.commutes, hevalK_j, add_zero]
      have hsymK := MvPolynomial.esymmAlgEquiv_symm_apply (R := K) (Fintype.card_fin a) ip
      have hep_eq : (⟨MvPolynomial.esymm (Fin a) K p, MvPolynomial.esymm_isSymmetric _ _ _⟩ :
          MvPolynomial.symmetricSubalgebra (Fin a) K) =
          ⟨MvPolynomial.esymm (Fin a) K (ip.1 + 1), MvPolynomial.esymm_isSymmetric _ _ _⟩ := by
        apply Subtype.ext; rw [hip1]
      rw [hep_eq]
      change Polynomial.C lam *
        (MvPolynomial.aeval fun j : Fin a ↦ if j = ip then (Polynomial.X : Polynomial K) else 0)
          ((MvPolynomial.esymmAlgEquiv (Fin a) K (Fintype.card_fin a)).symm
            ⟨MvPolynomial.esymm (Fin a) K (ip + 1), _⟩) = _
      rw [hsymK, MvPolynomial.aeval_X]; simp
    have hsign_K : ((-1 : K) ^ (p + 1)) = 1 := by
      rcases hp.eq_two_or_odd with rfl | hodd
      · have h2 : (2 : K) = 0 := CharP.cast_eq_zero K 2
        have hneg1 : (-1 : K) = 1 := by
          have : (1 : K) + 1 = 0 := by simpa [one_add_one_eq_two] using h2
          exact (eq_neg_of_add_eq_zero_left this).symm
        simp [hneg1]
      · have heven : Even (p + 1) := by rw [Nat.even_iff]; omega
        exact heven.neg_one_pow
    have hsign_P : ((-1 : Polynomial K) ^ (p + 1)) = 1 := by
      rw [← Polynomial.C_1, ← Polynomial.C_neg, ← map_pow, hsign_K, map_one]
    rw [heval_comm, hevalZ_W1, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_neg,
      Polynomial.map_one, Polynomial.map_X, hsign_P, one_mul] at hevalK_W1
    have hcoeff1 := congrArg (fun q : Polynomial K ↦ q.coeff 1) hevalK_W1
    simpa using hcoeff1.symm
  have hW1K_eq : W1K = MvPolynomial.esymm (Fin a) K p + j := by
    simpa [hlam_eq_one] using hW1K_decomp
  have hj_hom : j.IsHomogeneous p := by
    have heq : j = W1K - MvPolynomial.esymm (Fin a) K p := by rw [hW1K_eq]; ring
    rw [heq]
    exact hW1K_hom.sub (isHomogeneous_esymm_fin a p)
  exact ⟨W1Z, j, hj_sym, hpW1Z, hW1K_eq, hj_hom, hj_mem⟩

/-- **Normal Form Proposition 5** (`results/half-spin-oddp-normal-form-note.md` §2, `fbd0a2b`):
for every prime `p` (including `p = 2`), field `K` of characteristic `p`, and `p ≤ a < 2p`,
the group operator `H_m = ∏ (1 + y_i) - 1` reduces to `e_1 + e_p + g` (`λ = 1`) for some
symmetric `g` of order `≥ p + 1` with the same full Jordan type on `Alt_d` for every `d`. -/
theorem normal_form_proposition5_group_lambda_one (p : ℕ) [Fact p.Prime] [CharP K p]
    {a : ℕ} (hpa : p ≤ a) (ha2p : a < 2 * p) :
    ∃ (g : MvPolynomial (Fin a) K) (hg : g.IsSymmetric),
      HasOrderGe g (p + 1) ∧
      ∀ d : ℕ, SameJTOnAlt (groupOpPoly_isSymmetric K a)
        (((esymm_isSymmetric (Fin a) K 1).add (esymm_isSymmetric (Fin a) K p)).add hg) d := by
  have hp : p.Prime := Fact.out
  have hp2 : 2 ≤ p := hp.two_le
  have hwilson_dvd : p ∣ (p - 1).factorial + 1 := by
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    rw [ZMod.wilsons_lemma p, neg_add_cancel]
  have hwilson_K : (((p - 1).factorial : ℕ) : K) = -1 := by
    obtain ⟨w, hw⟩ := hwilson_dvd
    have h0 : (((p - 1).factorial + 1 : ℕ) : K) = 0 := by
      rw [hw, Nat.cast_mul, CharP.cast_eq_zero K p, zero_mul]
    push_cast at h0
    exact eq_neg_of_add_eq_zero_left h0
  obtain ⟨hwilson_Q, hQ_master⟩ := wilsonPoly_Q_identities (a := a) p
  obtain ⟨W1Z, j, hj_sym, hpW1Z, hW1K_eq, hj_hom, hj_mem⟩ :=
    w1Z_exists_and_decomp (K := K) p hpa ha2p
  let W1K : MvPolynomial (Fin a) K := MvPolynomial.map (Int.castRingHom K) W1Z
  have hW1K_hom : W1K.IsHomogeneous p := by
    change (MvPolynomial.map (Int.castRingHom K) W1Z).IsHomogeneous p
    rw [hW1K_eq]; exact (isHomogeneous_esymm_fin a p).add hj_hom
  -- Lift the rational identity to `ℤ` and reduce to `K`.
  let ΔZ : MvPolynomial (Fin a) ℤ :=
    (∏ i : Fin a, wilsonPoly p (MvPolynomial.X i : MvPolynomial (Fin a) ℤ)) -
    MvPolynomial.C ((((p - 1).factorial : ℤ)) ^ (a - 1)) *
      wilsonPoly p (MvPolynomial.esymm (Fin a) ℤ 1) -
    MvPolynomial.C ((((p - 1).factorial : ℤ)) ^ a) * W1Z
  have hΔZ_ord : HasOrderGe ΔZ (p + 1) := by
    have hmapQ : MvPolynomial.map (Int.castRingHom ℚ) ΔZ =
        MvPolynomial.C ((((p - 1).factorial : ℚ)) ^ a) *
          ((∏ i : Fin a, (expTruncQ p (MvPolynomial.X i) +
              MvPolynomial.C ((p : ℚ)⁻¹) * MvPolynomial.X i ^ p)) -
            (expTruncQ p (MvPolynomial.esymm (Fin a) ℚ 1) +
              MvPolynomial.C ((p : ℚ)⁻¹) * (MvPolynomial.esymm (Fin a) ℚ 1) ^ p) -
            MvPolynomial.C ((p : ℚ)⁻¹) *
              (MvPolynomial.psum (Fin a) ℚ p - (MvPolynomial.esymm (Fin a) ℚ 1) ^ p)) := by
      have hW1Q : MvPolynomial.map (Int.castRingHom ℚ) W1Z =
          MvPolynomial.C ((p : ℚ)⁻¹) *
            (MvPolynomial.psum (Fin a) ℚ p - (MvPolynomial.esymm (Fin a) ℚ 1) ^ p) := by
        have h1 := congrArg (MvPolynomial.map (Int.castRingHom ℚ)) hpW1Z
        have hdiffQ : MvPolynomial.map (Int.castRingHom ℚ)
            (MvPolynomial.psum (Fin a) ℤ p - (MvPolynomial.esymm (Fin a) ℤ 1) ^ p) =
            MvPolynomial.psum (Fin a) ℚ p - (MvPolynomial.esymm (Fin a) ℚ 1) ^ p := by
          simp [MvPolynomial.psum, MvPolynomial.esymm, map_sub, map_pow, map_sum, map_prod]
        rw [map_mul, map_intCast, hdiffQ] at h1
        have hp_ne : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
        have hp_cast : ((p : ℤ) : MvPolynomial (Fin a) ℚ) = MvPolynomial.C (p : ℚ) := by
          rw [← map_intCast (MvPolynomial.C (σ := Fin a) (R := ℚ)) (p : ℤ)]; simp
        calc MvPolynomial.map (Int.castRingHom ℚ) W1Z
            = MvPolynomial.C ((p : ℚ)⁻¹) * (((p : ℤ) : MvPolynomial (Fin a) ℚ) *
                MvPolynomial.map (Int.castRingHom ℚ) W1Z) := by
                rw [hp_cast, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hp_ne, map_one, one_mul]
          _ = MvPolynomial.C ((p : ℚ)⁻¹) *
                (MvPolynomial.psum (Fin a) ℚ p - (MvPolynomial.esymm (Fin a) ℚ 1) ^ p) := by
                rw [h1]
      have hwil_map : ∀ t : MvPolynomial (Fin a) ℤ,
          MvPolynomial.map (Int.castRingHom ℚ) (wilsonPoly p t) =
            wilsonPoly p (MvPolynomial.map (Int.castRingHom ℚ) t) := fun t ↦ by
        simp [wilsonPoly, map_add, map_sum, map_mul, map_pow]
      have he1_map : MvPolynomial.map (Int.castRingHom ℚ) (MvPolynomial.esymm (Fin a) ℤ 1) =
          MvPolynomial.esymm (Fin a) ℚ 1 := by
        simp [MvPolynomial.esymm, map_sum, map_prod]
      have hpow_a : ((((p - 1).factorial : ℚ)) ^ (a - 1)) * ((p - 1).factorial : ℚ) =
          (((p - 1).factorial : ℚ)) ^ a := by
        have ha1 : a - 1 + 1 = a := Nat.sub_add_cancel (by omega)
        conv_rhs => rw [← ha1, pow_succ]
      simp only [ΔZ, map_sub, map_mul, map_prod, MvPolynomial.map_C, hwil_map,
        MvPolynomial.map_X, he1_map, hW1Q, hwilson_Q]
      simp only [eq_intCast, Int.cast_pow, Int.cast_natCast]
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        ← map_pow, ← mul_assoc, ← map_mul, hpow_a]
      ring
    have hQ_ord : HasOrderGe (MvPolynomial.map (Int.castRingHom ℚ) ΔZ) (p + 1) := by
      rw [hmapQ]
      simpa using hasOrderGe_mul (M := 0) (fun _ _ ↦ Nat.zero_le _) hQ_master
    intro m hm
    have hmQ : m ∈ (MvPolynomial.map (Int.castRingHom ℚ) ΔZ).support := by
      rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_map]
      exact Int.cast_ne_zero.mpr (MvPolynomial.mem_support_iff.mp hm)
    exact hQ_ord m hmQ
  let Qbar (t : MvPolynomial (Fin a) K) : MvPolynomial (Fin a) K :=
    MvPolynomial.C (-1 : K) * wilsonPoly p t
  have hΔK_ord : HasOrderGe ((∏ i : Fin a, Qbar (MvPolynomial.X i)) -
      Qbar (MvPolynomial.esymm (Fin a) K 1) - W1K) (p + 1) := by
    have hmapK_ord : HasOrderGe (MvPolynomial.map (Int.castRingHom K) ΔZ) (p + 1) := by
      intro m hm
      rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_map] at hm
      exact hΔZ_ord m (MvPolynomial.mem_support_iff.mpr fun h0 ↦ hm (by simp [h0]))
    have hΔK_eq : MvPolynomial.C ((-1 : K) ^ a) * MvPolynomial.map (Int.castRingHom K) ΔZ =
        (∏ i : Fin a, Qbar (MvPolynomial.X i)) - Qbar (MvPolynomial.esymm (Fin a) K 1) - W1K := by
      have hwil_map : ∀ t : MvPolynomial (Fin a) ℤ,
          MvPolynomial.map (Int.castRingHom K) (wilsonPoly p t) =
            wilsonPoly p (MvPolynomial.map (Int.castRingHom K) t) := fun t ↦ by
        simp [wilsonPoly, map_add, map_sum, map_mul, map_pow]
      have he1_map : MvPolynomial.map (Int.castRingHom K) (MvPolynomial.esymm (Fin a) ℤ 1) =
          MvPolynomial.esymm (Fin a) K 1 := by
        simp [MvPolynomial.esymm, map_sum, map_prod]
      have hsign1 : ((-1 : K) ^ a) * ((-1 : K) ^ (a - 1)) = -1 := by
        have ha1 : a = (a - 1) + 1 := (Nat.sub_add_cancel (by omega)).symm
        conv_lhs => rw [ha1, pow_succ]
        have hsq : (-1 : K) ^ (a - 1) * (-1 : K) ^ (a - 1) = 1 := by rw [← mul_pow]; simp
        calc ((-1 : K) ^ (a - 1) * (-1)) * (-1 : K) ^ (a - 1)
            = ((-1 : K) ^ (a - 1) * (-1 : K) ^ (a - 1)) * (-1) := by ring
          _ = -1 := by rw [hsq, one_mul]
      have hsign2 : ((-1 : K) ^ a) * ((-1 : K) ^ a) = 1 := by rw [← mul_pow]; simp
      simp only [ΔZ, map_sub, map_mul, map_prod, MvPolynomial.map_C, hwil_map,
        MvPolynomial.map_X, he1_map]
      simp only [eq_intCast, Int.cast_pow, Int.cast_natCast, hwilson_K]
      rw [mul_sub, mul_sub]
      congr 1
      · congr 1
        · simp only [Qbar, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
            Fintype.card_fin, map_pow]
        · rw [← mul_assoc, ← map_mul, hsign1]
      · rw [← mul_assoc, ← map_mul, hsign2, map_one, one_mul]
    rw [← hΔK_eq]
    simpa using hasOrderGe_mul (M := 0) (fun _ _ ↦ Nat.zero_le _) hmapK_ord
  -- Factor `Qbar t = 1 + t * U0 t` (`U0 0 = 1`) and apply Lemma 1(b), Lemma 1(a), and Lemma 3(i).
  let w : ℕ := ((p - 1).factorial + 1) / p
  let U0 (t : MvPolynomial (Fin a) K) : MvPolynomial (Fin a) K :=
    1 + (∑ k ∈ Finset.range (p - 2),
      MvPolynomial.C (-(((p - 1).factorial / (k + 2).factorial : ℕ) : K)) * t ^ (k + 1)) +
      MvPolynomial.C (-(w : K)) * t ^ (p - 1)
  have hQbar_factor : ∀ t : MvPolynomial (Fin a) K, Qbar t = 1 + t * U0 t := fun t ↦ by
    have hrange : ∑ k ∈ Finset.range p,
        (((p - 1).factorial / k.factorial : ℕ) : MvPolynomial (Fin a) K) * t ^ k =
        (((p - 1).factorial : ℕ) : MvPolynomial (Fin a) K) +
        (((p - 1).factorial : ℕ) : MvPolynomial (Fin a) K) * t +
        ∑ k ∈ Finset.range (p - 2),
          (((p - 1).factorial / (k + 2).factorial : ℕ) : MvPolynomial (Fin a) K) *
            t ^ (k + 2) := by
      have hrange_eq : Finset.range p = Finset.range (2 + (p - 2)) := by congr 1; omega
      rw [hrange_eq, Finset.sum_range_add]
      have hsum2 : ∑ k ∈ Finset.range 2,
          (((p - 1).factorial / k.factorial : ℕ) : MvPolynomial (Fin a) K) * t ^ k =
          (((p - 1).factorial : ℕ) : MvPolynomial (Fin a) K) +
          (((p - 1).factorial : ℕ) : MvPolynomial (Fin a) K) * t := by
        rw [Finset.sum_range_succ, Finset.sum_range_one]
        simp [Nat.factorial_zero, Nat.factorial_one]
      rw [hsum2]
      congr 1
      refine Finset.sum_congr rfl fun k _ ↦ by rw [add_comm 2 k]
    simp only [Qbar, wilsonPoly, hrange, U0]
    have hfac_cast : (((p - 1).factorial : ℕ) : MvPolynomial (Fin a) K) = -1 := by
      rw [← map_natCast (MvPolynomial.C (σ := Fin a) (R := K)), hwilson_K, map_neg, map_one]
    rw [hfac_cast]
    have hsum_shift : MvPolynomial.C (-1 : K) * ∑ k ∈ Finset.range (p - 2),
        (((p - 1).factorial / (k + 2).factorial : ℕ) : MvPolynomial (Fin a) K) * t ^ (k + 2) =
        t * ∑ k ∈ Finset.range (p - 2),
          MvPolynomial.C (-(((p - 1).factorial / (k + 2).factorial : ℕ) : K)) * t ^ (k + 1) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← map_natCast (MvPolynomial.C (σ := Fin a) (R := K)), map_neg, map_neg, map_one,
        pow_succ']
      ring
    have htop_shift : MvPolynomial.C (-1 : K) *
        (((((p - 1).factorial + 1) / p : ℕ) : MvPolynomial (Fin a) K) * t ^ p) =
        t * (MvPolynomial.C (-(w : K)) * t ^ (p - 1)) := by
      have ht_pow : t ^ p = t * t ^ (p - 1) := by
        have hp1 : p = (p - 1) + 1 := (Nat.sub_add_cancel hp.pos).symm
        conv_lhs => rw [hp1, pow_succ']
      rw [ht_pow, ← map_natCast (MvPolynomial.C (σ := Fin a) (R := K)), map_neg, map_neg, map_one]
      change (-1) * (MvPolynomial.C (w : K) * (t * t ^ (p - 1))) = _
      ring
    rw [mul_add, mul_add, mul_add, hsum_shift, htop_shift]
    simp only [map_neg, map_one]
    ring
  have hU0_coeff0 : ∀ t : MvPolynomial (Fin a) K,
      HasOrderGe t 1 → (U0 t).coeff 0 = 1 := fun t ht ↦ by
    have hsub : HasOrderGe (U0 t - 1) 1 := by
      have hsp : U0 t - 1 = (∑ k ∈ Finset.range (p - 2),
          MvPolynomial.C (-(((p - 1).factorial / (k + 2).factorial : ℕ) : K)) * t ^ (k + 1)) +
          MvPolynomial.C (-(w : K)) * t ^ (p - 1) := by simp [U0]; ring
      rw [hsp]
      refine hasOrderGe_add (hasOrderGe_sum fun k _ ↦ ?_) ?_
      · exact hasOrderGe_mono (by omega)
          (hasOrderGe_mul (M := 0) (fun _ _ ↦ Nat.zero_le _) (hasOrderGe_pow ht (k + 1)))
      · exact hasOrderGe_mono (by omega)
          (hasOrderGe_mul (M := 0) (fun _ _ ↦ Nat.zero_le _) (hasOrderGe_pow ht (p - 1)))
    have h0 : (U0 t - 1).coeff 0 = 0 := by
      by_contra hne
      have hge := hsub 0 (MvPolynomial.mem_support_iff.mpr hne)
      simp at hge
    have h1 : (U0 t).coeff 0 - (1 : MvPolynomial (Fin a) K).coeff 0 = 0 := by
      simpa [sub_eq_add_neg, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_neg] using h0
    simpa using sub_eq_zero.mp h1
  let U : Fin a → MvPolynomial (Fin a) K := fun i ↦ U0 (MvPolynomial.X i)
  have hUeq : ∀ (σ : Equiv.Perm (Fin a)) (i : Fin a), MvPolynomial.rename σ (U i) = U (σ i) :=
    fun σ i ↦ by
      simp only [U, U0, map_add, map_one, map_sum, map_mul, MvPolynomial.rename_C, map_pow,
        MvPolynomial.rename_X]
  have hU0_val : ∀ i : Fin a, (U i).coeff 0 = 1 := fun i ↦
    hU0_coeff0 (MvPolynomial.X i) (hasOrderGe_of_isHomogeneous (MvPolynomial.isHomogeneous_X K i))
  let f1 : MvPolynomial (Fin a) K :=
    MvPolynomial.aeval (fun i ↦ MvPolynomial.X i * U i) (groupOpPoly K a)
  have hf1_sym : f1.IsSymmetric :=
    aeval_mul_equivariant_isSymmetric U hUeq (groupOpPoly_isSymmetric K a)
  have hf1_eq : f1 = (∏ i : Fin a, Qbar (MvPolynomial.X i)) - 1 := by
    simp only [f1, groupOpPoly, map_sub, map_one, map_prod, map_add, MvPolynomial.aeval_X]
    congr 1; refine Finset.prod_congr rfl fun i _ ↦ (hQbar_factor (MvPolynomial.X i)).symm
  have hJT1 : ∀ d : ℕ, SameJTOnAlt hf1_sym (groupOpPoly_isSymmetric K a) d := fun d ↦
    (normal_form_lemma1_unit_and_subst (K := K)).2 U 1 one_ne_zero hU0_val hUeq
      (groupOpPoly_isSymmetric K a) d
  let s1 : MvPolynomial (Fin a) K := 1 - U0 (MvPolynomial.esymm (Fin a) K 1)
  have hs1_sym : s1.IsSymmetric := fun σ ↦ by
    simp only [s1, U0, map_sub, map_add, map_one, map_sum, map_mul, MvPolynomial.rename_C, map_pow,
      MvPolynomial.esymm_isSymmetric (Fin a) K 1 σ]
  have hs1_ord : HasOrderGe s1 1 := hasOrderGe_one_of_coeff_zero (by
    have h1 := hU0_coeff0 (MvPolynomial.esymm (Fin a) K 1)
      (hasOrderGe_of_isHomogeneous (isHomogeneous_esymm_fin a 1))
    simp only [s1, sub_eq_add_neg, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
      AddMonoidAlgebra.coeff_neg, Finsupp.neg_apply, h1, MvPolynomial.coeff_one, ↓reduceIte,
      add_neg_cancel])
  let u1 : MvPolynomial (Fin a) K := ∑ k ∈ Finset.range (p + 1), s1 ^ k
  have hu1_sym : u1.IsSymmetric := fun σ ↦ by simp only [u1, map_sum, map_pow, hs1_sym σ]
  have hu1_coeff0 : u1.coeff 0 = 1 := by
    simp only [u1, MvPolynomial.coeff_sum]
    rw [Finset.sum_eq_single 0]
    · simp
    · intro k _ hk0
      by_contra hne
      have hge := (hasOrderGe_pow hs1_ord k) 0 (MvPolynomial.mem_support_iff.mpr hne)
      simp at hge; omega
    · intro h; exact (h (Finset.mem_range.mpr (Nat.succ_pos p))).elim
  let f2 : MvPolynomial (Fin a) K := u1 * f1
  have hf2_sym : f2.IsSymmetric := hu1_sym.mul hf1_sym
  have hJT2 : ∀ d : ℕ, SameJTOnAlt hf2_sym hf1_sym d := fun d ↦
    (normal_form_lemma1_unit_and_subst (K := K)).1 hu1_sym hf1_sym
      (by rw [hu1_coeff0]; exact one_ne_zero) d
  have hf2_ord : HasOrderGe (f2 - (MvPolynomial.esymm (Fin a) K 1 + W1K)) (p + 1) := by
    have hu1U0 : u1 * U0 (MvPolynomial.esymm (Fin a) K 1) = 1 - s1 ^ (p + 1) := by
      have h1 : U0 (MvPolynomial.esymm (Fin a) K 1) = 1 - s1 := by
        exact (sub_sub_cancel 1 (U0 (MvPolynomial.esymm (Fin a) K 1))).symm
      rw [h1]
      exact geom_sum_mul_neg s1 (p + 1)
    have hsp_abs : ∀ (u s U0e f₁ e₁ W Qp Qe : MvPolynomial (Fin a) K),
        f₁ = Qp - 1 → Qe = 1 + e₁ * U0e → u * U0e = 1 - s →
        u * f₁ - (e₁ + W) = u * (Qp - Qe - W) + (u - 1) * W - s * e₁ := by
      intro u s U0e f₁ e₁ W Qp Qe hf1 hQe huU
      rw [hf1, hQe]
      have h1 : u * (e₁ * U0e) = (1 - s) * e₁ := by rw [← huU]; ring
      calc u * (Qp - 1) - (e₁ + W)
          = u * (e₁ * U0e) + u * (Qp - (1 + e₁ * U0e) - W) + u * W - (e₁ + W) := by ring
        _ = (1 - s) * e₁ + u * (Qp - (1 + e₁ * U0e) - W) + u * W - (e₁ + W) := by rw [h1]
        _ = u * (Qp - (1 + e₁ * U0e) - W) + (u - 1) * W - s * e₁ := by ring
    have hsp : f2 - (MvPolynomial.esymm (Fin a) K 1 + W1K) =
        u1 * ((∏ i : Fin a, Qbar (MvPolynomial.X i)) - Qbar (MvPolynomial.esymm (Fin a) K 1) -
          W1K) +
        (u1 - 1) * W1K - s1 ^ (p + 1) * MvPolynomial.esymm (Fin a) K 1 :=
      hsp_abs u1 (s1 ^ (p + 1)) (U0 (MvPolynomial.esymm (Fin a) K 1)) f1
        (MvPolynomial.esymm (Fin a) K 1) W1K (∏ i : Fin a, Qbar (MvPolynomial.X i))
        (Qbar (MvPolynomial.esymm (Fin a) K 1)) hf1_eq
        (hQbar_factor (MvPolynomial.esymm (Fin a) K 1)) hu1U0
    rw [hsp]
    have ht1 : HasOrderGe (u1 * ((∏ i : Fin a, Qbar (MvPolynomial.X i)) -
        Qbar (MvPolynomial.esymm (Fin a) K 1) - W1K)) (p + 1) := by
      simpa using hasOrderGe_mul (M := 0) (fun _ _ ↦ Nat.zero_le _) hΔK_ord
    have hu1_sub1 : HasOrderGe (u1 - 1) 1 := hasOrderGe_one_of_coeff_zero (by
      simp only [sub_eq_add_neg, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
        AddMonoidAlgebra.coeff_neg, Finsupp.neg_apply, hu1_coeff0, MvPolynomial.coeff_one,
        ↓reduceIte, add_neg_cancel])
    have ht2 : HasOrderGe ((u1 - 1) * W1K) (p + 1) :=
      hasOrderGe_mono (by omega) (hasOrderGe_mul hu1_sub1 (hasOrderGe_of_isHomogeneous hW1K_hom))
    have hs1p : HasOrderGe (s1 ^ (p + 1)) (p + 1) := by
      simpa [Nat.mul_one] using hasOrderGe_pow hs1_ord (p + 1)
    have ht3 : HasOrderGe (s1 ^ (p + 1) * MvPolynomial.esymm (Fin a) K 1) (p + 1) :=
      hasOrderGe_mono (by omega)
        (hasOrderGe_mul hs1p (hasOrderGe_of_isHomogeneous (isHomogeneous_esymm_fin a 1)))
    exact hasOrderGe_sub (hasOrderGe_add ht1 ht2) ht3
  let f0 : MvPolynomial (Fin a) K :=
    MvPolynomial.esymm (Fin a) K 1 + MvPolynomial.C (1 : K) * MvPolynomial.esymm (Fin a) K p
  have hf2_ord_p : HasOrderGe (f2 - f0) p := by
    have hsplit : f2 - f0 = (f2 - (MvPolynomial.esymm (Fin a) K 1 + W1K)) + j := by
      simp only [f0, map_one, one_mul]
      rw [show W1K = MvPolynomial.esymm (Fin a) K p + j from hW1K_eq]; ring
    rw [hsplit]
    exact hasOrderGe_add (hasOrderGe_mono (by omega) hf2_ord) (hasOrderGe_of_isHomogeneous hj_hom)
  have hf2_comp_p : MvPolynomial.homogeneousComponent p (f2 - f0) = j := by
    have hsplit : f2 - f0 = (f2 - (MvPolynomial.esymm (Fin a) K 1 + W1K)) + j := by
      simp only [f0, map_one, one_mul]
      rw [show W1K = MvPolynomial.esymm (Fin a) K p + j from hW1K_eq]; ring
    rw [hsplit, map_add, homogeneousComponent_eq_zero_of_hasOrderGe_succ hf2_ord, zero_add,
      MvPolynomial.homogeneousComponent_eq_self hj_hom]
  obtain ⟨f3, hf3_sym, hf3_ord, hJT3⟩ :=
    (normal_form_lemma3_order_reduction p a 1 hf2_sym hp2 hf2_ord_p).1
      ⟨by rw [hf2_comp_p]; exact hj_sym, by
        have h1 : (⟨MvPolynomial.homogeneousComponent p (f2 - f0),
            by rw [hf2_comp_p]; exact hj_sym⟩ : MvPolynomial.symmetricSubalgebra (Fin a) K) =
            ⟨j, hj_sym⟩ := by apply Subtype.ext; exact hf2_comp_p
        rw [h1]; exact hj_mem⟩
  let g : MvPolynomial (Fin a) K :=
    f3 - (MvPolynomial.esymm (Fin a) K 1 + MvPolynomial.esymm (Fin a) K p)
  have hg_sym : g.IsSymmetric :=
    hf3_sym.sub ((esymm_isSymmetric (Fin a) K 1).add (esymm_isSymmetric (Fin a) K p))
  have hg_ord : HasOrderGe g (p + 1) := by simpa [g, f0] using hf3_ord
  refine ⟨g, hg_sym, hg_ord, fun d ↦ ?_⟩
  have hf3_eq : MvPolynomial.esymm (Fin a) K 1 + MvPolynomial.esymm (Fin a) K p + g = f3 := by
    simp [g]
  have hJT_eq : SameJTOnAlt hf3_sym
      (((esymm_isSymmetric (Fin a) K 1).add (esymm_isSymmetric (Fin a) K p)).add hg_sym) d := by
    intro m; congr 2
    apply LinearMap.ext; intro x; apply Subtype.ext
    change truncMk K a d f3 * x.1 = truncMk K a d _ * x.1
    rw [hf3_eq]
  exact ((hJT3 d).trans ((hJT2 d).trans (hJT1 d))).symm.trans hJT_eq

/-- **Normal Form Corollary 6 (`a < p`)** (`results/half-spin-oddp-normal-form-note.md` §2,
`fbd0a2b`): for every prime `p`, field `K` of characteristic `p`, `a < p`, and every `d`, the
group operator `extMap a (jordanBlock K d)` and the Lie operator
`1 + derivationExt a (shift K d)` have the exact same full Jordan type on `Λ^a(J_d)`. -/
theorem normal_form_corollary6_a_lt_p (p : ℕ) [Fact p.Prime] [CharP K p] {a : ℕ} (hap : a < p)
    (d c : ℕ) :
    blockCount (extMap a (jordanBlock K d)) c =
      blockCount (1 + derivationExt a (shift K d)) c := by
  obtain ⟨e, he1, hHm, _⟩ := lefschetz_sec1_pieri_dictionary K a d
  have h1 : blockCount (extMap a (jordanBlock K d)) c =
      blockCount (1 + altMulOp K a d (groupOpPoly_isSymmetric K a)) c := by
    refine OddPBarrier.blockCount_conj' _ _ e (fun z ↦ ?_) c
    rw [LinearMap.add_apply, Module.End.one_apply, ← hHm z, LinearMap.sub_apply,
      Module.End.one_apply, map_sub, add_sub_cancel]
  have h2 : blockCount (1 + derivationExt a (shift K d)) c =
      blockCount (1 + altMulOp K a d (esymm_isSymmetric (Fin a) K 1)) c := by
    refine OddPBarrier.blockCount_conj' _ _ e (fun z ↦ ?_) c
    rw [LinearMap.add_apply, LinearMap.add_apply, Module.End.one_apply, Module.End.one_apply,
      map_add, he1 z]
  have hord : HasOrderGe (groupOpPoly K a - MvPolynomial.esymm (Fin a) K 1) 2 :=
    hasOrderGe_groupOpPoly_sub_e1 K a
  rw [h1, h2]
  exact normal_form_theorem4_a_lt_p p hap (groupOpPoly_isSymmetric K a) hord d c

/-- **Normal Form Corollary 6 (`p ≤ a < 2p`, Conjecture C for `a < 2p`)**
(`results/half-spin-oddp-normal-form-note.md` §2, `fbd0a2b`):
for every prime `p` (including `p = 2`), field `K` of characteristic `p`, `p ≤ a < 2p`, and every
`d`, the group operator `extMap a (jordanBlock K d)` has the exact same full Jordan type on
`Λ^a(J_d)` as `1 + (e_1 + e_p)` on `Alt_d`. -/
theorem normal_form_corollary6_group_eq_e1_add_ep (p : ℕ) [Fact p.Prime] [CharP K p]
    {a : ℕ} (hpa : p ≤ a) (ha2p : a < 2 * p) (d c : ℕ) :
    blockCount (extMap a (jordanBlock K d)) c =
      blockCount (1 + altMulOp K a d
        ((esymm_isSymmetric (Fin a) K 1).add (esymm_isSymmetric (Fin a) K p))) c := by
  obtain ⟨e, _, hHm, _⟩ := lefschetz_sec1_pieri_dictionary K a d
  have h1 : blockCount (extMap a (jordanBlock K d)) c =
      blockCount (1 + altMulOp K a d (groupOpPoly_isSymmetric K a)) c := by
    refine OddPBarrier.blockCount_conj' _ _ e (fun z ↦ ?_) c
    rw [LinearMap.add_apply, Module.End.one_apply, ← hHm z, LinearMap.sub_apply,
      Module.End.one_apply, map_sub, add_sub_cancel]
  rw [h1]
  obtain ⟨g, hg, hgord, hjt⟩ := normal_form_proposition5_group_lambda_one (K := K) p hpa ha2p
  have hf_sym : ((MvPolynomial.esymm (Fin a) K 1 + MvPolynomial.esymm (Fin a) K p) +
      g).IsSymmetric :=
    ((esymm_isSymmetric (Fin a) K 1).add (esymm_isSymmetric (Fin a) K p)).add hg
  have hord1 : HasOrderGe (((MvPolynomial.esymm (Fin a) K 1 + MvPolynomial.esymm (Fin a) K p) + g) -
      (MvPolynomial.esymm (Fin a) K 1 +
        MvPolynomial.C (1 : K) * MvPolynomial.esymm (Fin a) K p)) (p + 1) := by
    simpa using hgord
  have hrem := normal_form_remove_above_p p hpa ha2p (one_ne_zero (α := K)) hf_sym hord1 d c
  have h1_eq : altMulOp K a d (e1_add_C_mul_ep_isSymmetric a p (1 : K)) =
      altMulOp K a d ((esymm_isSymmetric (Fin a) K 1).add (esymm_isSymmetric (Fin a) K p)) := by
    apply LinearMap.ext; intro x; apply Subtype.ext
    change truncMk K a d _ * x.1 = truncMk K a d _ * x.1
    simp
  rw [hjt d c, hrem, h1_eq]

end NormalFormMoves

section LefschetzSection3And5

variable {K : Type*} [Field K]

/-- Helper: symmetric multiplication commutes with `permAlgOp`. -/
private lemma mulLeft_truncMk_comm_permAlgOp {a d : ℕ} {f : MvPolynomial (Fin a) K}
    (hf : f.IsSymmetric) (c : Equiv.Perm (Fin a) → K) (x : TruncPoly K a d) :
    truncMk K a d f * permAlgOp K a d c x = permAlgOp K a d c (truncMk K a d f * x) := by
  simp only [permAlgOp, LinearMap.sum_apply, LinearMap.smul_apply, AlgEquiv.toLinearMap_apply,
    Finset.mul_sum, mul_smul_comm]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [map_mul, permTrunc_truncMk, hf σ]

/-- `LinearMap.range (permAlgOp K a d c)` is invariant under multiplication by any
symmetric polynomial. -/
lemma mulLeft_truncMk_mem_range_permAlgOp {a d : ℕ} {f : MvPolynomial (Fin a) K}
    (hf : f.IsSymmetric) (c : Equiv.Perm (Fin a) → K) :
    ∀ x ∈ LinearMap.range (permAlgOp K a d c),
      truncMk K a d f * x ∈ LinearMap.range (permAlgOp K a d c) := by
  rintro _ ⟨y, rfl⟩
  exact ⟨truncMk K a d f * y, (mulLeft_truncMk_comm_permAlgOp hf c y).symm⟩

/-- Helper: `groupOpPoly K a` equals `∑ r ∈ Finset.Icc 1 a, esymm (Fin a) K r`. -/
private lemma groupOpPoly_eq_sum_esymm (a : ℕ) :
    groupOpPoly K a = ∑ r ∈ Finset.Icc 1 a, MvPolynomial.esymm (Fin a) K r := by
  rw [groupOpPoly_eq_sum_nonempty]
  have hmaps : ∀ s ∈ (Finset.univ : Finset (Fin a)).powerset.erase ∅,
      s.card ∈ Finset.Icc 1 a := fun s hs ↦ by
    have hne : s ≠ ∅ := (Finset.mem_erase.mp hs).1
    have hpos : 0 < s.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hne)
    have hle : s.card ≤ a := by
      simpa using Finset.card_le_univ s
    exact Finset.mem_Icc.mpr ⟨hpos, hle⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  rw [MvPolynomial.esymm]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext s
  simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_powerset, Finset.subset_univ,
    and_true, Finset.mem_powersetCard]
  have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
  constructor
  · rintro ⟨_, hcard⟩; exact ⟨trivial, hcard⟩
  · rintro ⟨_, hcard⟩
    refine ⟨?_, hcard⟩
    intro hemp; rw [hemp, Finset.card_empty] at hcard; omega

/-- Helper: telescoping identity `∑ r, x_r ∏_{j < r} (1 + x_j) = ∏ r (1 + x_r) - 1`. -/
private lemma telescoping_prod_sub_one {R : Type*} [CommRing R] :
    ∀ (a : ℕ) (x : Fin a → R),
      ∑ r : Fin a, x r * ∏ j ∈ Finset.univ.filter (· < r), (1 + x j) =
        (∏ r : Fin a, (1 + x r)) - 1 := by
  intro a
  induction a with
  | zero => intro x; simp
  | succ a ih =>
    intro x
    rw [Fin.sum_univ_castSucc, Fin.prod_univ_castSucc]
    have hprev : ∀ i : Fin a,
        (∏ j ∈ Finset.univ.filter (· < i.castSucc), (1 + x j)) =
          ∏ j ∈ Finset.univ.filter (· < i), (1 + x j.castSucc) := fun i ↦ by
      refine Finset.prod_bij (fun j hj ↦ ⟨j.1, by
          have hlt : j < i.castSucc := (Finset.mem_filter.mp hj).2
          have hi2 : i.1 < a := i.2
          change j.1 < i.1 at hlt; omega⟩)
        (fun j hj ↦ by
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_⟩
          exact (Finset.mem_filter.mp hj).2)
        (fun j₁ _ j₂ _ heq ↦ Fin.ext (by simpa using congrArg Fin.val heq))
        (fun j hj ↦ ⟨j.castSucc, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (Finset.mem_filter.mp hj).2⟩, Fin.ext rfl⟩)
        (fun j _ ↦ rfl)
    have hlast : (∏ j ∈ Finset.univ.filter (· < Fin.last a), (1 + x j)) =
        ∏ j : Fin a, (1 + x j.castSucc) := by
      refine Finset.prod_bij (fun j hj ↦ ⟨j.1, (Finset.mem_filter.mp hj).2⟩)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun j₁ _ j₂ _ heq ↦ Fin.ext (by simpa using congrArg Fin.val heq))
        (fun j _ ↦ ⟨j.castSucc, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩, Fin.ext rfl⟩)
        (fun _ _ ↦ rfl)
    have hsum1 : ∑ i : Fin a, x i.castSucc *
        ∏ j ∈ Finset.univ.filter (· < i.castSucc), (1 + x j) =
        (∏ i : Fin a, (1 + x i.castSucc)) - 1 := by
      calc ∑ i : Fin a, x i.castSucc * ∏ j ∈ Finset.univ.filter (· < i.castSucc), (1 + x j)
          = ∑ i : Fin a, x i.castSucc * ∏ j ∈ Finset.univ.filter (· < i), (1 + x j.castSucc) :=
              Finset.sum_congr rfl fun i _ ↦ by rw [hprev i]
        _ = (∏ i : Fin a, (1 + x i.castSucc)) - 1 := ih (fun i ↦ x i.castSucc)
    rw [hsum1, hlast]
    ring

/-- Helper: matrix rank is invariant under any field homomorphism. -/
private lemma matrix_rank_map_fieldHom {L F : Type*} [Field L] [Field F]
    {ι : Type*} [Fintype ι] (φ : L →+* F) (M : Matrix ι ι L) :
    (M.map φ).rank = M.rank := by
  classical
  obtain ⟨V, U, e, hV, hU, hVU⟩ := Matrix.exists_rank_normal_form M
  have hVdet : IsUnit (V.map φ).det := by
    have h1 : IsUnit V.det := (Matrix.isUnit_iff_isUnit_det V).mp hV
    have h2 : (V.map φ).det = φ V.det := (RingHom.map_det φ V).symm
    rw [h2]
    exact h1.map φ
  have hUdet : IsUnit (U.map φ).det := by
    have h1 : IsUnit U.det := (Matrix.isUnit_iff_isUnit_det U).mp hU
    have h2 : (U.map φ).det = φ U.det := (RingHom.map_det φ U).symm
    rw [h2]
    exact h1.map φ
  have hmap : (V.map φ) * (M.map φ) * (U.map φ) =
      (Matrix.fromBlocks (1 : Matrix (Fin M.rank) (Fin M.rank) F) 0 0 0).submatrix e e := by
    have h1 := congrArg φ.mapMatrix hVU
    rw [map_mul, map_mul] at h1
    change φ.mapMatrix V * φ.mapMatrix M * φ.mapMatrix U = _
    rw [h1]
    ext i j
    change φ ((Matrix.fromBlocks (1 : Matrix (Fin M.rank) (Fin M.rank) L) 0 0 0) (e i) (e j)) =
      (Matrix.fromBlocks (1 : Matrix (Fin M.rank) (Fin M.rank) F) 0 0 0) (e i) (e j)
    generalize e i = xi
    generalize e j = xj
    cases xi <;> cases xj <;> simp [Matrix.one_apply]
  calc (M.map φ).rank
      = (V.map φ * M.map φ).rank :=
          (Matrix.rank_mul_eq_right_of_isUnit_det (V.map φ) (M.map φ) hVdet).symm
    _ = (V.map φ * M.map φ * U.map φ).rank :=
          (Matrix.rank_mul_eq_left_of_isUnit_det (U.map φ) (V.map φ * M.map φ) hUdet).symm
    _ = ((Matrix.fromBlocks (1 : Matrix (Fin M.rank) (Fin M.rank) F) 0 0 0).submatrix e e).rank :=
          by rw [hmap]
    _ = (Matrix.fromBlocks (1 : Matrix (Fin M.rank) (Fin M.rank) F) 0 0 0).rank :=
          Matrix.rank_submatrix _ e e
    _ = (Matrix.diagonal (Sum.elim (fun _ : Fin M.rank ↦ (1 : F))
          (fun _ : Fin (Fintype.card ι - M.rank) ↦ (0 : F)))).rank := by
          rw [← Matrix.fromBlocks_diagonal, Matrix.diagonal_one, Matrix.diagonal_zero]
    _ = Fintype.card {x : Fin M.rank ⊕ Fin (Fintype.card ι - M.rank) //
          Sum.elim (fun _ ↦ (1 : F)) (fun _ ↦ (0 : F)) x ≠ 0} :=
          Matrix.rank_diagonal _
    _ = M.rank := by
          let eqv : {x : Fin M.rank ⊕ Fin (Fintype.card ι - M.rank) //
              Sum.elim (fun _ ↦ (1 : F)) (fun _ ↦ (0 : F)) x ≠ 0} ≃ Fin M.rank :=
            { toFun := fun ⟨v, hv⟩ ↦ match v with
                | Sum.inl i => i
                | Sum.inr _ => absurd (by simp) hv
              invFun := fun i ↦ ⟨Sum.inl i, by simp⟩
              left_inv := fun ⟨v, hv⟩ ↦ by
                cases v with
                | inl i => rfl
                | inr _ => exact absurd (by simp) hv
              right_inv := fun i ↦ rfl }
          rw [Fintype.card_congr eqv, Fintype.card_fin]

/-- Helper: specialization rank at `0` is bounded above by generic rank over `RatFunc K`. -/
private lemma matrix_rank_eval_zero_le_ratFunc {ι : Type*} [Fintype ι]
    (M : Matrix ι ι (Polynomial K)) :
    (M.map (Polynomial.eval 0)).rank ≤
      (M.map (algebraMap (Polynomial K) (RatFunc K))).rank := by
  classical
  let M₀ : Matrix ι ι K := M.map (Polynomial.eval 0)
  obtain ⟨V, U, e, hV, hU, hVU⟩ := Matrix.exists_rank_normal_form M₀
  let N : Matrix ι ι (Polynomial K) := V.map Polynomial.C * M * U.map Polynomial.C
  let idx : Fin M₀.rank → ι := fun i ↦ e.symm (Sum.inl i)
  let S : Matrix (Fin M₀.rank) (Fin M₀.rank) (Polynomial K) := N.submatrix idx idx
  have hNeval : N.map (Polynomial.eval 0) = V * M₀ * U := by
    have h1 : (Polynomial.evalRingHom (0 : K)).mapMatrix N =
        ((Polynomial.evalRingHom (0 : K)).mapMatrix (V.map Polynomial.C)) *
        ((Polynomial.evalRingHom (0 : K)).mapMatrix M) *
        ((Polynomial.evalRingHom (0 : K)).mapMatrix (U.map Polynomial.C)) := by
      simp only [N, map_mul]
    have hV0 : (Polynomial.evalRingHom (0 : K)).mapMatrix (V.map Polynomial.C) = V := by
      ext i j; simp
    have hU0 : (Polynomial.evalRingHom (0 : K)).mapMatrix (U.map Polynomial.C) = U := by
      ext i j; simp
    change (Polynomial.evalRingHom (0 : K)).mapMatrix N = V * M₀ * U
    rw [h1, hV0, hU0]; rfl
  have hSeval : S.map (Polynomial.eval 0) = 1 := by
    ext i j
    change Polynomial.eval 0 (N (e.symm (Sum.inl i)) (e.symm (Sum.inl j))) = _
    have h1 : Polynomial.eval 0 (N (e.symm (Sum.inl i)) (e.symm (Sum.inl j))) =
        (N.map (Polynomial.eval 0)) (e.symm (Sum.inl i)) (e.symm (Sum.inl j)) := rfl
    rw [h1, hNeval, hVU]
    simp [Matrix.submatrix_apply, Matrix.one_apply]
  have hdet_ne : S.det ≠ 0 := by
    intro h0
    have hev := congrArg (Polynomial.eval (0 : K)) h0
    have hmap_det : Polynomial.eval 0 S.det = (S.map (Polynomial.eval 0)).det :=
      RingHom.map_det (Polynomial.evalRingHom (0 : K)) S
    rw [hmap_det, hSeval, Matrix.det_one, Polynomial.eval_zero] at hev
    exact one_ne_zero hev
  let ιF : Polynomial K →+* RatFunc K := algebraMap (Polynomial K) (RatFunc K)
  let φ : K →+* RatFunc K := algebraMap K (RatFunc K)
  have hSdetF : ((N.map ιF).submatrix idx idx).det ≠ 0 := by
    have hsub : (N.map ιF).submatrix idx idx = ιF.mapMatrix S := rfl
    rw [hsub, ← RingHom.map_det ιF S]
    intro h0
    apply hdet_ne
    exact RatFunc.algebraMap_injective K (by rwa [map_zero])
  have hle_N : M₀.rank ≤ (N.map ιF).rank := by
    calc M₀.rank = Fintype.card (Fin M₀.rank) := (Fintype.card_fin M₀.rank).symm
      _ = ((N.map ιF).submatrix idx idx).rank := (Matrix.rank_of_det_ne_zero hSdetF).symm
      _ ≤ (N.map ιF).rank := Matrix.rank_submatrix_le (N.map ιF) idx idx
  have hVdetF : IsUnit (V.map φ).det := by
    have h1 : IsUnit V.det := (Matrix.isUnit_iff_isUnit_det V).mp hV
    have h2 : (V.map φ).det = φ V.det := (RingHom.map_det φ V).symm
    rw [h2]; exact h1.map φ
  have hUdetF : IsUnit (U.map φ).det := by
    have h1 : IsUnit U.det := (Matrix.isUnit_iff_isUnit_det U).mp hU
    have h2 : (U.map φ).det = φ U.det := (RingHom.map_det φ U).symm
    rw [h2]; exact h1.map φ
  have hNmap : N.map ιF = V.map φ * M.map ιF * U.map φ := by
    have h1 : ιF.mapMatrix N =
        ιF.mapMatrix (V.map Polynomial.C) * ιF.mapMatrix M * ιF.mapMatrix (U.map Polynomial.C) := by
      simp only [N, map_mul]
    have hcomp : ∀ x : K, ιF (Polynomial.C x) = φ x := fun x ↦ by
      change algebraMap (Polynomial K) (RatFunc K) (algebraMap K (Polynomial K) x) = _
      exact (IsScalarTower.algebraMap_apply K (Polynomial K) (RatFunc K) x).symm
    have hVF : ιF.mapMatrix (V.map Polynomial.C) = V.map φ := by ext i j; exact hcomp (V i j)
    have hUF : ιF.mapMatrix (U.map Polynomial.C) = U.map φ := by ext i j; exact hcomp (U i j)
    change ιF.mapMatrix N = V.map φ * M.map ιF * U.map φ
    rw [h1, hVF, hUF]; rfl
  have hNrank : (N.map ιF).rank = (M.map ιF).rank := by
    rw [hNmap, Matrix.rank_mul_eq_left_of_isUnit_det (U.map φ) _ hUdetF,
      Matrix.rank_mul_eq_right_of_isUnit_det (V.map φ) _ hVdetF]
  exact hNrank ▸ hle_N

/-- Matrix representation of an endomorphism of `TruncPoly L a d` in the monomial basis. -/
private noncomputable def truncToMat {L : Type*} [Field L] {a d : ℕ}
    (T : Module.End L (TruncPoly L a d)) : Matrix (Fin a → Fin d) (Fin a → Fin d) L :=
  LinearMap.toMatrix'
    ((truncPolyEquivFun L a d).toLinearMap.comp
      (T.comp (truncPolyEquivFun L a d).symm.toLinearMap))

private lemma truncToMat_rank {L : Type*} [Field L] {a d : ℕ}
    (T : Module.End L (TruncPoly L a d)) :
    (truncToMat T).rank = finrank L (LinearMap.range T) := by
  rw [truncToMat, Matrix.rank, ← Matrix.toLin'_apply', Matrix.toLin'_toMatrix']
  have h1 : LinearMap.range
      ((truncPolyEquivFun L a d).toLinearMap.comp
        (T.comp (truncPolyEquivFun L a d).symm.toLinearMap)) =
      Submodule.map (truncPolyEquivFun L a d).toLinearMap (LinearMap.range T) := by
    rw [LinearMap.range_comp, LinearMap.range_comp_of_range_eq_top _
      (LinearMap.range_eq_top.mpr (truncPolyEquivFun L a d).symm.surjective)]
  rw [h1]
  exact (Submodule.equivMapOfInjective (truncPolyEquivFun L a d).toLinearMap
    (truncPolyEquivFun L a d).injective (LinearMap.range T)).finrank_eq.symm

private lemma truncToMat_comp {L : Type*} [Field L] {a d : ℕ}
    (T₁ T₂ : Module.End L (TruncPoly L a d)) :
    truncToMat (T₁.comp T₂) = truncToMat T₁ * truncToMat T₂ := by
  apply Matrix.toLin'.injective
  rw [truncToMat, truncToMat, truncToMat, Matrix.toLin'_mul, Matrix.toLin'_toMatrix',
    Matrix.toLin'_toMatrix', Matrix.toLin'_toMatrix']
  apply LinearMap.ext; intro v
  simp [LinearMap.comp_apply]

private lemma truncToMat_pow {L : Type*} [Field L] {a d : ℕ}
    (T : Module.End L (TruncPoly L a d)) (n : ℕ) :
    truncToMat (T ^ n) = (truncToMat T) ^ n := by
  induction n with
  | zero =>
    apply Matrix.toLin'.injective
    rw [pow_zero, pow_zero, Matrix.toLin'_one, truncToMat, Matrix.toLin'_toMatrix']
    apply LinearMap.ext; intro v; simp
  | succ n ih =>
    rw [pow_succ, pow_succ, ← ih]
    exact truncToMat_comp (T ^ n) T

private lemma truncToMat_add {L : Type*} [Field L] {a d : ℕ}
    (T₁ T₂ : Module.End L (TruncPoly L a d)) :
    truncToMat (T₁ + T₂) = truncToMat T₁ + truncToMat T₂ := by
  apply Matrix.toLin'.injective
  rw [truncToMat, truncToMat, truncToMat, map_add, Matrix.toLin'_toMatrix',
    Matrix.toLin'_toMatrix', Matrix.toLin'_toMatrix']
  apply LinearMap.ext; intro v; simp

private lemma truncToMat_smul {L : Type*} [Field L] {a d : ℕ} (r : L)
    (T : Module.End L (TruncPoly L a d)) :
    truncToMat (r • T) = r • truncToMat T := by
  apply Matrix.toLin'.injective
  rw [truncToMat, truncToMat, map_smul, Matrix.toLin'_toMatrix', Matrix.toLin'_toMatrix']
  apply LinearMap.ext; intro v; simp

private lemma truncToMat_sum {L : Type*} [Field L] {a d : ℕ} {ι' : Type*} (s : Finset ι')
    (T : ι' → Module.End L (TruncPoly L a d)) :
    truncToMat (∑ i ∈ s, T i) = ∑ i ∈ s, truncToMat (T i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    apply Matrix.toLin'.injective
    rw [truncToMat, Finset.sum_empty, Finset.sum_empty, map_zero, Matrix.toLin'_toMatrix']
    apply LinearMap.ext; intro v; simp
  | insert i s his ih =>
    rw [Finset.sum_insert his, Finset.sum_insert his, truncToMat_add, ih]

private lemma truncPolyEquivFun_symm_single {L : Type*} [Field L] {a d : ℕ}
    (β : Fin a → Fin d) :
    (truncPolyEquivFun L a d).symm (Pi.single (M := fun _ ↦ L) β (1 : L)) =
      truncMk L a d (MvPolynomial.monomial
        (Finsupp.equivFunOnFinite.symm fun i ↦ (β i).1) (1 : L)) := by
  change truncMk L a d (∑ α : Fin a → Fin d,
    MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun i ↦ (α i).1)
      (Pi.single (M := fun _ ↦ L) β (1 : L) α)) = _
  rw [Finset.sum_eq_single β]
  · simp
  · intro α _ hne; simp [Pi.single_eq_of_ne hne]
  · intro h; exact (h (Finset.mem_univ β)).elim

/-- Helper: rank lower semicontinuity `rank (H_a^j ∘ P) ≤ rank (H_m^j ∘ P)` for every `K[S_a]`
operator `P = permAlgOp K a d c'`. -/
private lemma finrank_range_e1_pow_comp_permAlgOp_le (a d : ℕ)
    (c' : Equiv.Perm (Fin a) → K) (j : ℕ) :
    finrank K (LinearMap.range
        (((LinearMap.mulLeft K (truncMk K a d (MvPolynomial.esymm (Fin a) K 1))) ^ j).comp
          (permAlgOp K a d c'))) ≤
    finrank K (LinearMap.range
        (((LinearMap.mulLeft K (truncMk K a d (groupOpPoly K a))) ^ j).comp
          (permAlgOp K a d c'))) := by
  classical
  by_cases ha0 : a = 0
  · subst ha0
    have heq : MvPolynomial.esymm (Fin 0) K 1 = groupOpPoly K 0 := by
      rw [MvPolynomial.esymm, groupOpPoly]
      have hemp : (Finset.univ : Finset (Fin 0)).powersetCard 1 = ∅ := by
        rw [Finset.powersetCard_eq_empty]; simp
      rw [hemp]; simp
    rw [heq]
  have ha1 : 1 ≤ a := Nat.pos_of_ne_zero ha0
  let F := RatFunc K
  let φ : K →+* F := algebraMap K F
  let ιF : Polynomial K →+* F := algebraMap (Polynomial K) F
  have htoMat_mulLeft_map : ∀ (f : MvPolynomial (Fin a) K),
      truncToMat (LinearMap.mulLeft F (truncMk F a d (MvPolynomial.map φ f))) =
        (truncToMat (LinearMap.mulLeft K (truncMk K a d f))).map φ := by
    intro f
    ext α β
    simp only [truncToMat, Matrix.map_apply, LinearMap.toMatrix'_apply, LinearMap.comp_apply,
      LinearEquiv.coe_coe, LinearMap.mulLeft_apply]
    rw [truncPolyEquivFun_symm_single (L := F) β, truncPolyEquivFun_symm_single (L := K) β,
      ← map_mul, ← map_mul, truncPolyEquivFun_truncMk, truncPolyEquivFun_truncMk]
    have hmon : MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun i ↦ (β i).1) (1 : F) =
        MvPolynomial.map φ (MvPolynomial.monomial
          (Finsupp.equivFunOnFinite.symm fun i ↦ (β i).1) (1 : K)) := by
      simp [MvPolynomial.map_monomial]
    rw [hmon, ← map_mul, MvPolynomial.coeff_map]
  have htoMat_perm_map :
      truncToMat (permAlgOp F a d (φ ∘ c')) = (truncToMat (permAlgOp K a d c')).map φ := by
    ext α β
    simp only [truncToMat, Matrix.map_apply, LinearMap.toMatrix'_apply, LinearMap.comp_apply,
      LinearEquiv.coe_coe, permAlgOp, LinearMap.sum_apply, LinearMap.smul_apply,
      AlgEquiv.toLinearMap_apply, map_sum, map_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, Function.comp_apply]
    rw [truncPolyEquivFun_symm_single (L := F) β, truncPolyEquivFun_symm_single (L := K) β]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [permTrunc_truncMk, permTrunc_truncMk, truncPolyEquivFun_truncMk, truncPolyEquivFun_truncMk,
      MvPolynomial.rename_monomial, MvPolynomial.rename_monomial,
      MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
    split_ifs <;> simp
  let B (r : ℕ) : Matrix (Fin a → Fin d) (Fin a → Fin d) K :=
    truncToMat (LinearMap.mulLeft K (truncMk K a d (MvPolynomial.esymm (Fin a) K r)))
  let Q : Matrix (Fin a → Fin d) (Fin a → Fin d) K := truncToMat (permAlgOp K a d c')
  let M : Matrix (Fin a → Fin d) (Fin a → Fin d) (Polynomial K) :=
    (∑ r ∈ Finset.Icc 1 a, ((Polynomial.X : Polynomial K) ^ (r - 1)) • (B r).map Polynomial.C) ^ j *
      Q.map Polynomial.C
  have hMeval : M.map (Polynomial.eval 0) = (B 1) ^ j * Q := by
    change (Polynomial.evalRingHom (0 : K)).mapMatrix M = (B 1) ^ j * Q
    have hsum : (Polynomial.evalRingHom (0 : K)).mapMatrix
        (∑ r ∈ Finset.Icc 1 a,
          ((Polynomial.X : Polynomial K) ^ (r - 1)) • (B r).map Polynomial.C) = B 1 := by
      rw [map_sum, Finset.sum_eq_single 1]
      · ext α β; simp
      · intro r hr hne
        have hr2 : 1 ≤ r - 1 := by have := (Finset.mem_Icc.mp hr).1; omega
        ext α β
        simp [Polynomial.eval_pow, zero_pow (by omega : r - 1 ≠ 0)]
      · intro h; exact (h (Finset.mem_Icc.mpr ⟨le_refl 1, ha1⟩)).elim
    simp only [M, map_mul, map_pow, hsum]
    congr 1
    ext α β; simp
  let t : F := ιF Polynomial.X
  have ht_ne : t ≠ 0 := fun h0 ↦
    Polynomial.X_ne_zero (RatFunc.algebraMap_injective K (by rwa [map_zero]))
  let Xt_poly : MvPolynomial (Fin a) F :=
    ∑ r ∈ Finset.Icc 1 a, MvPolynomial.C (t ^ (r - 1)) * MvPolynomial.esymm (Fin a) F r
  let Xt_op : Module.End F (TruncPoly F a d) := LinearMap.mulLeft F (truncMk F a d Xt_poly)
  have hMmap : M.map ιF = truncToMat ((Xt_op ^ j).comp (permAlgOp F a d (φ ∘ c'))) := by
    rw [truncToMat_comp, truncToMat_pow, htoMat_perm_map]
    change ιF.mapMatrix M = _
    simp only [M, map_mul, map_pow]
    have hQmap : ιF.mapMatrix (Q.map Polynomial.C) = Q.map φ := by
      ext α β
      change algebraMap (Polynomial K) F (algebraMap K (Polynomial K) (Q α β)) = φ (Q α β)
      exact (IsScalarTower.algebraMap_apply K (Polynomial K) F (Q α β)).symm
    rw [hQmap]
    congr 2
    have hXt_eq : Xt_op = ∑ r ∈ Finset.Icc 1 a,
        (t ^ (r - 1)) • LinearMap.mulLeft F (truncMk F a d (MvPolynomial.esymm (Fin a) F r)) := by
      apply LinearMap.ext; intro x
      simp only [Xt_op, Xt_poly, LinearMap.mulLeft_apply, map_sum, map_mul, Finset.sum_mul,
        LinearMap.sum_apply, LinearMap.smul_apply]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      change algebraMap F (TruncPoly F a d) (t ^ (r - 1)) *
        truncMk F a d (MvPolynomial.esymm (Fin a) F r) * x =
        t ^ (r - 1) • (truncMk F a d (MvPolynomial.esymm (Fin a) F r) * x)
      rw [mul_assoc, Algebra.smul_def]
    rw [hXt_eq, truncToMat_sum, map_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [truncToMat_smul]
    have hesymm_map : MvPolynomial.map φ (MvPolynomial.esymm (Fin a) K r) =
        MvPolynomial.esymm (Fin a) F r := by
      simp [MvPolynomial.esymm, map_sum, map_prod]
    rw [← hesymm_map, htoMat_mulLeft_map]
    ext α β
    change ιF (Polynomial.X ^ (r - 1) * Polynomial.C (B r α β)) = t ^ (r - 1) * φ (B r α β)
    rw [map_mul, map_pow]
    rfl
  let D_t : TruncPoly F a d ≃ₐ[F] TruncPoly F a d :=
    truncSubstEquiv (d := d) (fun _ ↦ MvPolynomial.C t) (fun _ ↦ by simpa using ht_ne)
  have hDt_perm : ∀ (σ : Equiv.Perm (Fin a)) (x : TruncPoly F a d),
      D_t (permTrunc F a d σ x) = permTrunc F a d σ (D_t x) := by
    intro σ x
    obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective x
    change D_t (truncMk F a d (MvPolynomial.rename σ g)) =
      permTrunc F a d σ (D_t (truncMk F a d g))
    rw [truncSubstEquiv_truncMk, truncSubstEquiv_truncMk, permTrunc_truncMk]
    congr 1
    have hcomp : (MvPolynomial.aeval fun i : Fin a ↦ MvPolynomial.X i * MvPolynomial.C t).comp
        (MvPolynomial.rename σ) =
        (MvPolynomial.rename σ).comp
          (MvPolynomial.aeval fun i : Fin a ↦ MvPolynomial.X i * MvPolynomial.C t) := by
      apply MvPolynomial.algHom_ext; intro i; simp
    exact AlgHom.congr_fun hcomp g
  have hDt_P : ∀ x : TruncPoly F a d,
      D_t (permAlgOp F a d (φ ∘ c') x) = permAlgOp F a d (φ ∘ c') (D_t x) := fun x ↦ by
    simp only [permAlgOp, LinearMap.sum_apply, LinearMap.smul_apply, AlgEquiv.toLinearMap_apply,
      map_sum, map_smul]
    refine Finset.sum_congr rfl fun σ _ ↦ by rw [hDt_perm σ x]
  have hDt_Hm : D_t (truncMk F a d (groupOpPoly F a)) = t • truncMk F a d Xt_poly := by
    rw [truncSubstEquiv_truncMk, groupOpPoly_eq_sum_esymm, map_sum]
    have hterm : ∀ r ∈ Finset.Icc 1 a,
        MvPolynomial.aeval (fun i : Fin a ↦ MvPolynomial.X i * MvPolynomial.C t)
          (MvPolynomial.esymm (Fin a) F r) =
        MvPolynomial.C t * (MvPolynomial.C (t ^ (r - 1)) * MvPolynomial.esymm (Fin a) F r) := by
      intro r hr
      have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
      rw [MvPolynomial.esymm, map_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      have hcard : s.card = r := (Finset.mem_powersetCard.mp hs).2
      rw [map_prod]
      simp only [MvPolynomial.aeval_X, Finset.prod_mul_distrib, Finset.prod_const, hcard]
      rw [← map_pow, ← mul_assoc, ← map_mul, ← pow_succ', Nat.sub_add_cancel hr1, mul_comm]
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, map_mul]
    change algebraMap F (TruncPoly F a d) t * truncMk F a d Xt_poly = _
    rw [Algebra.smul_def]
  have hDt_conj : ∀ x : TruncPoly F a d,
      D_t (((LinearMap.mulLeft F (truncMk F a d (groupOpPoly F a))) ^ j).comp
          (permAlgOp F a d (φ ∘ c')) x) =
        (t ^ j) • ((Xt_op ^ j).comp (permAlgOp F a d (φ ∘ c')) (D_t x)) := by
    intro x
    have hpow_mul : ∀ (n : ℕ) (u y : TruncPoly F a d),
        ((LinearMap.mulLeft F u) ^ n) y = u ^ n * y := by
      intro n u y
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ', Module.End.mul_apply, ih, LinearMap.mulLeft_apply, pow_succ', mul_assoc]
    simp only [LinearMap.comp_apply, hpow_mul, map_mul, map_pow, hDt_Hm, hDt_P, smul_pow,
      smul_mul_assoc]
    exact congrArg (t ^ j • ·) (hpow_mul j (truncMk F a d Xt_poly) _).symm
  have hrank_Xt : finrank F (LinearMap.range ((Xt_op ^ j).comp (permAlgOp F a d (φ ∘ c')))) =
      finrank F (LinearMap.range
        (((LinearMap.mulLeft F (truncMk F a d (groupOpPoly F a))) ^ j).comp
          (permAlgOp F a d (φ ∘ c')))) := by
    have hsmul_range : LinearMap.range
        ((t ^ j) • ((Xt_op ^ j).comp (permAlgOp F a d (φ ∘ c')))) =
        LinearMap.range ((Xt_op ^ j).comp (permAlgOp F a d (φ ∘ c'))) := by
      ext y
      constructor
      · rintro ⟨x, rfl⟩
        exact ⟨(t ^ j) • x, by simp⟩
      · rintro ⟨x, rfl⟩
        refine ⟨(t ^ j)⁻¹ • x, ?_⟩
        simp [smul_smul, inv_mul_cancel₀ (pow_ne_zero j ht_ne)]
    have hconj_range : Submodule.map D_t.toLinearMap
        (LinearMap.range (((LinearMap.mulLeft F (truncMk F a d (groupOpPoly F a))) ^ j).comp
          (permAlgOp F a d (φ ∘ c')))) =
        LinearMap.range ((t ^ j) • ((Xt_op ^ j).comp (permAlgOp F a d (φ ∘ c')))) := by
      ext y
      constructor
      · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
        exact ⟨D_t x, (hDt_conj x).symm⟩
      · rintro ⟨x, rfl⟩
        refine ⟨_, ⟨D_t.symm x, rfl⟩, ?_⟩
        rw [AlgEquiv.toLinearMap_apply, hDt_conj, D_t.apply_symm_apply]
        rfl
    rw [← hsmul_range, ← hconj_range]
    exact (Submodule.equivMapOfInjective D_t.toLinearMap D_t.injective _).finrank_eq.symm
  have hHm_map : MvPolynomial.map φ (groupOpPoly K a) = groupOpPoly F a := by
    simp [groupOpPoly, map_sub, map_prod, map_add, map_one, MvPolynomial.map_X]
  calc finrank K (LinearMap.range
        (((LinearMap.mulLeft K (truncMk K a d (MvPolynomial.esymm (Fin a) K 1))) ^ j).comp
          (permAlgOp K a d c')))
      = (truncToMat (((LinearMap.mulLeft K
            (truncMk K a d (MvPolynomial.esymm (Fin a) K 1))) ^ j).comp
          (permAlgOp K a d c'))).rank := (truncToMat_rank _).symm
    _ = ((B 1) ^ j * Q).rank := by rw [truncToMat_comp, truncToMat_pow]
    _ = (M.map (Polynomial.eval 0)).rank := by rw [hMeval]
    _ ≤ (M.map ιF).rank := matrix_rank_eval_zero_le_ratFunc M
    _ = finrank F (LinearMap.range ((Xt_op ^ j).comp (permAlgOp F a d (φ ∘ c')))) := by
          rw [hMmap, truncToMat_rank]
    _ = finrank F (LinearMap.range
          (((LinearMap.mulLeft F (truncMk F a d (groupOpPoly F a))) ^ j).comp
            (permAlgOp F a d (φ ∘ c')))) := hrank_Xt
    _ = (truncToMat (((LinearMap.mulLeft F (truncMk F a d (groupOpPoly F a))) ^ j).comp
          (permAlgOp F a d (φ ∘ c')))).rank := (truncToMat_rank _).symm
    _ = ((truncToMat (((LinearMap.mulLeft K (truncMk K a d (groupOpPoly K a))) ^ j).comp
          (permAlgOp K a d c'))).map φ).rank := by
          rw [truncToMat_comp, truncToMat_pow, ← hHm_map, htoMat_mulLeft_map, htoMat_perm_map,
            truncToMat_comp, truncToMat_pow]
          congr 1
          change _ = φ.mapMatrix _
          simp only [map_mul, map_pow]; rfl
    _ = (truncToMat (((LinearMap.mulLeft K (truncMk K a d (groupOpPoly K a))) ^ j).comp
          (permAlgOp K a d c'))).rank := matrix_rank_map_fieldHom φ _
    _ = finrank K (LinearMap.range
          (((LinearMap.mulLeft K (truncMk K a d (groupOpPoly K a))) ^ j).comp
            (permAlgOp K a d c'))) := truncToMat_rank _

/-- **Lefschetz §3 Theorem (McNinch's theorem for every `K[S_a]`-idempotent / Schur functor)**
(`results/half-spin-oddp-lefschetz-note.md` §3, `55b3c39`):
for every prime `p`, field `K` of characteristic `p`, `d ≥ 1`, and any idempotent
`e = permAlgOp K a d c` (`e ∘ e = e`) in `K[S_a]` acting on `R_d = J_d^(⊗a)` (covering every
Schur functor `𝕊_μ(J_d)` for `a < p`), multiplication by `H_m` and multiplication by `H_a = e_1`
restricted to `LinearMap.range e` have the exact same full Jordan type. -/
theorem lefschetz_sec3_mcninch_schur (a d : ℕ) (c : Equiv.Perm (Fin a) → K)
    (hidem : permAlgOp K a d c ∘ₗ permAlgOp K a d c = permAlgOp K a d c) :
    have hHm_inv : ∀ x ∈ LinearMap.range (permAlgOp K a d c),
        truncMk K a d (groupOpPoly K a) * x ∈ LinearMap.range (permAlgOp K a d c) :=
      mulLeft_truncMk_mem_range_permAlgOp (groupOpPoly_isSymmetric K a) c
    have hHa_inv : ∀ x ∈ LinearMap.range (permAlgOp K a d c),
        truncMk K a d (MvPolynomial.esymm (Fin a) K 1) * x ∈
          LinearMap.range (permAlgOp K a d c) :=
      mulLeft_truncMk_mem_range_permAlgOp (MvPolynomial.esymm_isSymmetric (Fin a) K 1) c
    ∀ k : ℕ,
      blockCount (1 + (LinearMap.mulLeft K (truncMk K a d (groupOpPoly K a))).restrict hHm_inv) k =
      blockCount (1 + (LinearMap.mulLeft K (truncMk K a d
        (MvPolynomial.esymm (Fin a) K 1))).restrict hHa_inv) k := by
  classical
  dsimp only
  have hHm_inv : ∀ x ∈ LinearMap.range (permAlgOp K a d c),
      truncMk K a d (groupOpPoly K a) * x ∈ LinearMap.range (permAlgOp K a d c) :=
    mulLeft_truncMk_mem_range_permAlgOp (groupOpPoly_isSymmetric K a) c
  have hHa_inv : ∀ x ∈ LinearMap.range (permAlgOp K a d c),
      truncMk K a d (MvPolynomial.esymm (Fin a) K 1) * x ∈
        LinearMap.range (permAlgOp K a d c) :=
    mulLeft_truncMk_mem_range_permAlgOp (MvPolynomial.esymm_isSymmetric (Fin a) K 1) c
  let E : Module.End K (TruncPoly K a d) := permAlgOp K a d c
  let cComp : Equiv.Perm (Fin a) → K := fun σ ↦ (if σ = 1 then (1 : K) else 0) - c σ
  have hEcomp : permAlgOp K a d cComp = 1 - E := by
    apply LinearMap.ext; intro x
    simp only [permAlgOp, cComp, E, LinearMap.sum_apply, LinearMap.smul_apply,
      AlgEquiv.toLinearMap_apply, sub_smul, Finset.sum_sub_distrib, LinearMap.sub_apply,
      Module.End.one_apply]
    congr 1
    rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin a))]
    · simp only [↓reduceIte, one_smul]
      obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective x
      change truncMk K a d (MvPolynomial.rename (1 : Equiv.Perm (Fin a)) g) = truncMk K a d g
      simp
    · intro σ _ hne; simp [hne]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hsplit_rank : ∀ (f : MvPolynomial (Fin a) K) (hf : f.IsSymmetric) (j : ℕ),
      let H : Module.End K (TruncPoly K a d) := LinearMap.mulLeft K (truncMk K a d f)
      finrank K (LinearMap.range ((H.restrict (mulLeft_truncMk_mem_range_permAlgOp hf c)) ^ j)) =
        finrank K (LinearMap.range ((H ^ j).comp (permAlgOp K a d c))) ∧
      finrank K (LinearMap.range ((H ^ j).comp (permAlgOp K a d c))) +
        finrank K (LinearMap.range ((H ^ j).comp (permAlgOp K a d cComp))) =
        finrank K (LinearMap.range (H ^ j)) := by
    intro f hf j
    dsimp only
    let H : Module.End K (TruncPoly K a d) := LinearMap.mulLeft K (truncMk K a d f)
    have hHpow_sub : ∀ (x : LinearMap.range E),
        (((H.restrict (mulLeft_truncMk_mem_range_permAlgOp hf c)) ^ j) x).1 = (H ^ j) x.1 := by
      intro x
      induction j with
      | zero => rfl
      | succ n ih =>
        rw [pow_succ', Module.End.mul_apply, pow_succ', Module.End.mul_apply]
        change H (((H.restrict _) ^ n) x).1 = H ((H ^ n) x.1)
        rw [ih]
    have hrest_eq :
        finrank K (LinearMap.range ((H.restrict (mulLeft_truncMk_mem_range_permAlgOp hf c)) ^ j)) =
          finrank K (LinearMap.range ((H ^ j).comp (permAlgOp K a d c))) := by
      have hmap : Submodule.map (LinearMap.range E).subtype
          (LinearMap.range ((H.restrict (mulLeft_truncMk_mem_range_permAlgOp hf c)) ^ j)) =
          LinearMap.range ((H ^ j).comp (permAlgOp K a d c)) := by
        ext y
        constructor
        · rintro ⟨_, ⟨⟨_, ⟨z, rfl⟩⟩, rfl⟩, rfl⟩
          exact ⟨z, (hHpow_sub ⟨E z, ⟨z, rfl⟩⟩).symm⟩
        · rintro ⟨z, rfl⟩
          refine ⟨((H.restrict (mulLeft_truncMk_mem_range_permAlgOp hf c)) ^ j) ⟨E z, ⟨z, rfl⟩⟩,
            ⟨⟨E z, ⟨z, rfl⟩⟩, rfl⟩, hHpow_sub ⟨E z, ⟨z, rfl⟩⟩⟩
      rw [← hmap]
      exact (Submodule.equivMapOfInjective (LinearMap.range E).subtype Subtype.val_injective
        (LinearMap.range ((H.restrict (mulLeft_truncMk_mem_range_permAlgOp hf c)) ^ j))).finrank_eq
    refine ⟨hrest_eq, ?_⟩
    have hcomm_Hj : ∀ (n : ℕ) (x : TruncPoly K a d), (H ^ n) (E x) = E ((H ^ n) x) := by
      intro n
      induction n with
      | zero => intro x; rfl
      | succ n ih =>
        intro x
        simp only [pow_succ', Module.End.mul_apply, ih]
        exact mulLeft_truncMk_comm_permAlgOp hf c ((H ^ n) x)
    have hcompl : IsCompl (LinearMap.range E) (LinearMap.ker E) := by
      rw [isCompl_iff]
      constructor
      · rw [disjoint_iff, eq_bot_iff]
        rintro x ⟨⟨y, rfl⟩, hker⟩
        rw [SetLike.mem_coe, LinearMap.mem_ker] at hker
        rw [Submodule.mem_bot]
        have hid := LinearMap.congr_fun hidem y
        simpa [E, LinearMap.comp_apply, hker] using hid.symm
      · rw [codisjoint_iff, eq_top_iff]
        intro x _
        have hdecomp : x = E x + (x - E x) := by abel
        rw [hdecomp]
        refine Submodule.add_mem_sup ⟨x, rfl⟩ ?_
        rw [LinearMap.mem_ker, map_sub]
        have hid := LinearMap.congr_fun hidem x
        simp only [LinearMap.comp_apply] at hid
        rw [hid, sub_self]
    have hHker : ∀ x ∈ LinearMap.ker E, (H ^ j) x ∈ LinearMap.ker E := by
      intro x hx
      rw [LinearMap.mem_ker] at hx ⊢
      rw [← hcomm_Hj j, hx, map_zero]
    have hker_eq : LinearMap.range ((H ^ j).comp (permAlgOp K a d cComp)) =
        Submodule.map (LinearMap.ker E).subtype
          (LinearMap.range ((H ^ j).restrict hHker)) := by
      rw [hEcomp]
      ext y
      constructor
      · rintro ⟨z, rfl⟩
        have hmem : (1 - E) z ∈ LinearMap.ker E := by
          rw [LinearMap.mem_ker, LinearMap.sub_apply, Module.End.one_apply, map_sub]
          have hid := LinearMap.congr_fun hidem z
          simp only [LinearMap.comp_apply] at hid
          rw [hid, sub_self]
        exact ⟨((H ^ j).restrict hHker) ⟨(1 - E) z, hmem⟩, ⟨⟨(1 - E) z, hmem⟩, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨⟨z, hz⟩, rfl⟩, rfl⟩
        refine ⟨z, ?_⟩
        rw [LinearMap.mem_ker] at hz
        simp [LinearMap.comp_apply, hz]
    have hHrange : ∀ x ∈ LinearMap.range E, (H ^ j) x ∈ LinearMap.range E := by
      rintro _ ⟨z, rfl⟩
      exact ⟨(H ^ j) z, (hcomm_Hj j z).symm⟩
    have hrng_eq : LinearMap.range ((H ^ j).comp (permAlgOp K a d c)) =
        Submodule.map (LinearMap.range E).subtype
          (LinearMap.range ((H ^ j).restrict hHrange)) := by
      ext y
      constructor
      · rintro ⟨z, rfl⟩
        exact ⟨((H ^ j).restrict hHrange) ⟨E z, ⟨z, rfl⟩⟩, ⟨⟨E z, ⟨z, rfl⟩⟩, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨⟨_, ⟨z, rfl⟩⟩, rfl⟩, rfl⟩
        exact ⟨z, rfl⟩
    let eProd : (LinearMap.range E × LinearMap.ker E) ≃ₗ[K] TruncPoly K a d :=
      Submodule.prodEquivOfIsCompl (LinearMap.range E) (LinearMap.ker E) hcompl
    have heProd_conj : ∀ p : LinearMap.range E × LinearMap.ker E,
        eProd (LinearMap.prodMap ((H ^ j).restrict hHrange) ((H ^ j).restrict hHker) p) =
          (H ^ j) (eProd p) := fun p ↦ by
      change (H ^ j) p.1.1 + (H ^ j) p.2.1 = (H ^ j) (p.1.1 + p.2.1)
      rw [map_add]
    have htot : finrank K (LinearMap.range ((H ^ j).restrict hHrange)) +
        finrank K (LinearMap.range ((H ^ j).restrict hHker)) =
        finrank K (LinearMap.range (H ^ j)) := by
      have hrp : LinearMap.range (LinearMap.prodMap ((H ^ j).restrict hHrange)
          ((H ^ j).restrict hHker)) =
          (LinearMap.range ((H ^ j).restrict hHrange)).prod
            (LinearMap.range ((H ^ j).restrict hHker)) :=
        LinearMap.range_prodMap _ _
      have hmap_all : Submodule.map eProd.toLinearMap
          (LinearMap.range (LinearMap.prodMap ((H ^ j).restrict hHrange)
            ((H ^ j).restrict hHker))) =
          LinearMap.range (H ^ j) := by
        ext y
        constructor
        · rintro ⟨_, ⟨p, rfl⟩, rfl⟩
          exact ⟨eProd p, (heProd_conj p).symm⟩
        · rintro ⟨z, rfl⟩
          refine ⟨_, ⟨eProd.symm z, rfl⟩, ?_⟩
          rw [LinearEquiv.coe_coe, heProd_conj, eProd.apply_symm_apply]
      have hfin_map := (Submodule.equivMapOfInjective eProd.toLinearMap eProd.injective
        (LinearMap.range (LinearMap.prodMap ((H ^ j).restrict hHrange)
          ((H ^ j).restrict hHker)))).finrank_eq
      let eSub : ((LinearMap.range ((H ^ j).restrict hHrange)).prod
          (LinearMap.range ((H ^ j).restrict hHker))) ≃ₗ[K]
          (LinearMap.range ((H ^ j).restrict hHrange) ×
            LinearMap.range ((H ^ j).restrict hHker)) :=
        { toFun := fun x ↦ (⟨x.1.1, x.2.1⟩, ⟨x.1.2, x.2.2⟩)
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl
          invFun := fun p ↦ ⟨(p.1.1, p.2.1), p.1.2, p.2.2⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      rw [← hmap_all, ← hfin_map, hrp, eSub.finrank_eq, Module.finrank_prod]
    have hfr1 := (Submodule.equivMapOfInjective (LinearMap.range E).subtype Subtype.val_injective
      (LinearMap.range ((H ^ j).restrict hHrange))).finrank_eq
    have hfr2 := (Submodule.equivMapOfInjective (LinearMap.ker E).subtype Subtype.val_injective
      (LinearMap.range ((H ^ j).restrict hHker))).finrank_eq
    rw [hrng_eq, hker_eq, ← hfr1, ← hfr2, htot]
  have htotal_eq : ∀ j : ℕ,
      finrank K (LinearMap.range
          ((LinearMap.mulLeft K (truncMk K a d (groupOpPoly K a))) ^ j)) =
      finrank K (LinearMap.range
          ((LinearMap.mulLeft K (truncMk K a d (MvPolynomial.esymm (Fin a) K 1))) ^ j)) := by
    let Utele : Fin a → MvPolynomial (Fin a) K := fun r ↦
      ∏ j ∈ Finset.univ.filter (· < r), (1 + MvPolynomial.X j)
    have hUtele0 : ∀ r : Fin a, (Utele r).coeff 0 ≠ 0 := fun r ↦ by
      have hcc : MvPolynomial.constantCoeff (Utele r) = 1 := by
        simp [Utele, map_prod, map_add]
      rw [MvPolynomial.constantCoeff_eq] at hcc
      rw [hcc]; exact one_ne_zero
    let Φtele : TruncPoly K a d ≃ₐ[K] TruncPoly K a d := truncSubstEquiv (d := d) Utele hUtele0
    have hΦ_e1 : Φtele (truncMk K a d (MvPolynomial.esymm (Fin a) K 1)) =
        truncMk K a d (groupOpPoly K a) := by
      rw [truncSubstEquiv_truncMk]
      congr 1
      have he1 : MvPolynomial.esymm (Fin a) K 1 = ∑ r : Fin a, MvPolynomial.X r := by
        rw [MvPolynomial.esymm, Finset.powersetCard_one, Finset.sum_map]
        simp
      rw [he1, map_sum]
      simp only [MvPolynomial.aeval_X]
      exact telescoping_prod_sub_one a (fun r : Fin a ↦ (MvPolynomial.X r : MvPolynomial (Fin a) K))
    intro j
    have hpow_mul : ∀ (u y : TruncPoly K a d),
        ((LinearMap.mulLeft K u) ^ j) y = u ^ j * y := by
      intro u y
      induction j with
      | zero => simp
      | succ n ih =>
        rw [pow_succ', Module.End.mul_apply, ih, LinearMap.mulLeft_apply, pow_succ', mul_assoc]
    have hmap : Submodule.map Φtele.toLinearMap
        (LinearMap.range
          ((LinearMap.mulLeft K (truncMk K a d (MvPolynomial.esymm (Fin a) K 1))) ^ j)) =
        LinearMap.range
          ((LinearMap.mulLeft K (truncMk K a d (groupOpPoly K a))) ^ j) := by
      ext y
      constructor
      · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
        refine ⟨Φtele x, ?_⟩
        rw [AlgEquiv.toLinearMap_apply, hpow_mul, hpow_mul, map_mul, map_pow, hΦ_e1]
      · rintro ⟨x, rfl⟩
        refine ⟨_, ⟨Φtele.symm x, rfl⟩, ?_⟩
        rw [AlgEquiv.toLinearMap_apply, hpow_mul, hpow_mul, map_mul, map_pow, hΦ_e1,
          Φtele.apply_symm_apply]
    rw [← hmap]
    exact (Submodule.equivMapOfInjective Φtele.toLinearMap Φtele.injective _).finrank_eq.symm
  have hrank : ∀ j : ℕ,
      rankSeq (1 + (LinearMap.mulLeft K (truncMk K a d (groupOpPoly K a))).restrict hHm_inv) j =
      rankSeq (1 + (LinearMap.mulLeft K (truncMk K a d
        (MvPolynomial.esymm (Fin a) K 1))).restrict hHa_inv) j := fun j ↦ by
    rw [rankSeq, rankSeq, add_sub_cancel_left, add_sub_cancel_left]
    obtain ⟨hm1, hmsum⟩ := hsplit_rank (groupOpPoly K a) (groupOpPoly_isSymmetric K a) j
    obtain ⟨ha1, hasum⟩ :=
      hsplit_rank (MvPolynomial.esymm (Fin a) K 1) (MvPolynomial.esymm_isSymmetric (Fin a) K 1) j
    have hle1 := finrank_range_e1_pow_comp_permAlgOp_le a d c j
    have hle2 := finrank_range_e1_pow_comp_permAlgOp_le a d cComp j
    have htot := htotal_eq j
    change finrank K (LinearMap.range
        (((LinearMap.mulLeft K (truncMk K a d (groupOpPoly K a))).restrict hHm_inv) ^ j)) =
      finrank K (LinearMap.range
        (((LinearMap.mulLeft K (truncMk K a d (MvPolynomial.esymm (Fin a) K 1))).restrict
          hHa_inv) ^ j))
    rw [hm1, ha1]
    omega
  intro k
  simp only [blockCount, hrank]

/-- Helper: `derivationExt 0 N = 0`. -/
private lemma derivationExt_zero_eq_zero {V : Type*} [AddCommGroup V] [Module K V]
    (N : Module.End K V) : derivationExt 0 N = 0 := by
  rw [← LinearMap.ker_eq_top, ← top_le_iff, ← exteriorPower.ιMulti_span (R := K) (n := 0) (M := V)]
  rw [Submodule.span_le]
  rintro _ ⟨v, rfl⟩
  rw [SetLike.mem_coe, LinearMap.mem_ker, derivationExt_ιMulti, Finset.univ_eq_empty,
    Finset.sum_empty]

/-- Helper: `derivationExt r N` is nilpotent whenever `N` is nilpotent. -/
private lemma isNilpotent_derivationExt {V : Type*} [AddCommGroup V] [Module K V]
    (r : ℕ) {N : Module.End K V} (hN : IsNilpotent N) :
    IsNilpotent (derivationExt r N) := by
  rcases hN with ⟨m, hm⟩
  by_cases hr : r = 0
  · subst hr
    refine ⟨1, ?_⟩
    rw [pow_one, derivationExt_zero_eq_zero]
  · refine ⟨r * m + 1, ?_⟩
    let T (k : ℕ) : Set (⋀[K]^r V) :=
      { y | ∃ (w : Fin r → V) (α : Fin r → ℕ),
        (∑ i : Fin r, α i) = k ∧ y = exteriorPower.ιMulti K r (fun i ↦ (N ^ α i) (w i)) }
    have hstep : ∀ k : ℕ,
        Submodule.map (derivationExt r N) (Submodule.span K (T k)) ≤ Submodule.span K (T (k + 1)) :=
      fun k ↦ by
        rw [Submodule.map_span_le]
        rintro _ ⟨w, α, hsum, rfl⟩
        rw [derivationExt_ιMulti]
        refine Submodule.sum_mem _ fun j _ ↦ Submodule.subset_span ?_
        refine ⟨w, Function.update α j (α j + 1), ?_, ?_⟩
        · have hupd : (∑ i : Fin r, Function.update α j (α j + 1) i) = (∑ i : Fin r, α i) + 1 := by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j),
              ← Finset.add_sum_erase (s := Finset.univ) (f := α) (Finset.mem_univ j),
              Function.update_self]
            have hrest : ∑ i ∈ Finset.univ.erase j, Function.update α j (α j + 1) i =
                ∑ i ∈ Finset.univ.erase j, α i :=
              Finset.sum_congr rfl fun i hi ↦ Function.update_of_ne (Finset.ne_of_mem_erase hi) _ _
            rw [hrest]; omega
          rw [hupd, hsum]
        · congr 1
          funext i
          by_cases hij : i = j
          · subst hij
            simp only [Function.update_self, pow_succ', Module.End.mul_apply]
          · simp [Function.update_of_ne hij]
    have hpow : ∀ (k : ℕ) (v : Fin r → V),
        ((derivationExt r N) ^ k) (exteriorPower.ιMulti K r v) ∈ Submodule.span K (T k) := by
      intro k
      induction k with
      | zero =>
        intro v
        refine Submodule.subset_span ⟨v, fun _ ↦ 0, by simp, ?_⟩
        simp
      | succ k ih =>
        intro v
        rw [pow_succ', Module.End.mul_apply]
        exact hstep k (Submodule.mem_map_of_mem (ih v))
    have hTzero : T (r * m + 1) ⊆ {(0 : ⋀[K]^r V)} := by
      rintro _ ⟨w, α, hsum, rfl⟩
      rw [Set.mem_singleton_iff]
      have hex : ∃ i : Fin r, m ≤ α i := by
        by_contra hall
        push Not at hall
        have hle : ∑ i : Fin r, (α i + 1) ≤ ∑ _i : Fin r, m :=
          Finset.sum_le_sum fun i _ ↦ hall i
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          smul_eq_mul, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          smul_eq_mul, hsum] at hle
        omega
      obtain ⟨i, hi⟩ := hex
      have hzero : (N ^ α i) (w i) = 0 := by
        have hsplit : α i = (α i - m) + m := (Nat.sub_add_cancel hi).symm
        rw [hsplit, pow_add, hm, mul_zero, LinearMap.zero_apply]
      exact (exteriorPower.ιMulti K r).map_coord_zero i hzero
    apply exteriorPower.linearMap_ext
    apply AlternatingMap.ext
    intro v
    have hmem := hpow (r * m + 1) v
    have hspan_le : Submodule.span K (T (r * m + 1)) ≤ ⊥ := by
      rw [Submodule.span_le]
      intro y hy
      exact hTzero hy
    exact (Submodule.mem_bot K).mp (hspan_le hmem)

/-- Helper: `1 + derivationExt r (f - 1)` is unipotent whenever `f` is unipotent. -/
private lemma isUnipotent_one_add_derivationExt {V : Type*} [AddCommGroup V] [Module K V]
    (r : ℕ) {f : Module.End K V} (hf : IsUnipotent f) :
    IsUnipotent (1 + derivationExt r (f - 1)) := by
  simpa [IsUnipotent] using isNilpotent_derivationExt r hf

/-- Helper: `derivationExt` commutes with `LinearEquiv.ofEq` across equal exterior degrees. -/
private lemma derivationExt_ofEq {V : Type*} [AddCommGroup V] [Module K V]
    {a b : ℕ} (h : a = b) (N : Module.End K V) (x : ⋀[K]^a V) :
    derivationExt b N (LinearEquiv.ofEq _ _ (congrArg (fun d ↦ ⋀[K]^d V) h) x) =
      LinearEquiv.ofEq _ _ (congrArg (fun d ↦ ⋀[K]^d V) h) (derivationExt a N x) := by
  subst h; rfl

/-- Helper: `derivationExt r` respects conjugation by a linear equivalence. -/
private lemma blockCount_one_add_derivationExt_congr {M₁ M₂ : Type*}
    [AddCommGroup M₁] [Module K M₁] [FiniteDimensional K M₁]
    [AddCommGroup M₂] [Module K M₂] [FiniteDimensional K M₂]
    (r : ℕ) {N₁ : Module.End K M₁} {N₂ : Module.End K M₂}
    (e : M₁ ≃ₗ[K] M₂) (he : ∀ x, e (N₁ x) = N₂ (e x)) (c : ℕ) :
    blockCount (1 + derivationExt r N₁) c = blockCount (1 + derivationExt r N₂) c := by
  refine OddPBarrier.blockCount_conj' _ _ (extMapLinearEquiv r e) (fun z ↦ ?_) c
  have hder : (extMapLinearEquiv r e).toLinearMap.comp (derivationExt r N₁) =
      (derivationExt r N₂).comp (extMapLinearEquiv r e).toLinearMap := by
    apply exteriorPower.linearMap_ext
    apply AlternatingMap.ext
    intro v
    change extMapLinearEquiv r e (derivationExt r N₁ (exteriorPower.ιMulti K r v)) =
      derivationExt r N₂ (extMapLinearEquiv r e (exteriorPower.ιMulti K r v))
    have hmap : ∀ u : Fin r → M₁,
        extMapLinearEquiv r e (exteriorPower.ιMulti K r u) =
          exteriorPower.ιMulti K r (e ∘ u) := fun u ↦ by
      change exteriorPower.map r e.toLinearMap (exteriorPower.ιMulti K r u) = _
      exact exteriorPower.map_apply_ιMulti e.toLinearMap u
    rw [derivationExt_ιMulti, map_sum, hmap, derivationExt_ιMulti]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hmap]
    congr 1
    funext j
    by_cases hji : j = i
    · subst hji; simp [he]
    · simp [Function.update_of_ne hji]
  have hder_z := LinearMap.congr_fun hder z
  change extMapLinearEquiv r e (z + derivationExt r N₁ z) =
    extMapLinearEquiv r e z + derivationExt r N₂ (extMapLinearEquiv r e z)
  rw [map_add]
  exact congrArg (extMapLinearEquiv r e z + ·) hder_z

/-- Helper: single-Jordan-block tensor group-vs-Lie isomorphism on `M₁ ⊗ (Fin n → K)`. -/
private lemma blockCount_tensor_group_eq_lie_jordanBlock {M₁ : Type*}
    [AddCommGroup M₁] [Module K M₁] [FiniteDimensional K M₁]
    {f₁ : Module.End K M₁} (hf₁ : IsUnipotent f₁) (n c : ℕ) :
    blockCount (TensorProduct.map f₁ (jordanBlock K n)) c =
      blockCount (1 + (LinearMap.rTensor (Fin n → K) (f₁ - 1) +
        LinearMap.lTensor M₁ (shift K n))) c := by
  obtain ⟨m, hm⟩ := hf₁
  let N₁ : Module.End K M₁ := f₁ - 1
  have hf₁_eq : f₁ = 1 + N₁ := by simp [N₁]
  let f₁_inv : Module.End K M₁ := ∑ k ∈ Finset.range m, (-N₁) ^ k
  have hmul_inv : f₁ * f₁_inv = 1 := by
    have hgeom := geom_sum_mul_neg (-N₁) m
    have h1 : 1 - (-N₁) = f₁ := by rw [sub_neg_eq_add, hf₁_eq]
    have hpow0 : (-N₁) ^ m = 0 := by rw [neg_pow, hm, mul_zero]
    have hcomm : Commute (∑ k ∈ Finset.range m, (-N₁) ^ k) (1 - (-N₁)) := by
      rw [h1, hf₁_eq]
      refine Commute.sum_left _ _ _ fun k _ ↦ ?_
      exact (Commute.one_right _).add_right ((Commute.neg_left (Commute.refl N₁)).pow_left k)
    calc f₁ * f₁_inv
        = (1 - (-N₁)) * ∑ k ∈ Finset.range m, (-N₁) ^ k := by rw [h1]
      _ = (∑ k ∈ Finset.range m, (-N₁) ^ k) * (1 - (-N₁)) := hcomm.symm
      _ = 1 - (-N₁) ^ m := hgeom
      _ = 1 := by rw [hpow0, sub_zero]
  have hinv_mul : f₁_inv * f₁ = 1 := by
    have hgeom := geom_sum_mul_neg (-N₁) m
    have h1 : 1 - (-N₁) = f₁ := by rw [sub_neg_eq_add, hf₁_eq]
    have hpow0 : (-N₁) ^ m = 0 := by rw [neg_pow, hm, mul_zero]
    calc f₁_inv * f₁
        = (∑ k ∈ Finset.range m, (-N₁) ^ k) * (1 - (-N₁)) := by rw [h1]
      _ = 1 - (-N₁) ^ m := hgeom
      _ = 1 := by rw [hpow0, sub_zero]
  have hcomm_inv : Commute f₁ f₁_inv := by rw [Commute, SemiconjBy, hmul_inv, hinv_mul]
  let ePi : (M₁ ⊗[K] (Fin n → K)) ≃ₗ[K] (Fin n → M₁) :=
    TensorProduct.piScalarRight K K M₁ (Fin n)
  let φ : (Fin n → M₁) ≃ₗ[K] (Fin n → M₁) :=
    LinearEquiv.ofLinearMap
      { toFun := fun w j ↦ (f₁ ^ (n - 1 - j.1)) (w j)
        map_add' := fun u w ↦ by funext j; simp
        map_smul' := fun r w ↦ by funext j; simp }
      { toFun := fun w j ↦ (f₁_inv ^ (n - 1 - j.1)) (w j)
        map_add' := fun u w ↦ by funext j; simp
        map_smul' := fun r w ↦ by funext j; simp }
      (by
        apply LinearMap.ext; intro w; funext j
        change ((f₁ ^ (n - 1 - j.1)) * (f₁_inv ^ (n - 1 - j.1))) (w j) = w j
        rw [← hcomm_inv.mul_pow, hmul_inv, one_pow]; rfl)
      (by
        apply LinearMap.ext; intro w; funext j
        change ((f₁_inv ^ (n - 1 - j.1)) * (f₁ ^ (n - 1 - j.1))) (w j) = w j
        rw [← hcomm_inv.symm.mul_pow, hinv_mul, one_pow]; rfl)
  let e : (M₁ ⊗[K] (Fin n → K)) ≃ₗ[K] (M₁ ⊗[K] (Fin n → K)) :=
    (ePi.trans φ).trans ePi.symm
  let Lop : Module.End K (M₁ ⊗[K] (Fin n → K)) :=
    1 + (LinearMap.rTensor (Fin n → K) (f₁ - 1) + LinearMap.lTensor M₁ (shift K n))
  refine (OddPBarrier.blockCount_conj' Lop (TensorProduct.map f₁ (jordanBlock K n)) e
    (fun z ↦ ?_) c).symm
  apply ePi.injective
  have he_pi : ∀ t, ePi (e t) = φ (ePi t) := fun t ↦ by simp [e]
  rw [he_pi]
  induction z using TensorProduct.inductionOn with
  | tmul x v =>
    funext j
    have he_G : ∀ (y : M₁) (u : Fin n → K),
        ePi (TensorProduct.map f₁ (jordanBlock K n) (y ⊗ₜ u)) j =
          u j • f₁ y + (if h : j.1 + 1 < n then u ⟨j.1 + 1, h⟩ • f₁ y else 0) := fun y u ↦ by
      simp only [TensorProduct.map_tmul, ePi, TensorProduct.piScalarRight_apply,
        TensorProduct.piScalarRightHom_tmul, jordanBlock, LinearMap.add_apply,
        Module.End.one_apply, shift, LinearMap.pi_apply, Pi.add_apply]
      split_ifs with h
      · rw [add_smul]; rfl
      · simp
    have he_L : ePi (Lop (x ⊗ₜ v)) j =
        v j • f₁ x + (if h : j.1 + 1 < n then v ⟨j.1 + 1, h⟩ • x else 0) := by
      simp only [Lop, LinearMap.add_apply, Module.End.one_apply, LinearMap.rTensor_tmul,
        LinearMap.lTensor_tmul, map_add, ePi, TensorProduct.piScalarRight_apply,
        TensorProduct.piScalarRightHom_tmul, Pi.add_apply, LinearMap.sub_apply, shift,
        LinearMap.pi_apply]
      rw [smul_sub]
      split_ifs with h
      · change v j • x + (v j • f₁ x - v j • x + v ⟨j.1 + 1, h⟩ • x) = _
        abel
      · simp
    have hG_e : ePi (TensorProduct.map f₁ (jordanBlock K n) (e (x ⊗ₜ v))) j =
        f₁ (φ (ePi (x ⊗ₜ v)) j) +
          (if h : j.1 + 1 < n then f₁ (φ (ePi (x ⊗ₜ v)) ⟨j.1 + 1, h⟩) else 0) := by
      have hG_w : ∀ t : M₁ ⊗[K] (Fin n → K),
          ePi (TensorProduct.map f₁ (jordanBlock K n) t) j =
            f₁ (ePi t j) + (if h : j.1 + 1 < n then f₁ (ePi t ⟨j.1 + 1, h⟩) else 0) := by
        intro t
        induction t using TensorProduct.inductionOn with
        | tmul y u =>
          rw [he_G]
          simp only [ePi, TensorProduct.piScalarRight_apply, TensorProduct.piScalarRightHom_tmul,
            map_smul]
        | add t₁ t₂ h1 h2 =>
          rw [map_add, map_add, Pi.add_apply, h1, h2, map_add, Pi.add_apply, map_add]
          split_ifs with h <;> (simp only [Pi.add_apply, map_add, add_zero]; try abel)
      rw [hG_w (e (x ⊗ₜ v)), he_pi]
    rw [hG_e]
    change (f₁ ^ (n - 1 - j.1)) (ePi (Lop (x ⊗ₜ v)) j) = _
    rw [he_L, map_add, map_smul]
    have hφ_xv : ∀ k : Fin n, φ (ePi (x ⊗ₜ v)) k = v k • (f₁ ^ (n - 1 - k.1)) x := fun k ↦ by
      change (f₁ ^ (n - 1 - k.1)) (v k • x) = _
      rw [map_smul]
    rw [hφ_xv j, map_smul]
    congr 1
    · change v j • ((f₁ ^ (n - 1 - j.1)) * f₁) x = v j • (f₁ * (f₁ ^ (n - 1 - j.1))) x
      rw [Commute.pow_left (Commute.refl f₁)]
    · split_ifs with h
      · rw [hφ_xv ⟨j.1 + 1, h⟩, map_smul, map_smul]
        congr 1
        have hexp : n - 1 - j.1 = (n - 1 - (j.1 + 1)) + 1 := by omega
        rw [hexp, pow_succ', Module.End.mul_apply]
      · simp
  | add u w hu hw =>
    simp only [map_add, hu, hw]

/-- Helper: on `M₁ ⊗ M₂`, for any two unipotent operators `f₁, f₂`, the tensor group action
`f₁ ⊗ f₂` has the exact same full Jordan type as the Lie action
`1 + ((f₁ - 1) ⊗ 1 + 1 ⊗ (f₂ - 1))`. -/
private lemma blockCount_tensor_group_eq_lie {M₁ M₂ : Type*}
    [AddCommGroup M₁] [Module K M₁] [FiniteDimensional K M₁]
    [AddCommGroup M₂] [Module K M₂] [FiniteDimensional K M₂]
    {f₁ : Module.End K M₁} {f₂ : Module.End K M₂}
    (hf₁ : IsUnipotent f₁) (hf₂ : IsUnipotent f₂) (c : ℕ) :
    blockCount (TensorProduct.map f₁ f₂) c =
      blockCount (1 + (LinearMap.rTensor M₂ (f₁ - 1) + LinearMap.lTensor M₁ (f₂ - 1))) c := by
  obtain ⟨k, d, e₂, _, he₂, _⟩ := exists_piMap_jordanBlock hf₂
  let eAll : (M₁ ⊗[K] M₂) ≃ₗ[K] (∀ i : Fin k, M₁ ⊗[K] (Fin (d i) → K)) :=
    (TensorProduct.congr (LinearEquiv.refl K M₁) e₂).trans
      (TensorProduct.piRight K K M₁ (fun i : Fin k ↦ Fin (d i) → K))
  have hG : blockCount (TensorProduct.map f₁ f₂) c =
      ∑ i : Fin k, blockCount (TensorProduct.map f₁ (jordanBlock K (d i))) c := by
    rw [← blockCount_piMap]
    refine OddPBarrier.blockCount_conj' _ _ eAll (fun z ↦ ?_) c
    induction z using TensorProduct.inductionOn with
    | tmul x y =>
      funext i
      simp only [eAll, LinearEquiv.trans_apply, TensorProduct.congr_tmul, LinearEquiv.refl_apply,
        TensorProduct.map_tmul, TensorProduct.piRight_apply, TensorProduct.piRightHom_tmul, he₂ y]
      rfl
    | add u w hu hw => simp only [map_add, hu, hw]
  have hL : blockCount (1 + (LinearMap.rTensor M₂ (f₁ - 1) + LinearMap.lTensor M₁ (f₂ - 1))) c =
      ∑ i : Fin k, blockCount (1 + (LinearMap.rTensor (Fin (d i) → K) (f₁ - 1) +
        LinearMap.lTensor M₁ (shift K (d i)))) c := by
    rw [← blockCount_piMap]
    refine OddPBarrier.blockCount_conj' _ _ eAll (fun z ↦ ?_) c
    have he₂_sub : ∀ y : M₂, ∀ i : Fin k, e₂ ((f₂ - 1) y) i = shift K (d i) (e₂ y i) := by
      intro y i
      have h1 : e₂ (f₂ y) i = jordanBlock K (d i) (e₂ y i) := congrFun (he₂ y) i
      simp only [LinearMap.sub_apply, Module.End.one_apply, map_sub, Pi.sub_apply]
      rw [h1, jordanBlock, LinearMap.add_apply, Module.End.one_apply, add_sub_cancel_left]
    induction z using TensorProduct.inductionOn with
    | tmul x y =>
      funext i
      simp only [eAll, LinearEquiv.trans_apply, LinearMap.add_apply, Module.End.one_apply,
        LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, map_add, TensorProduct.congr_tmul,
        LinearEquiv.refl_apply, TensorProduct.piRight_apply, TensorProduct.piRightHom_tmul,
        Pi.add_apply, he₂_sub y i]
      rfl
    | add u w hu hw => simp only [map_add, hu, hw]
  rw [hG, hL]
  exact Finset.sum_congr rfl fun i _ ↦ blockCount_tensor_group_eq_lie_jordanBlock hf₁ (d i) c

/-- Helper: `extProdSummand` intertwines `derivationExt r (prodMap N₁ N₂)` with
`derivationExt i N₁ ⊗ 1 + 1 ⊗ derivationExt (r - i) N₂`. -/
private lemma extProdSummand_derivationExt_naturality {M₁ M₂ : Type*}
    [AddCommGroup M₁] [Module K M₁] [AddCommGroup M₂] [Module K M₂]
    (r : ℕ) (i : Fin (r + 1)) (N₁ : Module.End K M₁) (N₂ : Module.End K M₂) :
    (derivationExt r (LinearMap.prodMap N₁ N₂)).comp (extProdSummand K M₁ M₂ r i) =
      (extProdSummand K M₁ M₂ r i).comp
        (LinearMap.rTensor (⋀[K]^(r - i.1) M₂) (derivationExt i.1 N₁) +
         LinearMap.lTensor (⋀[K]^i.1 M₁) (derivationExt (r - i.1) N₂)) := by
  apply TensorProduct.ext'
  intro x y
  have hi : i.1 + (r - i.1) = r := by have := i.2; omega
  have h1 : ∀ u : Fin i.1 → M₁, ∀ v : Fin (r - i.1) → M₂,
      derivationExt r (LinearMap.prodMap N₁ N₂)
        (extProdSummand K M₁ M₂ r i
          (exteriorPower.ιMulti K i.1 u ⊗ₜ exteriorPower.ιMulti K (r - i.1) v)) =
      extProdSummand K M₁ M₂ r i
        (derivationExt i.1 N₁ (exteriorPower.ιMulti K i.1 u) ⊗ₜ exteriorPower.ιMulti K (r - i.1) v +
         exteriorPower.ιMulti K i.1 u ⊗ₜ derivationExt (r - i.1) N₂
           (exteriorPower.ιMulti K (r - i.1) v)) := by
    intro u v
    rw [extProdSummand_tmul_ιMulti, derivationExt_ofEq hi, derivationExt_ιMulti,
      Fin.sum_univ_add, map_add, map_sum, map_sum]
    rw [derivationExt_ιMulti, derivationExt_ιMulti, TensorProduct.sum_tmul, TensorProduct.tmul_sum,
      map_add, map_sum, map_sum]
    congr 1
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [extProdSummand_tmul_ιMulti]
      congr 2
      funext k
      refine Fin.addCases ?_ ?_ k
      · intro l
        by_cases hlj : l = j
        · subst hlj
          simp [Fin.append_left, Function.update_self]
        · have hne : Fin.castAdd (r - i.1) l ≠ Fin.castAdd (r - i.1) j := fun h ↦
            hlj (Fin.ext (by simpa using congrArg Fin.val h))
          simp [Fin.append_left, Function.update_of_ne hne, Function.update_of_ne hlj]
      · intro l
        have hne : Fin.natAdd i.1 l ≠ Fin.castAdd (r - i.1) j := fun h ↦ by
          have := congrArg Fin.val h; simp at this; omega
        simp [Fin.append_right, Function.update_of_ne hne]
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [extProdSummand_tmul_ιMulti]
      congr 2
      funext k
      refine Fin.addCases ?_ ?_ k
      · intro l
        have hne : Fin.castAdd (r - i.1) l ≠ Fin.natAdd i.1 j := fun h ↦ by
          have := congrArg Fin.val h; simp at this; omega
        simp [Fin.append_left, Function.update_of_ne hne]
      · intro l
        by_cases hlj : l = j
        · subst hlj
          simp [Fin.append_right, Function.update_self]
        · have hne : Fin.natAdd i.1 l ≠ Fin.natAdd i.1 j := fun h ↦
            hlj (Fin.ext (by simpa using congrArg Fin.val h))
          simp [Fin.append_right, Function.update_of_ne hne, Function.update_of_ne hlj]
  let L₁ : (⋀[K]^i.1 M₁) →ₗ[K] (⋀[K]^(r - i.1) M₂) →ₗ[K] (⋀[K]^r (M₁ × M₂)) :=
    LinearMap.mk₂ K
      (fun a b ↦ derivationExt r (LinearMap.prodMap N₁ N₂) (extProdSummand K M₁ M₂ r i (a ⊗ₜ b)))
      (fun a₁ a₂ b ↦ by rw [TensorProduct.add_tmul, map_add, map_add])
      (fun c a b ↦ by rw [← TensorProduct.smul_tmul', map_smul, map_smul])
      (fun a b₁ b₂ ↦ by rw [TensorProduct.tmul_add, map_add, map_add])
      (fun c a b ↦ by rw [TensorProduct.tmul_smul, map_smul, map_smul])
  let L₂ : (⋀[K]^i.1 M₁) →ₗ[K] (⋀[K]^(r - i.1) M₂) →ₗ[K] (⋀[K]^r (M₁ × M₂)) :=
    LinearMap.mk₂ K
      (fun a b ↦ extProdSummand K M₁ M₂ r i
        (derivationExt i.1 N₁ a ⊗ₜ b + a ⊗ₜ derivationExt (r - i.1) N₂ b))
      (fun a₁ a₂ b ↦ by
        rw [map_add (derivationExt i.1 N₁), TensorProduct.add_tmul, TensorProduct.add_tmul,
          map_add, map_add, map_add, map_add, map_add]
        abel)
      (fun c a b ↦ by
        rw [map_smul (derivationExt i.1 N₁), ← TensorProduct.smul_tmul',
          ← TensorProduct.smul_tmul', ← smul_add, map_smul])
      (fun a b₁ b₂ ↦ by
        rw [map_add (derivationExt (r - i.1) N₂), TensorProduct.tmul_add, TensorProduct.tmul_add,
          map_add, map_add, map_add, map_add, map_add]
        abel)
      (fun c a b ↦ by
        rw [map_smul (derivationExt (r - i.1) N₂), TensorProduct.tmul_smul,
          TensorProduct.tmul_smul, ← smul_add, map_smul])
  have heq : L₁ = L₂ := by
    apply exteriorPower.linearMap_ext
    apply AlternatingMap.ext
    intro u
    apply exteriorPower.linearMap_ext
    apply AlternatingMap.ext
    intro v
    exact h1 u v
  exact LinearMap.congr_fun (LinearMap.congr_fun heq x) y

/-- Helper: `extProdEquiv` intertwines `derivationExt r (prodMap N₁ N₂)` with
`piMap (fun i ↦ derivationExt i N₁ ⊗ 1 + 1 ⊗ derivationExt (r - i) N₂)`. -/
private lemma extProdEquiv_derivationExt_naturality {M₁ M₂ : Type*}
    [AddCommGroup M₁] [Module K M₁] [FiniteDimensional K M₁]
    [AddCommGroup M₂] [Module K M₂] [FiniteDimensional K M₂]
    (r : ℕ) (N₁ : Module.End K M₁) (N₂ : Module.End K M₂) :
    ∀ x, extProdEquiv K M₁ M₂ r
      (LinearMap.piMap (fun i : Fin (r + 1) ↦
        LinearMap.rTensor (⋀[K]^(r - i.1) M₂) (derivationExt i.1 N₁) +
        LinearMap.lTensor (⋀[K]^i.1 M₁) (derivationExt (r - i.1) N₂)) x) =
      derivationExt r (LinearMap.prodMap N₁ N₂) (extProdEquiv K M₁ M₂ r x) := by
  intro x
  change extProdTo K M₁ M₂ r _ =
    derivationExt r (LinearMap.prodMap N₁ N₂) (extProdTo K M₁ M₂ r x)
  simp only [extProdTo, LinearMap.coe_sum, Finset.sum_apply, LinearMap.comp_apply,
    LinearMap.proj_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact (LinearMap.congr_fun (extProdSummand_derivationExt_naturality r i N₁ N₂) (x i)).symm

/-- Helper: `blockCount` of `1 + derivationExt r (prodMap N₁ N₂)` splits across `Fin (r + 1)`. -/
private lemma blockCount_one_add_derivationExt_prodMap {M₁ M₂ : Type*}
    [AddCommGroup M₁] [Module K M₁] [FiniteDimensional K M₁]
    [AddCommGroup M₂] [Module K M₂] [FiniteDimensional K M₂]
    (r : ℕ) (N₁ : Module.End K M₁) (N₂ : Module.End K M₂) (c : ℕ) :
    blockCount (1 + derivationExt r (LinearMap.prodMap N₁ N₂)) c =
      ∑ i : Fin (r + 1), blockCount (1 +
        (LinearMap.rTensor (⋀[K]^(r - i.1) M₂) (derivationExt i.1 N₁) +
         LinearMap.lTensor (⋀[K]^i.1 M₁) (derivationExt (r - i.1) N₂))) c := by
  have hconj := OddPBarrier.blockCount_conj'
    (1 + LinearMap.piMap (fun i : Fin (r + 1) ↦
      LinearMap.rTensor (⋀[K]^(r - i.1) M₂) (derivationExt i.1 N₁) +
      LinearMap.lTensor (⋀[K]^i.1 M₁) (derivationExt (r - i.1) N₂)))
    (1 + derivationExt r (LinearMap.prodMap N₁ N₂))
    (extProdEquiv K M₁ M₂ r) (fun x ↦ by
      rw [LinearMap.add_apply, LinearMap.add_apply, Module.End.one_apply, Module.End.one_apply,
        map_add, extProdEquiv_derivationExt_naturality r N₁ N₂ x]) c
  rw [← hconj]
  have hpi : (1 + LinearMap.piMap (fun i : Fin (r + 1) ↦
      LinearMap.rTensor (⋀[K]^(r - i.1) M₂) (derivationExt i.1 N₁) +
      LinearMap.lTensor (⋀[K]^i.1 M₁) (derivationExt (r - i.1) N₂))) =
      LinearMap.piMap (fun i : Fin (r + 1) ↦ 1 +
        (LinearMap.rTensor (⋀[K]^(r - i.1) M₂) (derivationExt i.1 N₁) +
         LinearMap.lTensor (⋀[K]^i.1 M₁) (derivationExt (r - i.1) N₂))) := by
    apply LinearMap.ext; intro x; funext i; rfl
  rw [hpi, blockCount_piMap]

/-- Helper: `LinearMap.piMap (fun i ↦ jordanBlock K (d i))` is unipotent. -/
private lemma isUnipotent_piMap_jordanBlock {k : ℕ} (d : Fin k → ℕ) :
    IsUnipotent (LinearMap.piMap fun i : Fin k ↦ jordanBlock K (d i)) := by
  let N : Module.End K (∀ i : Fin k, Fin (d i) → K) :=
    LinearMap.piMap fun i : Fin k ↦ shift K (d i)
  have hsub : (LinearMap.piMap fun i : Fin k ↦ jordanBlock K (d i)) - 1 = N := by
    apply LinearMap.ext; intro x; funext i
    change jordanBlock K (d i) (x i) - x i = shift K (d i) (x i)
    simp [jordanBlock]
  have hpi_pow : ∀ m : ℕ, N ^ m = LinearMap.piMap fun j : Fin k ↦ shift K (d j) ^ m := by
    intro m
    induction m with
    | zero => apply LinearMap.ext; intro x; funext j; rfl
    | succ m ihm =>
      apply LinearMap.ext; intro x; funext j
      rw [pow_succ', Module.End.mul_apply, ihm]
      change shift K (d j) ((shift K (d j) ^ m) (x j)) = _
      rw [← Module.End.mul_apply, ← pow_succ']
      rfl
  let Mmax := Finset.univ.sup (fun j : Fin k ↦ d j)
  rw [IsUnipotent, hsub]
  refine ⟨Mmax, ?_⟩
  rw [hpi_pow Mmax]
  apply LinearMap.ext; intro x; funext j
  have hle : d j ≤ Mmax := Finset.le_sup (Finset.mem_univ j)
  have hsh : shift K (d j) ^ Mmax = 0 := by
    apply LinearMap.ext; intro v; funext t
    rw [shift_pow_apply]
    have hnot : ¬ t.1 + Mmax < d j := by omega
    simp [hnot]
  change (shift K (d j) ^ Mmax) (x j) = 0
  rw [hsh]; rfl

/-- Helper: inductive core of `blockCount_extMap_eq_derivationExt_of_lt_prime` on Jordan sums. -/
private lemma blockCount_extMap_piMap_jordanBlock_eq_derivationExt
    (p : ℕ) [Fact p.Prime] [CharP K p] :
    ∀ (k : ℕ) (d : Fin k → ℕ) (r : ℕ), r < p → ∀ c : ℕ,
      blockCount (extMap r (LinearMap.piMap fun i : Fin k ↦ jordanBlock K (d i))) c =
      blockCount (1 + derivationExt r (LinearMap.piMap fun i : Fin k ↦ shift K (d i))) c := by
  intro k
  induction k with
  | zero =>
    intro d r _ c
    cases r with
    | zero =>
      rw [extMap_zero, derivationExt_zero_eq_zero, add_zero]
    | succ r' =>
      have hfin : finrank K (⋀[K]^(r' + 1) (∀ i : Fin 0, Fin (d i) → K)) = 0 := by
        rw [exteriorPower.finrank_eq, Module.finrank_pi_fintype]
        simp [Nat.choose_zero_succ]
      have : Subsingleton (⋀[K]^(r' + 1) (∀ i : Fin 0, Fin (d i) → K)) :=
        Module.finrank_zero_iff.mp hfin
      rw [blockCount_of_subsingleton, blockCount_of_subsingleton]
  | succ k ih =>
    intro d r hr c
    let eSplit : (∀ i : Fin (k + 1), Fin (d i) → K) ≃ₗ[K]
        ((Fin (d 0) → K) × (∀ i : Fin k, Fin (d i.succ) → K)) :=
      { toFun := fun v ↦ (v 0, fun i ↦ v i.succ)
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        invFun := fun p ↦ Fin.cons p.1 p.2
        left_inv := fun v ↦ by funext i; refine Fin.cases ?_ ?_ i <;> simp
        right_inv := fun p ↦ by ext <;> simp }
    let f₁ : Module.End K (Fin (d 0) → K) := jordanBlock K (d 0)
    let f₂ : Module.End K (∀ i : Fin k, Fin (d i.succ) → K) :=
      LinearMap.piMap fun i : Fin k ↦ jordanBlock K (d i.succ)
    let N₁ : Module.End K (Fin (d 0) → K) := shift K (d 0)
    let N₂ : Module.End K (∀ i : Fin k, Fin (d i.succ) → K) :=
      LinearMap.piMap fun i : Fin k ↦ shift K (d i.succ)
    have hf_conj : ∀ v, eSplit ((LinearMap.piMap fun i : Fin (k + 1) ↦ jordanBlock K (d i)) v) =
        LinearMap.prodMap f₁ f₂ (eSplit v) := fun _ ↦ rfl
    have hN_conj : ∀ v, eSplit ((LinearMap.piMap fun i : Fin (k + 1) ↦ shift K (d i)) v) =
        LinearMap.prodMap N₁ N₂ (eSplit v) := fun _ ↦ rfl
    rw [blockCount_extMap_conj eSplit hf_conj r c,
      blockCount_one_add_derivationExt_congr r eSplit hN_conj c,
      blockCount_extMap_prodMap f₁ f₂ r c,
      blockCount_one_add_derivationExt_prodMap r N₁ N₂ c]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi_lt : i.1 < p := by have := i.2; omega
    have hri_lt : r - i.1 < p := by omega
    have hf₁_unip : IsUnipotent f₁ := isUnipotent_jordanBlock K (d 0)
    have hf₂_unip : IsUnipotent f₂ := isUnipotent_piMap_jordanBlock (fun j ↦ d j.succ)
    have hf₂_sub : f₂ - 1 = N₂ := by
      apply LinearMap.ext; intro x; funext j
      change jordanBlock K (d j.succ) (x j) - x j = shift K (d j.succ) (x j)
      simp [jordanBlock]
    have h1 : ∀ t, blockCount (extMap i.1 f₁) t = blockCount (1 + derivationExt i.1 N₁) t :=
      normal_form_corollary6_a_lt_p p hi_lt (d 0)
    have h2 : ∀ t, blockCount (extMap (r - i.1) f₂) t =
        blockCount (1 + derivationExt (r - i.1) N₂) t :=
      ih (fun j ↦ d j.succ) (r - i.1) hri_lt
    have hf₁_sub : f₁ - 1 = N₁ := by
      simp [f₁, N₁, jordanBlock]
    have hN₁_unip : IsUnipotent (1 + derivationExt i.1 N₁) := by
      simpa [IsUnipotent, ← hf₁_sub] using isNilpotent_derivationExt i.1 hf₁_unip
    have hN₂_unip : IsUnipotent (1 + derivationExt (r - i.1) N₂) := by
      simpa [IsUnipotent, ← hf₂_sub] using isNilpotent_derivationExt (r - i.1) hf₂_unip
    rw [blockCount_tensor_congr (isUnipotent_extMap p hf₁_unip i.1) hN₁_unip
      (isUnipotent_extMap p hf₂_unip (r - i.1)) hN₂_unip h1 h2 c]
    simpa [add_sub_cancel_left] using
      blockCount_tensor_group_eq_lie hN₁_unip hN₂_unip c

/-- Helper: for any unipotent `f` on finite-dimensional `M` and `r < p`, `extMap r f` and
`1 + derivationExt r (f - 1)` have the exact same full Jordan type. -/
private lemma blockCount_extMap_eq_derivationExt_of_lt_prime {M : Type*}
    [AddCommGroup M] [Module K M] [FiniteDimensional K M]
    (p : ℕ) [Fact p.Prime] [CharP K p] {r : ℕ} (hrp : r < p)
    {f : Module.End K M} (hf : IsUnipotent f) (c : ℕ) :
    blockCount (extMap r f) c = blockCount (1 + derivationExt r (f - 1)) c := by
  obtain ⟨k, d, e, _, he, _⟩ := exists_piMap_jordanBlock hf
  have hN_conj : ∀ x, e ((f - 1) x) = (LinearMap.piMap fun i : Fin k ↦ shift K (d i)) (e x) := by
    intro x; funext i
    have h1 : e (f x) i = jordanBlock K (d i) (e x i) := congrFun (he x) i
    simp only [LinearMap.sub_apply, Module.End.one_apply, map_sub, Pi.sub_apply]
    rw [h1, jordanBlock, LinearMap.add_apply, Module.End.one_apply, add_sub_cancel_left]
    rfl
  rw [blockCount_extMap_conj e he r c,
    blockCount_one_add_derivationExt_congr r e hN_conj c]
  exact blockCount_extMap_piMap_jordanBlock_eq_derivationExt p k d r hrp c

/-- Helper: `blockCount (1 ⊗ g) = blockCount g` on `(⋀[K]^0 M) ⊗[K] V`. -/
private lemma blockCount_tensor_extZero_left {M V : Type*}
    [AddCommGroup M] [Module K M] [FiniteDimensional K M]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (g : Module.End K V) (c : ℕ) :
    blockCount (TensorProduct.map (1 : Module.End K (⋀[K]^0 M)) g) c = blockCount g c := by
  let e0 : ((⋀[K]^0 M) ⊗[K] V) ≃ₗ[K] V :=
    (TensorProduct.congr (exteriorPower.zeroEquiv K M) (LinearEquiv.refl K V)).trans
      (TensorProduct.lid K V)
  refine OddPBarrier.blockCount_conj' _ g e0 (fun z ↦ ?_) c
  induction z using TensorProduct.inductionOn with
  | tmul a b => simp [e0]
  | add u w hu hw => simp [map_add, hu, hw]

/-- Helper: `blockCount (g ⊗ 1) = blockCount g` on `V ⊗[K] (⋀[K]^0 M)`. -/
private lemma blockCount_tensor_extZero_right {M V : Type*}
    [AddCommGroup M] [Module K M] [FiniteDimensional K M]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (g : Module.End K V) (c : ℕ) :
    blockCount (TensorProduct.map g (1 : Module.End K (⋀[K]^0 M))) c = blockCount g c := by
  let e0 : (V ⊗[K] (⋀[K]^0 M)) ≃ₗ[K] V :=
    (TensorProduct.congr (LinearEquiv.refl K V) (exteriorPower.zeroEquiv K M)).trans
      (TensorProduct.rid K V)
  refine OddPBarrier.blockCount_conj' _ g e0 (fun z ↦ ?_) c
  induction z using TensorProduct.inductionOn with
  | tmul a b => simp [e0]
  | add u w hu hw => simp [map_add, hu, hw]

/-- **Lefschetz §3 Corollary 2 (Additivity of `Λ^p_m - Λ^p_a` in full Jordan type)**
(`results/half-spin-oddp-lefschetz-note.md` §3, `55b3c39`):
for every prime `p`, field `K` of characteristic `p`, unipotent operators `f₁, f₂` on
finite-dimensional spaces `M₁, M₂`, and every block size `c`,
`(blockCount (Λ^p_m(f₁ ⊕ f₂)) c : ℤ) - blockCount (Λ^p_a(f₁ ⊕ f₂)) c =
  ((blockCount (Λ^p_m(f₁)) c : ℤ) - blockCount (Λ^p_a(f₁)) c) +
  ((blockCount (Λ^p_m(f₂)) c : ℤ) - blockCount (Λ^p_a(f₂)) c)`. -/
theorem lefschetz_sec3_cor2_lambda_p_diff_additive {M₁ M₂ : Type*}
    [AddCommGroup M₁] [Module K M₁] [FiniteDimensional K M₁]
    [AddCommGroup M₂] [Module K M₂] [FiniteDimensional K M₂]
    (p : ℕ) [Fact p.Prime] [CharP K p]
    {f₁ : Module.End K M₁} {f₂ : Module.End K M₂}
    (hf₁ : IsUnipotent f₁) (hf₂ : IsUnipotent f₂) (c : ℕ) :
    ((blockCount (extMap p (LinearMap.prodMap f₁ f₂)) c : ℤ) -
      (blockCount (1 + derivationExt p (LinearMap.prodMap (f₁ - 1) (f₂ - 1))) c : ℤ)) =
    ((blockCount (extMap p f₁) c : ℤ) - (blockCount (1 + derivationExt p (f₁ - 1)) c : ℤ)) +
    ((blockCount (extMap p f₂) c : ℤ) - (blockCount (1 + derivationExt p (f₂ - 1)) c : ℤ)) := by
  have hp : p.Prime := Fact.out
  have hgroup : blockCount (extMap p (LinearMap.prodMap f₁ f₂)) c =
      ∑ i : Fin (p + 1), blockCount (TensorProduct.map (extMap i.1 f₁) (extMap (p - i.1) f₂)) c :=
    blockCount_extMap_prodMap f₁ f₂ p c
  have hlie : blockCount (1 + derivationExt p (LinearMap.prodMap (f₁ - 1) (f₂ - 1))) c =
      ∑ i : Fin (p + 1), blockCount (1 +
        (LinearMap.rTensor (⋀[K]^(p - i.1) M₂) (derivationExt i.1 (f₁ - 1)) +
         LinearMap.lTensor (⋀[K]^i.1 M₁) (derivationExt (p - i.1) (f₂ - 1)))) c :=
    blockCount_one_add_derivationExt_prodMap p (f₁ - 1) (f₂ - 1) c
  -- For `1 ≤ i < p`, the group and Lie summands match identically.
  have hmid : ∀ i : Fin (p + 1), i ≠ 0 → i ≠ Fin.last p →
      blockCount (TensorProduct.map (extMap i.1 f₁) (extMap (p - i.1) f₂)) c =
      blockCount (1 +
        (LinearMap.rTensor (⋀[K]^(p - i.1) M₂) (derivationExt i.1 (f₁ - 1)) +
         LinearMap.lTensor (⋀[K]^i.1 M₁) (derivationExt (p - i.1) (f₂ - 1)))) c := by
    intro i hi0 hip
    have hi_lt : i.1 < p := by
      have hne : i.1 ≠ p := fun h ↦ hip (Fin.ext h)
      omega
    have hpi_lt : p - i.1 < p := by
      have hne : i.1 ≠ 0 := fun h ↦ hi0 (Fin.ext h)
      omega
    have h1 := blockCount_extMap_eq_derivationExt_of_lt_prime p hi_lt hf₁
    have h2 := blockCount_extMap_eq_derivationExt_of_lt_prime p hpi_lt hf₂
    have hcongr := blockCount_tensor_congr (f := extMap i.1 f₁)
      (f' := 1 + derivationExt i.1 (f₁ - 1)) (g := extMap (p - i.1) f₂)
      (g' := 1 + derivationExt (p - i.1) (f₂ - 1))
      (isUnipotent_extMap p hf₁ i.1) (isUnipotent_one_add_derivationExt i.1 hf₁)
      (isUnipotent_extMap p hf₂ (p - i.1)) (isUnipotent_one_add_derivationExt (p - i.1) hf₂)
      h1 h2 c
    rw [hcongr]
    have hten := blockCount_tensor_group_eq_lie
      (f₁ := 1 + derivationExt i.1 (f₁ - 1)) (f₂ := 1 + derivationExt (p - i.1) (f₂ - 1))
      (isUnipotent_one_add_derivationExt i.1 hf₁)
      (isUnipotent_one_add_derivationExt (p - i.1) hf₂) c
    simpa [add_sub_cancel_left] using hten
  -- Evaluate endpoints `i = 0` and `i = Fin.last p` directly via dependent equality.
  have hi0_group : ∀ (q r : ℕ), q = 0 → r = p →
      blockCount (TensorProduct.map (extMap q f₁) (extMap r f₂)) c =
        blockCount (extMap p f₂) c := by
    intro q r hq hr; subst q; subst r
    rw [extMap_zero]; exact blockCount_tensor_extZero_left (extMap p f₂) c
  have hip_group : ∀ (q r : ℕ), q = p → r = 0 →
      blockCount (TensorProduct.map (extMap q f₁) (extMap r f₂)) c =
        blockCount (extMap p f₁) c := by
    intro q r hq hr; subst q; subst r
    rw [extMap_zero]; exact blockCount_tensor_extZero_right (extMap p f₁) c
  have hi0_lie : ∀ (q r : ℕ), q = 0 → r = p →
      blockCount (1 +
        (LinearMap.rTensor (⋀[K]^r M₂) (derivationExt q (f₁ - 1)) +
         LinearMap.lTensor (⋀[K]^q M₁) (derivationExt r (f₂ - 1)))) c =
      blockCount (1 + derivationExt p (f₂ - 1)) c := by
    intro q r hq hr; subst q; subst r
    rw [derivationExt_zero_eq_zero, LinearMap.rTensor_zero, zero_add]
    have h1l : (1 : Module.End K ((⋀[K]^0 M₁) ⊗[K] (⋀[K]^p M₂))) +
        LinearMap.lTensor (⋀[K]^0 M₁) (derivationExt p (f₂ - 1)) =
        TensorProduct.map 1 (1 + derivationExt p (f₂ - 1)) := by
      apply TensorProduct.ext'; intro a b; simp [TensorProduct.tmul_add]
    rw [h1l]; exact blockCount_tensor_extZero_left (1 + derivationExt p (f₂ - 1)) c
  have hip_lie : ∀ (q r : ℕ), q = p → r = 0 →
      blockCount (1 +
        (LinearMap.rTensor (⋀[K]^r M₂) (derivationExt q (f₁ - 1)) +
         LinearMap.lTensor (⋀[K]^q M₁) (derivationExt r (f₂ - 1)))) c =
      blockCount (1 + derivationExt p (f₁ - 1)) c := by
    intro q r hq hr; subst q; subst r
    rw [derivationExt_zero_eq_zero, LinearMap.lTensor_zero, add_zero]
    have h1r : (1 : Module.End K ((⋀[K]^p M₁) ⊗[K] (⋀[K]^0 M₂))) +
        LinearMap.rTensor (⋀[K]^0 M₂) (derivationExt p (f₁ - 1)) =
        TensorProduct.map (1 + derivationExt p (f₁ - 1)) 1 := by
      apply TensorProduct.ext'; intro a b; simp [TensorProduct.add_tmul]
    rw [h1r]; exact blockCount_tensor_extZero_right (1 + derivationExt p (f₁ - 1)) c
  -- Subtract the two sums over `Fin (p + 1)`: all middle terms cancel.
  rw [hgroup, hlie, Nat.cast_sum, Nat.cast_sum, ← Finset.sum_sub_distrib]
  have h0ne : (0 : Fin (p + 1)) ≠ Fin.last p := by
    intro h
    have := congrArg Fin.val h
    simp at this
    exact hp.ne_zero this.symm
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (p + 1))),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨h0ne.symm, Finset.mem_univ (Fin.last p)⟩)]
  have hmid_zero : ∑ i ∈ (Finset.univ.erase (0 : Fin (p + 1))).erase (Fin.last p),
      ((blockCount (TensorProduct.map (extMap i.1 f₁) (extMap (p - i.1) f₂)) c : ℤ) -
       (blockCount (1 +
         (LinearMap.rTensor (⋀[K]^(p - i.1) M₂) (derivationExt i.1 (f₁ - 1)) +
          LinearMap.lTensor (⋀[K]^i.1 M₁) (derivationExt (p - i.1) (f₂ - 1)))) c : ℤ)) = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hi_ne_last : i ≠ Fin.last p := (Finset.mem_erase.mp hi).1
    have hi_ne_zero : i ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
    rw [hmid i hi_ne_zero hi_ne_last, sub_self]
  rw [hmid_zero, add_zero,
    hi0_group _ _ (Fin.val_zero (p + 1)) (by rw [Fin.val_zero, Nat.sub_zero]),
    hi0_lie _ _ (Fin.val_zero (p + 1)) (by rw [Fin.val_zero, Nat.sub_zero]),
    hip_group _ _ (Fin.val_last p) (by rw [Fin.val_last, Nat.sub_self]),
    hip_lie _ _ (Fin.val_last p) (by rw [Fin.val_last, Nat.sub_self])]
  ring

/-- **Lefschetz §5 Reduction (Conjectures A and B imply the parity law `P(d)` at `(a, d)`)**
(`results/half-spin-oddp-lefschetz-note.md` §5, `55b3c39`):
for an odd prime `p`, field `K` of characteristic `p`, and parameters `(a, d)`:
suppose the non-projective blocks (`p ∤ m`) of `H_m = extMap a (jordanBlock K d)` split into:
- unchanged centered `c_1`-blocks `(w_i, k_i)` (`gradedOffset w_i k_i a d = 0`), and
- stitched symmetric progressions `(w_j, k_j, r_j)` of length `r_j ≥ 2`, `p ∤ k_j`, with lowest
  offset `gradedOffset w_j k_j a d = -((r_j : ℤ) - 1) * p` (Conjecture A), contributing
  `J_{k_j} ⊗ J_{r_j}` (Conjecture B).
Then every non-projective block `J_m` (`p ∤ m`) of `H_m` has target parity
`m ≡ a * (d - 1) + 1 [ZMOD 2]`, i.e., `HasParity p (extMap a (jordanBlock K d))
((a * (d - 1) + 1 : ℕ) : ZMod 2)`. -/
theorem lefschetz_sec5_AB_implies_parity (p : ℕ) [Fact p.Prime] [CharP K p] (hp_odd : Odd p)
    (a d : ℕ) (hd : 1 ≤ d)
    (unchanged : Multiset (ℤ × ℕ))
    (progressions : Multiset (ℤ × ℕ × ℕ))
    (hA_centered : ∀ u ∈ unchanged, gradedOffset u.1 (u.2 : ℤ) (a : ℤ) (d : ℤ) = 0)
    (hA_prog : ∀ q ∈ progressions,
      0 < q.2.1 ∧ 0 < q.2.2 ∧
      gradedOffset q.1 (q.2.1 : ℤ) (a : ℤ) (d : ℤ) = -(((q.2.2 : ℤ) - 1) * (p : ℤ)))
    (hB : ∀ m : ℕ, 1 ≤ m → ¬ p ∣ m →
      blockCount (extMap a (jordanBlock K d)) m =
        (unchanged.filter fun u ↦ u.2 = m).card +
        (progressions.map fun q ↦
          blockCount (TensorProduct.map (jordanBlock K q.2.1) (jordanBlock K q.2.2)) m).sum) :
    HasParity p (extMap a (jordanBlock K d)) ((a * (d - 1) + 1 : ℕ) : ZMod 2) := by
  have hp : p.Prime := Fact.out
  intro m hndvd hne
  have hm1 : 1 ≤ m := by
    by_contra hm0
    have hm_eq : m = 0 := by omega
    subst hm_eq
    exact hne (by simp [blockCount])
  have hpos : 0 < blockCount (extMap a (jordanBlock K d)) m := Nat.pos_of_ne_zero hne
  rw [hB m hm1 hndvd] at hpos
  have hcast : ((a * (d - 1) + 1 : ℕ) : ZMod 2) =
      (((a : ℤ) * ((d : ℤ) - 1) + 1 : ℤ) : ZMod 2) := by
    cases d with
    | zero => omega
    | succ d' => push_cast; simp
  have hsplit : 0 < (unchanged.filter fun u ↦ u.2 = m).card ∨
      0 < (progressions.map fun q ↦
        blockCount (TensorProduct.map (jordanBlock K q.2.1) (jordanBlock K q.2.2)) m).sum := by
    by_cases h1 : (unchanged.filter fun u ↦ u.2 = m).card ≠ 0
    · exact Or.inl (Nat.pos_of_ne_zero h1)
    · exact Or.inr (by omega)
  rcases hsplit with h1 | h2
  · obtain ⟨u, hu⟩ := Multiset.card_pos_iff_exists_mem.mp h1
    have hu_mem : u ∈ unchanged := (Multiset.mem_filter.mp hu).1
    have hu_eq : u.2 = m := (Multiset.mem_filter.mp hu).2
    have hoff := (graded_block_offset_parity u.1 (u.2 : ℤ) (a : ℤ) (d : ℤ)).1
    rw [hA_centered u hu_mem, hu_eq] at hoff
    have h2dvd : (2 : ℤ) ∣ ((m : ℤ) - ((a : ℤ) * ((d : ℤ) - 1) + 1)) := by
      have h0 := Int.modEq_iff_dvd.mp hoff
      simpa using h0
    have hzm : ((m : ℤ) : ZMod 2) = (((a : ℤ) * ((d : ℤ) - 1) + 1 : ℤ) : ZMod 2) := by
      rw [← sub_eq_zero, ← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact h2dvd
    simpa [hcast] using hzm
  · have hex_prog : ∀ (S : Multiset (ℤ × ℕ × ℕ)) (f : ℤ × ℕ × ℕ → ℕ),
        0 < (S.map f).sum → ∃ q ∈ S, f q ≠ 0 := fun S f hS ↦ by
      induction S using Multiset.induction with
      | empty => simp at hS
      | cons x s ih =>
        rw [Multiset.map_cons, Multiset.sum_cons] at hS
        by_cases hx : f x = 0
        · rw [hx, zero_add] at hS
          obtain ⟨q, hq, hfq⟩ := ih hS
          exact ⟨q, Multiset.mem_cons_of_mem hq, hfq⟩
        · exact ⟨x, Multiset.mem_cons_self x s, hx⟩
    obtain ⟨q, hq_mem, hq_pos⟩ := hex_prog progressions _ h2
    obtain ⟨hk_pos, hr_pos, hq_off⟩ := hA_prog q hq_mem
    have hpar_jb : ∀ n : ℕ, 0 < n → HasParity p (jordanBlock K n) (n : ZMod 2) := by
      intro n hn k _ hkne
      rw [blockCount_jordanBlock K hn k] at hkne
      have hkn : k = n := by by_contra h; exact hkne (by simp [h])
      rw [hkn]
    have hten_par := hasParity_tensor_of_tensorParityLaw p
      (tensorParityLaw_unconditional (K := K) p hp_odd)
      (isUnipotent_jordanBlock K q.2.1) (isUnipotent_jordanBlock K q.2.2)
      (hpar_jb q.2.1 hk_pos) (hpar_jb q.2.2 hr_pos)
    have hpar_m : (m : ZMod 2) = (q.2.1 : ZMod 2) + (q.2.2 : ZMod 2) + 1 :=
      hten_par m hndvd hq_pos
    have hoff := (graded_block_offset_parity q.1 (q.2.1 : ℤ) (a : ℤ) (d : ℤ)).1
    rw [hq_off] at hoff
    have hp_mod : (p : ZMod 2) = 1 := by
      obtain ⟨t, ht⟩ := hp_odd
      rw [ht]; push_cast
      have h2 : (2 : ZMod 2) = 0 := rfl
      simp [h2]
    have hoff_zmod : (((-(((q.2.2 : ℤ) - 1) * (p : ℤ)) : ℤ)) : ZMod 2) =
        (((q.2.1 : ℤ) - ((a : ℤ) * ((d : ℤ) - 1) + 1) : ℤ) : ZMod 2) := by
      rw [← sub_eq_zero, ← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact Int.modEq_iff_dvd.mp hoff.symm
    have hkr_zmod : (q.2.1 : ZMod 2) + (q.2.2 : ZMod 2) + 1 =
        (((a : ℤ) * ((d : ℤ) - 1) + 1 : ℤ) : ZMod 2) := by
      push_cast at hoff_zmod ⊢
      rw [hp_mod, mul_one] at hoff_zmod
      have hneg : ∀ x : ZMod 2, -x = x := CharTwo.neg_eq
      rw [hneg] at hoff_zmod
      have hsub1 : ∀ x y : ZMod 2, x - y = x + y := fun x y ↦ by rw [sub_eq_add_neg, hneg]
      simp only [hsub1] at hoff_zmod ⊢
      have h2zero : ∀ x : ZMod 2, x + x = 0 := CharTwo.add_self_eq_zero
      calc (q.2.1 : ZMod 2) + (q.2.2 : ZMod 2) + 1
          = (q.2.1 : ZMod 2) + ((q.2.2 : ZMod 2) + 1) := by ring
        _ = (q.2.1 : ZMod 2) + ((q.2.1 : ZMod 2) + ((a : ZMod 2) * ((d : ZMod 2) + 1) + 1)) := by
              rw [hoff_zmod]
        _ = ((q.2.1 : ZMod 2) + (q.2.1 : ZMod 2)) + ((a : ZMod 2) * ((d : ZMod 2) + 1) + 1) := by
              ring
        _ = (a : ZMod 2) * ((d : ZMod 2) + 1) + 1 := by rw [h2zero, zero_add]
    rw [hpar_m, hkr_zmod, ← hcast]

end LefschetzSection3And5

end OddPJordan
