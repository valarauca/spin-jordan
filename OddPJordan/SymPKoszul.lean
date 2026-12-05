module

public import OddPJordan.DegreePStrand
public import OddPJordan.HellerShift
public import OddPJordan.Theorem3And67

set_option linter.style.header false

/-!
# Degree-`p` Koszul Resolution, Exact Symonds Isomorphism, and Exact Frobenius-Quotient Theorem

Proves from first principles (zero external citations, zero axioms) for every odd prime `p`,
field `K` of characteristic `p`, `N ≥ 1`, `q = p ^ N`:

1. **Exact Koszul Complex of a Split Subspace** (`koszulSub_exact`):
   for `0 → K^m → K^(m + w) → K^w → 0` and any `r ≥ 1`, the Koszul complex
   `0 → Λ^r(K^m) → Λ^(r-1)(K^m) ⊗ S^1(K^(m+w)) → … → S^r(K^(m+w)) → S^r(K^w) → 0`
   is exact in every characteristic and equivariant for every block-triangular `u`.
2. **Permutation Orbits of `S^k(J_q)`** (`polyDeg_jordanBlock_prime_pow_free`,
   `polyDeg_jordanBlock_prime_pow_deg_p`):
   for `1 ≤ k < p`, `S^k(J_q)` is free over `C_q`; for `k = p`,
   `S^p(J_q) ≅ J_{q/p} ⊕ (free C_q-module)`.
3. **Canonical Equivariant Heller-Layer Isomorphism** (`bottomLayer_heller_equiv`):
   for any commuting `(uA, uP)` short exact sequence `0 → X → F → Y → 0` with `F` free over
   `P = ⟨uP⟩` (`(uP - 1)^p = 0`), `F_c^P(Y) ≃ₗ[K] F_{p - c}^P(X)` intertwining `uA`
   for all `1 ≤ c ≤ p - 1`.
4. **Exact Degree-`p` Symonds Isomorphism** (`symP_jordanBlock_blockCount`,
   `symP_jordanBlock_le_prime`):
   for every `q / p ≤ w ≤ q` and `1 ≤ c < q`,
   `blockCount (S^p(J_w)) c = blockCount (Λ^p(J_{q - w})) (q - c) + [c = q / p]`.
   In particular, for every prime `p` and `1 ≤ w ≤ p`, `S^p(J_w) ≅ J_1 ⊕ (free C_p-module)`,
   closing the open gap in `results/half-spin-oddp-pairing-check.md` §2.
5. **Integral Lifting Lemma and Exact Frobenius-Quotient Theorem**
   (`frob_kernel_gen_mem_range_pow`, `symP_mod_frob_jordanBlock_blockCount`):
   for every `q / p < w ≤ q`, `X_{w - 1 - q/p}^p ∈ im((u - 1)^(q + q/p - w) | S^p(J_w))`,
   yielding for all `1 ≤ c < q`:
   `blockCount (S^p(J_w) / J_w^(1)) c = blockCount (Λ^p(J_{q - w})) (q - c) + [c = q + q / p - w]`.
-/

@[expose] public section

namespace OddPJordan

open Module SpinJordan OddPBarrier MvPolynomial
open scoped TensorProduct

/-! ### 1. Exact Koszul Complex of a Block-Triangular Subspace -/

section KoszulSubspace

variable (K : Type*) [Field K]

/-- Term `S^(r - b)(K^(m + w)) ⊗ Λ^b(K^m)` of the degree-`r` Koszul complex of
`0 → K^m → K^(m + w) → K^w → 0`. -/
abbrev KoszulSubTerm (m w r b : ℕ) : Type _ :=
  PolyDeg K (m + w) (r - b) ⊗[K] (⋀[K]^b (Fin m → K))

/-- Canonical inclusion `K^m ↪ K^(m + w)` into the first `m` coordinates. -/
def subIncl (m w : ℕ) : (Fin m → K) →ₗ[K] (Fin (m + w) → K) where
  toFun v i := if h : i.1 < m then v ⟨i.1, h⟩ else 0
  map_add' v₁ v₂ := by ext i; dsimp; split_ifs <;> simp
  map_smul' c v := by ext i; dsimp; split_ifs <;> simp

/-- Canonical projection `K^(m + w) ↠ K^w` onto the last `w` coordinates. -/
def quotProj (m w : ℕ) : (Fin (m + w) → K) →ₗ[K] (Fin w → K) where
  toFun v i := v ⟨m + i.1, by omega⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Polynomial algebra projection `K[X_0, …, X_{m+w-1}] ↠ K[Y_0, …, Y_{w-1}]` killing the first `m`
variables and shifting the remaining `w` variables. -/
noncomputable def polyQuotAlgHom (m w : ℕ) :
    MvPolynomial (Fin (m + w)) K →ₐ[K] MvPolynomial (Fin w) K :=
  MvPolynomial.aeval fun i : Fin (m + w) ↦
    if h : m ≤ i.1 then MvPolynomial.X ⟨i.1 - m, by omega⟩ else 0

private lemma polyQuotAlgHom_monomial (m w : ℕ) (α : Fin (m + w) →₀ ℕ) (c : K) :
    polyQuotAlgHom K m w (MvPolynomial.monomial α c) =
      if ∀ i : Fin m, α (Fin.castAdd w i) = 0 then
        MvPolynomial.monomial
          (Finsupp.equivFunOnFinite.symm fun j : Fin w ↦ α (Fin.natAdd m j)) c
      else 0 := by
  rw [polyQuotAlgHom, MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq]
  have hprod :
      α.prod (fun (i : Fin (m + w)) k ↦
        (if h : m ≤ i.1 then (MvPolynomial.X ⟨i.1 - m, by omega⟩ : MvPolynomial (Fin w) K)
          else 0) ^ k) =
      ∏ i : Fin (m + w),
        (if h : m ≤ i.1 then (MvPolynomial.X ⟨i.1 - m, by omega⟩ : MvPolynomial (Fin w) K)
          else 0) ^ α i :=
    Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)
  rw [hprod, Fin.prod_univ_add]
  have hleft :
      (∏ i : Fin m,
        (if h : m ≤ (Fin.castAdd w i).1 then
          (MvPolynomial.X ⟨(Fin.castAdd w i).1 - m, by omega⟩ : MvPolynomial (Fin w) K)
        else 0) ^ α (Fin.castAdd w i)) =
      if ∀ i : Fin m, α (Fin.castAdd w i) = 0 then 1 else 0 := by
    have hcongr :
        (∏ i : Fin m,
          (if h : m ≤ (Fin.castAdd w i).1 then
            (MvPolynomial.X ⟨(Fin.castAdd w i).1 - m, by omega⟩ : MvPolynomial (Fin w) K)
          else 0) ^ α (Fin.castAdd w i)) =
        ∏ i : Fin m, (0 : MvPolynomial (Fin w) K) ^ α (Fin.castAdd w i) :=
      Finset.prod_congr rfl fun i _ ↦ by simp
    rw [hcongr]
    split_ifs with hall
    · exact Finset.prod_eq_one fun i _ ↦ by rw [hall i, pow_zero]
    · push Not at hall
      obtain ⟨i₀, hi₀⟩ := hall
      exact Finset.prod_eq_zero (Finset.mem_univ i₀) (zero_pow hi₀)
  have hright :
      (∏ j : Fin w,
        (if h : m ≤ (Fin.natAdd m j).1 then
          (MvPolynomial.X ⟨(Fin.natAdd m j).1 - m, by omega⟩ : MvPolynomial (Fin w) K)
        else 0) ^ α (Fin.natAdd m j)) =
      MvPolynomial.monomial
        (Finsupp.equivFunOnFinite.symm fun j : Fin w ↦ α (Fin.natAdd m j)) 1 := by
    have hcongr :
        (∏ j : Fin w,
          (if h : m ≤ (Fin.natAdd m j).1 then
            (MvPolynomial.X ⟨(Fin.natAdd m j).1 - m, by omega⟩ : MvPolynomial (Fin w) K)
          else 0) ^ α (Fin.natAdd m j)) =
        ∏ j : Fin w, (MvPolynomial.X j : MvPolynomial (Fin w) K) ^ α (Fin.natAdd m j) :=
      Finset.prod_congr rfl fun j _ ↦ by
        have hge : m ≤ (Fin.natAdd m j).1 := by simp
        simp only [hge, ↓reduceDIte]
        congr 2; exact Fin.ext (by simp)
    rw [hcongr]
    have haux : ∀ s : Finset (Fin w),
        (∏ j ∈ s, (MvPolynomial.X j : MvPolynomial (Fin w) K) ^ α (Fin.natAdd m j)) =
          MvPolynomial.monomial (∑ j ∈ s, Finsupp.single j (α (Fin.natAdd m j))) 1 := by
      classical
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert j t hjt ih =>
        rw [Finset.prod_insert hjt, Finset.sum_insert hjt, ih, MvPolynomial.X_pow_eq_monomial,
          MvPolynomial.monomial_mul_monomial, one_mul]
    rw [haux Finset.univ]
    congr 2; apply Finsupp.ext; intro j; simp [Finsupp.single_apply]
  rw [hleft, hright]
  split_ifs
  · rw [one_mul, MvPolynomial.C_mul_monomial, mul_one]
  · rw [zero_mul, mul_zero]

/-- Homogeneous degree-`r` polynomial projection `S^r(K^(m + w)) ↠ S^r(K^w)`. -/
noncomputable def polyDegQuot (m w r : ℕ) : PolyDeg K (m + w) r →ₗ[K] PolyDeg K w r :=
  ((polyQuotAlgHom K m w).toLinearMap.comp
    (MvPolynomial.homogeneousSubmodule (Fin (m + w)) K r).subtype).codRestrict
      (MvPolynomial.homogeneousSubmodule (Fin w) K r) fun f ↦ by
    change (polyQuotAlgHom K m w f.1).IsHomogeneous r
    rw [f.1.as_sum, map_sum]
    refine MvPolynomial.IsHomogeneous.sum _ _ _ fun α hα ↦ ?_
    rw [polyQuotAlgHom_monomial]
    split_ifs with hall
    · refine MvPolynomial.isHomogeneous_monomial (R := K) _ ?_
      have hwt : Finsupp.weight 1 α = r := f.2 (MvPolynomial.mem_support_iff.mp hα)
      have hsum : ∑ i : Fin (m + w), α i = r := by
        rw [← hwt, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]; simp
      rw [Fin.sum_univ_add] at hsum
      have hleft0 : ∑ i : Fin m, α (Fin.castAdd w i) = 0 :=
        Finset.sum_eq_zero fun i _ ↦ hall i
      rw [hleft0, zero_add] at hsum
      rw [Finsupp.degree_apply,
        Finset.sum_subset (Finset.subset_univ _) (fun j _ hj ↦ Finsupp.notMem_support_iff.mp hj)]
      simpa using hsum
    · exact MvPolynomial.isHomogeneous_zero _ _ r

/-- Linear-form embedding `K^m ↪ S^1(K^(m + w))`. -/
noncomputable def subLinForm (m w : ℕ) : (Fin m → K) →ₗ[K] PolyDeg K (m + w) 1 :=
  (linForm K (m + w)).comp (subIncl K m w)

/-- Koszul differential `d_b : KoszulSubTerm K m w r b → KoszulSubTerm K m w r (b - 1)` for
`1 ≤ b ≤ r`. -/
noncomputable def koszulSubDiff (m w r b : ℕ) (hb : 1 ≤ b) (hbr : b ≤ r) :
    KoszulSubTerm K m w r b →ₗ[K] KoszulSubTerm K m w r (b - 1) :=
  let hdeg : (r - b) + 1 = r - (b - 1) := by omega
  let hbm : (b - 1) + 1 = b := Nat.sub_add_cancel hb
  let eExt : (⋀[K]^b (Fin m → K)) ≃ₗ[K] (⋀[K]^((b - 1) + 1) (Fin m → K)) :=
    LinearEquiv.ofEq _ _ (congrArg (fun k ↦ ⋀[K]^k (Fin m → K)) hbm.symm)
  let ePoly : PolyDeg K (m + w) ((r - b) + 1) ≃ₗ[K] PolyDeg K (m + w) (r - (b - 1)) :=
    LinearEquiv.ofEq _ _ (congrArg (MvPolynomial.homogeneousSubmodule (Fin (m + w)) K) hdeg)
  TensorProduct.lift <|
    { toFun := fun f ↦
        ((TensorProduct.map ePoly.toLinearMap LinearMap.id).comp
          ((TensorProduct.comm K _ _).toLinearMap.comp
            (TensorProduct.map LinearMap.id (polyDegMul K (m + w) (r - b) 1 f)))).comp
          ((extContractTensor (subLinForm K m w) (b - 1)).comp eExt.toLinearMap)
      map_add' := fun f₁ f₂ ↦ by
        apply LinearMap.ext; intro ω
        change ((TensorProduct.map ePoly.toLinearMap LinearMap.id)
          ((TensorProduct.comm K _ _)
            ((TensorProduct.map LinearMap.id (polyDegMul K (m + w) (r - b) 1 (f₁ + f₂))) _))) = _
        rw [map_add (polyDegMul K (m + w) (r - b) 1) f₁ f₂, TensorProduct.map_add_right,
          LinearMap.add_apply, map_add, map_add]
        rfl
      map_smul' := fun c f ↦ by
        apply LinearMap.ext; intro ω
        change ((TensorProduct.map ePoly.toLinearMap LinearMap.id)
          ((TensorProduct.comm K _ _)
            ((TensorProduct.map LinearMap.id (polyDegMul K (m + w) (r - b) 1 (c • f))) _))) = _
        rw [map_smul (polyDegMul K (m + w) (r - b) 1) c f, TensorProduct.map_smul_right,
          LinearMap.smul_apply, map_smul, map_smul]
        rfl }

/-- Helper congruence equivalence across `b₁ = b₂` on `KoszulSubTerm`. -/
noncomputable def koszulSubCongr {m w r b₁ b₂ : ℕ} (h : b₁ = b₂) :
    KoszulSubTerm K m w r b₁ ≃ₗ[K] KoszulSubTerm K m w r b₂ := by
  subst h; exact LinearEquiv.refl K _

/-- Action on `KoszulSubTerm K m w r b` induced by a block-triangular `uB` preserving `K^m`
with restriction `uA`. -/
noncomputable def koszulSubAct {m w : ℕ} (uB : Module.End K (Fin (m + w) → K))
    (uA : Module.End K (Fin m → K)) (r b : ℕ) : Module.End K (KoszulSubTerm K m w r b) :=
  TensorProduct.map (polyDegAct K uB (r - b)) (extMap b uA)

/-- Identification `KoszulSubTerm K m w r 0 ≃ₗ[K] PolyDeg K (m + w) r`. -/
noncomputable def koszulSubZeroEquiv (m w r : ℕ) :
    KoszulSubTerm K m w r 0 ≃ₗ[K] PolyDeg K (m + w) r :=
  (TensorProduct.congr (LinearEquiv.refl K _) (exteriorPower.zeroEquiv K (Fin m → K))).trans
    (TensorProduct.rid K (PolyDeg K (m + w) r))

/-- Identification `KoszulSubTerm K m w r r ≃ₗ[K] ⋀^r(K^m)`. -/
noncomputable def koszulSubTopEquiv (m w r : ℕ) :
    KoszulSubTerm K m w r r ≃ₗ[K] (⋀[K]^r (Fin m → K)) := by
  have h0 : r - r = 0 := Nat.sub_self r
  let ePoly0 : PolyDeg K (m + w) (r - r) ≃ₗ[K] K :=
    (LinearEquiv.ofEq _ _ (congrArg (MvPolynomial.homogeneousSubmodule (Fin (m + w)) K) h0)).trans
      { toFun := fun f ↦ f.1.coeff 0
        map_add' := fun f g ↦ by simp [AddMonoidAlgebra.coeff_add]
        map_smul' := fun c f ↦ by simp
        invFun := fun c ↦ ⟨MvPolynomial.C c, MvPolynomial.isHomogeneous_C _ c⟩
        left_inv := fun f ↦ Subtype.ext <| by
          apply MvPolynomial.ext; intro α
          by_cases hα : α = 0
          · subst hα; simp [MvPolynomial.coeff_C]
          · simp only [MvPolynomial.coeff_C, Ne.symm hα, ↓reduceIte]
            by_contra hne
            have hdeg := f.2 (Ne.symm hne)
            have h0' : Finsupp.weight 1 α = 0 := hdeg
            apply hα; ext i
            have hsum : ∑ j : Fin (m + w), α j = 0 := by
              rw [← h0', Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]; simp
            exact Finset.sum_eq_zero_iff.mp hsum i (Finset.mem_univ i)
        right_inv := fun c ↦ by simp [MvPolynomial.coeff_C] }
  exact (TensorProduct.congr ePoly0 (LinearEquiv.refl K _)).trans (TensorProduct.lid K _)

/-- Tensor-product monomial-exterior basis of `KoszulSubTerm K m w r b`. -/
private noncomputable def koszulSubBasis (m w r b : ℕ) :
    Basis ({α : Fin (m + w) → Fin (r - b + 1) // ∑ i : Fin (m + w), (α i).1 = r - b} ×
      Set.powersetCard (Fin m) b) K (KoszulSubTerm K m w r b) :=
  (polyDegBasis K (m + w) (r - b)).tensorProduct ((Pi.basisFun K (Fin m)).exteriorPower b)

private lemma koszulSubBasis_apply (m w r b : ℕ)
    (α : {α : Fin (m + w) → Fin (r - b + 1) // ∑ i : Fin (m + w), (α i).1 = r - b})
    (S : Set.powersetCard (Fin m) b) :
    koszulSubBasis K m w r b (α, S) =
      polyDegBasis K (m + w) (r - b) α ⊗ₜ[K] (Pi.basisFun K (Fin m)).exteriorPower b S :=
  Basis.tensorProduct_apply _ _ α S

private def koszulSubAddOne {m w r b : ℕ} (hbr : b < r)
    (α : {α : Fin (m + w) → Fin (r - (b + 1) + 1) // ∑ i : Fin (m + w), (α i).1 = r - (b + 1)})
    (j : Fin (m + w)) :
    {β : Fin (m + w) → Fin (r - b + 1) // ∑ i : Fin (m + w), (β i).1 = r - b} :=
  ⟨fun i ↦ ⟨(α.1 i).1 + if i = j then 1 else 0, by
      have hle : (α.1 i).1 ≤ ∑ l : Fin (m + w), (α.1 l).1 :=
        Finset.single_le_sum (f := fun l : Fin (m + w) ↦ (α.1 l).1) (fun _ _ ↦ Nat.zero_le _)
          (Finset.mem_univ i)
      rw [α.2] at hle; split_ifs <;> omega⟩, by
    simp only [Finset.sum_add_distrib, α.2, Finset.sum_boole, Finset.filter_eq',
      Finset.mem_univ, ↓reduceIte, Finset.card_singleton, Nat.cast_one]
    omega⟩

private def koszulSubSubOne {m w r b : ℕ} (hbr : b < r)
    (α : {α : Fin (m + w) → Fin (r - b + 1) // ∑ i : Fin (m + w), (α i).1 = r - b})
    (j : Fin (m + w)) (hj : 0 < (α.1 j).1) :
    {β : Fin (m + w) → Fin (r - (b + 1) + 1) // ∑ i : Fin (m + w), (β i).1 = r - (b + 1)} :=
  ⟨fun i ↦ ⟨(α.1 i).1 - if i = j then 1 else 0, by
      by_cases hi : i = j
      · subst hi; simp only [↓reduceIte]
        have h1 : (α.1 i).1 ≤ ∑ l : Fin (m + w), (α.1 l).1 :=
          Finset.single_le_sum (f := fun l : Fin (m + w) ↦ (α.1 l).1) (fun _ _ ↦ Nat.zero_le _)
            (Finset.mem_univ i)
        rw [α.2] at h1; omega
      · simp only [hi, ↓reduceIte, Nat.sub_zero]
        have h1 : (α.1 i).1 + (α.1 j).1 ≤ ∑ l : Fin (m + w), (α.1 l).1 := by
          rw [← Finset.add_sum_erase (f := fun l : Fin (m + w) ↦ (α.1 l).1) _ (Finset.mem_univ j),
            add_comm]
          have h2 : (α.1 i).1 ≤ ∑ l ∈ Finset.univ.erase j, (α.1 l).1 :=
            Finset.single_le_sum (f := fun l : Fin (m + w) ↦ (α.1 l).1) (fun _ _ ↦ Nat.zero_le _)
              (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩)
          omega
        rw [α.2] at h1; omega⟩, by
    rw [← Finset.add_sum_erase (f := fun i : Fin (m + w) ↦ (α.1 i).1 - if i = j then 1 else 0)
      _ (Finset.mem_univ j)]
    simp only [↓reduceIte]
    have hrest : ∑ i ∈ Finset.univ.erase j, ((α.1 i).1 - if i = j then 1 else 0) =
        ∑ i ∈ Finset.univ.erase j, (α.1 i).1 :=
      Finset.sum_congr rfl fun i hi ↦ by simp [Finset.ne_of_mem_erase hi]
    rw [hrest]
    have htot := α.2
    rw [← Finset.add_sum_erase (s := Finset.univ) (f := fun i : Fin (m + w) ↦ (α.1 i).1)
      (Finset.mem_univ j)] at htot
    omega⟩

private def koszulSubMultiDeg {m w r b : ℕ}
    (α : {α : Fin (m + w) → Fin (r - b + 1) // ∑ i : Fin (m + w), (α i).1 = r - b})
    (S : Set.powersetCard (Fin m) b) (i : Fin m) : ℕ :=
  (α.1 (Fin.castAdd w i)).1 + if i ∈ S.1 then 1 else 0

private lemma koszulSubMultiDeg_addOne_erase {m w r b : ℕ} (hbr : b < r)
    (α : {α : Fin (m + w) → Fin (r - (b + 1) + 1) // ∑ i : Fin (m + w), (α i).1 = r - (b + 1)})
    (S : Set.powersetCard (Fin m) (b + 1)) {x : Fin m} (hx : x ∈ S.1) (i : Fin m) :
    koszulSubMultiDeg (koszulSubAddOne hbr α (Fin.castAdd w x)) (powersetErase S hx) i =
      koszulSubMultiDeg α S i := by
  simp only [koszulSubMultiDeg, koszulSubAddOne, powersetErase, Finset.mem_erase]
  by_cases hi : i = x
  · subst hi; simp [hx]
  · have hne : Fin.castAdd w i ≠ Fin.castAdd w x := fun h ↦
      hi (Fin.ext (by simpa using congrArg Fin.val h))
    simp [hi, hne]

private lemma koszulSubSupp_nonempty_of_pos {m w r b : ℕ} (hb : 1 ≤ b)
    (α : {α : Fin (m + w) → Fin (r - b + 1) // ∑ i : Fin (m + w), (α i).1 = r - b})
    (S : Set.powersetCard (Fin m) b) :
    (Finset.univ.filter fun i : Fin m ↦ 0 < koszulSubMultiDeg α S i).Nonempty := by
  have hcard : 0 < S.1.card := by rw [powersetCard_card S]; omega
  obtain ⟨x, hx⟩ := Finset.card_pos.mp hcard
  exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, by
    simp only [koszulSubMultiDeg, hx, ↓reduceIte]; omega⟩⟩

private lemma koszulSubDiff_tmul_ιMulti_succ (m w r b : ℕ) (hbr : b < r)
    (f : PolyDeg K (m + w) (r - (b + 1))) (v : Fin (b + 1) → (Fin m → K)) :
    koszulSubCongr K (Nat.add_sub_cancel b 1)
      (koszulSubDiff K m w r (b + 1) (Nat.succ_le_succ (Nat.zero_le b)) hbr
        (f ⊗ₜ[K] exteriorPower.ιMulti K (b + 1) v)) =
      ∑ i : Fin (b + 1), ((-1 : K) ^ i.1) •
        ((⟨f.1 * (subLinForm K m w (v i)).1, (MvPolynomial.mem_homogeneousSubmodule _ _).mpr <| by
            have h := ((MvPolynomial.mem_homogeneousSubmodule _ _).mp f.2).mul
              ((MvPolynomial.mem_homogeneousSubmodule _ _).mp (subLinForm K m w (v i)).2)
            rwa [show r - (b + 1) + 1 = r - b by omega] at h⟩ : PolyDeg K (m + w) (r - b)) ⊗ₜ[K]
          exteriorPower.ιMulti K b (v ∘ i.succAbove)) := by
  simp only [koszulSubDiff, TensorProduct.lift.tmul, LinearMap.coe_mk, AddHom.coe_mk,
    LinearMap.comp_apply, LinearEquiv.coe_coe]
  rw [exteriorPower_ofEq_ιMulti (Nat.sub_add_cancel (Nat.succ_le_succ (Nat.zero_le b))).symm,
    extContractTensor_ιMulti]
  let L : ((⋀[K]^(b + 1 - 1) (Fin m → K)) ⊗[K] PolyDeg K (m + w) 1) →ₗ[K]
      KoszulSubTerm K m w r b :=
    (koszulSubCongr K (Nat.add_sub_cancel b 1)).toLinearMap.comp
      ((TensorProduct.map
        (LinearEquiv.ofEq (MvPolynomial.homogeneousSubmodule (Fin (m + w)) K (r - (b + 1) + 1))
          (MvPolynomial.homogeneousSubmodule (Fin (m + w)) K (r - (b + 1 - 1)))
          (congrArg (MvPolynomial.homogeneousSubmodule (Fin (m + w)) K) (by omega))).toLinearMap
        LinearMap.id).comp
      ((TensorProduct.comm K _ _).toLinearMap.comp
        (TensorProduct.map LinearMap.id (polyDegMul K (m + w) (r - (b + 1)) 1 f))))
  change L _ = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul]; congr 1

private lemma koszulSubDiff_basis_succ (m w r b : ℕ) (hbr : b < r)
    (α : {α : Fin (m + w) → Fin (r - (b + 1) + 1) // ∑ i : Fin (m + w), (α i).1 = r - (b + 1)})
    (S : Set.powersetCard (Fin m) (b + 1)) :
    let eS := Set.powersetCard.ofFinEmbEquiv.symm S
    koszulSubCongr K (Nat.add_sub_cancel b 1)
      (koszulSubDiff K m w r (b + 1) (Nat.succ_le_succ (Nat.zero_le b)) hbr
        (koszulSubBasis K m w r (b + 1) (α, S))) =
      ∑ t : Fin (b + 1), ((-1 : K) ^ t.1) •
        koszulSubBasis K m w r b
          (koszulSubAddOne hbr α (Fin.castAdd w (eS t)), powersetErase S (orderEmb_mem S t)) := by
  intro eS
  rw [koszulSubBasis_apply, exteriorPower.basis_apply, exteriorPower.ιMulti_family,
    koszulSubDiff_tmul_ιMulti_succ K m w r b hbr]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  congr 1
  rw [koszulSubBasis_apply]
  have hext : exteriorPower.ιMulti K b ((Pi.basisFun K (Fin m) ∘ eS) ∘ t.succAbove) =
      (Pi.basisFun K (Fin m)).exteriorPower b (powersetErase S (orderEmb_mem S t)) := by
    dsimp only [eS]
    simpa [Function.comp_def, Pi.basisFun_apply] using extBasis_erase_eq (K := K) S t
  rw [hext]
  refine congrArg (· ⊗ₜ[K] _) ?_
  apply Subtype.ext
  change (polyDegBasis K (m + w) (r - (b + 1)) α).1 *
      (subLinForm K m w (Pi.basisFun K (Fin m) (eS t))).1 =
    (polyDegBasis K (m + w) (r - b) (koszulSubAddOne hbr α (Fin.castAdd w (eS t)))).1
  rw [polyDegBasis_val, polyDegBasis_val]
  have hsubSingle : subIncl K m w (Pi.single (eS t) (1 : K)) =
      Pi.single (Fin.castAdd w (eS t)) (1 : K) := by
    funext i
    simp only [subIncl, LinearMap.coe_mk, AddHom.coe_mk, Pi.single_apply]
    by_cases h1 : i.1 < m
    · simp only [h1, ↓reduceDIte]
      have heq : (⟨i.1, h1⟩ : Fin m) = eS t ↔ i = Fin.castAdd w (eS t) := by
        constructor <;> intro h <;> apply Fin.ext <;>
          have := congrArg Fin.val h <;> dsimp at * <;> omega
      simp [heq]
    · have hne : i ≠ Fin.castAdd w (eS t) := fun h ↦ by
        have := congrArg Fin.val h; simp at this; omega
      simp [h1, hne]
  have hlinX : (subLinForm K m w (Pi.basisFun K (Fin m) (eS t))).1 =
      MvPolynomial.X (Fin.castAdd w (eS t)) := by
    simp only [subLinForm, LinearMap.comp_apply, Pi.basisFun_apply, hsubSingle, linForm,
      LinearMap.coe_mk, AddHom.coe_mk]
    rw [Finset.sum_eq_single (Fin.castAdd w (eS t))]
    · simp
    · intro l _ hl; simp [Pi.single_eq_of_ne hl]
    · intro h; exact (h (Finset.mem_univ _)).elim
  rw [hlinX, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul]
  have hexp :
      (Finsupp.equivFunOnFinite.symm fun i : Fin (m + w) ↦ (α.1 i).1) +
        Finsupp.single (Fin.castAdd w (eS t)) 1 =
      Finsupp.equivFunOnFinite.symm fun i : Fin (m + w) ↦
        ((koszulSubAddOne hbr α (Fin.castAdd w (eS t))).1 i).1 := by
    ext i; simp [koszulSubAddOne, Finsupp.single_apply, eq_comm]
  rw [hexp]

private lemma koszulSubDiff_sq (m w r b : ℕ) (hb : 1 ≤ b) (hbr : b < r) :
    (koszulSubDiff K m w r b hb (le_of_lt hbr)).comp
      ((koszulSubCongr K (Nat.add_sub_cancel b 1)).toLinearMap.comp
        (koszulSubDiff K m w r (b + 1) (by omega) hbr)) = 0 := by
  obtain ⟨k, rfl⟩ : ∃ k, b = k + 1 := ⟨b - 1, (Nat.sub_add_cancel hb).symm⟩
  suffices h : (koszulSubCongr K (Nat.add_sub_cancel k 1)).toLinearMap.comp
      ((koszulSubDiff K m w r (k + 1) hb (le_of_lt hbr)).comp
        ((koszulSubCongr K (Nat.add_sub_cancel (k + 1) 1)).toLinearMap.comp
          (koszulSubDiff K m w r (k + 1 + 1) (by omega) hbr))) = 0 by
    apply LinearMap.ext; intro x
    apply (koszulSubCongr K (Nat.add_sub_cancel k 1)).injective
    simpa [LinearMap.comp_apply] using LinearMap.congr_fun h x
  apply TensorProduct.ext'; intro f ω
  let L : (⋀[K]^(k + 2) (Fin m → K)) →ₗ[K] KoszulSubTerm K m w r k :=
    ((koszulSubCongr K (Nat.add_sub_cancel k 1)).toLinearMap.comp
      ((koszulSubDiff K m w r (k + 1) hb (le_of_lt hbr)).comp
        ((koszulSubCongr K (Nat.add_sub_cancel (k + 1) 1)).toLinearMap.comp
          (koszulSubDiff K m w r (k + 1 + 1) (by omega) hbr)))).comp
      (TensorProduct.mk K _ _ f)
  suffices hL : L = 0 from LinearMap.congr_fun hL ω
  apply ((Pi.basisFun K (Fin m)).exteriorPower (k + 2)).ext; intro S
  rw [exteriorPower.basis_apply, exteriorPower.ιMulti_family]
  set v : Fin (k + 2) → (Fin m → K) := Pi.basisFun K (Fin m) ∘ Set.powersetCard.ofFinEmbEquiv.symm S
  simp only [L, LinearMap.comp_apply, TensorProduct.mk_apply, LinearEquiv.coe_coe,
    LinearMap.zero_apply]
  rw [koszulSubDiff_tmul_ιMulti_succ K m w r (k + 1) hbr f v, map_sum, map_sum]
  have hterm : ∀ i : Fin (k + 2),
      koszulSubCongr K (Nat.add_sub_cancel k 1)
        (koszulSubDiff K m w r (k + 1) hb (le_of_lt hbr)
          (((-1 : K) ^ i.1) •
            ((⟨f.1 * (subLinForm K m w (v i)).1, (MvPolynomial.mem_homogeneousSubmodule _ _).mpr <|
              by
                have h := ((MvPolynomial.mem_homogeneousSubmodule _ _).mp f.2).mul
                  ((MvPolynomial.mem_homogeneousSubmodule _ _).mp (subLinForm K m w (v i)).2)
                rwa [show r - (k + 2) + 1 = r - (k + 1) by omega] at h⟩ :
              PolyDeg K (m + w) (r - (k + 1))) ⊗ₜ[K]
            exteriorPower.ιMulti K (k + 1) (v ∘ i.succAbove)))) =
      ∑ j : Fin (k + 1), ((-1 : K) ^ (i.1 + j.1)) •
        ((⟨f.1 * (subLinForm K m w (v i)).1 * (subLinForm K m w (v (i.succAbove j))).1,
            (MvPolynomial.mem_homogeneousSubmodule _ _).mpr <| by
              have h1 := ((MvPolynomial.mem_homogeneousSubmodule _ _).mp f.2).mul
                ((MvPolynomial.mem_homogeneousSubmodule _ _).mp (subLinForm K m w (v i)).2)
              have h2 := h1.mul ((MvPolynomial.mem_homogeneousSubmodule _ _).mp
                (subLinForm K m w (v (i.succAbove j))).2)
              rwa [show r - (k + 2) + 1 + 1 = r - k by omega] at h2⟩ :
            PolyDeg K (m + w) (r - k)) ⊗ₜ[K]
          exteriorPower.ιMulti K k ((v ∘ i.succAbove) ∘ j.succAbove)) := fun i ↦ by
    rw [map_smul, map_smul, koszulSubDiff_tmul_ιMulti_succ K m w r k (le_of_lt hbr),
      Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [smul_smul, ← pow_add]; rfl
  simp_rw [hterm]
  let g (i : Fin (k + 2)) (j : Fin (k + 1)) : KoszulSubTerm K m w r k :=
    ((-1 : K) ^ (i.1 + j.1)) •
      ((⟨f.1 * (subLinForm K m w (v i)).1 * (subLinForm K m w (v (i.succAbove j))).1,
          (MvPolynomial.mem_homogeneousSubmodule _ _).mpr <| by
            have h1 := ((MvPolynomial.mem_homogeneousSubmodule _ _).mp f.2).mul
              ((MvPolynomial.mem_homogeneousSubmodule _ _).mp (subLinForm K m w (v i)).2)
            have h2 := h1.mul ((MvPolynomial.mem_homogeneousSubmodule _ _).mp
              (subLinForm K m w (v (i.succAbove j))).2)
            rwa [show r - (k + 2) + 1 + 1 = r - k by omega] at h2⟩ :
          PolyDeg K (m + w) (r - k)) ⊗ₜ[K]
        exteriorPower.ιMulti K k ((v ∘ i.succAbove) ∘ j.succAbove))
  change ∑ i : Fin (k + 2), ∑ j : Fin (k + 1), g i j = 0
  rw [← Fintype.sum_prod_type']
  let S₁ := Finset.univ.filter fun p : Fin (k + 2) × Fin (k + 1) ↦ p.1.1 ≤ p.2.1
  let S₂ := Finset.univ.filter fun p : Fin (k + 2) × Fin (k + 1) ↦ p.2.1 < p.1.1
  have hpart : (Finset.univ : Finset (Fin (k + 2) × Fin (k + 1))) = S₁ ∪ S₂ := by
    ext p; simp only [S₁, S₂, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun _ ↦ le_or_gt p.1.1 p.2.1, fun _ ↦ trivial⟩
  have hdisj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [S₁, S₂, Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
    omega
  rw [hpart, Finset.sum_union hdisj]
  have hbij : ∑ p ∈ S₁, g p.1 p.2 = ∑ p ∈ S₂, (-1 : K) • g p.1 p.2 := by
    refine Finset.sum_bij
      (fun p hp ↦ (p.2.succ, ⟨p.1.1, by
        have hle : p.1.1 ≤ p.2.1 := (Finset.mem_filter.mp hp).2
        have hlt : p.2.1 < k + 1 := p.2.2
        omega⟩)) ?_ ?_ ?_ ?_
    · intro p hp
      have hle : p.1.1 ≤ p.2.1 := (Finset.mem_filter.mp hp).2
      simp only [S₂, Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_succ]
      change p.1.1 < p.2.1 + 1; omega
    · intro p₁ hp₁ p₂ hp₂ hEq
      have h2 : p₁.2 = p₂.2 := Fin.succ_injective _ (congrArg Prod.fst hEq)
      have h1 : p₁.1 = p₂.1 := Fin.ext (congrArg (fun q ↦ q.2.1) hEq)
      exact Prod.ext h1 h2
    · intro q hq
      have hlt : q.2.1 < q.1.1 := (Finset.mem_filter.mp hq).2
      have hpos : 0 < q.1.1 := by omega
      refine ⟨(⟨q.2.1, by omega⟩, ⟨q.1.1 - 1, by have := q.1.2; omega⟩), ?_, ?_⟩
      · simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and]; omega
      · exact Prod.ext (Fin.ext (by simp; omega)) (Fin.ext rfl)
    · intro p hp
      have hle : p.1.1 ≤ p.2.1 := (Finset.mem_filter.mp hp).2
      let i' : Fin (k + 1) := ⟨p.1.1, by have := p.2.2; omega⟩
      have hsucc1 : p.1.succAbove p.2 = p.2.succ :=
        Fin.succAbove_of_le_castSucc p.1 p.2 (by exact hle)
      have hsucc2 : p.2.succ.succAbove i' = p.1 := by
        rw [Fin.succAbove_of_castSucc_lt p.2.succ i' (by change p.1.1 < p.2.1 + 1; omega)]
        exact Fin.ext rfl
      have hcomp : (p.1.succAbove ∘ p.2.succAbove) = (p.2.succ.succAbove ∘ i'.succAbove) := by
        funext t
        apply Fin.ext
        simp only [Function.comp_apply, Fin.succAbove]
        split_ifs with h1 h2 h3 h4 h5 h6 h7 <;>
          simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ, i'] at * <;> omega
      dsimp only [g]
      have hhext : ((v ∘ p.1.succAbove) ∘ p.2.succAbove) =
          ((v ∘ p.2.succ.succAbove) ∘ i'.succAbove) := by
        change v ∘ (p.1.succAbove ∘ p.2.succAbove) = v ∘ (p.2.succ.succAbove ∘ i'.succAbove)
        rw [hcomp]
      rw [smul_smul]
      congr 1
      · have hexp : p.2.succ.1 + i'.1 = (p.1.1 + p.2.1) + 1 := by simp [i']; omega
        rw [hexp, pow_succ]; ring
      · congr 1
        · apply Subtype.ext; dsimp only; rw [hsucc1, hsucc2, mul_right_comm]
        · rw [hhext]
  rw [hbij, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun p _ ↦ ?_
  calc (-1 : K) • g p.1 p.2 + g p.1 p.2
      = (-1 : K) • g p.1 p.2 + (1 : K) • g p.1 p.2 := by rw [one_smul]
    _ = ((-1 : K) + 1) • g p.1 p.2 := (add_smul (-1 : K) 1 _).symm
    _ = 0 := by rw [neg_add_cancel, zero_smul]

private noncomputable def koszulSubHomotopy (m w r b : ℕ) (hbr : b < r) :
    KoszulSubTerm K m w r b →ₗ[K] KoszulSubTerm K m w r (b + 1) :=
  (koszulSubBasis K m w r b).constr K fun ⟨α, S⟩ ↦
    if hne : (Finset.univ.filter fun i : Fin m ↦ 0 < koszulSubMultiDeg α S i).Nonempty then
      let i₀ := (Finset.univ.filter fun i : Fin m ↦ 0 < koszulSubMultiDeg α S i).min' hne
      if hmem : i₀ ∈ S.1 then 0
      else
        have hpos : 0 < (α.1 (Fin.castAdd w i₀)).1 := by
          have hm := Finset.min'_mem _ hne
          rw [Finset.mem_filter] at hm
          have h0 : 0 < (α.1 (Fin.castAdd w i₀)).1 + if i₀ ∈ S.1 then 1 else 0 := hm.2
          simp only [hmem, ↓reduceIte, add_zero] at h0
          exact h0
        koszulSubBasis K m w r (b + 1)
          (koszulSubSubOne hbr α (Fin.castAdd w i₀) hpos, powersetInsert S hmem)
    else 0

private lemma koszulSubHomotopy_basis_of_mem {m w r b : ℕ} (hbr : b < r)
    (α : {α : Fin (m + w) → Fin (r - b + 1) // ∑ i : Fin (m + w), (α i).1 = r - b})
    (S : Set.powersetCard (Fin m) b)
    (hne : (Finset.univ.filter fun i : Fin m ↦ 0 < koszulSubMultiDeg α S i).Nonempty)
    {i₀ : Fin m}
    (hi₀ : (Finset.univ.filter fun i : Fin m ↦ 0 < koszulSubMultiDeg α S i).min' hne = i₀)
    (hmem : i₀ ∈ S.1) :
    koszulSubHomotopy K m w r b hbr (koszulSubBasis K m w r b (α, S)) = 0 := by
  rw [koszulSubHomotopy, Basis.constr_basis]
  have hmem' : (Finset.univ.filter fun i : Fin m ↦ 0 < koszulSubMultiDeg α S i).min' hne ∈ S.1 :=
    hi₀ ▸ hmem
  simp only [hne, ↓reduceDIte, hmem']

private lemma koszulSubHomotopy_basis_of_notMem {m w r b : ℕ} (hbr : b < r)
    (α : {α : Fin (m + w) → Fin (r - b + 1) // ∑ i : Fin (m + w), (α i).1 = r - b})
    (S : Set.powersetCard (Fin m) b)
    (hne : (Finset.univ.filter fun i : Fin m ↦ 0 < koszulSubMultiDeg α S i).Nonempty)
    {i₀ : Fin m}
    (hi₀ : (Finset.univ.filter fun i : Fin m ↦ 0 < koszulSubMultiDeg α S i).min' hne = i₀)
    (hnot : i₀ ∉ S.1) (hpos : 0 < (α.1 (Fin.castAdd w i₀)).1) :
    koszulSubHomotopy K m w r b hbr (koszulSubBasis K m w r b (α, S)) =
      koszulSubBasis K m w r (b + 1)
        (koszulSubSubOne hbr α (Fin.castAdd w i₀) hpos, powersetInsert S hnot) := by
  rw [koszulSubHomotopy, Basis.constr_basis]
  have hnot' : (Finset.univ.filter fun i : Fin m ↦ 0 < koszulSubMultiDeg α S i).min' hne ∉ S.1 :=
    hi₀ ▸ hnot
  simp only [hne, ↓reduceDIte, hnot']
  congr 1; apply Prod.ext
  · apply Subtype.ext; funext i; apply Fin.ext; simp [koszulSubSubOne, hi₀]
  · apply Subtype.ext; simp [powersetInsert, hi₀]

private lemma koszulSubMultiDeg_min_congr {m w r b₁ b₂ : ℕ}
    (α₁ : {α : Fin (m + w) → Fin (r - b₁ + 1) // ∑ i : Fin (m + w), (α i).1 = r - b₁})
    (S₁ : Set.powersetCard (Fin m) b₁)
    (α₂ : {α : Fin (m + w) → Fin (r - b₂ + 1) // ∑ i : Fin (m + w), (α i).1 = r - b₂})
    (S₂ : Set.powersetCard (Fin m) b₂)
    (hne₁ : (Finset.univ.filter fun i : Fin m ↦ 0 < koszulSubMultiDeg α₁ S₁ i).Nonempty)
    (hne₂ : (Finset.univ.filter fun i : Fin m ↦ 0 < koszulSubMultiDeg α₂ S₂ i).Nonempty)
    (heq : ∀ i, koszulSubMultiDeg α₁ S₁ i = koszulSubMultiDeg α₂ S₂ i) :
    (Finset.univ.filter fun i : Fin m ↦ 0 < koszulSubMultiDeg α₁ S₁ i).min' hne₁ =
      (Finset.univ.filter fun i : Fin m ↦ 0 < koszulSubMultiDeg α₂ S₂ i).min' hne₂ := by
  congr 1; ext i; simp [heq i]

/-- **Exactness and equivariance of the degree-`r` Koszul complex of
`0 → K^m → K^(m+w) → K^w → 0`**:
valid in every characteristic for every `r ≥ 1`. -/
theorem koszulSub_exact {m w r : ℕ} (hr : 1 ≤ r)
    (uB : Module.End K (Fin (m + w) → K)) (uA : Module.End K (Fin m → K))
    (uC : Module.End K (Fin w → K))
    (hAB : ∀ v, uB (subIncl K m w v) = subIncl K m w (uA v))
    (hBC : ∀ v, quotProj K m w (uB v) = uC (quotProj K m w v)) :
    (∀ b (hb : 1 ≤ b) (hbr : b ≤ r) x,
      koszulSubDiff K m w r b hb hbr (koszulSubAct K uB uA r b x) =
        koszulSubAct K uB uA r (b - 1) (koszulSubDiff K m w r b hb hbr x)) ∧
    (∀ f, polyDegQuot K m w r (polyDegAct K uB r f) =
      polyDegAct K uC r (polyDegQuot K m w r f)) ∧
    Function.Surjective (polyDegQuot K m w r) ∧
    (LinearMap.ker (polyDegQuot K m w r) =
      LinearMap.range ((koszulSubZeroEquiv K m w r).toLinearMap.comp
        (koszulSubDiff K m w r 1 le_rfl hr))) ∧
    (∀ b (hb : 1 ≤ b) (hbr : b < r),
      LinearMap.ker (koszulSubDiff K m w r b hb (le_of_lt hbr)) =
        LinearMap.range ((koszulSubCongr K (Nat.add_sub_cancel b 1)).toLinearMap.comp
          (koszulSubDiff K m w r (b + 1) (by omega) hbr))) ∧
    (LinearMap.ker (koszulSubDiff K m w r r hr le_rfl) = ⊥) := by
  have hequiv_diff : ∀ b (hb : 1 ≤ b) (hbr : b ≤ r) x,
      koszulSubDiff K m w r b hb hbr (koszulSubAct K uB uA r b x) =
        koszulSubAct K uB uA r (b - 1) (koszulSubDiff K m w r b hb hbr x) := by
    intro b hb hbr x
    obtain ⟨k, rfl⟩ : ∃ k, b = k + 1 := ⟨b - 1, (Nat.sub_add_cancel hb).symm⟩
    suffices h : koszulSubCongr K (Nat.add_sub_cancel k 1)
        (koszulSubDiff K m w r (k + 1) hb hbr (koszulSubAct K uB uA r (k + 1) x)) =
        koszulSubCongr K (Nat.add_sub_cancel k 1)
          (koszulSubAct K uB uA r (k + 1 - 1) (koszulSubDiff K m w r (k + 1) hb hbr x)) from
      (koszulSubCongr K (Nat.add_sub_cancel k 1)).injective h
    have hlin : ((koszulSubCongr K (Nat.add_sub_cancel k 1)).toLinearMap.comp
        ((koszulSubDiff K m w r (k + 1) hb hbr).comp (koszulSubAct K uB uA r (k + 1)))) =
        ((koszulSubCongr K (Nat.add_sub_cancel k 1)).toLinearMap.comp
          ((koszulSubAct K uB uA r (k + 1 - 1)).comp
            (koszulSubDiff K m w r (k + 1) hb hbr))) := by
      apply TensorProduct.ext'; intro f ω
      let L₁ : (⋀[K]^(k + 1) (Fin m → K)) →ₗ[K] KoszulSubTerm K m w r k :=
        ((koszulSubCongr K (Nat.add_sub_cancel k 1)).toLinearMap.comp
          ((koszulSubDiff K m w r (k + 1) hb hbr).comp (koszulSubAct K uB uA r (k + 1)))).comp
          (TensorProduct.mk K _ _ f)
      let L₂ : (⋀[K]^(k + 1) (Fin m → K)) →ₗ[K] KoszulSubTerm K m w r k :=
        ((koszulSubCongr K (Nat.add_sub_cancel k 1)).toLinearMap.comp
          ((koszulSubAct K uB uA r (k + 1 - 1)).comp
            (koszulSubDiff K m w r (k + 1) hb hbr))).comp
          (TensorProduct.mk K _ _ f)
      have hL : L₁ = L₂ := by
        apply ((Pi.basisFun K (Fin m)).exteriorPower (k + 1)).ext; intro S
        rw [exteriorPower.basis_apply, exteriorPower.ιMulti_family]
        set v : Fin (k + 1) → (Fin m → K) :=
          Pi.basisFun K (Fin m) ∘ Set.powersetCard.ofFinEmbEquiv.symm S
        have hcomm : ∀ z : KoszulSubTerm K m w r (k + 1 - 1),
            koszulSubCongr K (Nat.add_sub_cancel k 1) (koszulSubAct K uB uA r (k + 1 - 1) z) =
              koszulSubAct K uB uA r k (koszulSubCongr K (Nat.add_sub_cancel k 1) z) :=
          fun _ ↦ rfl
        simp only [L₁, L₂, LinearMap.comp_apply, TensorProduct.mk_apply, LinearEquiv.coe_coe,
          hcomm]
        change koszulSubCongr K (Nat.add_sub_cancel k 1)
            (koszulSubDiff K m w r (k + 1) hb hbr
              (polyDegAct K uB (r - (k + 1)) f ⊗ₜ[K]
                extMap (k + 1) uA (exteriorPower.ιMulti K (k + 1) v))) =
          koszulSubAct K uB uA r k (koszulSubCongr K (Nat.add_sub_cancel k 1)
            (koszulSubDiff K m w r (k + 1) hb hbr (f ⊗ₜ[K] exteriorPower.ιMulti K (k + 1) v)))
        rw [extMap, exteriorPower.map_apply_ιMulti, koszulSubDiff_tmul_ιMulti_succ K m w r k hbr,
          koszulSubDiff_tmul_ιMulti_succ K m w r k hbr, map_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [map_smul]; congr 1
        simp only [koszulSubAct, TensorProduct.map_tmul, extMap, exteriorPower.map_apply_ιMulti,
          Function.comp_apply]
        congr 1; apply Subtype.ext
        change (polyAct K uB f.1) * (subLinForm K m w (uA (v i))).1 =
          polyAct K uB (f.1 * (subLinForm K m w (v i)).1)
        rw [map_mul, subLinForm, LinearMap.comp_apply, LinearMap.comp_apply, polyAct_linForm, hAB]
      exact LinearMap.congr_fun hL ω
    exact LinearMap.congr_fun hlin x
  have hequiv_quot : ∀ f, polyDegQuot K m w r (polyDegAct K uB r f) =
      polyDegAct K uC r (polyDegQuot K m w r f) := by
    intro f; apply Subtype.ext
    change (polyQuotAlgHom K m w).comp (polyAct K uB) f.1 =
      (polyAct K uC).comp (polyQuotAlgHom K m w) f.1
    refine AlgHom.congr_fun ?_ f.1
    apply MvPolynomial.algHom_ext; intro i
    simp only [AlgHom.comp_apply, polyAct, polyQuotAlgHom, MvPolynomial.aeval_X, map_sum, map_smul]
    rw [Fin.sum_univ_add]
    have hleft0 : (∑ j : Fin m, uB (Pi.single i 1) (Fin.castAdd w j) •
        if h : m ≤ (Fin.castAdd w j).1 then
          (MvPolynomial.X ⟨(Fin.castAdd w j).1 - m, by omega⟩ : MvPolynomial (Fin w) K)
        else 0) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by simp
    rw [hleft0, zero_add]
    have hright : (∑ j : Fin w, uB (Pi.single i 1) (Fin.natAdd m j) •
        if h : m ≤ (Fin.natAdd m j).1 then
          (MvPolynomial.X ⟨(Fin.natAdd m j).1 - m, by omega⟩ : MvPolynomial (Fin w) K)
        else 0) =
      ∑ j : Fin w, uC (quotProj K m w (Pi.single i 1)) j • MvPolynomial.X j := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hge : m ≤ (Fin.natAdd m j).1 := by simp
      simp only [hge, ↓reduceDIte]
      have hidx : (⟨(Fin.natAdd m j).1 - m, by omega⟩ : Fin w) = j := Fin.ext (by simp)
      rw [hidx, ← hBC (Pi.single i 1)]
      rfl
    rw [hright]
    split_ifs with hi
    · simp only [MvPolynomial.aeval_X]
      have hq : quotProj K m w (Pi.single i (1 : K)) = Pi.single ⟨i.1 - m, by omega⟩ 1 := by
        funext k
        simp only [quotProj, LinearMap.coe_mk, AddHom.coe_mk, Pi.single_apply]
        have heq : (⟨m + k.1, by omega⟩ : Fin (m + w)) = i ↔ k = ⟨i.1 - m, by omega⟩ := by
          constructor <;> intro h <;> apply Fin.ext <;>
            have := congrArg Fin.val h <;> dsimp at * <;> omega
        simp [heq]
      rw [hq]
    · simp only [map_zero]
      have hq : quotProj K m w (Pi.single i (1 : K)) = 0 := by
        funext k
        simp only [quotProj, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply]
        have hne : (⟨m + k.1, by omega⟩ : Fin (m + w)) ≠ i := fun h ↦ by
          have := congrArg Fin.val h; dsimp at this; omega
        exact Pi.single_eq_of_ne hne 1
      rw [hq, map_zero]
      simp
  have hsurj : Function.Surjective (polyDegQuot K m w r) := by
    intro g
    let liftMap : PolyDeg K w r →ₗ[K] PolyDeg K (m + w) r :=
      (polyDegBasis K w r).constr K fun β ↦
        polyDegBasis K (m + w) r
          ⟨fun i ↦ if h : m ≤ i.1 then β.1 ⟨i.1 - m, by omega⟩ else ⟨0, by omega⟩, by
            rw [Fin.sum_univ_add]
            have h1 : (∑ i : Fin m, (if h : m ≤ (Fin.castAdd w i).1 then
                β.1 ⟨(Fin.castAdd w i).1 - m, by omega⟩ else ⟨0, by omega⟩).1) = 0 :=
              Finset.sum_eq_zero fun i _ ↦ by simp
            have h2 : (∑ j : Fin w, (if h : m ≤ (Fin.natAdd m j).1 then
                β.1 ⟨(Fin.natAdd m j).1 - m, by omega⟩ else ⟨0, by omega⟩).1) =
                ∑ j : Fin w, (β.1 j).1 :=
              Finset.sum_congr rfl fun j _ ↦ by
                have hge : m ≤ (Fin.natAdd m j).1 := by simp
                simp only [hge, ↓reduceDIte]
                congr 2; exact Fin.ext (by simp)
            rw [h1, zero_add, h2, β.2]⟩
    refine ⟨liftMap g, ?_⟩
    suffices hcomp : (polyDegQuot K m w r).comp liftMap = LinearMap.id from
      LinearMap.congr_fun hcomp g
    apply (polyDegBasis K w r).ext; intro β
    simp only [LinearMap.comp_apply, LinearMap.id_apply, liftMap, Basis.constr_basis]
    apply Subtype.ext
    change polyQuotAlgHom K m w (polyDegBasis K (m + w) r _).1 = (polyDegBasis K w r β).1
    rw [polyDegBasis_val, polyDegBasis_val, polyQuotAlgHom_monomial]
    have hall : ∀ i : Fin m,
        (Finsupp.equivFunOnFinite.symm fun t : Fin (m + w) ↦
          (if h : m ≤ t.1 then β.1 ⟨t.1 - m, by omega⟩ else ⟨0, by omega⟩).1)
          (Fin.castAdd w i) = 0 := fun i ↦ by simp
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hall h]
    congr 2; apply Finsupp.ext; intro j
    have hge : m ≤ (Fin.natAdd m j).1 := by simp
    simp only [Finsupp.equivFunOnFinite_symm_apply_apply, hge, ↓reduceDIte]
    congr 2; exact Fin.ext (by simp)
  have hker_quot : LinearMap.ker (polyDegQuot K m w r) =
      LinearMap.range ((koszulSubZeroEquiv K m w r).toLinearMap.comp
        (koszulSubDiff K m w r 1 le_rfl hr)) := by
    apply le_antisymm
    · intro f hf
      rw [LinearMap.mem_ker] at hf
      have hrep : f = ∑ α : {α : Fin (m + w) → Fin (r + 1) // ∑ i, (α i).1 = r},
          ((polyDegBasis K (m + w) r).repr f α) • polyDegBasis K (m + w) r α :=
        ((polyDegBasis K (m + w) r).sum_repr f).symm
      have hzero_pure : ∀ α : {α : Fin (m + w) → Fin (r + 1) // ∑ i, (α i).1 = r},
          (∀ i : Fin m, (α.1 (Fin.castAdd w i)).1 = 0) →
          (polyDegBasis K (m + w) r).repr f α = 0 := by
        intro α hα
        let β : {β : Fin w → Fin (r + 1) // ∑ j, (β j).1 = r} :=
          ⟨fun j ↦ α.1 (Fin.natAdd m j), by
            have hs := α.2
            rw [Fin.sum_univ_add] at hs
            have h0 : ∑ i : Fin m, (α.1 (Fin.castAdd w i)).1 = 0 :=
              Finset.sum_eq_zero fun i _ ↦ hα i
            dsimp only; omega⟩
        have hq_sum := congrArg (polyDegQuot K m w r) hrep
        rw [hf, map_sum] at hq_sum
        have hcoeff := congrArg (fun g ↦ (polyDegBasis K w r).repr g β) hq_sum
        rw [map_zero, Finsupp.zero_apply, map_sum, Finsupp.finsetSum_apply] at hcoeff
        have hterm : ∀ α' : {α : Fin (m + w) → Fin (r + 1) // ∑ i, (α i).1 = r},
            ((polyDegBasis K w r).repr
              (polyDegQuot K m w r
                ((polyDegBasis K (m + w) r).repr f α' • polyDegBasis K (m + w) r α'))) β =
              if α' = α then (polyDegBasis K (m + w) r).repr f α else 0 := fun α' ↦ by
          rw [map_smul, map_smul, Finsupp.smul_apply, smul_eq_mul]
          by_cases hα' : ∀ i : Fin m, (α'.1 (Fin.castAdd w i)).1 = 0
          · let β' : {β : Fin w → Fin (r + 1) // ∑ j, (β j).1 = r} :=
              ⟨fun j ↦ α'.1 (Fin.natAdd m j), by
                have hs := α'.2; rw [Fin.sum_univ_add] at hs
                have h0 : ∑ i : Fin m, (α'.1 (Fin.castAdd w i)).1 = 0 :=
                  Finset.sum_eq_zero fun i _ ↦ hα' i
                dsimp only; omega⟩
            have hqα' : polyDegQuot K m w r (polyDegBasis K (m + w) r α') =
                polyDegBasis K w r β' := Subtype.ext <| by
              change polyQuotAlgHom K m w (polyDegBasis K (m + w) r α').1 =
                (polyDegBasis K w r β').1
              rw [polyDegBasis_val, polyDegBasis_val, polyQuotAlgHom_monomial]
              have hall' : ∀ i : Fin m,
                  (Finsupp.equivFunOnFinite.symm fun t ↦ (α'.1 t).1) (Fin.castAdd w i) = 0 :=
                fun i ↦ by simpa using hα' i
              rw [ite_eq_left_iff.mpr fun h ↦ absurd hall' h]
              congr 1
            rw [hqα', Basis.repr_self, Finsupp.single_apply]
            by_cases heq : α' = α
            · subst heq
              have hβeq : β' = β := rfl
              simp [hβeq]
            · have hβne : β' ≠ β := fun h ↦ by
                apply heq; apply Subtype.ext; funext t
                refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) t
                · exact Fin.ext (by rw [hα' i, hα i])
                · exact congrFun (congrArg Subtype.val h) j
              simp [heq, hβne]
          · have hqα' : polyDegQuot K m w r (polyDegBasis K (m + w) r α') = 0 := Subtype.ext <| by
              change polyQuotAlgHom K m w (polyDegBasis K (m + w) r α').1 = 0
              rw [polyDegBasis_val, polyQuotAlgHom_monomial]
              have hnot : ¬ ∀ i : Fin m,
                  (Finsupp.equivFunOnFinite.symm fun t ↦ (α'.1 t).1) (Fin.castAdd w i) = 0 :=
                fun h ↦ hα' fun i ↦ by simpa using h i
              exact ite_eq_right_iff.mpr fun h ↦ absurd h hnot
            have hne : α' ≠ α := fun h ↦ hα' (h ▸ hα)
            simp [hqα', hne]
        simp_rw [hterm] at hcoeff
        simpa using hcoeff.symm
      rw [hrep]
      refine Submodule.sum_mem _ fun α _ ↦ ?_
      by_cases hα : ∀ i : Fin m, (α.1 (Fin.castAdd w i)).1 = 0
      · rw [hzero_pure α hα, zero_smul]; exact zero_mem _
      · refine Submodule.smul_mem _ _ ?_
        push Not at hα
        obtain ⟨i₁, hi₁⟩ := hα
        let S₀ : Set.powersetCard (Fin m) 0 := ⟨∅, rfl⟩
        have hne : (Finset.univ.filter fun i : Fin m ↦ 0 < koszulSubMultiDeg α S₀ i).Nonempty :=
          ⟨i₁, Finset.mem_filter.mpr ⟨Finset.mem_univ i₁, by
            simp only [koszulSubMultiDeg, S₀, Finset.notMem_empty, ↓reduceIte, add_zero]; omega⟩⟩
        set i₀ := (Finset.univ.filter fun i : Fin m ↦ 0 < koszulSubMultiDeg α S₀ i).min' hne
        have hnot : i₀ ∉ S₀.1 := Finset.notMem_empty i₀
        have hpos : 0 < (α.1 (Fin.castAdd w i₀)).1 := by
          have hm : 0 < koszulSubMultiDeg α S₀ i₀ :=
            (Finset.mem_filter.mp (Finset.min'_mem _ hne)).2
          simp only [koszulSubMultiDeg, S₀, Finset.notMem_empty, ↓reduceIte, add_zero] at hm
          exact hm
        refine ⟨koszulSubHomotopy K m w r 0 hr (koszulSubBasis K m w r 0 (α, S₀)), ?_⟩
        rw [LinearMap.comp_apply, LinearEquiv.coe_coe,
          koszulSubHomotopy_basis_of_notMem K hr α S₀ hne rfl hnot hpos]
        have hdiff := koszulSubDiff_basis_succ K m w r 0 hr
          (koszulSubSubOne hr α (Fin.castAdd w i₀) hpos) (powersetInsert S₀ hnot)
        have hcongr_id : koszulSubCongr K (m := m) (w := w) (r := r) (Nat.add_sub_cancel 0 1) =
            LinearEquiv.refl K _ := rfl
        rw [hcongr_id, LinearEquiv.refl_apply] at hdiff
        rw [hdiff, Fin.sum_univ_one]
        simp only [Fin.val_zero, pow_zero, one_smul]
        have he0 : Set.powersetCard.ofFinEmbEquiv.symm (powersetInsert S₀ hnot) (0 : Fin 1) =
            i₀ := by
          have hm := orderEmb_mem (powersetInsert S₀ hnot) (0 : Fin 1)
          simpa [powersetInsert, S₀] using hm
        have hα_eq : koszulSubAddOne hr (koszulSubSubOne hr α (Fin.castAdd w i₀) hpos)
            (Fin.castAdd w
              (Set.powersetCard.ofFinEmbEquiv.symm (powersetInsert S₀ hnot) (0 : Fin 1))) = α := by
          apply Subtype.ext; funext i; apply Fin.ext
          simp only [koszulSubAddOne, koszulSubSubOne, he0]
          by_cases hi : i = Fin.castAdd w i₀
          · subst hi; simp only [↓reduceIte]; omega
          · simp [hi]
        have hS_eq : powersetErase (powersetInsert S₀ hnot)
            (orderEmb_mem (powersetInsert S₀ hnot) (0 : Fin 1)) = S₀ := by
          apply Subtype.ext
          change (insert i₀ (∅ : Finset (Fin m))).erase
            (Set.powersetCard.ofFinEmbEquiv.symm (powersetInsert S₀ hnot) (0 : Fin 1)) = ∅
          rw [he0]; simp
        rw [hα_eq, hS_eq, koszulSubBasis_apply, koszulSubZeroEquiv]
        simp only [LinearEquiv.trans_apply, TensorProduct.congr_tmul, LinearEquiv.refl_apply,
          TensorProduct.rid_tmul]
        have h0_eq : exteriorPower.zeroEquiv K (Fin m → K)
            ((Pi.basisFun K (Fin m)).exteriorPower 0 S₀) = 1 := by
          rw [exteriorPower.basis_apply, exteriorPower.ιMulti_family]
          exact exteriorPower.zeroEquiv_ιMulti _
        rw [h0_eq, one_smul]; rfl
    · rw [LinearMap.range_le_ker_iff]
      apply (koszulSubBasis K m w r 1).ext; rintro ⟨α, S⟩
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.zero_apply]
      have hdiff := koszulSubDiff_basis_succ K m w r 0 hr α S
      have hcongr_id : koszulSubCongr K (m := m) (w := w) (r := r) (Nat.add_sub_cancel 0 1) =
          LinearEquiv.refl K _ := rfl
      rw [hcongr_id, LinearEquiv.refl_apply] at hdiff
      rw [hdiff, Fin.sum_univ_one]
      simp only [Fin.val_zero, pow_zero, one_smul, koszulSubBasis_apply, koszulSubZeroEquiv,
        LinearEquiv.trans_apply, TensorProduct.congr_tmul, LinearEquiv.refl_apply,
        TensorProduct.rid_tmul]
      rw [map_smul]
      suffices hq0 : polyDegQuot K m w r
          (polyDegBasis K (m + w) (r - 0)
            (koszulSubAddOne hr α (Fin.castAdd w (Set.powersetCard.ofFinEmbEquiv.symm S 0)))) = 0 by
        rw [hq0, smul_zero]
      apply Subtype.ext
      change polyQuotAlgHom K m w (polyDegBasis K (m + w) r _).1 = 0
      rw [polyDegBasis_val, polyQuotAlgHom_monomial]
      have hnot : ¬ ∀ i : Fin m,
          (Finsupp.equivFunOnFinite.symm fun t ↦
            ((koszulSubAddOne hr α
              (Fin.castAdd w (Set.powersetCard.ofFinEmbEquiv.symm S 0))).1 t).1)
            (Fin.castAdd w i) = 0 := by
        intro hall
        have h0 := hall (Set.powersetCard.ofFinEmbEquiv.symm S 0)
        simp [koszulSubAddOne] at h0
      exact ite_eq_right_iff.mpr fun h ↦ absurd h hnot
  have hker_mid : ∀ b (hb : 1 ≤ b) (hbr : b < r),
      LinearMap.ker (koszulSubDiff K m w r b hb (le_of_lt hbr)) =
        LinearMap.range ((koszulSubCongr K (Nat.add_sub_cancel b 1)).toLinearMap.comp
          (koszulSubDiff K m w r (b + 1) (by omega) hbr)) := by
    intro b hb hbr
    have hhom :
        ((koszulSubCongr K (Nat.add_sub_cancel b 1)).toLinearMap.comp
          ((koszulSubDiff K m w r (b + 1) (by omega) hbr).comp
            (koszulSubHomotopy K m w r b hbr))) +
        ((koszulSubCongr K (Nat.sub_add_cancel hb)).toLinearMap.comp
          ((koszulSubHomotopy K m w r (b - 1) (by omega)).comp
            (koszulSubDiff K m w r b hb (le_of_lt hbr)))) = LinearMap.id := by
      obtain ⟨k, rfl⟩ : ∃ k, b = k + 1 := ⟨b - 1, (Nat.sub_add_cancel hb).symm⟩
      apply (koszulSubBasis K m w r (k + 1)).ext; rintro ⟨α, S⟩
      simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.id_apply]
      have hne := koszulSubSupp_nonempty_of_pos hb α S
      set i₀ := (Finset.univ.filter fun i : Fin m ↦ 0 < koszulSubMultiDeg α S i).min' hne
      have hle_S : ∀ x ∈ S.1, i₀ ≤ x := fun x hx ↦
        Finset.min'_le _ x (Finset.mem_filter.mpr ⟨Finset.mem_univ x, by
          simp only [koszulSubMultiDeg, hx, ↓reduceIte]; omega⟩)
      let eS := Set.powersetCard.ofFinEmbEquiv.symm S
      have hdiff_term : koszulSubCongr K (Nat.sub_add_cancel hb)
          (koszulSubHomotopy K m w r (k + 1 - 1) (by omega)
            (koszulSubDiff K m w r (k + 1) hb (le_of_lt hbr)
              (koszulSubBasis K m w r (k + 1) (α, S)))) =
          koszulSubHomotopy K m w r k (by omega)
            (koszulSubCongr K (Nat.add_sub_cancel k 1)
              (koszulSubDiff K m w r (k + 1) hb (le_of_lt hbr)
                (koszulSubBasis K m w r (k + 1) (α, S)))) := rfl
      rw [hdiff_term, koszulSubDiff_basis_succ K m w r k (le_of_lt hbr) α S, map_sum]
      by_cases hmem : i₀ ∈ S.1
      · rw [koszulSubHomotopy_basis_of_mem K hbr α S hne rfl hmem, map_zero, map_zero, zero_add]
        have he0 : Set.powersetCard.ofFinEmbEquiv.symm S 0 = i₀ := by
          have hle0 : i₀ ≤ eS 0 := hle_S (eS 0) (orderEmb_mem S 0)
          obtain ⟨t₀, ht₀⟩ := exists_orderEmbOfFin_eq S hmem
          exact le_antisymm (ht₀ ▸ eS.monotone (Fin.zero_le t₀)) hle0
        rw [Finset.sum_eq_single (0 : Fin (k + 1))]
        · simp only [Fin.val_zero, pow_zero, one_smul]
          have hne0 : (Finset.univ.filter fun i : Fin m ↦
              0 < koszulSubMultiDeg (koszulSubAddOne (le_of_lt hbr) α (Fin.castAdd w (eS 0)))
                (powersetErase S (orderEmb_mem S 0)) i).Nonempty := by
            refine ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, ?_⟩⟩
            rw [koszulSubMultiDeg_addOne_erase]
            exact (Finset.mem_filter.mp (Finset.min'_mem _ hne)).2
          have hmin0 : (Finset.univ.filter fun i : Fin m ↦
              0 < koszulSubMultiDeg (koszulSubAddOne (le_of_lt hbr) α (Fin.castAdd w (eS 0)))
                (powersetErase S (orderEmb_mem S 0)) i).min' hne0 = i₀ :=
            koszulSubMultiDeg_min_congr _ _ α S hne0 hne
              (koszulSubMultiDeg_addOne_erase (le_of_lt hbr) α S (orderEmb_mem S 0))
          have hnot0 : i₀ ∉ (powersetErase S (orderEmb_mem S 0)).1 := by
            simp only [powersetErase, he0]; exact Finset.notMem_erase i₀ S.1
          have hpos0 : 0 <
              ((koszulSubAddOne (le_of_lt hbr) α (Fin.castAdd w (eS 0))).1 (Fin.castAdd w i₀)).1 :=
            by simp only [koszulSubAddOne, eS, he0, ↓reduceIte]; omega
          rw [koszulSubHomotopy_basis_of_notMem K (by omega) _ _ hne0 hmin0 hnot0 hpos0]
          congr 1; apply Prod.ext
          · apply Subtype.ext; funext i; apply Fin.ext
            simp only [koszulSubSubOne, koszulSubAddOne, eS, he0]
            by_cases hi : i = Fin.castAdd w i₀
            · subst hi; simp only [↓reduceIte]; omega
            · simp [hi]
          · apply Subtype.ext
            simp only [powersetInsert, powersetErase, he0, Finset.insert_erase hmem]
        · intro t _ ht0
          have hnet : (Finset.univ.filter fun i : Fin m ↦
              0 < koszulSubMultiDeg (koszulSubAddOne (le_of_lt hbr) α (Fin.castAdd w (eS t)))
                (powersetErase S (orderEmb_mem S t)) i).Nonempty := by
            refine ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, ?_⟩⟩
            rw [koszulSubMultiDeg_addOne_erase]
            exact (Finset.mem_filter.mp (Finset.min'_mem _ hne)).2
          have hmint : (Finset.univ.filter fun i : Fin m ↦
              0 < koszulSubMultiDeg (koszulSubAddOne (le_of_lt hbr) α (Fin.castAdd w (eS t)))
                (powersetErase S (orderEmb_mem S t)) i).min' hnet = i₀ :=
            koszulSubMultiDeg_min_congr _ _ α S hnet hne
              (koszulSubMultiDeg_addOne_erase (le_of_lt hbr) α S (orderEmb_mem S t))
          have hmemt : i₀ ∈ (powersetErase S (orderEmb_mem S t)).1 :=
            Finset.mem_erase.mpr ⟨fun h ↦ ht0 (eS.injective (h.symm.trans he0.symm)), hmem⟩
          rw [map_smul, koszulSubHomotopy_basis_of_mem K (by omega) _ _ hnet hmint hmemt, smul_zero]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · have hpos : 0 < (α.1 (Fin.castAdd w i₀)).1 := by
          have hm : 0 < koszulSubMultiDeg α S i₀ := (Finset.mem_filter.mp (Finset.min'_mem _ hne)).2
          simp only [koszulSubMultiDeg, hmem, ↓reduceIte, add_zero] at hm
          exact hm
        rw [koszulSubHomotopy_basis_of_notMem K hbr α S hne rfl hmem hpos,
          koszulSubDiff_basis_succ K m w r (k + 1) hbr]
        have hlt_S : ∀ x ∈ S.1, i₀ < x := fun x hx ↦
          lt_of_le_of_ne (hle_S x hx) (fun h ↦ hmem (h ▸ hx))
        let S' : Set.powersetCard (Fin m) (k + 2) := powersetInsert S hmem
        have heS' : ∀ t : Fin (k + 2),
            Set.powersetCard.ofFinEmbEquiv.symm S' t = Fin.cons (α := fun _ ↦ Fin m) i₀ eS t :=
          fun t ↦ by
            have hcard : (insert i₀ S.1).card = k + 2 := by
              rw [Finset.card_insert_of_notMem hmem, powersetCard_card S]
            have hmem' : ∀ u : Fin (k + 2),
                Fin.cons (α := fun _ ↦ Fin m) i₀ eS u ∈ insert i₀ S.1 := fun u ↦
              Fin.cases (Finset.mem_insert_self i₀ S.1)
                (fun s ↦ Finset.mem_insert_of_mem (orderEmb_mem S s)) u
            have hmono : StrictMono (Fin.cons (α := fun _ ↦ Fin m) i₀ eS) := by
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
        have hterm0 : ((-1 : K) ^ (0 : Fin (k + 2)).1) •
            koszulSubBasis K m w r (k + 1)
              (koszulSubAddOne hbr (koszulSubSubOne hbr α (Fin.castAdd w i₀) hpos)
                (Fin.castAdd w (Set.powersetCard.ofFinEmbEquiv.symm S' 0)),
               powersetErase S' (orderEmb_mem S' 0)) =
            koszulSubBasis K m w r (k + 1) (α, S) := by
          simp only [Fin.val_zero, pow_zero, one_smul]
          congr 1; apply Prod.ext
          · apply Subtype.ext; funext i; apply Fin.ext
            simp only [koszulSubAddOne, koszulSubSubOne, heS' 0, Fin.cons_zero]
            by_cases hi : i = Fin.castAdd w i₀
            · subst hi; simp only [↓reduceIte]; omega
            · simp [hi]
          · apply Subtype.ext
            change S'.1.erase (Set.powersetCard.ofFinEmbEquiv.symm S' 0) = S.1
            rw [heS' 0, Fin.cons_zero]
            exact Finset.erase_insert hmem
        rw [hterm0, add_assoc]
        suffices hcancel : (∑ t : Fin (k + 1), ((-1 : K) ^ t.succ.1) •
              koszulSubBasis K m w r (k + 1)
                (koszulSubAddOne hbr (koszulSubSubOne hbr α (Fin.castAdd w i₀) hpos)
                  (Fin.castAdd w (Set.powersetCard.ofFinEmbEquiv.symm S' t.succ)),
                 powersetErase S' (orderEmb_mem S' t.succ))) +
            (∑ t : Fin (k + 1), koszulSubHomotopy K m w r k (by omega)
              (((-1 : K) ^ t.1) • koszulSubBasis K m w r k
                (koszulSubAddOne (le_of_lt hbr) α (Fin.castAdd w (eS t)),
                 powersetErase S (orderEmb_mem S t)))) = 0 by
          rw [hcancel, add_zero]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_eq_zero fun t _ ↦ ?_
        have hnet : (Finset.univ.filter fun i : Fin m ↦
            0 < koszulSubMultiDeg (koszulSubAddOne (le_of_lt hbr) α (Fin.castAdd w (eS t)))
              (powersetErase S (orderEmb_mem S t)) i).Nonempty := by
          refine ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, ?_⟩⟩
          rw [koszulSubMultiDeg_addOne_erase]
          exact (Finset.mem_filter.mp (Finset.min'_mem _ hne)).2
        have hmint : (Finset.univ.filter fun i : Fin m ↦
            0 < koszulSubMultiDeg (koszulSubAddOne (le_of_lt hbr) α (Fin.castAdd w (eS t)))
              (powersetErase S (orderEmb_mem S t)) i).min' hnet = i₀ :=
          koszulSubMultiDeg_min_congr _ _ α S hnet hne
            (koszulSubMultiDeg_addOne_erase (le_of_lt hbr) α S (orderEmb_mem S t))
        have hne_t : eS t ≠ i₀ := ne_of_gt (hlt_S (eS t) (orderEmb_mem S t))
        have hnot_t : i₀ ∉ (powersetErase S (orderEmb_mem S t)).1 :=
          fun h ↦ hmem (Finset.mem_of_mem_erase h)
        have hpos_t : 0 <
            ((koszulSubAddOne (le_of_lt hbr) α (Fin.castAdd w (eS t))).1 (Fin.castAdd w i₀)).1 :=
          by simp only [koszulSubAddOne]; omega
        rw [map_smul, koszulSubHomotopy_basis_of_notMem K (by omega) _ _ hnet hmint hnot_t hpos_t]
        have hbase_eq :
            koszulSubBasis K m w r (k + 1)
              (koszulSubAddOne hbr (koszulSubSubOne hbr α (Fin.castAdd w i₀) hpos)
                (Fin.castAdd w (Set.powersetCard.ofFinEmbEquiv.symm S' t.succ)),
               powersetErase S' (orderEmb_mem S' t.succ)) =
            koszulSubBasis K m w r (k + 1)
              (koszulSubSubOne (by omega) (koszulSubAddOne (le_of_lt hbr) α (Fin.castAdd w (eS t)))
                (Fin.castAdd w i₀) hpos_t,
               powersetInsert (powersetErase S (orderEmb_mem S t)) hnot_t) := by
          congr 1; apply Prod.ext
          · apply Subtype.ext; funext i; apply Fin.ext
            simp only [koszulSubAddOne, koszulSubSubOne, heS' t.succ, Fin.cons_succ]
            have hcast_ne : Fin.castAdd w (eS t) ≠ Fin.castAdd w i₀ := fun h ↦
              hne_t (Fin.ext (by simpa using congrArg Fin.val h))
            by_cases hi1 : i = Fin.castAdd w i₀
            · subst hi1; simp only [↓reduceIte, hcast_ne.symm]; omega
            · by_cases hi2 : i = Fin.castAdd w (eS t)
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
    apply le_antisymm
    · intro x hx
      have h1 := LinearMap.congr_fun hhom x
      simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
        LinearMap.id_apply, LinearMap.mem_ker.mp hx, map_zero, add_zero] at h1
      exact ⟨koszulSubHomotopy K m w r b hbr x, h1⟩
    · rw [LinearMap.range_le_ker_iff]
      exact koszulSubDiff_sq K m w r b hb hbr
  have hker_top : LinearMap.ker (koszulSubDiff K m w r r hr le_rfl) = ⊥ := by
    have hhom : (koszulSubCongr K (Nat.sub_add_cancel hr)).toLinearMap.comp
        ((koszulSubHomotopy K m w r (r - 1) (by omega)).comp
          (koszulSubDiff K m w r r hr le_rfl)) = LinearMap.id := by
      obtain ⟨k, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, (Nat.sub_add_cancel hr).symm⟩
      apply (koszulSubBasis K m w (k + 1) (k + 1)).ext; rintro ⟨α, S⟩
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.id_apply]
      have hne := koszulSubSupp_nonempty_of_pos hr α S
      set i₀ := (Finset.univ.filter fun i : Fin m ↦ 0 < koszulSubMultiDeg α S i).min' hne
      have hα0 : ∀ i : Fin (m + w), (α.1 i).1 = 0 := fun i ↦ by
        have hle : (α.1 i).1 ≤ ∑ j : Fin (m + w), (α.1 j).1 :=
          Finset.single_le_sum (f := fun j : Fin (m + w) ↦ (α.1 j).1) (fun _ _ ↦ Nat.zero_le _)
            (Finset.mem_univ i)
        have hs := α.2; simp at hs; omega
      have hmem : i₀ ∈ S.1 := by
        have hm := Finset.min'_mem _ hne
        rw [Finset.mem_filter] at hm
        have hpos : 0 < (α.1 (Fin.castAdd w i₀)).1 + if i₀ ∈ S.1 then 1 else 0 := hm.2
        rw [hα0 (Fin.castAdd w i₀), zero_add] at hpos
        by_contra hnot; simp [hnot] at hpos
      have hle_S : ∀ x ∈ S.1, i₀ ≤ x := fun x hx ↦
        Finset.min'_le _ x (Finset.mem_filter.mpr ⟨Finset.mem_univ x, by
          simp only [koszulSubMultiDeg, hx, ↓reduceIte]; omega⟩)
      let eS := Set.powersetCard.ofFinEmbEquiv.symm S
      have he0 : Set.powersetCard.ofFinEmbEquiv.symm S 0 = i₀ := by
        have hle0 : i₀ ≤ eS 0 := hle_S (eS 0) (orderEmb_mem S 0)
        obtain ⟨t₀, ht₀⟩ := exists_orderEmbOfFin_eq S hmem
        exact le_antisymm (ht₀ ▸ eS.monotone (Fin.zero_le t₀)) hle0
      change koszulSubHomotopy K m w (k + 1) k (Nat.lt_succ_self k)
        (koszulSubCongr K (Nat.add_sub_cancel k 1)
          (koszulSubDiff K m w (k + 1) (k + 1) hr le_rfl
            (koszulSubBasis K m w (k + 1) (k + 1) (α, S)))) = _
      rw [koszulSubDiff_basis_succ K m w (k + 1) k (Nat.lt_succ_self k) α S, map_sum]
      rw [Finset.sum_eq_single (0 : Fin (k + 1))]
      · simp only [Fin.val_zero, pow_zero, one_smul]
        have hne0 : (Finset.univ.filter fun i : Fin m ↦
            0 < koszulSubMultiDeg (koszulSubAddOne (Nat.lt_succ_self k) α (Fin.castAdd w (eS 0)))
              (powersetErase S (orderEmb_mem S 0)) i).Nonempty := by
          refine ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, ?_⟩⟩
          rw [koszulSubMultiDeg_addOne_erase]
          exact (Finset.mem_filter.mp (Finset.min'_mem _ hne)).2
        have hmin0 : (Finset.univ.filter fun i : Fin m ↦
            0 < koszulSubMultiDeg (koszulSubAddOne (Nat.lt_succ_self k) α (Fin.castAdd w (eS 0)))
              (powersetErase S (orderEmb_mem S 0)) i).min' hne0 = i₀ :=
          koszulSubMultiDeg_min_congr _ _ α S hne0 hne
            (koszulSubMultiDeg_addOne_erase (Nat.lt_succ_self k) α S (orderEmb_mem S 0))
        have hnot0 : i₀ ∉ (powersetErase S (orderEmb_mem S 0)).1 := by
          simp only [powersetErase, he0]; exact Finset.notMem_erase i₀ S.1
        have hpos0 : 0 <
            ((koszulSubAddOne (Nat.lt_succ_self k) α (Fin.castAdd w (eS 0))).1
              (Fin.castAdd w i₀)).1 := by
          simp only [koszulSubAddOne, eS, he0, ↓reduceIte]; omega
        rw [koszulSubHomotopy_basis_of_notMem K (Nat.lt_succ_self k) _ _ hne0 hmin0 hnot0 hpos0]
        congr 1; apply Prod.ext
        · apply Subtype.ext; funext i; apply Fin.ext
          simp only [koszulSubSubOne, koszulSubAddOne, eS, he0]
          by_cases hi : i = Fin.castAdd w i₀
          · subst hi; simp only [↓reduceIte]; omega
          · simp [hi]
        · apply Subtype.ext
          simp only [powersetInsert, powersetErase, he0, Finset.insert_erase hmem]
      · intro t _ ht0
        have hnet : (Finset.univ.filter fun i : Fin m ↦
            0 < koszulSubMultiDeg (koszulSubAddOne (Nat.lt_succ_self k) α (Fin.castAdd w (eS t)))
              (powersetErase S (orderEmb_mem S t)) i).Nonempty := by
          refine ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, ?_⟩⟩
          rw [koszulSubMultiDeg_addOne_erase]
          exact (Finset.mem_filter.mp (Finset.min'_mem _ hne)).2
        have hmint : (Finset.univ.filter fun i : Fin m ↦
            0 < koszulSubMultiDeg (koszulSubAddOne (Nat.lt_succ_self k) α (Fin.castAdd w (eS t)))
              (powersetErase S (orderEmb_mem S t)) i).min' hnet = i₀ :=
          koszulSubMultiDeg_min_congr _ _ α S hnet hne
            (koszulSubMultiDeg_addOne_erase (Nat.lt_succ_self k) α S (orderEmb_mem S t))
        have hmemt : i₀ ∈ (powersetErase S (orderEmb_mem S t)).1 :=
          Finset.mem_erase.mpr ⟨fun h ↦ ht0 (eS.injective (h.symm.trans he0.symm)), hmem⟩
        rw [map_smul, koszulSubHomotopy_basis_of_mem K (Nat.lt_succ_self k) _ _ hnet hmint hmemt,
          smul_zero]
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [Submodule.eq_bot_iff]
    intro x hx
    have h1 := LinearMap.congr_fun hhom x
    simp only [LinearMap.comp_apply, LinearMap.id_apply, LinearMap.mem_ker.mp hx, map_zero] at h1
    exact h1.symm
  exact ⟨hequiv_diff, hequiv_quot, hsurj, hker_quot, hker_mid, hker_top⟩

end KoszulSubspace

/-! ### 2. Permutation Orbits of `S^k(J_q)` (`q = p^N`) -/

section SymPowerPrimePow

variable {K : Type*} [Field K]

/-- Homogeneous degree-`k` polynomials in `ZMod q` variables. -/
private abbrev PolyDegZMod (K : Type*) [Field K] (q k : ℕ) : Type _ :=
  MvPolynomial.homogeneousSubmodule (ZMod q) K k

/-- Coordinate index type for degree-`k` monomials in `ZMod q` variables. -/
private abbrev MonIdxZMod (q k : ℕ) [NeZero q] : Type _ :=
  {α : ZMod q → Fin (k + 1) // ∑ a : ZMod q, (α a).1 = k}

/-- Monomial coordinate equivalence `PolyDegZMod K q k ≃ₗ[K] (MonIdxZMod q k → K)`. -/
private noncomputable def polyDegZModEquivFun (K : Type*) [Field K] (q k : ℕ) [NeZero q] :
    PolyDegZMod K q k ≃ₗ[K] (MonIdxZMod q k → K) :=
  LinearEquiv.ofLinearMap
    { toFun := fun f α ↦ f.1.coeff (Finsupp.equivFunOnFinite.symm fun a ↦ (α.1 a).1)
      map_add' := fun f g ↦ by ext α; simp [AddMonoidAlgebra.coeff_add]
      map_smul' := fun r f ↦ by ext α; exact MvPolynomial.coeff_smul _ r f.1 }
    { toFun := fun v ↦
        ⟨∑ α : MonIdxZMod q k,
          MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun a ↦ (α.1 a).1) (v α),
          MvPolynomial.IsHomogeneous.sum _ _ _ fun α _ ↦
            MvPolynomial.isHomogeneous_monomial (R := K) _ (by
              rw [Finsupp.degree_apply, Finset.sum_subset (Finset.subset_univ _)
                (fun a _ ha ↦ Finsupp.notMem_support_iff.mp ha)]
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
      change (∑ α : MonIdxZMod q k,
          MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun a ↦ (α.1 a).1) (v α)).coeff
        (Finsupp.equivFunOnFinite.symm fun a ↦ (β.1 a).1) = v β
      rw [MvPolynomial.coeff_sum, Finset.sum_eq_single β]
      · simp
      · intro α _ hne
        rw [MvPolynomial.coeff_monomial]
        have hne' : (Finsupp.equivFunOnFinite.symm fun a ↦ (α.1 a).1) ≠
            (Finsupp.equivFunOnFinite.symm fun a ↦ (β.1 a).1) := fun h ↦ by
          apply hne; apply Subtype.ext; funext a; apply Fin.ext
          have ha := congrArg (fun f : ZMod q →₀ ℕ ↦ f a) h
          simpa using ha
        simp [hne']
      · intro h; exact (h (Finset.mem_univ β)).elim)
    (by
      apply LinearMap.ext; intro f; apply Subtype.ext
      apply MvPolynomial.ext; intro m
      change (∑ α : MonIdxZMod q k,
          MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun a ↦ (α.1 a).1)
            (f.1.coeff (Finsupp.equivFunOnFinite.symm fun a ↦ (α.1 a).1))).coeff m = f.1.coeff m
      rw [MvPolynomial.coeff_sum]
      by_cases hsum : ∑ a : ZMod q, m a = k
      · have hlt : ∀ a : ZMod q, m a < k + 1 := fun a ↦ by
          have hle : m a ≤ ∑ b : ZMod q, m b :=
            Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ a)
          omega
        let β : MonIdxZMod q k := ⟨fun a ↦ ⟨m a, hlt a⟩, hsum⟩
        have hmβ : (Finsupp.equivFunOnFinite.symm fun a ↦ (β.1 a).1) = m := by ext a; rfl
        rw [Finset.sum_eq_single β]
        · rw [hmβ, MvPolynomial.coeff_monomial]; simp
        · intro α _ hne
          rw [MvPolynomial.coeff_monomial]
          have hne' : (Finsupp.equivFunOnFinite.symm fun a ↦ (α.1 a).1) ≠ m := fun h ↦ by
            apply hne; apply Subtype.ext; funext a; apply Fin.ext
            have ha := congrArg (fun g : ZMod q →₀ ℕ ↦ g a) h
            simpa [β] using ha
          simp [hne']
        · intro h; exact (h (Finset.mem_univ β)).elim
      · have hf0 : f.1.coeff m = 0 := by
          by_contra hne
          have hwt : Finsupp.weight 1 m = k := f.2 hne
          have heq : ∑ a : ZMod q, m a = k := by
            rw [← hwt, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]; simp
          exact hsum heq
        rw [hf0]
        refine Finset.sum_eq_zero fun α _ ↦ ?_
        rw [MvPolynomial.coeff_monomial]
        have hne' : (Finsupp.equivFunOnFinite.symm fun a ↦ (α.1 a).1) ≠ m := fun h ↦ by
          apply hsum; rw [← h]; simpa using α.2
        simp [hne'])

/-- Algebra equivalence `K[Fin (p^N)] ≃ₐ[K] K[ZMod (p^N)]` induced by `cycOpEquiv K p N`. -/
private noncomputable def cycPolyAlgEquiv (K : Type*) [Field K] (p : ℕ) [Fact p.Prime] [CharP K p]
    (N : ℕ) : MvPolynomial (Fin (p ^ N)) K ≃ₐ[K] MvPolynomial (ZMod (p ^ N)) K := by
  have hp : p.Prime := Fact.out
  have _ : NeZero (p ^ N) := ⟨pow_ne_zero N hp.ne_zero⟩
  let e := cycOpEquiv K p N
  let toA : MvPolynomial (Fin (p ^ N)) K →ₐ[K] MvPolynomial (ZMod (p ^ N)) K :=
    MvPolynomial.aeval fun i : Fin (p ^ N) ↦ ∑ a : ZMod (p ^ N), e (Pi.single i 1) a • X a
  let invA : MvPolynomial (ZMod (p ^ N)) K →ₐ[K] MvPolynomial (Fin (p ^ N)) K :=
    MvPolynomial.aeval fun a : ZMod (p ^ N) ↦ ∑ i : Fin (p ^ N), e.symm (Pi.single a 1) i • X i
  refine AlgEquiv.ofAlgHom toA invA ?_ ?_
  · apply MvPolynomial.algHom_ext; intro a
    simp only [AlgHom.comp_apply, AlgHom.id_apply, toA, invA, MvPolynomial.aeval_X, map_sum,
      map_smul, Finset.smul_sum]
    rw [Finset.sum_comm]
    have hcoeff : ∀ b : ZMod (p ^ N),
        ∑ i : Fin (p ^ N), e.symm (Pi.single a 1) i • e (Pi.single i 1) b •
            (X b : MvPolynomial (ZMod (p ^ N)) K) =
          (Pi.single (M := fun _ : ZMod (p ^ N) ↦ K) a (1 : K) b) • X b := fun b ↦ by
      have hvec : e.symm (Pi.single a 1) =
          ∑ i : Fin (p ^ N), e.symm (Pi.single a 1) i • Pi.single i 1 := by
        funext t; simp [Finset.sum_apply, Pi.single_apply]
      have hev : ∑ i : Fin (p ^ N), e.symm (Pi.single a 1) i * e (Pi.single i 1) b =
          Pi.single (M := fun _ : ZMod (p ^ N) ↦ K) a (1 : K) b := by
        have h1 := congrFun (e.apply_symm_apply (Pi.single a 1)) b
        conv_rhs => rw [← h1, hvec]
        rw [map_sum, Finset.sum_apply]
        refine Finset.sum_congr rfl fun i _ ↦ by rw [map_smul]; rfl
      rw [← hev, Finset.sum_smul]
      refine Finset.sum_congr rfl fun i _ ↦ by rw [smul_smul]
    simp_rw [hcoeff]
    rw [Finset.sum_eq_single a]
    · simp
    · intro b _ hba; simp [Pi.single_eq_of_ne hba]
    · intro h; exact (h (Finset.mem_univ a)).elim
  · apply MvPolynomial.algHom_ext; intro i
    simp only [AlgHom.comp_apply, AlgHom.id_apply, toA, invA, MvPolynomial.aeval_X, map_sum,
      map_smul, Finset.smul_sum]
    rw [Finset.sum_comm]
    have hcoeff : ∀ j : Fin (p ^ N),
        ∑ a : ZMod (p ^ N), e (Pi.single i 1) a • e.symm (Pi.single a 1) j •
            (X j : MvPolynomial (Fin (p ^ N)) K) =
          (Pi.single (M := fun _ : Fin (p ^ N) ↦ K) i (1 : K) j) • X j := fun j ↦ by
      have hvec : e (Pi.single i 1) =
          ∑ a : ZMod (p ^ N), e (Pi.single i 1) a • Pi.single a 1 := by
        funext t; simp [Finset.sum_apply, Pi.single_apply]
      have hev : ∑ a : ZMod (p ^ N), e (Pi.single i 1) a * e.symm (Pi.single a 1) j =
          Pi.single (M := fun _ : Fin (p ^ N) ↦ K) i (1 : K) j := by
        have h1 := congrFun (e.symm_apply_apply (Pi.single i 1)) j
        conv_rhs => rw [← h1, hvec]
        rw [map_sum, Finset.sum_apply]
        refine Finset.sum_congr rfl fun a _ ↦ by rw [map_smul]; rfl
      rw [← hev, Finset.sum_smul]
      refine Finset.sum_congr rfl fun a _ ↦ by rw [smul_smul]
    simp_rw [hcoeff]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [Pi.single_eq_of_ne hji]
    · intro h; exact (h (Finset.mem_univ i)).elim

private lemma aeval_lin_isHomogeneous {ι σ : Type*} [Finite ι]
    (L : ι → MvPolynomial σ K) (hL : ∀ i, (L i).IsHomogeneous 1) {k : ℕ}
    {f : MvPolynomial ι K} (hf : f.IsHomogeneous k) :
    (MvPolynomial.aeval L f).IsHomogeneous k := by
  let _ : Fintype ι := Fintype.ofFinite ι
  rw [f.as_sum, map_sum]
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun m hm ↦ ?_
  have hwt : Finsupp.weight 1 m = k := hf (MvPolynomial.mem_support_iff.mp hm)
  have hsum : ∑ i : ι, m i = k := by
    rw [← hwt, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]; simp
  rw [MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq,
    Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
  have hprod : (∏ i : ι, L i ^ m i).IsHomogeneous k := by
    rw [← hsum]
    refine MvPolynomial.IsHomogeneous.prod _ _ _ fun i _ ↦ ?_
    simpa [one_mul] using (hL i).pow (m i)
  simpa using (MvPolynomial.isHomogeneous_C σ (f.coeff m)).mul hprod

/-- Monomial-shift permutation `τ(α)(a) = α(a - 1)` on `MonIdxZMod q k`. -/
private def monShiftPerm (q k : ℕ) [NeZero q] : Equiv.Perm (MonIdxZMod q k) where
  toFun α := ⟨fun a ↦ α.1 (a - 1),
    (Fintype.sum_equiv (Equiv.subRight (1 : ZMod q)) _ (fun a ↦ (α.1 a).1) fun _ ↦ rfl).trans α.2⟩
  invFun α := ⟨fun a ↦ α.1 (a + 1),
    (Fintype.sum_equiv (Equiv.addRight (1 : ZMod q)) _ (fun a ↦ (α.1 a).1) fun _ ↦ rfl).trans α.2⟩
  left_inv α := Subtype.ext <| funext fun a ↦ by simp
  right_inv α := Subtype.ext <| funext fun a ↦ by simp

private lemma monShiftPerm_pow (q k : ℕ) [NeZero q] (t : ℕ) (α : MonIdxZMod q k) (a : ZMod q) :
    ((monShiftPerm q k ^ t) α).1 a = α.1 (a - t) := by
  induction t generalizing a with
  | zero => simp
  | succ t ih =>
    rw [pow_succ', Equiv.Perm.mul_apply]
    change ((monShiftPerm q k ^ t) α).1 (a - 1) = _
    rw [ih]
    exact congrArg α.1 (by push_cast; ring)

private lemma monShiftPerm_pow_self (q k : ℕ) [NeZero q] : monShiftPerm q k ^ q = 1 := by
  ext α a
  exact congrArg Fin.val (by
    change ((monShiftPerm q k ^ q) α).1 a = α.1 a
    rw [monShiftPerm_pow, ZMod.natCast_self, sub_zero])

/-- Conjugation `PolyDeg K (p^N) k ≃ₗ[K] (MonIdxZMod (p^N) k → K)` taking
`polyDegAct K (jordanBlock K (p^N)) k` to `permOp K (monShiftPerm (p^N) k)`. -/
private noncomputable def polyDegCycModel (K : Type*) [Field K] (p : ℕ) [Fact p.Prime] [CharP K p]
    (N k : ℕ) :
    let _ : NeZero (p ^ N) := ⟨pow_ne_zero N (Fact.out : p.Prime).ne_zero⟩
    PolyDeg K (p ^ N) k ≃ₗ[K] (MonIdxZMod (p ^ N) k → K) := by
  have hp : p.Prime := Fact.out
  have _ : NeZero (p ^ N) := ⟨pow_ne_zero N hp.ne_zero⟩
  let eAlg := cycPolyAlgEquiv K p N
  let e := cycOpEquiv K p N
  have hto_hom : ∀ f : PolyDeg K (p ^ N) k, (eAlg f.1).IsHomogeneous k := fun f ↦
    aeval_lin_isHomogeneous _ (fun i ↦ MvPolynomial.IsHomogeneous.sum _ _ _ fun a _ ↦ by
      rw [← MvPolynomial.C_mul']
      simpa using (MvPolynomial.isHomogeneous_C _ _).mul (MvPolynomial.isHomogeneous_X K a)) f.2
  have hinv_hom : ∀ g : PolyDegZMod K (p ^ N) k, (eAlg.symm g.1).IsHomogeneous k := fun g ↦
    aeval_lin_isHomogeneous _ (fun a ↦ MvPolynomial.IsHomogeneous.sum _ _ _ fun i _ ↦ by
      rw [← MvPolynomial.C_mul']
      simpa using (MvPolynomial.isHomogeneous_C _ _).mul (MvPolynomial.isHomogeneous_X K i)) g.2
  let eSub : PolyDeg K (p ^ N) k ≃ₗ[K] PolyDegZMod K (p ^ N) k :=
    { toFun := fun f ↦ ⟨eAlg f.1, hto_hom f⟩
      map_add' := fun f g ↦ Subtype.ext (map_add eAlg f.1 g.1)
      map_smul' := fun r f ↦ Subtype.ext (map_smul eAlg r f.1)
      invFun := fun g ↦ ⟨eAlg.symm g.1, hinv_hom g⟩
      left_inv := fun f ↦ Subtype.ext (eAlg.symm_apply_apply f.1)
      right_inv := fun g ↦ Subtype.ext (eAlg.apply_symm_apply g.1) }
  exact eSub.trans (polyDegZModEquivFun K (p ^ N) k)

private lemma cycPolyAlgEquiv_polyAct (p : ℕ) [Fact p.Prime] [CharP K p] (N : ℕ)
    (g : MvPolynomial (Fin (p ^ N)) K) :
    cycPolyAlgEquiv K p N (polyAct K (jordanBlock K (p ^ N)) g) =
      MvPolynomial.rename (· + (1 : ZMod (p ^ N))) (cycPolyAlgEquiv K p N g) := by
  have hp : p.Prime := Fact.out
  have _ : NeZero (p ^ N) := ⟨pow_ne_zero N hp.ne_zero⟩
  have hcomp : (cycPolyAlgEquiv K p N).toAlgHom.comp (polyAct K (jordanBlock K (p ^ N))) =
      (MvPolynomial.rename (· + (1 : ZMod (p ^ N)))).comp (cycPolyAlgEquiv K p N).toAlgHom := by
    apply MvPolynomial.algHom_ext; intro i
    simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
      polyAct, MvPolynomial.aeval_X, map_sum, map_smul, cycPolyAlgEquiv, AlgEquiv.ofAlgHom_apply,
      Finset.smul_sum, MvPolynomial.rename_X]
    rw [Finset.sum_comm]
    have hL : ∀ a : ZMod (p ^ N),
        ∑ j : Fin (p ^ N), jordanBlock K (p ^ N) (Pi.single i 1) j •
            cycOpEquiv K p N (Pi.single j 1) a • (X a : MvPolynomial (ZMod (p ^ N)) K) =
          cycOpEquiv K p N (Pi.single i 1) (a - 1) • X a := fun a ↦ by
      have hvec : jordanBlock K (p ^ N) (Pi.single i 1) =
          ∑ j : Fin (p ^ N), jordanBlock K (p ^ N) (Pi.single i 1) j • Pi.single j 1 := by
        funext t; simp [Finset.sum_apply, Pi.single_apply]
      have hcoeff : ∑ j : Fin (p ^ N),
          jordanBlock K (p ^ N) (Pi.single i 1) j * cycOpEquiv K p N (Pi.single j 1) a =
          cycOpEquiv K p N (Pi.single i 1) (a - 1) := by
        have hmap := congrFun (cycOpEquiv_map (K := K) p N (Pi.single i 1)) a
        change cycOpEquiv K p N (jordanBlock K (p ^ N) (Pi.single i 1)) a =
          cycOpEquiv K p N (Pi.single i 1) (a - 1) at hmap
        rw [← hmap]; conv_rhs => rw [hvec]
        rw [map_sum, Finset.sum_apply]
        refine Finset.sum_congr rfl fun j _ ↦ by rw [map_smul]; rfl
      rw [← hcoeff, Finset.sum_smul]
      refine Finset.sum_congr rfl fun j _ ↦ by rw [smul_smul]
    simp_rw [hL]
    exact Fintype.sum_equiv (Equiv.subRight (1 : ZMod (p ^ N))) _ _ fun a ↦ by
      simp only [Equiv.subRight_apply, sub_add_cancel]
  exact AlgHom.congr_fun hcomp g

private lemma polyDegCycModel_map (p : ℕ) [Fact p.Prime] [CharP K p] (N k : ℕ)
    (f : PolyDeg K (p ^ N) k) :
    have _ : NeZero (p ^ N) := ⟨pow_ne_zero N (Fact.out : p.Prime).ne_zero⟩
    polyDegCycModel K p N k (polyDegAct K (jordanBlock K (p ^ N)) k f) =
      permOp K (monShiftPerm (p ^ N) k) (polyDegCycModel K p N k f) := by
  have hp : p.Prime := Fact.out
  have _ : NeZero (p ^ N) := ⟨pow_ne_zero N hp.ne_zero⟩
  funext α
  change (cycPolyAlgEquiv K p N (polyAct K (jordanBlock K (p ^ N)) f.1)).coeff
      (Finsupp.equivFunOnFinite.symm fun a ↦ (α.1 a).1) =
    (cycPolyAlgEquiv K p N f.1).coeff
      (Finsupp.equivFunOnFinite.symm fun a ↦ (((monShiftPerm (p ^ N) k).symm α).1 a).1)
  rw [cycPolyAlgEquiv_polyAct]
  set g := cycPolyAlgEquiv K p N f.1
  have hren : ∀ (h : MvPolynomial (ZMod (p ^ N)) K) (m : ZMod (p ^ N) →₀ ℕ),
      (MvPolynomial.rename (· + (1 : ZMod (p ^ N))) h).coeff m =
        h.coeff (m.mapDomain (· - (1 : ZMod (p ^ N)))) := fun h m ↦ by
    have hbij : Function.Bijective (· + (1 : ZMod (p ^ N))) :=
      (Equiv.addRight (1 : ZMod (p ^ N))).bijective
    conv_lhs => rw [h.as_sum, map_sum]
    rw [MvPolynomial.coeff_sum]
    have hterm : ∀ n : ZMod (p ^ N) →₀ ℕ,
        (MvPolynomial.rename (· + (1 : ZMod (p ^ N))) (MvPolynomial.monomial n (h.coeff n))).coeff
          m = if n = m.mapDomain (· - (1 : ZMod (p ^ N))) then h.coeff n else 0 := fun n ↦ by
      rw [MvPolynomial.rename_monomial, MvPolynomial.coeff_monomial]
      have hiff : n.mapDomain (· + (1 : ZMod (p ^ N))) = m ↔
          n = m.mapDomain (· - (1 : ZMod (p ^ N))) := by
        constructor <;> intro heq
        · subst heq; ext a
          rw [← Finsupp.mapDomain_comp]
          have hid : ((· - (1 : ZMod (p ^ N))) ∘ (· + (1 : ZMod (p ^ N)))) = id :=
            funext fun x ↦ add_sub_cancel_right x 1
          rw [hid, Finsupp.mapDomain_id]
        · subst heq; ext a
          rw [← Finsupp.mapDomain_comp]
          have hid : ((· + (1 : ZMod (p ^ N))) ∘ (· - (1 : ZMod (p ^ N)))) = id :=
            funext fun x ↦ sub_add_cancel x 1
          rw [hid, Finsupp.mapDomain_id]
      simp only [hiff]
    simp_rw [hterm]
    by_cases hmem : m.mapDomain (· - (1 : ZMod (p ^ N))) ∈ h.support
    · rw [Finset.sum_eq_single (m.mapDomain (· - (1 : ZMod (p ^ N))))]
      · simp
      · intro n _ hne; simp [hne]
      · intro hnot; exact absurd hmem hnot
    · rw [MvPolynomial.notMem_support_iff.mp hmem]
      refine Finset.sum_eq_zero fun n hn ↦ ?_
      have hne : n ≠ m.mapDomain (· - (1 : ZMod (p ^ N))) := fun hEq ↦ hmem (hEq ▸ hn)
      simp [hne]
  rw [hren]
  congr 1; apply Finsupp.ext; intro a
  have hmap : (Finsupp.equivFunOnFinite.symm fun b : ZMod (p ^ N) ↦ (α.1 b).1).mapDomain
      (· - (1 : ZMod (p ^ N))) a = (α.1 (a + 1)).1 := by
    have hinj : Function.Injective (· - (1 : ZMod (p ^ N))) :=
      (Equiv.subRight (1 : ZMod (p ^ N))).injective
    have ha : a = (a + 1) - 1 := (add_sub_cancel_right a 1).symm
    conv_lhs => rw [ha]
    rw [Finsupp.mapDomain, Finsupp.sum_apply, Finsupp.sum_eq_single (a + 1)]
    · rw [Finsupp.single_eq_same]; simp
    · intro b _ hba; exact Finsupp.single_eq_of_ne fun h ↦ hba (hinj h.symm)
    · intro _; simp
  rw [hmap]
  simp [monShiftPerm]

/-- If `(monShiftPerm (p^N) k ^ t) α = α` with `0 < t < p^N`, then `g := gcd t (p^N)` divides
`p^N`, satisfies `g < p^N` (hence `p ∣ p^N / g`), and `p^N / g ∣ k` with `α` periodic mod `g`. -/
private lemma monShiftPerm_stabilizer_dvd (p : ℕ) [Fact p.Prime] {N k t : ℕ}
    [NeZero (p ^ N)] (ht0 : 0 < t) (htq : t < p ^ N)
    (α : MonIdxZMod (p ^ N) k)
    (hstab : (monShiftPerm (p ^ N) k ^ t) α = α) :
    let g := Nat.gcd t (p ^ N)
    g ∣ p ^ N ∧ g < p ^ N ∧ p ∣ p ^ N / g ∧
    (∀ a : ZMod (p ^ N), α.1 (a + (g : ZMod (p ^ N))) = α.1 a) ∧
    (p ^ N / g) * (∑ r : Fin g, (α.1 (r.1 : ZMod (p ^ N))).1) = k := by
  have hp : p.Prime := Fact.out
  have hq_pos : 0 < p ^ N := pow_pos hp.pos N
  intro g
  have hgdvd_t : g ∣ t := Nat.gcd_dvd_left t (p ^ N)
  have hgdvd_q : g ∣ p ^ N := Nat.gcd_dvd_right t (p ^ N)
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left _ ht0
  have hg_lt : g < p ^ N := lt_of_le_of_lt (Nat.le_of_dvd ht0 hgdvd_t) htq
  have hp_dvd : p ∣ p ^ N / g := by
    obtain ⟨m, hmle, hgm⟩ := (Nat.dvd_prime_pow hp).mp hgdvd_q
    have hm_lt : m < N := by
      by_contra hge; push Not at hge
      have : p ^ N ≤ g := hgm ▸ Nat.pow_le_pow_right hp.pos hge
      omega
    have hdiv : p ^ N / g = p ^ (N - m) := by
      rw [hgm, Nat.pow_div hmle hp.pos]
    rw [hdiv]
    exact dvd_pow_self p (by omega)
  have hper_t : ∀ a : ZMod (p ^ N), α.1 (a + (t : ZMod (p ^ N))) = α.1 a := fun a ↦ by
    have h := congrFun (congrArg Subtype.val hstab) (a + t)
    rw [monShiftPerm_pow, add_sub_cancel_right] at h
    exact h.symm
  have hper_mul : ∀ (n : ℕ) (a : ZMod (p ^ N)),
      α.1 (a + ((n * t : ℕ) : ZMod (p ^ N))) = α.1 a := by
    intro n
    induction n with
    | zero => intro a; simp
    | succ n ih =>
      intro a
      rw [Nat.succ_mul, Nat.cast_add, ← add_assoc, hper_t, ih]
  have hper_g : ∀ a : ZMod (p ^ N), α.1 (a + (g : ZMod (p ^ N))) = α.1 a := by
    let u : ℤ := Nat.gcdA t (p ^ N)
    let v : ℤ := Nat.gcdB t (p ^ N)
    have hbez : (g : ℤ) = t * u + (p ^ N : ℕ) * v := Nat.gcd_eq_gcd_ab t (p ^ N)
    let uPos : ℕ := (u % (p ^ N : ℤ)).toNat
    have huPos_mod : ((uPos : ℕ) : ZMod (p ^ N)) = (u : ZMod (p ^ N)) := by
      have hnonneg : 0 ≤ u % (p ^ N : ℤ) := Int.emod_nonneg u (Nat.cast_ne_zero.mpr hq_pos.ne')
      have hcast : ((uPos : ℕ) : ℤ) = u % (p ^ N : ℤ) := Int.toNat_of_nonneg hnonneg
      rw [← Int.cast_natCast (R := ZMod (p ^ N)), hcast]
      exact ZMod.intCast_mod u (p ^ N)
    have hg_eq : (g : ZMod (p ^ N)) = ((uPos * t : ℕ) : ZMod (p ^ N)) := by
      have hcz := congrArg (Int.cast (R := ZMod (p ^ N))) hbez
      simp only [Int.cast_natCast, Int.cast_add, Int.cast_mul, ZMod.natCast_self, zero_mul,
        add_zero] at hcz
      rw [hcz, Nat.cast_mul, huPos_mod, mul_comm]
    intro a; rw [hg_eq]; exact hper_mul uPos a
  have hper_gmul : ∀ (s : ℕ) (a : ZMod (p ^ N)),
      α.1 (a + ((s * g : ℕ) : ZMod (p ^ N))) = α.1 a := by
    intro s
    induction s with
    | zero => intro a; simp
    | succ s ih =>
      intro a
      rw [Nat.succ_mul, Nat.cast_add, ← add_assoc, hper_g, ih]
  have hsum_eq : (p ^ N / g) * (∑ r : Fin g, (α.1 (r.1 : ZMod (p ^ N))).1) = k := by
    let ePart : (Fin g × Fin (p ^ N / g)) ≃ ZMod (p ^ N) :=
      { toFun := fun rs ↦ ((rs.1.1 + rs.2.1 * g : ℕ) : ZMod (p ^ N))
        invFun := fun a ↦
          (⟨a.val % g, Nat.mod_lt _ hg_pos⟩,
           ⟨a.val / g, by
             have hlt := a.val_lt
             have hmul : g * (p ^ N / g) = p ^ N := Nat.mul_div_cancel' hgdvd_q
             exact (Nat.div_lt_iff_lt_mul hg_pos).mpr (by rw [mul_comm, hmul]; exact hlt)⟩)
        left_inv := fun ⟨r, s⟩ ↦ by
          have hmul : g * (p ^ N / g) = p ^ N := Nat.mul_div_cancel' hgdvd_q
          have hlt : r.1 + s.1 * g < p ^ N := by
            have hr := r.2; have hs := s.2
            have h1 : (s.1 + 1) * g ≤ (p ^ N / g) * g := Nat.mul_le_mul_right g hs
            rw [mul_comm (p ^ N / g) g, hmul] at h1
            nlinarith
          have hval : ((r.1 + s.1 * g : ℕ) : ZMod (p ^ N)).val = r.1 + s.1 * g :=
            ZMod.val_natCast_of_lt hlt
          apply Prod.ext <;> apply Fin.ext <;> simp only [hval]
          · rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt r.2]
          · rw [Nat.add_mul_div_right _ _ hg_pos, Nat.div_eq_of_lt r.2, zero_add]
        right_inv := fun a ↦ by
          dsimp only
          have hdm : a.val % g + a.val / g * g = a.val := by
            rw [mul_comm, Nat.mod_add_div]
          rw [hdm, ZMod.natCast_zmod_val] }
    trans ∑ a : ZMod (p ^ N), (α.1 a).1
    · rw [← Fintype.sum_equiv ePart _ (fun a ↦ (α.1 a).1) (fun _ ↦ rfl), Fintype.sum_prod_type]
      have hinner : ∀ r : Fin g,
          ∑ s : Fin (p ^ N / g), (α.1 (ePart (r, s))).1 =
            (p ^ N / g) * (α.1 (r.1 : ZMod (p ^ N))).1 :=
        fun r ↦ by
          have hconst : ∀ s : Fin (p ^ N / g),
              (α.1 (ePart (r, s))).1 = (α.1 (r.1 : ZMod (p ^ N))).1 := fun s ↦ by
            change (α.1 ((r.1 + s.1 * g : ℕ) : ZMod (p ^ N))).1 = _
            rw [Nat.cast_add, hper_gmul]
          simp_rw [hconst, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      simp_rw [hinner, ← Finset.mul_sum]
    · exact α.2
  exact ⟨hgdvd_q, hg_lt, hp_dvd, hper_g, hsum_eq⟩

/-- For `q = p^N` (`N ≥ 1`) and `1 ≤ k < p`, `S^k(J_q) = PolyDeg K q k` is a free
`K[C_q]`-module: `(u - 1)^q = 0` and `blockCount (S^k(J_q)) c = 0` for all `c ≠ q`. -/
theorem polyDeg_jordanBlock_prime_pow_free (p : ℕ) [Fact p.Prime] [CharP K p]
    {N k : ℕ} (hN : 1 ≤ N) (hk1 : 1 ≤ k) (hkp : k < p) :
    ((polyDegAct K (jordanBlock K (p ^ N)) k - 1) ^ (p ^ N) = 0) ∧
    (∀ c, c ≠ p ^ N → blockCount (polyDegAct K (jordanBlock K (p ^ N)) k) c = 0) := by
  have hp : p.Prime := Fact.out
  have hq_pos : 0 < p ^ N := pow_pos hp.pos N
  have _ : NeZero (p ^ N) := ⟨hq_pos.ne'⟩
  have huq : (jordanBlock K (p ^ N)) ^ (p ^ N) = 1 :=
    jordanBlock_pow_prime_pow p (le_refl (p ^ N))
  have hpow : (polyDegAct K (jordanBlock K (p ^ N)) k - 1) ^ (p ^ N) = 0 := by
    rw [sub_one_pow_prime_pow p _ N, polyDegAct_pow, huq]
    apply LinearMap.ext; intro f; apply Subtype.ext
    change polyAct K (1 : Module.End K (Fin (p ^ N) → K)) f.1 - f.1 = 0
    rw [polyAct_one, sub_self]
  refine ⟨hpow, fun c hcq ↦ ?_⟩
  rw [blockCount_conj' _ _ (polyDegCycModel K p N k) (polyDegCycModel_map p N k) c]
  have hM_pow : permOp K (monShiftPerm (p ^ N) k) ^ (p ^ N) = 1 := by
    rw [permOp_pow, monShiftPerm_pow_self]
    apply LinearMap.ext; intro v; funext α; rfl
  have horb : ∀ α : MonIdxZMod (p ^ N) k,
      (∀ t : Fin (p ^ N), 0 < t.1 → (monShiftPerm (p ^ N) k ^ t.1) α ≠ α) ∨
      monShiftPerm (p ^ N) k α = α := fun α ↦ Or.inl fun t ht hstab ↦ by
    obtain ⟨_, _, hp_dvd, _, hsum⟩ := monShiftPerm_stabilizer_dvd p ht t.2 α hstab
    have hdvd_k : p ∣ k := dvd_trans hp_dvd ⟨_, hsum.symm⟩
    have hle : p ≤ k := Nat.le_of_dvd (by omega) hdvd_k
    omega
  have hbm := blockCount_monomial_perm (K := K) p N (monShiftPerm (p ^ N) k)
    (monShiftPerm_pow_self (p ^ N) k) (permOp K (monShiftPerm (p ^ N) k)) hM_pow
    (fun _ ↦ 1) (fun _ ↦ one_ne_zero)
    (fun α ↦ by rw [one_smul]; exact permOp_single _ α 1)
    (fun _ _ ↦ rfl) horb c
  by_cases hc1 : c = 1
  · subst hc1
    have hgt1 : 1 < p ^ N := by
      have h1 : 2 ≤ p := hp.two_le
      have h2 : p ^ 1 ≤ p ^ N := Nat.pow_le_pow_right hp.pos hN
      simp only [pow_one] at h2; omega
    rw [hbm.2 hgt1, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro α _ hfix
    rcases horb α with hfree | _
    · exact hfree ⟨1, hgt1⟩ one_pos (by simpa using hfix)
    · exfalso
      obtain ⟨_, _, hp_dvd, _, hsum⟩ :=
        monShiftPerm_stabilizer_dvd p one_pos hgt1 α (by simpa using hfix)
      have hle : p ≤ k := Nat.le_of_dvd (by omega) (dvd_trans hp_dvd ⟨_, hsum.symm⟩)
      omega
  · exact hbm.1 hc1 hcq

/-- For `q = p^N` (`N ≥ 1`), `S^p(J_q) = PolyDeg K q p` decomposes `C_q`-equivariantly as
`J_{q / p} × F` where `F` is a free `K[C_q]`-module
(`(u - 1)^q = 0`, `∀ c ≠ q, blockCount F c = 0`),
and the `J_{q / p}` summand is generated by the `P`-norm of the generator `X_{q - 1}`. -/
theorem polyDeg_jordanBlock_prime_pow_deg_p {K : Type u} [Field K]
    (p : ℕ) [Fact p.Prime] [CharP K p] {N : ℕ} (hN : 1 ≤ N) :
    let q := p ^ N
    let u := jordanBlock K q
    ((polyDegAct K u p - 1) ^ q = 0) ∧
    ∃ (F : Type u) (_ : AddCommGroup F) (_ : Module K F) (_ : FiniteDimensional K F)
      (fF : Module.End K F) (e : PolyDeg K q p ≃ₗ[K] ((Fin (q / p) → K) × F)),
      (∀ z, e (polyDegAct K u p z) = LinearMap.prodMap (jordanBlock K (q / p)) fF (e z)) ∧
      ((fF - 1) ^ q = 0) ∧
      (∀ c, c ≠ q → blockCount fF c = 0) ∧
      (e.symm (Pi.single ⟨q / p - 1, by
          have hp : p.Prime := Fact.out
          have hple : p ≤ q := by simpa [q] using Nat.pow_le_pow_right hp.pos hN
          have : 0 < q / p := Nat.div_pos hple hp.pos
          omega⟩ 1, 0)).1 =
        ∏ i : Fin p, polyAct K (u ^ (i.1 * (q / p))) (MvPolynomial.X ⟨q - 1, by
          have : 0 < q := pow_pos (Fact.out : p.Prime).pos N; omega⟩) := by
  intro q u
  have hp : p.Prime := Fact.out
  have hq_pos : 0 < q := pow_pos hp.pos N
  have _ : NeZero q := ⟨hq_pos.ne'⟩
  have hqp_eq : q / p = p ^ (N - 1) := by
    have hN1 : N = (N - 1) + 1 := (Nat.sub_add_cancel hN).symm
    change p ^ N / p = p ^ (N - 1)
    conv_lhs => rw [hN1, pow_succ]
    exact Nat.mul_div_cancel _ hp.pos
  have hqp_pos : 0 < q / p := by rw [hqp_eq]; exact pow_pos hp.pos (N - 1)
  have _ : NeZero (q / p) := ⟨hqp_pos.ne'⟩
  have hqp_mul : p * (q / p) = q := by
    rw [hqp_eq, mul_comm, ← pow_succ, Nat.sub_add_cancel hN]
  have huq : u ^ q = 1 := jordanBlock_pow_prime_pow p (le_refl q)
  have hpow : (polyDegAct K u p - 1) ^ q = 0 := by
    rw [sub_one_pow_prime_pow p _ N, polyDegAct_pow, huq]
    apply LinearMap.ext; intro f; apply Subtype.ext
    change polyAct K (1 : Module.End K (Fin q → K)) f.1 - f.1 = 0
    rw [polyAct_one, sub_self]
  refine ⟨hpow, ?_⟩
  let castDiv : ZMod q →+* ZMod (q / p) :=
    ZMod.castHom ⟨p, by rw [mul_comm, hqp_mul]⟩ (ZMod (q / p))
  let cosetMon (r : ZMod (q / p)) : MonIdxZMod q p :=
    ⟨fun a ↦ if castDiv a = r then ⟨1, by have := hp.pos; omega⟩ else ⟨0, by omega⟩, by
      let ePart : (Fin (q / p) × Fin p) ≃ ZMod q :=
        { toFun := fun ts ↦ ((ts.1.1 + ts.2.1 * (q / p) : ℕ) : ZMod q)
          invFun := fun a ↦
            (⟨a.val % (q / p), Nat.mod_lt _ hqp_pos⟩,
             ⟨a.val / (q / p), by
               exact (Nat.div_lt_iff_lt_mul hqp_pos).mpr (by rw [hqp_mul]; exact a.val_lt)⟩)
          left_inv := fun ⟨t, s⟩ ↦ by
            have hlt : t.1 + s.1 * (q / p) < q := by
              have h1 : (s.1 + 1) * (q / p) ≤ p * (q / p) := Nat.mul_le_mul_right _ s.2
              rw [hqp_mul] at h1; have := t.2; nlinarith
            have hval : ((t.1 + s.1 * (q / p) : ℕ) : ZMod q).val = t.1 + s.1 * (q / p) :=
              ZMod.val_natCast_of_lt hlt
            apply Prod.ext <;> apply Fin.ext <;> simp only [hval]
            · rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt t.2]
            · rw [Nat.add_mul_div_right _ _ hqp_pos, Nat.div_eq_of_lt t.2, zero_add]
          right_inv := fun a ↦ by
            dsimp only
            have hdm : a.val % (q / p) + a.val / (q / p) * (q / p) = a.val := by
              rw [mul_comm, Nat.mod_add_div]
            rw [hdm, ZMod.natCast_zmod_val] }
      rw [← Fintype.sum_equiv ePart _ (fun a ↦ (if castDiv a = r then (⟨1, by
        have := hp.pos; omega⟩ : Fin (p + 1)) else ⟨0, by omega⟩).1) (fun _ ↦ rfl),
        Fintype.sum_prod_type]
      have hcast_part : ∀ (t : Fin (q / p)) (s : Fin p),
          castDiv (ePart (t, s)) = (t.1 : ZMod (q / p)) := fun t s ↦ by
        change castDiv ((t.1 + s.1 * (q / p) : ℕ) : ZMod q) = _
        rw [map_natCast, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, add_zero]
      let hr_fin : Fin (q / p) := ⟨r.val, r.val_lt⟩
      rw [Finset.sum_eq_single hr_fin]
      · have h1 : ∀ s : Fin p,
            (if castDiv (ePart (hr_fin, s)) = r then
              (⟨1, by have := hp.pos; omega⟩ : Fin (p + 1)) else ⟨0, by omega⟩).1 = 1 := fun s ↦ by
          rw [hcast_part]
          have heq : ((hr_fin.1 : ℕ) : ZMod (q / p)) = r := ZMod.natCast_zmod_val r
          simp [heq]
        simp_rw [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
      · intro t _ htr
        refine Finset.sum_eq_zero fun s _ ↦ ?_
        rw [hcast_part]
        have hne : (t.1 : ZMod (q / p)) ≠ r := fun h ↦ by
          apply htr; apply Fin.ext
          have hv := congrArg ZMod.val h
          rwa [ZMod.val_natCast_of_lt t.2] at hv
        simp [hne]
      · intro h; exact (h (Finset.mem_univ hr_fin)).elim⟩
  have hcoset_inj : Function.Injective cosetMon := fun r₁ r₂ h ↦ by
    have hval := congrFun (congrArg Subtype.val h) (r₁.val : ZMod q)
    have hc1 : castDiv (r₁.val : ZMod q) = r₁ := by
      rw [map_natCast, ZMod.natCast_zmod_val]
    simp only [cosetMon, hc1, ↓reduceIte] at hval
    by_contra hne
    have hne' : r₁ ≠ r₂ := hne
    simp only [hne', ↓reduceIte] at hval
    have := congrArg Fin.val hval; norm_num at this
  have hcoset_shift : ∀ r : ZMod (q / p),
      monShiftPerm q p (cosetMon r) = cosetMon (r + 1) := fun r ↦ by
    apply Subtype.ext; funext a
    simp only [monShiftPerm, Equiv.coe_fn_mk, cosetMon, map_sub, map_one]
    have hiff : castDiv a - 1 = r ↔ castDiv a = r + 1 := sub_eq_iff_eq_add
    simp only [hiff]
  let isCoset (α : MonIdxZMod q p) : Prop := ∃ r : ZMod (q / p), α = cosetMon r
  let _ : DecidablePred isCoset := Classical.decPred _
  let FreeIdx := {α : MonIdxZMod q p // ¬ isCoset α}
  have hfree_closed : ∀ α : MonIdxZMod q p, ¬ isCoset α → ¬ isCoset (monShiftPerm q p α) :=
    fun α hα ⟨r, hr⟩ ↦ hα ⟨r - 1, by
      apply (monShiftPerm q p).injective
      rw [hr, hcoset_shift, sub_add_cancel]⟩
  have hfree_closed_symm : ∀ α : MonIdxZMod q p,
      ¬ isCoset α → ¬ isCoset ((monShiftPerm q p).symm α) := fun α hα ⟨r, hr⟩ ↦ hα ⟨r + 1, by
    have := congrArg (monShiftPerm q p) hr
    rw [Equiv.apply_symm_apply, hcoset_shift] at this
    exact this⟩
  let τF : Equiv.Perm FreeIdx :=
    { toFun := fun x ↦ ⟨monShiftPerm q p x.1, hfree_closed x.1 x.2⟩
      invFun := fun x ↦ ⟨(monShiftPerm q p).symm x.1, hfree_closed_symm x.1 x.2⟩
      left_inv := fun x ↦ Subtype.ext ((monShiftPerm q p).symm_apply_apply x.1)
      right_inv := fun x ↦ Subtype.ext ((monShiftPerm q p).apply_symm_apply x.1) }
  have hτF_pow : ∀ (t : ℕ) (x : FreeIdx), ((τF ^ t) x).1 = (monShiftPerm q p ^ t) x.1 := by
    intro t
    induction t with
    | zero => intro x; rfl
    | succ t ih =>
      intro x; rw [pow_succ', pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
      change monShiftPerm q p ((τF ^ t) x).1 = _; rw [ih]
  have hτF_q : τF ^ q = 1 := by
    ext x; rw [hτF_pow, monShiftPerm_pow_self]; rfl
  have hτF_free : ∀ x : FreeIdx, ∀ t : Fin q, 0 < t.1 → (τF ^ t.1) x ≠ x := by
    intro x t ht hstab
    have hstab' : (monShiftPerm q p ^ t.1) x.1 = x.1 := by
      rw [← hτF_pow, hstab]
    obtain ⟨hgdvd_q, hg_lt, hp_dvd, hper_g, hsum⟩ := monShiftPerm_stabilizer_dvd p ht t.2 x.1 hstab'
    set g := Nat.gcd t.1 q
    have hqg_eq_p : q / g = p := by
      have hdvd_p : q / g ∣ p := ⟨_, hsum.symm⟩
      rcases (Nat.dvd_prime hp).mp hdvd_p with h1 | heq
      · have hle : p ≤ 1 := h1 ▸ Nat.le_of_dvd (by omega) hp_dvd
        have := hp.two_le; omega
      · exact heq
    have hg_eq : g = q / p := by
      have h1 : g * (q / g) = q := Nat.mul_div_cancel' hgdvd_q
      rw [hqg_eq_p] at h1
      exact Nat.eq_of_mul_eq_mul_right hp.pos (h1.trans (by rw [mul_comm]; exact hqp_mul.symm))
    have hsum1 : ∑ r : Fin g, (x.1.1 (r.1 : ZMod q)).1 = 1 := by
      rw [hqg_eq_p] at hsum
      exact Nat.eq_of_mul_eq_mul_left hp.pos (hsum.trans (mul_one p).symm)
    have hex_pos : ∃ r₀ : Fin g, 0 < (x.1.1 (r₀.1 : ZMod q)).1 := by
      by_contra hall; push Not at hall
      have h0 : ∀ r : Fin g, (x.1.1 (r.1 : ZMod q)).1 = 0 := fun r ↦ Nat.le_zero.mp (hall r)
      simp [h0] at hsum1
    obtain ⟨r₀, hr₀_pos⟩ := hex_pos
    have hr₀_eq1 : (x.1.1 (r₀.1 : ZMod q)).1 = 1 := by
      have hle : (x.1.1 (r₀.1 : ZMod q)).1 ≤ ∑ r : Fin g, (x.1.1 (r.1 : ZMod q)).1 :=
        Finset.single_le_sum (f := fun r : Fin g ↦ (x.1.1 (r.1 : ZMod q)).1)
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ r₀)
      omega
    have hother0 : ∀ r : Fin g, r ≠ r₀ → (x.1.1 (r.1 : ZMod q)).1 = 0 := fun r hr ↦ by
      have hsplit := Finset.add_sum_erase (s := Finset.univ)
        (f := fun s : Fin g ↦ (x.1.1 (s.1 : ZMod q)).1) (Finset.mem_univ r₀)
      rw [hr₀_eq1, hsum1] at hsplit
      have hrest : ∑ s ∈ Finset.univ.erase r₀, (x.1.1 (s.1 : ZMod q)).1 = 0 := by omega
      exact Finset.sum_eq_zero_iff.mp hrest r (Finset.mem_erase.mpr ⟨hr, Finset.mem_univ r⟩)
    apply x.2
    refine ⟨(r₀.1 : ZMod (q / p)), Subtype.ext <| funext fun a ↦ Fin.ext ?_⟩
    have hper_gmul : ∀ (s : ℕ) (b : ZMod q), x.1.1 (b + ((s * g : ℕ) : ZMod q)) = x.1.1 b := by
      intro s
      induction s with
      | zero => intro b; simp
      | succ s ih => intro b; rw [Nat.succ_mul, Nat.cast_add, ← add_assoc, hper_g, ih]
    have hg_pos : 0 < g := by rw [hg_eq]; exact hqp_pos
    let rA : Fin g := ⟨a.val % g, Nat.mod_lt _ hg_pos⟩
    have ha_eq : a = (rA.1 : ZMod q) + (((a.val / g) * g : ℕ) : ZMod q) := by
      rw [← Nat.cast_add, show rA.1 + a.val / g * g = a.val by
        dsimp only [rA]; rw [mul_comm, Nat.mod_add_div], ZMod.natCast_zmod_val]
    have hxa : x.1.1 a = x.1.1 (rA.1 : ZMod q) := by rw [ha_eq, hper_gmul]
    rw [hxa]
    have hcast_eq : castDiv a = (r₀.1 : ZMod (q / p)) ↔ rA = r₀ := by
      have hca : castDiv a = (rA.1 : ZMod (q / p)) := by
        rw [ha_eq, map_add, map_natCast, map_natCast, Nat.cast_mul,
          show (g : ZMod (q / p)) = 0 by rw [hg_eq, ZMod.natCast_self], mul_zero, add_zero]
      rw [hca]
      constructor
      · intro h; apply Fin.ext
        have hv := congrArg ZMod.val h
        have hrA_lt : rA.1 < q / p := hg_eq ▸ rA.2
        have hr0_lt : r₀.1 < q / p := hg_eq ▸ r₀.2
        rwa [ZMod.val_natCast_of_lt hrA_lt, ZMod.val_natCast_of_lt hr0_lt] at hv
      · intro h; rw [h]
    simp only [cosetMon, hcast_eq]
    by_cases heq : rA = r₀
    · subst heq; simp [hr₀_eq1]
    · simp [heq, hother0 rA heq]
  let eSplit : (MonIdxZMod q p → K) ≃ₗ[K] ((ZMod (q / p) → K) × (FreeIdx → K)) :=
    { toFun := fun v ↦ (fun r ↦ v (cosetMon r), fun x ↦ v x.1)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      invFun := fun fg α ↦
        if h : isCoset α then fg.1 (Classical.choose h) else fg.2 ⟨α, h⟩
      left_inv := fun v ↦ funext fun α ↦ by
        dsimp only
        by_cases h : isCoset α
        · simp only [h, ↓reduceDIte]
          rw [← Classical.choose_spec h]
        · simp [h]
      right_inv := fun ⟨f, g⟩ ↦ Prod.ext
        (funext fun r ↦ by
          have h : isCoset (cosetMon r) := ⟨r, rfl⟩
          simp only [h, ↓reduceDIte]
          congr 1; exact hcoset_inj (Classical.choose_spec h).symm)
        (funext fun x ↦ by simp [x.2]) }
  have heSplit_map : ∀ v : MonIdxZMod q p → K,
      eSplit (permOp K (monShiftPerm q p) v) =
        LinearMap.prodMap (cycOp K (q / p)) (permOp K τF) (eSplit v) := fun v ↦ by
    apply Prod.ext
    · funext r
      change v ((monShiftPerm q p).symm (cosetMon r)) = v (cosetMon (r - 1))
      congr 1
      apply (monShiftPerm q p).injective
      rw [Equiv.apply_symm_apply, hcoset_shift, sub_add_cancel]
    · funext x; rfl
  let castZ : ∀ {a b : ℕ}, a = b → (ZMod a → K) ≃ₗ[K] (ZMod b → K) := by
    rintro a _ rfl; exact LinearEquiv.refl K _
  let castF : ∀ {a b : ℕ}, a = b → (Fin a → K) ≃ₗ[K] (Fin b → K) := by
    rintro a _ rfl; exact LinearEquiv.refl K _
  let eJ : (ZMod (q / p) → K) ≃ₗ[K] (Fin (q / p) → K) :=
    ((castZ hqp_eq).trans (cycOpEquiv K p (N - 1)).symm).trans (castF hqp_eq.symm)
  have heJ_map : ∀ v, eJ (cycOp K (q / p) v) = jordanBlock K (q / p) (eJ v) := by
    intro v
    have haux : ∀ {n : ℕ} (hn : n = p ^ (N - 1)) [NeZero n] (w : ZMod n → K),
        (((castZ hn).trans (cycOpEquiv K p (N - 1)).symm).trans (castF hn.symm)) (cycOp K n w) =
        jordanBlock K n
          ((((castZ hn).trans (cycOpEquiv K p (N - 1)).symm).trans (castF hn.symm)) w) := by
      rintro _ rfl _ w
      change (cycOpEquiv K p (N - 1)).symm (cycOp K (p ^ (N - 1)) w) =
        jordanBlock K (p ^ (N - 1)) ((cycOpEquiv K p (N - 1)).symm w)
      apply (cycOpEquiv K p (N - 1)).injective
      rw [LinearEquiv.apply_symm_apply, cycOpEquiv_map, LinearEquiv.apply_symm_apply]
    exact haux hqp_eq v
  let eTot : PolyDeg K q p ≃ₗ[K] ((Fin (q / p) → K) × (FreeIdx → K)) :=
    ((polyDegCycModel K p N p).trans eSplit).trans
      (LinearEquiv.prodCongr eJ (LinearEquiv.refl K _))
  refine ⟨FreeIdx → K, inferInstance, inferInstance, inferInstance, permOp K τF, eTot, ?_, ?_, ?_,
    ?_⟩
  · intro z
    simp only [eTot, LinearEquiv.trans_apply, LinearEquiv.prodCongr_apply, LinearEquiv.refl_apply,
      LinearMap.prodMap_apply]
    rw [polyDegCycModel_map, heSplit_map]
    simp only [LinearMap.prodMap_apply]
    exact Prod.ext (heJ_map _) rfl
  · rw [sub_one_pow_prime_pow p _ N, permOp_pow, hτF_q]
    apply LinearMap.ext; intro v; funext x; simp [Equiv.Perm.one_def]
  · intro c hcq
    have hM_pow : permOp K τF ^ q = 1 := by
      rw [permOp_pow, hτF_q]; apply LinearMap.ext; intro v; funext x; rfl
    have hbm := blockCount_monomial_perm (K := K) p N τF hτF_q (permOp K τF) hM_pow
      (fun _ ↦ 1) (fun _ ↦ one_ne_zero)
      (fun x ↦ by rw [one_smul]; exact permOp_single _ x 1)
      (fun _ _ ↦ rfl) (fun x ↦ Or.inl (hτF_free x)) c
    by_cases hc1 : c = 1
    · subst hc1
      have hgt1 : 1 < q := by
        have h1 : 2 ≤ p := hp.two_le
        have h2 : p ^ 1 ≤ p ^ N := Nat.pow_le_pow_right hp.pos hN
        simp only [pow_one] at h2; change 1 < p ^ N; omega
      rw [hbm.2 hgt1, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro x _ hfix
      exact hτF_free x ⟨1, hgt1⟩ one_pos (by simpa using hfix)
    · exact hbm.1 hc1 hcq
  · have hlast_eq : eJ.symm (Pi.single ⟨q / p - 1, by omega⟩ (1 : K)) =
        Pi.single (0 : ZMod (q / p)) 1 := by
      have haux : ∀ {n : ℕ} (hn : n = p ^ (N - 1)) [NeZero n] (hpos : 0 < n),
          (((castZ hn).trans (cycOpEquiv K p (N - 1)).symm).trans (castF hn.symm)).symm
              (Pi.single ⟨n - 1, by omega⟩ (1 : K)) =
            Pi.single (0 : ZMod n) (1 : K) := by
        rintro _ rfl _ hpos
        change cycOpEquiv K p (N - 1) (Pi.single ⟨p ^ (N - 1) - 1, by omega⟩ (1 : K)) =
          Pi.single (0 : ZMod (p ^ (N - 1))) (1 : K)
        rw [cycOpEquiv_apply_single, Nat.sub_self, pow_zero, Module.End.one_apply]
      exact haux hqp_eq hqp_pos
    apply (cycPolyAlgEquiv K p N).injective
    have hLHS : cycPolyAlgEquiv K p N
        (eTot.symm (Pi.single ⟨q / p - 1, by omega⟩ (1 : K), 0)).1 =
        MvPolynomial.monomial
          (Finsupp.equivFunOnFinite.symm fun a : ZMod q ↦ ((cosetMon 0).1 a).1) (1 : K) := by
      have h1 : polyDegCycModel K p N p
          (eTot.symm (Pi.single ⟨q / p - 1, by omega⟩ (1 : K), 0)) =
          Pi.single (cosetMon 0) (1 : K) := by
        have h2 : eSplit.symm (Pi.single (0 : ZMod (q / p)) (1 : K), (0 : FreeIdx → K)) =
            Pi.single (cosetMon 0) (1 : K) := by
          funext α
          dsimp only [eSplit, LinearEquiv.coe_symm_mk]
          by_cases h : isCoset α
          · simp only [h, ↓reduceDIte]
            have hiff : Classical.choose h = 0 ↔ α = cosetMon 0 := by
              constructor
              · intro hc; rw [Classical.choose_spec h, hc]
              · intro hα; exact hcoset_inj ((Classical.choose_spec h).symm.trans hα)
            simp [Pi.single_apply, hiff]
          · have hne : α ≠ cosetMon 0 := fun hα ↦ h ⟨0, hα⟩
            simp [h, Pi.single_eq_of_ne hne]
        change (polyDegCycModel K p N p)
          ((polyDegCycModel K p N p).symm
            (eSplit.symm (eJ.symm (Pi.single ⟨q / p - 1, by omega⟩ 1), 0))) = _
        rw [LinearEquiv.apply_symm_apply, hlast_eq, h2]
      have h3 := congrArg (polyDegZModEquivFun K q p).symm h1
      have hLHS' : ((polyDegZModEquivFun K q p).symm
          (polyDegCycModel K p N p (eTot.symm (Pi.single ⟨q / p - 1, by omega⟩ 1, 0)))).1 =
          cycPolyAlgEquiv K p N (eTot.symm (Pi.single ⟨q / p - 1, by omega⟩ 1, 0)).1 := by
        dsimp only [polyDegCycModel, LinearEquiv.trans_apply]
        exact congrArg Subtype.val ((polyDegZModEquivFun K q p).symm_apply_apply _)
      rw [← hLHS', h3]
      change (∑ α : MonIdxZMod q p,
          MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun a ↦ (α.1 a).1)
            (Pi.single (cosetMon 0) (1 : K) α)) = _
      rw [Finset.sum_eq_single (cosetMon 0)]
      · simp
      · intro α _ hne; simp [Pi.single_eq_of_ne hne]
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [hLHS, map_prod]
    have hpow_alg : ∀ (m : ℕ) (g : MvPolynomial (Fin q) K),
        cycPolyAlgEquiv K p N (polyAct K (u ^ m) g) =
          MvPolynomial.rename (· + (m : ZMod q)) (cycPolyAlgEquiv K p N g) := by
      intro m
      induction m with
      | zero =>
        intro g; rw [pow_zero, polyAct_one, Nat.cast_zero]
        have hid : (· + (0 : ZMod q)) = id := funext fun a ↦ add_zero a
        rw [hid, MvPolynomial.rename_id]; rfl
      | succ m ih =>
        intro g
        rw [pow_succ', polyAct_mul, cycPolyAlgEquiv_polyAct, ih, MvPolynomial.rename_rename]
        congr 2; funext a; simp [add_assoc]
    have hXlast : cycPolyAlgEquiv K p N (MvPolynomial.X ⟨q - 1, by omega⟩) =
        MvPolynomial.X (0 : ZMod q) := by
      simp only [cycPolyAlgEquiv, AlgEquiv.ofAlgHom_apply, MvPolynomial.aeval_X]
      dsimp only [q]
      rw [cycOpEquiv_apply_single, Nat.sub_self, pow_zero, Module.End.one_apply]
      rw [Finset.sum_eq_single (0 : ZMod (p ^ N))]
      · simp
      · intro a _ ha; simp [Pi.single_eq_of_ne ha]
      · intro h; exact (h (Finset.mem_univ _)).elim
    have hRHS_prod : (∏ i : Fin p,
        cycPolyAlgEquiv K p N (polyAct K (u ^ (i.1 * (q / p))) (X ⟨q - 1, by omega⟩))) =
        ∏ i : Fin p, (X ((i.1 * (q / p) : ℕ) : ZMod q) : MvPolynomial (ZMod q) K) :=
      Finset.prod_congr rfl fun i _ ↦ by
        rw [hpow_alg, hXlast, MvPolynomial.rename_X, zero_add]
    rw [hRHS_prod]
    have haux : ∀ s : Finset (Fin p),
        (∏ i ∈ s, (X ((i.1 * (q / p) : ℕ) : ZMod q) : MvPolynomial (ZMod q) K)) =
          MvPolynomial.monomial (∑ i ∈ s, Finsupp.single ((i.1 * (q / p) : ℕ) : ZMod q) 1) 1 := by
      classical
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert i t hit ih =>
        rw [Finset.prod_insert hit, Finset.sum_insert hit, ih, MvPolynomial.X,
          MvPolynomial.monomial_mul_monomial, one_mul]
    rw [haux Finset.univ]
    congr 2; apply Finsupp.ext; intro a
    rw [Finsupp.finsetSum_apply]
    simp only [Finsupp.equivFunOnFinite_symm_apply_apply, cosetMon, Finsupp.single_apply]
    by_cases h0 : castDiv a = 0
    · simp only [h0, ↓reduceIte]
      have hdvd_a : q / p ∣ a.val := by
        have hcast0 : ((a.val : ℕ) : ZMod (q / p)) = 0 := by
          rw [← map_natCast castDiv, ZMod.natCast_zmod_val]; exact h0
        exact (ZMod.natCast_eq_zero_iff a.val (q / p)).mp hcast0
      let i₀ : Fin p := ⟨a.val / (q / p),
        (Nat.div_lt_iff_lt_mul hqp_pos).mpr (by rw [hqp_mul]; exact a.val_lt)⟩
      have hi₀_eq : ((i₀.1 * (q / p) : ℕ) : ZMod q) = a := by
        dsimp only [i₀]
        rw [Nat.div_mul_cancel hdvd_a, ZMod.natCast_zmod_val]
      rw [Finset.sum_eq_single i₀]
      · simp [hi₀_eq]
      · intro i _ hne
        have hne' : ((i.1 * (q / p) : ℕ) : ZMod q) ≠ a := fun h ↦ by
          apply hne; apply Fin.ext
          have hlt : i.1 * (q / p) < q := by
            have := i.2; nlinarith [hqp_mul]
          have hv := congrArg ZMod.val h
          rw [ZMod.val_natCast_of_lt hlt] at hv
          dsimp only [i₀]; rw [← hv, Nat.mul_div_cancel _ hqp_pos]
        exact ite_eq_right_iff.mpr fun h ↦ absurd h hne'
      · intro h; exact (h (Finset.mem_univ i₀)).elim
    · simp only [h0, ↓reduceIte]
      symm
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hne : ((i.1 * (q / p) : ℕ) : ZMod q) ≠ a := fun h ↦ h0 <| by
        rw [← h, map_natCast, Nat.cast_mul, ZMod.natCast_self, mul_zero]
      exact ite_eq_right_iff.mpr fun h ↦ absurd h hne

end SymPowerPrimePow

/-! ### 3. Canonical Equivariant Heller-Layer Isomorphism -/

section EquivariantHellerLayer

variable {K X F Y : Type*} [Field K]
variable [AddCommGroup X] [Module K X] [FiniteDimensional K X]
variable [AddCommGroup F] [Module K F] [FiniteDimensional K F]
variable [AddCommGroup Y] [Module K Y] [FiniteDimensional K Y]

/-- **Canonical `uA`-equivariant Heller-layer isomorphism**:
if `0 → X →[ι] F →[π] Y → 0` is exact and intertwines both commuting operators `(uA, uP)`,
where `D_F = uP_F - 1` satisfies `D_F ^ p = 0` and `F` is free over `P`
(`∀ c ≠ p, blockCount uP_F c = 0`), then for every `1 ≤ c ≤ p - 1`,
`BottomLayer (uP_Y - 1) c ≃ₗ[K] BottomLayer (uP_X - 1) (p - c)` intertwining `uA`. -/
theorem bottomLayer_heller_equiv (p : ℕ) [Fact p.Prime] [CharP K p]
    {uAX : Module.End K X} {uAF : Module.End K F} {uAY : Module.End K Y}
    {uPX : Module.End K X} {uPF : Module.End K F} {uPY : Module.End K Y}
    (hcommX : Commute (uPX - 1) uAX) (hcommF : Commute (uPF - 1) uAF)
    (hcommY : Commute (uPY - 1) uAY)
    (ι : X →ₗ[K] F) (π : F →ₗ[K] Y)
    (hι_inj : Function.Injective ι) (hπ_surj : Function.Surjective π)
    (hexact : LinearMap.range ι = LinearMap.ker π)
    (hιA : ∀ x, ι (uAX x) = uAF (ι x)) (hπA : ∀ f, π (uAF f) = uAY (π f))
    (hιP : ∀ x, ι (uPX x) = uPF (ι x)) (hπP : ∀ f, π (uPF f) = uPY (π f))
    (hDp : (uPF - 1) ^ p = 0) (hfree : ∀ c, c ≠ p → blockCount uPF c = 0)
    {c : ℕ} (hc1 : 1 ≤ c) (hcp : c ≤ p - 1) :
    ∃ e : BottomLayer (uPY - 1) c ≃ₗ[K] BottomLayer (uPX - 1) (p - c),
      ∀ z, e (bottomLayerMap (uPY - 1) uAY hcommY c z) =
        bottomLayerMap (uPX - 1) uAX hcommX (p - c) (e z) := by
  have hp : p.Prime := Fact.out
  have hp2 : 2 ≤ p := hp.two_le
  set DX := uPX - 1
  set DF := uPF - 1
  set DY := uPY - 1
  have hιD : ∀ (k : ℕ) (x : X), ι ((DX ^ k) x) = (DF ^ k) (ι x) := by
    intro k
    induction k with
    | zero => intro x; simp
    | succ k ih =>
      intro x; rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply]
      change ι ((uPX - 1) ((DX ^ k) x)) = (uPF - 1) ((DF ^ k) (ι x))
      simp only [LinearMap.sub_apply, Module.End.one_apply, map_sub, hιP, ih]
  have hπD : ∀ (k : ℕ) (f : F), π ((DF ^ k) f) = (DY ^ k) (π f) := by
    intro k
    induction k with
    | zero => intro f; simp
    | succ k ih =>
      intro f; rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply]
      change π ((uPF - 1) ((DF ^ k) f)) = (uPY - 1) ((DY ^ k) (π f))
      simp only [LinearMap.sub_apply, Module.End.one_apply, map_sub, hπP, ih]
  obtain ⟨_, _, hkrF⟩ := free_module_rank_ker_range hDp hfree
  have hlift_spec : ∀ (y : layerNum DY c),
      ∃ f : F, (DY ^ (c - 1)) (π f) = y.1 := fun ⟨y, _, ⟨y₀, hy₀⟩⟩ ↦ by
    obtain ⟨f, rfl⟩ := hπ_surj y₀
    exact ⟨f, hy₀⟩
  have hmem_num : ∀ (f : F), (DY ^ (c - 1)) (π f) ∈ LinearMap.ker DY →
      ∃ x : layerNum DX (p - c), ι x.1 = (DF ^ (p - 1)) f := fun f hf ↦ by
    have hkerπ : (DF ^ c) f ∈ LinearMap.ker π := by
      rw [LinearMap.mem_ker, hπD, show c = 1 + (c - 1) by omega, pow_add, pow_one,
        Module.End.mul_apply]
      exact LinearMap.mem_ker.mp hf
    rw [← hexact] at hkerπ
    obtain ⟨x₀, hx₀⟩ := hkerπ
    have hkerDX : (DX ^ (p - c - 1)) x₀ ∈ LinearMap.ker DX := by
      rw [LinearMap.mem_ker]
      apply hι_inj
      rw [map_zero, show DX ((DX ^ (p - c - 1)) x₀) = (DX ^ (1 + (p - c - 1))) x₀ by
        rw [pow_add, pow_one, Module.End.mul_apply], hιD, show 1 + (p - c - 1) = p - c by omega,
        hx₀, ← Module.End.mul_apply, ← pow_add, Nat.sub_add_cancel (by omega), hDp,
        LinearMap.zero_apply]
    refine ⟨⟨(DX ^ (p - c - 1)) x₀, hkerDX, ⟨x₀, rfl⟩⟩, ?_⟩
    rw [hιD, hx₀, ← Module.End.mul_apply, ← pow_add, show p - c - 1 + c = p - 1 by omega]
  have hwell_zero : ∀ (f : F) (x : layerNum DX (p - c)),
      ι x.1 = (DF ^ (p - 1)) f →
      (DY ^ (c - 1)) (π f) ∈ LinearMap.range (DY ^ c) →
      x ∈ layerDen DX (p - c) := fun f x hx ⟨y', hy'⟩ ↦ by
    obtain ⟨f', rfl⟩ := hπ_surj y'
    have hkerπ : (DF ^ (c - 1)) (f - DF f') ∈ LinearMap.ker π := by
      have hπD1 : π (DF f') = DY (π f') := by simpa using hπD 1 f'
      rw [LinearMap.mem_ker, hπD, map_sub, hπD1, map_sub,
        show (DY ^ (c - 1)) (DY (π f')) = (DY ^ c) (π f') by
          rw [← Module.End.mul_apply, ← pow_succ, Nat.sub_add_cancel hc1],
        hy', sub_self]
    rw [← hexact] at hkerπ
    obtain ⟨a, ha⟩ := hkerπ
    have hxe : x.1 = (DX ^ (p - c)) a := by
      apply hι_inj
      rw [hx, hιD, ha, ← Module.End.mul_apply, ← pow_add, show p - c + (c - 1) = p - 1 by omega,
        map_sub, ← Module.End.mul_apply, ← pow_succ, show p - 1 + 1 = p by omega, hDp,
        LinearMap.zero_apply, sub_zero]
    exact ⟨x.2.1, ⟨a, hxe.symm⟩⟩
  let rawFun : layerNum DY c → BottomLayer DX (p - c) := fun y ↦
    let f := Classical.choose (hlift_spec y)
    let hf := Classical.choose_spec (hlift_spec y)
    let x := Classical.choose (hmem_num f (hf.symm ▸ y.2.1))
    Submodule.Quotient.mk x
  have hraw_eq : ∀ (y : layerNum DY c) (f : F) (x : layerNum DX (p - c)),
      (DY ^ (c - 1)) (π f) = y.1 → ι x.1 = (DF ^ (p - 1)) f →
      rawFun y = Submodule.Quotient.mk x := fun y f x hf hx ↦ by
    dsimp only [rawFun]
    set f₀ := Classical.choose (hlift_spec y)
    have hf₀ : (DY ^ (c - 1)) (π f₀) = y.1 := Classical.choose_spec (hlift_spec y)
    set x₀ := Classical.choose (hmem_num f₀ (hf₀.symm ▸ y.2.1))
    have hx₀ : ι x₀.1 = (DF ^ (p - 1)) f₀ := Classical.choose_spec (hmem_num f₀ (hf₀.symm ▸ y.2.1))
    rw [Submodule.Quotient.eq]
    refine hwell_zero (f₀ - f) (x₀ - x) (by simp [map_sub, hx₀, hx]) ?_
    rw [map_sub, map_sub, hf₀, hf, sub_self]
    exact zero_mem _
  let rawLin : layerNum DY c →ₗ[K] BottomLayer DX (p - c) :=
    { toFun := rawFun
      map_add' := fun y₁ y₂ ↦ by
        obtain ⟨f₁, hf₁⟩ := hlift_spec y₁
        obtain ⟨f₂, hf₂⟩ := hlift_spec y₂
        obtain ⟨x₁, hx₁⟩ := hmem_num f₁ (hf₁.symm ▸ y₁.2.1)
        obtain ⟨x₂, hx₂⟩ := hmem_num f₂ (hf₂.symm ▸ y₂.2.1)
        rw [hraw_eq y₁ f₁ x₁ hf₁ hx₁, hraw_eq y₂ f₂ x₂ hf₂ hx₂, ← Submodule.Quotient.mk_add]
        exact hraw_eq (y₁ + y₂) (f₁ + f₂) (x₁ + x₂)
          (by simp [map_add, hf₁, hf₂]) (by simp [map_add, hx₁, hx₂])
      map_smul' := fun r y ↦ by
        obtain ⟨f, hf⟩ := hlift_spec y
        obtain ⟨x, hx⟩ := hmem_num f (hf.symm ▸ y.2.1)
        rw [hraw_eq y f x hf hx, RingHom.id_apply, ← Submodule.Quotient.mk_smul]
        exact hraw_eq (r • y) (r • f) (r • x)
          (by simp [map_smul, hf]) (by simp [map_smul, hx]) }
  have hker_le : layerDen DY c ≤ LinearMap.ker rawLin := by
    intro y hy
    rw [LinearMap.mem_ker]
    obtain ⟨f, hf⟩ := hlift_spec y
    obtain ⟨x, hx⟩ := hmem_num f (hf.symm ▸ y.2.1)
    change rawFun y = 0
    rw [hraw_eq y f x hf hx, Submodule.Quotient.mk_eq_zero]
    exact hwell_zero f x hx (hf.symm ▸ hy.2)
  let δ : BottomLayer DY c →ₗ[K] BottomLayer DX (p - c) :=
    Submodule.liftQ (layerDen DY c) rawLin hker_le
  have hδ_inj : Function.Injective δ := by
    rw [injective_iff_map_eq_zero]
    intro q hq
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    obtain ⟨f, hf⟩ := hlift_spec y
    obtain ⟨x, hx⟩ := hmem_num f (hf.symm ▸ y.2.1)
    change rawFun y = 0 at hq
    rw [hraw_eq y f x hf hx, Submodule.Quotient.mk_eq_zero] at hq
    obtain ⟨a, ha⟩ := hq.2
    have ha' : (DX ^ (p - c)) a = x.1 := ha
    have hkerF : (DF ^ (c - 1)) f - ι a ∈ LinearMap.ker (DF ^ (p - c)) := by
      rw [LinearMap.mem_ker, map_sub, ← Module.End.mul_apply, ← pow_add,
        show p - c + (c - 1) = p - 1 by omega, ← hιD, ha', hx, sub_self]
    rw [← hkrF (p - c) (by omega), Nat.sub_sub_self (by omega)] at hkerF
    obtain ⟨g, hg⟩ := hkerF
    rw [Submodule.Quotient.mk_eq_zero]
    refine ⟨y.2.1, ⟨π g, ?_⟩⟩
    have hπa : π (ι a) = 0 := by
      rw [← LinearMap.mem_ker, ← hexact]; exact ⟨a, rfl⟩
    calc (DY ^ c) (π g)
        = π ((DF ^ c) g) := (hπD c g).symm
      _ = π ((DF ^ (c - 1)) f - ι a) := by rw [hg]
      _ = (DY ^ (c - 1)) (π f) := by rw [map_sub, hπa, sub_zero, hπD]
      _ = y.1 := hf
  have hfin_eq : finrank K (BottomLayer DY c) = finrank K (BottomLayer DX (p - c)) := by
    have h1 := finrank_bottomLayer_eq_blockCount (K := K) (u := uPY) hc1
    have h2 := finrank_bottomLayer_eq_blockCount (K := K) (u := uPX) (by omega : 1 ≤ p - c)
    have hhs := heller_shift_blockCount ι π hι_inj hπ_surj hexact hιP hπP hDp hfree
    rw [show DY = uPY - 1 from rfl, show DX = uPX - 1 from rfl, h1, h2]
    exact hhs.2 c hc1 (by omega)
  let e : BottomLayer DY c ≃ₗ[K] BottomLayer DX (p - c) :=
    LinearEquiv.ofBijective δ
      ⟨hδ_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin_eq).mp hδ_inj⟩
  refine ⟨e, fun z ↦ ?_⟩
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ z
  obtain ⟨f, hf⟩ := hlift_spec y
  obtain ⟨x, hx⟩ := hmem_num f (hf.symm ▸ y.2.1)
  have hcommF_pow : Commute (DF ^ (p - 1)) uAF := hcommF.pow_left (p - 1)
  have hcommY_pow : Commute (DY ^ (c - 1)) uAY := hcommY.pow_left (c - 1)
  let y' : layerNum DY c := ⟨uAY y.1, mapsTo_ker_inf_range_pow hcommY (c - 1) ⟨y.1, y.2, rfl⟩⟩
  let x' : layerNum DX (p - c) :=
    ⟨uAX x.1, mapsTo_ker_inf_range_pow hcommX (p - c - 1) ⟨x.1, x.2, rfl⟩⟩
  change rawFun y' = bottomLayerMap (uPX - 1) uAX hcommX (p - c) (rawFun y)
  have hf' : (DY ^ (c - 1)) (π (uAF f)) = y'.1 := by
    rw [hπA]
    have hc := LinearMap.congr_fun hcommY_pow.eq (π f)
    simp only [Module.End.mul_apply] at hc
    rw [hc, hf]
  have hx' : ι x'.1 = (DF ^ (p - 1)) (uAF f) := by
    change ι (uAX x.1) = _
    rw [hιA, hx]
    have hc := LinearMap.congr_fun hcommF_pow.eq f
    simp only [Module.End.mul_apply] at hc
    exact hc.symm
  rw [hraw_eq y f x hf hx, hraw_eq y' (uAF f) x' hf' hx']
  rfl

end EquivariantHellerLayer

/-! ### 4. Exact Degree-`p` Symonds Isomorphism and `S^p(J_w)` for `w ≤ p` -/

section ExactSymonds

variable {K : Type*} [Field K]

/-- **Frobenius submodule `J_w^(1) ⊂ S^p(J_w)`**: the `u`-stable subspace spanned by
`{ X_i ^ p : i : Fin w }`. -/
noncomputable abbrev frobSub (K : Type*) [Field K] (w p : ℕ) : Submodule K (PolyDeg K w p) :=
  purePSubmodule K p w

/-- Canonical Frobenius embedding `J_w ↪ S^p(J_w)` sending `v ↦ ∑ i, v i • X_i^p`. -/
noncomputable def frobEmb (K : Type*) [Field K] (w p : ℕ) : (Fin w → K) →ₗ[K] PolyDeg K w p where
  toFun v :=
    ⟨∑ i : Fin w, v i • (MvPolynomial.X i : MvPolynomial (Fin w) K) ^ p,
      MvPolynomial.IsHomogeneous.sum _ _ _ fun i _ ↦ by
        rw [← MvPolynomial.C_mul']
        simpa using (MvPolynomial.isHomogeneous_C (Fin w) (v i)).mul
          ((MvPolynomial.isHomogeneous_X K i).pow p)⟩
  map_add' v₁ v₂ := Subtype.ext <| by
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]; rfl
  map_smul' c v := Subtype.ext <| by
    change (∑ i : Fin w, (c * v i) • (MvPolynomial.X i : MvPolynomial (Fin w) K) ^ p) =
      c • ∑ i : Fin w, v i • (MvPolynomial.X i : MvPolynomial (Fin w) K) ^ p
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ by rw [mul_smul]

/-- **Equivariant retraction onto an embedded `J_q`** (`(u - 1)^q = 0`):
if `ι : J_q → M` intertwines `jordanBlock K q` and `u`, `(u - 1)^q = 0`, and `ι (e_0) ≠ 0`,
then there exists a `u`-equivariant retraction `r : M → J_q` with `r ∘ ι = id`. -/
lemma exists_equivariant_retraction_of_free {M : Type*} [AddCommGroup M] [Module K M]
    {q : ℕ} (hq : 1 ≤ q) {u : Module.End K M} (huq : (u - 1) ^ q = 0)
    (ι : (Fin q → K) →ₗ[K] M) (hι_map : ∀ v, ι (jordanBlock K q v) = u (ι v))
    (hne : ι (Pi.single ⟨0, hq⟩ 1) ≠ 0) :
    ∃ r : M →ₗ[K] (Fin q → K),
      (∀ x, r (u x) = jordanBlock K q (r x)) ∧ (∀ v, r (ι v) = v) := by
  classical
  let x₀ : M := ι (Pi.single ⟨0, hq⟩ 1)
  obtain ⟨W, hW⟩ := Submodule.exists_isCompl (Submodule.span K {x₀})
  let eSplit := Submodule.prodEquivOfIsCompl (Submodule.span K {x₀}) W hW
  let φ0 : Submodule.span K {x₀} →ₗ[K] K :=
    { toFun := fun z ↦ Classical.choose (Submodule.mem_span_singleton.mp z.2)
      map_add' := fun z₁ z₂ ↦ by
        have h1 := Classical.choose_spec (Submodule.mem_span_singleton.mp z₁.2)
        have h2 := Classical.choose_spec (Submodule.mem_span_singleton.mp z₂.2)
        have h12 := Classical.choose_spec (Submodule.mem_span_singleton.mp (z₁ + z₂).2)
        have heq : (Classical.choose (Submodule.mem_span_singleton.mp (z₁ + z₂).2) -
            (Classical.choose (Submodule.mem_span_singleton.mp z₁.2) +
             Classical.choose (Submodule.mem_span_singleton.mp z₂.2))) • x₀ = 0 := by
          rw [sub_smul, add_smul, h1, h2, h12]; exact sub_self _
        rcases smul_eq_zero.mp heq with h0 | hx0
        · exact sub_eq_zero.mp h0
        · exact absurd hx0 hne
      map_smul' := fun c z ↦ by
        have h1 := Classical.choose_spec (Submodule.mem_span_singleton.mp z.2)
        have h2 := Classical.choose_spec (Submodule.mem_span_singleton.mp (c • z).2)
        have heq : (Classical.choose (Submodule.mem_span_singleton.mp (c • z).2) -
            c * Classical.choose (Submodule.mem_span_singleton.mp z.2)) • x₀ = 0 := by
          rw [sub_smul, mul_smul, h1, h2]; exact sub_self _
        rcases smul_eq_zero.mp heq with h0 | hx0
        · exact sub_eq_zero.mp h0
        · exact absurd hx0 hne }
  let φ : M →ₗ[K] K := φ0.comp ((LinearMap.fst K _ _).comp eSplit.symm.toLinearMap)
  have hφx₀ : φ x₀ = 1 := by
    have hmem : x₀ ∈ Submodule.span K {x₀} := Submodule.subset_span (Set.mem_singleton x₀)
    have hsymm : eSplit.symm x₀ = (⟨x₀, hmem⟩, 0) := by
      apply eSplit.injective; rw [LinearEquiv.apply_symm_apply]; simp [eSplit]
    change φ0 (eSplit.symm x₀).1 = 1
    rw [hsymm]
    have hspec := Classical.choose_spec (Submodule.mem_span_singleton.mp hmem)
    have heq : (Classical.choose (Submodule.mem_span_singleton.mp hmem) - 1) • x₀ = 0 := by
      rw [sub_smul, one_smul, hspec, sub_self]
    rcases smul_eq_zero.mp heq with h0 | hx0
    · exact sub_eq_zero.mp h0
    · exact absurd hx0 hne
  let t : Module.End K M := u - 1
  let r₀ : M →ₗ[K] (Fin q → K) :=
    LinearMap.pi fun i : Fin q ↦ φ.comp (t ^ i.1)
  have hr₀_shift : ∀ x, r₀ (t x) = shift K q (r₀ x) := fun x ↦ by
    funext i
    simp only [r₀, LinearMap.pi_apply, LinearMap.comp_apply, shift]
    rw [← Module.End.mul_apply, ← pow_succ]
    by_cases hlt : i.1 + 1 < q
    · simp [hlt]
    · have heq : i.1 + 1 = q := by omega
      simp [heq, t, huq]
  have hr₀_u : ∀ x, r₀ (u x) = jordanBlock K q (r₀ x) := fun x ↦ by
    have hu_eq : u x = x + t x := by simp [t]
    rw [hu_eq, map_add, hr₀_shift]; rfl
  have hι_shift : ∀ (k : ℕ) (v : Fin q → K), ι ((shift K q ^ k) v) = (t ^ k) (ι v) := by
    intro k
    induction k with
    | zero => intro v; simp
    | succ k ih =>
      intro v; rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply]
      have h1 : ∀ w, ι (shift K q w) = t (ι w) := fun w ↦ by
        have hjb : shift K q w = jordanBlock K q w - w := by simp [jordanBlock]
        rw [hjb, map_sub, hι_map]; rfl
      rw [h1, ih]
  have hshift_single : ∀ (k : ℕ) (j : Fin q),
      (shift K q ^ k) (Pi.single j (1 : K)) =
        if h : k ≤ j.1 then Pi.single ⟨j.1 - k, by omega⟩ (1 : K) else 0 := by
    intro k
    induction k with
    | zero => intro j; simp
    | succ k ih =>
      intro j
      rw [pow_succ', Module.End.mul_apply, ih]
      by_cases h1 : k ≤ j.1
      · simp only [h1, ↓reduceDIte]
        by_cases h2 : k + 1 ≤ j.1
        · simp only [h2, ↓reduceDIte]
          funext i
          simp only [shift, LinearMap.pi_apply]
          by_cases hi : i.1 + 1 < q
          · simp only [hi, ↓reduceDIte, LinearMap.proj_apply, Pi.single_apply]
            have hiff : (⟨i.1 + 1, hi⟩ : Fin q) = ⟨j.1 - k, by omega⟩ ↔
                i = ⟨j.1 - (k + 1), by omega⟩ := by
              constructor <;> intro h <;> apply Fin.ext <;>
                have := congrArg Fin.val h <;> dsimp at * <;> omega
            simp [hiff]
          · have hne' : i ≠ ⟨j.1 - (k + 1), by omega⟩ := fun h ↦ by
              have := congrArg Fin.val h; dsimp at this; omega
            simp [hi, Pi.single_eq_of_ne hne']
        · simp only [h2, ↓reduceDIte]
          have hjk : j.1 - k = 0 := by omega
          funext i
          simp only [shift, LinearMap.pi_apply, Pi.zero_apply]
          split_ifs with hi
          · simp only [LinearMap.proj_apply]
            have hne' : (⟨i.1 + 1, hi⟩ : Fin q) ≠ ⟨j.1 - k, by omega⟩ := fun h ↦ by
              have := congrArg Fin.val h; dsimp at this; omega
            exact Pi.single_eq_of_ne hne' 1
          · rfl
      · have h2 : ¬ k + 1 ≤ j.1 := by omega
        simp [h1, h2]
  let A : Module.End K (Fin q → K) := r₀.comp ι
  have hA_inj : Function.Injective A := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    by_contra hvne
    have hex : ∃ j : Fin q, v j ≠ 0 := by
      by_contra hall; push Not at hall; exact hvne (funext hall)
    let S := Finset.univ.filter fun j : Fin q ↦ v j ≠ 0
    have hSne : S.Nonempty := by
      obtain ⟨j, hj⟩ := hex; exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
    let j₀ := S.max' hSne
    have hj₀ : v j₀ ≠ 0 := (Finset.mem_filter.mp (Finset.max'_mem S hSne)).2
    have hgt : ∀ j : Fin q, j₀ < j → v j = 0 := fun j hj ↦ by
      by_contra hne'
      exact not_lt_of_ge (Finset.le_max' S j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne'⟩)) hj
    have hv_sum : v = ∑ j : Fin q, v j • Pi.single j (1 : K) := by
      funext i; simp [Finset.sum_apply, Pi.single_apply]
    have hcoord := congrFun hv j₀
    rw [Pi.zero_apply] at hcoord
    change φ ((t ^ j₀.1) (ι v)) = 0 at hcoord
    rw [← hι_shift, hv_sum, map_sum, map_sum, map_sum] at hcoord
    rw [Finset.sum_eq_single j₀] at hcoord
    · rw [map_smul, map_smul, map_smul, hshift_single] at hcoord
      simp only [le_refl, ↓reduceDIte] at hcoord
      have hidx : (⟨j₀.1 - j₀.1, by omega⟩ : Fin q) = ⟨0, hq⟩ := Fin.ext (Nat.sub_self _)
      rw [hidx] at hcoord
      change v j₀ • φ x₀ = 0 at hcoord
      rw [hφx₀, smul_eq_mul, mul_one] at hcoord
      exact hj₀ hcoord
    · intro j _ hne'
      by_cases hlt : j < j₀
      · have hnot : ¬ j₀.1 ≤ j.1 := by exact not_le_of_gt hlt
        rw [map_smul, hshift_single]
        simp [hnot]
      · have hgt' : j₀ < j := lt_of_le_of_ne (not_lt.mp hlt) hne'.symm
        rw [hgt j hgt', zero_smul, map_zero, map_zero, map_zero]
    · intro h; exact (h (Finset.mem_univ j₀)).elim
  let eA : (Fin q → K) ≃ₗ[K] (Fin q → K) :=
    LinearEquiv.ofBijective A
      ⟨hA_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hA_inj⟩
  have hA_comm : ∀ v, eA (jordanBlock K q v) = jordanBlock K q (eA v) := fun v ↦ by
    change r₀ (ι (jordanBlock K q v)) = jordanBlock K q (r₀ (ι v))
    rw [hι_map, hr₀_u]
  refine ⟨eA.symm.toLinearMap.comp r₀, fun x ↦ ?_, fun v ↦ ?_⟩
  · change eA.symm (r₀ (u x)) = jordanBlock K q (eA.symm (r₀ x))
    apply eA.injective
    rw [LinearEquiv.apply_symm_apply, hr₀_u, hA_comm, LinearEquiv.apply_symm_apply]
  · change eA.symm (eA v) = v
    exact eA.symm_apply_apply v

/-- `frobEmb K w p : J_w ↪ S^p(J_w)` intertwines `jordanBlock K w` and
`polyDegAct K (jordanBlock K w) p` in characteristic `p`. -/
lemma frobEmb_equivariant (p : ℕ) [Fact p.Prime] [CharP K p] (w : ℕ) (v : Fin w → K) :
    frobEmb K w p (jordanBlock K w v) =
      polyDegAct K (jordanBlock K w) p (frobEmb K w p v) := by
  have hlin : (frobEmb K w p).comp (jordanBlock K w) =
      (polyDegAct K (jordanBlock K w) p).comp (frobEmb K w p) := by
    apply (Pi.basisFun K (Fin w)).ext; intro j
    apply Subtype.ext
    simp only [LinearMap.comp_apply, Pi.basisFun_apply]
    have hfrob_s : ∀ i : Fin w,
        (frobEmb K w p (Pi.single i (1 : K))).1 = (MvPolynomial.X i : MvPolynomial (Fin w) K) ^ p :=
      fun i ↦ by
        simp only [frobEmb, LinearMap.coe_mk, AddHom.coe_mk]
        rw [Finset.sum_eq_single i]
        · simp
        · intro l _ hl; simp [Pi.single_eq_of_ne hl]
        · intro h; exact (h (Finset.mem_univ i)).elim
    have hjb : jordanBlock K w (Pi.single j (1 : K)) =
        Pi.single j 1 + if h : 0 < j.1 then Pi.single ⟨j.1 - 1, by omega⟩ 1 else 0 := by
      funext i
      simp only [jordanBlock, LinearMap.add_apply, Module.End.one_apply, Pi.add_apply, shift,
        LinearMap.pi_apply]
      congr 1
      by_cases h1 : i.1 + 1 < w
      · simp only [h1, ↓reduceDIte, LinearMap.proj_apply]
        by_cases h2 : 0 < j.1
        · simp only [h2, ↓reduceDIte, Pi.single_apply]
          have hiff : (⟨i.1 + 1, h1⟩ : Fin w) = j ↔ i = ⟨j.1 - 1, by omega⟩ := by
            constructor <;> intro h <;> apply Fin.ext <;>
              have := congrArg Fin.val h <;> dsimp at * <;> omega
          simp [hiff]
        · simp only [h2, ↓reduceDIte, Pi.zero_apply]
          have hne : (⟨i.1 + 1, h1⟩ : Fin w) ≠ j := fun h ↦ by
            have := congrArg Fin.val h; dsimp at this; omega
          exact Pi.single_eq_of_ne hne 1
      · simp only [h1, ↓reduceDIte]
        by_cases h2 : 0 < j.1
        · simp only [h2, ↓reduceDIte]
          have hne : i ≠ ⟨j.1 - 1, by omega⟩ := fun h ↦ by
            have := congrArg Fin.val h; dsimp at this; omega
          exact (Pi.single_eq_of_ne (M := fun _ : Fin w ↦ K) hne (1 : K)).symm
        · simp [h2]
    change (frobEmb K w p (jordanBlock K w (Pi.single j 1))).1 =
      polyAct K (jordanBlock K w) (frobEmb K w p (Pi.single j 1)).1
    rw [hfrob_s, map_pow, hjb, map_add, Submodule.coe_add, hfrob_s]
    have hactX : polyAct K (jordanBlock K w) (MvPolynomial.X j) =
        MvPolynomial.X j + if h : 0 < j.1 then MvPolynomial.X ⟨j.1 - 1, by omega⟩ else 0 := by
      simp only [polyAct, MvPolynomial.aeval_X, hjb]
      by_cases h2 : 0 < j.1
      · simp only [h2, ↓reduceDIte, Pi.add_apply, add_smul, Finset.sum_add_distrib]
        congr 1
        · rw [Finset.sum_eq_single j]
          · simp
          · intro l _ hl; simp [Pi.single_eq_of_ne hl]
          · intro h; exact (h (Finset.mem_univ j)).elim
        · rw [Finset.sum_eq_single ⟨j.1 - 1, by omega⟩]
          · simp
          · intro l _ hl; simp [Pi.single_eq_of_ne hl]
          · intro h; exact (h (Finset.mem_univ _)).elim
      · simp only [h2, ↓reduceDIte, add_zero]
        rw [Finset.sum_eq_single j]
        · simp
        · intro l _ hl; simp [Pi.single_eq_of_ne hl]
        · intro h; exact (h (Finset.mem_univ j)).elim
    rw [hactX, add_pow_char]
    congr 1
    by_cases h2 : 0 < j.1
    · simp only [h2, ↓reduceDIte, hfrob_s]
    · simp [h2, zero_pow (Fact.out : p.Prime).ne_zero]
  exact LinearMap.congr_fun hlin v

/-- `jordanBlock K (m + w)` is block-triangular on `0 → K^m → K^(m + w) → K^w → 0`. -/
lemma jordanBlock_blockTriangular (m w : ℕ) :
    (∀ v : Fin m → K,
      jordanBlock K (m + w) (subIncl K m w v) = subIncl K m w (jordanBlock K m v)) ∧
    (∀ v : Fin (m + w) → K,
      quotProj K m w (jordanBlock K (m + w) v) = jordanBlock K w (quotProj K m w v)) := by
  constructor
  · intro v; funext i
    simp only [jordanBlock, subIncl, shift, LinearMap.add_apply, Module.End.one_apply, Pi.add_apply,
      LinearMap.coe_mk, AddHom.coe_mk, LinearMap.pi_apply]
    by_cases hi : i.1 < m
    · simp only [hi, ↓reduceDIte]
      by_cases hi1 : i.1 + 1 < m
      · have hi1' : i.1 + 1 < m + w := by omega
        simp [hi1, hi1']
      · by_cases hi1' : i.1 + 1 < m + w
        · simp [hi1, hi1']
        · simp [hi1, hi1']
    · have hi1' : ∀ h : i.1 + 1 < m + w, ¬ (⟨i.1 + 1, h⟩ : Fin (m + w)).1 < m := fun _ ↦ by
        dsimp; omega
      simp only [hi, ↓reduceDIte, zero_add]
      split_ifs with h1
      · simp [hi1' h1]
      · rfl
  · intro v; funext i
    simp only [jordanBlock, quotProj, shift, LinearMap.add_apply, Module.End.one_apply,
      Pi.add_apply, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.pi_apply]
    congr 1
    by_cases hi : i.1 + 1 < w
    · have hi' : m + i.1 + 1 < m + w := by omega
      simp only [hi, hi', ↓reduceDIte, LinearMap.proj_apply]
      rfl
    · have hi' : ¬ m + i.1 + 1 < m + w := by omega
      simp [hi, hi']

/-- Irreducible wrapper around a submodule `S ≤ M` providing a single canonical `AddCommGroup`,
`Module K`, and `FiniteDimensional K` structure with zero nested-`Submodule` or `TensorProduct`
`AddCommMonoid` instance diamonds. -/
def SubWrap {K M : Type*} [Field K] [AddCommMonoid M] [Module K M]
    (S : Submodule K M) : Type _ := S

instance instAddCommGroupSubWrap {K M : Type*} [Field K] [AddCommMonoid M] [Module K M]
    (S : Submodule K M) : AddCommGroup (SubWrap S) :=
  @Module.addCommMonoidToAddCommGroup K S _ _ _

instance instModuleSubWrap {K M : Type*} [Field K] [AddCommMonoid M] [Module K M]
    (S : Submodule K M) : Module K (SubWrap S) :=
  inferInstanceAs (Module K S)

def subWrapEquiv {M : Type*} [AddCommMonoid M] [Module K M] (S : Submodule K M) :
    SubWrap S ≃ₗ[K] S where
  toFun x := x
  invFun x := x
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

instance instFiniteDimensionalSubWrap {K M : Type*} [Field K] [AddCommMonoid M]
    [Module K M] [Module.Finite K M] (S : Submodule K M) : FiniteDimensional K (SubWrap S) := by
  let _ : AddCommGroup M := @Module.addCommMonoidToAddCommGroup K M _ _ _
  have _ : IsNoetherian K M := isNoetherian_of_isNoetherianRing_of_finite K M
  exact Module.Finite.of_injective (S.subtype.comp (subWrapEquiv S).toLinearMap)
    (Subtype.val_injective.comp (subWrapEquiv S).injective)

/-- Restriction of an endomorphism to an invariant submodule wrapped in `SubWrap S`. -/
def subWrapEnd {M : Type*} [AddCommMonoid M] [Module K M]
    (f : Module.End K M) {S : Submodule K M} (hS : ∀ x ∈ S, f x ∈ S) :
    Module.End K (SubWrap S) where
  toFun x := (subWrapEquiv S).symm ⟨f (subWrapEquiv S x).1, hS _ (subWrapEquiv S x).2⟩
  map_add' _x _y := (subWrapEquiv S).injective (Subtype.ext (map_add f _ _))
  map_smul' r _x := (subWrapEquiv S).injective (Subtype.ext (map_smul f r _))

/-- If `ψ : M →ₗ A` has an equivariant section `sec : A →ₗ M` (`ψ ∘ sec = id`),
then `blockCount u c = blockCount uA c + blockCount (subWrapEnd u hker) c` for every `c`. -/
private lemma blockCount_of_retraction {M A : Type*}
    [AddCommGroup M] [Module K M] [FiniteDimensional K M]
    [AddCommGroup A] [Module K A] [FiniteDimensional K A]
    (u : Module.End K M) (uA : Module.End K A)
    (ψ : M →ₗ[K] A) (sec : A →ₗ[K] M)
    (hψ_map : ∀ x, ψ (u x) = uA (ψ x)) (hsec_map : ∀ v, sec (uA v) = u (sec v))
    (hψ_sec : ∀ v, ψ (sec v) = v)
    (hker_inv : ∀ x ∈ LinearMap.ker ψ, u x ∈ LinearMap.ker ψ) (c : ℕ) :
    blockCount u c = blockCount uA c + blockCount (subWrapEnd u hker_inv) c := by
  let eSplit : M ≃ₗ[K] (A × SubWrap (LinearMap.ker ψ)) :=
    LinearEquiv.ofLinearMap
      { toFun := fun x ↦ (ψ x, (subWrapEquiv _).symm ⟨x - sec (ψ x), by
          rw [LinearMap.mem_ker, map_sub, hψ_sec, sub_self]⟩)
        map_add' := fun x y ↦ Prod.ext (map_add ψ x y) ((subWrapEquiv _).injective <|
          Subtype.ext <| by
            change x + y - sec (ψ (x + y)) = (x - sec (ψ x)) + (y - sec (ψ y))
            rw [map_add, map_add]; abel)
        map_smul' := fun r x ↦ Prod.ext (map_smul ψ r x) ((subWrapEquiv _).injective <|
          Subtype.ext <| by
            change r • x - sec (ψ (r • x)) = r • (x - sec (ψ x))
            rw [map_smul, map_smul, smul_sub]) }
      { toFun := fun pq ↦ sec pq.1 + (subWrapEquiv _ pq.2).1
        map_add' := fun pq₁ pq₂ ↦ by simp [map_add]; abel
        map_smul' := fun r pq ↦ by simp [map_smul] }
      (by
        apply LinearMap.ext; rintro ⟨a, x⟩
        refine Prod.ext ?_ ((subWrapEquiv _).injective <| Subtype.ext ?_)
        · change ψ (sec a + (subWrapEquiv _ x).1) = a
          rw [map_add, hψ_sec, LinearMap.mem_ker.mp (subWrapEquiv _ x).2, add_zero]
        · change sec a + (subWrapEquiv _ x).1 - sec (ψ (sec a + (subWrapEquiv _ x).1)) =
            (subWrapEquiv _ x).1
          rw [map_add, hψ_sec, LinearMap.mem_ker.mp (subWrapEquiv _ x).2, add_zero,
            add_sub_cancel_left])
      (by
        apply LinearMap.ext; intro x
        change sec (ψ x) + (x - sec (ψ x)) = x; abel)
  have heSplit_map : ∀ x, eSplit (u x) =
      LinearMap.prodMap uA (subWrapEnd u hker_inv) (eSplit x) := fun x ↦ by
    refine Prod.ext (hψ_map x) ((subWrapEquiv _).injective <| Subtype.ext ?_)
    change u x - sec (ψ (u x)) = u (x - sec (ψ x))
    rw [hψ_map, hsec_map, map_sub]
  rw [blockCount_conj' u (LinearMap.prodMap uA (subWrapEnd u hker_inv)) eSplit heSplit_map c,
    blockCount_prodMap]

/-- Helper: for `m + w = p ^ N` and `1 ≤ b < p`, the middle Koszul term `KoszulSubTerm K m w p b`
(wrapped via `SubWrap ⊤`) is free of rank `p ^ N` under `koszulSubAct`. -/
private lemma koszulSub_term_free (p : ℕ) [Fact p.Prime] [CharP K p]
    {N m w b : ℕ} (hN : 1 ≤ N) (hmw : m + w = p ^ N) (hb : 1 ≤ b) (hbp : b < p)
    (htop_inv : ∀ x ∈ (⊤ : Submodule K (KoszulSubTerm K m w p b)),
      koszulSubAct K (jordanBlock K (m + w)) (jordanBlock K m) p b x ∈
        (⊤ : Submodule K (KoszulSubTerm K m w p b))) :
    ((subWrapEnd (koszulSubAct K (jordanBlock K (m + w)) (jordanBlock K m) p b) htop_inv - 1) ^
        p ^ N = 0) ∧
    (∀ c', c' ≠ p ^ N →
      blockCount (subWrapEnd (koszulSubAct K (jordanBlock K (m + w)) (jordanBlock K m) p b)
        htop_inv) c' = 0) := by
  let q := p ^ N
  let uQ := jordanBlock K (m + w)
  let uA := jordanBlock K m
  let PSub := MvPolynomial.homogeneousSubmodule (Fin (m + w)) K (p - b)
  have : FiniteDimensional K (SubWrap PSub) := Module.Finite.equiv (subWrapEquiv PSub).symm
  let fP : Module.End K (SubWrap PSub) :=
    (subWrapEquiv PSub).symm.conj (polyDegAct K uQ (p - b))
  have hfP_map : ∀ z, subWrapEquiv PSub (fP z) = polyDegAct K uQ (p - b) (subWrapEquiv PSub z) :=
    fun z ↦ (subWrapEquiv PSub).apply_symm_apply _
  have hpoly_free :
      ((polyDegAct K uQ (p - b) - 1) ^ q = 0) ∧
      (∀ c', c' ≠ q → blockCount (polyDegAct K uQ (p - b)) c' = 0) := by
    have haux : ∀ {n : ℕ} (hn : n = p ^ N),
        ((polyDegAct K (jordanBlock K n) (p - b) - 1) ^ (p ^ N) = 0) ∧
        (∀ c', c' ≠ p ^ N → blockCount (polyDegAct K (jordanBlock K n) (p - b)) c' = 0) := by
      rintro _ rfl
      exact polyDeg_jordanBlock_prime_pow_free p hN (by omega) (by omega)
    exact haux hmw
  have hfP_pow : (fP - 1) ^ q = 0 := by
    have hconj : ∀ (k : ℕ) (z : SubWrap PSub),
        subWrapEquiv PSub (((fP - 1) ^ k) z) =
          ((polyDegAct K uQ (p - b) - 1) ^ k) (subWrapEquiv PSub z) := by
      intro k; induction k with
      | zero => intro z; simp
      | succ k ih =>
        intro z; rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply]
        simp only [LinearMap.sub_apply, Module.End.one_apply, map_sub, hfP_map, ih]
    apply LinearMap.ext; intro z
    apply (subWrapEquiv PSub).injective
    simp [hconj q z, hpoly_free.1]
  have hfP_free : ∀ c', c' ≠ q → blockCount fP c' = 0 := fun c' hc'q ↦ by
    rw [blockCount_conj' fP (polyDegAct K uQ (p - b)) (subWrapEquiv PSub) hfP_map c']
    exact hpoly_free.2 c' hc'q
  have huA_pow : extMap b uA ^ q = 1 := by
    rw [extMap_pow]
    have h1 : uA ^ (p ^ N) = 1 := jordanBlock_pow_prime_pow p (by omega : m ≤ p ^ N)
    rw [show q = p ^ N from rfl, h1, extMap_one]
  have hfP_pow1 : fP ^ q = 1 := by
    have h1 : (fP - 1) ^ (p ^ N) = 0 := hfP_pow
    rw [sub_one_pow_prime_pow p _ N] at h1
    exact sub_eq_zero.mp h1
  let eTopW : SubWrap (⊤ : Submodule K (KoszulSubTerm K m w p b)) ≃ₗ[K]
      (SubWrap PSub ⊗[K] (⋀[K]^b (Fin m → K))) :=
    ((subWrapEquiv _).trans Submodule.topEquiv).trans
      (TensorProduct.congr (subWrapEquiv PSub).symm (LinearEquiv.refl K _))
  have heTopW_map : ∀ z, eTopW (subWrapEnd (koszulSubAct K uQ uA p b) htop_inv z) =
      TensorProduct.map fP (extMap b uA) (eTopW z) := by
    intro z
    obtain ⟨t, rfl⟩ := ((subWrapEquiv _).trans Submodule.topEquiv).symm.surjective z
    refine TensorProduct.inductionOn t (fun f ω ↦ ?_) (fun x₁ x₂ h₁ h₂ ↦ by
      simp only [map_add, h₁, h₂])
    change TensorProduct.congr (subWrapEquiv PSub).symm (LinearEquiv.refl K _)
        (polyDegAct K uQ (p - b) f ⊗ₜ[K] extMap b uA ω) =
      TensorProduct.map fP (extMap b uA)
        (TensorProduct.congr (subWrapEquiv PSub).symm (LinearEquiv.refl K _) (f ⊗ₜ[K] ω))
    simp only [TensorProduct.congr_tmul, LinearEquiv.refl_apply, TensorProduct.map_tmul]
    congr 1
  have hpow_rhs : (TensorProduct.map fP (extMap b uA) - 1) ^ q = 0 := by
    rw [sub_one_pow_prime_pow p _ N, TensorProduct.map_pow, hfP_pow1, huA_pow,
      TensorProduct.map_one, sub_self]
  have hpow_tot : (subWrapEnd (koszulSubAct K uQ uA p b) htop_inv - 1) ^ q = 0 := by
    have hconj : ∀ (k : ℕ) z,
        eTopW (((subWrapEnd (koszulSubAct K uQ uA p b) htop_inv - 1) ^ k) z) =
          ((TensorProduct.map fP (extMap b uA) - 1) ^ k) (eTopW z) := by
      intro k; induction k with
      | zero => intro z; simp
      | succ k ih =>
        intro z; rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply]
        simp only [LinearMap.sub_apply, Module.End.one_apply, map_sub, heTopW_map, ih]
    apply LinearMap.ext; intro z
    apply eTopW.injective
    simp [hconj q z, hpow_rhs]
  refine ⟨hpow_tot, fun c' hc'q ↦ ?_⟩
  rw [blockCount_conj' _ _ eTopW heTopW_map c', blockCount_tensor_comm,
    blockCount_tensor_of_free_right p N (extMap b uA) huA_pow fP hfP_pow hfP_free c']
  exact ite_eq_right_iff.mpr fun h ↦ absurd h hc'q

/-- **Koszul-subspace Heller-shift walk**: for `m + w = p ^ N`, the kernel of
`polyDegQuot K m w p : S^p(J_{p^N}) ↠ S^p(J_w)` has non-free Jordan block counts equal to the
`(p - 1)`-fold Heller shift of `Λ^p(J_m)`. -/
private lemma koszulSub_blockCount_of_free (p : ℕ) [Fact p.Prime] [CharP K p]
    {N m w : ℕ} (hN : 1 ≤ N) (hmw : m + w = p ^ N)
    (hker_q : ∀ x ∈ LinearMap.ker (polyDegQuot K m w p),
      polyDegAct K (jordanBlock K (m + w)) p x ∈ LinearMap.ker (polyDegQuot K m w p))
    {c : ℕ} (hc1 : 1 ≤ c) (hcq : c < p ^ N) :
    blockCount (subWrapEnd (polyDegAct K (jordanBlock K (m + w)) p) hker_q) c =
      if Even (p - 1) then blockCount (extMap p (jordanBlock K m)) c
      else blockCount (extMap p (jordanBlock K m)) (p ^ N - c) := by
  have hp : p.Prime := Fact.out
  let q := p ^ N
  let uQ := jordanBlock K (m + w)
  let uA := jordanBlock K m
  let u := jordanBlock K w
  have hbt := jordanBlock_blockTriangular (K := K) m w
  obtain ⟨heq_diff, _, _, hker_quot, hker_mid, hker_top⟩ :=
    koszulSub_exact K hp.pos uQ uA u hbt.1 hbt.2
  let fWrap (b : ℕ) {S : Submodule K (KoszulSubTerm K m w p b)}
      (hS : ∀ x ∈ S, koszulSubAct K uQ uA p b x ∈ S) : Module.End K (SubWrap S) :=
    subWrapEnd (koszulSubAct K uQ uA p b) hS
  have htop_inv : ∀ b, ∀ x ∈ (⊤ : Submodule K (KoszulSubTerm K m w p b)),
      koszulSubAct K uQ uA p b x ∈ (⊤ : Submodule K (KoszulSubTerm K m w p b)) :=
    fun _ _ _ ↦ Submodule.mem_top
  have hterm_free : ∀ b (hb : 1 ≤ b) (hbp : b < p),
      ((fWrap b (htop_inv b) - 1) ^ q = 0) ∧
      (∀ c', c' ≠ q → blockCount (fWrap b (htop_inv b)) c' = 0) :=
    fun b hb hbp ↦ koszulSub_term_free p hN hmw hb hbp (htop_inv b)
  have hind : ∀ (d : ℕ) (hd : d ≤ p - 1),
      let b := p - d
      have hb1 : 1 ≤ b := by have := hp.pos; omega
      have hbp : b ≤ p := by omega
      have hinv_r : ∀ x ∈ LinearMap.range (koszulSubDiff K m w p b hb1 hbp),
          koszulSubAct K uQ uA p (b - 1) x ∈
            LinearMap.range (koszulSubDiff K m w p b hb1 hbp) := by
        rintro _ ⟨y, rfl⟩
        exact ⟨koszulSubAct K uQ uA p b y, heq_diff b hb1 hbp y⟩
      ∀ c', 1 ≤ c' → c' < q →
        blockCount (fWrap (b - 1) hinv_r) c' =
          if Even d then blockCount (extMap p uA) c'
          else blockCount (extMap p uA) (q - c') := by
    intro d
    induction d with
    | zero =>
      intro _ b hb1 hbp hinv_r c' hc'1 hc'q
      have hbp_eq : b = p := Nat.sub_zero p
      have hker_top_b : LinearMap.ker (koszulSubDiff K m w p b hb1 hbp) = ⊥ := by
        have haux : ∀ {b' : ℕ} (hb' : p = b') (h1 : 1 ≤ b') (h2 : b' ≤ p),
            LinearMap.ker (koszulSubDiff K m w p b' h1 h2) = ⊥ := by
          rintro _ rfl _ _; exact hker_top
        exact haux hbp_eq.symm hb1 hbp
      let eTop : SubWrap (⊤ : Submodule K (KoszulSubTerm K m w p b)) ≃ₗ[K]
          SubWrap (LinearMap.range (koszulSubDiff K m w p b hb1 hbp)) :=
        (((subWrapEquiv _).trans Submodule.topEquiv).trans
          (LinearEquiv.ofBijective (koszulSubDiff K m w p b hb1 hbp).rangeRestrict
            ⟨fun x y h ↦ by
              have h0 : koszulSubDiff K m w p b hb1 hbp (x - y) = 0 := by
                rw [map_sub, sub_eq_zero]; exact congrArg Subtype.val h
              have hmem : x - y ∈ LinearMap.ker (koszulSubDiff K m w p b hb1 hbp) := h0
              rw [hker_top_b, Submodule.mem_bot] at hmem
              exact sub_eq_zero.mp hmem,
             (koszulSubDiff K m w p b hb1 hbp).surjective_rangeRestrict⟩)).trans
          (subWrapEquiv _).symm
      let eExt : SubWrap (⊤ : Submodule K (KoszulSubTerm K m w p b)) ≃ₗ[K]
          (⋀[K]^p (Fin m → K)) :=
        ((subWrapEquiv _).trans Submodule.topEquiv).trans
          ((koszulSubCongr K hbp_eq).trans (koszulSubTopEquiv K m w p))
      have heTop_map : ∀ x, eTop (fWrap b (htop_inv b) x) =
          fWrap (b - 1) hinv_r (eTop x) := fun x ↦
        (subWrapEquiv _).injective (Subtype.ext (heq_diff b hb1 hbp (subWrapEquiv _ x).1))
      have heExt_map : ∀ x, eExt (fWrap b (htop_inv b) x) = extMap p uA (eExt x) := by
        have haux : ∀ {b' : ℕ} (hb' : p = b') (x : KoszulSubTerm K m w p b'),
            ((koszulSubCongr K hb'.symm).trans (koszulSubTopEquiv K m w p))
              (koszulSubAct K uQ uA p b' x) =
            extMap p uA (((koszulSubCongr K hb'.symm).trans (koszulSubTopEquiv K m w p)) x) := by
          rintro _ rfl x
          refine TensorProduct.inductionOn x (fun f ω ↦ ?_) (fun x₁ x₂ h₁ h₂ ↦ by
            simp only [map_add, h₁, h₂])
          have hfC : f.1 = MvPolynomial.C (f.1.coeff 0) := by
            apply MvPolynomial.ext; intro α
            by_cases hα : α = 0
            · subst hα; simp [MvPolynomial.coeff_C]
            · simp only [MvPolynomial.coeff_C, Ne.symm hα, ↓reduceIte]
              by_contra hne
              have hwt : Finsupp.weight 1 α = 0 := by simpa using f.2 hne
              apply hα; ext i
              have hsum : ∑ j, α j = 0 := by
                rw [← hwt, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
                simp
              exact Finset.sum_eq_zero_iff.mp hsum i (Finset.mem_univ i)
          have hact_f : polyDegAct K uQ (p - p) f = f := Subtype.ext <| by
            change polyAct K uQ f.1 = f.1
            rw [hfC, polyAct]; simp [MvPolynomial.algebraMap_eq]
          change koszulSubTopEquiv K m w p
              (polyDegAct K uQ (p - p) f ⊗ₜ[K] extMap p uA ω) =
            extMap p uA (koszulSubTopEquiv K m w p (f ⊗ₜ[K] ω))
          rw [hact_f]
          simp only [koszulSubTopEquiv, LinearEquiv.trans_apply, TensorProduct.congr_tmul,
            LinearEquiv.refl_apply, TensorProduct.lid_tmul, map_smul]
        intro x
        exact haux hbp_eq.symm (subWrapEquiv _ x).1
      rw [← blockCount_conj' _ _ eTop heTop_map c', blockCount_conj' _ _ eExt heExt_map c']
      simp
    | succ d ih =>
      intro hd b hb1 hbp hinv_r c' hc'1 hc'q
      have hblt : b < p := by omega
      have hstep_b : b + 1 = p - d := by omega
      have hker_inv_b : ∀ x ∈ LinearMap.ker (koszulSubDiff K m w p b hb1 hbp),
          koszulSubAct K uQ uA p b x ∈
            LinearMap.ker (koszulSubDiff K m w p b hb1 hbp) := fun x hx ↦ by
        rw [LinearMap.mem_ker, heq_diff b hb1 hbp x, LinearMap.mem_ker.mp hx, map_zero]
      let ιB : SubWrap (LinearMap.ker (koszulSubDiff K m w p b hb1 hbp)) →ₗ[K]
          SubWrap (⊤ : Submodule K (KoszulSubTerm K m w p b)) :=
        { toFun := fun x ↦ (subWrapEquiv _).symm ⟨(subWrapEquiv _ x).1, Submodule.mem_top⟩
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
      let πB : SubWrap (⊤ : Submodule K (KoszulSubTerm K m w p b)) →ₗ[K]
          SubWrap (LinearMap.range (koszulSubDiff K m w p b hb1 hbp)) :=
        (subWrapEquiv _).symm.toLinearMap.comp
          ((koszulSubDiff K m w p b hb1 hbp).rangeRestrict.comp
            (Submodule.topEquiv.toLinearMap.comp (subWrapEquiv _).toLinearMap))
      have hhs_b := heller_shift_blockCount
        (fA := fWrap b hker_inv_b)
        (fF := fWrap b (htop_inv b))
        (fB := fWrap (b - 1) hinv_r)
        ιB πB
        (fun a₁ a₂ h ↦ (subWrapEquiv _).injective (Subtype.ext
          (congrArg (fun z : SubWrap (⊤ : Submodule K (KoszulSubTerm K m w p b)) ↦
            (subWrapEquiv _ z).1) h)))
        ((subWrapEquiv _).symm.surjective.comp
          ((koszulSubDiff K m w p b hb1 hbp).surjective_rangeRestrict.comp
            (Submodule.topEquiv.surjective.comp (subWrapEquiv _).surjective)))
        (by
          ext x
          constructor
          · rintro ⟨y, rfl⟩
            rw [LinearMap.mem_ker]
            exact (subWrapEquiv _).injective (Subtype.ext
              (LinearMap.mem_ker.mp (subWrapEquiv _ y).2))
          · intro hx
            rw [LinearMap.mem_ker] at hx
            refine ⟨(subWrapEquiv _).symm ⟨(subWrapEquiv _ x).1, LinearMap.mem_ker.mpr
              (congrArg (fun t ↦ (subWrapEquiv _ t).1) hx)⟩,
              (subWrapEquiv _).injective (Subtype.ext rfl)⟩)
        (fun _ ↦ (subWrapEquiv _).injective (Subtype.ext rfl))
        (fun y ↦ (subWrapEquiv _).injective (Subtype.ext
          (heq_diff b hb1 hbp (subWrapEquiv _ y).1)))
        (hterm_free b hb1 hblt).1 (hterm_free b hb1 hblt).2
      rw [hhs_b.2 c' hc'1 hc'q]
      have hinv_next : ∀ x ∈ LinearMap.range (koszulSubDiff K m w p (p - d) (by omega)
          (by omega)),
          koszulSubAct K uQ uA p (p - d - 1) x ∈
            LinearMap.range (koszulSubDiff K m w p (p - d) (by omega) (by omega)) := by
        rintro _ ⟨y, rfl⟩
        exact ⟨koszulSubAct K uQ uA p (p - d) y, heq_diff (p - d) (by omega) (by omega) y⟩
      have hker_eq_range :
          LinearMap.ker (koszulSubDiff K m w p b hb1 hbp) =
            (LinearMap.range (koszulSubDiff K m w p (p - d) (by omega) (by omega))).map
              (koszulSubCongr K (by omega : p - d - 1 = b)).toLinearMap := by
        have hmid := hker_mid b hb1 hblt
        rw [hmid]
        have haux : ∀ {b1 : ℕ} (hb1' : b + 1 = b1) (hb1_1 : 1 ≤ b1) (hb1_p : b1 ≤ p),
            LinearMap.range ((koszulSubCongr K (Nat.add_sub_cancel b 1)).toLinearMap.comp
              (koszulSubDiff K m w p (b + 1) (by omega) hblt)) =
            (LinearMap.range (koszulSubDiff K m w p b1 hb1_1 hb1_p)).map
              (koszulSubCongr K (by omega : b1 - 1 = b)).toLinearMap := by
          rintro _ rfl _ _
          rw [LinearMap.range_comp]
        exact haux hstep_b (by omega) (by omega)
      let eCong : KoszulSubTerm K m w p (p - d - 1) ≃ₗ[K] KoszulSubTerm K m w p b :=
        koszulSubCongr K (by omega : p - d - 1 = b)
      have hker_iff : ∀ y, y ∈ LinearMap.ker (koszulSubDiff K m w p b hb1 hbp) ↔
          ∃ z ∈ LinearMap.range (koszulSubDiff K m w p (p - d) (by omega) (by omega)),
            eCong z = y := fun y ↦ by
        rw [hker_eq_range, Submodule.mem_map]; rfl
      let eStep : SubWrap (LinearMap.range (koszulSubDiff K m w p (p - d) (by omega)
            (by omega))) ≃ₗ[K]
          SubWrap (LinearMap.ker (koszulSubDiff K m w p b hb1 hbp)) :=
        { toFun := fun x ↦ (subWrapEquiv _).symm ⟨eCong (subWrapEquiv _ x).1,
            (hker_iff _).mpr ⟨_, (subWrapEquiv _ x).2, rfl⟩⟩
          invFun := fun y ↦ (subWrapEquiv _).symm ⟨eCong.symm (subWrapEquiv _ y).1, by
            rcases (hker_iff _).mp (subWrapEquiv _ y).2 with ⟨z, hz, hzeq⟩
            rw [← hzeq, eCong.symm_apply_apply]; exact hz⟩
          left_inv := fun x ↦ (subWrapEquiv _).injective (Subtype.ext (eCong.symm_apply_apply _))
          right_inv := fun y ↦ (subWrapEquiv _).injective (Subtype.ext (eCong.apply_symm_apply _))
          map_add' := fun _ _ ↦ (subWrapEquiv _).injective (Subtype.ext (map_add eCong _ _))
          map_smul' := fun _ _ ↦ (subWrapEquiv _).injective (Subtype.ext (map_smul eCong _ _)) }
      have heStep_map : ∀ x,
          eStep (fWrap (p - d - 1) hinv_next x) =
            fWrap b hker_inv_b (eStep x) := by
        have haux : ∀ {b' : ℕ} (hb' : b' = b) (x : KoszulSubTerm K m w p b'),
            koszulSubCongr K hb' (koszulSubAct K uQ uA p b' x) =
              koszulSubAct K uQ uA p b (koszulSubCongr K hb' x) := by
          rintro _ rfl _; rfl
        intro x
        exact (subWrapEquiv _).injective (Subtype.ext (haux (by omega) (subWrapEquiv _ x).1))
      rw [← blockCount_conj' _ _ eStep heStep_map (q - c'),
        ih (by omega) (q - c') (by omega) (by omega)]
      have hsub_sub : q - (q - c') = c' := Nat.sub_sub_self (le_of_lt hc'q)
      by_cases hev : Even d
      · have hodd : ¬ Even (d + 1) := by obtain ⟨t, ht⟩ := hev; intro ⟨s, hs⟩; omega
        simp [hev, hodd]
      · have hev' : Even (d + 1) := by
          obtain ⟨t, ht⟩ := Nat.not_even_iff_odd.mp hev; exact ⟨t + 1, by omega⟩
        simp [hev, hev', hsub_sub]
  have hfin := hind (p - 1) le_rfl
  have hp_sub : p - (p - 1) = 1 := by have := hp.pos; omega
  have hinv_r1 : ∀ x ∈ LinearMap.range (koszulSubDiff K m w p 1 le_rfl hp.pos),
      koszulSubAct K uQ uA p 0 x ∈
        LinearMap.range (koszulSubDiff K m w p 1 le_rfl hp.pos) := by
    rintro _ ⟨y, rfl⟩
    exact ⟨koszulSubAct K uQ uA p 1 y, heq_diff 1 le_rfl hp.pos y⟩
  let eZ := koszulSubZeroEquiv K m w p
  have hrange0_iff : ∀ y, y ∈ LinearMap.ker (polyDegQuot K m w p) ↔
      ∃ z ∈ LinearMap.range (koszulSubDiff K m w p 1 le_rfl hp.pos), eZ z = y := fun y ↦ by
    rw [hker_quot, LinearMap.mem_range]
    constructor
    · rintro ⟨t, rfl⟩; exact ⟨_, ⟨t, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨t, rfl⟩, rfl⟩; exact ⟨t, rfl⟩
  let e0 : SubWrap (LinearMap.range (koszulSubDiff K m w p 1 le_rfl hp.pos)) ≃ₗ[K]
      SubWrap (LinearMap.ker (polyDegQuot K m w p)) :=
    { toFun := fun x ↦ (subWrapEquiv _).symm ⟨eZ (subWrapEquiv _ x).1,
        (hrange0_iff _).mpr ⟨_, (subWrapEquiv _ x).2, rfl⟩⟩
      invFun := fun y ↦ (subWrapEquiv _).symm ⟨eZ.symm (subWrapEquiv _ y).1, by
        rcases (hrange0_iff _).mp (subWrapEquiv _ y).2 with ⟨z, hz, hzeq⟩
        rw [← hzeq, eZ.symm_apply_apply]; exact hz⟩
      left_inv := fun x ↦ (subWrapEquiv _).injective (Subtype.ext (eZ.symm_apply_apply _))
      right_inv := fun y ↦ (subWrapEquiv _).injective (Subtype.ext (eZ.apply_symm_apply _))
      map_add' := fun _ _ ↦ (subWrapEquiv _).injective (Subtype.ext (map_add eZ _ _))
      map_smul' := fun _ _ ↦ (subWrapEquiv _).injective (Subtype.ext (map_smul eZ _ _)) }
  have he0_map : ∀ x,
      e0 (fWrap 0 hinv_r1 x) =
        subWrapEnd (polyDegAct K uQ p) hker_q (e0 x) := by
    intro x
    apply (subWrapEquiv _).injective; apply Subtype.ext
    change koszulSubZeroEquiv K m w p
        (koszulSubAct K uQ uA p 0 (subWrapEquiv _ x).1) =
      polyDegAct K uQ p (koszulSubZeroEquiv K m w p (subWrapEquiv _ x).1)
    refine TensorProduct.inductionOn (subWrapEquiv _ x).1 (fun f ω ↦ ?_)
      (fun x₁ x₂ h₁ h₂ ↦ by simp only [map_add, h₁, h₂])
    have hact0 : extMap 0 uA ω = ω := by rw [extMap_zero]; rfl
    simp only [koszulSubAct, TensorProduct.map_tmul, hact0, koszulSubZeroEquiv,
      LinearEquiv.trans_apply, TensorProduct.congr_tmul, LinearEquiv.refl_apply,
      TensorProduct.rid_tmul, map_smul]
    rfl
  rw [← blockCount_conj' _ _ e0 he0_map c]
  have haux_sub : ∀ {b1 : ℕ} (hb1 : b1 = 1) (hb1_1 : 1 ≤ b1) (hb1_p : b1 ≤ p)
      (hinv1 : ∀ x ∈ LinearMap.range (koszulSubDiff K m w p b1 hb1_1 hb1_p),
        koszulSubAct K uQ uA p (b1 - 1) x ∈
          LinearMap.range (koszulSubDiff K m w p b1 hb1_1 hb1_p)),
      blockCount (fWrap (b1 - 1) hinv1) c =
      blockCount (fWrap 0 hinv_r1) c := by
    rintro _ rfl _ _ _; rfl
  rw [← haux_sub hp_sub (by omega) (by omega) _]
  exact hfin c hc1 hcq

/-- **Core exactness + splitting theorem for `S^p(J_w)` (`q = p^N`, `q / p ≤ w ≤ q`)**:
for any prime `p` (including `p = 2`), `N ≥ 1`, `q = p ^ N`, and `q / p ≤ w ≤ q`,
there exists a `u`-equivariant surjection `ψ : PolyDeg K w p →ₗ[K] (Fin (q / p) → K)`
satisfying:
1. `ψ (frobEmb K w p v) = quotProj K (w - q/p) (q/p) (v casted)` (via `Fin.cast`),
2. `PolyDeg K w p` splits `u`-equivariantly as `(Fin (q / p) → K) × SubWrap (ker ψ)` via a section
   `sec : (Fin (q / p) → K) →ₗ[K] PolyDeg K w p`, and
3. for every `1 ≤ c < q`:
   `blockCount (subWrapEnd (polyDegAct K (jordanBlock K w) p) hker_inv) c` equals
   `blockCount (extMap p (jordanBlock K (q - w))) (q - c)` if `Even (p - 1)` and
   `blockCount (extMap p (jordanBlock K (q - w))) c` if `Odd (p - 1)`. -/
private theorem symP_jordanBlock_split_core
    (p : ℕ) [Fact p.Prime] [CharP K p] {N w : ℕ} (hN : 1 ≤ N)
    (hw_lo : p ^ N / p ≤ w) (hw_hi : w ≤ p ^ N) :
    let q := p ^ N
    let u := jordanBlock K w
    let hcast_w : (w - q / p) + (q / p) = w := Nat.sub_add_cancel hw_lo
    let eCastW : (Fin ((w - q / p) + (q / p)) → K) ≃ₗ[K] (Fin w → K) :=
      LinearEquiv.funCongrLeft K K (finCongr hcast_w.symm)
    ∃ (ψ : PolyDeg K w p →ₗ[K] (Fin (q / p) → K))
      (sec : (Fin (q / p) → K) →ₗ[K] PolyDeg K w p)
      (hker_inv : ∀ x ∈ LinearMap.ker ψ, polyDegAct K u p x ∈ LinearMap.ker ψ),
      (∀ x, ψ (polyDegAct K u p x) = jordanBlock K (q / p) (ψ x)) ∧
      (∀ v, sec (jordanBlock K (q / p) v) = polyDegAct K u p (sec v)) ∧
      (∀ v, ψ (sec v) = v) ∧
      (∀ v, ψ (frobEmb K w p v) = quotProj K (w - q / p) (q / p) (eCastW.symm v)) ∧
      (∀ c, 1 ≤ c → c < q →
        blockCount (subWrapEnd (polyDegAct K u p) hker_inv) c =
          if Even (p - 1) then blockCount (extMap p (jordanBlock K (q - w))) (q - c)
          else blockCount (extMap p (jordanBlock K (q - w))) c) := by
  intro q u hcast_w eCastW
  have hp : p.Prime := Fact.out
  have hq_pos : 0 < q := pow_pos hp.pos N
  have hqp_eq : q / p = p ^ (N - 1) := by
    have hN1 : N = (N - 1) + 1 := (Nat.sub_add_cancel hN).symm
    change p ^ N / p = p ^ (N - 1)
    conv_lhs => rw [hN1, pow_succ]
    exact Nat.mul_div_cancel _ hp.pos
  have hqp_pos : 0 < q / p := by rw [hqp_eq]; exact pow_pos hp.pos (N - 1)
  have hqp_pow1 : (jordanBlock K (q / p)) ^ (q / p) = 1 := by
    rw [hqp_eq]; exact jordanBlock_pow_prime_pow p (le_refl (p ^ (N - 1)))
  have hqp_sub_pow : (polyDegAct K (jordanBlock K (q / p)) p - 1) ^ (q / p) = 0 := by
    rw [hqp_eq, sub_one_pow_prime_pow p _ (N - 1), polyDegAct_pow,
      jordanBlock_pow_prime_pow p (le_refl (p ^ (N - 1)))]
    apply LinearMap.ext; intro f; apply Subtype.ext
    change polyAct K (1 : Module.End K (Fin (p ^ (N - 1)) → K)) f.1 - f.1 = 0
    rw [polyAct_one, sub_self]
  have hfrob0_ne : frobEmb K (q / p) p (Pi.single ⟨0, hqp_pos⟩ (1 : K)) ≠ 0 := by
    intro h0
    have hval := congrArg (fun f : PolyDeg K (q / p) p ↦
      f.1.coeff (Finsupp.single ⟨0, hqp_pos⟩ p)) h0
    have hL : (frobEmb K (q / p) p (Pi.single ⟨0, hqp_pos⟩ (1 : K))).1 =
        (MvPolynomial.X ⟨0, hqp_pos⟩ : MvPolynomial (Fin (q / p)) K) ^ p := by
      simp only [frobEmb, LinearMap.coe_mk, AddHom.coe_mk]
      rw [Finset.sum_eq_single ⟨0, hqp_pos⟩]
      · simp
      · intro i _ hi; simp [Pi.single_eq_of_ne hi]
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [hL, MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial] at hval
    simp at hval
  obtain ⟨σ, hσ_map, hσ_retract⟩ := exists_equivariant_retraction_of_free hqp_pos hqp_sub_pow
    (frobEmb K (q / p) p) (frobEmb_equivariant p (q / p)) hfrob0_ne
  let castPoly : ∀ {a b : ℕ}, a = b → PolyDeg K a p ≃ₗ[K] PolyDeg K b p := by
    rintro a _ rfl; exact LinearEquiv.refl K _
  let ρ : PolyDeg K w p →ₗ[K] PolyDeg K (q / p) p :=
    (polyDegQuot K (w - q / p) (q / p) p).comp (castPoly hcast_w.symm).toLinearMap
  have hρ_map : ∀ x, ρ (polyDegAct K u p x) = polyDegAct K (jordanBlock K (q / p)) p (ρ x) := by
    have haux : ∀ {w' : ℕ} (hw' : (w - q / p) + (q / p) = w') (x : PolyDeg K w' p),
        polyDegQuot K (w - q / p) (q / p) p
          ((castPoly hw'.symm) (polyDegAct K (jordanBlock K w') p x)) =
          polyDegAct K (jordanBlock K (q / p)) p
            (polyDegQuot K (w - q / p) (q / p) p ((castPoly hw'.symm) x)) := by
      rintro _ rfl x
      have hbt := jordanBlock_blockTriangular (K := K) (w - q / p) (q / p)
      exact (koszulSub_exact K hp.pos _ _ _ hbt.1 hbt.2).2.1 x
    exact haux hcast_w
  let ψ : PolyDeg K w p →ₗ[K] (Fin (q / p) → K) := σ.comp ρ
  have hψ_map : ∀ x, ψ (polyDegAct K u p x) = jordanBlock K (q / p) (ψ x) := fun x ↦ by
    change σ (ρ (polyDegAct K u p x)) = jordanBlock K (q / p) (σ (ρ x))
    rw [hρ_map, hσ_map]
  have hψ_frob : ∀ v, ψ (frobEmb K w p v) = quotProj K (w - q / p) (q / p) (eCastW.symm v) := by
    have haux : ∀ {w' : ℕ} (hw' : (w - q / p) + (q / p) = w') (v : Fin w' → K),
        σ (polyDegQuot K (w - q / p) (q / p) p ((castPoly hw'.symm) (frobEmb K w' p v))) =
          quotProj K (w - q / p) (q / p)
            ((LinearEquiv.funCongrLeft K K (finCongr hw'.symm)).symm v) := by
      rintro _ rfl v
      have hquot_frob : polyDegQuot K (w - q / p) (q / p) p (frobEmb K ((w - q / p) + q / p) p v) =
          frobEmb K (q / p) p (quotProj K (w - q / p) (q / p) v) := Subtype.ext <| by
        change polyQuotAlgHom K (w - q / p) (q / p)
            (∑ i : Fin ((w - q / p) + q / p), v i • (MvPolynomial.X i) ^ p) =
          ∑ j : Fin (q / p), v ⟨(w - q / p) + j.1, by omega⟩ • (MvPolynomial.X j) ^ p
        rw [map_sum, Fin.sum_univ_add]
        have hleft0 : (∑ i : Fin (w - q / p),
            polyQuotAlgHom K (w - q / p) (q / p)
              (v (Fin.castAdd (q / p) i) • (MvPolynomial.X (Fin.castAdd (q / p) i)) ^ p)) = 0 :=
          Finset.sum_eq_zero fun i _ ↦ by
            rw [map_smul, map_pow, polyQuotAlgHom, MvPolynomial.aeval_X]
            have hlt : ¬ (w - q / p) ≤ (Fin.castAdd (q / p) i).1 := Nat.not_le_of_lt i.2
            rw [dite_eq_right_iff.mpr fun h ↦ absurd h hlt, zero_pow hp.ne_zero, smul_zero]
        rw [hleft0, zero_add]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [map_smul, map_pow, polyQuotAlgHom, MvPolynomial.aeval_X]
        have hge : (w - q / p) ≤ (Fin.natAdd (w - q / p) j).1 := Nat.le_add_right _ _
        simp only [hge, ↓reduceDIte]
        have hidx : (⟨(Fin.natAdd (w - q / p) j).1 - (w - q / p), by
            have := j.2; dsimp [Fin.natAdd]; omega⟩ : Fin (q / p)) = j :=
          Fin.ext (by simp [Fin.natAdd])
        rw [hidx]
        rfl
      change σ (polyDegQuot K (w - q / p) (q / p) p (frobEmb K ((w - q / p) + q / p) p v)) = _
      rw [hquot_frob, hσ_retract]
      rfl
    exact haux hcast_w
  have hcast_q : (q - w) + w = q := Nat.sub_add_cancel hw_hi
  let π₀ : PolyDeg K q p →ₗ[K] PolyDeg K w p :=
    (polyDegQuot K (q - w) w p).comp (castPoly hcast_q.symm).toLinearMap
  have hπ₀_map : ∀ x, π₀ (polyDegAct K (jordanBlock K q) p x) = polyDegAct K u p (π₀ x) := by
    have haux : ∀ {q' : ℕ} (hq' : (q - w) + w = q') (x : PolyDeg K q' p),
        polyDegQuot K (q - w) w p ((castPoly hq'.symm) (polyDegAct K (jordanBlock K q') p x)) =
          polyDegAct K u p (polyDegQuot K (q - w) w p ((castPoly hq'.symm) x)) := by
      rintro _ rfl x
      have hbt := jordanBlock_blockTriangular (K := K) (q - w) w
      exact (koszulSub_exact K hp.pos _ _ _ hbt.1 hbt.2).2.1 x
    exact haux hcast_q
  have hπ₀_surj : Function.Surjective π₀ := by
    have haux : ∀ {q' : ℕ} (hq' : (q - w) + w = q'),
        Function.Surjective ((polyDegQuot K (q - w) w p).comp (castPoly hq'.symm).toLinearMap) := by
      rintro _ rfl
      have hbt := jordanBlock_blockTriangular (K := K) (q - w) w
      exact (koszulSub_exact K hp.pos _ _ _ hbt.1 hbt.2).2.2.1
    exact haux hcast_q
  obtain ⟨hpow_q, F, _, _, _, fF, eQ, heQ_map, hfF_pow, hfF_free, hgen⟩ :=
    polyDeg_jordanBlock_prime_pow_deg_p (K := K) p hN
  let ι₀ : (Fin (q / p) → K) →ₗ[K] PolyDeg K q p :=
    eQ.symm.toLinearMap.comp (LinearMap.inl K (Fin (q / p) → K) F)
  have hι₀_map : ∀ v, ι₀ (jordanBlock K (q / p) v) =
      polyDegAct K (jordanBlock K q) p (ι₀ v) := fun v ↦ by
    apply eQ.injective
    change eQ (eQ.symm (jordanBlock K (q / p) v, 0)) =
      eQ (polyDegAct K (jordanBlock K q) p (eQ.symm (v, 0)))
    rw [LinearEquiv.apply_symm_apply, heQ_map, LinearEquiv.apply_symm_apply]
    simp only [LinearMap.prodMap_apply, map_zero]
    rfl
  let sec : (Fin (q / p) → K) →ₗ[K] PolyDeg K w p := π₀.comp ι₀
  have hsec_map : ∀ v, sec (jordanBlock K (q / p) v) = polyDegAct K u p (sec v) := fun v ↦ by
    change π₀ (ι₀ (jordanBlock K (q / p) v)) = polyDegAct K u p (π₀ (ι₀ v))
    rw [hι₀_map, hπ₀_map]
  have hψ_sec : ∀ v, ψ (sec v) = v := by
    let eLast : Fin (q / p) := ⟨q / p - 1, by omega⟩
    have hcomp_gen : ψ (sec (Pi.single eLast 1)) = Pi.single eLast 1 := by
      have hquot_alg_comm : ∀ (m n : ℕ) (g : MvPolynomial (Fin (m + n)) K),
          polyQuotAlgHom K m n (polyAct K (jordanBlock K (m + n)) g) =
            polyAct K (jordanBlock K n) (polyQuotAlgHom K m n g) := fun m n g ↦ by
        have hcomp : (polyQuotAlgHom K m n).comp (polyAct K (jordanBlock K (m + n))) =
            (polyAct K (jordanBlock K n)).comp (polyQuotAlgHom K m n) := by
          apply MvPolynomial.algHom_ext; intro i
          have h1 := congrArg Subtype.val ((koszulSub_exact K le_rfl
            (jordanBlock K (m + n)) (jordanBlock K m) (jordanBlock K n)
            (jordanBlock_blockTriangular m n).1 (jordanBlock_blockTriangular m n).2).2.1
            ⟨MvPolynomial.X i, MvPolynomial.isHomogeneous_X K i⟩)
          exact h1
        exact AlgHom.congr_fun hcomp g
      let castAlg : ∀ {a b : ℕ}, a = b → MvPolynomial (Fin a) K →ₐ[K] MvPolynomial (Fin b) K :=
        by rintro a _ rfl; exact AlgHom.id K _
      let φ : MvPolynomial (Fin q) K →ₐ[K] MvPolynomial (Fin (q / p)) K :=
        (polyQuotAlgHom K (w - q / p) (q / p)).comp
          ((castAlg hcast_w.symm).comp
            ((polyQuotAlgHom K (q - w) w).comp (castAlg hcast_q.symm)))
      have hφ_val : ∀ x : PolyDeg K q p, (ρ (π₀ x)).1 = φ x.1 := by
        have haux1 : ∀ {q' : ℕ} (hq' : (q - w) + w = q') (x : PolyDeg K q' p),
            (polyDegQuot K (q - w) w p (castPoly hq'.symm x)).1 =
              polyQuotAlgHom K (q - w) w (castAlg hq'.symm x.1) := by
          rintro _ rfl x; rfl
        have haux2 : ∀ {w' : ℕ} (hw' : (w - q / p) + q / p = w') (y : PolyDeg K w' p),
            (polyDegQuot K (w - q / p) (q / p) p (castPoly hw'.symm y)).1 =
              polyQuotAlgHom K (w - q / p) (q / p) (castAlg hw'.symm y.1) := by
          rintro _ rfl y; rfl
        intro x
        change (polyDegQuot K (w - q / p) (q / p) p
            (castPoly hcast_w.symm (polyDegQuot K (q - w) w p (castPoly hcast_q.symm x)))).1 = _
        rw [haux2 hcast_w, haux1 hcast_q]; rfl
      have hφ_comm : ∀ g : MvPolynomial (Fin q) K,
          φ (polyAct K (jordanBlock K q) g) = polyAct K (jordanBlock K (q / p)) (φ g) := by
        have haux1 : ∀ {q' : ℕ} (hq' : (q - w) + w = q') (g : MvPolynomial (Fin q') K),
            polyQuotAlgHom K (q - w) w (castAlg hq'.symm (polyAct K (jordanBlock K q') g)) =
              polyAct K (jordanBlock K w) (polyQuotAlgHom K (q - w) w (castAlg hq'.symm g)) := by
          rintro _ rfl g; exact hquot_alg_comm (q - w) w g
        have haux2 : ∀ {w' : ℕ} (hw' : (w - q / p) + q / p = w') (g : MvPolynomial (Fin w') K),
            polyQuotAlgHom K (w - q / p) (q / p)
              (castAlg hw'.symm (polyAct K (jordanBlock K w') g)) =
              polyAct K (jordanBlock K (q / p))
                (polyQuotAlgHom K (w - q / p) (q / p) (castAlg hw'.symm g)) := by
          rintro _ rfl g; exact hquot_alg_comm (w - q / p) (q / p) g
        intro g
        change polyQuotAlgHom K (w - q / p) (q / p)
            (castAlg hcast_w.symm
              (polyQuotAlgHom K (q - w) w (castAlg hcast_q.symm
                (polyAct K (jordanBlock K q) g)))) = _
        rw [haux1 hcast_q, haux2 hcast_w]; rfl
      have hφ_comm_pow : ∀ (k : ℕ) (g : MvPolynomial (Fin q) K),
          φ (polyAct K (jordanBlock K q ^ k) g) =
            polyAct K (jordanBlock K (q / p) ^ k) (φ g) := by
        intro k
        induction k with
        | zero => intro g; rw [pow_zero, pow_zero, polyAct_one, polyAct_one]
        | succ k ih =>
          intro g; rw [pow_succ', pow_succ', polyAct_mul, polyAct_mul, hφ_comm, ih]
      have hφ_Xlast : φ (MvPolynomial.X ⟨q - 1, by omega⟩) = MvPolynomial.X eLast := by
        have haux1 : ∀ {q' : ℕ} (hq' : (q - w) + w = q') (hq'_pos : 0 < q') (hw_pos : 0 < w),
            polyQuotAlgHom K (q - w) w (castAlg hq'.symm (MvPolynomial.X ⟨q' - 1, by omega⟩)) =
              MvPolynomial.X ⟨w - 1, by omega⟩ := by
          rintro _ rfl hq'_pos hw_pos
          simp only [castAlg, AlgHom.id_apply, polyQuotAlgHom, MvPolynomial.aeval_X]
          have hge : q - w ≤ (q - w) + w - 1 := by omega
          simp only [hge, ↓reduceDIte]
          congr 1; exact Fin.ext (by dsimp; omega)
        have haux2 : ∀ {w' : ℕ} (hw' : (w - q / p) + q / p = w') (hw'_pos : 0 < w'),
            polyQuotAlgHom K (w - q / p) (q / p)
                (castAlg hw'.symm (MvPolynomial.X ⟨w' - 1, by omega⟩)) =
              MvPolynomial.X eLast := by
          rintro _ rfl hw'_pos
          simp only [castAlg, AlgHom.id_apply, polyQuotAlgHom, MvPolynomial.aeval_X]
          have hge : w - q / p ≤ (w - q / p) + q / p - 1 := by omega
          simp only [hge, ↓reduceDIte]
          congr 1; exact Fin.ext (by dsimp [eLast]; omega)
        change polyQuotAlgHom K (w - q / p) (q / p)
            (castAlg hcast_w.symm (polyQuotAlgHom K (q - w) w
              (castAlg hcast_q.symm (MvPolynomial.X ⟨q - 1, by omega⟩)))) = _
        rw [haux1 hcast_q hq_pos (by omega), haux2 hcast_w (by omega)]
      have hρ_gen : ρ (sec (Pi.single eLast 1)) = frobEmb K (q / p) p (Pi.single eLast 1) := by
        apply Subtype.ext
        change (ρ (π₀ (ι₀ (Pi.single eLast 1)))).1 = _
        rw [hφ_val]
        have hgen' : (ι₀ (Pi.single eLast 1)).1 =
            ∏ i : Fin p, polyAct K (jordanBlock K q ^ (i.1 * (q / p)))
              (MvPolynomial.X ⟨q - 1, by omega⟩) := hgen
        rw [hgen', map_prod]
        have hfac : ∀ i : Fin p,
            φ (polyAct K (jordanBlock K q ^ (i.1 * (q / p))) (MvPolynomial.X ⟨q - 1, by omega⟩)) =
              MvPolynomial.X eLast := fun i ↦ by
          rw [hφ_comm_pow, hφ_Xlast, mul_comm, pow_mul, hqp_pow1, one_pow, polyAct_one]
        have hRHS : (frobEmb K (q / p) p (Pi.single eLast (1 : K))).1 =
            (MvPolynomial.X eLast : MvPolynomial (Fin (q / p)) K) ^ p := by
          simp only [frobEmb, LinearMap.coe_mk, AddHom.coe_mk]
          rw [Finset.sum_eq_single eLast]
          · simp
          · intro l _ hl; simp [Pi.single_eq_of_ne hl]
          · intro h; exact (h (Finset.mem_univ _)).elim
        rw [hRHS]
        simp_rw [hfac, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      change σ (ρ (sec (Pi.single eLast 1))) = Pi.single eLast 1
      rw [hρ_gen, hσ_retract]
    have hcomp_shift : ∀ (k : ℕ),
        ψ (sec ((shift K (q / p) ^ k) (Pi.single eLast 1))) =
          (shift K (q / p) ^ k) (Pi.single eLast 1) := by
      intro k
      induction k with
      | zero => simpa using hcomp_gen
      | succ k ih =>
        rw [pow_succ', Module.End.mul_apply]
        have h1 : ∀ w', ψ (sec (shift K (q / p) w')) = shift K (q / p) (ψ (sec w')) := fun w' ↦ by
          have hjb : shift K (q / p) w' = jordanBlock K (q / p) w' - w' := by simp [jordanBlock]
          rw [hjb, map_sub, map_sub, hsec_map, hψ_map]; simp [jordanBlock]
        rw [h1, ih]
    have hlin : ψ.comp sec = LinearMap.id := by
      apply (Pi.basisFun K (Fin (q / p))).ext; intro j
      simp only [LinearMap.comp_apply, LinearMap.id_apply, Pi.basisFun_apply]
      have hreach : (shift K (q / p) ^ (q / p - 1 - j.1)) (Pi.single eLast (1 : K)) =
          Pi.single j 1 := by
        have hstep : ∀ (k : ℕ) (hk : k ≤ q / p - 1),
            (shift K (q / p) ^ k) (Pi.single eLast (1 : K)) =
              Pi.single ⟨q / p - 1 - k, by omega⟩ (1 : K) := by
          intro k
          induction k with
          | zero => intro _; exact rfl
          | succ k ih =>
            intro hk
            rw [pow_succ', Module.End.mul_apply, ih (by omega)]
            funext i; simp only [shift, LinearMap.pi_apply]
            by_cases hi : i.1 + 1 < q / p
            · simp only [hi, ↓reduceDIte, LinearMap.proj_apply, Pi.single_apply]
              have hiff : (⟨i.1 + 1, hi⟩ : Fin (q / p)) = ⟨q / p - 1 - k, by omega⟩ ↔
                  i = ⟨q / p - 1 - (k + 1), by omega⟩ := by
                constructor <;> intro h <;> apply Fin.ext <;>
                  have := congrArg Fin.val h <;> dsimp at * <;> omega
              simp [hiff]
            · have hne' : i ≠ ⟨q / p - 1 - (k + 1), by omega⟩ := fun h ↦ by
                have := congrArg Fin.val h; dsimp at this; omega
              simp [hi, Pi.single_eq_of_ne hne']
        have h1 := hstep (q / p - 1 - j.1) (by omega)
        have hidx : (⟨q / p - 1 - (q / p - 1 - j.1), by omega⟩ : Fin (q / p)) = j :=
          Fin.ext (by dsimp; omega)
        rwa [hidx] at h1
      rw [← hreach]; exact hcomp_shift (q / p - 1 - j.1)
    exact fun v ↦ LinearMap.congr_fun hlin v
  have hker_inv : ∀ x ∈ LinearMap.ker ψ, polyDegAct K u p x ∈ LinearMap.ker ψ := fun x hx ↦ by
    rw [LinearMap.mem_ker, hψ_map, LinearMap.mem_ker.mp hx, map_zero]
  refine ⟨ψ, sec, hker_inv, hψ_map, hsec_map, hψ_sec, hψ_frob, ?_⟩
  let uq := jordanBlock K q
  let ψq : PolyDeg K q p →ₗ[K] (Fin (q / p) → K) := ψ.comp π₀
  have hψq_map : ∀ x, ψq (polyDegAct K uq p x) = jordanBlock K (q / p) (ψq x) := fun x ↦ by
    change ψ (π₀ (polyDegAct K uq p x)) = jordanBlock K (q / p) (ψ (π₀ x))
    rw [hπ₀_map, hψ_map]
  have hkerψq_inv : ∀ x ∈ LinearMap.ker ψq, polyDegAct K uq p x ∈ LinearMap.ker ψq := fun x hx ↦ by
    rw [LinearMap.mem_ker, hψq_map, LinearMap.mem_ker.mp hx, map_zero]
  let fKerψq : Module.End K (SubWrap (LinearMap.ker ψq)) :=
    subWrapEnd (polyDegAct K uq p) hkerψq_inv
  have hψq_ι₀ : ∀ v, ψq (ι₀ v) = v := hψ_sec
  let gF₀ : F ≃ₗ[K] LinearMap.ker ψq :=
    LinearEquiv.ofLinearMap
      { toFun := fun x ↦
          ⟨eQ.symm (0, x) - ι₀ (ψq (eQ.symm (0, x))), by
            rw [LinearMap.mem_ker, map_sub, hψq_ι₀, sub_self]⟩
        map_add' := fun x₁ x₂ ↦ Subtype.ext <| by
          have h0 : ((0 : Fin (q / p) → K), x₁ + x₂) = (0, x₁) + (0, x₂) := by simp
          change eQ.symm (0, x₁ + x₂) - ι₀ (ψq (eQ.symm (0, x₁ + x₂))) =
            (eQ.symm (0, x₁) - ι₀ (ψq (eQ.symm (0, x₁)))) +
            (eQ.symm (0, x₂) - ι₀ (ψq (eQ.symm (0, x₂))))
          rw [h0, map_add, map_add, map_add]; abel
        map_smul' := fun r x ↦ Subtype.ext <| by
          have h0 : ((0 : Fin (q / p) → K), r • x) = r • (0, x) := by simp
          change eQ.symm (0, r • x) - ι₀ (ψq (eQ.symm (0, r • x))) =
            r • (eQ.symm (0, x) - ι₀ (ψq (eQ.symm (0, x))))
          rw [h0, map_smul, map_smul, map_smul, smul_sub] }
      { toFun := fun y ↦ (eQ y.1).2
        map_add' := fun y₁ y₂ ↦ by simp [map_add]
        map_smul' := fun r y ↦ by simp [map_smul] }
      (by
        apply LinearMap.ext; rintro ⟨y, hy⟩
        apply Subtype.ext
        change eQ.symm (0, (eQ y).2) - ι₀ (ψq (eQ.symm (0, (eQ y).2))) = y
        have hdecomp : y = ι₀ (eQ y).1 + eQ.symm (0, (eQ y).2) := by
          apply eQ.injective
          rw [map_add, LinearEquiv.apply_symm_apply]
          change eQ y = eQ (eQ.symm ((eQ y).1, 0)) + (0, (eQ y).2)
          rw [LinearEquiv.apply_symm_apply]; ext <;> simp
        have h0 : ψq y = 0 := LinearMap.mem_ker.mp hy
        rw [hdecomp, map_add, hψq_ι₀] at h0
        have hv : (eQ y).1 = -ψq (eQ.symm (0, (eQ y).2)) := eq_neg_of_add_eq_zero_left h0
        conv_rhs => rw [hdecomp, hv, map_neg]
        abel)
      (by
        apply LinearMap.ext; intro x
        change (eQ (eQ.symm (0, x) - ι₀ (ψq (eQ.symm (0, x))))).2 = x
        rw [map_sub, LinearEquiv.apply_symm_apply]
        change x - (eQ (eQ.symm (ψq (eQ.symm (0, x)), 0))).2 = x
        rw [LinearEquiv.apply_symm_apply]; simp)
  let gF : F ≃ₗ[K] SubWrap (LinearMap.ker ψq) := gF₀.trans (subWrapEquiv _).symm
  have hgF_map : ∀ x, gF (fF x) = fKerψq (gF x) := fun x ↦ (subWrapEquiv _).injective <|
    Subtype.ext <| by
      have h0 : polyDegAct K uq p (eQ.symm (0, x)) = eQ.symm (0, fF x) := by
        apply eQ.injective; rw [heQ_map, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
        simp
      change eQ.symm (0, fF x) - ι₀ (ψq (eQ.symm (0, fF x))) =
        polyDegAct K uq p (eQ.symm (0, x) - ι₀ (ψq (eQ.symm (0, x))))
      rw [map_sub, h0, ← hι₀_map, ← hψq_map, h0]
  have hfKerψq_pow : (fKerψq - 1) ^ q = 0 := by
    have hpow_conj : ∀ (k : ℕ) (x : F), gF (((fF - 1) ^ k) x) = ((fKerψq - 1) ^ k) (gF x) := by
      intro k
      induction k with
      | zero => intro x; simp
      | succ k ih =>
        intro x; rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply]
        simp only [LinearMap.sub_apply, Module.End.one_apply, map_sub, hgF_map, ih]
    apply LinearMap.ext; intro y
    obtain ⟨x, rfl⟩ := gF.surjective y
    rw [← hpow_conj q x, hfF_pow, LinearMap.zero_apply, map_zero, LinearMap.zero_apply]
  have hfKerψq_free : ∀ c, c ≠ q → blockCount fKerψq c = 0 := fun c hcq ↦ by
    rw [← blockCount_conj' fF fKerψq gF hgF_map c]
    exact hfF_free c hcq
  have hkerπ₀_inv : ∀ x ∈ LinearMap.ker π₀, polyDegAct K uq p x ∈ LinearMap.ker π₀ := fun x hx ↦ by
    rw [LinearMap.mem_ker, hπ₀_map, LinearMap.mem_ker.mp hx, map_zero]
  let fKerπ₀ : Module.End K (SubWrap (LinearMap.ker π₀)) :=
    subWrapEnd (polyDegAct K uq p) hkerπ₀_inv
  let ιK : SubWrap (LinearMap.ker π₀) →ₗ[K] SubWrap (LinearMap.ker ψq) :=
    { toFun := fun x ↦ (subWrapEquiv _).symm ⟨(subWrapEquiv _ x).1, by
        rw [LinearMap.mem_ker]; change ψ (π₀ (subWrapEquiv _ x).1) = 0
        rw [LinearMap.mem_ker.mp (subWrapEquiv _ x).2, map_zero]⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let πK : SubWrap (LinearMap.ker ψq) →ₗ[K] SubWrap (LinearMap.ker ψ) :=
    { toFun := fun y ↦ (subWrapEquiv _).symm ⟨π₀ (subWrapEquiv _ y).1,
        LinearMap.mem_ker.mp (subWrapEquiv _ y).2⟩
      map_add' := fun _ _ ↦ (subWrapEquiv _).injective (Subtype.ext (map_add π₀ _ _))
      map_smul' := fun r _ ↦ (subWrapEquiv _).injective (Subtype.ext (map_smul π₀ r _)) }
  have hιK_inj : Function.Injective ιK := fun a b h ↦
    (subWrapEquiv _).injective
      (Subtype.ext (congrArg (fun z : SubWrap (LinearMap.ker ψq) ↦ (subWrapEquiv _ z).1) h))
  have hπK_surj : Function.Surjective πK := by
    intro y
    obtain ⟨z, hz⟩ := hπ₀_surj (subWrapEquiv _ y).1
    refine ⟨(subWrapEquiv _).symm ⟨z, by
      rw [LinearMap.mem_ker]; change ψ (π₀ z) = 0
      rw [hz]; exact LinearMap.mem_ker.mp (subWrapEquiv _ y).2⟩, ?_⟩
    exact (subWrapEquiv _).injective (Subtype.ext hz)
  have hexactK : LinearMap.range ιK = LinearMap.ker πK := by
    ext z
    constructor
    · rintro ⟨x, rfl⟩
      rw [LinearMap.mem_ker]
      exact (subWrapEquiv _).injective (Subtype.ext (LinearMap.mem_ker.mp (subWrapEquiv _ x).2))
    · intro hker
      rw [LinearMap.mem_ker] at hker
      refine ⟨(subWrapEquiv _).symm ⟨(subWrapEquiv _ z).1,
        LinearMap.mem_ker.mpr (congrArg (fun t ↦ (subWrapEquiv _ t).1) hker)⟩, ?_⟩
      exact (subWrapEquiv _).injective (Subtype.ext rfl)
  have hhs_top := heller_shift_blockCount (fA := fKerπ₀) (fF := fKerψq)
    (fB := subWrapEnd (polyDegAct K u p) hker_inv) ιK πK hιK_inj hπK_surj hexactK
    (fun _ ↦ (subWrapEquiv _).injective (Subtype.ext rfl))
    (fun y ↦ (subWrapEquiv _).injective (Subtype.ext (hπ₀_map (subWrapEquiv _ y).1)))
    hfKerψq_pow hfKerψq_free
  have hkoszul_bc : ∀ c, 1 ≤ c → c < q →
      blockCount fKerπ₀ c =
        if Even (p - 1) then blockCount (extMap p (jordanBlock K (q - w))) c
        else blockCount (extMap p (jordanBlock K (q - w))) (q - c) := by
    have htransport : ∀ {q' : ℕ} (hq' : (q - w) + w = q') (hN_q : q' = p ^ N)
        (hinv' : ∀ x ∈ LinearMap.ker
            ((polyDegQuot K (q - w) w p).comp (castPoly hq'.symm).toLinearMap),
          polyDegAct K (jordanBlock K q') p x ∈
            LinearMap.ker ((polyDegQuot K (q - w) w p).comp (castPoly hq'.symm).toLinearMap)),
        ∀ c, 1 ≤ c → c < q →
          blockCount (subWrapEnd (polyDegAct K (jordanBlock K q') p) hinv') c =
            if Even (p - 1) then blockCount (extMap p (jordanBlock K (q - w))) c
            else blockCount (extMap p (jordanBlock K (q - w))) (q - c) := by
      rintro _ rfl hN_q hinv' c hc1 hcq
      exact koszulSub_blockCount_of_free p hN hN_q hinv' hc1 hcq
    exact htransport hcast_q rfl hkerπ₀_inv
  intro c hc1 hcq
  rw [hhs_top.2 c hc1 hcq, hkoszul_bc (q - c) (by omega) (by omega),
    Nat.sub_sub_self (le_of_lt hcq)]

/-- **Exact `S^p(J_w)` for `1 ≤ w ≤ p` (closes `pairing-check.md` §2)**:
for every prime `p` (even `p = 2`), field `K` of characteristic `p`, and `1 ≤ w ≤ p`,
every non-free `C_p`-block count `1 ≤ c < p` of `S^p(J_w)` is `1` if `c = 1` and `0` otherwise
(so `S^p(J_w) ≅ J_1 ⊕ (free C_p-module)`). -/
theorem symP_jordanBlock_le_prime (p : ℕ) [Fact p.Prime] [CharP K p]
    {w : ℕ} (hw1 : 1 ≤ w) (hwp : w ≤ p) {c : ℕ} (hc1 : 1 ≤ c) (hcp : c < p) :
    blockCount (polyDegAct K (jordanBlock K w) p) c = if c = 1 then 1 else 0 := by
  have hp : p.Prime := Fact.out
  have h1 : p ^ 1 / p = 1 := by rw [pow_one, Nat.div_self hp.pos]
  obtain ⟨ψ, sec, hker_inv, hψ_map, hsec_map, hψ_sec, _, hker_bc⟩ :=
    symP_jordanBlock_split_core (K := K) p (N := 1) (w := w) le_rfl (by rw [h1]; omega)
      (by simpa using hwp)
  rw [blockCount_of_retraction _ _ ψ sec hψ_map hsec_map hψ_sec hker_inv c,
    hker_bc c hc1 (by simpa using hcp), blockCount_jordanBlock K (by rw [h1]; omega), h1]
  have hL0 : ∀ j, blockCount (extMap p (jordanBlock K (p ^ 1 - w))) j = 0 := fun j ↦
    blockCount_extMap_of_finrank_lt (jordanBlock K (p ^ 1 - w))
      (by rw [finrank_fin_fun, pow_one]; omega) j
  simp [hL0]

/-- **Exact Degree-`p` Symonds Isomorphism**:
for every odd prime `p`, field `K` of characteristic `p`, `N ≥ 1`, `q = p ^ N`, and
`q / p ≤ w ≤ q`, the non-free Jordan block multiplicities of `S^p(J_w)` are exact:
for every `1 ≤ c < q`,
`blockCount (S^p(J_w)) c = blockCount (Λ^p(J_{q - w})) (q - c) + [c = q / p]`. -/
theorem symP_jordanBlock_blockCount (p : ℕ) [Fact p.Prime] [CharP K p] (hp_odd : Odd p)
    {N w : ℕ} (hN : 1 ≤ N) (hw_lo : p ^ N / p ≤ w) (hw_hi : w ≤ p ^ N)
    {c : ℕ} (hc1 : 1 ≤ c) (hcq : c < p ^ N) :
    blockCount (polyDegAct K (jordanBlock K w) p) c =
      blockCount (extMap p (jordanBlock K (p ^ N - w))) (p ^ N - c) +
        if c = p ^ N / p then 1 else 0 := by
  have hp : p.Prime := Fact.out
  have hqp_pos : 0 < p ^ N / p := by
    have hple : p ≤ p ^ N := by simpa using Nat.pow_le_pow_right hp.pos hN
    exact Nat.div_pos hple hp.pos
  obtain ⟨ψ, sec, hker_inv, hψ_map, hsec_map, hψ_sec, _, hker_bc⟩ :=
    symP_jordanBlock_split_core (K := K) p hN hw_lo hw_hi
  have hev : Even (p - 1) := by
    obtain ⟨t, ht⟩ := hp_odd; exact ⟨t, by omega⟩
  rw [blockCount_of_retraction _ _ ψ sec hψ_map hsec_map hψ_sec hker_inv c,
    hker_bc c hc1 hcq, blockCount_jordanBlock K hqp_pos, ite_eq_left_iff.mpr (fun h ↦ absurd hev h),
    add_comm]

end ExactSymonds

/-! ### 5. Integral Lifting Lemma and Exact Frobenius-Quotient Theorem -/

section FrobeniusQuotient

variable {K : Type*} [Field K]

/-- The Frobenius-quotient space `S^p(J_w) / J_w^(1)`. -/
abbrev SymPModFrob (K : Type*) [Field K] (w p : ℕ) : Type _ :=
  PolyDeg K w p ⧸ frobSub K w p

/-- `frobSub K w p` coincides with `LinearMap.range (frobEmb K w p)`. -/
lemma frobSub_eq_range_frobEmb (w p : ℕ) :
    frobSub K w p = LinearMap.range (frobEmb K w p) := by
  have hsingle : ∀ j : Fin w,
      (frobEmb K w p (Pi.single j (1 : K))).1 = (MvPolynomial.X j : MvPolynomial (Fin w) K) ^ p :=
    fun j ↦ by
      simp only [frobEmb, LinearMap.coe_mk, AddHom.coe_mk]
      rw [Finset.sum_eq_single j]
      · simp
      · intro l _ hl; simp [Pi.single_eq_of_ne hl]
      · intro h; exact (h (Finset.mem_univ j)).elim
  apply le_antisymm
  · rw [frobSub, purePSubmodule, Submodule.span_le]
    rintro x ⟨j, rfl⟩
    exact ⟨Pi.single j 1, Subtype.ext (hsingle j)⟩
  · rintro _ ⟨v, rfl⟩
    have hv : frobEmb K w p v = ∑ j : Fin w, v j • frobEmb K w p (Pi.single j 1) := by
      simp_rw [← map_smul]
      rw [← map_sum]; congr 1
      funext i; simp [Finset.sum_apply, Pi.single_apply]
    rw [hv]
    refine Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ ?_
    refine Submodule.subset_span ⟨j, Subtype.ext (hsingle j).symm⟩

/-- `u`-stability of `frobSub K w p` under `polyDegAct K (jordanBlock K w) p`. -/
theorem frobSub_invariant (p : ℕ) [Fact p.Prime] [CharP K p] (w : ℕ) :
    Submodule.map (polyDegAct K (jordanBlock K w) p) (frobSub K w p) ≤ frobSub K w p := by
  rw [frobSub_eq_range_frobEmb]
  rintro _ ⟨_, ⟨v, rfl⟩, rfl⟩
  exact ⟨jordanBlock K w v, frobEmb_equivariant (K := K) p w v⟩

/-- The induced action of `J_w` on `S^p(J_w) / J_w^(1)`. -/
noncomputable def symPModFrobAct (p : ℕ) [Fact p.Prime] [CharP K p] (w : ℕ) :
    Module.End K (SymPModFrob K w p) :=
  Submodule.mapQ (frobSub K w p) (frobSub K w p)
    (polyDegAct K (jordanBlock K w) p)
    (by
      intro x hx
      exact frobSub_invariant (K := K) p w ⟨x, hx, rfl⟩)

/-- Iterated forward difference `Δ^r g(0) = ∑_{j=0}^r (-1)^(r - j) C(r, j) g(j)` over `ℤ`. -/
private def fwdDiff (r : ℕ) (g : ℕ → ℤ) : ℤ :=
  ∑ j ∈ Finset.range (r + 1), (-1 : ℤ) ^ (r - j) * (Nat.choose r j : ℤ) * g j

private lemma fwdDiff_zero (g : ℕ → ℤ) : fwdDiff 0 g = g 0 := by
  simp [fwdDiff]

private lemma fwdDiff_succ (r : ℕ) (g : ℕ → ℤ) :
    fwdDiff (r + 1) g = fwdDiff r (fun j ↦ g (j + 1)) - fwdDiff r g := by
  unfold fwdDiff
  rw [Finset.sum_range_succ']
  have h0 : (-1 : ℤ) ^ (r + 1 - 0) * (Nat.choose (r + 1) 0 : ℤ) * g 0 =
      -((-1 : ℤ) ^ (r - 0) * (Nat.choose r 0 : ℤ) * g 0) := by
    simp [pow_succ]
  rw [h0]
  have hsplit :
      (∑ k ∈ Finset.range (r + 1),
        (-1 : ℤ) ^ (r + 1 - (k + 1)) * (Nat.choose (r + 1) (k + 1) : ℤ) * g (k + 1)) =
      (∑ k ∈ Finset.range (r + 1), (-1 : ℤ) ^ (r - k) * (Nat.choose r k : ℤ) * g (k + 1)) +
      (∑ k ∈ Finset.range (r + 1),
        (-1 : ℤ) ^ (r - k) * (Nat.choose r (k + 1) : ℤ) * g (k + 1)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Nat.succ_sub_succ_eq_sub, Nat.choose_succ_succ, Nat.cast_add]; ring
  rw [hsplit]
  have hshift :
      (∑ k ∈ Finset.range (r + 1), (-1 : ℤ) ^ (r - k) * (Nat.choose r (k + 1) : ℤ) * g (k + 1)) =
      -(∑ k ∈ Finset.range r,
        (-1 : ℤ) ^ (r - (k + 1)) * (Nat.choose r (k + 1) : ℤ) * g (k + 1)) := by
    rw [Finset.sum_range_succ, Nat.choose_eq_zero_of_lt (Nat.lt_succ_self r)]
    simp only [Nat.cast_zero, mul_zero, zero_mul, add_zero, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkr : k < r := Finset.mem_range.mp hk
    have hsub : r - k = (r - (k + 1)) + 1 := by omega
    rw [hsub, pow_succ]; ring
  rw [hshift]
  have hr_sum :
      (∑ j ∈ Finset.range (r + 1), (-1 : ℤ) ^ (r - j) * (Nat.choose r j : ℤ) * g j) =
      (∑ k ∈ Finset.range r, (-1 : ℤ) ^ (r - (k + 1)) * (Nat.choose r (k + 1) : ℤ) * g (k + 1)) +
        (-1 : ℤ) ^ (r - 0) * (Nat.choose r 0 : ℤ) * g 0 :=
    Finset.sum_range_succ' _ r
  rw [hr_sum]; ring

private lemma fwdDiff_add (r : ℕ) (g₁ g₂ : ℕ → ℤ) :
    fwdDiff r (fun j ↦ g₁ j + g₂ j) = fwdDiff r g₁ + fwdDiff r g₂ := by
  unfold fwdDiff
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ by ring

private lemma fwdDiff_mul_left (r : ℕ) (c : ℤ) (g : ℕ → ℤ) :
    fwdDiff r (fun j ↦ c * g j) = c * fwdDiff r g := by
  unfold fwdDiff
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ by ring

private lemma fwdDiff_sum {ι : Type*} (s : Finset ι) (r : ℕ) (g : ι → ℕ → ℤ) :
    fwdDiff r (fun j ↦ ∑ i ∈ s, g i j) = ∑ i ∈ s, fwdDiff r (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [fwdDiff]
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [fwdDiff_add, ih]

private lemma fwdDiff_pow_both (r : ℕ) :
    (∀ n < r, fwdDiff r (fun j ↦ (j : ℤ) ^ n) = 0) ∧
    fwdDiff r (fun j ↦ (j : ℤ) ^ r) = (r.factorial : ℤ) := by
  induction r with
  | zero =>
    refine ⟨fun n hn ↦ by omega, ?_⟩
    simp [fwdDiff]
  | succ r ih =>
    have hdiff : ∀ n (j : ℕ), ((j + 1 : ℕ) : ℤ) ^ n - (j : ℤ) ^ n =
        ∑ k ∈ Finset.range n, (Nat.choose n k : ℤ) * (j : ℤ) ^ k := fun n j ↦ by
      rw [Nat.cast_add, Nat.cast_one, add_pow, Finset.sum_range_succ]
      simp only [one_pow, mul_one, Nat.choose_self, Nat.cast_one, add_sub_cancel_right]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    have hstep : ∀ n, fwdDiff (r + 1) (fun j ↦ (j : ℤ) ^ n) =
        ∑ k ∈ Finset.range n, (Nat.choose n k : ℤ) * fwdDiff r (fun j ↦ (j : ℤ) ^ k) := fun n ↦ by
      rw [fwdDiff_succ]
      have hsub : fwdDiff r (fun j ↦ ((j + 1 : ℕ) : ℤ) ^ n) - fwdDiff r (fun j ↦ (j : ℤ) ^ n) =
          fwdDiff r (fun j ↦ ((j + 1 : ℕ) : ℤ) ^ n - (j : ℤ) ^ n) := by
        unfold fwdDiff; rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hsub]
      simp_rw [hdiff n, fwdDiff_sum, fwdDiff_mul_left]
    constructor
    · intro n hn
      rw [hstep n]
      exact Finset.sum_eq_zero fun k hk ↦ by
        rw [ih.1 k (by have := Finset.mem_range.mp hk; omega), mul_zero]
    · rw [hstep (r + 1), Finset.sum_range_succ]
      have hlo : ∑ k ∈ Finset.range r, (Nat.choose (r + 1) k : ℤ) *
          fwdDiff r (fun j ↦ (j : ℤ) ^ k) = 0 :=
        Finset.sum_eq_zero fun k hk ↦ by rw [ih.1 k (Finset.mem_range.mp hk), mul_zero]
      rw [hlo, zero_add, ih.2, Nat.choose_succ_self_right, Nat.factorial_succ]
      push_cast; ring

private lemma monic_poly_mul {d₁ d₂ : ℕ} {f₁ f₂ : ℕ → ℤ}
    (h₁ : ∃ c : ℕ → ℤ, ∀ j, f₁ j = (j : ℤ) ^ d₁ + ∑ k ∈ Finset.range d₁, c k * (j : ℤ) ^ k)
    (h₂ : ∃ c : ℕ → ℤ, ∀ j, f₂ j = (j : ℤ) ^ d₂ + ∑ k ∈ Finset.range d₂, c k * (j : ℤ) ^ k) :
    ∃ c : ℕ → ℤ, ∀ j, f₁ j * f₂ j =
      (j : ℤ) ^ (d₁ + d₂) + ∑ k ∈ Finset.range (d₁ + d₂), c k * (j : ℤ) ^ k := by
  obtain ⟨c₁, hc₁⟩ := h₁
  obtain ⟨c₂, hc₂⟩ := h₂
  let a₁ : ℕ → ℤ := fun k ↦ if k < d₁ then c₁ k else if k = d₁ then 1 else 0
  let a₂ : ℕ → ℤ := fun k ↦ if k < d₂ then c₂ k else if k = d₂ then 1 else 0
  refine ⟨fun t ↦ ∑ k ∈ Finset.range (t + 1), a₁ k * a₂ (t - k), fun j ↦ ?_⟩
  have hf₁ : f₁ j = ∑ k ∈ Finset.range (d₁ + 1), a₁ k * (j : ℤ) ^ k := by
    rw [hc₁ j, Finset.sum_range_succ, add_comm]
    congr 1
    · refine Finset.sum_congr rfl fun k hk ↦ by simp [a₁, Finset.mem_range.mp hk]
    · simp [a₁]
  have hf₂ : f₂ j = ∑ k ∈ Finset.range (d₂ + 1), a₂ k * (j : ℤ) ^ k := by
    rw [hc₂ j, Finset.sum_range_succ, add_comm]
    congr 1
    · refine Finset.sum_congr rfl fun k hk ↦ by simp [a₂, Finset.mem_range.mp hk]
    · simp [a₂]
  rw [hf₁, hf₂]
  have hprod :
      (∑ k₁ ∈ Finset.range (d₁ + 1), a₁ k₁ * (j : ℤ) ^ k₁) *
        (∑ k₂ ∈ Finset.range (d₂ + 1), a₂ k₂ * (j : ℤ) ^ k₂) =
      ∑ t ∈ Finset.range (d₁ + d₂ + 1),
        (∑ k ∈ Finset.range (t + 1), a₁ k * a₂ (t - k)) * (j : ℤ) ^ t := by
    rw [Finset.sum_mul_sum, ← Finset.sum_product']
    have hsplit : ∀ t ∈ Finset.range (d₁ + d₂ + 1),
        (∑ k ∈ Finset.range (t + 1), a₁ k * a₂ (t - k)) * (j : ℤ) ^ t =
        ∑ p ∈ (Finset.range (d₁ + 1) ×ˢ Finset.range (d₂ + 1)).filter (fun p ↦ p.1 + p.2 = t),
          (a₁ p.1 * (j : ℤ) ^ p.1) * (a₂ p.2 * (j : ℤ) ^ p.2) := fun t _ ↦ by
      rw [Finset.sum_mul]
      have hnz : ∀ k ∈ Finset.range (t + 1),
          a₁ k * a₂ (t - k) * (j : ℤ) ^ t =
          if k ≤ d₁ ∧ t - k ≤ d₂ then (a₁ k * (j : ℤ) ^ k) * (a₂ (t - k) * (j : ℤ) ^ (t - k))
          else 0 := fun k hk ↦ by
        have hkt : k ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        split_ifs with hle
        · have hpow : (j : ℤ) ^ t = (j : ℤ) ^ k * (j : ℤ) ^ (t - k) := by
            rw [← pow_add, Nat.add_sub_of_le hkt]
          rw [hpow]; ring
        · by_cases h1 : k ≤ d₁
          · have h2 : ¬ t - k ≤ d₂ := fun h2 ↦ hle ⟨h1, h2⟩
            have ha2 : a₂ (t - k) = 0 := by simp [a₂]; omega
            rw [ha2]; ring
          · have ha1 : a₁ k = 0 := by simp [a₁]; omega
            rw [ha1]; ring
      rw [Finset.sum_congr rfl hnz, ← Finset.sum_filter]
      refine Finset.sum_nbij (fun k ↦ (k, t - k)) ?_ ?_ ?_ ?_
      · intro k hk
        rw [Finset.mem_filter, Finset.mem_range] at hk
        rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range]
        exact ⟨⟨by omega, by omega⟩, by omega⟩
      · intro k₁ _ k₂ _ h; exact congrArg Prod.fst h
      · rintro ⟨k₁, k₂⟩ hp
        rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
          Finset.mem_range] at hp
        refine ⟨k₁, ?_, Prod.ext rfl (by dsimp; omega)⟩
        rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range]
        exact ⟨by omega, by omega, by omega⟩
      · intro k _; rfl
    rw [Finset.sum_congr rfl hsplit,
      ← Finset.sum_fiberwise_of_maps_to (g := fun p : ℕ × ℕ ↦ p.1 + p.2)]
    intro p hp
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp
    rw [Finset.mem_range]; omega
  rw [hprod, Finset.sum_range_succ, add_comm]
  congr 1
  rw [Finset.sum_eq_single d₁]
  · simp [a₁, a₂]
  · intro k hk hne
    have hle : k ≤ d₁ + d₂ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    by_cases hlt : k < d₁
    · have ha2 : a₂ (d₁ + d₂ - k) = 0 := by simp [a₂]; omega
      rw [ha2, mul_zero]
    · have ha1 : a₁ k = 0 := by simp [a₁]; omega
      rw [ha1, zero_mul]
  · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h

private lemma descFactorial_int_poly (b : ℕ) :
    ∃ c : ℕ → ℤ, ∀ j : ℕ,
      (b.factorial : ℤ) * (Nat.choose j b : ℤ) =
        (j : ℤ) ^ b + ∑ k ∈ Finset.range b, c k * (j : ℤ) ^ k := by
  induction b with
  | zero => exact ⟨fun _ ↦ 0, fun j ↦ by simp⟩
  | succ b ih =>
    have hlin : ∃ c : ℕ → ℤ, ∀ j : ℕ,
        ((j : ℤ) - (b : ℤ)) = (j : ℤ) ^ 1 + ∑ k ∈ Finset.range 1, c k * (j : ℤ) ^ k :=
      ⟨fun _ ↦ -(b : ℤ), fun j ↦ by simp; ring⟩
    obtain ⟨c, hc⟩ := monic_poly_mul ih hlin
    refine ⟨c, fun j ↦ ?_⟩
    have hstep : ((b + 1).factorial : ℤ) * (Nat.choose j (b + 1) : ℤ) =
        ((b.factorial : ℤ) * (Nat.choose j b : ℤ)) * ((j : ℤ) - (b : ℤ)) := by
      have h1 : ((b + 1).factorial * Nat.choose j (b + 1) : ℕ) = j.descFactorial (b + 1) :=
        (Nat.descFactorial_eq_factorial_mul_choose j (b + 1)).symm
      have h2 : (b.factorial * Nat.choose j b : ℕ) = j.descFactorial b :=
        (Nat.descFactorial_eq_factorial_mul_choose j b).symm
      rw [← Nat.cast_mul, h1, ← Nat.cast_mul, h2, Nat.descFactorial_succ]
      by_cases hjb : b ≤ j
      · rw [Nat.cast_mul, Nat.cast_sub hjb]; ring
      · have h0 : j.descFactorial b = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
        rw [h0, mul_zero, Nat.cast_zero, zero_mul]
    rw [hstep, hc j]

private lemma fwdDiff_choose_pow_props (p b r : ℕ) :
    (p * b < r → fwdDiff r (fun j ↦ (Nat.choose j b : ℤ) ^ p) = 0) ∧
    (p * b = r → ((b.factorial : ℤ) ^ p) * fwdDiff r (fun j ↦ (Nat.choose j b : ℤ) ^ p) =
      (r.factorial : ℤ)) := by
  have hpow : ∀ m : ℕ, ∃ c : ℕ → ℤ, ∀ j : ℕ,
      ((b.factorial : ℤ) * (Nat.choose j b : ℤ)) ^ m =
        (j : ℤ) ^ (m * b) + ∑ k ∈ Finset.range (m * b), c k * (j : ℤ) ^ k := by
    intro m; induction m with
    | zero => exact ⟨fun _ ↦ 0, fun j ↦ by simp⟩
    | succ m ihm =>
      obtain ⟨c, hc⟩ := monic_poly_mul ihm (descFactorial_int_poly b)
      refine ⟨c, fun j ↦ ?_⟩
      rw [pow_succ, hc j, add_mul, one_mul]
  obtain ⟨c, hc⟩ := hpow p
  have hfac_ne : ((b.factorial : ℤ) ^ p) ≠ 0 := by
    positivity
  have hmul : ((b.factorial : ℤ) ^ p) * fwdDiff r (fun j ↦ (Nat.choose j b : ℤ) ^ p) =
      fwdDiff r (fun j ↦ (j : ℤ) ^ (p * b)) +
        ∑ k ∈ Finset.range (p * b), c k * fwdDiff r (fun j ↦ (j : ℤ) ^ k) := by
    rw [← fwdDiff_mul_left]
    have hfun : (fun j : ℕ ↦ (b.factorial : ℤ) ^ p * (Nat.choose j b : ℤ) ^ p) =
        fun j : ℕ ↦ (j : ℤ) ^ (p * b) + ∑ k ∈ Finset.range (p * b), c k * (j : ℤ) ^ k := by
      funext j; rw [← mul_pow, hc j]
    rw [hfun, fwdDiff_add, fwdDiff_sum]
    congr 1; refine Finset.sum_congr rfl fun k _ ↦ fwdDiff_mul_left r (c k) _
  constructor
  · intro hlt
    have h0 : ((b.factorial : ℤ) ^ p) * fwdDiff r (fun j ↦ (Nat.choose j b : ℤ) ^ p) = 0 := by
      rw [hmul, (fwdDiff_pow_both r).1 (p * b) hlt, zero_add]
      exact Finset.sum_eq_zero fun k hk ↦ by
        rw [(fwdDiff_pow_both r).1 k (lt_trans (Finset.mem_range.mp hk) hlt), mul_zero]
    exact (mul_eq_zero.mp h0).resolve_left hfac_ne
  · intro heq
    rw [hmul, heq, (fwdDiff_pow_both r).2]
    have hlo : ∑ k ∈ Finset.range r, c k * fwdDiff r (fun j ↦ (j : ℤ) ^ k) = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by
        rw [(fwdDiff_pow_both r).1 k (Finset.mem_range.mp hk), mul_zero]
    rw [hlo, add_zero]

private lemma prime_pow_factorial_v_p_one (p : ℕ) [Fact p.Prime] {N : ℕ} (hN : 1 ≤ N) :
    let q := p ^ N
    let m0 := q / p
    let c₀ := Nat.choose (q - 1) (m0 - 1) * ∏ r ∈ Finset.Icc 1 (p - 1), Nat.choose (r * m0) m0
    q.factorial = m0.factorial ^ p * (p * c₀) ∧ (c₀ : ZMod p) ≠ 0 := by
  intro q m0 c₀
  have hp : p.Prime := Fact.out
  have hq_eq : q = p * m0 := by
    have h1 : p ^ N = p * p ^ (N - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel hN]
    have hm0 : m0 = p ^ (N - 1) := by
      dsimp only [m0, q]; rw [h1, Nat.mul_div_cancel_left _ hp.pos]
    change p ^ N = p * m0
    rw [h1, hm0]
  have hm0_eq : m0 = p ^ (N - 1) := by
    have h1 : p ^ N = p * p ^ (N - 1) := by rw [← pow_succ', Nat.sub_add_cancel hN]
    dsimp only [m0, q]; rw [h1, Nat.mul_div_cancel_left _ hp.pos]
  have hm0_pos : 0 < m0 := by rw [hm0_eq]; exact pow_pos hp.pos _
  have hq_pos : 1 ≤ q := pow_pos hp.pos N
  have hind : ∀ k : ℕ, 1 ≤ k →
      (k * m0).factorial = m0.factorial ^ k * ∏ r ∈ Finset.Icc 1 k, Nat.choose (r * m0) m0 := by
    intro k hk
    induction k with
    | zero => omega
    | succ k ih =>
      by_cases hk0 : k = 0
      · subst hk0; simp
      · have hk1 : 1 ≤ k := by omega
        have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hnot : k + 1 ∉ Finset.Icc 1 k := by simp
        rw [hIcc, Finset.prod_insert hnot]
        have hch : (k * m0).factorial * m0.factorial * Nat.choose ((k + 1) * m0) m0 =
            ((k + 1) * m0).factorial := by
          have hsub : (k + 1) * m0 - m0 = k * m0 := by
            rw [add_mul, one_mul, Nat.add_sub_cancel]
          have hle : m0 ≤ (k + 1) * m0 := Nat.le_mul_of_pos_left m0 (by omega)
          have hmul := Nat.choose_mul_factorial_mul_factorial hle
          rw [hsub] at hmul
          linarith
        rw [← hch, ih hk1, pow_succ]; ring
  have htop : Nat.choose (p * m0) m0 = p * Nat.choose (q - 1) (m0 - 1) := by
    have hmul := Nat.add_one_mul_choose_eq (q - 1) (m0 - 1)
    have hq1 : q - 1 + 1 = p * m0 := by rw [Nat.sub_add_cancel hq_pos, hq_eq]
    have hm1 : m0 - 1 + 1 = m0 := Nat.sub_add_cancel hm0_pos
    rw [hq1, hm1] at hmul
    exact Nat.eq_of_mul_eq_mul_right hm0_pos (by linarith)
  have hfact : q.factorial = m0.factorial ^ p * (p * c₀) := by
    have hIcc : Finset.Icc 1 p = insert p (Finset.Icc 1 (p - 1)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; have := hp.two_le; omega
    have hnot : p ∉ Finset.Icc 1 (p - 1) := by
      simp; have := hp.two_le; omega
    have hstep := hind p hp.pos
    rw [← hq_eq, hIcc, Finset.prod_insert hnot, htop] at hstep
    rw [hstep]; dsimp only [c₀]; ring
  refine ⟨hfact, ?_⟩
  have hbin : ∀ n j, ((Polynomial.X + 1 : Polynomial (ZMod p)) ^ n).coeff j =
      (Nat.choose n j : ZMod p) := fun n j ↦ by
    rw [add_pow, Polynomial.finsetSum_coeff]
    have hterm : ∀ t ∈ Finset.range (n + 1),
        (Polynomial.X ^ t * (1 : Polynomial (ZMod p)) ^ (n - t) *
          (Nat.choose n t : Polynomial (ZMod p))).coeff j =
        if j = t then (Nat.choose n t : ZMod p) else 0 := fun t _ ↦ by
      rw [one_pow, mul_one, mul_comm, ← Polynomial.C_eq_natCast,
        Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq]
    by_cases hj : j ≤ n
    · simp [Finset.mem_range, hj]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd (Finset.mem_range.mp h) (by omega)),
        Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]
  have hch_q : ∀ k < q, (Nat.choose (q - 1) k : ZMod p) = (-1 : ZMod p) ^ k := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hlt
      have hpoly : (Polynomial.X + 1 : Polynomial (ZMod p)) *
          (Polynomial.X + 1) ^ (q - 1) = Polynomial.X ^ q + 1 := by
        rw [← pow_succ', Nat.sub_add_cancel hq_pos]
        dsimp only [q]
        rw [add_pow_char_pow, one_pow]
      have hcoeff := congrArg (fun f : Polynomial (ZMod p) ↦ f.coeff (k + 1)) hpoly
      have hLHS : ((Polynomial.X + 1 : Polynomial (ZMod p)) *
          (Polynomial.X + 1) ^ (q - 1)).coeff (k + 1) =
          ((Polynomial.X + 1 : Polynomial (ZMod p)) ^ (q - 1)).coeff k +
          ((Polynomial.X + 1 : Polynomial (ZMod p)) ^ (q - 1)).coeff (k + 1) := by
        rw [add_mul, one_mul, Polynomial.coeff_add, Polynomial.coeff_X_mul]
      have hRHS : (Polynomial.X ^ q + 1 : Polynomial (ZMod p)).coeff (k + 1) = 0 := by
        rw [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_one]
        simp [ne_of_lt hlt]
      rw [hLHS, hRHS, hbin, hbin, ih (by omega)] at hcoeff
      have hneg : (Nat.choose (q - 1) (k + 1) : ZMod p) = -((-1 : ZMod p) ^ k) :=
        eq_neg_of_add_eq_zero_right hcoeff
      rw [hneg, pow_succ]; ring
  have hch_r : ∀ r ∈ Finset.Icc 1 (p - 1), (Nat.choose (r * m0) m0 : ZMod p) = (r : ZMod p) := by
    intro r hr
    have hpoly : (Polynomial.X + 1 : Polynomial (ZMod p)) ^ (r * m0) =
        (Polynomial.X ^ m0 + 1) ^ r := by
      rw [mul_comm, pow_mul, hm0_eq, add_pow_char_pow, one_pow]
    have hcoeff := congrArg (fun f : Polynomial (ZMod p) ↦ f.coeff m0) hpoly
    have hRHS : ((Polynomial.X ^ m0 + 1 : Polynomial (ZMod p)) ^ r).coeff m0 = (r : ZMod p) := by
      rw [add_pow, Polynomial.finsetSum_coeff]
      rw [Finset.sum_eq_single 1]
      · rw [one_pow, mul_one, pow_one, mul_comm, ← Polynomial.C_eq_natCast,
          Polynomial.coeff_C_mul_X_pow, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
          Nat.choose_one_right]
      · intro t _ ht1
        rw [one_pow, mul_one, ← pow_mul, mul_comm, ← Polynomial.C_eq_natCast,
          Polynomial.coeff_C_mul_X_pow]
        have hne : m0 ≠ m0 * t := fun h ↦
          ht1 ((Nat.eq_of_mul_eq_mul_left hm0_pos (by simpa using h)).symm)
        simp [hne]
      · intro hnot
        exact absurd (Finset.mem_range.mpr (by have := (Finset.mem_Icc.mp hr).1; omega)) hnot
    rw [hbin, hRHS] at hcoeff
    exact hcoeff
  have hm0_le_q : m0 ≤ q := by rw [hq_eq]; exact Nat.le_mul_of_pos_left m0 hp.pos
  dsimp only [c₀]
  rw [Nat.cast_mul, Nat.cast_prod, hch_q (m0 - 1) (by omega)]
  refine mul_ne_zero (pow_ne_zero _ (by simp)) ?_
  rw [Finset.prod_congr rfl hch_r]
  refine Finset.prod_ne_zero_iff.mpr fun r hr ↦ ?_
  have hr' := Finset.mem_Icc.mp hr
  intro h0
  have hdvd : p ∣ r := (ZMod.natCast_eq_zero_iff r p).mp h0
  have := Nat.le_of_dvd (by omega) hdvd
  omega

private lemma choose_add_prime_pow_zmod (p : ℕ) [Fact p.Prime] (e j b : ℕ) (hb : b < p ^ e) :
    (Nat.choose (j + p ^ e) b : ZMod p) = (Nat.choose j b : ZMod p) := by
  have hpoly : (Polynomial.X + 1 : Polynomial (ZMod p)) ^ (j + p ^ e) =
      (Polynomial.X + 1) ^ j * (Polynomial.X ^ (p ^ e) + 1) := by
    rw [pow_add, add_pow_char_pow, one_pow]
  have hcoeff := congrArg (fun f : Polynomial (ZMod p) ↦ f.coeff b) hpoly
  have hbin : ∀ n k, ((Polynomial.X + 1 : Polynomial (ZMod p)) ^ n).coeff k =
      (Nat.choose n k : ZMod p) := fun n k ↦ by
    rw [add_pow, Polynomial.finsetSum_coeff]
    have hterm : ∀ t ∈ Finset.range (n + 1),
        (Polynomial.X ^ t * (1 : Polynomial (ZMod p)) ^ (n - t) *
          (Nat.choose n t : Polynomial (ZMod p))).coeff k =
        if k = t then (Nat.choose n t : ZMod p) else 0 := fun t _ ↦ by
      rw [one_pow, mul_one, mul_comm, ← Polynomial.C_eq_natCast,
        Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq]
    by_cases hk : k ≤ n
    · simp [Finset.mem_range, hk]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd (Finset.mem_range.mp h) (by omega)),
        Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]
  have hRHS : (((Polynomial.X + 1 : Polynomial (ZMod p)) ^ j) *
      (Polynomial.X ^ (p ^ e) + 1)).coeff b = (Nat.choose j b : ZMod p) := by
    rw [mul_add, mul_one, Polynomial.coeff_add, hbin]
    have h0 : (((Polynomial.X + 1 : Polynomial (ZMod p)) ^ j) *
        Polynomial.X ^ (p ^ e)).coeff b = 0 := by
      rw [Polynomial.coeff_mul_X_pow']
      simp [not_le.mpr hb]
    rw [h0, zero_add]
  rw [hbin, hRHS] at hcoeff
  exact hcoeff

private lemma fwdDiff_dvd_of_periodic (p : ℕ) [Fact p.Prime] (e : ℕ) {g : ℕ → ℤ}
    (hper : ∀ j, (g (j + p ^ e) : ZMod p) = (g j : ZMod p)) {r : ℕ} (hr : p ^ e ≤ r) :
    (p : ℤ) ∣ fwdDiff r g := by
  have hbase : ∀ h : ℕ → ℤ, (∀ j, (h (j + p ^ e) : ZMod p) = (h j : ZMod p)) →
      (p : ℤ) ∣ fwdDiff (p ^ e) h := by
    intro h hper'
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    unfold fwdDiff
    rw [Int.cast_sum]
    have hbin : ∀ j ∈ Finset.range (p ^ e + 1),
        (((-1 : ℤ) ^ (p ^ e - j) * (Nat.choose (p ^ e) j : ℤ) * h j : ℤ) : ZMod p) =
        if j = 0 then (-1 : ZMod p) ^ (p ^ e) * (h 0 : ZMod p)
        else if j = p ^ e then (h (p ^ e) : ZMod p) else 0 := fun j hj ↦ by
      have hle : j ≤ p ^ e := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      push_cast
      by_cases hj0 : j = 0
      · subst hj0; simp
      · by_cases hje : j = p ^ e
        · subst hje
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hj0),
            ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
          simp
        · simp only [hj0, hje, ↓reduceIte]
          have hch0 : (Nat.choose (p ^ e) j : ZMod p) = 0 := by
            have hpoly : (Polynomial.X + 1 : Polynomial (ZMod p)) ^ (p ^ e) =
                Polynomial.X ^ (p ^ e) + 1 := by rw [add_pow_char_pow, one_pow]
            have hc := congrArg (fun f : Polynomial (ZMod p) ↦ f.coeff j) hpoly
            have hL : ((Polynomial.X + 1 : Polynomial (ZMod p)) ^ (p ^ e)).coeff j =
                (Nat.choose (p ^ e) j : ZMod p) := by
              rw [add_pow, Polynomial.finsetSum_coeff]
              have hterm : ∀ t ∈ Finset.range (p ^ e + 1),
                  (Polynomial.X ^ t * (1 : Polynomial (ZMod p)) ^ (p ^ e - t) *
                    (Nat.choose (p ^ e) t : Polynomial (ZMod p))).coeff j =
                  if j = t then (Nat.choose (p ^ e) t : ZMod p) else 0 := fun t _ ↦ by
                rw [one_pow, mul_one, mul_comm, ← Polynomial.C_eq_natCast,
                  Polynomial.coeff_C_mul_X_pow]
              rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq]
              simp [Finset.mem_range, hle]
            rw [hL, Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_one] at hc
            simpa [hj0, hje] using hc
          rw [hch0, mul_zero, zero_mul]
    rw [Finset.sum_congr rfl hbin]
    have hpe_pos : 0 < p ^ e := pow_pos (Fact.out : p.Prime).pos e
    rw [Finset.sum_range_succ]
    have hsum_sub : ∑ k ∈ Finset.range (p ^ e),
        (if k = 0 then (-1 : ZMod p) ^ (p ^ e) * (h 0 : ZMod p)
         else if k = p ^ e then (h (p ^ e) : ZMod p) else 0) =
        (-1 : ZMod p) ^ (p ^ e) * (h 0 : ZMod p) := by
      rw [Finset.sum_eq_single 0]
      · simp
      · intro k hk hk0
        have hklt := Finset.mem_range.mp hk
        simp [hk0, ne_of_lt hklt]
      · intro h0; exact absurd (Finset.mem_range.mpr hpe_pos) h0
    rw [hsum_sub]
    have hne0 : p ^ e ≠ 0 := ne_of_gt hpe_pos
    simp only [hne0, ↓reduceIte]
    have hper0 : (h (p ^ e) : ZMod p) = (h 0 : ZMod p) := by
      simpa using hper' 0
    rw [hper0]
    by_cases hp2 : p = 2
    · subst hp2
      have hneg1 : (-1 : ZMod 2) = 1 := rfl
      rw [hneg1, one_pow, one_mul]
      have hadd2 : ∀ x : ZMod 2, x + x = 0 := fun x ↦ by fin_cases x <;> rfl
      exact hadd2 _
    · have hodd : Odd (p ^ e) := ((Fact.out : p.Prime).odd_of_ne_two hp2).pow
      rw [hodd.neg_one_pow]; ring
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hr
  clear hr
  induction d generalizing g with
  | zero => rw [add_zero]; exact hbase g hper
  | succ d ih =>
    rw [← add_assoc, fwdDiff_succ]
    refine dvd_sub (ih fun j ↦ ?_) (ih hper)
    have harg : j + p ^ e + 1 = (j + 1) + p ^ e := by omega
    rw [harg]; exact hper (j + 1)

private lemma int_orbit_sum_dvd_prime {α : Type*} (p : ℕ) [Fact p.Prime]
    (act : ZMod p → α → α)
    (hact_zero : ∀ x, act 0 x = x)
    (hact_add : ∀ a b x, act (a + b) x = act a (act b x))
    (H : α → ℤ) (hH : ∀ a x, H (act a x) = H x)
    (S : Finset α)
    (hinv : ∀ x ∈ S, ∀ a : ZMod p, act a x ∈ S)
    (hfree : ∀ x ∈ S, Function.Injective (fun a : ZMod p ↦ act a x)) :
    (p : ℤ) ∣ ∑ x ∈ S, H x := by
  classical
  have hmain : ∀ (n : ℕ) (T : Finset α), T.card = n →
      (∀ x ∈ T, ∀ a : ZMod p, act a x ∈ T) →
      (∀ x ∈ T, Function.Injective (fun a : ZMod p ↦ act a x)) →
      (p : ℤ) ∣ ∑ x ∈ T, H x := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro T hcard hTinv hTfree
      by_cases hne : T.Nonempty
      · obtain ⟨x₀, hx₀⟩ := hne
        let O : Finset α := Finset.univ.image (fun a : ZMod p ↦ act a x₀)
        have hOsub : O ⊆ T := by
          intro y hy
          rcases Finset.mem_image.mp hy with ⟨a, _, rfl⟩
          exact hTinv x₀ hx₀ a
        have hOcard : O.card = p := by
          rw [Finset.card_image_of_injective _ (hTfree x₀ hx₀), Finset.card_univ, ZMod.card]
        have hOsum : ∑ y ∈ O, H y = (p : ℤ) * H x₀ := by
          rw [Finset.sum_image (fun a _ b _ h ↦ hTfree x₀ hx₀ h)]
          simp only [hH, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
        have hrest_inv : ∀ y ∈ T \ O, ∀ a : ZMod p, act a y ∈ T \ O := by
          intro y hy a
          rw [Finset.mem_sdiff] at hy ⊢
          refine ⟨hTinv y hy.1 a, fun hmem ↦ hy.2 ?_⟩
          rcases Finset.mem_image.mp hmem with ⟨b, _, hb⟩
          refine Finset.mem_image.mpr ⟨b - a, Finset.mem_univ _, ?_⟩
          rw [sub_eq_add_neg, add_comm, hact_add, hb, ← hact_add, neg_add_cancel, hact_zero]
        have hrest_free : ∀ y ∈ T \ O, Function.Injective (fun a : ZMod p ↦ act a y) :=
          fun y hy ↦ hTfree y (Finset.mem_sdiff.mp hy).1
        have hrest_lt : (T \ O).card < n := by
          rw [Finset.card_sdiff_of_subset hOsub, hcard, hOcard]
          have hpos : 0 < p := (Fact.out : p.Prime).pos
          have hle : p ≤ n := by rw [← hOcard, ← hcard]; exact Finset.card_le_card hOsub
          omega
        have hsplit : ∑ x ∈ T, H x = (∑ x ∈ O, H x) + ∑ x ∈ T \ O, H x := by
          rw [add_comm, Finset.sum_sdiff hOsub]
        rw [hsplit, hOsum]
        exact dvd_add (dvd_mul_right _ _) (ih _ hrest_lt (T \ O) rfl hrest_inv hrest_free)
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
        exact dvd_zero _
  exact hmain S.card S rfl hinv hfree

private noncomputable def intShiftAlg (w : ℕ) :
    MvPolynomial (Fin w) ℤ →ₐ[ℤ] MvPolynomial (Fin w) ℤ :=
  MvPolynomial.aeval fun i : Fin w ↦
    MvPolynomial.X i + if h : 0 < i.1 then MvPolynomial.X ⟨i.1 - 1, by omega⟩ else 0

private noncomputable def intShiftDiff (w : ℕ) :
    Module.End ℤ (MvPolynomial (Fin w) ℤ) :=
  (intShiftAlg w).toLinearMap - LinearMap.id

private lemma intShiftAlg_pow_X (w : ℕ) (j : ℕ) (s : Fin w) :
    ((intShiftAlg w).toLinearMap ^ j) (MvPolynomial.X s) =
      ∑ b : Fin (s.1 + 1), (Nat.choose j b.1 : ℤ) •
        (MvPolynomial.X ⟨s.1 - b.1, by omega⟩ : MvPolynomial (Fin w) ℤ) := by
  induction j generalizing s with
  | zero =>
    simp only [pow_zero, Module.End.one_apply]
    rw [Finset.sum_eq_single ⟨0, Nat.zero_lt_succ _⟩]
    · simp
    · intro b _ hb
      have hb0 : b.1 ≠ 0 := fun h ↦ hb (Fin.ext h)
      rw [Nat.choose_eq_zero_of_lt (by omega : 0 < b.1)]; simp
    · intro h; exact absurd (Finset.mem_univ _) h
  | succ j ih =>
    rw [pow_succ', Module.End.mul_apply, ih s, map_sum]
    have hstep : ∀ b : Fin (s.1 + 1),
        (intShiftAlg w).toLinearMap ((Nat.choose j b.1 : ℤ) •
          (MvPolynomial.X ⟨s.1 - b.1, by omega⟩ : MvPolynomial (Fin w) ℤ)) =
        (Nat.choose j b.1 : ℤ) • MvPolynomial.X ⟨s.1 - b.1, by omega⟩ +
        if h : b.1 < s.1 then (Nat.choose j b.1 : ℤ) • MvPolynomial.X ⟨s.1 - (b.1 + 1), by omega⟩
        else 0 := fun b ↦ by
      rw [map_smul]
      change (Nat.choose j b.1 : ℤ) • intShiftAlg w (MvPolynomial.X ⟨s.1 - b.1, by omega⟩) = _
      simp only [intShiftAlg, MvPolynomial.aeval_X, smul_add]
      congr 1
      by_cases hlt : b.1 < s.1
      · have hpos : 0 < s.1 - b.1 := by omega
        simp only [hlt, hpos, ↓reduceDIte]
        congr 2
      · simp [hlt]
    rw [Finset.sum_congr rfl (fun b _ ↦ hstep b), Finset.sum_add_distrib]
    have hshift :
        (∑ b : Fin (s.1 + 1),
          if h : b.1 < s.1 then (Nat.choose j b.1 : ℤ) •
            (MvPolynomial.X ⟨s.1 - (b.1 + 1), by omega⟩ : MvPolynomial (Fin w) ℤ)
          else 0) =
        ∑ b : Fin (s.1 + 1),
          (if 0 < b.1 then (Nat.choose j (b.1 - 1) : ℤ) else 0) •
            (MvPolynomial.X ⟨s.1 - b.1, by omega⟩ : MvPolynomial (Fin w) ℤ) := by
      have hL : (∑ b : Fin (s.1 + 1),
          if h : b.1 < s.1 then (Nat.choose j b.1 : ℤ) •
            (MvPolynomial.X ⟨s.1 - (b.1 + 1), by omega⟩ : MvPolynomial (Fin w) ℤ)
          else 0) =
          ∑ b ∈ Finset.univ.filter (fun b : Fin (s.1 + 1) ↦ b.1 < s.1),
            (Nat.choose j b.1 : ℤ) • MvPolynomial.X ⟨s.1 - (b.1 + 1), by omega⟩ := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun b _ ↦ by by_cases h : b.1 < s.1 <;> simp [h]
      have hR : (∑ b : Fin (s.1 + 1),
          (if 0 < b.1 then (Nat.choose j (b.1 - 1) : ℤ) else 0) •
            (MvPolynomial.X ⟨s.1 - b.1, by omega⟩ : MvPolynomial (Fin w) ℤ)) =
          ∑ b ∈ Finset.univ.filter (fun b : Fin (s.1 + 1) ↦ 0 < b.1),
            (Nat.choose j (b.1 - 1) : ℤ) • MvPolynomial.X ⟨s.1 - b.1, by omega⟩ := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun b _ ↦ by by_cases h : 0 < b.1 <;> simp [h]
      rw [hL, hR]
      refine Finset.sum_nbij (fun b : Fin (s.1 + 1) ↦
          if h : b.1 < s.1 then ⟨b.1 + 1, by omega⟩ else ⟨0, Nat.zero_lt_succ _⟩) ?_ ?_ ?_ ?_
      · intro b hb
        rw [Finset.mem_filter] at hb ⊢
        simp only [hb.2, ↓reduceDIte]
        exact ⟨Finset.mem_univ _, Nat.succ_pos _⟩
      · intro b₁ hb₁ b₂ hb₂ h
        rw [Finset.mem_coe, Finset.mem_filter] at hb₁ hb₂
        simp only [hb₁.2, hb₂.2, ↓reduceDIte] at h
        exact Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)
      · intro c hc
        rw [Finset.mem_coe, Finset.mem_filter] at hc
        have hcpos : 0 < c.1 := hc.2
        have hclt : c.1 - 1 < s.1 := by omega
        refine ⟨⟨c.1 - 1, by omega⟩, ?_, ?_⟩
        · rw [Finset.mem_coe, Finset.mem_filter]
          exact ⟨Finset.mem_univ _, hclt⟩
        · simp only [hclt, ↓reduceDIte]
          apply Fin.ext; dsimp; omega
      · intro b hb
        rw [Finset.mem_filter] at hb
        simp only [hb.2, ↓reduceDIte, Nat.add_sub_cancel]
    rw [hshift, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [← add_smul]
    congr 1
    by_cases h0 : 0 < b.1
    · have hb : b.1 = (b.1 - 1) + 1 := by omega
      have hb' : (b.1 - 1).succ = b.1 := by omega
      simp only [h0, ↓reduceIte]
      conv_rhs => rw [hb, Nat.choose_succ_succ, Nat.cast_add]
      rw [hb']; ring
    · have hb0 : b.1 = 0 := by omega
      simp [hb0]

private lemma intShiftDiff_pow_X_pow (p : ℕ) [Fact p.Prime] (w r : ℕ) (s : Fin w) :
    ((intShiftDiff w) ^ r) ((MvPolynomial.X s : MvPolynomial (Fin w) ℤ) ^ p) =
      ∑ f : ZMod p → Fin (s.1 + 1),
        fwdDiff r (fun j ↦ ∏ t : ZMod p, (Nat.choose j (f t).1 : ℤ)) •
          (∏ t : ZMod p, (MvPolynomial.X ⟨s.1 - (f t).1, by omega⟩ : MvPolynomial (Fin w) ℤ)) := by
  have hcomm : Commute (intShiftAlg w).toLinearMap (-1 : Module.End ℤ _) := by
    rw [Commute, SemiconjBy]; apply LinearMap.ext; intro g; simp
  have hsub_eq : intShiftDiff w = (intShiftAlg w).toLinearMap + (-1 : Module.End ℤ _) :=
    sub_eq_add_neg _ _
  have hbin : (intShiftDiff w) ^ r =
      ∑ j ∈ Finset.range (r + 1),
        ((-1 : ℤ) ^ (r - j) * (Nat.choose r j : ℤ)) • ((intShiftAlg w).toLinearMap ^ j) := by
    rw [hsub_eq, hcomm.add_pow]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    apply LinearMap.ext; intro g
    have hneg_pow : ∀ k (x : MvPolynomial (Fin w) ℤ),
        ((-1 : Module.End ℤ (MvPolynomial (Fin w) ℤ)) ^ k) x = (-1 : ℤ) ^ k • x := by
      intro k; induction k with
      | zero => intro x; simp
      | succ k ih =>
        intro x; rw [pow_succ', Module.End.mul_apply, ih, pow_succ', mul_smul]; simp
    simp only [Module.End.mul_apply, hneg_pow, Module.End.natCast_apply, LinearMap.smul_apply]
    rw [map_zsmul, map_nsmul, ← natCast_zsmul, smul_smul]
  have hpow_alg : ∀ j : ℕ, ((intShiftAlg w).toLinearMap ^ j)
      ((MvPolynomial.X s : MvPolynomial (Fin w) ℤ) ^ p) =
      (((intShiftAlg w).toLinearMap ^ j) (MvPolynomial.X s)) ^ p := by
    intro j
    have h1 : ((intShiftAlg w).toLinearMap ^ j) 1 = 1 := by
      induction j with
      | zero => simp
      | succ j ih => rw [pow_succ', Module.End.mul_apply, ih]; exact map_one (intShiftAlg w)
    have hmul : ∀ g₁ g₂, ((intShiftAlg w).toLinearMap ^ j) (g₁ * g₂) =
        ((intShiftAlg w).toLinearMap ^ j) g₁ * ((intShiftAlg w).toLinearMap ^ j) g₂ := by
      clear h1
      induction j with
      | zero => intro g₁ g₂; simp
      | succ j ih =>
        intro g₁ g₂
        rw [pow_succ', Module.End.mul_apply, Module.End.mul_apply, Module.End.mul_apply, ih]
        exact map_mul (intShiftAlg w) _ _
    induction p with
    | zero => simpa using h1
    | succ k ihk => rw [pow_succ, pow_succ, hmul, ihk]
  have hcard : (Finset.univ : Finset (ZMod p)).card = p := by simp
  have hexpand : ∀ j : ℕ,
      (((intShiftAlg w).toLinearMap ^ j) (MvPolynomial.X s)) ^ p =
      ∑ f : ZMod p → Fin (s.1 + 1),
        (∏ t : ZMod p, (Nat.choose j (f t).1 : ℤ)) •
          (∏ t : ZMod p, (MvPolynomial.X ⟨s.1 - (f t).1, by omega⟩ : MvPolynomial (Fin w) ℤ)) := by
    intro j
    rw [intShiftAlg_pow_X w j s]
    conv_lhs => rw [← hcard, ← Finset.prod_const, Finset.prod_univ_sum]
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    simp_rw [zsmul_eq_mul]
    rw [Finset.prod_mul_distrib]
    congr 1; simp
  rw [hbin, LinearMap.sum_apply]
  simp_rw [LinearMap.smul_apply, hpow_alg, hexpand, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  unfold fwdDiff
  rw [Finset.sum_smul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [smul_smul]

private lemma map_intShiftDiff_pow {R : Type*} [Field R] (w r : ℕ) (g : MvPolynomial (Fin w) ℤ) :
    MvPolynomial.map (Int.castRingHom R) (((intShiftDiff w) ^ r) g) =
      ((((polyAct R (jordanBlock R w)).toLinearMap :
          Module.End R (MvPolynomial (Fin w) R)) - 1) ^ r)
        (MvPolynomial.map (Int.castRingHom R) g) := by
  have hU : ∀ f : MvPolynomial (Fin w) ℤ,
      MvPolynomial.map (Int.castRingHom R) (intShiftAlg w f) =
        polyAct R (jordanBlock R w) (MvPolynomial.map (Int.castRingHom R) f) := by
    have hhom : (MvPolynomial.map (Int.castRingHom R)).comp (intShiftAlg w).toRingHom =
        (polyAct R (jordanBlock R w)).toRingHom.comp (MvPolynomial.map (Int.castRingHom R)) := by
      apply MvPolynomial.ringHom_ext
      · intro c; simp [intShiftAlg, polyAct]
      · intro i
        simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          intShiftAlg, MvPolynomial.aeval_X, MvPolynomial.map_X, map_add]
        have hjb : jordanBlock R w (Pi.single i (1 : R)) =
            Pi.single i 1 + if h : 0 < i.1 then Pi.single ⟨i.1 - 1, by omega⟩ 1 else 0 := by
          funext l
          simp only [jordanBlock, LinearMap.add_apply, Module.End.one_apply, Pi.add_apply, shift,
            LinearMap.pi_apply]
          congr 1
          by_cases h1 : l.1 + 1 < w
          · simp only [h1, ↓reduceDIte, LinearMap.proj_apply]
            by_cases h2 : 0 < i.1
            · simp only [h2, ↓reduceDIte, Pi.single_apply]
              have hiff : (⟨l.1 + 1, h1⟩ : Fin w) = i ↔ l = ⟨i.1 - 1, by omega⟩ := by
                constructor <;> intro h <;> apply Fin.ext <;>
                  have := congrArg Fin.val h <;> dsimp at * <;> omega
              simp [hiff]
            · simp only [h2, ↓reduceDIte, Pi.zero_apply]
              have hne : (⟨l.1 + 1, h1⟩ : Fin w) ≠ i := fun h ↦ by
                have := congrArg Fin.val h; dsimp at this; omega
              exact Pi.single_eq_of_ne hne 1
          · simp only [h1, ↓reduceDIte]
            by_cases h2 : 0 < i.1
            · simp only [h2, ↓reduceDIte]
              have hne : l ≠ ⟨i.1 - 1, by omega⟩ := fun h ↦ by
                have := congrArg Fin.val h; dsimp at this; omega
              exact (Pi.single_eq_of_ne (M := fun _ : Fin w ↦ R) hne (1 : R)).symm
            · simp [h2]
        have hact : polyAct R (jordanBlock R w) (MvPolynomial.X i) =
            MvPolynomial.X i + if h : 0 < i.1 then MvPolynomial.X ⟨i.1 - 1, by omega⟩ else 0 := by
          simp only [polyAct, MvPolynomial.aeval_X, hjb]
          by_cases h2 : 0 < i.1
          · simp only [h2, ↓reduceDIte, Pi.add_apply, add_smul, Finset.sum_add_distrib]
            congr 1
            · rw [Finset.sum_eq_single i]
              · simp
              · intro l _ hl; simp [Pi.single_eq_of_ne hl]
              · intro h; exact (h (Finset.mem_univ i)).elim
            · rw [Finset.sum_eq_single ⟨i.1 - 1, by omega⟩]
              · simp
              · intro l _ hl; simp [Pi.single_eq_of_ne hl]
              · intro h; exact (h (Finset.mem_univ _)).elim
          · simp only [h2, ↓reduceDIte, add_zero]
            rw [Finset.sum_eq_single i]
            · simp
            · intro l _ hl; simp [Pi.single_eq_of_ne hl]
            · intro h; exact (h (Finset.mem_univ i)).elim
        rw [hact]
        by_cases h2 : 0 < i.1 <;> simp [h2]
    intro f; exact RingHom.congr_fun hhom f
  induction r generalizing g with
  | zero => simp
  | succ r ih =>
    rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, ← ih g]
    change MvPolynomial.map (Int.castRingHom R)
        (intShiftAlg w (((intShiftDiff w) ^ r) g) - ((intShiftDiff w) ^ r) g) =
      polyAct R (jordanBlock R w)
          (MvPolynomial.map (Int.castRingHom R) (((intShiftDiff w) ^ r) g)) -
        MvPolynomial.map (Int.castRingHom R) (((intShiftDiff w) ^ r) g)
    rw [map_sub, hU]

private lemma intShiftDiff_pow_isHomogeneous (w d r : ℕ) (g : MvPolynomial (Fin w) ℤ)
    (hg : g.IsHomogeneous d) : (((intShiftDiff w) ^ r) g).IsHomogeneous d := by
  have hUhom : ∀ f : MvPolynomial (Fin w) ℤ, f.IsHomogeneous d →
      (intShiftAlg w f).IsHomogeneous d := by
    intro f hf
    rw [f.as_sum, map_sum]
    refine MvPolynomial.IsHomogeneous.sum _ _ _ fun α hα ↦ ?_
    rw [intShiftAlg, MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq]
    have hwt : Finsupp.weight 1 α = d := hf (MvPolynomial.mem_support_iff.mp hα)
    have hprod : α.prod (fun i k ↦
        ((MvPolynomial.X i : MvPolynomial (Fin w) ℤ) +
          if h : 0 < i.1 then MvPolynomial.X (⟨i.1 - 1, by omega⟩ : Fin w) else 0) ^ k) =
        ∏ i : Fin w,
          ((MvPolynomial.X i : MvPolynomial (Fin w) ℤ) +
            if h : 0 < i.1 then MvPolynomial.X (⟨i.1 - 1, by omega⟩ : Fin w) else 0) ^ α i :=
      Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)
    rw [hprod]
    have hsum : ∑ i : Fin w, α i = d := by
      rw [← hwt, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]; simp
    rw [← hsum]
    simpa using (MvPolynomial.isHomogeneous_C (Fin w) (f.coeff α)).mul
      (MvPolynomial.IsHomogeneous.prod Finset.univ _ (fun i ↦ α i) fun i _ ↦ by
        have h1 : ((MvPolynomial.X i : MvPolynomial (Fin w) ℤ) +
            if h : 0 < i.1 then MvPolynomial.X (⟨i.1 - 1, by omega⟩ : Fin w)
            else 0).IsHomogeneous 1 := by
          by_cases h2 : 0 < i.1
          · simp only [h2, ↓reduceDIte]
            exact (MvPolynomial.isHomogeneous_X ℤ i).add
              (MvPolynomial.isHomogeneous_X ℤ (⟨i.1 - 1, by omega⟩ : Fin w))
          · simp only [h2, ↓reduceDIte, add_zero]
            exact MvPolynomial.isHomogeneous_X ℤ i
        simpa using h1.pow (α i))
  induction r with
  | zero => exact hg
  | succ r ih =>
    rw [pow_succ', Module.End.mul_apply]
    exact (hUhom _ ih).sub ih

private lemma intShiftDiff_nonconst_dvd_sq (p : ℕ) [Fact p.Prime] {w : ℕ}
    (r e : ℕ) (s : Fin w) (hs : s.1 < p ^ e) (hr : p ^ e ≤ r) (α : Fin w →₀ ℕ) :
    ((p : ℤ) ^ 2) ∣
      (∑ f ∈ Finset.univ.filter (fun f : ZMod p → Fin (s.1 + 1) ↦ ¬ ∀ t, f t = f 0),
        fwdDiff r (fun j ↦ ∏ t : ZMod p, (Nat.choose j (f t).1 : ℤ)) •
          (∏ t : ZMod p,
            (MvPolynomial.X ⟨s.1 - (f t).1, by omega⟩ : MvPolynomial (Fin w) ℤ))).coeff α := by
  classical
  let NC : Finset (ZMod p → Fin (s.1 + 1)) :=
    Finset.univ.filter (fun f ↦ ¬ ∀ t, f t = f 0)
  have hcoeff_sum : (∑ f ∈ NC,
      fwdDiff r (fun j ↦ ∏ t : ZMod p, (Nat.choose j (f t).1 : ℤ)) •
        (∏ t : ZMod p,
          (MvPolynomial.X ⟨s.1 - (f t).1, by omega⟩ : MvPolynomial (Fin w) ℤ))).coeff α =
      (p : ℤ) * ∑ f ∈ NC,
        (fwdDiff r (fun j ↦ ∏ t : ZMod p, (Nat.choose j (f t).1 : ℤ)) / (p : ℤ)) *
        (∏ t : ZMod p,
          (MvPolynomial.X ⟨s.1 - (f t).1, by omega⟩ : MvPolynomial (Fin w) ℤ)).coeff α := by
    rw [MvPolynomial.coeff_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    rw [MvPolynomial.coeff_smul, smul_eq_mul, ← mul_assoc]
    congr 1
    have hper : ∀ j, (((∏ t : ZMod p, (Nat.choose (j + p ^ e) (f t).1 : ℤ)) : ℤ) : ZMod p) =
        (((∏ t : ZMod p, (Nat.choose j (f t).1 : ℤ)) : ℤ) : ZMod p) := fun j ↦ by
      push_cast
      refine Finset.prod_congr rfl fun t _ ↦ ?_
      exact choose_add_prime_pow_zmod p e j (f t).1 (by omega)
    exact (Int.mul_ediv_cancel' (fwdDiff_dvd_of_periodic p e hper hr)).symm
  rw [hcoeff_sum, sq]
  refine mul_dvd_mul_left (p : ℤ) ?_
  let act : ZMod p → (ZMod p → Fin (s.1 + 1)) → (ZMod p → Fin (s.1 + 1)) :=
    fun d f t ↦ f (t + d)
  refine int_orbit_sum_dvd_prime p act (fun f ↦ by ext t; simp [act])
    (fun d₁ d₂ f ↦ by ext t; simp [act, add_assoc])
    (fun f ↦ (fwdDiff r (fun j ↦ ∏ t : ZMod p, (Nat.choose j (f t).1 : ℤ)) / (p : ℤ)) *
      (∏ t : ZMod p,
        (MvPolynomial.X ⟨s.1 - (f t).1, by omega⟩ : MvPolynomial (Fin w) ℤ)).coeff α)
    (fun d f ↦ by
      congr 1
      · congr 1; congr 1; funext j
        exact Fintype.prod_equiv (Equiv.addRight d) _ _ (fun _ ↦ rfl)
      · congr 1; congr 1
        exact Fintype.prod_equiv (Equiv.addRight d) _ _ (fun _ ↦ rfl))
    NC
    (fun f hf d ↦ by
      rw [Finset.mem_filter] at hf ⊢
      refine ⟨Finset.mem_univ _, fun hall ↦ hf.2 fun t ↦ ?_⟩
      have h1 := hall (t - d)
      have h2 := hall (-d)
      simp only [act, sub_add_cancel, neg_add_cancel, zero_add] at h1 h2
      exact h1.trans h2.symm)
    (fun f hf d₁ d₂ hd ↦ by
      rw [Finset.mem_filter] at hf
      by_contra hne
      have hd0 : d₁ - d₂ ≠ 0 := sub_ne_zero.mpr hne
      have hper_f : ∀ t : ZMod p, f (t + (d₁ - d₂)) = f t := fun t ↦ by
        have h := congrFun hd (t - d₂)
        simp only [act, sub_add_cancel] at h
        have harg : t - d₂ + d₁ = t + (d₁ - d₂) := by ring
        rwa [harg] at h
      have hper_n : ∀ (k : ℕ) (t : ZMod p), f (t + (k : ZMod p) * (d₁ - d₂)) = f t := by
        intro k; induction k with
        | zero => intro t; simp
        | succ k ih =>
          intro t
          rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc, hper_f, ih]
      apply hf.2; intro t
      let c : ZMod p := t * (d₁ - d₂)⁻¹
      have hc : (c.val : ZMod p) * (d₁ - d₂) = t := by
        rw [ZMod.natCast_zmod_val, mul_assoc, inv_mul_cancel₀ hd0, mul_one]
      have h := hper_n c.val 0
      rw [zero_add, hc] at h
      exact h)

/-- **Integral Lifting Lemma (Claim `★`)**:
for every prime `p`, field `K` of characteristic `p`, `N ≥ 1`, `q = p ^ N`, and `q / p < w ≤ q`,
the Frobenius-kernel generator `X_{w - 1 - q/p}^p` lies in
`im((u - 1)^(q + q/p - w) | S^p(J_w))`. -/
theorem frob_kernel_gen_mem_range_pow (p : ℕ) [Fact p.Prime] [CharP K p]
    {N w : ℕ} (hN : 1 ≤ N) (hw_lo : p ^ N / p < w) (hw_hi : w ≤ p ^ N) :
    let idx : Fin w :=
      ⟨w - 1 - p ^ N / p,
        Nat.lt_of_le_of_lt (Nat.sub_le _ _)
          (Nat.sub_lt (lt_of_le_of_lt (Nat.zero_le _) hw_lo) one_pos)⟩
    frobEmb K w p (Pi.single idx 1) ∈
      LinearMap.range
        ((polyDegAct K (jordanBlock K w) p - 1) ^ (p ^ N + p ^ N / p - w)) := by
  classical
  have hp : p.Prime := Fact.out
  let q := p ^ N
  let m0 := q / p
  let a := w - m0
  let m := q + m0 - w
  have hm0_eq : m0 = p ^ (N - 1) := by
    have h1 : p ^ N = p * p ^ (N - 1) := by rw [← pow_succ', Nat.sub_add_cancel hN]
    dsimp only [m0, q]; rw [h1, Nat.mul_div_cancel_left _ hp.pos]
  have hm0_pos : 0 < m0 := by rw [hm0_eq]; exact pow_pos hp.pos _
  have hq_eq : q = p * m0 := by
    have h1 : p ^ N = p * p ^ (N - 1) := by rw [← pow_succ', Nat.sub_add_cancel hN]
    rw [← hm0_eq] at h1; exact h1
  have ha_pos : 1 ≤ a := by dsimp only [a, m0, q] at *; omega
  have hm_ge : m0 ≤ m := by dsimp only [m, m0, q] at *; omega
  have hma_eq : m + a = q := by dsimp only [a, m, m0, q] at *; omega
  let idx : Fin w :=
    ⟨w - 1 - m0,
      Nat.lt_of_le_of_lt (Nat.sub_le _ _)
        (Nat.sub_lt (lt_of_le_of_lt (Nat.zero_le _) hw_lo) one_pos)⟩
  let s₁ : Fin w := ⟨w - 1, by omega⟩
  let s₂ : Fin w := ⟨m0 - 1, by omega⟩
  let T := intShiftDiff w
  let D : MvPolynomial (Fin w) ℤ := (T ^ a) (MvPolynomial.X s₁ ^ p) - MvPolynomial.X s₂ ^ p
  have hD_hom : D.IsHomogeneous p :=
    (intShiftDiff_pow_isHomogeneous w p a _
      (by simpa using (MvPolynomial.isHomogeneous_X ℤ s₁).pow p)).sub
      (by simpa using (MvPolynomial.isHomogeneous_X ℤ s₂).pow p)
  have hD_dvd : ∀ α : Fin w →₀ ℕ, (p : ℤ) ∣ D.coeff α := by
    intro α
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have hmap0 : MvPolynomial.map (Int.castRingHom (ZMod p)) D = 0 := by
      dsimp only [D]
      rw [map_sub, map_intShiftDiff_pow (R := ZMod p) w a]
      have hpoly_frob : ∀ (k : ℕ) (v : Fin w → ZMod p),
          (((((polyAct (ZMod p) (jordanBlock (ZMod p) w)).toLinearMap :
              Module.End (ZMod p) (MvPolynomial (Fin w) (ZMod p))) - 1) ^ k)
            (frobEmb (ZMod p) w p v).1) =
          (frobEmb (ZMod p) w p ((shift (ZMod p) w ^ k) v)).1 := by
        intro k; induction k with
        | zero => intro v; rfl
        | succ k ih =>
          intro v
          rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, ih]
          change (polyDegAct (ZMod p) (jordanBlock (ZMod p) w) p
              (frobEmb (ZMod p) w p ((shift (ZMod p) w ^ k) v))).1 -
            (frobEmb (ZMod p) w p ((shift (ZMod p) w ^ k) v)).1 = _
          have heq := congrArg Subtype.val
            (frobEmb_equivariant (K := ZMod p) p w ((shift (ZMod p) w ^ k) v))
          rw [← heq, ← Submodule.coe_sub, ← map_sub]
          congr 2; funext i; simp [jordanBlock]
      have hX_frob : ∀ i : Fin w,
          MvPolynomial.map (Int.castRingHom (ZMod p))
            ((MvPolynomial.X i : MvPolynomial (Fin w) ℤ) ^ p) =
          (frobEmb (ZMod p) w p (Pi.single i 1)).1 := fun i ↦ by
        rw [map_pow, MvPolynomial.map_X]
        simp only [frobEmb, LinearMap.coe_mk, AddHom.coe_mk]
        rw [Finset.sum_eq_single i]
        · simp
        · intro l _ hl; simp [Pi.single_eq_of_ne hl]
        · intro h; exact (h (Finset.mem_univ i)).elim
      rw [hX_frob s₁, hX_frob s₂, hpoly_frob a]
      have hsh : (shift (ZMod p) w ^ a) (Pi.single s₁ (1 : ZMod p)) = Pi.single s₂ 1 := by
        funext i; rw [shift_pow_apply]
        by_cases hlt : i.1 + a < w
        · simp only [hlt, ↓reduceDIte, Pi.single_apply]
          have hiff : (⟨i.1 + a, hlt⟩ : Fin w) = s₁ ↔ i = s₂ := by
            constructor <;> intro h <;> apply Fin.ext <;>
              have := congrArg Fin.val h <;> dsimp [s₁, s₂, a] at * <;> omega
          simp [hiff]
        · simp only [hlt, ↓reduceDIte]
          have hne : i ≠ s₂ := fun h ↦ by
            have := congrArg Fin.val h; dsimp [s₂, a] at this; omega
          exact (Pi.single_eq_of_ne (M := fun _ : Fin w ↦ ZMod p) hne (1 : ZMod p)).symm
      rw [hsh, sub_self]
    have hcoeff := congrArg (fun g : MvPolynomial (Fin w) (ZMod p) ↦ g.coeff α) hmap0
    simpa [MvPolynomial.coeff_map] using hcoeff
  let Z : MvPolynomial (Fin w) ℤ :=
    ∑ α ∈ D.support, MvPolynomial.monomial α (D.coeff α / (p : ℤ))
  have hZ_hom : Z.IsHomogeneous p := by
    refine MvPolynomial.IsHomogeneous.sum _ _ _ fun α hα ↦ ?_
    have hwt : Finsupp.weight 1 α = p := hD_hom (MvPolynomial.mem_support_iff.mp hα)
    refine MvPolynomial.isHomogeneous_monomial (R := ℤ) _ ?_
    rw [← hwt, Finsupp.weight_apply, Finsupp.degree_apply]
    refine Finset.sum_congr rfl fun i _ ↦ by simp
  have hpZ : (p : ℤ) • Z = D := by
    apply MvPolynomial.ext; intro α
    rw [MvPolynomial.coeff_smul, smul_eq_mul]
    simp only [Z, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
    rw [Finset.sum_ite_eq']
    by_cases hα : α ∈ D.support
    · simp only [hα, ↓reduceIte]
      exact Int.mul_ediv_cancel' (hD_dvd α)
    · simp only [hα, ↓reduceIte, mul_zero]
      exact (MvPolynomial.notMem_support_iff.mp hα).symm
  have hpTmZ : (p : ℤ) • ((T ^ m) Z) =
      (T ^ q) (MvPolynomial.X s₁ ^ p) - (T ^ m) (MvPolynomial.X s₂ ^ p) := by
    rw [← map_zsmul, hpZ, map_sub, ← Module.End.mul_apply, ← pow_add, hma_eq]
  obtain ⟨hfact, hc₀_ne⟩ := prime_pow_factorial_v_p_one p hN
  let c₀ := Nat.choose (q - 1) (m0 - 1) * ∏ r ∈ Finset.Icc 1 (p - 1), Nat.choose (r * m0) m0
  have hfwd_m0 : fwdDiff q (fun j ↦ (Nat.choose j m0 : ℤ) ^ p) = (p : ℤ) * (c₀ : ℤ) := by
    have h1 := (fwdDiff_choose_pow_props p m0 q).2 hq_eq.symm
    have h2 : (q.factorial : ℤ) = ((m0.factorial : ℤ) ^ p) * ((p : ℤ) * (c₀ : ℤ)) := by
      exact_mod_cast hfact
    rw [h2] at h1
    exact mul_left_cancel₀ (by positivity : ((m0.factorial : ℤ) ^ p) ≠ 0) h1
  have hsplit_sum : ∀ (r : ℕ) (s : Fin w),
      ((T ^ r) ((MvPolynomial.X s : MvPolynomial (Fin w) ℤ) ^ p)) =
      (∑ b : Fin (s.1 + 1), fwdDiff r (fun j ↦ (Nat.choose j b.1 : ℤ) ^ p) •
        (MvPolynomial.X ⟨s.1 - b.1, by omega⟩ : MvPolynomial (Fin w) ℤ) ^ p) +
      (∑ f ∈ Finset.univ.filter (fun f : ZMod p → Fin (s.1 + 1) ↦ ¬ ∀ t, f t = f 0),
        fwdDiff r (fun j ↦ ∏ t : ZMod p, (Nat.choose j (f t).1 : ℤ)) •
          (∏ t : ZMod p, (MvPolynomial.X ⟨s.1 - (f t).1, by omega⟩ : MvPolynomial (Fin w) ℤ))) := by
    intro r s
    rw [intShiftDiff_pow_X_pow p w r s]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun f : ZMod p → Fin (s.1 + 1) ↦ ∀ t, f t = f 0)]
    congr 1
    refine Finset.sum_nbij (fun f ↦ f 0) ?_ ?_ ?_ ?_
    · intro f _; exact Finset.mem_univ _
    · intro f₁ hf₁ f₂ hf₂ h
      rw [Finset.mem_coe, Finset.mem_filter] at hf₁ hf₂
      funext t; rw [hf₁.2 t, hf₂.2 t]; exact h
    · intro b _
      refine ⟨fun _ ↦ b, ?_, rfl⟩
      rw [Finset.mem_coe, Finset.mem_filter]
      exact ⟨Finset.mem_univ _, fun _ ↦ rfl⟩
    · intro f hf
      rw [Finset.mem_filter] at hf
      have hcard : Fintype.card (ZMod p) = p := ZMod.card p
      have hprod1 : ∀ j,
          ∏ t : ZMod p, (Nat.choose j (f t).1 : ℤ) = (Nat.choose j (f 0).1 : ℤ) ^ p :=
        fun j ↦ by
          rw [Finset.prod_congr rfl (fun t _ ↦ by rw [hf.2 t]), Finset.prod_const, Finset.card_univ,
            hcard]
      have hprod2 : ∏ t : ZMod p,
          (MvPolynomial.X ⟨s.1 - (f t).1, by omega⟩ : MvPolynomial (Fin w) ℤ) =
          (MvPolynomial.X ⟨s.1 - (f 0).1, by omega⟩ : MvPolynomial (Fin w) ℤ) ^ p := by
        have hcongr : ∀ t ∈ (Finset.univ : Finset (ZMod p)),
            (MvPolynomial.X ⟨s.1 - (f t).1, by omega⟩ : MvPolynomial (Fin w) ℤ) =
            MvPolynomial.X ⟨s.1 - (f 0).1, by omega⟩ := fun t _ ↦ by simp only [hf.2 t]
        rw [Finset.prod_congr rfl hcongr, Finset.prod_const, Finset.card_univ, hcard]
      simp_rw [hprod1, hprod2]
  have hTmZ_coeff : ∀ α : Fin w →₀ ℕ,
      (α = Finsupp.single idx p →
        (((T ^ m) Z).coeff α : ZMod p) = (c₀ : ZMod p)) ∧
      ((∀ j : Fin w, j.1 ≤ idx.1 → α ≠ Finsupp.single j p) →
        (((T ^ m) Z).coeff α : ZMod p) = 0) := by
    intro α
    have hcoeff_eq : (p : ℤ) * ((T ^ m) Z).coeff α =
        ((T ^ q) (MvPolynomial.X s₁ ^ p)).coeff α - ((T ^ m) (MvPolynomial.X s₂ ^ p)).coeff α := by
      have h := congrArg (MvPolynomial.lcoeff ℤ α) hpTmZ
      rw [map_zsmul, map_sub] at h
      simpa [zsmul_eq_mul] using h
    have hadd_c : ∀ g₁ g₂ : MvPolynomial (Fin w) ℤ, (g₁ + g₂).coeff α = g₁.coeff α + g₂.coeff α :=
      fun g₁ g₂ ↦ map_add (MvPolynomial.lcoeff ℤ α) g₁ g₂
    rw [hsplit_sum q s₁, hsplit_sum m s₂, hadd_c, hadd_c] at hcoeff_eq
    have hnc1 := intShiftDiff_nonconst_dvd_sq p q N s₁ (by dsimp [s₁, q]; omega) le_rfl α
    have hnc2 := intShiftDiff_nonconst_dvd_sq p m (N - 1) s₂ (by dsimp [s₂]; omega)
      (by rw [← hm0_eq]; exact hm_ge) α
    have hpure_coeff : ∀ (r : ℕ) (s : Fin w),
        (∑ b : Fin (s.1 + 1), fwdDiff r (fun j ↦ (Nat.choose j b.1 : ℤ) ^ p) •
          (MvPolynomial.X ⟨s.1 - b.1, by omega⟩ : MvPolynomial (Fin w) ℤ) ^ p).coeff α =
        ∑ b : Fin (s.1 + 1), if α = Finsupp.single ⟨s.1 - b.1, by omega⟩ p then
          fwdDiff r (fun j ↦ (Nat.choose j b.1 : ℤ) ^ p) else 0 := fun r s ↦ by
      rw [MvPolynomial.coeff_sum]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [MvPolynomial.coeff_smul, smul_eq_mul, MvPolynomial.X_pow_eq_monomial,
        MvPolynomial.coeff_monomial]
      by_cases heq : α = Finsupp.single ⟨s.1 - b.1, by omega⟩ p
      · simp [heq]
      · simp [heq, Ne.symm heq]
    rw [hpure_coeff q s₁, hpure_coeff m s₂] at hcoeff_eq
    have hpure2_zero : ∀ b : Fin (s₂.1 + 1), idx.1 ≤ s₂.1 - b.1 →
        fwdDiff m (fun j ↦ (Nat.choose j b.1 : ℤ) ^ p) = 0 := fun b hge ↦ by
      refine (fwdDiff_choose_pow_props p b.1 m).1 ?_
      have hle_b : b.1 + w ≤ 2 * m0 := by dsimp [s₂, idx] at *; omega
      have hpm : p * b.1 + p * w ≤ 2 * q := by
        rw [← mul_add, hq_eq]
        have := Nat.mul_le_mul_left p hle_b; linarith
      have hstrict : (p - 1) * m0 < (p - 1) * w :=
        Nat.mul_lt_mul_of_pos_left hw_lo (by have := hp.two_le; omega)
      have hpm2 : p * m0 - m0 < p * w - w := by
        simpa [Nat.sub_mul, one_mul] using hstrict
      dsimp only [m]
      omega
    constructor
    · intro hα
      subst hα
      have hsum1 : (∑ b : Fin (s₁.1 + 1),
          if Finsupp.single idx p = Finsupp.single ⟨s₁.1 - b.1, by omega⟩ p then
            fwdDiff q (fun j ↦ (Nat.choose j b.1 : ℤ) ^ p) else 0) = (p : ℤ) * (c₀ : ℤ) := by
        rw [Finset.sum_eq_single ⟨m0, by dsimp [s₁]; omega⟩]
        · have heq : idx = ⟨s₁.1 - m0, by omega⟩ := by apply Fin.ext; dsimp [idx, s₁]
          rw [heq]; simp [hfwd_m0]
        · intro b _ hb
          have hne : idx ≠ ⟨s₁.1 - b.1, by omega⟩ := fun h ↦ by
            have hval := congrArg Fin.val h
            have hb_lt := b.2
            dsimp [idx, s₁] at hval hb_lt
            exact hb (Fin.ext (by dsimp; omega))
          have hne' : Finsupp.single idx p ≠ Finsupp.single ⟨s₁.1 - b.1, by omega⟩ p := fun h ↦
            hne (by
              have hval := congrArg (fun f : Fin w →₀ ℕ ↦ f idx) h
              simp only [Finsupp.single_eq_same] at hval
              by_contra hne2
              rw [Finsupp.single_eq_of_ne hne2] at hval
              exact hp.ne_zero hval)
          simp [hne']
        · intro h; exact absurd (Finset.mem_univ _) h
      have hsum2 : (∑ b : Fin (s₂.1 + 1),
          if Finsupp.single idx p = Finsupp.single ⟨s₂.1 - b.1, by omega⟩ p then
            fwdDiff m (fun j ↦ (Nat.choose j b.1 : ℤ) ^ p) else 0) = 0 := by
        refine Finset.sum_eq_zero fun b _ ↦ ?_
        split_ifs with heq
        · have hidx : idx = ⟨s₂.1 - b.1, by omega⟩ := by
            by_contra hne2
            have hval := congrArg (fun f : Fin w →₀ ℕ ↦ f idx) heq
            simp only [Finsupp.single_eq_same, Finsupp.single_eq_of_ne hne2] at hval
            exact hp.ne_zero hval
          have hge : idx.1 ≤ s₂.1 - b.1 := by
            have := congrArg Fin.val hidx; dsimp at this; omega
          exact hpure2_zero b hge
        · rfl
      rw [hsum1, hsum2, zero_add] at hcoeff_eq
      rcases hnc1 with ⟨k₁, hk₁⟩
      rcases hnc2 with ⟨k₂, hk₂⟩
      rw [hk₁, hk₂] at hcoeff_eq
      have hcancel : ((T ^ m) Z).coeff (Finsupp.single idx p) = (c₀ : ℤ) + (p : ℤ) * (k₁ - k₂) :=
        mul_left_cancel₀ (by exact_mod_cast hp.ne_zero : (p : ℤ) ≠ 0) (by linarith)
      rw [hcancel]; push_cast; simp
    · intro hnot
      have hsum1 : (∑ b : Fin (s₁.1 + 1),
          if α = Finsupp.single ⟨s₁.1 - b.1, by omega⟩ p then
            fwdDiff q (fun j ↦ (Nat.choose j b.1 : ℤ) ^ p) else 0) = 0 := by
        refine Finset.sum_eq_zero fun b _ ↦ ?_
        split_ifs with heq
        · by_cases hlt : b.1 < m0
          · exact (fwdDiff_choose_pow_props p b.1 q).1 (by
              rw [hq_eq]; exact Nat.mul_lt_mul_of_pos_left hlt hp.pos)
          · exfalso
            exact hnot ⟨s₁.1 - b.1, by omega⟩ (by dsimp [s₁, idx]; omega) heq
        · rfl
      have hsum2 : (∑ b : Fin (s₂.1 + 1),
          if α = Finsupp.single ⟨s₂.1 - b.1, by omega⟩ p then
            fwdDiff m (fun j ↦ (Nat.choose j b.1 : ℤ) ^ p) else 0) = 0 := by
        refine Finset.sum_eq_zero fun b _ ↦ ?_
        split_ifs with heq
        · by_cases hge : idx.1 ≤ s₂.1 - b.1
          · exact hpure2_zero b hge
          · exfalso
            exact hnot ⟨s₂.1 - b.1, by omega⟩ (by dsimp; omega) heq
        · rfl
      rw [hsum1, hsum2, zero_add, zero_add] at hcoeff_eq
      rcases hnc1 with ⟨k₁, hk₁⟩
      rcases hnc2 with ⟨k₂, hk₂⟩
      rw [hk₁, hk₂] at hcoeff_eq
      have hcancel : ((T ^ m) Z).coeff α = (p : ℤ) * (k₁ - k₂) :=
        mul_left_cancel₀ (by exact_mod_cast hp.ne_zero : (p : ℤ) ≠ 0) (by linarith)
      rw [hcancel]; push_cast; simp
  let ZK : PolyDeg K w p :=
    ⟨MvPolynomial.map (Int.castRingHom K) Z, by
      rw [MvPolynomial.mem_homogeneousSubmodule]
      exact hZ_hom.map (Int.castRingHom K)⟩
  let uK := jordanBlock K w
  let tK : Module.End K (PolyDeg K w p) := polyDegAct K uK p - 1
  have hcast_eq : ∀ z : ℤ, (z : K) = (ZMod.castHom (dvd_refl p) K) (z : ZMod p) := fun z ↦ by
    simp
  have htK_pow_val : ∀ (r : ℕ) (g : PolyDeg K w p),
      ((tK ^ r) g).1 =
        ((((polyAct K uK).toLinearMap : Module.End K (MvPolynomial (Fin w) K)) - 1) ^ r) g.1 := by
    intro r; induction r with
    | zero => intro g; rfl
    | succ r ih =>
      intro g
      rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, ← ih g]
      rfl
  let dCoeff : Fin w → K := fun j ↦ (((T ^ m) Z).coeff (Finsupp.single j p) : K)
  have htKm_ZK : (tK ^ m) ZK = (c₀ : K) • frobEmb K w p (Pi.single idx 1) +
      ∑ j ∈ Finset.univ.filter (fun j : Fin w ↦ j.1 < idx.1),
        dCoeff j • frobEmb K w p (Pi.single j 1) := by
    apply Subtype.ext
    rw [htK_pow_val, ← map_intShiftDiff_pow (R := K) w m Z]
    apply MvPolynomial.ext; intro α
    have hadd_cK : ∀ g₁ g₂ : MvPolynomial (Fin w) K, (g₁ + g₂).coeff α = g₁.coeff α + g₂.coeff α :=
      fun g₁ g₂ ↦ map_add (MvPolynomial.lcoeff K α) g₁ g₂
    rw [MvPolynomial.coeff_map, Submodule.coe_add, Submodule.coe_smul, Submodule.coe_sum,
      hadd_cK, MvPolynomial.coeff_smul, MvPolynomial.coeff_sum]
    have hfrob_s : ∀ j : Fin w,
        (frobEmb K w p (Pi.single j (1 : K))).1 = (MvPolynomial.X j : MvPolynomial (Fin w) K) ^ p :=
      fun j ↦ by
        simp only [frobEmb, LinearMap.coe_mk, AddHom.coe_mk]
        rw [Finset.sum_eq_single j]
        · simp
        · intro l _ hl; simp [Pi.single_eq_of_ne hl]
        · intro h; exact (h (Finset.mem_univ j)).elim
    simp_rw [Submodule.coe_smul, hfrob_s, MvPolynomial.coeff_smul,
      MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial, smul_eq_mul]
    by_cases hα_idx : α = Finsupp.single idx p
    · subst hα_idx
      have h1 : ((((T ^ m) Z).coeff (Finsupp.single idx p) : ℤ) : K) = (c₀ : K) := by
        rw [hcast_eq, (hTmZ_coeff _).1 rfl]; simp
      have hsum0 : ∑ j ∈ Finset.univ.filter (fun j : Fin w ↦ j.1 < idx.1),
          dCoeff j * (if Finsupp.single j p = Finsupp.single idx p then (1 : K) else 0) = 0 := by
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        have hlt := (Finset.mem_filter.mp hj).2
        have hne : Finsupp.single j p ≠ Finsupp.single idx p := fun h ↦ by
          have hne_ji : j ≠ idx := fun h' ↦ by rw [h'] at hlt; omega
          have hval := congrArg (fun f : Fin w →₀ ℕ ↦ f j) h
          simp only [Finsupp.single_eq_same, Finsupp.single_eq_of_ne hne_ji] at hval
          exact hp.ne_zero hval
        simp [hne]
      rw [hsum0, add_zero]
      simpa using h1
    · by_cases hα_low : ∃ j : Fin w, j.1 < idx.1 ∧ α = Finsupp.single j p
      · obtain ⟨j₀, hj₀_lt, rfl⟩ := hα_low
        have hne_idx : Finsupp.single idx p ≠ Finsupp.single j₀ p := Ne.symm hα_idx
        simp only [hne_idx, ↓reduceIte, mul_zero, zero_add]
        rw [Finset.sum_eq_single j₀]
        · simp [dCoeff]; rfl
        · intro j _ hne
          have hne' : Finsupp.single j p ≠ Finsupp.single j₀ p := fun h ↦ by
            have hval := congrArg (fun f : Fin w →₀ ℕ ↦ f j) h
            simp only [Finsupp.single_eq_same, Finsupp.single_eq_of_ne hne] at hval
            exact hp.ne_zero hval
          simp [hne']
        · intro h; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, hj₀_lt⟩) h
      · push Not at hα_low
        have hnot_le : ∀ j : Fin w, j.1 ≤ idx.1 → α ≠ Finsupp.single j p := fun j hj ↦ by
          rcases eq_or_lt_of_le hj with heq | hlt
          · have : j = idx := Fin.ext heq; subst this; exact hα_idx
          · exact hα_low j hlt
        have h0 : ((((T ^ m) Z).coeff α : ℤ) : K) = 0 := by
          rw [hcast_eq, (hTmZ_coeff α).2 hnot_le, map_zero]
        have hsum0 : ∑ j ∈ Finset.univ.filter (fun j : Fin w ↦ j.1 < idx.1),
            dCoeff j * (if Finsupp.single j p = α then (1 : K) else 0) = 0 := by
          refine Finset.sum_eq_zero fun j hj ↦ ?_
          have hne : Finsupp.single j p ≠ α := Ne.symm (hα_low j (Finset.mem_filter.mp hj).2)
          simp [hne]
        rw [hsum0, add_zero]
        simp only [Ne.symm hα_idx, ↓reduceIte, mul_zero]
        exact h0
  have htK_pow_q : tK ^ q = 0 := by
    have huq : uK ^ (p ^ N) = 1 := jordanBlock_pow_prime_pow p hw_hi
    change (polyDegAct K uK p - 1) ^ (p ^ N) = 0
    rw [sub_one_pow_prime_pow p _ N, polyDegAct_pow, huq]
    have h1 : polyDegAct K (1 : Module.End K (Fin w → K)) p = 1 := by
      apply LinearMap.ext; intro g; apply Subtype.ext
      change polyAct K (1 : Module.End K (Fin w → K)) g.1 = g.1
      rw [polyAct_one]
    rw [h1]; apply LinearMap.ext; intro g; simp
  have hfrob_tpow : ∀ (k : ℕ) (v : Fin w → K),
      (tK ^ k) (frobEmb K w p v) = frobEmb K w p ((shift K w ^ k) v) := by
    intro k; induction k with
    | zero => intro v; rfl
    | succ k ih =>
      intro v; rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, ih]
      change polyDegAct K uK p (frobEmb K w p ((shift K w ^ k) v)) -
          frobEmb K w p ((shift K w ^ k) v) = _
      rw [← frobEmb_equivariant (K := K) p w, ← map_sub]
      congr 1; funext i; simp [jordanBlock]
  have hshift_s : ∀ (j : Fin w), j.1 < idx.1 →
      (tK ^ (idx.1 - j.1)) (frobEmb K w p (Pi.single idx 1)) =
        frobEmb K w p (Pi.single j 1) := fun j hlt ↦ by
    rw [hfrob_tpow]
    congr 1; funext i; rw [shift_pow_apply]
    by_cases hi : i.1 + (idx.1 - j.1) < w
    · simp only [hi, ↓reduceDIte, Pi.single_apply]
      have hiff : (⟨i.1 + (idx.1 - j.1), hi⟩ : Fin w) = idx ↔ i = j := by
        constructor <;> intro h <;> apply Fin.ext <;>
          have := congrArg Fin.val h <;> dsimp at * <;> omega
      simp [hiff]
    · simp only [hi, ↓reduceDIte]
      have hne : i ≠ j := fun h ↦ by rw [h] at hi; omega
      exact (Pi.single_eq_of_ne (M := fun _ : Fin w ↦ K) hne (1 : K)).symm
  have hc₀_K_ne : (c₀ : K) ≠ 0 := by
    intro h0
    have h1 : (ZMod.castHom (dvd_refl p) K) (c₀ : ZMod p) = (ZMod.castHom (dvd_refl p) K) 0 := by
      rw [map_natCast, map_zero]; exact h0
    exact hc₀_ne ((RingHom.injective (ZMod.castHom (dvd_refl p) K)) h1)
  let Nop : Module.End K (PolyDeg K w p) :=
    (c₀ : K)⁻¹ • ∑ j ∈ Finset.univ.filter (fun j : Fin w ↦ j.1 < idx.1),
      dCoeff j • tK ^ (idx.1 - j.1)
  let negNop : Module.End K (PolyDeg K w p) := (-1 : K) • Nop
  have hNop_comm : Commute Nop tK := by
    have hcomm_sum : Commute (∑ j ∈ Finset.univ.filter (fun j : Fin w ↦ j.1 < idx.1),
        dCoeff j • tK ^ (idx.1 - j.1)) tK := by
      refine Commute.sum_left _ _ _ fun j _ ↦ ?_
      exact (Commute.pow_left (Commute.refl tK) _).smul_left _
    exact hcomm_sum.smul_left _
  have hnegNop_comm : Commute negNop tK := hNop_comm.smul_left (-1 : K)
  have hNop_eq_tK_mul : ∃ B : Module.End K (PolyDeg K w p), Commute B tK ∧ Nop = tK * B := by
    refine ⟨(c₀ : K)⁻¹ • ∑ j ∈ Finset.univ.filter (fun j : Fin w ↦ j.1 < idx.1),
      dCoeff j • tK ^ (idx.1 - j.1 - 1), ?_, ?_⟩
    · refine (Commute.sum_left _ _ _ fun j _ ↦ ?_).smul_left _
      exact (Commute.pow_left (Commute.refl tK) _).smul_left _
    · dsimp only [Nop]
      rw [mul_smul_comm, Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hlt := (Finset.mem_filter.mp hj).2
      rw [mul_smul_comm, ← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ idx.1 - j.1)]
  obtain ⟨B, hB_comm, hNop_fac⟩ := hNop_eq_tK_mul
  have hNop_pow : Nop ^ q = 0 := by
    rw [hNop_fac, hB_comm.symm.mul_pow, htK_pow_q, zero_mul]
  have hnegNop_pow : negNop ^ q = 0 := by
    dsimp only [negNop]; rw [smul_pow, hNop_pow, smul_zero]
  let invA : Module.End K (PolyDeg K w p) :=
    (c₀ : K)⁻¹ • ∑ k ∈ Finset.range q, negNop ^ k
  have hinvA_comm : Commute invA tK := by
    refine (Commute.sum_left _ _ _ fun k _ ↦ ?_).smul_left _
    exact hnegNop_comm.pow_left k
  have hA_eq : (c₀ : K) • (1 + Nop) = (c₀ : K) • 1 +
      ∑ j ∈ Finset.univ.filter (fun j : Fin w ↦ j.1 < idx.1), dCoeff j • tK ^ (idx.1 - j.1) := by
    dsimp only [Nop]; rw [smul_add, smul_smul, mul_inv_cancel₀ hc₀_K_ne, one_smul]
  have hinvA_mul : invA * ((c₀ : K) • (1 + Nop)) = 1 := by
    dsimp only [invA]
    rw [smul_mul_smul_comm, inv_mul_cancel₀ hc₀_K_ne, one_smul]
    have htele : ∀ n : ℕ, (∑ k ∈ Finset.range n, negNop ^ k) * (1 + Nop) = 1 - negNop ^ n := by
      intro n; induction n with
      | zero => apply LinearMap.ext; intro x; simp
      | succ n ih =>
        rw [Finset.sum_range_succ, add_mul, ih, mul_add, mul_one]
        apply LinearMap.ext; intro x
        have hstep : (negNop ^ n * Nop) x = (-1 : K) • ((negNop ^ (n + 1)) x) := by
          rw [pow_succ, Module.End.mul_apply, Module.End.mul_apply]
          change (negNop ^ n) (Nop x) = (-1 : K) • (negNop ^ n) (((-1 : K) • Nop) x)
          rw [LinearMap.smul_apply, map_smul, smul_smul]; simp
        simp only [LinearMap.add_apply, LinearMap.sub_apply, Module.End.one_apply, hstep]
        have hneg : (-1 : K) • (negNop ^ (n + 1)) x = -(negNop ^ (n + 1)) x :=
          Subtype.ext (neg_one_smul K ((negNop ^ (n + 1)) x).1)
        rw [hneg]; abel
    rw [htele q, hnegNop_pow]
    apply LinearMap.ext; intro x; simp
  refine ⟨invA ZK, ?_⟩
  change (tK ^ m) (invA ZK) = frobEmb K w p (Pi.single idx 1)
  have hcomm_m : (tK ^ m) (invA ZK) = invA ((tK ^ m) ZK) :=
    (LinearMap.congr_fun (hinvA_comm.pow_right m).eq ZK).symm
  rw [hcomm_m, htKm_ZK]
  have hrhs_eq : (c₀ : K) • frobEmb K w p (Pi.single idx 1) +
      ∑ j ∈ Finset.univ.filter (fun j : Fin w ↦ j.1 < idx.1),
        dCoeff j • frobEmb K w p (Pi.single j 1) =
      ((c₀ : K) • (1 + Nop)) (frobEmb K w p (Pi.single idx 1)) := by
    rw [hA_eq, LinearMap.add_apply, LinearMap.smul_apply, Module.End.one_apply,
      LinearMap.sum_apply]
    congr 1
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [LinearMap.smul_apply, hshift_s j (Finset.mem_filter.mp hj).2]
  rw [hrhs_eq, ← Module.End.mul_apply, hinvA_mul, Module.End.one_apply]

/-- **Exact Frobenius-Quotient Theorem (`S^p(J_w) / J_w^(1)` for `q / p < w ≤ q`)**:
for every odd prime `p`, field `K` of characteristic `p`, `N ≥ 1`, `q = p ^ N`, and `q / p < w ≤ q`,
every `1 ≤ c < q` satisfies
`blockCount (S^p(J_w) / J_w^(1)) c = blockCount (Λ^p(J_{q - w})) (q - c) + [c = q + q/p - w]`. -/
theorem symP_mod_frob_jordanBlock_blockCount (p : ℕ) [Fact p.Prime] [CharP K p] (hp_odd : Odd p)
    {N w : ℕ} (hN : 1 ≤ N) (hw_lo : p ^ N / p < w) (hw_hi : w ≤ p ^ N)
    {c : ℕ} (hc1 : 1 ≤ c) (hcq : c < p ^ N) :
    blockCount (symPModFrobAct (K := K) p w) c =
      blockCount (extMap p (jordanBlock K (p ^ N - w))) (p ^ N - c) +
        if c = p ^ N + p ^ N / p - w then 1 else 0 := by
  have hp : p.Prime := Fact.out
  let q := p ^ N
  let m0 := q / p
  let a := w - m0
  let m := q + m0 - w
  have hq_pos : 0 < q := pow_pos hp.pos N
  have hqp_pos : 0 < m0 := by
    have hple : p ≤ q := by simpa using Nat.pow_le_pow_right hp.pos hN
    exact Nat.div_pos hple hp.pos
  have ha_pos : 1 ≤ a := by dsimp only [a, m0, q] at *; omega
  have hm_ge : m0 ≤ m := by dsimp only [m, m0, q] at *; omega
  have hma_eq : a + m = q := by dsimp only [a, m, m0, q] at *; omega
  have haw : a ≤ w := Nat.sub_le _ _
  have hcast_w : (w - m0) + m0 = w := Nat.sub_add_cancel (le_of_lt hw_lo)
  let eCastW : (Fin ((w - m0) + m0) → K) ≃ₗ[K] (Fin w → K) :=
    LinearEquiv.funCongrLeft K K (finCongr hcast_w.symm)
  let u := jordanBlock K w
  let f := polyDegAct K u p
  let t : Module.End K (PolyDeg K w p) := f - 1
  obtain ⟨ψ, sec, hker_inv, hψ_map, hsec_map, hψ_sec, hψ_frob, hker_bc⟩ :=
    symP_jordanBlock_split_core (K := K) p hN (le_of_lt hw_lo) hw_hi
  let K0 := SubWrap (LinearMap.ker ψ)
  let uK0 : Module.End K K0 := subWrapEnd f hker_inv
  let tK0 : Module.End K K0 := uK0 - 1
  let ιK0 : K0 →ₗ[K] PolyDeg K w p := (LinearMap.ker ψ).subtype.comp (subWrapEquiv _).toLinearMap
  have hιK0_map : ∀ x, ιK0 (uK0 x) = f (ιK0 x) := fun _ ↦ rfl
  let W0 : Submodule K K0 := Submodule.comap ιK0 (frobSub K w p)
  have hW0_inv : ∀ x ∈ W0, uK0 x ∈ W0 := fun x hx ↦ by
    change f (ιK0 x) ∈ frobSub K w p
    exact frobSub_invariant (K := K) p w ⟨ιK0 x, hx, rfl⟩
  let uQuotK0 : Module.End K (K0 ⧸ W0) := Submodule.mapQ W0 W0 uK0 hW0_inv
  let liftR0 : (Fin m0 → K) →ₗ[K] (Fin ((w - m0) + m0) → K) :=
    { toFun := fun v i ↦ if h : w - m0 ≤ i.1 then v ⟨i.1 - (w - m0), by omega⟩ else 0
      map_add' := fun v₁ v₂ ↦ by funext i; dsimp; split_ifs <;> simp
      map_smul' := fun r v ↦ by funext i; dsimp; split_ifs <;> simp }
  let liftR : (Fin m0 → K) →ₗ[K] (Fin w → K) := eCastW.toLinearMap.comp liftR0
  have hψ_liftR : ∀ v, ψ (frobEmb K w p (liftR v)) = v := fun v ↦ by
    rw [hψ_frob]
    funext j
    have hj : j.1 < m0 := j.2
    change (eCastW.symm (eCastW (liftR0 v))) ⟨(w - m0) + j.1, by omega⟩ = v j
    rw [eCastW.symm_apply_apply]
    simp only [liftR0, LinearMap.coe_mk, AddHom.coe_mk]
    have hge : w - m0 ≤ (w - m0) + j.1 := Nat.le_add_right _ _
    simp [hge]
  let qMap : K0 ⧸ W0 →ₗ[K] SymPModFrob K w p :=
    Submodule.liftQ W0 ((frobSub K w p).mkQ.comp ιK0) (fun x hx ↦ by
      rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero]
      exact hx)
  have hqMap_bij : Function.Bijective qMap := by
    constructor
    · rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro z hz
      rcases Submodule.Quotient.mk_surjective _ z with ⟨x, rfl⟩
      rw [LinearMap.mem_ker] at hz
      change (frobSub K w p).mkQ (ιK0 x) = 0 at hz
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hz
      exact (Submodule.Quotient.mk_eq_zero W0).mpr hz
    · intro z
      rcases Submodule.Quotient.mk_surjective _ z with ⟨y, rfl⟩
      let x : K0 := (subWrapEquiv _).symm ⟨y - frobEmb K w p (liftR (ψ y)), by
        rw [LinearMap.mem_ker, map_sub, hψ_liftR, sub_self]⟩
      refine ⟨Submodule.Quotient.mk x, ?_⟩
      change Submodule.Quotient.mk (y - frobEmb K w p (liftR (ψ y))) = Submodule.Quotient.mk y
      rw [Submodule.Quotient.eq]
      have hsub : (y - frobEmb K w p (liftR (ψ y))) - y = -(frobEmb K w p (liftR (ψ y))) := by abel
      rw [hsub, Submodule.neg_mem_iff, frobSub_eq_range_frobEmb]
      exact ⟨liftR (ψ y), rfl⟩
  let eQuot : (K0 ⧸ W0) ≃ₗ[K] SymPModFrob K w p := LinearEquiv.ofBijective qMap hqMap_bij
  have heQuot_map : ∀ z, eQuot (uQuotK0 z) = symPModFrobAct (K := K) p w (eQuot z) := fun z ↦ by
    rcases Submodule.Quotient.mk_surjective _ z with ⟨x, rfl⟩
    rfl
  have hf_pow_q : t ^ q = 0 := by
    have huq : u ^ (p ^ N) = 1 := jordanBlock_pow_prime_pow p hw_hi
    change (polyDegAct K u p - 1) ^ (p ^ N) = 0
    rw [sub_one_pow_prime_pow p _ N, polyDegAct_pow, huq]
    have h1 : polyDegAct K (1 : Module.End K (Fin w → K)) p = 1 := by
      apply LinearMap.ext; intro g; apply Subtype.ext
      change polyAct K (1 : Module.End K (Fin w → K)) g.1 = g.1
      rw [polyAct_one]
    rw [h1]; apply LinearMap.ext; intro g; simp
  have htK0_pow : ∀ (k : ℕ) (x : K0), ιK0 ((tK0 ^ k) x) = (t ^ k) (ιK0 x) := by
    intro k; induction k with
    | zero => intro x; rfl
    | succ k ih =>
      intro x; rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply]
      change ιK0 (uK0 ((tK0 ^ k) x) - (tK0 ^ k) x) = f ((t ^ k) (ιK0 x)) - (t ^ k) (ιK0 x)
      rw [map_sub, hιK0_map, ih]
  have htK0_pow_q : tK0 ^ q = 0 := by
    apply LinearMap.ext; intro x
    apply (subWrapEquiv _).injective; apply Subtype.ext
    change ιK0 ((tK0 ^ q) x) = 0
    rw [htK0_pow, hf_pow_q]; rfl
  let idx : Fin w :=
    ⟨w - 1 - m0,
      Nat.lt_of_le_of_lt (Nat.sub_le _ _)
        (Nat.sub_lt (lt_of_le_of_lt (Nat.zero_le _) hw_lo) one_pos)⟩
  obtain ⟨zRaw, hzRaw⟩ := frob_kernel_gen_mem_range_pow (K := K) p hN hw_lo hw_hi
  have hsec_pow : ∀ (k : ℕ) (v : Fin m0 → K),
      (t ^ k) (sec v) = sec ((shift K m0 ^ k) v) := by
    intro k; induction k with
    | zero => intro v; rfl
    | succ k ih =>
      intro v; rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, ih]
      change f (sec ((shift K m0 ^ k) v)) - sec ((shift K m0 ^ k) v) = _
      rw [← hsec_map, ← map_sub]
      congr 1; funext i; simp [jordanBlock]; rfl
  have hsec_kill : (t ^ m) (sec (ψ zRaw)) = 0 := by
    rw [hsec_pow]
    have h0 : (shift K m0 ^ m) (ψ zRaw) = 0 := by
      funext i; rw [shift_pow_apply]; split_ifs with hlt
      · omega
      · rfl
    rw [h0, map_zero]
  let z0 : K0 := (subWrapEquiv _).symm ⟨zRaw - sec (ψ zRaw), by
    rw [LinearMap.mem_ker, map_sub, hψ_sec, sub_self]⟩
  have hz0_tm : ιK0 ((tK0 ^ m) z0) = frobEmb K w p (Pi.single idx 1) := by
    rw [htK0_pow]
    change (t ^ m) (zRaw - sec (ψ zRaw)) = frobEmb K w p (Pi.single idx 1)
    rw [map_sub, hsec_kill, sub_zero]
    exact hzRaw
  have hfrob_tpow : ∀ (k : ℕ) (v : Fin w → K),
      (t ^ k) (frobEmb K w p v) = frobEmb K w p ((shift K w ^ k) v) := by
    intro k; induction k with
    | zero => intro v; rfl
    | succ k ih =>
      intro v; rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, ih]
      change f (frobEmb K w p ((shift K w ^ k) v)) - frobEmb K w p ((shift K w ^ k) v) = _
      rw [← frobEmb_equivariant (K := K) p w, ← map_sub]
      congr 1; simp [jordanBlock]
  have hshift_single : ∀ (k : ℕ) (j : Fin w), k ≤ j.1 →
      (shift K w ^ k) (Pi.single j (1 : K)) = Pi.single ⟨j.1 - k, by omega⟩ 1 := fun k j hkj ↦ by
    funext i; rw [shift_pow_apply]
    by_cases hlt : i.1 + k < w
    · simp only [hlt, ↓reduceDIte, Pi.single_apply]
      have hiff : (⟨i.1 + k, hlt⟩ : Fin w) = j ↔ i = ⟨j.1 - k, by omega⟩ := by
        constructor <;> intro h <;> apply Fin.ext <;>
          have := congrArg Fin.val h <;> dsimp at * <;> omega
      simp [hiff]
    · simp only [hlt, ↓reduceDIte]
      have hne : i ≠ ⟨j.1 - k, by omega⟩ := fun h ↦ by
        have := congrArg Fin.val h; dsimp at this; omega
      exact (Pi.single_eq_of_ne (M := fun _ : Fin w ↦ K) hne (1 : K)).symm
  let γ : (Fin q → K) →ₗ[K] K0 :=
    { toFun := fun v ↦ ∑ k : Fin q, v k • (tK0 ^ (q - 1 - k.1)) z0
      map_add' := fun v₁ v₂ ↦ by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun r v ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, mul_smul] }
  have hγ_single : ∀ k : Fin q, γ (Pi.single k 1) = (tK0 ^ (q - 1 - k.1)) z0 := fun k ↦ by
    simp only [γ, LinearMap.coe_mk, AddHom.coe_mk]
    rw [Finset.sum_eq_single k]
    · simp
    · intro l _ hl; simp [Pi.single_eq_of_ne hl]
    · intro h; exact (h (Finset.mem_univ k)).elim
  have hγ_map : ∀ v, γ (jordanBlock K q v) = uK0 (γ v) := by
    have hlin : γ.comp (jordanBlock K q) = uK0.comp γ := by
      apply (Pi.basisFun K (Fin q)).ext; intro j
      simp only [LinearMap.comp_apply, Pi.basisFun_apply]
      have hjb : jordanBlock K q (Pi.single j (1 : K)) =
          Pi.single j 1 + if h : 0 < j.1 then Pi.single ⟨j.1 - 1, by omega⟩ 1 else 0 := by
        funext i
        simp only [jordanBlock, LinearMap.add_apply, Module.End.one_apply, Pi.add_apply, shift,
          LinearMap.pi_apply]
        congr 1
        by_cases h1 : i.1 + 1 < q
        · simp only [h1, ↓reduceDIte, LinearMap.proj_apply]
          by_cases h2 : 0 < j.1
          · simp only [h2, ↓reduceDIte, Pi.single_apply]
            have hiff : (⟨i.1 + 1, h1⟩ : Fin q) = j ↔ i = ⟨j.1 - 1, by omega⟩ := by
              constructor <;> intro h <;> apply Fin.ext <;>
                have := congrArg Fin.val h <;> dsimp at * <;> omega
            simp [hiff]
          · simp only [h2, ↓reduceDIte, Pi.zero_apply]
            have hne : (⟨i.1 + 1, h1⟩ : Fin q) ≠ j := fun h ↦ by
              have := congrArg Fin.val h; dsimp at this; omega
            exact Pi.single_eq_of_ne hne 1
        · simp only [h1, ↓reduceDIte]
          by_cases h2 : 0 < j.1
          · simp only [h2, ↓reduceDIte]
            have hne : i ≠ ⟨j.1 - 1, by omega⟩ := fun h ↦ by
              have := congrArg Fin.val h; dsimp at this; omega
            exact (Pi.single_eq_of_ne (M := fun _ : Fin q ↦ K) hne (1 : K)).symm
          · simp [h2]
      rw [hjb, map_add, hγ_single]
      have huK0_eq : uK0 ((tK0 ^ (q - 1 - j.1)) z0) =
          (tK0 ^ (q - 1 - j.1)) z0 + (tK0 ^ (q - 1 - j.1 + 1)) z0 := by
        rw [pow_succ', Module.End.mul_apply]
        change uK0 ((tK0 ^ (q - 1 - j.1)) z0) =
          (tK0 ^ (q - 1 - j.1)) z0 + (uK0 ((tK0 ^ (q - 1 - j.1)) z0) - (tK0 ^ (q - 1 - j.1)) z0)
        abel
      rw [huK0_eq]
      congr 1
      by_cases h2 : 0 < j.1
      · simp only [h2, ↓reduceDIte, hγ_single]
        congr 2; omega
      · simp only [h2, ↓reduceDIte, map_zero]
        have hqeq : q - 1 - j.1 + 1 = q := by omega
        rw [hqeq, htK0_pow_q]; rfl
    intro v; exact LinearMap.congr_fun hlin v
  have hγ_low : ∀ (j : Fin q) (hja : j.1 < a),
      ιK0 (γ (Pi.single j 1)) = frobEmb K w p (Pi.single ⟨j.1, by omega⟩ 1) := by
    intro j hja
    rw [hγ_single]
    have hsplit : q - 1 - j.1 = (a - 1 - j.1) + m := by omega
    rw [hsplit, pow_add, Module.End.mul_apply, htK0_pow, hz0_tm, hfrob_tpow,
      hshift_single (a - 1 - j.1) idx (by dsimp [idx]; omega)]
    congr 2; apply Fin.ext; dsimp [idx]; omega
  have hγ0_ne : γ (Pi.single ⟨0, hq_pos⟩ 1) ≠ 0 := by
    intro h0
    have h1 := congrArg (fun x ↦ (ιK0 x).1) h0
    rw [map_zero] at h1
    have hlow := congrArg Subtype.val (hγ_low ⟨0, hq_pos⟩ ha_pos)
    rw [hlow] at h1
    have hf0 : (frobEmb K w p (Pi.single ⟨0, by omega⟩ (1 : K))).1 =
        (MvPolynomial.X ⟨0, by omega⟩ : MvPolynomial (Fin w) K) ^ p := by
      simp only [frobEmb, LinearMap.coe_mk, AddHom.coe_mk]
      rw [Finset.sum_eq_single ⟨0, by omega⟩]
      · simp
      · intro l _ hl; simp [Pi.single_eq_of_ne hl]
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [hf0] at h1
    have hcoeff := congrArg
      (fun g : MvPolynomial (Fin w) K ↦ g.coeff (Finsupp.single ⟨0, by omega⟩ p)) h1
    simp [MvPolynomial.X_pow_eq_monomial] at hcoeff
  obtain ⟨r, hr_map, hr_γ⟩ :=
    exists_equivariant_retraction_of_free hq_pos htK0_pow_q γ hγ_map hγ0_ne
  let eCastQ : (Fin (a + m) → K) ≃ₗ[K] (Fin q → K) :=
    LinearEquiv.funCongrLeft K K (finCongr hma_eq.symm)
  let πQ : (Fin q → K) →ₗ[K] (Fin m → K) := (quotProj K a m).comp eCastQ.symm.toLinearMap
  have hπQ_map : ∀ v, πQ (jordanBlock K q v) = jordanBlock K m (πQ v) := by
    have haux : ∀ {q' : ℕ} (hq' : a + m = q') (v : Fin q' → K),
        quotProj K a m ((LinearEquiv.funCongrLeft K K (finCongr hq'.symm)).symm
          (jordanBlock K q' v)) =
        jordanBlock K m
          (quotProj K a m ((LinearEquiv.funCongrLeft K K (finCongr hq'.symm)).symm v)) := by
      rintro _ rfl v
      exact (jordanBlock_blockTriangular (K := K) a m).2 v
    exact haux hma_eq
  have hW0_iff : ∀ x : K0, x ∈ W0 ↔ (πQ (r x) = 0 ∧ x - γ (r x) = 0) := by
    intro x
    constructor
    · intro hx
      have hx' : ιK0 x ∈ LinearMap.range (frobEmb K w p) := by
        rw [← frobSub_eq_range_frobEmb]; exact hx
      rcases hx' with ⟨v, hv⟩
      have hψ0 : ψ (frobEmb K w p v) = 0 := by
        rw [hv]; exact LinearMap.mem_ker.mp (subWrapEquiv _ x).2
      rw [hψ_frob] at hψ0
      have hv_high : ∀ i : Fin w, a ≤ i.1 → v i = 0 := fun i hi ↦ by
        have hia : i.1 - a < m0 := by dsimp only [a, m0, q] at *; omega
        have hj := congrFun hψ0 ⟨i.1 - a, hia⟩
        change (eCastW.symm v) ⟨(w - m0) + (i.1 - a), by omega⟩ = 0 at hj
        have heq : (eCastW.symm v) ⟨(w - m0) + (i.1 - a), by omega⟩ = v i := by
          change v (finCongr hcast_w ⟨(w - m0) + (i.1 - a), by omega⟩) = v i
          apply congrArg v; apply Fin.ext; simp [a]; omega
        rwa [heq] at hj
      let vQ : Fin q → K := fun k ↦ if h : k.1 < a then v ⟨k.1, by omega⟩ else 0
      have hx_eq : x = γ vQ := by
        apply (subWrapEquiv _).injective; apply Subtype.ext
        change ιK0 x = ιK0 (γ vQ)
        rw [← hv]
        have hvQ_sum : vQ = ∑ k : Fin q, vQ k • Pi.single k (1 : K) := by
          funext i; simp [Finset.sum_apply, Pi.single_apply]
        have hv_sum : v = ∑ i : Fin w, v i • Pi.single i (1 : K) := by
          funext i; simp [Finset.sum_apply, Pi.single_apply]
        rw [hvQ_sum, map_sum, map_sum, hv_sum, map_sum]
        have hLHS : ∑ i : Fin w, (frobEmb K w p) (v i • Pi.single i 1) =
            ∑ i ∈ Finset.univ.filter (fun i : Fin w ↦ i.1 < a),
              v i • frobEmb K w p (Pi.single i 1) := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [map_smul]
          split_ifs with hlt
          · rfl
          · rw [hv_high i (by omega), zero_smul]
        have hRHS : ∑ k : Fin q, ιK0 (γ (vQ k • Pi.single k 1)) =
            ∑ k ∈ Finset.univ.filter (fun k : Fin q ↦ k.1 < a),
              if h : k.1 < a then vQ k • frobEmb K w p (Pi.single ⟨k.1, by omega⟩ 1) else 0 := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [map_smul, map_smul]
          by_cases hlt : k.1 < a
          · simp only [hlt, ↓reduceIte, ↓reduceDIte, hγ_low k hlt]
          · simp [hlt, vQ]
        rw [hLHS, hRHS]
        refine Finset.sum_nbij (fun i : Fin w ↦ (⟨i.1, by omega⟩ : Fin q)) ?_ ?_ ?_ ?_
        · intro i hi
          rw [Finset.mem_filter] at hi ⊢
          exact ⟨Finset.mem_univ _, hi.2⟩
        · intro i₁ _ i₂ _ h
          exact Fin.ext (by simpa using congrArg Fin.val h)
        · intro k hk
          rw [Finset.mem_coe, Finset.mem_filter] at hk
          refine ⟨⟨k.1, by omega⟩, ?_, Fin.ext rfl⟩
          rw [Finset.mem_coe, Finset.mem_filter]
          exact ⟨Finset.mem_univ _, hk.2⟩
        · intro i hi
          rw [Finset.mem_filter] at hi
          simp only [vQ, hi.2, ↓reduceDIte]
      have hrx : r x = vQ := by rw [hx_eq, hr_γ]
      refine ⟨?_, by rw [hrx, hx_eq, sub_self]⟩
      rw [hrx]
      funext j
      change vQ (finCongr hma_eq ⟨a + j.1, by omega⟩) = 0
      simp [vQ]
    · rintro ⟨hπ0, hker0⟩
      have hx_eq : x = γ (r x) := sub_eq_zero.mp hker0
      rw [hx_eq]
      have hrv_high : ∀ k : Fin q, a ≤ k.1 → r x k = 0 := fun k hk ↦ by
        have hj := congrFun hπ0 ⟨k.1 - a, by omega⟩
        change r x (finCongr hma_eq ⟨a + (k.1 - a), by omega⟩) = 0 at hj
        have heq : r x (finCongr hma_eq ⟨a + (k.1 - a), by omega⟩) = r x k := by
          apply congrArg (r x); apply Fin.ext; simp; omega
        rwa [heq] at hj
      have hrx_sum : r x = ∑ k : Fin q, (r x k) • Pi.single k (1 : K) := by
        funext i; simp [Finset.sum_apply, Pi.single_apply]
      change ιK0 (γ (r x)) ∈ frobSub K w p
      rw [hrx_sum, map_sum, map_sum, frobSub_eq_range_frobEmb]
      refine Submodule.sum_mem _ fun k _ ↦ ?_
      rw [map_smul, map_smul]
      by_cases hlt : k.1 < a
      · rw [hγ_low k hlt]
        exact Submodule.smul_mem _ _ ⟨Pi.single ⟨k.1, by omega⟩ 1, rfl⟩
      · rw [hrv_high k (by omega), zero_smul]; exact Submodule.zero_mem _
  have hker_r_inv : ∀ x ∈ LinearMap.ker r, uK0 x ∈ LinearMap.ker r := fun x hx ↦ by
    rw [LinearMap.mem_ker, hr_map, LinearMap.mem_ker.mp hx, map_zero]
  let splitMap : K0 →ₗ[K] ((Fin m → K) × SubWrap (LinearMap.ker r)) :=
    { toFun := fun x ↦ (πQ (r x), (subWrapEquiv _).symm ⟨x - γ (r x), by
        rw [LinearMap.mem_ker, map_sub, hr_γ, sub_self]⟩)
      map_add' := fun x₁ x₂ ↦ Prod.ext
        (by change πQ (r (x₁ + x₂)) = πQ (r x₁) + πQ (r x₂); rw [map_add, map_add])
        ((subWrapEquiv _).injective <| Subtype.ext <| by
          change x₁ + x₂ - γ (r (x₁ + x₂)) = (x₁ - γ (r x₁)) + (x₂ - γ (r x₂))
          rw [map_add, map_add]; abel)
      map_smul' := fun s x ↦ Prod.ext
        (by change πQ (r (s • x)) = s • πQ (r x); rw [map_smul, map_smul])
        ((subWrapEquiv _).injective <| Subtype.ext <| by
          change s • x - γ (r (s • x)) = s • (x - γ (r x))
          rw [map_smul, map_smul, smul_sub]) }
  have hsplit_ker : LinearMap.ker splitMap = W0 := by
    ext x
    rw [LinearMap.mem_ker, hW0_iff]
    constructor
    · intro h
      refine ⟨congrArg Prod.fst h, ?_⟩
      have h2 := congrArg (fun p ↦ (subWrapEquiv _ p.2).1) h
      exact h2
    · rintro ⟨h1, h2⟩
      exact Prod.ext h1 ((subWrapEquiv _).injective (Subtype.ext h2))
  have hsplit_surj : Function.Surjective splitMap := by
    rintro ⟨v, y⟩
    let vQ : Fin q → K := eCastQ (fun i : Fin (a + m) ↦
      if h : a ≤ i.1 then v ⟨i.1 - a, by omega⟩ else 0)
    have hπvQ : πQ vQ = v := by
      funext j
      simp only [πQ, vQ, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
        LinearEquiv.symm_apply_apply, quotProj, LinearMap.coe_mk, AddHom.coe_mk]
      have hge : a ≤ a + j.1 := Nat.le_add_right _ _
      simp [hge]
    refine ⟨γ vQ + (subWrapEquiv _ y).1, ?_⟩
    have hr_val : r (γ vQ + (subWrapEquiv _ y).1) = vQ := by
      rw [map_add, hr_γ, LinearMap.mem_ker.mp (subWrapEquiv _ y).2, add_zero]
    refine Prod.ext (by change πQ (r _) = v; rw [hr_val, hπvQ])
      ((subWrapEquiv _).injective (Subtype.ext ?_))
    change (γ vQ + (subWrapEquiv _ y).1) - γ (r (γ vQ + (subWrapEquiv _ y).1)) =
      (subWrapEquiv _ y).1
    rw [hr_val]; abel
  let eSplitQuot : (K0 ⧸ W0) ≃ₗ[K] ((Fin m → K) × SubWrap (LinearMap.ker r)) :=
    LinearEquiv.ofBijective
      (Submodule.liftQ W0 splitMap (by rw [← hsplit_ker]))
      ⟨by
        rw [← LinearMap.ker_eq_bot, Submodule.ker_liftQ, hsplit_ker, Submodule.mkQ_map_self],
       fun p ↦ by
         obtain ⟨x, rfl⟩ := hsplit_surj p
         exact ⟨Submodule.Quotient.mk x, rfl⟩⟩
  have heSplit_map : ∀ z, eSplitQuot (uQuotK0 z) =
      LinearMap.prodMap (jordanBlock K m) (subWrapEnd uK0 hker_r_inv) (eSplitQuot z) := fun z ↦ by
    rcases Submodule.Quotient.mk_surjective _ z with ⟨x, rfl⟩
    refine Prod.ext (by change πQ (r (uK0 x)) = jordanBlock K m (πQ (r x)); rw [hr_map, hπQ_map])
      ((subWrapEquiv _).injective (Subtype.ext ?_))
    change uK0 x - γ (r (uK0 x)) = uK0 (x - γ (r x))
    rw [hr_map, hγ_map, map_sub]
  have hbc_K0 : blockCount uK0 c = blockCount (subWrapEnd uK0 hker_r_inv) c := by
    have hret := blockCount_of_retraction uK0 (jordanBlock K q) r γ hr_map hγ_map hr_γ hker_r_inv c
    rw [blockCount_jordanBlock K hq_pos, ite_eq_right_iff.mpr (fun h ↦ absurd h (ne_of_lt hcq)),
      zero_add] at hret
    exact hret
  have hev : Even (p - 1) := by
    obtain ⟨t', ht'⟩ := hp_odd; exact ⟨t', by omega⟩
  rw [← blockCount_conj' uQuotK0 (symPModFrobAct (K := K) p w) eQuot heQuot_map c,
    blockCount_conj' uQuotK0 _ eSplitQuot heSplit_map c, blockCount_prodMap,
    blockCount_jordanBlock K (by omega : 0 < m), ← hbc_K0,
    hker_bc c hc1 hcq, ite_eq_left_iff.mpr (fun h ↦ absurd hev h), add_comm]

/-- **Exact `S^p(J_w) / J_w^(1)` for `1 ≤ w ≤ p`**:
`blockCount (S^p(J_w) / J_w^(1)) c = [c = p + 1 - w]` for all `1 ≤ c < p`. -/
theorem symP_mod_frob_jordanBlock_le_prime (p : ℕ) [Fact p.Prime] [CharP K p] (hp_odd : Odd p)
    {w : ℕ} (hw1 : 1 ≤ w) (hwp : w ≤ p) {c : ℕ} (hc1 : 1 ≤ c) (hcp : c < p) :
    blockCount (symPModFrobAct (K := K) p w) c = if c = p + 1 - w then 1 else 0 := by
  have h1 : p ^ 1 / p = 1 := by
    rw [pow_one, Nat.div_self (Fact.out : p.Prime).pos]
  by_cases hw_eq1 : w = 1
  · subst hw_eq1
    have hmem : ∀ g : PolyDeg K 1 p, g ∈ frobSub K 1 p := fun g ↦ by
      rw [frobSub_eq_range_frobEmb]
      refine ⟨fun _ ↦ g.1.coeff (Finsupp.single (0 : Fin 1) p), Subtype.ext ?_⟩
      apply MvPolynomial.ext; intro α
      have hsingle0 : (frobEmb K 1 p (fun _ ↦ g.1.coeff (Finsupp.single (0 : Fin 1) p))).1 =
          g.1.coeff (Finsupp.single (0 : Fin 1) p) •
            (MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) K) ^ p := by
        simp [frobEmb]
      rw [hsingle0, MvPolynomial.coeff_smul, MvPolynomial.X_pow_eq_monomial,
        MvPolynomial.coeff_monomial]
      by_cases hα : α = Finsupp.single (0 : Fin 1) p
      · subst hα; simp
      · simp only [Ne.symm hα, ↓reduceIte, smul_zero]
        by_contra hne
        have hwt : Finsupp.weight 1 α = p := by simpa using g.2 (Ne.symm hne)
        apply hα; apply Finsupp.ext; intro i
        have hi : i = 0 := Subsingleton.elim i 0
        subst hi
        have hsum : α 0 = p := by
          rw [← hwt, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
          simp
        simp [hsum]
    have _ : Subsingleton (SymPModFrob K 1 p) := by
      refine ⟨fun a b ↦ ?_⟩
      rcases Submodule.Quotient.mk_surjective _ a with ⟨x, rfl⟩
      rcases Submodule.Quotient.mk_surjective _ b with ⟨y, rfl⟩
      rw [Submodule.Quotient.eq]
      exact hmem (x - y)
    rw [blockCount_of_subsingleton, ite_eq_right_iff.mpr (fun h ↦ by omega)]
  · have hres := symP_mod_frob_jordanBlock_blockCount (K := K) p hp_odd (N := 1) (w := w)
      le_rfl (by rw [h1]; omega) (by simpa using hwp) hc1 (by simpa using hcp)
    have hlt : p ^ 1 - w < p := by simp; omega
    have hL0 : blockCount (extMap p (jordanBlock K (p ^ 1 - w))) (p ^ 1 - c) = 0 :=
      blockCount_extMap_of_finrank_lt (jordanBlock K (p ^ 1 - w)) (by rw [finrank_fin_fun]; omega) _
    rw [hL0, zero_add, h1, pow_one] at hres
    exact hres

end FrobeniusQuotient

end OddPJordan
