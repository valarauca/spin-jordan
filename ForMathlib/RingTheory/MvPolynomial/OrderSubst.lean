/-
Copyright (c) 2026 Spin-Jordan Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs

/-!
# Vanishing-Order and Multiplicative-Substitution Calculus for `MvPolynomial`

Establishes a general `[CommSemiring R]` / `[CommRing R]` vanishing-order predicate `HasOrderGe N g`
and multiplicative substitution `substHom u : MvPolynomial σ R →ₐ[R] MvPolynomial σ R`
(`X i ↦ X i * u i`) for an arbitrary index type `σ` (no `[Fintype σ]` hypothesis):
* `MvPolynomial.HasOrderGe` closure under `0`, monotonicity, homogeneity, monomials, `+`, `•`,
  `*`, `∑`, `∏`, `^`, `-`, subtraction of the lowest homogeneous component, and telescoping
  `prod_sub_prod` / `pow_sub_pow`.
* `MvPolynomial.isSymmetric_homogeneousComponent` and `MvPolynomial.isHomogeneous_psum`.
* `MvPolynomial.substHom`, `MvPolynomial.IsPermEquivSubst`, `MvPolynomial.substSym`,
  `MvPolynomial.substHom_const_of_isHomogeneous`, `MvPolynomial.coeff_substHom_one_add_X_pow_mul`,
  `MvPolynomial.hasOrderGe_substHom`, `MvPolynomial.hasOrderGe_substHom_sub`,
  `MvPolynomial.hasOrderGe_substHom_one_add_sub`, and
  `MvPolynomial.hasOrderGe_substHom_monomial_sub`.
-/

namespace MvPolynomial

section OrderSemiring

variable {σ R : Type*} [CommSemiring R]

/-- A multivariate polynomial has vanishing order at least `N` if every monomial in its support
has total degree at least `N`. -/
def HasOrderGe (N : ℕ) (g : MvPolynomial σ R) : Prop :=
  ∀ m ∈ g.support, N ≤ m.degree

theorem HasOrderGe.zero (N : ℕ) : HasOrderGe N (0 : MvPolynomial σ R) := by
  intro m hm
  simp at hm

theorem HasOrderGe.zero_order (g : MvPolynomial σ R) : HasOrderGe 0 g :=
  fun _ _ => Nat.zero_le _

theorem HasOrderGe.mono {M N : ℕ} {g : MvPolynomial σ R} (hMN : M ≤ N) (hg : HasOrderGe N g) :
    HasOrderGe M g :=
  fun m hm => le_trans hMN (hg m hm)

theorem HasOrderGe.of_isHomogeneous {N : ℕ} {g : MvPolynomial σ R} (hg : g.IsHomogeneous N) :
    HasOrderGe N g := fun m hm => by
  have h := hg (mem_support_iff.mp hm)
  simp only [Finsupp.weight_apply, Finsupp.sum, Pi.one_apply, smul_eq_mul, mul_one] at h
  exact le_of_eq h.symm

theorem HasOrderGe.monomial {N : ℕ} {m : σ →₀ ℕ} (hm : N ≤ m.degree) (c : R) :
    HasOrderGe N (monomial m c) := by
  intro d hd
  rw [show d = m from Finset.mem_singleton.mp (support_monomial_subset hd)]
  exact hm

theorem HasOrderGe.X (i : σ) : HasOrderGe 1 (X i : MvPolynomial σ R) :=
  HasOrderGe.of_isHomogeneous (isHomogeneous_X R i)

theorem HasOrderGe.add {N : ℕ} {f g : MvPolynomial σ R}
    (hf : HasOrderGe N f) (hg : HasOrderGe N g) : HasOrderGe N (f + g) := fun m hm => by
  classical
  rcases Finset.mem_union.mp (support_add hm) with h | h
  · exact hf m h
  · exact hg m h

theorem HasOrderGe.smul {N : ℕ} {g : MvPolynomial σ R} (c : R) (hg : HasOrderGe N g) :
    HasOrderGe N (c • g) :=
  fun m hm => hg m (support_smul hm)

theorem HasOrderGe.C_mul {N : ℕ} {g : MvPolynomial σ R} (c : R) (hg : HasOrderGe N g) :
    HasOrderGe N (C c * g) := by
  rw [← smul_eq_C_mul]
  exact hg.smul c

theorem HasOrderGe.mul {M N : ℕ} {f g : MvPolynomial σ R}
    (hf : HasOrderGe M f) (hg : HasOrderGe N g) : HasOrderGe (M + N) (f * g) := fun m hm => by
  classical
  have hne : (f * g).coeff m ≠ 0 := mem_support_iff.mp hm
  rw [coeff_mul] at hne
  obtain ⟨⟨a, b⟩, hab, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  have ha : a ∈ f.support := mem_support_iff.mpr (left_ne_zero_of_mul hterm)
  have hb : b ∈ g.support := mem_support_iff.mpr (right_ne_zero_of_mul hterm)
  rw [← Finset.mem_antidiagonal.mp hab, map_add]
  exact Nat.add_le_add (hf a ha) (hg b hb)

theorem HasOrderGe.sum {ι : Type*} {N : ℕ} (s : Finset ι) (F : ι → MvPolynomial σ R)
    (hF : ∀ i ∈ s, HasOrderGe N (F i)) : HasOrderGe N (∑ i ∈ s, F i) := fun m hm => by
  have hne : (∑ i ∈ s, F i).coeff m ≠ 0 := mem_support_iff.mp hm
  rw [coeff_sum] at hne
  obtain ⟨i, hi, hmi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  exact hF i hi m (mem_support_iff.mpr hmi)

theorem HasOrderGe.prod {ι : Type*} (s : Finset ι) (deg : ι → ℕ) (F : ι → MvPolynomial σ R)
    (hF : ∀ i ∈ s, HasOrderGe (deg i) (F i)) :
    HasOrderGe (∑ i ∈ s, deg i) (∏ i ∈ s, F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using HasOrderGe.zero_order (1 : MvPolynomial σ R)
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    exact (hF a (Finset.mem_insert_self a s)).mul
      (ih fun i hi => hF i (Finset.mem_insert_of_mem hi))

theorem HasOrderGe.pow {N : ℕ} {f : MvPolynomial σ R} (hf : HasOrderGe N f) (k : ℕ) :
    HasOrderGe (k * N) (f ^ k) := by
  induction k with
  | zero => simpa using HasOrderGe.zero_order (1 : MvPolynomial σ R)
  | succ k ih =>
    rw [pow_succ, Nat.succ_mul]
    exact ih.mul hf

theorem HasOrderGe.coeff_zero {N : ℕ} {g : MvPolynomial σ R} (hN : 1 ≤ N) (hg : HasOrderGe N g) :
    g.coeff 0 = 0 := by
  by_contra h
  have hle := hg 0 (mem_support_iff.mpr h)
  simp only [map_zero] at hle
  omega

theorem HasOrderGe.coeff_zero_one_add {N : ℕ} {g : MvPolynomial σ R} (hN : 1 ≤ N)
    (hg : HasOrderGe N g) : (1 + g).coeff 0 = 1 := by
  classical
  rw [← lcoeff_apply, map_add, lcoeff_apply, lcoeff_apply, coeff_one, ite_eq_left rfl,
    hg.coeff_zero hN, add_zero]

theorem HasOrderGe.one_of_coeff_zero {g : MvPolynomial σ R} (hg : g.coeff 0 = 0) :
    HasOrderGe 1 g := fun m hm => by
  by_contra hlt
  have hdeg : m.degree = 0 := by omega
  have hm0 : m = 0 := Finsupp.ext fun i => by
    by_contra hi
    have : 0 < m.degree := Finset.sum_pos' (fun _ _ => Nat.zero_le _)
      ⟨i, Finsupp.mem_support_iff.mpr hi, Nat.pos_of_ne_zero hi⟩
    omega
  exact mem_support_iff.mp hm (hm0 ▸ hg)

theorem isHomogeneous_psum (σ R : Type*) [Fintype σ] [CommSemiring R] (k : ℕ) :
    (psum σ R k).IsHomogeneous k := by
  rw [psum]
  exact IsHomogeneous.sum _ _ _ fun i _ => by
    simpa [one_mul] using (isHomogeneous_X R i).pow k

theorem isSymmetric_homogeneousComponent {N : ℕ} {g : MvPolynomial σ R} (hg : g.IsSymmetric) :
    (homogeneousComponent N g).IsSymmetric := fun τ => by
  rw [rename_homogeneousComponent, hg τ]

/-- Over a finite index type `σ`, `∏ i, X i ^ e i` equals `monomial (equivFunOnFinite.symm e) 1`. -/
theorem prod_univ_X_pow_eq_monomial [Fintype σ] (e : σ → ℕ) :
    (∏ i : σ, (X i : MvPolynomial σ R) ^ e i) =
      monomial (Finsupp.equivFunOnFinite.symm e) 1 := by
  rw [← prod_X_pow_eq_monomial]
  refine (Finset.prod_subset (Finset.subset_univ _) fun i _ hi => ?_).symm
  have : e i = 0 := by simpa using hi
  rw [this, pow_zero]

end OrderSemiring

section OrderRing

variable {σ R : Type*} [CommRing R]

theorem HasOrderGe.neg {N : ℕ} {g : MvPolynomial σ R} (hg : HasOrderGe N g) :
    HasOrderGe N (-g) := by
  simpa using hg.smul (-1 : R)

theorem HasOrderGe.sub {N : ℕ} {f g : MvPolynomial σ R}
    (hf : HasOrderGe N f) (hg : HasOrderGe N g) : HasOrderGe N (f - g) := by
  rw [sub_eq_add_neg]
  exact hf.add hg.neg

theorem HasOrderGe.coeff_zero_one_sub {N : ℕ} {g : MvPolynomial σ R} (hN : 1 ≤ N)
    (hg : HasOrderGe N g) : (1 - g).coeff 0 = 1 := by
  rw [sub_eq_add_neg]
  exact hg.neg.coeff_zero_one_add hN

theorem HasOrderGe.sub_homogeneousComponent {N : ℕ} {g : MvPolynomial σ R}
    (hg : HasOrderGe N g) : HasOrderGe (N + 1) (g - homogeneousComponent N g) := fun m hm => by
  have hne : (g - homogeneousComponent N g).coeff m ≠ 0 := mem_support_iff.mp hm
  rw [show (g - homogeneousComponent N g).coeff m =
      g.coeff m - (homogeneousComponent N g).coeff m from map_sub (lcoeff R m) _ _,
    coeff_homogeneousComponent] at hne
  by_cases hdeg : m.degree = N
  · simp [hdeg] at hne
  · simp only [hdeg, ↓reduceIte, sub_zero] at hne
    have hle := hg m (mem_support_iff.mpr hne)
    omega

/-- Telescoping order bound for differences of finite products. -/
theorem HasOrderGe.prod_sub_prod {ι : Type*} (s : Finset ι) (deg : ι → ℕ) {M : ℕ}
    (A B : ι → MvPolynomial σ R)
    (hA : ∀ i ∈ s, HasOrderGe (deg i) (A i))
    (hB : ∀ i ∈ s, HasOrderGe (deg i) (B i))
    (hAB : ∀ i ∈ s, HasOrderGe (deg i + M) (A i - B i)) :
    HasOrderGe ((∑ i ∈ s, deg i) + M) (∏ i ∈ s, A i - ∏ i ∈ s, B i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using HasOrderGe.zero _
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, Finset.prod_insert ha]
    have hsplit : A a * ∏ i ∈ s, A i - B a * ∏ i ∈ s, B i =
        A a * (∏ i ∈ s, A i - ∏ i ∈ s, B i) + (A a - B a) * ∏ i ∈ s, B i := by ring
    rw [hsplit]
    have h1 := (hA a (Finset.mem_insert_self a s)).mul
      (ih (fun i hi => hA i (Finset.mem_insert_of_mem hi))
          (fun i hi => hB i (Finset.mem_insert_of_mem hi))
          (fun i hi => hAB i (Finset.mem_insert_of_mem hi)))
    have h2 := (hAB a (Finset.mem_insert_self a s)).mul
      (HasOrderGe.prod s deg B fun i hi => hB i (Finset.mem_insert_of_mem hi))
    rw [← Nat.add_assoc] at h1
    rw [show deg a + M + ∑ i ∈ s, deg i = deg a + ∑ i ∈ s, deg i + M by omega] at h2
    exact h1.add h2

/-- Telescoping order bound for differences of powers. -/
theorem HasOrderGe.pow_sub_pow {d M : ℕ} {a b : MvPolynomial σ R}
    (ha : HasOrderGe d a) (hb : HasOrderGe d b) (hab : HasOrderGe (d + M) (a - b)) (k : ℕ) :
    HasOrderGe (k * d + M) (a ^ k - b ^ k) := by
  simpa using HasOrderGe.prod_sub_prod (Finset.univ : Finset (Fin k)) (fun _ => d)
    (fun _ => a) (fun _ => b) (fun _ _ => ha) (fun _ _ => hb) (fun _ _ => hab)

end OrderRing

section SubstCalculus

variable {σ R : Type*} [CommSemiring R]

/-- Multiplicative variable substitution `X i ↦ X i * u i`. -/
noncomputable def substHom (u : σ → MvPolynomial σ R) : MvPolynomial σ R →ₐ[R] MvPolynomial σ R :=
  aeval fun i => X i * u i

@[simp]
theorem substHom_X (u : σ → MvPolynomial σ R) (i : σ) :
    substHom u (X i) = X i * u i :=
  aeval_X _ i

/-- Permutation-equivariance condition `rename τ (u i) = u (τ i)` for a family of multipliers. -/
def IsPermEquivSubst (u : σ → MvPolynomial σ R) : Prop :=
  ∀ (τ : Equiv.Perm σ) (i : σ), rename τ (u i) = u (τ i)

theorem substHom_rename_comm (u : σ → MvPolynomial σ R) (hequiv : IsPermEquivSubst u)
    (τ : Equiv.Perm σ) (f : MvPolynomial σ R) :
    rename τ (substHom u f) = substHom u (rename τ f) := by
  induction f using MvPolynomial.induction_on with
  | C r => simp [substHom]
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p i hp => simp [map_mul, hp, hequiv τ i]

theorem substHom_isSymmetric (u : σ → MvPolynomial σ R) (hequiv : IsPermEquivSubst u)
    {f : MvPolynomial σ R} (hf : f.IsSymmetric) : (substHom u f).IsSymmetric := fun τ => by
  rw [substHom_rename_comm u hequiv τ f, hf τ]

/-- Restriction of a permutation-equivariant `substHom u` to `symmetricSubalgebra σ R`. -/
noncomputable def substSym (u : σ → MvPolynomial σ R) (hequiv : IsPermEquivSubst u) :
    symmetricSubalgebra σ R →ₐ[R] symmetricSubalgebra σ R where
  toFun f := ⟨substHom u f.1, substHom_isSymmetric u hequiv f.2⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' _ _ := Subtype.ext (map_mul _ _ _)
  map_zero' := Subtype.ext (map_zero _)
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  commutes' r := Subtype.ext (AlgHom.commutes (substHom u) r)

@[simp]
theorem substSym_coe (u : σ → MvPolynomial σ R) (hequiv : IsPermEquivSubst u)
    (f : symmetricSubalgebra σ R) : (substSym u hequiv f : MvPolynomial σ R) = substHom u f.1 :=
  rfl

theorem substHom_monomial (u : σ → MvPolynomial σ R) (m : σ →₀ ℕ) (c : R) :
    substHom u (monomial m c) = C c * m.prod fun i e => (X i * u i) ^ e := by
  rw [monomial_eq, map_mul, substHom, aeval_C, algebraMap_eq, Finsupp.prod, map_prod]
  congr 1
  exact Finset.prod_congr rfl fun i _ => by rw [map_pow, aeval_X]

/-- Scaling every variable `X i ↦ X i * s` multiplies a homogeneous degree-`N` polynomial
by `s ^ N` (for an arbitrary index type `σ`). -/
theorem substHom_const_of_isHomogeneous {N : ℕ} {f : MvPolynomial σ R}
    (s : MvPolynomial σ R) (hf : f.IsHomogeneous N) :
    substHom (fun _ => s) f = s ^ N * f := by
  conv_lhs => rw [f.as_sum]
  conv_rhs => rw [f.as_sum, Finset.mul_sum]
  rw [map_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hdeg : m.degree = N := by
    have h := hf (mem_support_iff.mp hm)
    simp only [Finsupp.weight_apply, Finsupp.sum, Pi.one_apply, smul_eq_mul, mul_one] at h
    exact h
  rw [substHom_monomial, monomial_eq]
  have hprod : (m.prod fun i e => (X i * s) ^ e) = s ^ N * m.prod fun i e => X i ^ e := by
    rw [Finsupp.prod, Finsupp.prod]
    simp_rw [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
    rw [show ∑ i ∈ m.support, m i = N from hdeg, mul_comm]
  rw [hprod]
  ring

/-- Multiplying by `X i ^ k` annihilates the coefficient of any monomial with `m i < k`. -/
theorem coeff_mul_X_pow_eq_zero_of_lt (p : MvPolynomial σ R) {i : σ} {k : ℕ} {m : σ →₀ ℕ}
    (hm : m i < k) : (p * X i ^ k).coeff m = 0 := by
  classical
  rw [X_pow_eq_monomial, coeff_mul]
  refine Finset.sum_eq_zero fun x hx => ?_
  rw [coeff_monomial]
  split_ifs with hxb
  · exfalso
    have hmi : x.1 i + x.2 i = m i := by
      simpa using DFunLike.congr_fun (Finset.mem_antidiagonal.mp hx) i
    have hbi : x.2 i = k := by rw [← hxb, Finsupp.single_eq_same]
    omega
  · exact mul_zero _

/-- Substituting `X i ↦ X i * (1 + X i ^ r * q i)` fixes the coefficient of every monomial `m`
with all exponents `m i ≤ r` (non-vacuous at `r = 0`, where it preserves the constant term). -/
theorem coeff_substHom_one_add_X_pow_mul {r : ℕ} (q : σ → MvPolynomial σ R)
    (f : MvPolynomial σ R) {m : σ →₀ ℕ} (hm : ∀ i, m i ≤ r) :
    (substHom (fun i => 1 + X i ^ r * q i) f).coeff m = f.coeff m := by
  classical
  induction f using MvPolynomial.induction_on generalizing m with
  | C a => simp [substHom]
  | add p₁ p₂ hp₁ hp₂ =>
    simp only [map_add, ← lcoeff_apply]
    exact congrArg₂ (· + ·) (hp₁ hm) (hp₂ hm)
  | mul_X p i ih =>
    have hsplit : substHom (fun j => 1 + X j ^ r * q j) (p * X i) =
        substHom (fun j => 1 + X j ^ r * q j) p * X i +
          (substHom (fun j => 1 + X j ^ r * q j) p * q i) * X i ^ (r + 1) := by
      rw [map_mul, substHom_X, pow_succ']
      ring
    rw [hsplit, ← lcoeff_apply, map_add, lcoeff_apply, lcoeff_apply,
      coeff_mul_X_pow_eq_zero_of_lt _ (Nat.lt_succ_of_le (hm i)), add_zero,
      coeff_mul_X', coeff_mul_X']
    split_ifs with hmem
    · exact ih fun j => (Finsupp.tsub_apply (f := m) (g := Finsupp.single i 1) (a := j) ▸
        Nat.sub_le _ _).trans (hm j)
    · rfl

/-- `substHom u` preserves `HasOrderGe N` for an arbitrary index type `σ`. -/
theorem hasOrderGe_substHom {N : ℕ} {g : MvPolynomial σ R}
    (u : σ → MvPolynomial σ R) (hg : HasOrderGe N g) : HasOrderGe N (substHom u g) := by
  rw [g.as_sum, map_sum]
  refine HasOrderGe.sum _ _ fun m hm => ?_
  rw [substHom_monomial]
  have hprod : HasOrderGe m.degree (m.prod fun i e => (X i * u i) ^ e) := by
    rw [Finsupp.prod]
    exact HasOrderGe.prod m.support (fun i => m i) (fun i => (X i * u i) ^ m i) fun i _ => by
      simpa using ((HasOrderGe.X i).mul (HasOrderGe.zero_order (u i))).pow (m i)
  exact (hprod.C_mul (g.coeff m)).mono (hg m hm)

/-- Master perturbative order bound: if `u i - v i` has order `≥ M` for all `i`, then
`substHom u g - substHom v g` has order `≥ N + M` whenever `HasOrderGe N g` (arbitrary `σ`). -/
theorem hasOrderGe_substHom_sub {R : Type*} [CommRing R] {M N : ℕ}
    {g : MvPolynomial σ R} {u v : σ → MvPolynomial σ R}
    (huv : ∀ i, HasOrderGe M (u i - v i)) (hg : HasOrderGe N g) :
    HasOrderGe (N + M) (substHom u g - substHom v g) := by
  have heq : substHom u g - substHom v g =
      ∑ m ∈ g.support, (substHom u (monomial m (g.coeff m)) -
        substHom v (monomial m (g.coeff m))) := by
    conv_lhs => rw [g.as_sum]
    rw [map_sum, map_sum, Finset.sum_sub_distrib]
  rw [heq]
  refine HasOrderGe.sum _ _ fun m hm => ?_
  rw [substHom_monomial, substHom_monomial, ← mul_sub]
  have hdiff : HasOrderGe (m.degree + M)
      ((m.prod fun i e => (X i * u i) ^ e) - m.prod fun i e => (X i * v i) ^ e) := by
    rw [Finsupp.prod, Finsupp.prod]
    exact HasOrderGe.prod_sub_prod m.support (fun i => m i)
      (fun i => (X i * u i) ^ m i) (fun i => (X i * v i) ^ m i)
      (fun i _ => by simpa using ((HasOrderGe.X i).mul (HasOrderGe.zero_order _)).pow (m i))
      (fun i _ => by simpa using ((HasOrderGe.X i).mul (HasOrderGe.zero_order _)).pow (m i))
      (fun i _ => by
        simpa [mul_one, ← mul_sub] using HasOrderGe.pow_sub_pow
          (show HasOrderGe 1 (X i * u i) by
            simpa using (HasOrderGe.X i).mul (HasOrderGe.zero_order _))
          (show HasOrderGe 1 (X i * v i) by
            simpa using (HasOrderGe.X i).mul (HasOrderGe.zero_order _))
          (by rw [← mul_sub]; exact (HasOrderGe.X i).mul (huv i)) (m i))
  exact (hdiff.C_mul (g.coeff m)).mono (Nat.add_le_add_right (hg m hm) M)

/-- Perturbative order bound: substituting `X i ↦ X i * (1 + h i)` with `HasOrderGe M (h i)`
changes any `g` of order `≥ N` by an error of order `≥ N + M` (arbitrary index type `σ`). -/
theorem hasOrderGe_substHom_one_add_sub {R : Type*} [CommRing R] {M N : ℕ}
    {g : MvPolynomial σ R} (h : σ → MvPolynomial σ R)
    (hh : ∀ i, HasOrderGe M (h i)) (hg : HasOrderGe N g) :
    HasOrderGe (N + M) (substHom (fun i => 1 + h i) g - g) := by
  have hid : ∀ p : MvPolynomial σ R, substHom (fun _ : σ => (1 : MvPolynomial σ R)) p = p := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C r => simp [substHom]
    | add p q hp hq => simp [map_add, hp, hq]
    | mul_X p i hp => simp [map_mul, hp]
  rw [show substHom (fun i => 1 + h i) g - g =
      substHom (fun i => 1 + h i) g - substHom (fun _ => 1) g from congrArg _ (hid g).symm]
  exact hasOrderGe_substHom_sub (u := fun i => 1 + h i) (v := fun _ => 1)
    (fun i => by rw [add_sub_cancel_left]; exact hh i) hg

/-- Triangularity of `substHom u` on a monomial: `substHom u (monomial m 1)` equals the scaled
monomial `(∏ u_i(0)^{m_i}) * monomial m 1` plus terms of strictly higher degree (arbitrary `σ`). -/
theorem hasOrderGe_substHom_monomial_sub {R : Type*} [CommRing R]
    (u : σ → MvPolynomial σ R) (m : σ →₀ ℕ) :
    HasOrderGe (m.degree + 1)
      (substHom u (monomial m 1) - C (m.prod fun i k => (u i).coeff 0 ^ k) * monomial m 1) := by
  have hconst : substHom (fun i => C ((u i).coeff 0)) (monomial m 1) =
      C (m.prod fun i k => (u i).coeff 0 ^ k) * monomial m 1 := by
    rw [substHom_monomial, monomial_eq, map_one, one_mul, one_mul]
    simp only [Finsupp.prod, map_prod, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => by rw [mul_pow, map_pow, mul_comm]
  rw [← hconst]
  exact hasOrderGe_substHom_sub (M := 1) (u := u) (v := fun i => C ((u i).coeff 0))
    (fun i => HasOrderGe.one_of_coeff_zero <| by
      change (lcoeff R (0 : σ →₀ ℕ)) (u i - C ((u i).coeff 0)) = 0
      rw [map_sub]
      simp)
    (HasOrderGe.monomial le_rfl 1)

end SubstCalculus

/-- Two polynomials agree on every squarefree monomial `mp` modulo any `c : R` dividing every
middle binomial coefficient `mp.degree.choose k` (`0 < k < mp.degree`). -/
def SqfCoeffCongr {σ R : Type*} [CommRing R] (f g : MvPolynomial σ R) : Prop :=
  ∀ {c : R} {mp : σ →₀ ℕ}, (∀ i, mp i ≤ 1) →
    (∀ k, 0 < k → k < mp.degree → c ∣ (mp.degree.choose k : R)) →
    c ∣ (f.coeff mp - g.coeff mp)

end MvPolynomial
