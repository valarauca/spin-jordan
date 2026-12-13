/-
Copyright (c) 2026 Spin-Jordan Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ForMathlib.RingTheory.GradedAlgebra.ComulShift
import ForMathlib.RingTheory.Bialgebra.Convolution
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Prime.Factorial

/-!
# Graded Bialgebras, Shear Exponents, Convolution Expansion, and Vandermonde Retraction

Freshman power lemmas, unified `GradedAlgebra.IsShearExponent R n`, graded comultiplication
(`comulProj`/`comulDeg`), primitively-generated graded bialgebras (`IsPrimitivelyGenerated`),
graded convolution perturbation (`IsGradedConv`/`mapDeg_convAlgHom*`), and Vandermonde retraction.
-/

open scoped TensorProduct

section CommuteBinomial
variable {A : Type*} [Semiring A] {n : ℕ} (hn : n ≠ 0)
  (hchoose : ∀ k, 0 < k → k < n → (n.choose k : A) = 0)
include hn hchoose

/-- Noncommutative Freshman's dream for commuting elements under exact binomial vanishing. -/
theorem Commute.add_pow_eq_add_pow_of_choose_eq_zero {x y : A} (hxy : Commute x y) :
    (x + y) ^ n = x ^ n + y ^ n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  rw [hxy.add_pow, Finset.sum_range_succ, Finset.sum_range_succ', Finset.sum_eq_zero fun k hk => by
    rw [hchoose (k + 1) (Nat.succ_pos k) (Nat.succ_lt_succ (Finset.mem_range.mp hk)), mul_zero]]
  simp [add_comm]

/-- Finite-sum Freshman's dream for pairwise-commuting summands under exact binomial vanishing. -/
theorem Finset.sum_pow_eq_sum_pow_of_commute_of_choose_eq_zero {ι : Type*} (s : Finset ι)
    (f : ι → A) (hcomm : ∀ i ∈ s, ∀ j ∈ s, Commute (f i) (f j)) :
    (∑ i ∈ s, f i) ^ n = ∑ i ∈ s, f i ^ n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [zero_pow hn]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi,
      (Commute.sum_right s _ _ fun j hj => hcomm i (Finset.mem_insert_self i s) j
        (Finset.mem_insert_of_mem hj)).add_pow_eq_add_pow_of_choose_eq_zero hn hchoose,
      ih fun a ha b hb => hcomm a (Finset.mem_insert_of_mem ha) b (Finset.mem_insert_of_mem hb)]

end CommuteBinomial

section BinomialVanishing
variable {R : Type*} [CommSemiring R] {n : ℕ} (hn : n ≠ 0)
  (hchoose : ∀ k, 0 < k → k < n → (n.choose k : R) = 0)
include hn hchoose

/-- Freshman's dream in any commutative `R`-algebra under exact binomial vanishing in `R`. -/
theorem add_pow_eq_add_pow_of_choose_eq_zero {B : Type*} [CommSemiring B] [Algebra R B]
    (x y : B) : (x + y) ^ n = x ^ n + y ^ n :=
  (Commute.all x y).add_pow_eq_add_pow_of_choose_eq_zero hn fun k h1 h2 => by
    rw [← map_natCast (algebraMap R B), hchoose k h1 h2, map_zero]

/-- Finite-sum Freshman's dream under exact binomial vanishing in `R`. -/
theorem Finset.sum_pow_eq_sum_pow_of_choose_eq_zero {B ι : Type*} [CommSemiring B] [Algebra R B]
    (s : Finset ι) (f : ι → B) : (∑ i ∈ s, f i) ^ n = ∑ i ∈ s, f i ^ n :=
  Finset.sum_pow_eq_sum_pow_of_commute_of_choose_eq_zero hn
    (fun k h1 h2 => by rw [← map_natCast (algebraMap R B), hchoose k h1 h2, map_zero])
    s f fun _ _ _ _ => Commute.all _ _

/-- The `n`-th power ring endomorphism `r ↦ r ^ n` under exact binomial vanishing in `R`. -/
def powRingHom : R →+* R where
  toFun r := r ^ n
  map_one' := one_pow n
  map_mul' x y := mul_pow x y n
  map_zero' := zero_pow hn
  map_add' := add_pow_eq_add_pow_of_choose_eq_zero hn hchoose

@[simp] theorem powRingHom_apply (r : R) : powRingHom hn hchoose r = r ^ n := rfl

end BinomialVanishing

section BinomialRing
variable {R : Type*} [Ring R] {n : ℕ} (hn : 1 ≤ n)
  (hchoose : ∀ k, 0 < k → k < n → (n.choose k : R) = 0)
include hn hchoose

/-- Under vanishing middle binomial coefficients `n.choose k = 0` in `R`,
`((n - 1).choose j : R) = (-1 : R) ^ j` for all `j < n`. -/
theorem natCast_choose_sub_one_eq_neg_one_pow {j : ℕ} (hj : j < n) :
    ((n - 1).choose j : R) = (-1 : R) ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hrec : ((n - 1).choose j : R) + ((n - 1).choose (j + 1) : R) = 0 := by
      have h := Nat.choose_succ_succ (n - 1) j
      rw [Nat.succ_eq_add_one, Nat.sub_add_cancel hn] at h
      rw [← Nat.cast_add, ← h, hchoose (j + 1) (Nat.succ_pos j) hj]
    rw [ih (Nat.lt_of_succ_lt hj)] at hrec
    rw [pow_succ, mul_neg_one]
    exact eq_neg_of_add_eq_zero_right hrec

/-- Under vanishing middle binomial coefficients `n.choose k = 0`, `(-1 : R) ^ (n - 1) = 1`. -/
theorem neg_one_pow_sub_one_eq_one : (-1 : R) ^ (n - 1) = 1 := by
  have h := natCast_choose_sub_one_eq_neg_one_pow hn hchoose (j := n - 1) (by omega)
  simpa using h.symm

end BinomialRing

/-- Prime-power binomial coefficients vanish in characteristic `p` (for all `e : ℕ`). -/
theorem choose_prime_pow_eq_zero {R : Type*} [AddMonoidWithOne R] {p : ℕ}
    [hp : Fact p.Prime] [CharP R p] (e k : ℕ) (hk₀ : 0 < k) (hk : k < p ^ e) :
    ((p ^ e).choose k : R) = 0 :=
  (CharP.cast_eq_zero_iff R p _).mpr (hp.out.dvd_choose_pow (Nat.ne_of_gt hk₀) (Nat.ne_of_lt hk))

namespace GradedAlgebra

/-- Any natural divisor of a unit natural cast is a unit in `R`. -/
theorem isUnit_natCast_of_dvd {R : Type*} [Semiring R] {a b : ℕ} (hab : a ∣ b)
    (hb : IsUnit (b : R)) : IsUnit (a : R) := by
  obtain ⟨c, rfl⟩ := hab
  rw [Nat.cast_mul] at hb
  exact ((Nat.cast_commute a (c : R)).isUnit_mul_iff.mp hb).1

/-- Unified arithmetic condition for shear-layer regularity and Cartier splittings:
`2 ≤ n`, `(n : R) = 0`, and `IsUnit ((n - 1).factorial : R)`. For composite `n`, this forces
`Subsingleton R`, so middle binomial coefficients vanish unconditionally for all `n`. -/
structure IsShearExponent (R : Type*) [Semiring R] (n : ℕ) : Prop where
  two_le : 2 ≤ n
  natCast_eq_zero : (n : R) = 0
  isUnit_factorial : IsUnit ((n - 1).factorial : R)

section ShearExponentSemiring
variable {R : Type*} [Semiring R] {n : ℕ} (h : IsShearExponent R n)
include h

theorem IsShearExponent.ne_zero : n ≠ 0 := by have := h.two_le; omega

theorem IsShearExponent.isUnit_natCast {k : ℕ} (hk0 : 0 < k) (hkn : k < n) : IsUnit (k : R) :=
  isUnit_natCast_of_dvd (Nat.dvd_factorial hk0 (by omega)) h.isUnit_factorial

theorem IsShearExponent.isUnit_factorial_sub_two : IsUnit ((n - 2).factorial : R) :=
  isUnit_natCast_of_dvd (Nat.factorial_dvd_factorial (by omega)) h.isUnit_factorial

theorem IsShearExponent.natCast_factorial_eq_zero : (n.factorial : R) = 0 := by
  rw [← Nat.mul_factorial_pred h.ne_zero, Nat.cast_mul, h.natCast_eq_zero, zero_mul]

/-- Middle binomial coefficients `(n.choose k : R)` vanish for all `0 < k < n` under
`IsShearExponent R n` (prime `n` via `Nat.Prime.dvd_choose_self`, composite `n` forces `0 = 1`). -/
theorem IsShearExponent.choose_eq_zero {k : ℕ} (hk0 : 0 < k) (hkn : k < n) :
    (n.choose k : R) = 0 := by
  by_cases hp : n.Prime
  · obtain ⟨q, hq⟩ := Nat.Prime.dvd_choose_self hp (by omega) hkn
    rw [hq, Nat.cast_mul, h.natCast_eq_zero, zero_mul]
  · obtain ⟨d, ⟨q, hq⟩, hd1, hdn⟩ := Nat.exists_dvd_of_not_prime2 h.two_le hp
    have hu : IsUnit (0 : R) := by
      have hmul := (h.isUnit_natCast (by omega) hdn).mul
        (h.isUnit_natCast (by nlinarith) (by nlinarith))
      rwa [← Nat.cast_mul, ← hq, h.natCast_eq_zero] at hmul
    have : Subsingleton R := subsingleton_of_zero_eq_one (isUnit_zero_iff.mp hu)
    exact Subsingleton.elim _ _

end ShearExponentSemiring

/-- The Frobenius `n`-th power endomorphism `r ↦ r ^ n` on `[CommSemiring R]` with
`IsShearExponent R n`. -/
def IsShearExponent.powRingHom {R : Type*} [CommSemiring R] {n : ℕ} (h : IsShearExponent R n) :
    R →+* R :=
  _root_.powRingHom h.ne_zero fun _ => h.choose_eq_zero

theorem IsShearExponent.of_choose_eq_zero {R : Type*} [Semiring R] {n : ℕ} (hn : 2 ≤ n)
    (hchoose : ∀ k, 0 < k → k < n → (n.choose k : R) = 0)
    (hfac : IsUnit ((n - 1).factorial : R)) : IsShearExponent R n :=
  ⟨hn, by simpa [Nat.choose_one_right] using hchoose 1 one_pos (by omega), hfac⟩

/-- Bézout constructor: any prime `p` vanishing in a ring `R` is a shear exponent. -/
theorem IsShearExponent.of_prime_natCast_eq_zero {R : Type*} [Ring R] {p : ℕ} (hp : p.Prime)
    (hp0 : (p : R) = 0) : IsShearExponent R p := by
  refine ⟨hp.two_le, hp0, ?_⟩
  have hcop : Nat.Coprime (p - 1).factorial p :=
    (hp.coprime_iff_not_dvd.mpr ((Nat.Prime.dvd_factorial hp).not.mpr
      (by have := hp.two_le; omega))).symm
  have hbez := congrArg (Int.castRingHom R) (Nat.gcd_eq_gcd_ab (p - 1).factorial p)
  simp only [hcop.gcd_eq_one, Nat.cast_one, map_one, map_add, map_mul, map_natCast, hp0, zero_mul,
    add_zero] at hbez
  exact ⟨⟨((p - 1).factorial : R), (Nat.gcdA (p - 1).factorial p : R), hbez.symm,
    (Nat.cast_commute _ _).symm.eq.trans hbez.symm⟩, rfl⟩

/-- Characteristic-`p` prime constructor for `IsShearExponent R p`. -/
theorem IsShearExponent.of_prime (R : Type*) [Ring R] (p : ℕ) [hp : Fact p.Prime] [CharP R p] :
    IsShearExponent R p :=
  .of_prime_natCast_eq_zero hp.out (CharP.cast_eq_zero R p)

section GradedConvDefs
variable {R A B : Type*} [CommSemiring R] [Semiring B] [Algebra R B]

/-- Linear-map convolution `mul' ∘ (F ⊗ G) ∘ comul`. -/
noncomputable abbrev convLinearMap [AddCommMonoid A] [Module R A] [CoalgebraStruct R A]
    (F G : A →ₗ[R] B) : A →ₗ[R] B :=
  LinearMap.mul' R B ∘ₗ TensorProduct.map F G ∘ₗ Coalgebra.comul

/-- Bundled witness that `H = convLinearMap F G` with all three maps preserving grading. -/
structure IsGradedConv [AddCommMonoid A] [Module R A] [CoalgebraStruct R A]
    (𝒜 : ℕ → Submodule R A) (ℬ : ℕ → Submodule R B) (F G H : A →ₗ[R] B) : Prop where
  map_left : PreservesGrading 𝒜 ℬ F
  map_right : PreservesGrading 𝒜 ℬ G
  map_conv : PreservesGrading 𝒜 ℬ H
  eq_conv : H = convLinearMap F G

/-- Graded convolution witness for algebra homomorphisms `F, G, H : A →ₐ[R] B`. -/
abbrev IsGradedAlgConv [Semiring A] [Algebra R A] [CoalgebraStruct R A]
    (𝒜 : ℕ → Submodule R A) (ℬ : ℕ → Submodule R B) (F G H : A →ₐ[R] B) : Prop :=
  IsGradedConv 𝒜 ℬ F.toLinearMap G.toLinearMap H.toLinearMap

end GradedConvDefs

section OfConvAlgHom
variable {R A B : Type*} [CommSemiring R] [Semiring A] [Bialgebra R A] [CommSemiring B]
  [Algebra R B] {𝒜 : ℕ → Submodule R A} {ℬ : ℕ → Submodule R B}

/-- Construct `IsGradedConv` from a `Bialgebra.convAlgHom` equality. -/
theorem IsGradedConv.of_convAlgHom {F G H : A →ₐ[R] B}
    (hF : PreservesGrading 𝒜 ℬ F) (hG : PreservesGrading 𝒜 ℬ G) (hH : PreservesGrading 𝒜 ℬ H)
    (heq : H = Bialgebra.convAlgHom F G) : IsGradedAlgConv 𝒜 ℬ F G H :=
  ⟨hF, hG, hH, by subst heq; rfl⟩

/-- Family constructor for `IsGradedConv` from a uniform `PreservesGrading` witness. -/
theorem IsGradedConv.of_convAlgHom_family {α : Type*} {F : α → A →ₐ[R] B}
    (hF : ∀ a, PreservesGrading 𝒜 ℬ (F a)) {a b c : α}
    (heq : F c = Bialgebra.convAlgHom (F a) (F b)) : IsGradedAlgConv 𝒜 ℬ (F a) (F b) (F c) :=
  .of_convAlgHom (hF a) (hF b) (hF c) heq

end OfConvAlgHom

section GradedComul
variable {ι R A B : Type*} [DecidableEq ι] [CommSemiring R]
  [AddCommMonoid A] [Module R A] [CoalgebraStruct R A]
  (𝒜 : ι → Submodule R A) [DirectSum.Decomposition 𝒜]

/-- Bidegree `(d₁, d₂)` component of comultiplication restricted to `𝒜 m`. -/
noncomputable abbrev comulProj (m d₁ d₂ : ι) : 𝒜 m →ₗ[R] 𝒜 d₁ ⊗[R] 𝒜 d₂ :=
  comulProjOf 𝒜 Coalgebra.comul m d₁ d₂

@[simp] theorem comulProj_apply (m d₁ d₂ : ι) (x : 𝒜 m) :
    comulProj 𝒜 m d₁ d₂ x = projTensor 𝒜 𝒜 d₁ d₂ (Coalgebra.comul (R := R) x.1) := rfl

/-- Canonical graded comultiplication `𝒜 (d₁ + d₂) →ₗ[R] 𝒜 d₁ ⊗[R] 𝒜 d₂`. -/
noncomputable abbrev comulDeg [Add ι] (d₁ d₂ : ι) : 𝒜 (d₁ + d₂) →ₗ[R] 𝒜 d₁ ⊗[R] 𝒜 d₂ :=
  comulProj 𝒜 (d₁ + d₂) d₁ d₂

variable [AddCommMonoid B] [Module R B] [CoalgebraStruct R B]
  (ℬ : ι → Submodule R B) [DirectSum.Decomposition ℬ]
  (F : A →ₗc[R] B) (hF : PreservesGrading 𝒜 ℬ F)

theorem comulProj_naturality (m d₁ d₂ : ι) :
    TensorProduct.map (mapDeg 𝒜 ℬ F.toLinearMap hF d₁) (mapDeg 𝒜 ℬ F.toLinearMap hF d₂) ∘ₗ
        comulProj 𝒜 m d₁ d₂ =
      comulProj ℬ m d₁ d₂ ∘ₗ mapDeg 𝒜 ℬ F.toLinearMap hF m :=
  comulProjOf_naturality 𝒜 ℬ Coalgebra.comul Coalgebra.comul F.toLinearMap hF
    F.map_comp_comul m d₁ d₂

theorem comulDeg_naturality [Add ι] (d₁ d₂ : ι) :
    TensorProduct.map (mapDeg 𝒜 ℬ F.toLinearMap hF d₁) (mapDeg 𝒜 ℬ F.toLinearMap hF d₂) ∘ₗ
        comulDeg 𝒜 d₁ d₂ =
      comulDeg ℬ d₁ d₂ ∘ₗ mapDeg 𝒜 ℬ F.toLinearMap hF (d₁ + d₂) :=
  comulProj_naturality 𝒜 ℬ F hF (d₁ + d₂) d₁ d₂

end GradedComul

/-- Swapping tensor factors in a cocommutative graded coalgebra exchanges `(d₁, d₂)`-projections. -/
theorem comulProj_swap {ι R A : Type*} [DecidableEq ι] [CommSemiring R]
    [AddCommMonoid A] [Module R A] [Coalgebra R A] [Coalgebra.IsCocomm R A]
    (𝒜 : ι → Submodule R A) [DirectSum.Decomposition 𝒜] (m d₁ d₂ : ι) (x : 𝒜 m) :
    TensorProduct.comm R (𝒜 d₁) (𝒜 d₂) (comulProj 𝒜 m d₁ d₂ x) = comulProj 𝒜 m d₂ d₁ x := by
  have hc := LinearMap.congr_fun (TensorProduct.ext' (R := R) fun (_ _ : A) => rfl :
    (TensorProduct.comm R (𝒜 d₁) (𝒜 d₂)).toLinearMap ∘ₗ projTensor 𝒜 𝒜 d₁ d₂ =
      projTensor 𝒜 𝒜 d₂ d₁ ∘ₗ (TensorProduct.comm R A A).toLinearMap) (Coalgebra.comul (R := R) x.1)
  have hco := LinearMap.congr_fun (Coalgebra.IsCocomm.comm_comp_comul (R := R) (A := A)) x.1
  simpa [comulProj, hco] using hc

/-- Graded comultiplication in degree `m`: `comul` splits as the antidiagonal `comulProj` sum. -/
def IsGradedComul {R A : Type*} [CommSemiring R] [AddCommMonoid A] [Module R A]
    [CoalgebraStruct R A] (𝒜 : ℕ → Submodule R A) [DirectSum.Decomposition 𝒜] (m : ℕ) : Prop :=
  ∀ x : 𝒜 m, Coalgebra.comul (R := R) x.1 =
    ∑ j ∈ Finset.range (m + 1),
      TensorProduct.map (𝒜 (m - j)).subtype (𝒜 j).subtype (comulProj 𝒜 m (m - j) j x)

/-- Right-connected graded comultiplication in degree `m`. -/
structure IsRightConnectedComul {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    [CoalgebraStruct R A] (𝒜 : ℕ → Submodule R A) [GradedAlgebra 𝒜] (m : ℕ) : Prop where
  graded : IsGradedComul 𝒜 m
  proj_self_zero : ∀ x : 𝒜 m, comulProj 𝒜 m m 0 x = x ⊗ₜ[R] ⟨1, SetLike.one_mem_graded 𝒜⟩

/-- An `ℕ`-graded bialgebra is primitively generated if `𝒜 n = 𝒜 1 ^ n` and `𝒜 1` is primitive. -/
structure IsPrimitivelyGenerated {R A : Type*} [CommSemiring R] [Semiring A] [Bialgebra R A]
    (𝒜 : ℕ → Submodule R A) : Prop where
  gen : ∀ n, 𝒜 n = 𝒜 1 ^ n
  prim : ∀ x ∈ 𝒜 1, Coalgebra.comul (R := R) x = x ⊗ₜ[R] 1 + 1 ⊗ₜ[R] x

section PrimitivelyGenerated
variable {R A : Type*} [CommSemiring R] [Semiring A] [Bialgebra R A]
  (𝒜 : ℕ → Submodule R A) [GradedAlgebra 𝒜] (hpg : IsPrimitivelyGenerated 𝒜)
include hpg

/-- Every primitively-generated `ℕ`-graded bialgebra (even non-commutative) is cocommutative. -/
theorem IsPrimitivelyGenerated.isCocomm : Coalgebra.IsCocomm R A where
  comm_comp_comul := by
    classical
    have hdeg : ∀ k, ∀ u ∈ 𝒜 k,
        (TensorProduct.comm R A A) (Coalgebra.comul (R := R) u) = Coalgebra.comul (R := R) u := by
      intro k u hu
      refine Submodule.pow_induction_on_left' (𝒜 1)
        (C := fun _ u _ =>
          (Algebra.TensorProduct.comm R A A) (Coalgebra.comul (R := R) u) =
            Coalgebra.comul (R := R) u) ?_ ?_ ?_ (hpg.gen k ▸ hu)
      · intro r
        rw [Bialgebra.comul_algebraMap, Algebra.TensorProduct.algebraMap_apply,
          Algebra.TensorProduct.comm_tmul, Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]
      · exact fun _ _ _ _ _ hu hv => by rw [map_add, map_add, hu, hv]
      · exact fun y hy _ _ _ ih => by
          rw [Bialgebra.comul_mul, map_mul, ih, hpg.prim y hy, map_add,
            Algebra.TensorProduct.comm_tmul, Algebra.TensorProduct.comm_tmul, add_comm]
    refine LinearMap.ext fun x => ?_
    rw [← sum_projSub 𝒜 x, LinearMap.comp_apply, map_sum, map_sum]
    exact Finset.sum_congr rfl fun k _ => hdeg k _ (projSub 𝒜 k x).2

/-- Every primitively-generated graded bialgebra satisfies `IsSignedComulRec` with sign `1`. -/
theorem IsPrimitivelyGenerated.toSignedComulRec :
    IsSignedComulRec 𝒜 Coalgebra.comul (1 : R) where
  gen := hpg.gen
  comul_algebraMap r := by rw [Bialgebra.comul_algebraMap, Algebra.TensorProduct.algebraMap_apply]
  projTensor_mul_left hy u a b := by
    rw [Bialgebra.comul_mul, hpg.prim _ hy, add_mul, map_add, one_pow, one_smul]
    congr 1 <;> refine TensorProduct.inductionOn (Coalgebra.comul (R := R) u) (fun p q => ?_)
        (fun _ _ ha hb => by simp only [mul_add, map_add, ha, hb])
    · simp only [Algebra.TensorProduct.tmul_mul_tmul, one_mul, projTensor_tmul,
        TensorProduct.map_tmul, LinearMap.id_apply]
      exact congrArg (· ⊗ₜ[R] projSub 𝒜 b q) (LinearMap.congr_fun (projSub_comp_mulLeft 𝒜 hy a) p)
    · simp only [Algebra.TensorProduct.tmul_mul_tmul, one_mul, projTensor_tmul,
        TensorProduct.map_tmul, LinearMap.id_apply]
      exact congrArg (projSub 𝒜 a p ⊗ₜ[R] ·) (LinearMap.congr_fun (projSub_comp_mulLeft 𝒜 hy b) q)

theorem comul_eq_sum_comulProj (m : ℕ) : IsGradedComul 𝒜 m :=
  (hpg.toSignedComulRec 𝒜).comul_eq_sum_comulProjOf m

theorem comulProj_self_zero (m : ℕ) (x : 𝒜 m) :
    comulProj 𝒜 m m 0 x = x ⊗ₜ[R] ⟨1, SetLike.one_mem_graded 𝒜⟩ :=
  (hpg.toSignedComulRec 𝒜).comulProjOf_self_zero m x

theorem comulDeg_zero_right (m : ℕ) (x : 𝒜 m) :
    comulDeg 𝒜 m 0 x = x ⊗ₜ[R] ⟨1, SetLike.one_mem_graded 𝒜⟩ :=
  comulProj_self_zero 𝒜 hpg m x

theorem isRightConnectedComul (m : ℕ) : IsRightConnectedComul 𝒜 m :=
  ⟨comul_eq_sum_comulProj 𝒜 hpg m, comulProj_self_zero 𝒜 hpg m⟩

theorem comulProj_zero_self (m : ℕ) (x : 𝒜 m) :
    comulProj 𝒜 m 0 m x = ⟨1, SetLike.one_mem_graded 𝒜⟩ ⊗ₜ[R] x :=
  (hpg.toSignedComulRec 𝒜).comulProjOf_zero_self m x

theorem comulDeg_zero_left (m : ℕ) (x : 𝒜 (0 + m)) :
    comulDeg 𝒜 0 m x = ⟨1, SetLike.one_mem_graded 𝒜⟩ ⊗ₜ[R] ⟨x.1, by simpa using x.2⟩ := by
  simpa using comulProj_zero_self 𝒜 hpg m ⟨x.1, by simpa using x.2⟩

end PrimitivelyGenerated

section GradedConv
variable {R A B : Type*} [CommSemiring R] [Semiring A] [Algebra R A] [CoalgebraStruct R A]
  (𝒜 : ℕ → Submodule R A) [GradedAlgebra 𝒜]
  [Semiring B] [Algebra R B] (ℬ : ℕ → Submodule R B) [GradedAlgebra ℬ]

/-- The `(m - j, j)` graded convolution summand `𝒜 m →ₗ[R] ℬ m` for degree-preserving maps. -/
noncomputable abbrev convTerm {F G : A →ₗ[R] B}
    (hF : PreservesGrading 𝒜 ℬ F) (hG : PreservesGrading 𝒜 ℬ G) (m j : ℕ) : 𝒜 m →ₗ[R] ℬ m :=
  mulProj ℬ (m - j) j m ∘ₗ
    TensorProduct.map (mapDeg 𝒜 ℬ F hF (m - j)) (mapDeg 𝒜 ℬ G hG j) ∘ₗ
    comulProj 𝒜 m (m - j) j

/-- Higher-order (`j ≥ 1`) graded convolution perturbation sum `𝒜 m →ₗ[R] ℬ m`. -/
noncomputable abbrev IsGradedConv.perturb {F G H : A →ₗ[R] B}
    (hc : IsGradedConv 𝒜 ℬ F G H) (m : ℕ) : 𝒜 m →ₗ[R] ℬ m :=
  ∑ j ∈ Finset.Icc 1 m, convTerm 𝒜 ℬ hc.map_left hc.map_right m j

variable {F G H : A →ₗ[R] B} (hc : IsGradedConv 𝒜 ℬ F G H) (m : ℕ)

/-- Degree-`m` convolution expansion for any graded coalgebra/algebra pair. -/
theorem mapDeg_eq_sum_of_conv (hcomul : IsGradedComul 𝒜 m) :
    mapDeg 𝒜 ℬ H hc.map_conv m =
      ∑ j ∈ Finset.range (m + 1), convTerm 𝒜 ℬ hc.map_left hc.map_right m j := by
  refine LinearMap.ext fun x => ?_
  have hx : mapDeg 𝒜 ℬ H hc.map_conv m x = projSub ℬ m (H x.1) :=
    (projSub_of_mem ℬ (hc.map_conv m x.1 x.2)).symm
  have hH : H x.1 = convLinearMap F G x.1 := LinearMap.congr_fun hc.eq_conv x.1
  rw [hx, hH, convLinearMap, LinearMap.comp_apply, LinearMap.comp_apply, hcomul x, map_sum,
    map_sum, map_sum, LinearMap.coe_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hfg : TensorProduct.map F G ∘ₗ TensorProduct.map (𝒜 (m - j)).subtype (𝒜 j).subtype =
      TensorProduct.map (ℬ (m - j)).subtype (ℬ j).subtype ∘ₗ
        TensorProduct.map (mapDeg 𝒜 ℬ F hc.map_left (m - j)) (mapDeg 𝒜 ℬ G hc.map_right j) :=
    TensorProduct.ext' fun _ _ => rfl
  simp only [LinearMap.comp_apply, convTerm, mulProj]
  exact congrArg (projSub ℬ m ∘ₗ LinearMap.mul' R B)
    (LinearMap.congr_fun hfg (comulProj 𝒜 m (m - j) j x))

/-- General two-map additive perturbation expansion over `[Semiring A]` and `[Semiring B]`. -/
theorem mapDeg_eq_add_sum_of_conv (hG1 : G 1 = 1) (hrc : IsRightConnectedComul 𝒜 m) :
    mapDeg 𝒜 ℬ H hc.map_conv m = mapDeg 𝒜 ℬ F hc.map_left m + hc.perturb 𝒜 ℬ m := by
  rw [mapDeg_eq_sum_of_conv 𝒜 ℬ hc m hrc.graded, Finset.sum_range_succ', add_comm]
  congr 1
  · refine LinearMap.ext fun x => Subtype.ext ?_
    simp only [convTerm, LinearMap.comp_apply, Nat.sub_zero, hrc.proj_self_zero x,
      TensorProduct.map_tmul, mulProj_tmul, coe_mapDeg_apply, hG1, mul_one]
    exact congrArg Subtype.val (projSub_of_mem ℬ (hc.map_left m x.1 x.2))
  · refine Finset.sum_nbij (· + 1) (fun k hk => by simp_all [Finset.mem_Icc])
      (fun _ _ _ _ h => Nat.succ.inj h) (fun j hj => ?_) (fun _ _ => rfl)
    simp only [Finset.mem_coe, Finset.mem_Icc] at hj
    exact ⟨j - 1, Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)), by dsimp; omega⟩

end GradedConv

/-- General two-map subtraction perturbation expansion over `[CommRing R]`, `[Ring B]`. -/
theorem mapDeg_sub_eq_sum_of_conv {R A B : Type*} [CommRing R]
    [Semiring A] [Algebra R A] [CoalgebraStruct R A] (𝒜 : ℕ → Submodule R A) [GradedAlgebra 𝒜]
    [Ring B] [Algebra R B] (ℬ : ℕ → Submodule R B) [GradedAlgebra ℬ]
    {F G H : A →ₗ[R] B} (hc : IsGradedConv 𝒜 ℬ F G H) (hG1 : G 1 = 1) (m : ℕ)
    (hrc : IsRightConnectedComul 𝒜 m) :
    mapDeg 𝒜 ℬ H hc.map_conv m - mapDeg 𝒜 ℬ F hc.map_left m = hc.perturb 𝒜 ℬ m :=
  sub_eq_of_eq_add' (mapDeg_eq_add_sum_of_conv 𝒜 ℬ hc m hG1 hrc)

section ConvAlgHom
variable {R A B : Type*} [CommSemiring R] [Semiring A] [Bialgebra R A]
  {𝒜 : ℕ → Submodule R A} [GradedAlgebra 𝒜] (hpg : IsPrimitivelyGenerated 𝒜)
include hpg

theorem IsPrimitivelyGenerated.mapDeg_convAlgHom [Semiring B] [Algebra R B]
    {ℬ : ℕ → Submodule R B} [GradedAlgebra ℬ] {F G H : A →ₐ[R] B}
    (hc : IsGradedAlgConv 𝒜 ℬ F G H) (m : ℕ) :
    mapDeg 𝒜 ℬ H.toLinearMap hc.map_conv m =
      mapDeg 𝒜 ℬ F.toLinearMap hc.map_left m + hc.perturb 𝒜 ℬ m :=
  mapDeg_eq_add_sum_of_conv 𝒜 ℬ hc m G.map_one (isRightConnectedComul 𝒜 hpg m)

theorem IsPrimitivelyGenerated.mapDeg_convAlgHom_one {F G H : A →ₐ[R] A}
    (hc : IsGradedAlgConv 𝒜 𝒜 F G H) (hF : F = AlgHom.id R A) (m : ℕ) :
    mapDeg 𝒜 𝒜 H.toLinearMap hc.map_conv m = LinearMap.id + hc.perturb 𝒜 𝒜 m := by
  rw [hpg.mapDeg_convAlgHom hc m, mapDeg_eq_id_of_algHom 𝒜 hc.map_left hF m]

end ConvAlgHom

section ConvAlgHomRing
variable {R A B : Type*} [CommRing R] [Semiring A] [Bialgebra R A]
  [Ring B] [Algebra R B] {𝒜 : ℕ → Submodule R A} [GradedAlgebra 𝒜]
  {ℬ : ℕ → Submodule R B} [GradedAlgebra ℬ]

theorem IsPrimitivelyGenerated.mapDeg_convAlgHom_sub (hpg : IsPrimitivelyGenerated 𝒜)
    {F G H : A →ₐ[R] B} (hc : IsGradedAlgConv 𝒜 ℬ F G H) (m : ℕ) :
    mapDeg 𝒜 ℬ H.toLinearMap hc.map_conv m - mapDeg 𝒜 ℬ F.toLinearMap hc.map_left m =
      hc.perturb 𝒜 ℬ m :=
  sub_eq_of_eq_add' (hpg.mapDeg_convAlgHom hc m)

end ConvAlgHomRing

section ConvAlgHomOneRing
variable {R A : Type*} [CommRing R] [Ring A] [Bialgebra R A]
  {𝒜 : ℕ → Submodule R A} [GradedAlgebra 𝒜] (hpg : IsPrimitivelyGenerated 𝒜)
  {F G H : A →ₐ[R] A} (hc : IsGradedAlgConv 𝒜 𝒜 F G H)

include hpg in
theorem IsPrimitivelyGenerated.mapDeg_convAlgHom_one_sub (hF : F = AlgHom.id R A) (m : ℕ) :
    mapDeg 𝒜 𝒜 H.toLinearMap hc.map_conv m - LinearMap.id = hc.perturb 𝒜 𝒜 m :=
  sub_eq_of_eq_add' (hpg.mapDeg_convAlgHom_one hc hF m)

end ConvAlgHomOneRing

section CommPrimitivelyGenerated
variable {R A : Type*} [CommSemiring R] [CommSemiring A] [Bialgebra R A]
  (𝒜 : ℕ → Submodule R A) [GradedAlgebra 𝒜] (hpg : IsPrimitivelyGenerated 𝒜)
include hpg

/-- Every commutative primitively-generated graded bialgebra satisfies
`IsSignedPrimitivelyGenerated` with sign `1`. -/
theorem IsPrimitivelyGenerated.toSigned :
    IsSignedPrimitivelyGenerated 𝒜 Coalgebra.comul (1 : R) where
  toIsSignedComulRec := hpg.toSignedComulRec 𝒜
  eps_sq := one_pow 2
  gradedComm _ _ := by simp [mul_comm]

/-- Basis-free Vandermonde Retraction Identity. -/
theorem mulDeg_comp_comulDeg (d₁ d₂ : ℕ) :
    mulDeg 𝒜 d₁ d₂ ∘ₗ comulDeg 𝒜 d₁ d₂ = (Nat.choose (d₁ + d₂) d₁) • LinearMap.id :=
  (hpg.toSigned 𝒜).mulDeg_comp_comulProjOf d₁ d₂

/-- Operator Vandermonde–Lucas Identity for commutative primitively-generated bialgebras. -/
theorem IsPrimitivelyGenerated.choose_smul_mapDeg {B : Type*} [Semiring B] [Algebra R B]
    (ℬ : ℕ → Submodule R B) [GradedAlgebra ℬ] (f : A →ₐ[R] B) (hf : PreservesGrading 𝒜 ℬ f)
    (d₁ d₂ : ℕ) :
    (Nat.choose (d₁ + d₂) d₁) • mapDeg 𝒜 ℬ f.toLinearMap hf (d₁ + d₂) =
      mulDeg ℬ d₁ d₂ ∘ₗ TensorProduct.map (mapDeg 𝒜 ℬ f.toLinearMap hf d₁)
        (mapDeg 𝒜 ℬ f.toLinearMap hf d₂) ∘ₗ comulDeg 𝒜 d₁ d₂ :=
  (hpg.toSigned 𝒜).choose_smul_mapDeg ℬ f hf d₁ d₂

end CommPrimitivelyGenerated

end GradedAlgebra
