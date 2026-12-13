/-
Copyright (c) 2026 Spin-Jordan Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ForMathlib.LinearAlgebra.End.JordanBlock
import ForMathlib.LinearAlgebra.SymmetricAlgebra.Comul
import ForMathlib.RingTheory.ForwardDiffBinomial
import Mathlib.LinearAlgebra.SymmetricAlgebra.Basis
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# Multivariate-Polynomial Unipotent Jordan-Block Operator

General `ForMathlib` polynomial realization `JordanBlock.unipMvAlgHom A w` of the unipotent
Jordan block `X_i ↦ X_i + X_{i+1}` on `MvPolynomial (Fin w) A`:
* `unipMvAlgHom` over `[CommSemiring A]`, arbitrary ring-hom naturality `unipMvAlgHom_map` and
  `unipMvAlgHom_sub_one_pow_map`, and power action `unipMvAlgHom_pow_X` over `[CommSemiring A]`.
* Homogeneity preservation `unipMvAlgHom_sub_one_pow_isHomogeneous` and binomial-vanishing
  Frobenius shift `unipMvAlgHom_sub_one_pow_X_pow_of_choose_eq_zero`.
* Compatibility `equivMvPolynomial_map_unip` with `SymmetricAlgebra.map R (JordanBlock.unip R w)`.
* Exact forward-difference coefficient formula `coeff_unipMvAlgHom_sub_one_pow_X_pow` over
  arbitrary `[CommRing A]` and arbitrary exponent `r : ℕ`.
-/

open LinearMap Module.End
open MvPolynomial (X C)

namespace JordanBlock

/-- Unipotent Jordan-block algebra endomorphism `X_i ↦ X_i + X_{i+1}` on `MvPolynomial (Fin w) A`
over an arbitrary `[CommSemiring A]`. -/
noncomputable def unipMvAlgHom (A : Type*) [CommSemiring A] (w : ℕ) :
    MvPolynomial (Fin w) A →ₐ[A] MvPolynomial (Fin w) A :=
  MvPolynomial.aeval fun i : Fin w => X i + if h : i.1 + 1 < w then X ⟨i.1 + 1, h⟩ else 0

theorem unipMvAlgHom_map {A B : Type*} [CommSemiring A] [CommSemiring B] (f : A →+* B)
    (w : ℕ) (P : MvPolynomial (Fin w) A) :
    MvPolynomial.map f (unipMvAlgHom A w P) = unipMvAlgHom B w (MvPolynomial.map f P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [unipMvAlgHom]
  | add P Q hP hQ => simp [map_add, hP, hQ]
  | mul_X P i hP =>
    rw [map_mul, map_mul, map_mul, hP]
    simp only [unipMvAlgHom, MvPolynomial.aeval_X, MvPolynomial.map_X, map_add]
    split_ifs with h <;> simp [h]

theorem unipMvAlgHom_sub_one_pow_map {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B)
    (w m : ℕ) (P : MvPolynomial (Fin w) A) :
    MvPolynomial.map f ((((unipMvAlgHom A w).toLinearMap - 1) ^ m) P) =
      (((unipMvAlgHom B w).toLinearMap - 1) ^ m) (MvPolynomial.map f P) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', Module.End.mul_apply, pow_succ', Module.End.mul_apply, LinearMap.sub_apply,
      LinearMap.sub_apply, AlgHom.toLinearMap_apply, AlgHom.toLinearMap_apply,
      Module.End.one_apply, Module.End.one_apply, map_sub, unipMvAlgHom_map, ih]

theorem unipMvAlgHom_sub_one_pow_isHomogeneous {A : Type*} [CommRing A] {w d : ℕ} (m : ℕ)
    {P : MvPolynomial (Fin w) A} (hP : P.IsHomogeneous d) :
    ((((unipMvAlgHom A w).toLinearMap - 1) ^ m) P).IsHomogeneous d := by
  induction m with
  | zero => simpa using hP
  | succ m ih =>
    rw [pow_succ', Module.End.mul_apply, LinearMap.sub_apply, AlgHom.toLinearMap_apply,
      Module.End.one_apply]
    let g : Fin w → MvPolynomial (Fin w) A :=
      fun i => X i + if h : i.1 + 1 < w then X (⟨i.1 + 1, h⟩ : Fin w) else 0
    have hg : ∀ i : Fin w, (g i).IsHomogeneous 1 := fun i => by
      dsimp only [g]
      split_ifs with h
      · exact (MvPolynomial.isHomogeneous_X A i).add
          (MvPolynomial.isHomogeneous_X A (⟨i.1 + 1, h⟩ : Fin w))
      · rw [add_zero]
        exact MvPolynomial.isHomogeneous_X A i
    have h1 : (unipMvAlgHom A w ((((unipMvAlgHom A w).toLinearMap - 1) ^ m) P)).IsHomogeneous d :=
      by
        change (MvPolynomial.aeval g _).IsHomogeneous d
        rw [← one_mul d]
        exact ih.aeval g hg
    exact h1.sub ih

theorem unipMvAlgHom_sub_one_pow_X_pow_of_choose_eq_zero {A : Type*} [CommRing A] {w n : ℕ}
    (hn : n ≠ 0) (hchoose : ∀ r, 0 < r → r < n → (n.choose r : A) = 0) (a : Fin w) (k : ℕ) :
    (((unipMvAlgHom A w).toLinearMap - 1) ^ k) (X a ^ n) =
      if h : a.1 + k < w then X ⟨a.1 + k, h⟩ ^ n else 0 := by
  have hstep : ∀ i : Fin w, (((unipMvAlgHom A w).toLinearMap - 1) (X i ^ n)) =
      if h : i.1 + 1 < w then X ⟨i.1 + 1, h⟩ ^ n else 0 := fun i => by
    change unipMvAlgHom A w (X i ^ n) - X i ^ n = _
    rw [map_pow, unipMvAlgHom, MvPolynomial.aeval_X,
      add_pow_eq_add_pow_of_choose_eq_zero hn hchoose, add_sub_cancel_left]
    split_ifs <;> simp [zero_pow hn]
  induction k with
  | zero => simp [Module.End.one_eq_id, a.isLt]
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply, ih]
    split_ifs with h1 h2
    · rw [hstep, dite_eq_left (by dsimp; omega)]
      rfl
    · rw [hstep, dite_eq_right (by dsimp; omega)]
    · omega
    · simp

theorem equivMvPolynomial_map_unip (R : Type*) [CommSemiring R] (w : ℕ)
    (x : SymmetricAlgebra R (Fin w → R)) :
    SymmetricAlgebra.equivMvPolynomial (Pi.basisFun R (Fin w))
        (SymmetricAlgebra.map R (unip R w) x) =
      unipMvAlgHom R w (SymmetricAlgebra.equivMvPolynomial (Pi.basisFun R (Fin w)) x) := by
  have h : ((SymmetricAlgebra.equivMvPolynomial (Pi.basisFun R (Fin w))).toAlgHom.comp
        (SymmetricAlgebra.map R (unip R w))) =
      (unipMvAlgHom R w).comp
        (SymmetricAlgebra.equivMvPolynomial (Pi.basisFun R (Fin w))).toAlgHom := by
    refine SymmetricAlgebra.algHom_ext ((Pi.basisFun R (Fin w)).ext fun i => ?_)
    have hX : ∀ k : Fin w, SymmetricAlgebra.equivMvPolynomial (Pi.basisFun R (Fin w))
        (SymmetricAlgebra.ι R (Fin w → R) (Pi.single k 1)) = X k := fun k => by
      rw [← Pi.basisFun_apply R (Fin w) k,
        ← SymmetricAlgebra.equivMvPolynomial_symm_X (Pi.basisFun R (Fin w)) k]
      exact (SymmetricAlgebra.equivMvPolynomial (Pi.basisFun R (Fin w))).apply_symm_apply _
    rw [Pi.basisFun_apply]
    change SymmetricAlgebra.equivMvPolynomial (Pi.basisFun R (Fin w))
        (SymmetricAlgebra.map R (unip R w) (SymmetricAlgebra.ι R (Fin w → R) (Pi.single i 1))) =
      unipMvAlgHom R w (SymmetricAlgebra.equivMvPolynomial (Pi.basisFun R (Fin w))
        (SymmetricAlgebra.ι R (Fin w → R) (Pi.single i 1)))
    rw [SymmetricAlgebra.map_apply_ι, hX, unip, LinearMap.add_apply, Module.End.one_eq_id,
      id_apply, shift_single, map_add, map_add, hX, unipMvAlgHom, MvPolynomial.aeval_X]
    congr 1
    split_ifs <;> simp [hX]
  exact AlgHom.congr_fun h x

/-- Iterated action of `unipMvAlgHom A w` on a generator `X a` over `[CommSemiring A]`. -/
theorem unipMvAlgHom_pow_X {A : Type*} [CommSemiring A] {w : ℕ} (a : Fin w) (k : ℕ) :
    ((unipMvAlgHom A w).toLinearMap ^ k) (X a) =
      ∑ i : Fin w, C (if a.1 ≤ i.1 then (k.choose (i.1 - a.1) : A) else 0) * X i := by
  have hshift : ∀ f : Fin w → A,
      ∑ i : Fin w, C (f i) * (if h : i.1 + 1 < w then X ⟨i.1 + 1, h⟩ else 0) =
      ∑ i : Fin w, C (if h : 0 < i.1 then f ⟨i.1 - 1, by omega⟩ else 0) * X i := fun f => by
    cases w with
    | zero => simp
    | succ w' =>
      rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ]
      simp only [Fin.val_castSucc, Fin.val_succ, Fin.val_last, lt_self_iff_false, ↓reduceDIte,
        mul_zero, add_zero, Fin.val_zero, map_zero, zero_mul, zero_add, add_lt_add_iff_right,
        Fin.is_lt, Nat.succ_pos, Nat.add_sub_cancel]
      rfl
  induction k with
  | zero =>
    rw [pow_zero, Module.End.one_eq_id, id_apply, Finset.sum_eq_single a]
    · simp
    · intro i _ hia
      split_ifs with h
      · rw [Nat.choose_eq_zero_of_lt (by have := Fin.val_ne_of_ne hia; omega)]
        simp
      · simp
    · exact fun h => absurd (Finset.mem_univ _) h
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply, ih, AlgHom.toLinearMap_apply, map_sum]
    simp only [map_mul, unipMvAlgHom, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq,
      MvPolynomial.aeval_X, mul_add]
    rw [Finset.sum_add_distrib, hshift, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← add_mul, ← map_add]
    refine congrArg (· * X i) (congrArg C ?_)
    rcases lt_trichotomy i.1 a.1 with hlt | heq | hgt
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), zero_add]
      exact dite_eq_right_iff.mpr fun _ => ite_eq_right (by dsimp; omega)
    · rw [ite_eq_left (by omega), ite_eq_left (by omega), show i.1 - a.1 = 0 by omega,
        Nat.choose_zero_right, Nat.choose_zero_right,
        dite_eq_right_iff.mpr fun _ => ite_eq_right (by dsimp; omega), add_zero]
    · rw [ite_eq_left (by omega), ite_eq_left (by omega), dite_eq_left (by omega),
        ite_eq_left (by dsimp; omega), show i.1 - a.1 = (i.1 - 1 - a.1) + 1 by omega,
        Nat.choose_succ_succ, Nat.cast_add, add_comm]

/-- Exact forward-difference coefficient formula for `((unipMvAlgHom A w - 1) ^ m) (X a ^ r)`
over an arbitrary `[CommRing A]` and arbitrary exponent `r : ℕ`. -/
theorem coeff_unipMvAlgHom_sub_one_pow_X_pow {A : Type*} [CommRing A] {w r m : ℕ}
    (a : Fin w) (α : Fin w →₀ ℕ) :
    ((((unipMvAlgHom A w).toLinearMap - 1) ^ m) (X a ^ r)).coeff α =
      if α.degree = r then
        (Nat.multinomial Finset.univ α : A) *
          (fwdDiff (1 : ℕ))^[m]
            (fun k => ∏ i : Fin w, (if a.1 ≤ i.1 then (k.choose (i.1 - a.1) : A) else 0) ^ α i) 0
      else 0 := by
  let g : ℕ → A :=
    fun k => ∏ i : Fin w, (if a.1 ≤ i.1 then (k.choose (i.1 - a.1) : A) else 0) ^ α i
  have hpow_alg : ∀ k P, ((unipMvAlgHom A w).toLinearMap ^ k) (P ^ r) =
      (((unipMvAlgHom A w).toLinearMap ^ k) P) ^ r := fun k P => by
    induction k with
    | zero => simp [Module.End.one_eq_id]
    | succ k ih =>
      rw [pow_succ', Module.End.mul_apply, ih, AlgHom.toLinearMap_apply, map_pow]
      rfl
  let L : Module.End A (MvPolynomial (Fin w) A) →+ A :=
    { toFun := fun T => (T (X a ^ r)).coeff α
      map_zero' := by simp
      map_add' := fun _ _ => by simp }
  have hbridge := congrArg L
    (by simpa using sub_one_pow_mul_pow_eq_fwdDiff_iter (unipMvAlgHom A w).toLinearMap m 0)
  rw [AddMonoidHom.map_fwdDiff_iter] at hbridge
  change ((((unipMvAlgHom A w).toLinearMap - 1) ^ m) (X a ^ r)).coeff α = (fwdDiff (1 : ℕ))^[m]
    (fun k => (((unipMvAlgHom A w).toLinearMap ^ k) (X a ^ r)).coeff α) 0 at hbridge
  rw [hbridge, show (fun k => (((unipMvAlgHom A w).toLinearMap ^ k) (X a ^ r)).coeff α) =
      fun k => if α.degree = r then (Nat.multinomial Finset.univ α : A) * g k else 0 from
      funext fun k => by
        rw [hpow_alg, unipMvAlgHom_pow_X, MvPolynomial.coeff_sum_C_mul_X_pow]
        simp [g]]
  split_ifs with hdeg
  · exact congrFun (fwdDiff_iter_const_smul (1 : ℕ) (Nat.multinomial Finset.univ α : A) g m) 0
  · exact congrFun (Function.iterate_fixed (show fwdDiff (1 : ℕ) (0 : ℕ → A) = 0 from
      funext fun _ => sub_self 0) m) 0

/-- Pure-power specialization of `coeff_unipMvAlgHom_sub_one_pow_X_pow` at `Finsupp.single b r`
for any `r ≠ 0` and arbitrary `[CommRing A]`. -/
theorem coeff_unipMvAlgHom_sub_one_pow_X_pow_single {A : Type*} [CommRing A] {w r m : ℕ}
    (hr : r ≠ 0) (a b : Fin w) :
    ((((unipMvAlgHom A w).toLinearMap - 1) ^ m) (X a ^ r)).coeff (Finsupp.single b r) =
      if a.1 ≤ b.1 then (fwdDiff (1 : ℕ))^[m] (fun k => (k.choose (b.1 - a.1) : A) ^ r) 0
      else 0 := by
  have hdeg : (Finsupp.single b r).degree = r := by
    change (Finsupp.single b r).sum (fun _ e => e) = r
    simp
  rw [coeff_unipMvAlgHom_sub_one_pow_X_pow, ite_eq_left hdeg,
    show (⇑(Finsupp.single b r) : Fin w → ℕ) = Pi.single b r from
      funext fun i => by simp [Finsupp.single_apply, Pi.single_apply, eq_comm],
    Nat.multinomial_single, Nat.cast_one, one_mul]
  have hprod : (fun k : ℕ => ∏ i : Fin w,
      (if a.1 ≤ i.1 then (k.choose (i.1 - a.1) : A) else 0) ^ Pi.single b r i) =
      fun k : ℕ => (if a.1 ≤ b.1 then (k.choose (b.1 - a.1) : A) else 0) ^ r := funext fun k => by
    rw [Finset.prod_eq_single b (fun i _ hib => by simp [Pi.single_eq_of_ne hib])
      (fun h => absurd (Finset.mem_univ _) h), Pi.single_eq_same]
  rw [hprod]
  split_ifs with hab
  · rfl
  · simp only [zero_pow hr]
    exact congrFun (Function.iterate_fixed (show fwdDiff (1 : ℕ) (0 : ℕ → A) = 0 from
      funext fun _ => sub_self 0) m) 0

/-- Any polynomial supported on pure `n`-th powers `X r ^ n` (`r ∈ s`, `n ≠ 0`) equals the linear
combination of those pure powers over arbitrary `[CommSemiring R]`. -/
theorem mvPolynomial_eq_sum_X_pow_of_support {ι R : Type*} [CommSemiring R]
    {s : Finset ι} {n : ℕ} (hn : n ≠ 0) {H : MvPolynomial ι R}
    (hsupp : ∀ α : ι →₀ ℕ, (∀ r ∈ s, α ≠ Finsupp.single r n) → H.coeff α = 0) :
    H = ∑ r ∈ s, H.coeff (Finsupp.single r n) • X r ^ n := by
  classical
  ext α
  rw [MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_smul, MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial,
    smul_eq_mul, mul_ite, mul_one, mul_zero]
  by_cases hα : ∃ r ∈ s, α = Finsupp.single r n
  · rcases hα with ⟨r, hrs, rfl⟩
    rw [Finset.sum_eq_single r (fun i _ hir => ite_eq_right fun heq => hir <| by
        have h1 := congrArg (fun f : ι →₀ ℕ => f i) heq
        simp only [Finsupp.single_eq_same, Finsupp.single_apply] at h1
        split_ifs at h1 with hri
        · exact hri.symm
        · exact absurd h1 hn)
      (fun h => absurd hrs h), ite_eq_left rfl]
  · push Not at hα
    rw [hsupp α hα, Finset.sum_eq_zero]
    exact fun r hr => ite_eq_right (hα r hr).symm

/-- Prime-power nilpotency of `SymmetricAlgebra.mapDeg R (JordanBlock.unip R w) k - 1` for all
`N`, `k`, and `w ≤ p ^ N` over `[CommRing R]`. -/
theorem symmetricAlgebra_mapDeg_unip_sub_one_pow_prime_pow {R : Type*} [CommRing R] {p N w k : ℕ}
    (hp : p.Prime) (hp0 : (p : R) = 0) (hw₂ : w ≤ p ^ N) :
    (SymmetricAlgebra.mapDeg R (unip R w) k - 1) ^ (p ^ N) = 0 := by
  have hpow : ∀ m, SymmetricAlgebra.mapDeg R (unip R w) k ^ m =
      SymmetricAlgebra.mapDeg R (unip R w ^ m) k := fun m => by
    induction m with
    | zero => simp [Module.End.one_eq_id]
    | succ m ih =>
      rw [pow_succ, pow_succ, ih, Module.End.mul_eq_comp, Module.End.mul_eq_comp,
        ← SymmetricAlgebra.mapDeg_comp]
  have hunip : unip R w ^ (p ^ N) = 1 := sub_eq_zero.mp <|
    (unip_pow_sub_one_of_choose_eq_zero R (Nat.one_le_pow N p hp.pos)
      (choose_prime_pow_eq_zero_of_natCast_eq_zero hp hp0 N)).trans
      (shift_pow_eq_zero_of_le R hw₂)
  exact sub_one_pow_eq_zero_of_pow_eq_one _ (Nat.one_le_pow N p hp.pos)
    (fun r hr0 hr => natCast_end_eq_zero_of_natCast_eq_zero
      (choose_prime_pow_eq_zero_of_natCast_eq_zero hp hp0 N r hr0 hr))
    (by
      rw [hpow, hunip, Module.End.one_eq_id, SymmetricAlgebra.mapDeg_id]
      rfl)

end JordanBlock
