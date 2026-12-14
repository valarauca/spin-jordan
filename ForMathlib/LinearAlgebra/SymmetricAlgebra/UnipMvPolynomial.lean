/-
Copyright (c) 2026 Spin-Jordan Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ForMathlib.LinearAlgebra.End.BottomLayer
import ForMathlib.LinearAlgebra.End.JordanBlock
import ForMathlib.LinearAlgebra.SymmetricAlgebra.Comul
import ForMathlib.RingTheory.ForwardDiffBinomial
import Mathlib.LinearAlgebra.SymmetricAlgebra.Basis
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import TauCeti.LinearAlgebra.SymmetricAlgebra.BasisComparison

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

section SymTwoBottomLayer

open scoped DirectSum

private noncomputable def finTwoExp (a : ℕ) (j : Fin (a + 1)) : Fin 2 →₀ ℕ :=
  Finsupp.single 0 j.1 + Finsupp.single 1 (a - j.1)

private theorem finTwoExp_degree (a : ℕ) (j : Fin (a + 1)) : (finTwoExp a j).degree = a := by
  change (Finsupp.single (0 : Fin 2) j.1 + Finsupp.single (1 : Fin 2) (a - j.1)).sum
    (fun _ e => e) = a
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl,
    Finsupp.sum_single_index rfl]
  omega

private theorem finTwoExp_injective (a : ℕ) : Function.Injective (finTwoExp a) := fun j k h =>
  Fin.ext <| by
    have h0 := congrArg (fun f : Fin 2 →₀ ℕ => f 0) h
    simpa [finTwoExp] using h0

private noncomputable def symDegTwoEquivDirectSum (R : Type*) [CommSemiring R] (a : ℕ) :
    ↥(TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin 2 → R) a) ≃ₗ[R]
      ⨁ _ : Fin (a + 1), R := by
  let b := Pi.basisFun R (Fin 2)
  let eMv := SymmetricAlgebra.equivMvPolynomial b
  let mon : Fin (a + 1) → ↥(TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin 2 → R) a) :=
    fun j => ⟨eMv.symm (MvPolynomial.monomial (finTwoExp a j) 1),
      (SymmetricAlgebra.equivMvPolynomial_isHomogeneous_iff R (Fin 2 → R) b a _).mp <| by
        rw [AlgEquiv.apply_symm_apply]
        exact MvPolynomial.isHomogeneous_monomial (1 : R) (finTwoExp_degree a j)⟩
  let toF : ↥(TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin 2 → R) a) →ₗ[R]
      ⨁ _ : Fin (a + 1), R :=
    (DirectSum.linearEquivFunOnFintype R (Fin (a + 1)) (fun _ => R)).symm.toLinearMap ∘ₗ
      LinearMap.pi fun j => (MvPolynomial.lcoeff R (finTwoExp a j)) ∘ₗ eMv.toLinearMap ∘ₗ
        (TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin 2 → R) a).subtype
  let invF : (⨁ _ : Fin (a + 1), R) →ₗ[R]
      ↥(TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin 2 → R) a) :=
    DirectSum.toModule R (Fin (a + 1)) _ fun j => LinearMap.toSpanSingleton R _ (mon j)
  refine LinearEquiv.ofLinearMap toF invF (DirectSum.linearMap_ext R fun j =>
    LinearMap.ext_ring <| (DirectSum.linearEquivFunOnFintype R (Fin (a + 1))
      (fun _ => R)).injective <| funext fun k => ?_) (LinearMap.ext fun x => Subtype.ext <|
    eMv.injective <| MvPolynomial.ext _ _ fun α => ?_)
  · simp only [LinearMap.comp_apply, LinearMap.id_apply, toF, invF, DirectSum.toModule_lof,
      LinearMap.toSpanSingleton_apply, one_smul, LinearEquiv.coe_toLinearMap,
      LinearEquiv.apply_symm_apply, LinearMap.pi_apply, MvPolynomial.lcoeff_apply,
      AlgEquiv.toLinearMap_apply, Submodule.coe_subtype, mon, AlgEquiv.apply_symm_apply,
      MvPolynomial.coeff_monomial, DirectSum.linearEquivFunOnFintype_lof, Pi.single_apply]
    by_cases hjk : j = k
    · subst hjk; simp
    · simp only [Ne.symm hjk, ↓reduceIte]
      exact ite_eq_right fun h => hjk (finTwoExp_injective a h)
  · simp only [LinearMap.comp_apply, LinearMap.id_apply]
    have hsum : ∀ v : ⨁ _ : Fin (a + 1), R,
        invF v = ∑ j : Fin (a + 1), DirectSum.component R (Fin (a + 1)) (fun _ => R) j v • mon j :=
      fun v => by
        conv_lhs => rw [← DirectSum.sum_univ_of v]
        rw [map_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← DirectSum.lof_eq_of R]
        simp only [invF, DirectSum.toModule_lof, LinearMap.toSpanSingleton_apply]
        rfl
    rw [hsum, Submodule.coe_sum, map_sum, MvPolynomial.coeff_sum]
    simp only [SetLike.val_smul, map_smul, mon, AlgEquiv.apply_symm_apply, MvPolynomial.coeff_smul,
      MvPolynomial.coeff_monomial, smul_eq_mul, mul_ite, mul_one, mul_zero]
    have hcomp : ∀ j : Fin (a + 1), DirectSum.component R (Fin (a + 1)) (fun _ => R) j (toF x) =
        (eMv x.1).coeff (finTwoExp a j) := fun j => by
      change (DirectSum.linearEquivFunOnFintype R (Fin (a + 1)) (fun _ => R) (toF x)) j = _
      simp only [toF, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
        LinearEquiv.apply_symm_apply, LinearMap.pi_apply, MvPolynomial.lcoeff_apply,
        AlgEquiv.toLinearMap_apply, Submodule.coe_subtype]
    simp only [hcomp]
    by_cases hdeg : α.degree = a
    · have hα0 : α 0 + α 1 = a := by
        rw [← Fin.sum_univ_two, ← Finsupp.sum_fintype α (fun _ e => e) (fun _ => rfl)]
        exact hdeg
      let j₀ : Fin (a + 1) := ⟨α 0, by omega⟩
      have hj₀ : finTwoExp a j₀ = α := Finsupp.ext fun i => by
        fin_cases i <;> simp [finTwoExp, j₀]
        omega
      rw [Finset.sum_eq_single j₀ (fun j _ hne => ite_eq_right fun heq =>
            hne (finTwoExp_injective a (heq.trans hj₀.symm)))
          (fun h => absurd (Finset.mem_univ _) h), ite_eq_left hj₀, hj₀]
    · rw [Finset.sum_eq_zero fun j _ => ite_eq_right fun heq =>
          hdeg (by rw [← heq]; exact finTwoExp_degree a j)]
      by_contra hne
      have hw := (SymmetricAlgebra.equivMvPolynomial_isHomogeneous_iff R (Fin 2 → R) b a x.1).mpr
        x.2 (Ne.symm hne)
      rw [Finsupp.weight_apply, Finsupp.sum] at hw
      simp only [Pi.one_apply, smul_eq_mul, mul_one] at hw
      exact hdeg hw

private theorem symDegTwo_lowering_data (R : Type*) [CommRing R] {a : ℕ}
    (hu : IsUnit ((a.factorial : ℕ) : R)) :
    let e := symDegTwoEquivDirectSum R a
    let N := SymmetricAlgebra.mapDeg R (unip R 2) a - 1
    GradedLowering.StrictlyLowersGrade e N ∧
      ∀ j : Fin a, Function.Bijective
        (GradedLowering.proj e j.castSucc ∘ₗ N ∘ₗ GradedLowering.incl e j.succ) := by
  intro e N
  let b := Pi.basisFun R (Fin 2)
  let eMv := SymmetricAlgebra.equivMvPolynomial b
  have hcoord : ∀ k j : Fin (a + 1),
      GradedLowering.proj e j (N (GradedLowering.incl e k 1)) =
        if j.1 < k.1 then (k.1.choose j.1 : R) else 0 := fun k j => by
    have hproj : ∀ y, GradedLowering.proj e j y = (eMv y.1).coeff (finTwoExp a j) := fun y => by
      change (DirectSum.linearEquivFunOnFintype R (Fin (a + 1)) (fun _ => R)
        ((DirectSum.linearEquivFunOnFintype R (Fin (a + 1)) (fun _ => R)).symm
          (fun i => (eMv y.1).coeff (finTwoExp a i)))) j = _
      rw [LinearEquiv.apply_symm_apply]
    have hincl : eMv (GradedLowering.incl e k 1).1 = X 0 ^ k.1 * X 1 ^ (a - k.1) := by
      change eMv ((DirectSum.toModule R (Fin (a + 1))
        ↥(TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin 2 → R) a) _
        (DirectSum.lof R (Fin (a + 1)) (fun _ => R) k 1)).1) = _
      rw [DirectSum.toModule_lof]
      simp only [LinearMap.toSpanSingleton_apply, one_smul]
      change eMv (eMv.symm (MvPolynomial.monomial (finTwoExp a k) 1)) = _
      rw [AlgEquiv.apply_symm_apply, finTwoExp, MvPolynomial.X_pow_eq_monomial,
        MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, one_mul]
    rw [hproj]
    have hmap : eMv (N (GradedLowering.incl e k 1)).1 =
        (X 0 + X 1) ^ k.1 * X 1 ^ (a - k.1) - X 0 ^ k.1 * X 1 ^ (a - k.1) := by
      change eMv (SymmetricAlgebra.map R (unip R 2) (GradedLowering.incl e k 1).1 -
        (GradedLowering.incl e k 1).1) = _
      rw [map_sub, equivMvPolynomial_map_unip, hincl, map_mul, map_pow, map_pow]
      simp [unipMvAlgHom]
    rw [hmap, add_pow, Finset.sum_mul, Finset.sum_range_succ, Nat.choose_self, Nat.sub_self,
      pow_zero, mul_one, Nat.cast_one, mul_one, add_sub_cancel_right, MvPolynomial.coeff_sum]
    have hcongr : ∑ t ∈ Finset.range k.1,
          (X 0 ^ t * X 1 ^ (k.1 - t) * (k.1.choose t : MvPolynomial (Fin 2) R) *
            X 1 ^ (a - k.1)).coeff (finTwoExp a j) =
        ∑ t ∈ Finset.range k.1, if j.1 = t then (k.1.choose t : R) else 0 := by
      refine Finset.sum_congr rfl fun t ht => ?_
      have htk : t < k.1 := Finset.mem_range.mp ht
      rw [mul_right_comm _ _ (X 1 ^ (a - k.1)), mul_assoc (X 0 ^ t), ← pow_add,
        show k.1 - t + (a - k.1) = a - t by omega,
        mul_comm _ (k.1.choose t : MvPolynomial (Fin 2) R), ← map_natCast C,
        MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
        MvPolynomial.monomial_mul_monomial, one_mul, MvPolynomial.C_mul_monomial, mul_one,
        MvPolynomial.coeff_monomial]
      change (if finTwoExp a ⟨t, by omega⟩ = finTwoExp a j then (k.1.choose t : R) else 0) = _
      by_cases hjt : j.1 = t
      · rw [ite_eq_left (by congr 1; exact Fin.ext hjt.symm), ite_eq_left hjt]
      · rw [ite_eq_right (fun h => hjt (congrArg Fin.val (finTwoExp_injective a h)).symm),
          ite_eq_right hjt]
    rw [hcongr]
    by_cases hjk : j.1 < k.1
    · rw [Finset.sum_eq_single j.1 (fun _ _ hne => ite_eq_right (Ne.symm hne))
        (fun h => absurd (Finset.mem_range.mpr hjk) h), ite_eq_left rfl, ite_eq_left hjk]
    · rw [Finset.sum_eq_zero (fun t ht => ite_eq_right fun heq => by
          have := Finset.mem_range.mp ht; omega),
        ite_eq_right hjk]
  refine ⟨fun k j hkj => LinearMap.ext_ring ?_, fun j => ?_⟩
  · simpa [LinearMap.comp_apply, show ¬ j.1 < k.1 by omega] using hcoord k j
  · have hlin : GradedLowering.proj e j.castSucc ∘ₗ N ∘ₗ GradedLowering.incl e j.succ =
        ((j.1 + 1 : ℕ) : R) • LinearMap.id := LinearMap.ext_ring <| by
      simpa [LinearMap.comp_apply, Nat.choose_succ_self_right] using hcoord j.succ j.castSucc
    have hdvd : ((j.1 + 1 : ℕ) : R) ∣ ((a.factorial : ℕ) : R) :=
      Nat.cast_dvd_cast (Nat.dvd_factorial (Nat.succ_pos j.1) j.2)
    obtain ⟨u, hu'⟩ := isUnit_of_dvd_unit hdvd hu
    rw [hlin, ← hu']
    exact (MulAction.toPerm u).bijective

/-- Ring-level `BottomLayer` identification for `Sym^a(J_2)`: over any `[CommRing R]` in which
`a!` is a unit, `BottomLayer (SymmetricAlgebra.mapDeg R (JordanBlock.unip R 2) a - 1) a ≃ₗ[R] R`. -/
noncomputable def bottomLayer_symmetricAlgebra_unip_two_equiv {R : Type*} [CommRing R] {a : ℕ}
    (hu : IsUnit ((a.factorial : ℕ) : R)) :
    BottomLayer (SymmetricAlgebra.mapDeg R (unip R 2) a - 1) a ≃ₗ[R] R :=
  (symDegTwo_lowering_data R hu).1.bottomLayerEquivZero (symDegTwoEquivDirectSum R a)
    (symDegTwo_lowering_data R hu).2

/-- Ring-level `BottomLayer` vanishing for `Sym^a(J_2)`: over any `[CommRing R]` in which `a!` is
a unit, `BottomLayer (SymmetricAlgebra.mapDeg R (JordanBlock.unip R 2) a - 1) k` is `Subsingleton`
for every `k ≠ a`. -/
theorem subsingleton_bottomLayer_symmetricAlgebra_unip_two_of_ne {R : Type*} [CommRing R]
    {a k : ℕ} (hu : IsUnit ((a.factorial : ℕ) : R)) (hk : k ≠ a) :
    Subsingleton (BottomLayer (SymmetricAlgebra.mapDeg R (unip R 2) a - 1) k) :=
  (symDegTwo_lowering_data R hu).1.subsingleton_bottomLayer_of_ne (symDegTwoEquivDirectSum R a)
    (symDegTwo_lowering_data R hu).2 hk

end SymTwoBottomLayer

end JordanBlock
