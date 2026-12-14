/-
Copyright (c) 2026 Spin-Jordan Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ForMathlib.RingTheory.MvPolynomial.OrderSubst
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Nilpotent.Basic

/-!
# Truncated Multivariate Polynomial Algebra, Alternant Subspace, and Unit Substitutions

Ring-level (`[CommRing R]`, arbitrary `[Fintype σ]`) theory of `TruncMvPoly R σ d :=
MvPolynomial σ R ⧸ ⟨X_i ^ d⟩` and its `S_σ`-alternant subspace `AltSubspace R σ d`:
* `MvPolynomial.mem_ideal_span_X_pow_iff`: monomial characterization of `⟨X_i ^ d⟩` over any
  `[CommRing R]` and arbitrary index type `σ`.
* `MvPolynomial.truncMvPolyEquiv`, `MvPolynomial.HasOrderGe.truncMk_eq_zero`,
  `MvPolynomial.truncMk_pow_eq_zero_of_coeff_zero`, and
  `MvPolynomial.isUnit_truncMk_of_isUnit_coeff_zero` (uniform for all `d : ℕ`; for `d = 0` and
  `Nonempty σ`, `X i ^ 0 = 1` lies in the ideal so `TruncMvPoly R σ 0` is `Subsingleton`).
* `MvPolynomial.permAction`, `MvPolynomial.IsPermInvariant`, `MvPolynomial.altMap`,
  `MvPolynomial.AltSubspace`, char-free `MvPolynomial.altMap_eq_zero_of_swap_fix`,
  `MvPolynomial.mulOpAlt`, `MvPolynomial.mulOpAltSymAlgHom`, and
  `MvPolynomial.altSubspaceEquivOfAlgEquiv`.
* `MvPolynomial.truncAlgEquivOfUnitSubst`: unit-substitution `R`-algebra automorphism
  `X i ↦ X i * u i` requiring only `∀ i, IsUnit ((u i).coeff 0)` (no `IsPermEquivSubst`
  hypothesis; bijectivity over arbitrary `[CommRing R]` via downward-order surjectivity plus
  `OrzechProperty.injective_of_surjective_endomorphism`), with separate equivariance lemma
  `truncAlgEquivOfUnitSubst_permAction` and bundled record `UnitEquivSubst`.
-/

namespace MvPolynomial

section IdealAndQuotient

variable {σ R : Type*} [CommRing R]

/-- A polynomial lies in `⟨X_i^d⟩` iff every monomial with all exponents `< d` has coeff `0`. -/
theorem mem_ideal_span_X_pow_iff {d : ℕ} (f : MvPolynomial σ R) :
    f ∈ Ideal.span (Set.range fun i : σ => (X i : MvPolynomial σ R) ^ d) ↔
      ∀ m : σ →₀ ℕ, (∀ i, m i < d) → f.coeff m = 0 := by
  classical
  constructor
  · refine Submodule.span_induction
      (p := fun (g : MvPolynomial σ R) _ => ∀ m : σ →₀ ℕ, (∀ i, m i < d) → g.coeff m = 0)
      ?_ (fun _ _ => by simp) (fun _ _ _ _ ha hb m hm => by simp [ha m hm, hb m hm])
      (fun p q _ hq m hm => by
        rw [smul_eq_mul, coeff_mul]
        exact Finset.sum_eq_zero fun x hx => by
          rw [hq x.2 fun i => lt_of_le_of_lt (by simp [← Finset.mem_antidiagonal.mp hx]) (hm i),
            mul_zero])
    rintro _ ⟨i, rfl⟩ m hm
    simp only [X_pow_eq_monomial, coeff_monomial]
    exact ite_eq_right_iff.mpr fun he =>
      absurd (he ▸ Finsupp.single_eq_same : m i = d) (Nat.ne_of_lt (hm i))
  · intro h
    rw [f.as_sum]
    refine sum_mem fun m hm => ?_
    obtain ⟨i, hi⟩ : ∃ i, d ≤ m i := not_forall_not.mp fun hall =>
      mem_support_iff.mp hm (h m fun i => Nat.lt_of_not_ge (hall i))
    rw [show monomial m (f.coeff m) = X i ^ d * monomial (m - Finsupp.single i d) (f.coeff m) by
      rw [X_pow_eq_monomial, monomial_mul_monomial, one_mul,
        add_tsub_cancel_of_le (Finsupp.single_le_iff.mpr hi)]]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨i, rfl⟩)

variable (R : Type*) [CommRing R] (σ : Type*)

/-- The truncation ideal `⟨X_i ^ d : i ∈ σ⟩` in `MvPolynomial σ R`. -/
noncomputable def truncPowIdeal (d : ℕ) : Ideal (MvPolynomial σ R) :=
  Ideal.span (Set.range fun i : σ => (X i : MvPolynomial σ R) ^ d)

/-- The truncated multivariate polynomial algebra `MvPolynomial σ R ⧸ ⟨X_i ^ d⟩`. -/
abbrev TruncMvPoly (d : ℕ) := MvPolynomial σ R ⧸ truncPowIdeal R σ d

/-- Canonical `R`-algebra quotient map `MvPolynomial σ R →ₐ[R] TruncMvPoly R σ d`. -/
noncomputable def truncMk (d : ℕ) : MvPolynomial σ R →ₐ[R] TruncMvPoly R σ d :=
  Ideal.Quotient.mkₐ R (truncPowIdeal R σ d)

variable {R σ}

theorem truncMk_eq_zero_iff {d : ℕ} (f : MvPolynomial σ R) :
    truncMk R σ d f = 0 ↔ ∀ m : σ →₀ ℕ, (∀ i, m i < d) → f.coeff m = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.trans (mem_ideal_span_X_pow_iff f)

section Lift

variable {A : Type*} [CommSemiring A] [Algebra R A] {d : ℕ} (φ : MvPolynomial σ R →ₐ[R] A)

/-- Universal property of `TruncMvPoly R σ d`: lift an `R`-algebra map killing every `X i ^ d`. -/
noncomputable def liftTruncAlgHom (hφ : ∀ i : σ, φ ((X i) ^ d) = 0) :
    TruncMvPoly R σ d →ₐ[R] A :=
  Ideal.Quotient.liftₐ (truncPowIdeal R σ d) φ fun f hf =>
    Submodule.span_induction (p := fun g _ => φ g = 0)
      (fun g hg => by rcases hg with ⟨i, rfl⟩; exact hφ i) (map_zero φ)
      (fun _ _ _ _ ha hb => by rw [map_add, ha, hb, add_zero])
      (fun p q _ hq => by rw [smul_eq_mul, map_mul, hq, mul_zero]) hf

@[simp]
theorem liftTruncAlgHom_truncMk (hφ : ∀ i : σ, φ ((X i) ^ d) = 0) (f : MvPolynomial σ R) :
    liftTruncAlgHom φ hφ (truncMk R σ d f) = φ f :=
  rfl

end Lift

/-- Any polynomial of order `≥ card σ * (d - 1) + 1` vanishes in `TruncMvPoly R σ d`.
Holds uniformly for all `d : ℕ` (for `d = 0` and `Nonempty σ`, `TruncMvPoly R σ 0` is
`Subsingleton`). -/
theorem HasOrderGe.truncMk_eq_zero [Fintype σ] {d : ℕ} {f : MvPolynomial σ R}
    (hf : HasOrderGe (Fintype.card σ * (d - 1) + 1) f) : truncMk R σ d f = 0 := by
  rw [truncMk_eq_zero_iff]
  intro m hm
  by_contra hne
  have hle : m.degree ≤ Fintype.card σ * (d - 1) := calc
    m.degree = ∑ i ∈ m.support, m i := rfl
    _ ≤ ∑ _i ∈ Finset.univ, (d - 1) :=
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun _ _ _ => Nat.zero_le _)).trans
        (Finset.sum_le_sum fun i _ => Nat.le_sub_one_of_lt (hm i))
    _ = Fintype.card σ * (d - 1) := by simp
  have hge := hf m (mem_support_iff.mpr hne)
  omega

/-- Coordinate equivalence `TruncMvPoly R σ d ≃ₗ[R] ((σ → Fin d) → R)` over arbitrary `[CommRing R]`
and `[Fintype σ]` (uniform at `d = 0`, where both sides are `Subsingleton` when `Nonempty σ` and
isomorphic to `R` when `IsEmpty σ`). -/
noncomputable def truncMvPolyEquiv (R : Type*) [CommRing R] (σ : Type*) [Fintype σ]
    [DecidableEq σ] (d : ℕ) : TruncMvPoly R σ d ≃ₗ[R] ((σ → Fin d) → R) :=
  let toF : (σ → Fin d) → (σ →₀ ℕ) := fun e => Finsupp.equivFunOnFinite.symm fun i => (e i).1
  let evalLin : MvPolynomial σ R →ₗ[R] ((σ → Fin d) → R) :=
    { toFun := fun f e => f.coeff (toF e)
      map_add' := fun f g => funext fun e => map_add (lcoeff R (toF e)) f g
      map_smul' := fun _ _ => funext fun _ => coeff_smul _ _ _ }
  let fwd : TruncMvPoly R σ d →ₗ[R] ((σ → Fin d) → R) :=
    Submodule.liftQ ((truncPowIdeal R σ d).restrictScalars R) evalLin fun f hf =>
      LinearMap.mem_ker.mpr <| funext fun e =>
        (mem_ideal_span_X_pow_iff f).mp hf (toF e) fun i => (e i).2
  let bwd : ((σ → Fin d) → R) →ₗ[R] TruncMvPoly R σ d :=
    { toFun := fun v => ∑ e : σ → Fin d, v e • truncMk R σ d (monomial (toF e) 1)
      map_add' := fun _ _ => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun _ _ => by simp [Finset.smul_sum, smul_smul] }
  have hinj : Function.Injective toF := fun _ _ h =>
    funext fun i => Fin.ext (by simpa [toF] using DFunLike.congr_fun h i)
  LinearEquiv.ofLinearMap fwd bwd
    (LinearMap.ext fun v => funext fun e => by
      change fwd (∑ e' : σ → Fin d, v e' • truncMk R σ d (monomial (toF e') 1)) e = v e
      rw [map_sum, Finset.sum_apply, Finset.sum_eq_single e]
      · rw [map_smul, Pi.smul_apply, smul_eq_mul]
        change v e * (monomial (toF e) (1 : R)).coeff (toF e) = v e
        simp
      · intro e' _ hne
        rw [map_smul, Pi.smul_apply, smul_eq_mul]
        change v e' * (monomial (toF e') (1 : R)).coeff (toF e) = 0
        rw [coeff_monomial, ite_eq_right (fun h => hne (hinj h)), mul_zero]
      · exact fun h => absurd (Finset.mem_univ e) h)
    (LinearMap.ext fun x => by
      obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
      have hsub : truncMk R σ d (f - ∑ e : σ → Fin d, monomial (toF e) (f.coeff (toF e))) = 0 := by
        rw [truncMk_eq_zero_iff]
        intro m hm
        let e₀ : σ → Fin d := fun i => ⟨m i, hm i⟩
        have hm_eq : toF e₀ = m := Finsupp.ext fun _ => rfl
        rw [show (f - ∑ e : σ → Fin d, monomial (toF e) (f.coeff (toF e))).coeff m =
            f.coeff m - (∑ e : σ → Fin d, monomial (toF e) (f.coeff (toF e))).coeff m
            from map_sub (lcoeff R m) _ _, coeff_sum, Finset.sum_eq_single e₀]
        · rw [hm_eq, coeff_monomial, ite_eq_left rfl, sub_self]
        · intro e _ hne
          rw [coeff_monomial, ite_eq_right fun h => hne (hinj (h.trans hm_eq.symm))]
        · exact fun h => absurd (Finset.mem_univ e₀) h
      rw [map_sub, map_sum, sub_eq_zero] at hsub
      change ∑ e : σ → Fin d, f.coeff (toF e) • truncMk R σ d (monomial (toF e) 1) = truncMk R σ d f
      rw [hsub]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [← map_smul, smul_monomial, smul_eq_mul, mul_one])

/-- Monomial coefficient of `x : TruncMvPoly R σ d` at exponent tuple `e : σ → Fin d`. -/
noncomputable def truncCoeff [Fintype σ] [DecidableEq σ] {d : ℕ}
    (x : TruncMvPoly R σ d) (e : σ → Fin d) : R :=
  truncMvPolyEquiv R σ d x e

@[simp]
theorem truncCoeff_truncMk [Fintype σ] [DecidableEq σ] {d : ℕ}
    (f : MvPolynomial σ R) (e : σ → Fin d) :
    truncCoeff (truncMk R σ d f) e = f.coeff (Finsupp.equivFunOnFinite.symm fun i => (e i).1) :=
  rfl

theorem truncMk_eq_sum_truncCoeff [Fintype σ] [DecidableEq σ] {d : ℕ} (x : TruncMvPoly R σ d) :
    x = ∑ e : σ → Fin d, truncCoeff x e •
      truncMk R σ d (∏ i : σ, (X i : MvPolynomial σ R) ^ (e i).1) := by
  have h := ((truncMvPolyEquiv R σ d).symm_apply_apply x).symm
  change x = ∑ e : σ → Fin d, truncCoeff x e •
    truncMk R σ d (monomial (Finsupp.equivFunOnFinite.symm fun i => (e i).1) 1) at h
  simpa only [prod_univ_X_pow_eq_monomial] using h

theorem truncCoeff_prod_X_pow [Fintype σ] [DecidableEq σ] {d : ℕ} (e e' : σ → Fin d) :
    truncCoeff (truncMk R σ d (∏ i : σ, (X i : MvPolynomial σ R) ^ (e i).1)) e' =
      if e = e' then 1 else 0 := by
  rw [prod_univ_X_pow_eq_monomial, truncCoeff_truncMk, coeff_monomial]
  have hiff : (Finsupp.equivFunOnFinite.symm fun i => (e i).1) =
      (Finsupp.equivFunOnFinite.symm fun i => (e' i).1) ↔ e = e' :=
    ⟨fun h => funext fun i => Fin.ext (by simpa using DFunLike.congr_fun h i),
     fun h => by subst h; rfl⟩
  simp [hiff]

theorem truncMk_pow_eq_zero_of_coeff_zero [Fintype σ] {d : ℕ} {f : MvPolynomial σ R}
    (hf0 : f.coeff 0 = 0) :
    (truncMk R σ d f) ^ (Fintype.card σ * (d - 1) + 1) = 0 := by
  rw [← map_pow]
  have h := (HasOrderGe.one_of_coeff_zero hf0).pow (Fintype.card σ * (d - 1) + 1)
  rw [mul_one] at h
  exact h.truncMk_eq_zero

theorem isUnit_truncMk_of_isUnit_coeff_zero [Finite σ] {d : ℕ} {f : MvPolynomial σ R}
    (hf0 : IsUnit (f.coeff 0)) : IsUnit (truncMk R σ d f) := by
  classical
  have := Fintype.ofFinite σ
  let u := hf0.unit
  let g : MvPolynomial σ R := 1 - C ((u⁻¹ : Rˣ) : R) * f
  have hg0 : g.coeff 0 = 0 := by
    rw [show g.coeff 0 = (1 : MvPolynomial σ R).coeff 0 - (C ((u⁻¹ : Rˣ) : R) * f).coeff 0 from
      map_sub (lcoeff R 0) _ _, coeff_one, ite_eq_left rfl, coeff_C_mul]
    exact sub_eq_zero.mpr (Units.inv_mul u).symm
  have hf_eq : truncMk R σ d f = algebraMap R (TruncMvPoly R σ d) u * (1 - truncMk R σ d g) := by
    have : f = C (u : R) * (1 - g) := by
      simp only [g, sub_sub_cancel, ← mul_assoc, ← map_mul, Units.mul_inv, map_one, one_mul]
    conv_lhs => rw [this]
    rw [map_mul, map_sub, map_one, ← algebraMap_eq, AlgHom.commutes]
  rw [hf_eq]
  exact (u.map (algebraMap R (TruncMvPoly R σ d)).toMonoidHom).isUnit.mul
    (IsNilpotent.isUnit_one_sub ⟨_, truncMk_pow_eq_zero_of_coeff_zero hg0⟩)

end IdealAndQuotient

section PermAction

variable (R : Type*) [CommRing R] {σ : Type*} (d : ℕ)

/-- Permutation `R`-algebra automorphism of `TruncMvPoly R σ d` induced by `rename τ`. -/
noncomputable def permAction (τ : Equiv.Perm σ) : TruncMvPoly R σ d ≃ₐ[R] TruncMvPoly R σ d :=
  let toHom (ρ : Equiv.Perm σ) : TruncMvPoly R σ d →ₐ[R] TruncMvPoly R σ d :=
    liftTruncAlgHom ((truncMk R σ d).comp (rename ρ)) fun i => by
      simp only [AlgHom.comp_apply, map_pow, rename_X]
      exact (truncMk_eq_zero_iff _).mpr
        ((mem_ideal_span_X_pow_iff _).mp (Ideal.subset_span ⟨ρ i, rfl⟩))
  have hcomp : ∀ ρ₁ ρ₂ : Equiv.Perm σ, (∀ x, ρ₁ (ρ₂ x) = x) →
      (toHom ρ₁).comp (toHom ρ₂) = AlgHom.id R _ := fun ρ₁ ρ₂ h => AlgHom.ext fun x => by
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
    change truncMk R σ d (rename ρ₁ (rename ρ₂ f)) = truncMk R σ d f
    rw [rename_rename, show (ρ₁ : σ → σ) ∘ ρ₂ = id from funext h, rename_id, AlgHom.id_apply]
  AlgEquiv.ofAlgHom (toHom τ) (toHom τ⁻¹) (hcomp τ τ⁻¹ τ.apply_symm_apply)
    (hcomp τ⁻¹ τ τ.symm_apply_apply)

@[simp]
theorem permAction_truncMk (τ : Equiv.Perm σ) (f : MvPolynomial σ R) :
    permAction R d τ (truncMk R σ d f) = truncMk R σ d (rename τ f) :=
  rfl

theorem permAction_mul (τ₁ τ₂ : Equiv.Perm σ) (x : TruncMvPoly R σ d) :
    permAction R d (τ₁ * τ₂) x = permAction R d τ₁ (permAction R d τ₂ x) := by
  obtain ⟨f, hf⟩ := Ideal.Quotient.mk_surjective x
  rw [show x = truncMk R σ d f from hf.symm]
  simp [permAction_truncMk, rename_rename, Equiv.Perm.coe_mul]

/-- An element of `TruncMvPoly R σ d` is permutation-invariant if fixed by every `permAction`. -/
def IsPermInvariant {R σ : Type*} [CommRing R] {d : ℕ} (x : TruncMvPoly R σ d) : Prop :=
  ∀ τ : Equiv.Perm σ, permAction R d τ x = x

theorem IsPermInvariant.of_isSymmetric {R σ : Type*} [CommRing R] {d : ℕ}
    {f : MvPolynomial σ R} (hf : f.IsSymmetric) : IsPermInvariant (truncMk R σ d f) := fun τ => by
  rw [permAction_truncMk, hf τ]

end PermAction

section FiniteAlternant

variable (R : Type*) [CommRing R] (σ : Type*) [Fintype σ] [DecidableEq σ] (d : ℕ)

/-- The `S_σ`-alternation operator `∑ τ, sign(τ) • permAction τ` on `TruncMvPoly R σ d`. -/
noncomputable def altMap : Module.End R (TruncMvPoly R σ d) :=
  ∑ τ : Equiv.Perm σ, ((Equiv.Perm.sign τ : ℤ) : R) • (permAction R d τ).toLinearMap

/-- The alternant submodule `range (altMap R σ d)` inside `TruncMvPoly R σ d`. -/
noncomputable def AltSubspace : Submodule R (TruncMvPoly R σ d) :=
  LinearMap.range (altMap R σ d)

variable {R σ d}

theorem altMap_apply (x : TruncMvPoly R σ d) :
    altMap R σ d x = ∑ τ : Equiv.Perm σ, ((Equiv.Perm.sign τ : ℤ) : R) • permAction R d τ x := by
  simp [altMap, LinearMap.sum_apply]

theorem altMap_mul_left {x : TruncMvPoly R σ d} (hx : IsPermInvariant x) (y : TruncMvPoly R σ d) :
    altMap R σ d (x * y) = x * altMap R σ d y := by
  simp only [altMap_apply, map_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun τ _ => by rw [hx τ, Algebra.mul_smul_comm]

theorem altMap_permAction (ρ : Equiv.Perm σ) (x : TruncMvPoly R σ d) :
    altMap R σ d (permAction R d ρ x) = ((Equiv.Perm.sign ρ : ℤ) : R) • altMap R σ d x := by
  simp only [altMap_apply, Finset.smul_sum]
  refine Fintype.sum_equiv (Equiv.mulRight ρ) _ _ fun τ => ?_
  change ((Equiv.Perm.sign τ : ℤ) : R) • permAction R d τ (permAction R d ρ x) =
    ((Equiv.Perm.sign ρ : ℤ) : R) • (((Equiv.Perm.sign (τ * ρ) : ℤ) : R) •
      permAction R d (τ * ρ) x)
  rw [permAction_mul, smul_smul, map_mul, ← Int.cast_mul, ← Units.val_mul,
    mul_comm (Equiv.Perm.sign τ) (Equiv.Perm.sign ρ), ← mul_assoc, Int.units_mul_self, one_mul]

/-- Characteristic-free vanishing: if a transposition `swap i j` fixes `x`, then `altMap x = 0`
(valid over every `[CommRing R]`, including characteristic 2). -/
theorem altMap_eq_zero_of_swap_fix {i j : σ} (hij : i ≠ j) {x : TruncMvPoly R σ d}
    (hfix : permAction R d (Equiv.swap i j) x = x) : altMap R σ d x = 0 := by
  let s := Equiv.swap i j
  have hs : Equiv.Perm.sign s = -1 := Equiv.Perm.sign_swap hij
  have hneg1 : ∀ τ : Equiv.Perm σ, Equiv.Perm.sign τ ≠ 1 → Equiv.Perm.sign τ = -1 := fun τ h =>
    (Int.units_eq_one_or (Equiv.Perm.sign τ)).resolve_left h
  rw [altMap_apply, ← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun τ : Equiv.Perm σ => Equiv.Perm.sign τ = 1)]
  have hneg : ∑ τ ∈ Finset.univ.filter (fun τ : Equiv.Perm σ => ¬ Equiv.Perm.sign τ = 1),
      ((Equiv.Perm.sign τ : ℤ) : R) • permAction R d τ x =
      -(∑ τ ∈ Finset.univ.filter (fun τ : Equiv.Perm σ => Equiv.Perm.sign τ = 1),
        ((Equiv.Perm.sign τ : ℤ) : R) • permAction R d τ x) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_bij (fun τ _ => τ * s)
      (fun τ hτ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        simp [map_mul, hneg1 τ (Finset.mem_filter.mp hτ).2, hs]⟩)
      (fun _ _ _ _ h => mul_right_cancel h)
      (fun τ hτ => ⟨τ * s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        simp [map_mul, (Finset.mem_filter.mp hτ).2, hs]⟩, by simp [s, mul_assoc]⟩)
      fun τ hτ => by
        have h1 := hneg1 τ (Finset.mem_filter.mp hτ).2
        rw [permAction_mul, hfix, h1, show Equiv.Perm.sign (τ * s) = 1 by simp [map_mul, h1, hs]]
        simp
  rw [hneg, add_neg_cancel]

theorem altMap_monomial_eq_zero_of_not_injective {e : σ → ℕ} (hni : ¬ Function.Injective e) :
    altMap R σ d (truncMk R σ d (∏ i : σ, (X i : MvPolynomial σ R) ^ e i)) = 0 := by
  have ⟨i, j, heq, hij⟩ : ∃ i j, e i = e j ∧ i ≠ j := by
    by_contra hall
    push Not at hall
    exact hni hall
  refine altMap_eq_zero_of_swap_fix hij ?_
  rw [permAction_truncMk, map_prod]
  congr 1
  refine (Finset.prod_congr rfl fun k _ => ?_).trans
    (Equiv.prod_comp (Equiv.swap i j) fun k => (X k : MvPolynomial σ R) ^ e k)
  rw [map_pow, rename_X]
  congr 1
  by_cases hki : k = i
  · subst hki
    simp [heq]
  · by_cases hkj : k = j
    · subst hkj
      simp [heq]
    · simp [Equiv.swap_apply_of_ne_of_ne hki hkj]

/-- Multiplication by a permutation-invariant element restricted to `AltSubspace R σ d`. -/
noncomputable def mulOpAlt {x : TruncMvPoly R σ d} (hx : IsPermInvariant x) :
    Module.End R (AltSubspace R σ d) where
  toFun z := ⟨x * z.1, by obtain ⟨y, hy⟩ := z.2; exact ⟨x * y, by rw [altMap_mul_left hx, hy]⟩⟩
  map_add' _ _ := Subtype.ext (mul_add _ _ _)
  map_smul' _ _ := Subtype.ext (Algebra.mul_smul_comm _ _ _)

@[simp]
theorem mulOpAlt_apply {x : TruncMvPoly R σ d} (hx : IsPermInvariant x)
    (z : AltSubspace R σ d) : (mulOpAlt hx z).1 = x * z.1 :=
  rfl

/-- `R`-algebra representation of `symmetricSubalgebra σ R` on `AltSubspace R σ d`. -/
noncomputable def mulOpAltSymAlgHom (R : Type*) [CommRing R] (σ : Type*) [Fintype σ]
    [DecidableEq σ] (d : ℕ) :
    symmetricSubalgebra σ R →ₐ[R] Module.End R (AltSubspace R σ d) where
  toFun f := mulOpAlt (IsPermInvariant.of_isSymmetric f.2)
  map_one' := LinearMap.ext fun _ => Subtype.ext (by simp [mulOpAlt])
  map_mul' _ _ := LinearMap.ext fun _ => Subtype.ext (by simp [mulOpAlt, mul_assoc])
  map_zero' := LinearMap.ext fun _ => Subtype.ext (by simp [mulOpAlt])
  map_add' _ _ := LinearMap.ext fun _ => Subtype.ext (by simp [mulOpAlt, add_mul])
  commutes' r := LinearMap.ext fun z => Subtype.ext (by
    change truncMk R σ d (C r) * z.1 = r • z.1
    rw [← algebraMap_eq, AlgHom.commutes, ← Algebra.smul_def])

/-- Shorthand for the action of a symmetric polynomial on `AltSubspace R σ d`. -/
noncomputable abbrev mulOpAltSym (R : Type*) [CommRing R] {σ : Type*} [Fintype σ]
    [DecidableEq σ] (d : ℕ) {f : MvPolynomial σ R} (hf : f.IsSymmetric) :
    Module.End R (AltSubspace R σ d) :=
  mulOpAltSymAlgHom R σ d ⟨f, hf⟩

section AlgEquivRestrict

variable (φ : TruncMvPoly R σ d ≃ₐ[R] TruncMvPoly R σ d)
  (hcomm : ∀ τ x, φ (permAction R d τ x) = permAction R d τ (φ x))

/-- Any `S_σ`-equivariant algebra automorphism of `TruncMvPoly R σ d` restricts to a linear
automorphism of `AltSubspace R σ d`. -/
noncomputable def altSubspaceEquivOfAlgEquiv : AltSubspace R σ d ≃ₗ[R] AltSubspace R σ d :=
  have hmap : ∀ z, φ (altMap R σ d z) = altMap R σ d (φ z) := fun z => by
    simp only [altMap_apply, map_sum, map_smul, hcomm]
  have hmap_symm : ∀ z, φ.symm (altMap R σ d z) = altMap R σ d (φ.symm z) := fun z =>
    φ.injective (by rw [φ.apply_symm_apply, hmap, φ.apply_symm_apply])
  { toFun := fun ⟨x, hx⟩ => ⟨φ x, by obtain ⟨y, hy⟩ := hx; exact ⟨φ y, by rw [← hmap, hy]⟩⟩
    invFun := fun ⟨x, hx⟩ =>
      ⟨φ.symm x, by obtain ⟨y, hy⟩ := hx; exact ⟨φ.symm y, by rw [← hmap_symm, hy]⟩⟩
    map_add' := fun _ _ => Subtype.ext (map_add φ _ _)
    map_smul' := fun _ _ => Subtype.ext (map_smul φ _ _)
    left_inv := fun _ => Subtype.ext (φ.symm_apply_apply _)
    right_inv := fun _ => Subtype.ext (φ.apply_symm_apply _) }

theorem altSubspaceEquivOfAlgEquiv_intertwine {x : TruncMvPoly R σ d} (hx : IsPermInvariant x) :
    (altSubspaceEquivOfAlgEquiv φ hcomm).toLinearMap ∘ₗ mulOpAlt hx =
      mulOpAlt (x := φ x) (fun τ => by rw [← hcomm, hx τ]) ∘ₗ
        (altSubspaceEquivOfAlgEquiv φ hcomm).toLinearMap :=
  LinearMap.ext fun z => Subtype.ext (map_mul φ x z.1)

end AlgEquivRestrict

section UnitSubst

variable (u : σ → MvPolynomial σ R) (hu : ∀ i, IsUnit ((u i).coeff 0))

/-- Ring-level unit-substitution `R`-algebra automorphism `X i ↦ X i * u i` on `TruncMvPoly R σ d`,
requiring only `∀ i, IsUnit ((u i).coeff 0)` (decoupled from `IsPermEquivSubst`). -/
noncomputable def truncAlgEquivOfUnitSubst (d : ℕ) : TruncMvPoly R σ d ≃ₐ[R] TruncMvPoly R σ d :=
  let φ : TruncMvPoly R σ d →ₐ[R] TruncMvPoly R σ d :=
    liftTruncAlgHom ((truncMk R σ d).comp (substHom u)) fun i => by
      simp only [AlgHom.comp_apply, map_pow, substHom_X, mul_pow, map_mul]
      have h0 : truncMk R σ d ((X i : MvPolynomial σ R) ^ d) = 0 :=
        (truncMk_eq_zero_iff _).mpr ((mem_ideal_span_X_pow_iff _).mp (Ideal.subset_span ⟨i, rfl⟩))
      rw [← map_pow, h0, zero_mul]
  let N := Fintype.card σ * (d - 1) + 1
  have hunitProd : ∀ m : σ →₀ ℕ, IsUnit (m.prod fun i k => (u i).coeff 0 ^ k) := fun m => by
    rw [Finsupp.prod]
    exact IsUnit.prod_iff.mpr fun i _ => (hu i).pow (m i)
  have hsurj_aux : ∀ t (g : MvPolynomial σ R), HasOrderGe (N - t) g →
      truncMk R σ d g ∈ Set.range φ := by
    intro t
    induction t with
    | zero =>
      intro g hg
      exact ⟨0, by rw [map_zero]; exact (Nat.sub_zero N ▸ hg).truncMk_eq_zero.symm⟩
    | succ t ih =>
      intro g hg
      rw [g.as_sum, map_sum]
      refine Finset.sum_induction (f := fun m => truncMk R σ d (monomial m (g.coeff m)))
        (p := (· ∈ Set.range φ)) (fun _ _ ⟨x, hx⟩ ⟨y, hy⟩ => ⟨x + y, by rw [map_add, hx, hy]⟩)
        ⟨0, map_zero φ⟩ fun m hm => ?_
      let cu := (hunitProd m).unit
      let rem := substHom u (monomial m (g.coeff m * ((cu⁻¹ : Rˣ) : R))) - monomial m (g.coeff m)
      have hrem : HasOrderGe (N - t) rem := by
        have h1 : rem = C (g.coeff m * ((cu⁻¹ : Rˣ) : R)) *
            (substHom u (monomial m 1) - C (cu : R) * monomial m 1) := by
          have hm1 : monomial m (g.coeff m * ((cu⁻¹ : Rˣ) : R)) =
              C (g.coeff m * ((cu⁻¹ : Rˣ) : R)) * monomial m 1 := by rw [C_mul_monomial, mul_one]
          simp only [rem, mul_sub]
          rw [hm1, map_mul, substHom, aeval_C, algebraMap_eq]
          congr 1
          rw [← mul_assoc, ← map_mul, mul_assoc, Units.inv_mul, mul_one, C_mul_monomial, mul_one]
        rw [h1]
        have hdeg := hg m hm
        exact ((hasOrderGe_substHom_monomial_sub u m).C_mul _).mono (by omega)
      obtain ⟨y, hy⟩ := ih rem hrem
      refine ⟨truncMk R σ d (monomial m (g.coeff m * ((cu⁻¹ : Rˣ) : R))) - y, ?_⟩
      rw [map_sub, hy]
      change truncMk R σ d (substHom u (monomial m (g.coeff m * ((cu⁻¹ : Rˣ) : R)))) -
        truncMk R σ d rem = truncMk R σ d (monomial m (g.coeff m))
      rw [← map_sub]
      simp [rem]
  have hsurj : Function.Surjective φ := fun x => by
    obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact hsurj_aux N g (by simpa using HasOrderGe.zero_order g)
  haveI : Module.Finite R (TruncMvPoly R σ d) := Module.Finite.equiv (truncMvPolyEquiv R σ d).symm
  AlgEquiv.ofBijective φ
    ⟨OrzechProperty.injective_of_surjective_endomorphism φ.toLinearMap hsurj, hsurj⟩

@[simp]
theorem truncAlgEquivOfUnitSubst_truncMk (d : ℕ) (f : MvPolynomial σ R) :
    truncAlgEquivOfUnitSubst u hu d (truncMk R σ d f) = truncMk R σ d (substHom u f) :=
  rfl

@[simp]
theorem truncAlgEquivOfUnitSubst_X (d : ℕ) (i : σ) :
    truncAlgEquivOfUnitSubst u hu d (truncMk R σ d (X i)) = truncMk R σ d (X i * u i) := by
  simp [truncAlgEquivOfUnitSubst_truncMk]

theorem truncAlgEquivOfUnitSubst_permAction (d : ℕ) (hequiv : IsPermEquivSubst u)
    (τ : Equiv.Perm σ) (x : TruncMvPoly R σ d) :
    truncAlgEquivOfUnitSubst u hu d (permAction R d τ x) =
      permAction R d τ (truncAlgEquivOfUnitSubst u hu d x) := by
  obtain ⟨f, hf⟩ := Ideal.Quotient.mk_surjective x
  rw [show x = truncMk R σ d f from hf.symm]
  simp only [permAction_truncMk, truncAlgEquivOfUnitSubst_truncMk, substHom_rename_comm u hequiv]

end UnitSubst

end FiniteAlternant

/-- Bundled unit-constant permutation-equivariant multiplicative substitution `X i ↦ X i * u i`. -/
structure UnitEquivSubst (R : Type*) [CommRing R] (σ : Type*) where
  toFun : σ → MvPolynomial σ R
  isUnit_coeff_zero : ∀ i, IsUnit ((toFun i).coeff 0)
  perm_equiv : IsPermEquivSubst toFun

end MvPolynomial
