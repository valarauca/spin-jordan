/-
Copyright (c) 2026 Spin-Jordan Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ForMathlib.LinearAlgebra.End.Iterate
import ForMathlib.LinearAlgebra.Subquotient
import Mathlib.Algebra.DirectSum.Internal
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.RingTheory.Coprime.Lemmas

/-!
# Ring-Level Bezout Polynomial Primary Decomposition and Homology Splitting

Primary decomposition of `f : Module.End R M` from pairwise coprime polynomials `P : ι → R[X]`,
with ring-level Bezout idempotents and exact homology splitting (`idempotent_homology_equiv`,
`ker_aeval_homology_equiv`, `maxGenEigenspace_homology_equiv`, `homology_restrict_equiv_natural`).
-/

open Polynomial
open scoped DirectSum

theorem Commute.aeval_left {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    {f g : A} (h : Commute f g) (P : R[X]) : Commute (aeval f P) g := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add]
    exact hp.add_left hq
  | monomial n a =>
    rw [aeval_monomial]
    exact (Algebra.commute_algebraMap_left a g).mul_left (h.pow_left n)

namespace Module.End

section CoprimePolynomials

variable {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]

section CommMap

variable {N : Type*} [AddCommMonoid N] [Module R N]
  {T : Module.End R M} {T' : Module.End R N} {q : M →ₗ[R] N} (hqT : q ∘ₗ T = T' ∘ₗ q)
include hqT

theorem aeval_comp_of_comm (P : R[X]) : q ∘ₗ aeval T P = aeval T' P ∘ₗ q := by
  induction P using Polynomial.induction_on' with
  | add p₁ p₂ h₁ h₂ => rw [map_add, map_add, LinearMap.comp_add, LinearMap.add_comp, h₁, h₂]
  | monomial k a =>
    simp only [aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
      LinearMap.comp_smul, LinearMap.smul_comp, comp_pow_eq_pow_comp hqT k]

theorem mapsTo_ker_aeval_of_comm (P : R[X]) :
    ∀ x ∈ LinearMap.ker (aeval T P), q x ∈ LinearMap.ker (aeval T' P) := fun x hx => by
  rw [LinearMap.mem_ker, ← LinearMap.comp_apply, ← aeval_comp_of_comm hqT P,
    LinearMap.comp_apply, LinearMap.mem_ker.mp hx, map_zero]

end CommMap

theorem disjoint_ker_aeval_of_isCoprime (f : Module.End R M) {p q : R[X]}
    (h : IsCoprime p q) :
    Disjoint (LinearMap.ker (aeval f p)) (LinearMap.ker (aeval f q)) :=
  Submodule.disjoint_def.mpr fun x hxp hxq => by
    obtain ⟨_, _, hab⟩ := h
    simpa [map_add, map_mul, LinearMap.mem_ker.mp hxp, LinearMap.mem_ker.mp hxq] using
      (LinearMap.congr_fun (congrArg (aeval f) hab) x).symm

theorem ker_aeval_mul_of_isCoprime (f : Module.End R M) {p q : R[X]}
    (h : IsCoprime p q) :
    LinearMap.ker (aeval f (p * q)) =
      LinearMap.ker (aeval f p) ⊔ LinearMap.ker (aeval f q) := by
  refine le_antisymm ?_ (sup_le
    (fun x hx => by simp [LinearMap.mem_ker, mul_comm p q, LinearMap.mem_ker.mp hx])
    (fun x hx => by simp [LinearMap.mem_ker, LinearMap.mem_ker.mp hx]))
  obtain ⟨a, b, hab⟩ := h
  intro x hx
  have h1 : aeval f a (aeval f p x) + aeval f b (aeval f q x) = x := by
    simpa [map_add, map_mul] using LinearMap.congr_fun (congrArg (aeval f) hab) x
  have hmem : ∀ {u v w : R[X]}, u * (v * w) = v * (p * q) →
      (aeval f v) ((aeval f w) x) ∈ LinearMap.ker (aeval f u) := fun heq => by
    rw [LinearMap.mem_ker, ← Module.End.mul_apply, ← Module.End.mul_apply, ← map_mul,
      ← map_mul, mul_assoc, heq, map_mul, Module.End.mul_apply, LinearMap.mem_ker.mp hx, map_zero]
  rw [← h1, add_comm]
  exact Submodule.add_mem_sup (hmem (by ring)) (hmem (by ring))

section PairwiseFamily

variable {ι : Type*} (f : Module.End R M) (s : Finset ι) (P : ι → R[X])
  (hcop : Set.Pairwise (s : Set ι) fun i j => IsCoprime (P i) (P j))
include hcop

theorem iSup_ker_aeval_eq_ker_aeval_prod :
    (⨆ i ∈ s, LinearMap.ker (aeval f (P i))) = LinearMap.ker (aeval f (∏ i ∈ s, P i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Module.End.one_eq_id]
  | insert a s ha ih =>
    have ha_cop : IsCoprime (P a) (∏ i ∈ s, P i) := IsCoprime.prod_right fun i hi =>
      hcop (Finset.mem_insert_self a s) (Finset.mem_insert_of_mem hi) (fun h => ha (h ▸ hi))
    rw [Finset.prod_insert ha, ker_aeval_mul_of_isCoprime f ha_cop,
      ← ih (hcop.mono (Finset.subset_insert a s))]
    simp only [Finset.mem_insert, iSup_or, iSup_sup_eq, iSup_iSup_eq_left]

theorem iSupIndep_ker_aeval_of_pairwise_isCoprime :
    iSupIndep (fun i : s => LinearMap.ker (aeval f (P i.1))) := by
  classical
  rw [iSupIndep_def]
  intro ⟨a, ha⟩
  rw [show (⨆ (j : s) (_ : j ≠ ⟨a, ha⟩), LinearMap.ker (aeval f (P j.1))) =
      ⨆ i ∈ s.erase a, LinearMap.ker (aeval f (P i)) from le_antisymm
      (iSup₂_le fun ⟨j, hj⟩ hne =>
        le_iSup₂_of_le j (Finset.mem_erase.mpr ⟨fun h => hne (Subtype.ext h), hj⟩) le_rfl)
      (iSup₂_le fun j hj => le_iSup₂_of_le ⟨j, Finset.mem_of_mem_erase hj⟩
        (fun h => Finset.ne_of_mem_erase hj (congrArg Subtype.val h)) le_rfl),
    iSup_ker_aeval_eq_ker_aeval_prod f (s.erase a) P (hcop.mono (Finset.erase_subset a s))]
  exact disjoint_ker_aeval_of_isCoprime f (IsCoprime.prod_right fun i hi =>
    hcop ha (Finset.mem_of_mem_erase hi) (Ne.symm (Finset.ne_of_mem_erase hi)))

/-- Semiring-level Bezout primary decomposition for any pairwise coprime family of polynomials
annihilating `f : Module.End R M`. -/
theorem isInternal_ker_aeval_of_pairwise_isCoprime [DecidableEq ι]
    (hzero : aeval f (∏ i ∈ s, P i) = 0) :
    DirectSum.IsInternal (fun i : s => LinearMap.ker (aeval f (P i.1))) := by
  let S : s → Submodule R M := fun i => LinearMap.ker (aeval f (P i.1))
  refine ⟨fun x y hxy => DFinsupp.ext fun ⟨a, ha⟩ => Subtype.ext ?_, fun m => ?_⟩
  · obtain ⟨u, v, huv⟩ := IsCoprime.prod_right (x := P a) fun i hi =>
      hcop ha (Finset.mem_of_mem_erase hi) (Ne.symm (Finset.ne_of_mem_erase hi))
    have hproj : ∀ z : ⨁ i : s, S i,
        aeval f (v * ∏ i ∈ s.erase a, P i) (DirectSum.coeAddMonoidHom S z) = (z ⟨a, ha⟩ : M) :=
      fun z => DirectSum.induction_on z (by simp) (fun ⟨b, hb⟩ w => by
        rw [DirectSum.coeAddMonoidHom_of]
        by_cases hba : b = a
        · subst hba
          simpa [DirectSum.of_eq_same, map_add, map_mul, LinearMap.mem_ker.mp w.2] using
            LinearMap.congr_fun (congrArg (aeval f) huv) w.1
        · rw [← Finset.mul_prod_erase (s.erase a) P (Finset.mem_erase.mpr ⟨hba, hb⟩),
            show v * (P b * ∏ j ∈ (s.erase a).erase b, P j) =
              (v * ∏ j ∈ (s.erase a).erase b, P j) * P b by ring,
            map_mul, Module.End.mul_apply, LinearMap.mem_ker.mp w.2, map_zero,
            DirectSum.of_eq_of_ne _ _ _ (fun h => hba (congrArg Subtype.val h).symm)]
          rfl)
        (fun _ _ h₁ h₂ => by rw [map_add, map_add, h₁, h₂]; rfl)
    rw [← hproj x, ← hproj y, hxy]
  · have hle : (⨆ i ∈ s, LinearMap.ker (aeval f (P i))) ≤
        LinearMap.range (DirectSum.coeLinearMap S) :=
      iSup₂_le fun i hi x hx => ⟨DirectSum.of (fun j : s => S j) ⟨i, hi⟩ ⟨x, hx⟩, by simp⟩
    rw [iSup_ker_aeval_eq_ker_aeval_prod f s P hcop, hzero, LinearMap.ker_zero, top_le_iff] at hle
    exact (LinearMap.range_eq_top.mp hle) m

end PairwiseFamily

end CoprimePolynomials

section GenEigenspaces

variable {R M ι : Type*} [CommRing R] [AddCommGroup M] [Module R M]

theorem aeval_X_sub_C_pow (f : Module.End R M) (μ : R) (n : ℕ) :
    aeval f ((X - C μ) ^ n) = (f - μ • 1) ^ n := by
  rw [map_pow, map_sub, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one]

/-- Ring-level Bezout idempotent polynomial isolating the `i`-th factor of a pairwise coprime
polynomial family `P : ι → R[X]`. -/
theorem exists_bezout_idempotent_poly {s : Finset ι} {P : ι → R[X]}
    (hcop : Set.Pairwise (s : Set ι) fun i j => IsCoprime (P i) (P j))
    {i : ι} (hi : i ∈ s) :
    ∃ Q : R[X], (∏ j ∈ s, P j) ∣ P i * Q ∧ P i ∣ 1 - Q ∧ (∏ j ∈ s, P j) ∣ Q ^ 2 - Q := by
  classical
  obtain ⟨u, v, huv⟩ := IsCoprime.prod_right (x := P i) fun j hj =>
    hcop hi (Finset.mem_of_mem_erase hj) (Ne.symm (Finset.ne_of_mem_erase hj))
  let Q₀ := ∏ j ∈ s.erase i, P j
  exact ⟨v * Q₀, ⟨v, by rw [← Finset.mul_prod_erase s P hi]; ring⟩,
    ⟨u, sub_eq_iff_eq_add.mpr (by rw [← huv]; ring)⟩, ⟨-(u * v), by
      rw [show (v * Q₀) ^ 2 - v * Q₀ = (v * Q₀) * (v * Q₀ - 1) by ring,
        sub_eq_iff_eq_add.mpr (by rw [← huv]; ring : v * Q₀ = -(u * P i) + 1),
        ← Finset.mul_prod_erase s P hi]
      ring⟩⟩

theorem isIdempotent_and_range_aeval_bezout (f : Module.End R M)
    {s : Finset ι} {P : ι → R[X]} {i : ι} {Q : R[X]}
    (hprod : aeval f (∏ j ∈ s, P j) = 0)
    (hQ : (∏ j ∈ s, P j) ∣ P i * Q ∧ P i ∣ 1 - Q ∧ (∏ j ∈ s, P j) ∣ Q ^ 2 - Q) :
    IsIdempotentElem (aeval f Q) ∧ LinearMap.range (aeval f Q) = LinearMap.ker (aeval f (P i)) := by
  rcases hQ with ⟨⟨k₂, hk₂⟩, ⟨k₃, hk₃⟩, ⟨k₁, hk₁⟩⟩
  refine ⟨sub_eq_zero.mp (by rw [← pow_two, ← map_pow, ← map_sub, hk₁, map_mul, hprod, zero_mul]),
    le_antisymm (fun _ ⟨x, hx⟩ => by
      rw [← hx, LinearMap.mem_ker, ← Module.End.mul_apply, ← map_mul, hk₂, map_mul, hprod,
        zero_mul, LinearMap.zero_apply])
    (fun x hx => ⟨x, eq_of_sub_eq_zero <| by
      rw [← neg_eq_zero, neg_sub, show x - aeval f Q x = aeval f (1 - Q) x by simp, hk₃, mul_comm,
        map_mul, Module.End.mul_apply, LinearMap.mem_ker.mp hx, map_zero]⟩)⟩

section IndexedFamily

variable (f : Module.End R M) {s : Finset ι} {μ : ι → R} {e : ι → ℕ}
  (hunit : Set.Pairwise (s : Set ι) fun i j => IsUnit (μ i - μ j))
  (hprod : aeval f (∏ i ∈ s, (X - C (μ i)) ^ (e i)) = 0)
include hunit hprod

/-- When `aeval f (∏ i ∈ s, (X - C (μ i)) ^ (e i)) = 0` with pairwise unit eigenvalue differences,
`f.maxGenEigenspace (μ i)` stabilizes at exponent `e i` for every `i ∈ s`. -/
theorem maxGenEigenspace_eq_ker_pow_of_prod_pow_eq_zero {i : ι} (hi : i ∈ s) :
    f.maxGenEigenspace (μ i) = LinearMap.ker ((f - μ i • 1) ^ (e i)) := by
  classical
  refine le_antisymm (fun x hx => ?_)
    (fun x hx => (mem_maxGenEigenspace f (μ i) x).mpr ⟨e i, LinearMap.mem_ker.mp hx⟩)
  obtain ⟨k, hk⟩ := (mem_maxGenEigenspace f (μ i) x).mp hx
  refine LinearMap.mem_ker.mpr (Submodule.disjoint_def.mp (disjoint_ker_aeval_of_isCoprime f
    (IsCoprime.prod_right fun j hj => (Polynomial.isCoprime_X_sub_C_of_isUnit_sub
      (hunit hi (Finset.mem_of_mem_erase hj) (Ne.symm (Finset.ne_of_mem_erase hj)))).pow
      (m := k) (n := e j))) _ ?_ ?_)
  · rw [aeval_X_sub_C_pow, LinearMap.mem_ker, ← Module.End.mul_apply, ← pow_add, add_comm,
      pow_add, Module.End.mul_apply, hk, map_zero]
  · rw [LinearMap.mem_ker, ← Module.End.mul_apply, ← aeval_X_sub_C_pow, ← map_mul, mul_comm,
      Finset.mul_prod_erase s (fun j => (X - C (μ j)) ^ (e j)) hi, hprod, LinearMap.zero_apply]

/-- Indexed generalized eigenspace primary decomposition over an arbitrary `[CommRing R]` (with no
`[Field]`, `[Module.Finite]`, or `[IsAlgClosed]` hypotheses) and varying exponents `e : ι → ℕ`. -/
theorem isInternal_maxGenEigenspace_of_prod_pow_eq_zero [DecidableEq ι] :
    DirectSum.IsInternal (fun i : s => f.maxGenEigenspace (μ i.1)) := by
  convert isInternal_ker_aeval_of_pairwise_isCoprime f s (fun i => (X - C (μ i)) ^ (e i))
    (fun i hi j hj hij => (Polynomial.isCoprime_X_sub_C_of_isUnit_sub (hunit hi hj hij)).pow)
    hprod using 1
  funext ⟨i, hi⟩
  rw [aeval_X_sub_C_pow, maxGenEigenspace_eq_ker_pow_of_prod_pow_eq_zero f hunit hprod hi]

end IndexedFamily

section SumEqOne

variable [Fintype ι] (T : Module.End R M) {p : ι → Module.End R M} {μ : ι → R} {e : ι → ℕ}
  (hsum : ∑ i, p i = 1)
include hsum

/-- If `∑ i, p i = 1` in `Module.End R M` and each `p i` is annihilated by `(T - μ i • 1) ^ e i`,
then `T` is annihilated by `∏ j, (X - C (μ j)) ^ e j`. -/
theorem aeval_prod_pow_eq_zero_of_sum_eq_one (hkill : ∀ i, ((T - μ i • 1) ^ (e i)) ∘ₗ p i = 0) :
    aeval T (∏ j : ι, (X - C (μ j)) ^ (e j)) = 0 := by
  classical
  refine LinearMap.ext fun x => ?_
  rw [show x = ∑ j : ι, p j x from by simpa [LinearMap.sum_apply] using
    (LinearMap.congr_fun hsum x).symm, map_sum, LinearMap.zero_apply]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [← Finset.mul_prod_erase Finset.univ (fun k => (X - C (μ k)) ^ (e k)) (Finset.mem_univ j),
    mul_comm, map_mul, Module.End.mul_apply, aeval_X_sub_C_pow,
    show ((T - μ j • 1) ^ (e j)) (p j x) = (((T - μ j • 1) ^ (e j)) ∘ₗ p j) x from rfl,
    hkill j, LinearMap.zero_apply, map_zero]

/-- If `∑ i, p i = 1` in `Module.End R M` with pairwise unit-separated `μ i` and each `p i`
annihilated by `(T - μ i • 1) ^ (e i)`, then `T.maxGenEigenspace (μ i) = LinearMap.range (p i)`. -/
theorem maxGenEigenspace_eq_range_of_sum_eq_one (hunit : Pairwise fun i j => IsUnit (μ i - μ j))
    (hkill : ∀ i, ((T - μ i • 1) ^ (e i)) ∘ₗ p i = 0) (i : ι) :
    T.maxGenEigenspace (μ i) = LinearMap.range (p i) := by
  classical
  have hle : ∀ j : ι, LinearMap.range (p j) ≤ T.maxGenEigenspace (μ j) := fun j _ ⟨y, hy⟩ =>
    hy ▸ (mem_maxGenEigenspace T (μ j) (p j y)).mpr ⟨e j, by
      simpa [LinearMap.comp_apply] using LinearMap.congr_fun (hkill j) y⟩
  refine le_antisymm (fun x hx => ⟨x, (sub_eq_zero.mp (Submodule.disjoint_def.mp
    (iSupIndep_def.mp (isInternal_maxGenEigenspace_of_prod_pow_eq_zero T (s := Finset.univ)
      (fun a _ b _ hab => hunit hab)
      (aeval_prod_pow_eq_zero_of_sum_eq_one T hsum hkill)).submodule_iSupIndep
      ⟨i, Finset.mem_univ i⟩) _ (sub_mem hx (hle i ⟨x, rfl⟩)) ?_)).symm⟩) (hle i)
  rw [(eq_sub_of_add_eq' (by
    rw [Finset.add_sum_erase Finset.univ (fun j => p j x) (Finset.mem_univ i)]
    simpa [LinearMap.sum_apply] using LinearMap.congr_fun hsum x)).symm]
  exact Submodule.sum_mem _ fun j hj => Submodule.mem_iSup_of_mem ⟨j, Finset.mem_univ j⟩
    (Submodule.mem_iSup_of_mem (fun h => Finset.ne_of_mem_erase hj (congrArg Subtype.val h))
      (hle j ⟨x, rfl⟩))

end SumEqOne

section CommGenEigenspace

variable {Q : Type*} [AddCommGroup Q] [Module R Q]
  {T : Module.End R M} {T' : Module.End R Q} {q : M →ₗ[R] Q}

theorem mapsTo_maxGenEigenspace_of_intertwine (hqT : q ∘ₗ T = T' ∘ₗ q) (μ : R) :
    ∀ x ∈ T.maxGenEigenspace μ, q x ∈ T'.maxGenEigenspace μ := fun x hx => by
  obtain ⟨k, hk⟩ := (mem_maxGenEigenspace T μ x).mp hx
  exact (mem_maxGenEigenspace T' μ (q x)).mpr ⟨k, by
    rw [← aeval_X_sub_C_pow, ← LinearMap.comp_apply, ← aeval_comp_of_comm hqT,
      LinearMap.comp_apply, aeval_X_sub_C_pow, hk, map_zero]⟩

section SurjectiveQuotient

variable (hq : Function.Surjective q) (hqT : q ∘ₗ T = T' ∘ₗ q) {c₁ c₂ : R}
  (hu : IsUnit (c₁ - c₂)) (hker : LinearMap.ker q ≤ T.maxGenEigenspace c₂)
include hq hqT hu hker

/-- Ring-level Bezout generalized-eigenspace equivalence across a surjective intertwining quotient
whose kernel lies in a unit-separated generalized eigenspace. -/
noncomputable def maxGenEigenspaceEquivOfSurjective :
    ↥(T.maxGenEigenspace c₁) ≃ₗ[R] ↥(T'.maxGenEigenspace c₁) := by
  refine LinearEquiv.ofBijective (q.restrict (mapsTo_maxGenEigenspace_of_intertwine hqT c₁))
    ⟨fun x₁ x₂ hx => Subtype.ext ?_, fun y => ?_⟩
  · have hsub : x₁.1 - x₂.1 ∈ LinearMap.ker q :=
      LinearMap.mem_ker.mpr (sub_eq_zero.mpr (congrArg Subtype.val hx) ▸ map_sub q x₁.1 x₂.1)
    obtain ⟨k, hk⟩ := (mem_maxGenEigenspace T c₁ (x₁.1 - x₂.1)).mp (sub_mem x₁.2 x₂.2)
    obtain ⟨m, hm⟩ := (mem_maxGenEigenspace T c₂ (x₁.1 - x₂.1)).mp (hker hsub)
    exact sub_eq_zero.mp (Submodule.disjoint_def.mp (disjoint_ker_aeval_of_isCoprime T
      ((Polynomial.isCoprime_X_sub_C_of_isUnit_sub hu).pow (m := k) (n := m))) _
      (LinearMap.mem_ker.mpr (by rwa [aeval_X_sub_C_pow]))
      (LinearMap.mem_ker.mpr (by rwa [aeval_X_sub_C_pow])))
  · obtain ⟨k, hk⟩ := (mem_maxGenEigenspace T' c₁ y.1).mp y.2
    obtain ⟨x, hqx⟩ := hq y.1
    have hxker : ((T - c₁ • 1) ^ k) x ∈ LinearMap.ker q := LinearMap.mem_ker.mpr <| by
      rw [← aeval_X_sub_C_pow, ← LinearMap.comp_apply, aeval_comp_of_comm hqT,
        LinearMap.comp_apply, hqx, aeval_X_sub_C_pow, hk]
    obtain ⟨m, hm⟩ := (mem_maxGenEigenspace T c₂ (((T - c₁ • 1) ^ k) x)).mp (hker hxker)
    obtain ⟨u, v, huv⟩ := (Polynomial.isCoprime_X_sub_C_of_isUnit_sub hu).pow (m := k) (n := m)
    let x' : M := aeval T (v * (X - C c₂) ^ m) x
    refine ⟨⟨x', (mem_maxGenEigenspace T c₁ x').mpr ⟨k, by
      rw [← aeval_X_sub_C_pow, ← Module.End.mul_apply, ← map_mul,
        show (X - C c₁) ^ k * (v * (X - C c₂) ^ m) = v * ((X - C c₂) ^ m * (X - C c₁) ^ k) by ring,
        map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply,
        aeval_X_sub_C_pow, aeval_X_sub_C_pow, hm, map_zero]⟩⟩, Subtype.ext ?_⟩
    have hqdiff : q x - q x' = 0 := by
      rw [← map_sub, (eq_sub_of_add_eq (by
        simpa [x', map_add, map_mul, map_one, LinearMap.add_apply, Module.End.mul_apply,
          Module.End.one_apply, aeval_X_sub_C_pow] using
          LinearMap.congr_fun (congrArg (aeval T) huv) x)).symm]
      simpa [LinearMap.comp_apply, LinearMap.mem_ker.mp hxker] using
        LinearMap.congr_fun (aeval_comp_of_comm hqT u) (((T - c₁ • 1) ^ k) x)
    exact (sub_eq_zero.mp hqdiff).symm.trans hqx

@[simp]
theorem coe_maxGenEigenspaceEquivOfSurjective_apply (x : ↥(T.maxGenEigenspace c₁)) :
    (maxGenEigenspaceEquivOfSurjective hq hqT hu hker x : Q) = q x.1 :=
  rfl

theorem maxGenEigenspaceEquivOfSurjective_natural {f : Module.End R M} {f' : Module.End R Q}
    (hf : ∀ x ∈ T.maxGenEigenspace c₁, f x ∈ T.maxGenEigenspace c₁)
    (hf' : ∀ y ∈ T'.maxGenEigenspace c₁, f' y ∈ T'.maxGenEigenspace c₁)
    (hqf : q ∘ₗ f = f' ∘ₗ q) :
    (maxGenEigenspaceEquivOfSurjective hq hqT hu hker).toLinearMap ∘ₗ f.restrict hf =
      f'.restrict hf' ∘ₗ (maxGenEigenspaceEquivOfSurjective hq hqT hu hker).toLinearMap :=
  LinearMap.ext fun x => Subtype.ext (LinearMap.congr_fun hqf x.1)

end SurjectiveQuotient

end CommGenEigenspace

end GenEigenspaces

section RingHomology

variable {R K M N : Type*} [Ring R]
  [AddCommGroup K] [Module R K] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

/-- Ring-level idempotent splitting of 3-term homology: an intertwining idempotent endomorphism
`(pK, pM, pN)` commutes with taking `ker ν ⧸ range δ`. -/
def idempotent_homology_equiv {δ : K →ₗ[R] M} {ν : M →ₗ[R] N}
    {pK : Module.End R K} {pM : Module.End R M} {pN : Module.End R N}
    (hpM : IsIdempotentElem pM) (hδ : pM ∘ₗ δ = δ ∘ₗ pK) (hν : ν ∘ₗ pM = pN ∘ₗ ν) :
    let δp := δ.restrict (p := LinearMap.range pK) (q := LinearMap.range pM)
      fun _ ⟨x, hx⟩ => ⟨δ x, by simpa [hx] using LinearMap.congr_fun hδ x⟩
    let νp := ν.restrict (p := LinearMap.range pM) (q := LinearMap.range pN)
      fun _ ⟨x, hx⟩ => ⟨ν x, by simpa [hx] using (LinearMap.congr_fun hν x).symm⟩
    ↥(LinearMap.range (Submodule.subquotientMapOfKerRange pM hν hδ)) ≃ₗ[R]
      ↥(LinearMap.ker νp) ⧸ (LinearMap.range δp).submoduleOf (LinearMap.ker νp) := by
  have hpM_eq : ∀ b : ↥(LinearMap.range pM), pM b.1 = b.1 :=
    fun ⟨_, b₀, hb⟩ => hb ▸ (LinearMap.congr_fun hpM.eq b₀)
  exact LinearEquiv.ofLinearMap
    (Submodule.subquotientMapOfKerRange (ψ := pN.rangeRestrict) (φ := pK.rangeRestrict)
        pM.rangeRestrict (LinearMap.ext fun b => Subtype.ext (LinearMap.congr_fun hν b))
        (LinearMap.ext fun a => Subtype.ext (LinearMap.congr_fun hδ a)) ∘ₗ
      (LinearMap.range _).subtype)
    ((Submodule.subquotientMapOfKerRange (ψ := (LinearMap.range pN).subtype)
        (φ := (LinearMap.range pK).subtype) (LinearMap.range pM).subtype
        (LinearMap.ext fun _ => rfl) (LinearMap.ext fun _ => rfl)).codRestrict _ fun z =>
      Submodule.Quotient.induction_on _ z fun ⟨b, hb⟩ =>
        ⟨Submodule.Quotient.mk ⟨b.1, congrArg Subtype.val hb⟩,
          congrArg Submodule.Quotient.mk (Subtype.ext (hpM_eq b))⟩)
    (LinearMap.ext fun z => Submodule.Quotient.induction_on _ z fun ⟨b, _⟩ =>
      congrArg Submodule.Quotient.mk (Subtype.ext (Subtype.ext (hpM_eq b))))
    (LinearMap.ext <| fun ⟨_, ⟨w, hw⟩⟩ => Subtype.ext <| by
      rcases hw with rfl
      exact Submodule.Quotient.induction_on _ w fun ⟨b, _⟩ =>
        congrArg Submodule.Quotient.mk (Subtype.ext (LinearMap.congr_fun hpM.eq b)))

private def homologyEquivOfSubmoduleEq {δ : K →ₗ[R] M} {ν : M →ₗ[R] N}
    {SK₁ SK₂ : Submodule R K} {SM₁ SM₂ : Submodule R M} {SN₁ SN₂ : Submodule R N} {hδ₁ hν₁ hδ₂ hν₂}
    {SH₁ SH₂ : Submodule R (↥(LinearMap.ker ν) ⧸ (LinearMap.range δ).submoduleOf _)}
    (e : ↥SH₁ ≃ₗ[R] ↥(LinearMap.ker (ν.restrict (p := SM₁) (q := SN₁) hν₁)) ⧸
      (LinearMap.range (δ.restrict (p := SK₁) (q := SM₁) hδ₁)).submoduleOf _)
    (hSH : SH₁ = SH₂) (hSK : SK₁ = SK₂) (hSM : SM₁ = SM₂) :
    ↥SH₂ ≃ₗ[R] ↥(LinearMap.ker (ν.restrict (p := SM₂) (q := SN₂) hν₂)) ⧸
      (LinearMap.range (δ.restrict (p := SK₂) (q := SM₂) hδ₂)).submoduleOf _ :=
  ((LinearEquiv.ofEq _ _ hSH).symm.trans e).trans
    (Submodule.subquotientEquiv (LinearEquiv.ofEq _ _ hSM)
      (fun _ hx => LinearMap.mem_ker.mpr (Subtype.ext (by simpa using congrArg Subtype.val hx)))
      (fun _ ⟨_, a, h⟩ => ⟨⟨a.1, hSK.le a.2⟩, Subtype.ext (by simpa using congrArg Subtype.val h)⟩)
      (fun _ hx => LinearMap.mem_ker.mpr (Subtype.ext (by simpa using congrArg Subtype.val hx)))
      (fun _ ⟨_, a, h⟩ => ⟨⟨a.1, hSK.ge a.2⟩, Subtype.ext (by simpa using congrArg Subtype.val h)⟩))

/-- Universal chain-map naturality for any restricted-homology equivalence whose inverse sends
`⟦b⟧` to `⟦b.1⟧` (covers `idempotent_homology_equiv`, `ker_aeval_homology_equiv`, and
`maxGenEigenspace_homology_equiv`, for which `he₁` and `he₂` are `fun _ _ => rfl`). -/
theorem homology_restrict_equiv_natural {K₂ M₂ N₂ : Type*}
    [AddCommGroup K₂] [Module R K₂] [AddCommGroup M₂] [Module R M₂] [AddCommGroup N₂] [Module R N₂]
    {δ₁ : K →ₗ[R] M} {ν₁ : M →ₗ[R] N} {δ₂ : K₂ →ₗ[R] M₂} {ν₂ : M₂ →ₗ[R] N₂}
    {SK₁ : Submodule R K} {SM₁ : Submodule R M} {SN₁ : Submodule R N}
    {SH₁ : Submodule R (↥(LinearMap.ker ν₁) ⧸ (LinearMap.range δ₁).submoduleOf _)}
    {SK₂ : Submodule R K₂} {SM₂ : Submodule R M₂} {SN₂ : Submodule R N₂}
    {SH₂ : Submodule R (↥(LinearMap.ker ν₂) ⧸ (LinearMap.range δ₂).submoduleOf _)}
    {hδ₁ hν₁ hδ₂ hν₂} {fK : K →ₗ[R] K₂} {fM : M →ₗ[R] M₂} {fN : N →ₗ[R] N₂}
    {hK : ∀ a ∈ SK₁, fK a ∈ SK₂} {hM : ∀ b ∈ SM₁, fM b ∈ SM₂} {hN : ∀ c ∈ SN₁, fN c ∈ SN₂}
    (hδf : fM ∘ₗ δ₁ = δ₂ ∘ₗ fK) (hνf : ν₂ ∘ₗ fM = fN ∘ₗ ν₁)
    (hH : ∀ z ∈ SH₁, Submodule.subquotientMapOfKerRange fM hνf hδf z ∈ SH₂)
    (e₁ : ↥SH₁ ≃ₗ[R] ↥(LinearMap.ker (ν₁.restrict (p := SM₁) (q := SN₁) hν₁)) ⧸
      (LinearMap.range (δ₁.restrict (p := SK₁) (q := SM₁) hδ₁)).submoduleOf _)
    (e₂ : ↥SH₂ ≃ₗ[R] ↥(LinearMap.ker (ν₂.restrict (p := SM₂) (q := SN₂) hν₂)) ⧸
      (LinearMap.range (δ₂.restrict (p := SK₂) (q := SM₂) hδ₂)).submoduleOf _)
    (he₁ : ∀ b hb, (e₁.symm (Submodule.Quotient.mk ⟨b, hb⟩)).1 =
      Submodule.Quotient.mk ⟨b.1, congrArg Subtype.val hb⟩)
    (he₂ : ∀ b hb, (e₂.symm (Submodule.Quotient.mk ⟨b, hb⟩)).1 =
      Submodule.Quotient.mk ⟨b.1, congrArg Subtype.val hb⟩) :
    e₂.toLinearMap ∘ₗ ((Submodule.subquotientMapOfKerRange fM hνf hδf).restrict hH) =
      Submodule.subquotientMapOfKerRange (δ := δ₁.restrict hδ₁) (δ' := δ₂.restrict hδ₂)
        (ψ := fN.restrict hN) (φ := fK.restrict hK) (fM.restrict hM)
        (LinearMap.ext fun b => Subtype.ext (LinearMap.congr_fun hνf b.1))
        (LinearMap.ext fun a => Subtype.ext (LinearMap.congr_fun hδf a.1)) ∘ₗ e₁.toLinearMap := by
  refine LinearMap.ext fun z => e₂.symm.injective ?_
  obtain ⟨w, rfl⟩ := e₁.symm.surjective z
  exact Submodule.Quotient.induction_on _ w fun ⟨_, _⟩ => Subtype.ext <| by
    simp [he₁, he₂, Submodule.subquotientMapOfKerRange, Submodule.subquotientMap]
    rfl

end RingHomology

section CommRingHomology

variable {R ι K M N : Type*} [CommRing R]
  [AddCommGroup K] [Module R K] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  {TK : Module.End R K} {TM : Module.End R M} {TN : Module.End R N}
  {δ : K →ₗ[R] M} {ν : M →ₗ[R] N} (hδ : TM ∘ₗ δ = δ ∘ₗ TK) (hν : ν ∘ₗ TM = TN ∘ₗ ν)
  {s : Finset ι}
include hδ hν

theorem aeval_subquotientMapOfKerRange (P : R[X]) :
    aeval (Submodule.subquotientMapOfKerRange TM hν hδ : Module.End R _) P =
      Submodule.subquotientMapOfKerRange (aeval TM P)
        (aeval_comp_of_comm hν P) (aeval_comp_of_comm hδ.symm P).symm :=
  LinearMap.ext fun z => Submodule.Quotient.induction_on _ z fun x => by
    let Tker : Module.End R ↥(LinearMap.ker ν) := TM.restrict fun y hy => by
      rw [LinearMap.mem_ker, ← LinearMap.comp_apply, hν, LinearMap.comp_apply,
        LinearMap.mem_ker.mp hy, map_zero]
    exact (LinearMap.congr_fun (aeval_comp_of_comm (T := Tker)
      (q := Submodule.mkQ ((LinearMap.range δ).submoduleOf (LinearMap.ker ν)))
      (LinearMap.ext fun _ => rfl) P) x).symm.trans (congrArg Submodule.Quotient.mk (Subtype.ext
        (LinearMap.congr_fun (aeval_comp_of_comm (T := Tker) (T' := TM)
          (q := (LinearMap.ker ν).subtype) (LinearMap.ext fun _ => rfl) P) x)))

/-- Primary-kernel splitting of 3-term homology over `[CommRing R]` for any pairwise coprime
annihilating polynomial family `P : ι → R[X]`. -/
noncomputable def ker_aeval_homology_equiv {P : ι → R[X]}
    (hcop : Set.Pairwise (s : Set ι) fun i j => IsCoprime (P i) (P j))
    (hK : aeval TK (∏ j ∈ s, P j) = 0) (hM : aeval TM (∏ j ∈ s, P j) = 0)
    {i : ι} (hi : i ∈ s) :
    let δi := δ.restrict (mapsTo_ker_aeval_of_comm hδ.symm (P i))
    let νi := ν.restrict (mapsTo_ker_aeval_of_comm hν (P i))
    ↥(LinearMap.ker (aeval (Submodule.subquotientMapOfKerRange TM hν hδ : Module.End R _) (P i)))
      ≃ₗ[R] ↥(LinearMap.ker νi) ⧸ (LinearMap.range δi).submoduleOf (LinearMap.ker νi) := by
  classical
  have hQ := (exists_bezout_idempotent_poly hcop hi).choose_spec
  let Q := (exists_bezout_idempotent_poly hcop hi).choose
  have hQM := isIdempotent_and_range_aeval_bezout TM hM hQ
  exact homologyEquivOfSubmoduleEq
    (idempotent_homology_equiv hQM.1 (aeval_comp_of_comm hδ.symm Q).symm (aeval_comp_of_comm hν Q))
    ((aeval_subquotientMapOfKerRange hδ hν Q).symm ▸ (isIdempotent_and_range_aeval_bezout _
      ((aeval_subquotientMapOfKerRange hδ hν (∏ j ∈ s, P j)).trans
        (LinearMap.ext fun z => Submodule.Quotient.induction_on _ z fun x =>
          congrArg Submodule.Quotient.mk (Subtype.ext (LinearMap.congr_fun hM x.1)))) hQ).2)
    (isIdempotent_and_range_aeval_bezout TK hK hQ).2 hQM.2

/-- Generalized-eigenspace splitting of 3-term homology over `[CommRing R]` for pairwise
unit-separated annihilating products `∏ j ∈ s, (X - C (μ j)) ^ e j`. -/
noncomputable def maxGenEigenspace_homology_equiv {μ : ι → R} {e : ι → ℕ}
    (hunit : Set.Pairwise (s : Set ι) fun i j => IsUnit (μ i - μ j))
    (hK : aeval TK (∏ j ∈ s, (X - C (μ j)) ^ (e j)) = 0)
    (hM : aeval TM (∏ j ∈ s, (X - C (μ j)) ^ (e j)) = 0) {i : ι} (hi : i ∈ s)
    {c : R} (hc : μ i = c) :
    let δi := δ.restrict (mapsTo_maxGenEigenspace_of_intertwine hδ.symm c)
    let νi := ν.restrict (mapsTo_maxGenEigenspace_of_intertwine hν c)
    ↥(Module.End.maxGenEigenspace (Submodule.subquotientMapOfKerRange TM hν hδ) c) ≃ₗ[R]
      ↥(LinearMap.ker νi) ⧸ (LinearMap.range δi).submoduleOf (LinearMap.ker νi) :=
  hc ▸ homologyEquivOfSubmoduleEq
    (ker_aeval_homology_equiv hδ hν
      (fun _ hj _ hk hjk => (Polynomial.isCoprime_X_sub_C_of_isUnit_sub (hunit hj hk hjk)).pow)
      hK hM hi)
    (by rw [aeval_X_sub_C_pow, maxGenEigenspace_eq_ker_pow_of_prod_pow_eq_zero _ hunit
      ((aeval_subquotientMapOfKerRange hδ hν (∏ j ∈ s, (X - C (μ j)) ^ (e j))).trans
        (LinearMap.ext fun z => Submodule.Quotient.induction_on _ z fun x =>
          congrArg Submodule.Quotient.mk (Subtype.ext (LinearMap.congr_fun hM x.1)))) hi])
    (by rw [aeval_X_sub_C_pow, maxGenEigenspace_eq_ker_pow_of_prod_pow_eq_zero TK hunit hK hi])
    (by rw [aeval_X_sub_C_pow, maxGenEigenspace_eq_ker_pow_of_prod_pow_eq_zero TM hunit hM hi])

end CommRingHomology

end Module.End
