/-
Copyright (c) 2026 Spin-Jordan Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ForMathlib.LinearAlgebra.End.PrimaryDecomposition
import ForMathlib.RepresentationTheory.SL2.CompleteReducibility

/-!
# Casimir Primary Decomposition and Isotypic Blocks on `[-p, p]`

Proves over any `[CommRing R] [Fact p.Prime] [CharP R p]` with `p ≠ 2`:
* `eq_zero_of_E_one_eq_zero_of_neg`: closed-form `E_F_comm` vanishing for strict negative interior
  weights `-p < μ < 0`.
* `aeval_casimir_prod_pow_eq_zero`: annihilating polynomial `∏ k ∈ Icc 1 ((p - 1) / 2),
  (X - C ((2 * k - 1) ^ 2)) ^ p` for `casimir R` under `HasWeightBound R M p` and odd weight parity.
* `casimir_isInternal_blocks`: direct primary decomposition into Casimir generalized eigenspaces.
* `casimir_block_isotypic`: every non-principal block `2 ≤ k ≤ (p - 1) / 2` is pure
  `StandardModule R (p - 2 * k)`-isotypic.
-/

open Polynomial
open scoped DirectSum TensorProduct

namespace DistSl2

section PowersAndSubmodule

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M] [DistSl2Module R M]

/-- `(E R 1) ^ m = m! • E R m` in any `DistSl2Module`. -/
theorem E_one_pow (m : ℕ) : (E R (M := M) 1) ^ m = (m.factorial : ℕ) • E R m := by
  induction m with
  | zero =>
    rw [pow_zero, Nat.factorial_zero, one_smul]
    exact DistSl2Module.E_zero.symm
  | succ n ih =>
    rw [pow_succ, ih, smul_mul_assoc, DistSl2Module.E_mul, smul_smul, Nat.choose_succ_self_right,
      mul_comm, ← Nat.factorial_succ]

/-- `(E R 1) ^ p = 0` in characteristic `p`. -/
theorem E_one_pow_charP {p : ℕ} [Fact p.Prime] [CharP R p] : (E R (M := M) 1) ^ p = 0 :=
  LinearMap.ext fun x => by
    rw [E_one_pow, LinearMap.smul_apply, LinearMap.zero_apply, ← Nat.cast_smul_eq_nsmul R,
      (CharP.cast_eq_zero_iff R p _).mpr (Nat.dvd_factorial (Fact.out : p.Prime).pos le_rfl),
      zero_smul]

/-- Powers of `casimir - c • 1` commute with inclusion of a `DistSl2.Submodule`. -/
theorem Submodule.casimir_sub_smul_pow_coe {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] [DistSl2Module R M] (S : DistSl2.Submodule R M) (c : R) (n : ℕ) (x : S) :
    (((casimir R (M := S) - c • 1) ^ n) x : M) = ((casimir R (M := M) - c • 1) ^ n) x.1 :=
  LinearMap.congr_fun (Module.End.comp_pow_eq_pow_comp (T := S.toSubmodule.subtype)
    (LinearMap.ext fun y => by
      change (casimir R (M := S) y - c • y : M) = casimir R y.1 - c • y.1
      rw [S.coe_casimir]) n) x

end PowersAndSubmodule

section CharPUnits

variable {R : Type*} [CommRing R] {p : ℕ} [Fact p.Prime] [CharP R p]

omit [CommRing R] [CharP R p] in
/-- Any odd prime satisfies `3 ≤ p` and `p % 2 = 1`. -/
theorem odd_prime_bounds (hp : p ≠ 2) : 3 ≤ p ∧ p % 2 = 1 := by
  have h2 := (Fact.out : p.Prime).two_le
  exact ⟨by omega, ((Fact.out : p.Prime).eq_two_or_odd).resolve_left hp⟩

/-- Any nonzero integer `z` with `|z| < p` casts to a unit in `[CharP R p]`. -/
theorem isUnit_intCast_of_abs_lt {z : ℤ} (hz0 : z ≠ 0) (hz : |z| < (p : ℤ)) :
    IsUnit (z : R) := by
  have hpos : 0 < z.natAbs := Int.natAbs_pos.mpr hz0
  have hlt : z.natAbs < p := by
    have := abs_lt.mp hz
    omega
  have hu : IsUnit ((z.natAbs : ℕ) : R) :=
    Ring.isUnit_natCast_of_not_dvd (Nat.not_dvd_of_pos_of_lt hpos hlt)
  rcases Int.natAbs_eq z with h | h
  · rw [h, Int.cast_natCast]
    exact hu
  · rw [h, Int.cast_neg, Int.cast_natCast]
    exact hu.neg

/-- `4` is a unit in `[CharP R p]` for every odd prime `p`. -/
theorem isUnit_four_of_ne_two (hp : p ≠ 2) : IsUnit (4 : R) := by
  have h2 : ¬ p ∣ 2 := fun hd =>
    hp (((Nat.dvd_prime Nat.prime_two).mp hd).resolve_left (Fact.out : p.Prime).ne_one)
  have h4 : ¬ p ∣ 4 := fun hd =>
    h2 (((Fact.out : p.Prime).dvd_mul.mp (show p ∣ 2 * 2 from hd)).elim id id)
  exact_mod_cast Ring.isUnit_natCast_of_not_dvd (R := R) h4

/-- Pairwise differences of `((2 * k - 1) ^ 2 : R)` for `k ∈ Icc 1 ((p - 1) / 2)` are units. -/
theorem casimirEig_pairwise_isUnit (hp : p ≠ 2) :
    Set.Pairwise ((Finset.Icc 1 ((p - 1) / 2) : Finset ℕ) : Set ℕ) fun i j =>
      IsUnit ((((2 * i - 1) ^ 2 : ℕ) : R) - (((2 * j - 1) ^ 2 : ℕ) : R)) := by
  intro i hi j hj hij
  simp only [Finset.mem_coe, Finset.mem_Icc] at hi hj
  have hp3 : 3 ≤ p := by
    have := (Fact.out : p.Prime).two_le
    omega
  have hfac : ((((2 * i - 1) ^ 2 : ℕ) : R) - (((2 * j - 1) ^ 2 : ℕ) : R)) =
      (4 : R) * (((i : ℤ) - (j : ℤ) : ℤ) : R) * (((i : ℤ) + (j : ℤ) - 1 : ℤ) : R) := by
    have hi1 : 1 ≤ 2 * i := by omega
    have hj1 : 1 ≤ 2 * j := by omega
    have hZ : (((2 * i - 1) ^ 2 : ℕ) : ℤ) - (((2 * j - 1) ^ 2 : ℕ) : ℤ) =
        4 * ((i : ℤ) - (j : ℤ)) * ((i : ℤ) + (j : ℤ) - 1) := by
      zify [hi1, hj1]
      ring
    exact_mod_cast congrArg ((↑) : ℤ → R) hZ
  rw [hfac]
  exact ((isUnit_four_of_ne_two (R := R) hp).mul
    (isUnit_intCast_of_abs_lt (p := p) (by omega) (abs_lt.mpr ⟨by omega, by omega⟩))).mul
    (isUnit_intCast_of_abs_lt (p := p) (by omega) (abs_lt.mpr ⟨by omega, by omega⟩))

omit [Fact p.Prime] in
/-- In `[CharP R p]`, `a + 2k = p` (`1 ≤ k`) implies `((a + 1)^2 : R) = ((2k - 1)^2 : R)`. -/
theorem cast_add_one_sq_eq_of_add_two_mul {a : ℤ} {k : ℕ} (hk : 1 ≤ k)
    (h : a + 2 * (k : ℤ) = (p : ℤ)) :
    (((a + 1) ^ 2 : ℤ) : R) = (((2 * k - 1) ^ 2 : ℕ) : R) := by
  have hlin : a + 1 = (p : ℤ) - ((2 * k - 1 : ℕ) : ℤ) := by
    have h1 : 1 ≤ 2 * k := by omega
    zify [h1]
    omega
  rw [hlin]
  push_cast
  rw [CharP.cast_eq_zero R p]
  ring

end CharPUnits

/-- Product of Casimir eigenvalue factors `∏ k ∈ Icc 1 ((p - 1) / 2), (X - C ((2k - 1)^2))`. -/
noncomputable def casimirPoly (R : Type*) [CommRing R] (p : ℕ) : R[X] :=
  ∏ k ∈ Finset.Icc 1 ((p - 1) / 2), (X - C ((((2 * k - 1) ^ 2 : ℕ) : R)))

private theorem eq_zero_of_apply_smul_of_sub_pow_eq_zero {R N : Type*} [CommRing R]
    [AddCommGroup N] [Module R N] {T : Module.End R N} {c₁ c₂ : R} {n : ℕ} {x : N}
    (hu : IsUnit (c₁ - c₂)) (hTx : T x = c₁ • x) (hpow : ((T - c₂ • 1) ^ n) x = 0) :
    x = 0 := by
  have hact : ∀ m : ℕ, ((T - c₂ • 1) ^ m) x = (c₁ - c₂) ^ m • x := fun m => by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', pow_succ', Module.End.mul_apply, ih, map_smul, LinearMap.sub_apply,
        LinearMap.smul_apply, Module.End.one_apply, hTx, ← sub_smul, smul_smul, mul_comm]
  rw [hact n] at hpow
  obtain ⟨u, hu'⟩ := hu.pow n
  rw [← hu', ← Units.smul_def] at hpow
  simpa using congrArg (u⁻¹ • ·) hpow

section CasimirPrimary

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] [DistSl2Module R M]
variable {p : ℕ} [Fact p.Prime] [CharP R p]

/-- Closed-form vanishing for strict negative interior weights `-p < μ < 0`: if `E 1 v = 0` on
`weightSpace R M μ` under `HasWeightBound R M p`, then `v = 0`. -/
theorem eq_zero_of_E_one_eq_zero_of_neg (hB : HasWeightBound R M p) {μ : ℤ}
    (hμlo : -(p : ℤ) < μ) (hμhi : μ < 0) {v : M} (hv : v ∈ weightSpace R M μ)
    (hE1 : E R 1 v = 0) : v = 0 := by
  let m : ℕ := (-μ).toNat
  have hm_pos : 1 ≤ m := by omega
  have hm_lt : m < p := by omega
  have hμ_eq : μ = -(m : ℤ) := by omega
  let r : ℕ := (p - m) / 2 + 1
  have hr_pos : 1 ≤ r := by omega
  have hE_zero : ∀ s : ℕ, 1 ≤ s → E R s v = 0 := fun s hs => by
    by_cases hsp : s < p
    · have hu := Ring.isUnit_natCast_of_not_dvd (R := R) (Nat.not_dvd_of_pos_of_lt hs hsp)
      have hmul := LinearMap.congr_fun (DistSl2Module.E_mul (R := R) (M := M) (s - 1) 1) v
      rw [Module.End.mul_apply, hE1, map_zero, LinearMap.smul_apply, Nat.choose_succ_self_right,
        Nat.sub_add_cancel hs, ← Nat.cast_smul_eq_nsmul R] at hmul
      obtain ⟨u, hu'⟩ := hu
      rw [← hu', ← Units.smul_def] at hmul
      simpa using congrArg (u⁻¹ • ·) hmul.symm
    · exact hB.eq_zero_of_mem (DistSl2Module.E_mapsTo (R := R) s μ v hv)
        (lt_abs.mpr (Or.inl (by omega)))
  have hF_zero : F R r v = 0 :=
    hB.eq_zero_of_mem (DistSl2Module.F_mapsTo (R := R) r μ v hv)
      (lt_abs.mpr (Or.inr (by omega)))
  have hEF := DistSl2Module.E_F_comm (R := R) r r μ v hv
  rw [hF_zero, map_zero, min_self] at hEF
  have hsingle : ∑ j ∈ Finset.range (r + 1),
      Ring.choose (μ + (r : ℤ) - (r : ℤ)) j • F R (r - j) (E R (r - j) v) =
      Ring.choose μ r • v := by
    rw [Finset.sum_eq_single r]
    · simp
    · intro j hj hne
      have hpos : 1 ≤ r - j := by
        rw [Finset.mem_range] at hj
        omega
      rw [hE_zero (r - j) hpos, map_zero, smul_zero]
    · intro hr'
      exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self r)) hr'
  rw [hsingle, ← Int.cast_smul_eq_zsmul R, hμ_eq, Ring.choose_neg,
    show (m : ℤ) + (r : ℤ) - 1 = ((m + r - 1 : ℕ) : ℤ) by omega,
    Ring.choose_natCast, Units.smul_def, smul_eq_mul, Int.cast_mul, Int.cast_natCast] at hEF
  have hmr_lt : m + r - 1 < p := by omega
  have hr_le : r ≤ m + r - 1 := by omega
  have hchoose_unit : IsUnit (((m + r - 1).choose r : ℕ) : R) :=
    isUnit_of_dvd_unit (Nat.cast_dvd_cast ⟨r.factorial * (m + r - 1 - r).factorial, by
      rw [← mul_assoc, Nat.choose_mul_factorial_mul_factorial hr_le]⟩)
      (Ring.isUnit_factorial_of_lt hmr_lt)
  have hsign_unit : IsUnit ((((r : ℤ).negOnePow : ℤ) : R)) :=
    (r : ℤ).negOnePow.isUnit.map (Int.castRingHom R)
  obtain ⟨u, hu⟩ := hsign_unit.mul hchoose_unit
  rw [← hu, ← Units.smul_def] at hEF
  simpa using congrArg (u⁻¹ • ·) hEF.symm

/-- On `weightSpace R M μ`, `E 1 v = 0` forces `aeval (casimir R) (casimirPoly R p) v = 0`. -/
theorem aeval_casimirPoly_eq_zero_of_E_one_eq_zero (hp : p ≠ 2) (hB : HasWeightBound R M p)
    (hpar : HasWeightParity R M p) {μ : ℤ} {v : M} (hv : v ∈ weightSpace R M μ)
    (hE1 : E R 1 v = 0) : aeval (casimir R (M := M)) (casimirPoly R p) v = 0 := by
  obtain ⟨hp3, hpodd⟩ := odd_prime_bounds hp
  by_cases hgt : (p : ℤ) < |μ|
  · rw [hB.eq_zero_of_mem hv hgt, map_zero]
  by_cases hparμ : μ % 2 ≠ (p : ℤ) % 2
  · have h0 : v = 0 := (_root_.Submodule.mem_bot R).mp (hpar μ hparμ ▸ hv)
    rw [h0, map_zero]
  push Not at hgt hparμ
  have hbounds := abs_le.mp hgt
  have hcas : casimir R v = ((((μ + 1) ^ 2 : ℤ) : R)) • v := by
    rw [casimir_apply_of_mem hv, hE1, map_zero, smul_zero, zero_add, Int.cast_smul_eq_zsmul]
  have hkill : ∀ k ∈ Finset.Icc 1 ((p - 1) / 2),
      ((((μ + 1) ^ 2 : ℤ) : R)) = (((2 * k - 1) ^ 2 : ℕ) : R) →
      aeval (casimir R (M := M)) (casimirPoly R p) v = 0 := by
    intro k hk heig
    unfold casimirPoly
    rw [← Finset.mul_prod_erase _ _ hk, mul_comm, map_mul, Module.End.mul_apply,
      show X - C ((((2 * k - 1) ^ 2 : ℕ) : R)) = (X - C ((((2 * k - 1) ^ 2 : ℕ) : R))) ^ 1 from
        (pow_one _).symm, Module.End.aeval_X_sub_C_pow, pow_one, LinearMap.sub_apply,
      LinearMap.smul_apply, Module.End.one_apply, hcas, heig, sub_self, map_zero]
  have h1mem : 1 ∈ Finset.Icc 1 ((p - 1) / 2) := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
  by_cases hneg : μ < 0
  · by_cases hbot : μ = -(p : ℤ)
    · refine hkill 1 h1mem ?_
      rw [hbot]
      push_cast
      rw [CharP.cast_eq_zero R p]
      ring
    · rw [eq_zero_of_E_one_eq_zero_of_neg hB (by omega) hneg hv hE1, map_zero]
  · by_cases htop : μ = (p : ℤ)
    · refine hkill 1 h1mem ?_
      rw [htop]
      push_cast
      rw [CharP.cast_eq_zero R p]
      ring
    · let k : ℕ := (p - μ.toNat) / 2
      have hk_mem : k ∈ Finset.Icc 1 ((p - 1) / 2) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      exact hkill k hk_mem (cast_add_one_sq_eq_of_add_two_mul (Finset.mem_Icc.mp hk_mem).1
        (by omega))

/-- Under `HasWeightBound R M p` and odd weight parity, `casimir R` is annihilated by
`∏ k ∈ Icc 1 ((p - 1) / 2), (X - C ((2 * k - 1) ^ 2)) ^ p`. -/
theorem aeval_casimir_prod_pow_eq_zero (hp : p ≠ 2) (hB : HasWeightBound R M p)
    (hpar : HasWeightParity R M p) :
    aeval (casimir R (M := M))
      (∏ k ∈ Finset.Icc 1 ((p - 1) / 2), (X - C ((((2 * k - 1) ^ 2 : ℕ) : R))) ^ p) = 0 := by
  have hstep : ∀ m : ℕ, ∀ μ : ℤ, ∀ v ∈ weightSpace R M μ,
      ((E R 1) ^ m) v = 0 → aeval (casimir R (M := M)) (casimirPoly R p ^ m) v = 0 := by
    intro m
    induction m with
    | zero =>
      intro _ v _ h0
      have hv0 : v = 0 := by simpa using h0
      rw [hv0, map_zero]
    | succ n ih =>
      intro μ v hv hn1
      have hw : E R 1 v ∈ weightSpace R M (μ + 2 * (1 : ℕ)) :=
        DistSl2Module.E_mapsTo (R := R) 1 μ v hv
      have hwn : ((E R 1) ^ n) (E R 1 v) = 0 := by
        simpa [pow_succ, Module.End.mul_apply] using hn1
      have hQn := ih _ (E R 1 v) hw hwn
      have hE_comm : E R 1 (aeval (casimir R (M := M)) (casimirPoly R p ^ n) v) = 0 := by
        have hc := LinearMap.congr_fun
          (Commute.aeval_left (casimir_comm_E (R := R) (M := M) 1) (casimirPoly R p ^ n)).eq v
        rw [Module.End.mul_apply, Module.End.mul_apply, hQn] at hc
        exact hc.symm
      have hwt_mem : aeval (casimir R (M := M)) (casimirPoly R p ^ n) v ∈ weightSpace R M μ := by
        have hc := LinearMap.congr_fun
          (Commute.aeval_left (casimir_comm_weightProj (R := R) (M := M) μ)
            (casimirPoly R p ^ n)).eq v
        rw [Module.End.mul_apply, Module.End.mul_apply, weightProj_apply_of_mem hv] at hc
        exact hc ▸ weightProj_mem μ _
      rw [pow_succ', map_mul, Module.End.mul_apply]
      exact aeval_casimirPoly_eq_zero_of_E_one_eq_zero hp hB hpar hwt_mem hE_comm
  rw [Finset.prod_pow]
  change aeval (casimir R (M := M)) (casimirPoly R p ^ p) = 0
  exact linearMap_ext_of_weightSpace fun μ v hv => hstep p μ v hv (by
    rw [E_one_pow_charP (R := R) (M := M) (p := p), LinearMap.zero_apply])

/-- Ring-level generalized eigenspace primary decomposition of `casimir R` on `[-p, p]`. -/
theorem casimir_isInternal_blocks (hp : p ≠ 2) (hB : HasWeightBound R M p)
    (hpar : HasWeightParity R M p) :
    DirectSum.IsInternal (fun k : Finset.Icc 1 ((p - 1) / 2) =>
      (casimir R (M := M)).maxGenEigenspace ((((2 * k.1 - 1) ^ 2 : ℕ) : R))) :=
  Module.End.isInternal_maxGenEigenspace_of_prod_pow_eq_zero (casimir R (M := M))
    (casimirEig_pairwise_isUnit hp) (aeval_casimir_prod_pow_eq_zero hp hB hpar)

omit [Fact p.Prime] in
/-- `casimir R` acts as the identity on `weightSpace R M p` under `HasWeightBound R M p`. -/
theorem casimir_apply_top_eq_self (hB : HasWeightBound R M p) {v : M}
    (hv : v ∈ weightSpace R M (p : ℤ)) : casimir R v = v := by
  have hE1 : E R 1 v = 0 :=
    hB.eq_zero_of_mem (DistSl2Module.E_mapsTo (R := R) 1 (p : ℤ) v hv)
      (lt_abs.mpr (Or.inl (by omega)))
  rw [casimir_apply_of_mem hv, hE1, map_zero, smul_zero, zero_add, ← Int.cast_smul_eq_zsmul R]
  have h1 : ((((p : ℤ) + 1) ^ 2 : ℤ) : R) = 1 := by
    push_cast
    rw [CharP.cast_eq_zero R p]
    ring
  rw [h1, one_smul]

omit [Fact p.Prime] in
/-- `casimir R` acts as the identity on `weightSpace R M (-p)` under `HasWeightBound R M p`. -/
theorem casimir_apply_neg_top_eq_self (hB : HasWeightBound R M p) {v : M}
    (hv : v ∈ weightSpace R M (-(p : ℤ))) : casimir R v = v := by
  apply (DualOp.equiv R M).injective
  have hdual := LinearMap.congr_fun (casimir_dualOp_comp (R := R) (M := M)) v
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at hdual
  rw [← hdual]
  exact casimir_apply_top_eq_self (M := DualOp M) (DualOp.hasWeightBound hB) ⟨v, hv, rfl⟩

omit [Fact p.Prime] in
/-- Both top weight spaces `±p` lie inside the principal Casimir block `maxGenEigenspace 1`. -/
theorem weightSpace_top_le_principal (hB : HasWeightBound R M p) :
    weightSpace R M (p : ℤ) ≤ (casimir R (M := M)).maxGenEigenspace (1 : R) ∧
      weightSpace R M (-(p : ℤ)) ≤ (casimir R (M := M)).maxGenEigenspace (1 : R) := by
  refine ⟨fun v hv => (Module.End.mem_maxGenEigenspace _ _ _).mpr ⟨1, ?_⟩,
    fun v hv => (Module.End.mem_maxGenEigenspace _ _ _).mpr ⟨1, ?_⟩⟩
  · simp [casimir_apply_top_eq_self hB hv]
  · simp [casimir_apply_neg_top_eq_self hB hv]

/-- Ring-level isotypic structure of every non-principal Casimir block `2 ≤ k ≤ (p - 1) / 2`. -/
theorem casimir_block_isotypic (hp : p ≠ 2) (hB : HasWeightBound R M p)
    (hpar : HasWeightParity R M p) {k : ℕ} (hk : 2 ≤ k) (hkle : k ≤ (p - 1) / 2) :
    let Bk := DistSl2.Submodule.maxGenEigenspace (R := R) (M := M) casimir_isHom
      ((((2 * k - 1) ^ 2 : ℕ) : R))
    Nonempty (IsotypicEquiv R Bk
      (weightSpace R Bk ((p - 2 * k : ℕ) : ℤ)) (StandardModule R (p - 2 * k))) := by
  intro Bk
  let ck : R := (((2 * k - 1) ^ 2 : ℕ) : R)
  have hpair := casimirEig_pairwise_isUnit (R := R) hp
  have hk_mem : k ∈ Finset.Icc 1 ((p - 1) / 2) := Finset.mem_Icc.mpr ⟨by omega, hkle⟩
  have h1_mem : 1 ∈ Finset.Icc 1 ((p - 1) / 2) := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
  have hBk_bound : HasWeightBound R Bk (p - 1) := fun μ hμ => eq_bot_iff.mpr fun x hx => by
    apply Subtype.ext
    by_cases hgt : (p : ℤ) < |μ|
    · exact hB.eq_zero_of_mem hx hgt
    · have habs : |μ| = (p : ℤ) := by omega
      have hcas_x : casimir R x.1 = (1 : R) • x.1 := by
        rw [one_smul]
        rcases eq_or_eq_neg_of_abs_eq habs with rfl | rfl
        · exact casimir_apply_top_eq_self hB hx
        · exact casimir_apply_neg_top_eq_self hB hx
      obtain ⟨n, hn⟩ := (Module.End.mem_maxGenEigenspace (casimir R (M := M)) ck x.1).mp x.2
      have h1k : IsUnit ((1 : R) - ck) := by
        simpa [ck] using hpair h1_mem hk_mem (by omega)
      exact eq_zero_of_apply_smul_of_sub_pow_eq_zero h1k hcas_x hn
  have hunit_fact : IsUnit (((p - 1).factorial : ℕ) : R) :=
    Ring.isUnit_factorial_of_lt (Nat.sub_lt (Fact.out : p.Prime).pos Nat.one_pos)
  obtain ⟨U, hUint, hUiso, hUpar⟩ := exists_isInternal_isotypic_of_weightBound hBk_bound hunit_fact
  let a₀ : Fin (p - 1 + 1) := ⟨p - 2 * k, by omega⟩
  have hUbot : ∀ a : Fin (p - 1 + 1), a ≠ a₀ → (U a).toSubmodule = ⊥ := fun a hne => by
    by_cases hmod : (a.1 : ℤ) % 2 ≠ (p : ℤ) % 2
    · exact hUpar p (Bk.hasWeightParity hpar) a hmod
    · push Not at hmod
      have hpodd : p % 2 = 1 := ((Fact.out : p.Prime).eq_two_or_odd).resolve_left hp
      let j : ℕ := (p - a.1) / 2
      have hj_mem : j ∈ Finset.Icc 1 ((p - 1) / 2) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have hjk : j ≠ k := fun h => hne (Fin.ext (by dsimp [a₀]; omega))
      obtain ⟨ea⟩ := hUiso a
      refine eq_bot_iff.mpr fun x hx => (_root_.Submodule.mem_bot R).mpr ?_
      let y : U a := ⟨x, hx⟩
      have hcas_y : casimir R (M := U a) y = ((((2 * j - 1) ^ 2 : ℕ) : R)) • y := by
        apply ea.toLinearEquiv.injective
        have hc := LinearMap.congr_fun ea.map_casimir y
        simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at hc
        rw [hc, StandardModule.casimir_eq, ← Int.cast_smul_eq_zsmul R, LinearMap.lTensor_smul,
          LinearMap.lTensor_id, LinearMap.smul_apply, LinearMap.id_apply, map_smul]
        congr 1
        simpa using cast_add_one_sq_eq_of_add_two_mul (R := R) (p := p) (a := (a.1 : ℤ))
          (Finset.mem_Icc.mp hj_mem).1 (by omega)
      obtain ⟨n, hn⟩ := (Module.End.mem_maxGenEigenspace (casimir R (M := M)) ck x.1).mp x.2
      have hpow_y : ((casimir R (M := U a) - ck • 1) ^ n) y = 0 := by
        apply Subtype.ext
        apply Subtype.ext
        rw [(U a).casimir_sub_smul_pow_coe ck n y, Bk.casimir_sub_smul_pow_coe ck n x]
        exact hn
      exact congrArg Subtype.val
        (eq_zero_of_apply_smul_of_sub_pow_eq_zero (hpair hj_mem hk_mem hjk) hcas_y hpow_y)
  have hUtop : (U a₀).toSubmodule = ⊤ := by
    have hsup := (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).mp hUint |>.2
    rw [← hsup]
    refine le_antisymm (le_iSup (fun a => (U a).toSubmodule) a₀) (iSup_le fun a => ?_)
    rcases eq_or_ne a a₀ with rfl | hne
    · exact le_rfl
    · rw [hUbot a hne]
      exact bot_le
  obtain ⟨ea₀⟩ := hUiso a₀
  let eA : U a₀ ≃ₗ[R] Bk := LinearEquiv.ofLinearMap
    { toFun := fun x => x.1, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    { toFun := fun x => ⟨x, show x ∈ (U a₀).toSubmodule from hUtop ▸ trivial⟩
      map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    (LinearMap.ext fun _ => rfl) (LinearMap.ext fun _ => rfl)
  let eV : weightSpace R (U a₀) (a₀.1 : ℤ) ≃ₗ[R] weightSpace R Bk ((p - 2 * k : ℕ) : ℤ) :=
    Submodule.weightSpaceEquivOfLe (S := U a₀) (μ := ((p - 2 * k : ℕ) : ℤ))
      (fun x _ => hUtop ▸ trivial)
  exact ⟨isotypicEquiv_transport eA eV ea₀
    ⟨fun μ => LinearMap.ext fun x => (U a₀).coe_weightProj μ x, fun _ => rfl, fun _ => rfl⟩⟩

/-- The `k`-th Casimir generalized eigenspace `DistSl2.Submodule` for eigenvalue `(2k - 1)^2`. -/
noncomputable abbrev casimirBlock (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M]
    [DistSl2Module R M] (k : ℕ) : DistSl2.Submodule R M :=
  DistSl2.Submodule.maxGenEigenspace (R := R) (M := M) casimir_isHom ((((2 * k - 1) ^ 2 : ℕ) : R))

/-- Ring-level product equivalence decomposing `M` into its Casimir blocks `1 ≤ k ≤ (p - 1) / 2`. -/
noncomputable def casimirBlockPiEquiv (hp : p ≠ 2) (hB : HasWeightBound R M p)
    (hpar : HasWeightParity R M p) :
    M ≃ₗ[R] ∀ k : Finset.Icc 1 ((p - 1) / 2), casimirBlock R M k.1 := by
  classical
  exact (LinearEquiv.ofBijective
    (DirectSum.coeLinearMap fun k : Finset.Icc 1 ((p - 1) / 2) =>
      (casimirBlock R M k.1).toSubmodule)
    (casimir_isInternal_blocks (R := R) (M := M) hp hB hpar)).symm.trans
    (DirectSum.linearEquivFunOnFintype R _ _)

theorem casimirBlockPiEquiv_intertwine (hp : p ≠ 2) (hB : HasWeightBound R M p)
    (hpar : HasWeightParity R M p) {T : Module.End R M}
    (Tk : ∀ k : Finset.Icc 1 ((p - 1) / 2), Module.End R (casimirBlock R M k.1))
    (hTk : ∀ k x, (Tk k x).1 = T x.1) :
    (casimirBlockPiEquiv hp hB hpar).toLinearMap ∘ₗ T =
      LinearMap.piMap Tk ∘ₗ (casimirBlockPiEquiv hp hB hpar).toLinearMap := by
  classical
  let eF := DirectSum.linearEquivFunOnFintype R (Finset.Icc 1 ((p - 1) / 2))
    fun k => ↥(casimirBlock R M k.1).toSubmodule
  have hsymm : (casimirBlockPiEquiv hp hB hpar).symm.toLinearMap ∘ₗ LinearMap.piMap Tk =
      T ∘ₗ (casimirBlockPiEquiv hp hB hpar).symm.toLinearMap := LinearMap.ext fun f => by
    obtain ⟨z, rfl⟩ := eF.surjective f
    induction z using DirectSum.induction_on with
    | zero => simp [map_zero]
    | of k x =>
      have h1 : LinearMap.piMap Tk (eF (DirectSum.of _ k x)) =
          eF (DirectSum.of _ k (Tk k x)) :=
        funext fun j => by
          by_cases hkj : k = j
          · subst hkj; simp [eF]
          · simp [eF, DirectSum.of_eq_of_ne k j _ (Ne.symm hkj)]
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, h1, casimirBlockPiEquiv,
        LinearEquiv.trans_symm, LinearEquiv.symm_symm, LinearEquiv.trans_apply]
      change (LinearEquiv.ofBijective _ _) (eF.symm (eF (DirectSum.of _ k (Tk k x)))) =
        T ((LinearEquiv.ofBijective _ _) (eF.symm (eF (DirectSum.of _ k x))))
      rw [eF.symm_apply_apply, eF.symm_apply_apply]
      change DirectSum.coeLinearMap (fun j : Finset.Icc 1 ((p - 1) / 2) =>
          (casimirBlock R M j.1).toSubmodule) (DirectSum.of _ k (Tk k x)) =
        T (DirectSum.coeLinearMap (fun j : Finset.Icc 1 ((p - 1) / 2) =>
          (casimirBlock R M j.1).toSubmodule) (DirectSum.of _ k x))
      rw [DirectSum.coeLinearMap_of, DirectSum.coeLinearMap_of]
      exact hTk k x
    | add z₁ z₂ h₁ h₂ =>
      simp only [map_add] at h₁ h₂ ⊢
      exact congrArg₂ (· + ·) h₁ h₂
  refine LinearMap.ext fun x => (casimirBlockPiEquiv hp hB hpar).symm.injective ?_
  simpa using (LinearMap.congr_fun hsymm (casimirBlockPiEquiv hp hB hpar x)).symm

theorem casimirBlockPiEquiv_unipNilp (hp : p ≠ 2) (hB : HasWeightBound R M p)
    (hpar : HasWeightParity R M p) :
    (casimirBlockPiEquiv hp hB hpar).toLinearMap ∘ₗ unipNilp R (M := M) =
      LinearMap.piMap (fun k : Finset.Icc 1 ((p - 1) / 2) =>
        unipNilp R (M := casimirBlock R M k.1)) ∘ₗ (casimirBlockPiEquiv hp hB hpar).toLinearMap :=
  casimirBlockPiEquiv_intertwine hp hB hpar _ fun k x =>
    LinearMap.congr_fun ((casimirBlock R M k.1).subtype_isHom.map_unipNilp
      ((casimirBlock R M k.1).hasWeightBound hB) hB) x

/-- Restriction of an equivariant endomorphism `T` to any `T`-invariant `DistSl2.Submodule S`. -/
theorem IsHom.restrict_submodule {S : DistSl2.Submodule R M} {T : Module.End R M} (hT : IsHom R T)
    (hS : ∀ x ∈ S.toSubmodule, T x ∈ S.toSubmodule) :
    IsHom R (show Module.End R S from T.restrict hS) :=
  ⟨fun μ => LinearMap.ext fun x => Subtype.ext <| by
      change T (weightProj R μ x).1 = (weightProj R μ (⟨T x.1, hS x.1 x.2⟩ : S)).1
      rw [S.coe_weightProj, S.coe_weightProj]
      exact LinearMap.congr_fun (hT.map_weightProj μ) x.1,
    fun r => LinearMap.ext fun x => Subtype.ext (LinearMap.congr_fun (hT.map_E r) x.1),
    fun r => LinearMap.ext fun x => Subtype.ext (LinearMap.congr_fun (hT.map_F r) x.1)⟩

/-- Restriction of an equivariant endomorphism `T` to `casimirBlock R M k`. -/
noncomputable def IsHom.restrictCasimirBlock {T : Module.End R M} (hT : IsHom R T) (k : ℕ) :
    Module.End R (casimirBlock R M k) :=
  T.restrict fun _ hx => Module.End.mapsTo_maxGenEigenspace_of_comm hT.map_casimir.symm _ hx

theorem IsHom.restrictCasimirBlock_isHom {T : Module.End R M} (hT : IsHom R T) (k : ℕ) :
    IsHom R (hT.restrictCasimirBlock k) :=
  hT.restrict_submodule (S := casimirBlock R M k) _

end CasimirPrimary

end DistSl2
