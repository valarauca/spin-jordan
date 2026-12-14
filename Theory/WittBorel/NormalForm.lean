/-
Copyright (c) 2026 Spin-Jordan Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Core.AltSubspaceBridge
import ForMathlib.LinearAlgebra.CyclicModule.RegularNorm
import ForMathlib.RingTheory.MvPolynomial.SymPowerSumIdeal
import Theory.WittBorel.Exterior2PGluing

/-!
# Symmetric-Invariant Normal Form and Theorem 2 for `⋀^p(J_{2p}) - 1`

Characteristic-free symmetric-invariant normal form over `[CommRing R]` and `[Fintype σ]` via the
squarefree coefficient invariant (no Artin–Hasse): `eliminate_inSymPowerSumIdeal`,
`eliminate_hom_multiple`, `normalForm_of_single_exception`, `normalForm_of_order_two`,
`normalForm_rescale` (`2 ≤ m`), `unipSym_symJordanEquiv_of_isUnit_factorial`,
`unipSym_symJordanEquiv`, and Theorem 2 `blockCount_exterior_unip_two_mul_prime_top` (`p ≥ 2`).
-/

namespace Theory.WittBorel

open Core LinearMap Module.End MvPolynomial

/-- Base normal-form operator `e_1 + lam • e_m` in `symmetricSubalgebra σ R`. -/
noncomputable abbrev baseSym (σ R : Type*) [Fintype σ] [CommSemiring R] (m : ℕ) (lam : R) :=
  esymmSym σ R 1 + lam • esymmSym σ R m

/-- Exterior power `⋀[R]^a (Fin d → R)` as an `R`-module. -/
abbrev ExtSpace (R : Type*) [CommRing R] (a d : ℕ) := ↥(⋀[R]^a (Fin d → R))

section Elimination

variable {σ R : Type*} [Fintype σ] [DecidableEq σ] [CommRing R]

/-- Characteristic-free degree-`N` elimination of `r ∈ InSymPowerSumIdeal N` (`2 ≤ N`) against
any `h` with `HasOrderGe 2 h.1`, preserving squarefree `mp`-coefficients (`SqfCoeffCongr`). -/
theorem eliminate_inSymPowerSumIdeal (d : ℕ) {N : ℕ} (hN : 2 ≤ N)
    {r : MvPolynomial σ R} (hr : InSymPowerSumIdeal N r)
    (h : symmetricSubalgebra σ R) (hh : HasOrderGe 2 h.1) :
    ∃ g' : symmetricSubalgebra σ R,
      HasOrderGe (N + 1) g'.1 ∧
      SymJordanEquiv d (esymmSym σ R 1 + ⟨r, hr.isSymmetric⟩ + h) (esymmSym σ R 1 + h + g') ∧
      SqfCoeffCongr (esymmSym σ R 1 + h + g').1 (esymmSym σ R 1 + ⟨r, hr.isSymmetric⟩ + h).1 := by
  let e1 := esymmSym σ R 1
  have he1_ord : HasOrderGe 1 e1.1 := HasOrderGe.of_isHomogeneous (isHomogeneous_esymm σ R 1)
  induction hr generalizing h with
  | zero =>
    have h0 : (⟨(0 : MvPolynomial σ R), fun _ => map_zero _⟩ : symmetricSubalgebra σ R) = 0 := rfl
    exact ⟨0, HasOrderGe.zero _, by simpa [h0] using SymJordanEquiv.refl d (e1 + h),
      fun _ _ => by simp [h0]⟩
  | @add r₁ r₂ hr₁ hr₂ ih₁ ih₂ =>
    let r₁S : symmetricSubalgebra σ R := ⟨r₁, hr₁.isSymmetric⟩
    let r₂S : symmetricSubalgebra σ R := ⟨r₂, hr₂.isSymmetric⟩
    obtain ⟨g₁, hg₁, heq₁, hdvd₁⟩ := ih₁ (r₂S + h) ((hr₂.hasOrderGe.mono hN).add hh)
    obtain ⟨g₂, hg₂, heq₂, hdvd₂⟩ := ih₂ (h + g₁) (hh.add (hg₁.mono (by omega)))
    have hsrc : e1 + ⟨r₁ + r₂, hr₁.isSymmetric.add hr₂.isSymmetric⟩ + h = e1 + r₁S + (r₂S + h) :=
      Subtype.ext (by simp [r₁S, r₂S, add_assoc])
    have hmid : e1 + (r₂S + h) + g₁ = e1 + r₂S + (h + g₁) := by ring
    have hdst : e1 + (h + g₁) + g₂ = e1 + h + (g₁ + g₂) := by ring
    refine ⟨g₁ + g₂, hg₁.add hg₂, hsrc ▸ hdst ▸ heq₁.trans (hmid ▸ heq₂), fun hsqf hchoose => ?_⟩
    have hadd := dvd_add (hmid ▸ hdvd₂ hsqf hchoose) (hdvd₁ hsqf hchoose)
    rwa [sub_add_sub_cancel, ← hsrc, hdst] at hadd
  | @term k hk hkN s hsym hhom =>
    let sS : symmetricSubalgebra σ R := ⟨s, hsym⟩
    let rS : symmetricSubalgebra σ R := ⟨s * psum σ R k, hsym.mul (psum_isSymmetric σ R k)⟩
    let src : symmetricSubalgebra σ R := e1 + rS + h
    have hs_ord : HasOrderGe (N - k) s := HasOrderGe.of_isHomogeneous hhom
    have hrS_ord : HasOrderGe N rS.1 :=
      (hs_ord.mul (HasOrderGe.of_isHomogeneous (isHomogeneous_psum σ R k))).mono (by omega)
    have hsrc_ord : HasOrderGe 1 src.1 :=
      (he1_ord.add (hrS_ord.mono (by omega))).add (hh.mono (by omega))
    by_cases hk1 : k = 1
    · subst hk1
      let g' : symmetricSubalgebra σ R := -(sS * (sS * e1)) - sS * h
      have hprod : (1 - sS) * src = e1 + h + g' := Subtype.ext <| by
        change (1 - s) * (esymm σ R 1 + s * psum σ R 1 + h.1) =
          esymm σ R 1 + h.1 + (-(s * (s * esymm σ R 1)) - s * h.1)
        rw [show psum σ R 1 = esymm σ R 1 by simp [psum, esymm_one]]
        ring
      have heq_sym := (SymJordanEquiv.mul_unit d (1 - sS)
        ((hs_ord.coeff_zero_one_sub (by omega)) ▸ isUnit_one) src).symm
      rw [hprod] at heq_sym
      refine ⟨g', ((hs_ord.mul (hs_ord.mul he1_ord)).mono (by omega)).neg.sub
          ((hs_ord.mul hh).mono (by omega)), heq_sym, fun hsqf hchoose => ?_⟩
      rw [← lcoeff_apply, ← lcoeff_apply, ← map_sub, show (e1 + h + g').1 - src.1 = -(s * src.1) by
          rw [← hprod]
          change (1 - s) * src.1 - src.1 = -(s * src.1)
          ring, map_neg, lcoeff_apply]
      exact dvd_neg.mpr (dvd_coeff_mul_of_isSymmetric_squarefree hsym src.2
        (hs_ord.coeff_zero (by omega)) (hsrc_ord.coeff_zero le_rfl) hsqf hchoose)
    · let q : σ → MvPolynomial σ R := fun i => -(s * (X i : MvPolynomial σ R) ^ (k - 2))
      have hhsub_eq (i : σ) : X i * q i = -(s * (X i : MvPolynomial σ R) ^ (k - 1)) := by
        simp only [q, mul_neg, mul_left_comm, ← pow_succ', show k - 2 + 1 = k - 1 by omega]
      have hhsub_ord (i : σ) : HasOrderGe (N - 1) (X i * q i) :=
        hhsub_eq i ▸ ((hs_ord.mul (by simpa using (HasOrderGe.X (R := R) i).pow (k - 1))).mono
          (by omega)).neg
      let U : UnitEquivSubst R σ :=
        ⟨fun i => 1 + X i * q i, fun i => (hhsub_ord i).coeff_zero_one_add (by omega) ▸ isUnit_one,
         fun τ i => by
           simp only [hhsub_eq, map_add, map_one, map_neg, map_mul, map_pow, rename_X, hsym τ]⟩
      have he1_sub : substHom U.toFun (esymm σ R 1) = esymm σ R 1 - s * psum σ R k := by
        rw [esymm_one, psum, map_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ => by
          rw [substHom_X, show U.toFun i = 1 + X i * q i from rfl, hhsub_eq i]
          linear_combination -s * (by rw [← pow_succ', show k - 1 + 1 = k by omega] :
            (X i : MvPolynomial σ R) * X i ^ (k - 1) = X i ^ k)
      let S := substSym U.toFun U.perm_equiv
      let g' : symmetricSubalgebra σ R := (S rS - rS) + (S h - h)
      have hsubst_eq : S src = e1 + h + g' := Subtype.ext <| by
        change substHom U.toFun (esymm σ R 1 + rS.1 + h.1) =
          esymm σ R 1 + h.1 + ((substHom U.toFun rS.1 - rS.1) + (substHom U.toFun h.1 - h.1))
        rw [map_add, map_add, he1_sub]
        ring
      have hsym := (SymJordanEquiv.equivSubst d U src).symm
      rw [hsubst_eq] at hsym
      refine ⟨g', ((hasOrderGe_substHom_one_add_sub _ hhsub_ord hrS_ord).mono (by omega)).add
          ((hasOrderGe_substHom_one_add_sub _ hhsub_ord hh).mono (by omega)), hsym,
        fun hsqf _ => ?_⟩
      rw [← hsubst_eq, show (S src).1.coeff _ = src.1.coeff _ by
        simpa [S, U, substSym_coe, pow_one] using coeff_substHom_one_add_X_pow_mul (r := 1) q src.1
          hsqf, sub_self]
      exact dvd_zero _

/-- Characteristic-free elimination of `τ * b` (`m + 1 ≤ N`, `2 ≤ m`, `b` homogeneous of degree `m`)
against `e_1 + lam • b` (`IsUnit lam`) under middle-binomial vanishing of `m`. -/
theorem eliminate_hom_multiple (d : ℕ) {m N : ℕ} (hm : 2 ≤ m) (hN : m + 1 ≤ N)
    (hchoose : ∀ j, 0 < j → j < m → (m.choose j : R) = 0)
    {lam : R} (hlam : IsUnit lam) (b τ g : symmetricSubalgebra σ R)
    (hb : b.1.IsHomogeneous m) (hτ : HasOrderGe (N - m) τ.1) (hg : HasOrderGe (N + 1) g.1) :
    ∃ g' : symmetricSubalgebra σ R,
      HasOrderGe (N + 1) g'.1 ∧
      SymJordanEquiv d (esymmSym σ R 1 + lam • b + τ * b + g)
        (esymmSym σ R 1 + lam • b + g') := by
  let e1 := esymmSym σ R 1
  let τ' : symmetricSubalgebra σ R := (-((hlam.unit⁻¹ : Rˣ) : R)) • τ
  have hτ'_ord : HasOrderGe (N - m) τ'.1 := hτ.smul _
  have hτ'_mul : τ' * (lam • b) = -(τ * b) := by
    change (-((hlam.unit⁻¹ : Rˣ) : R) • τ) * ((hlam.unit : R) • b) = -(τ * b)
    rw [smul_mul_smul_comm, neg_mul, Units.inv_mul, neg_one_smul]
  let s : symmetricSubalgebra σ R := 1 + (-τ')
  let tail (k M : ℕ) : symmetricSubalgebra σ R := ∑ j ∈ Finset.range M, τ' ^ (j + k)
  let v := tail 0 (N + 1)
  have htail_ord (k M : ℕ) : HasOrderGe (k * (N - m)) (tail k M).1 := by
    simpa [tail, AddSubmonoidClass.coe_finsetSum] using HasOrderGe.sum (Finset.range M)
      (fun j => τ'.1 ^ (j + k)) fun j _ =>
        (hτ'_ord.pow (j + k)).mono (Nat.mul_le_mul_right _ (Nat.le_add_left k j))
  have hv₁ : v = 1 + tail 1 N := by
    simpa [v, tail, add_comm] using Finset.sum_range_succ' (fun j => τ' ^ j) N
  have hv₂ : v = 1 + τ' + tail 2 (N - 1) := by
    rw [hv₁, add_assoc]
    congr 1
    dsimp only [tail]
    conv_lhs => rw [show N = (N - 1) + 1 by omega]
    rw [Finset.sum_range_succ', zero_add, pow_one, add_comm]
  let U : UnitEquivSubst R σ :=
    ⟨fun _ => s.1, fun _ => (hτ'_ord.neg.coeff_zero_one_add (by omega)) ▸ isUnit_one,
     fun τ₀ _ => s.2 τ₀⟩
  let S := substSym U.toFun U.perm_equiv
  let src := e1 + lam • b + τ * b + g
  let g' : symmetricSubalgebra σ R :=
    -(τ' ^ (N + 1) * e1) + tail 2 (N - 1) * (lam • b) + v * ((-τ') ^ m * (lam • b)) +
      tail 1 N * (τ * b) + v * (S (τ * b) - τ * b) + v * S g
  have heq : v * S src = e1 + lam • b + g' := by
    have hsm : s ^ m = 1 + (-τ') ^ m := by
      simpa [one_pow] using add_pow_eq_add_pow_of_choose_eq_zero (R := R)
        (B := symmetricSubalgebra σ R) (by omega : m ≠ 0) hchoose 1 (-τ')
    have hsub (x : symmetricSubalgebra σ R) {k : ℕ} (hx : x.1.IsHomogeneous k) : S x = s ^ k * x :=
      Subtype.ext (by simpa [S, U, substSym_coe] using substHom_const_of_isHomogeneous s.1 hx)
    simp only [src, map_add, map_smul, hsub e1 (isHomogeneous_esymm σ R 1),
      hsub b hb, pow_one, ← mul_smul_comm, hsm]
    dsimp only [g']
    have hgeom : v * s = 1 - τ' ^ (N + 1) := by
      simpa [v, tail, s, ← sub_eq_add_neg] using geom_sum_mul_neg τ' (N + 1)
    linear_combination e1 * hgeom + (lam • b) * hv₂ + hτ'_mul + (τ * b) * hv₁
  have hb_ord : HasOrderGe m b.1 := HasOrderGe.of_isHomogeneous hb
  have htb_ord : HasOrderGe N (τ * b).1 := (hτ.mul hb_ord).mono (by omega)
  have hsym := (SymJordanEquiv.of_mul_subst v
    (hv₁ ▸ (htail_ord 1 N).coeff_zero_one_add (by omega) ▸ isUnit_one) U
    (SymJordanEquiv.refl d src)).symm
  rw [heq] at hsym
  have h0 := HasOrderGe.zero_order v.1
  exact ⟨g',
    (((((((hτ'_ord.pow (N + 1)).mul (HasOrderGe.of_isHomogeneous (isHomogeneous_esymm σ R 1))).mono
        (Nat.le_add_right_of_le (Nat.le_mul_of_pos_right _ (by omega)))).neg.add
        (((htail_ord 2 (N - 1)).mul (hb_ord.smul lam)).mono (by omega))).add
      ((h0.mul ((hτ'_ord.neg.pow m).mul (hb_ord.smul lam))).mono (le_trans (b := 2 * (N - m) + m)
        (by omega) (by simpa using Nat.add_le_add_right (Nat.mul_le_mul_right _ hm) m)))).add
      (((htail_ord 1 N).mul htb_ord).mono (by omega))).add
      ((h0.mul (by simpa [S, U, s, substSym_coe] using hasOrderGe_substHom_one_add_sub
                    (fun _ => -τ'.1) (fun _ => hτ'_ord.neg) htb_ord)).mono (by omega))).add
      ((h0.mul (hasOrderGe_substHom U.toFun hg)).mono (by omega)), hsym⟩

end Elimination

section NormalForm

variable {σ R : Type*} [Fintype σ] [DecidableEq σ] [CommRing R]

/-- Single-degree reduction: splits the degree-`N` (`2 ≤ N`) part of `g` via
`sym_homogeneous_decomp` and eliminates its `InSymPowerSumIdeal N` part while preserving
squarefree coefficients (`SqfCoeffCongr`). -/
theorem elim_powerSum_at_degree (d : ℕ) {m N : ℕ} (hm : 2 ≤ m) (hN : 2 ≤ N) (lam : R)
    (hunit : ∀ k, 1 ≤ k → k ≤ Fintype.card σ → k ≠ m → IsUnit (k : R))
    {g : symmetricSubalgebra σ R} (hg : HasOrderGe N g.1) :
    ∃ (a : R) (g' : symmetricSubalgebra σ R),
      HasOrderGe (N + 1) g'.1 ∧
      let rem : symmetricSubalgebra σ R :=
        if m ≤ Fintype.card σ ∧ m ∣ N then a • esymmSym σ R m ^ (N / m) else 0
      SymJordanEquiv d (baseSym σ R m lam + g) (baseSym σ R m lam + rem + g') ∧
      SqfCoeffCongr (rem + g').1 g.1 := by
  let rS : symmetricSubalgebra σ R :=
    ⟨homogeneousComponent N g.1, isSymmetric_homogeneousComponent g.2⟩
  let g₂ : symmetricSubalgebra σ R := g - rS
  have hg₂_ord : HasOrderGe (N + 1) g₂.1 := hg.sub_homogeneousComponent
  obtain ⟨a, r', hr', hreq⟩ := sym_homogeneous_decomp (by omega : 1 ≤ N) hunit rS.2
    (homogeneousComponent_isHomogeneous N g.1)
  let rem : symmetricSubalgebra σ R :=
    if m ≤ Fintype.card σ ∧ m ∣ N then a • esymmSym σ R m ^ (N / m) else 0
  have hrS_eq : rS = rem + ⟨r', hr'.isSymmetric⟩ := Subtype.ext <| by
    rw [hreq]
    split_ifs with hdiv <;> simp [rem, hdiv, smul_eq_C_mul]
  have hrem_ord : HasOrderGe 2 rem.1 := by
    by_cases hdiv : m ≤ Fintype.card σ ∧ m ∣ N
    · simpa only [rem, ite_eq_left hdiv, Subalgebra.coe_smul, SubmonoidClass.coe_pow,
        esymmSym_coe] using (((HasOrderGe.of_isHomogeneous (isHomogeneous_esymm σ R m)).pow
          (N / m)).smul a).mono (by rw [Nat.div_mul_cancel hdiv.2]; exact hN)
    · simp [rem, ite_eq_right hdiv, HasOrderGe.zero]
  let hp : symmetricSubalgebra σ R := lam • esymmSym σ R m + rem + g₂
  obtain ⟨g₃, hg₃_ord, heq, hdvd⟩ := eliminate_inSymPowerSumIdeal d hN hr' hp
    (((((HasOrderGe.of_isHomogeneous (isHomogeneous_esymm σ R m)).smul lam).mono hm).add
      hrem_ord).add (hg₂_ord.mono (by omega)))
  have h1 : baseSym σ R m lam + g = esymmSym σ R 1 + ⟨r', hr'.isSymmetric⟩ + hp := by
    rw [show g = rS + g₂ by simp [g₂], hrS_eq]
    ring
  have h2 : esymmSym σ R 1 + hp + g₃ = baseSym σ R m lam + rem + (g₂ + g₃) := by ring
  refine ⟨a, g₂ + g₃, hg₂_ord.add hg₃_ord, h1 ▸ h2 ▸ heq, fun hsqf hchoose => ?_⟩
  have h0 := hdvd hsqf hchoose
  rw [← h1, h2, add_assoc (baseSym σ R m lam)] at h0
  simpa only [← lcoeff_apply, Subalgebra.coe_add, map_add, add_sub_add_left_eq_sub] using h0

/-- Characteristic-free single-exception symmetric normal form (`2 ≤ m`, `2 ≤ N₀`): reduces any
order-`N₀` symmetric perturbation of `baseSym σ R m lam` to `baseSym σ R m lam`. -/
theorem normalForm_of_single_exception (d : ℕ) {m N₀ : ℕ} (hm : 2 ≤ m) (hN₀ : 2 ≤ N₀) {lam : R}
    (hunit : ∀ k, 1 ≤ k → k ≤ Fintype.card σ → k ≠ m → IsUnit (k : R))
    (hcond : Fintype.card σ < m ∨
      (m + 1 ≤ N₀ ∧ IsUnit lam ∧ ∀ j, 0 < j → j < m → (m.choose j : R) = 0))
    {g : symmetricSubalgebra σ R} (hg_ord : HasOrderGe N₀ g.1) :
    SymJordanEquiv d (baseSym σ R m lam + g) (baseSym σ R m lam) := by
  have hstep : ∀ n : ℕ, ∃ g₁ : symmetricSubalgebra σ R, HasOrderGe (N₀ + n) g₁.1 ∧
      SymJordanEquiv d (baseSym σ R m lam + g) (baseSym σ R m lam + g₁) := fun n => by
    induction n with
    | zero => exact ⟨g, by simpa using hg_ord, SymJordanEquiv.refl d _⟩
    | succ n ih =>
      obtain ⟨g₁, hg₁_ord, heq₁⟩ := ih
      obtain ⟨a, g₂, hg₂_ord, heq₂, _⟩ := elim_powerSum_at_degree d hm (by omega : 2 ≤ N₀ + n) lam
        hunit hg₁_ord
      by_cases hdiv : m ≤ Fintype.card σ ∧ m ∣ (N₀ + n)
      · have ⟨hN₀m, hlam, hchoose⟩ := hcond.resolve_left (not_lt.mpr hdiv.1)
        let τ : symmetricSubalgebra σ R := a • esymmSym σ R m ^ ((N₀ + n) / m - 1)
        have hτ_ord : HasOrderGe ((N₀ + n) - m) τ.1 := by
          simpa [τ, Nat.sub_mul, one_mul, Nat.div_mul_cancel hdiv.2] using
            ((HasOrderGe.of_isHomogeneous (isHomogeneous_esymm σ R m)).pow
              ((N₀ + n) / m - 1)).smul a
        have hrem : a • esymmSym σ R m ^ ((N₀ + n) / m) = τ * esymmSym σ R m := by
          rw [smul_mul_assoc, ← pow_succ, Nat.sub_add_cancel (Nat.div_pos (by omega) (by omega))]
        obtain ⟨g₃, hg₃_ord, heq₃⟩ := eliminate_hom_multiple d hm (by omega : m + 1 ≤ N₀ + n)
          hchoose hlam (esymmSym σ R m) τ g₂ (isHomogeneous_esymm σ R m) hτ_ord hg₂_ord
        rw [ite_eq_left hdiv, hrem] at heq₂
        exact ⟨g₃, by simpa [Nat.add_assoc] using hg₃_ord, heq₁.trans (heq₂.trans heq₃)⟩
      · rw [ite_eq_right hdiv, add_zero] at heq₂
        exact ⟨g₂, by simpa [Nat.add_assoc] using hg₂_ord, heq₁.trans heq₂⟩
  obtain ⟨g₁, hg₁_ord, heq⟩ := hstep (Fintype.card σ * (d - 1) + 1)
  refine heq.trans (SymJordanEquiv.of_truncMk_eq ?_)
  change truncMk R σ d ((baseSym σ R m lam).1 + g₁.1) = _
  rw [map_add, (hg₁_ord.mono (by omega)).truncMk_eq_zero, add_zero]

/-- Characteristic-free order-`2` normal form absorbing the degree-`m₀` (`2 ≤ m₀`) coefficient
`g.1.coeff mp` directly at a squarefree degree-`m₀` monomial `mp` with `IsUnit (g.1.coeff mp)`. -/
theorem normalForm_of_order_two (d : ℕ) {m₀ : ℕ} (hm₀ : 2 ≤ m₀)
    (hunit : ∀ k, 1 ≤ k → k ≤ Fintype.card σ → k ≠ m₀ → IsUnit (k : R))
    (hchoose : ∀ j, 0 < j → j < m₀ → (m₀.choose j : R) = 0)
    {mp : σ →₀ ℕ} (hmp_deg : mp.degree = m₀) (hmp_sqf : ∀ i, mp i ≤ 1)
    {g : symmetricSubalgebra σ R} (hg_ord : HasOrderGe 2 g.1)
    (hlam : IsUnit (g.1.coeff mp)) :
    SymJordanEquiv d (esymmSym σ R 1 + g) (baseSym σ R m₀ (g.1.coeff mp)) := by
  have hchoose0 : ∀ k, 0 < k → k < mp.degree → (0 : R) ∣ (mp.degree.choose k : R) := fun k h1 h2 =>
    zero_dvd_iff.mpr (hmp_deg ▸ hchoose k h1 (hmp_deg ▸ h2))
  have hpre : ∀ n : ℕ, n ≤ m₀ - 2 → ∃ g₁ : symmetricSubalgebra σ R, HasOrderGe (2 + n) g₁.1 ∧
      SymJordanEquiv d (esymmSym σ R 1 + g) (esymmSym σ R 1 + g₁) ∧
      g₁.1.coeff mp = g.1.coeff mp := fun n => by
    induction n with
    | zero => exact fun _ => ⟨g, hg_ord, SymJordanEquiv.refl d _, rfl⟩
    | succ n ih =>
      intro hn
      obtain ⟨g₁, hg₁_ord, heq₁, hcoeff₁⟩ := ih (by omega)
      obtain ⟨_, g₂, hg₂_ord, heq₂, hdvd⟩ := elim_powerSum_at_degree d hm₀ (by omega : 2 ≤ 2 + n)
        (0 : R) hunit hg₁_ord
      have hndvd : ¬ (m₀ ≤ Fintype.card σ ∧ m₀ ∣ (2 + n)) := fun h =>
        Nat.not_dvd_of_pos_of_lt (by omega) (by omega) h.2
      simp only [baseSym, zero_smul, add_zero, ite_eq_right hndvd] at heq₂
      have hsub := hdvd hmp_sqf hchoose0
      rw [ite_eq_right hndvd, zero_add, zero_dvd_iff, sub_eq_zero] at hsub
      exact ⟨g₂, by simpa [Nat.add_assoc] using hg₂_ord, heq₁.trans heq₂, hsub.trans hcoeff₁⟩
  obtain ⟨gm, hgm_ord, heq_m, hcoeff_m⟩ := hpre (m₀ - 2) le_rfl
  rw [Nat.add_sub_cancel' hm₀] at hgm_ord
  obtain ⟨a, ghi, hghi_ord, heq_hi, hdvd_hi⟩ := elim_powerSum_at_degree d hm₀ hm₀ (0 : R)
    hunit hgm_ord
  have hdiv : m₀ ≤ Fintype.card σ ∧ m₀ ∣ m₀ := ⟨by
    rw [← hmp_deg]
    conv_lhs => rw [← sum_single_one_of_le_one hmp_sqf]
    simpa [map_sum] using Finset.card_le_univ mp.support, dvd_refl m₀⟩
  simp only [baseSym, zero_smul, add_zero, ite_eq_left hdiv, Nat.div_self (by omega : 0 < m₀),
    pow_one] at heq_hi
  have ha_eq : a = g.1.coeff mp := by
    have hsub := hdvd_hi hmp_sqf hchoose0
    rw [ite_eq_left hdiv, Nat.div_self (by omega), pow_one, zero_dvd_iff, sub_eq_zero] at hsub
    have hghi0 : ghi.1.coeff mp = 0 :=
      by_contra fun hne => absurd (hghi_ord mp (mem_support_iff.mpr hne)) (by omega)
    rw [← lcoeff_apply, Subalgebra.coe_add, Subalgebra.coe_smul, map_add, map_smul, lcoeff_apply,
      lcoeff_apply, smul_eq_mul, esymmSym_coe, coeff_esymm_of_squarefree hmp_deg hmp_sqf, mul_one,
      hghi0, add_zero, hcoeff_m] at hsub
    exact hsub
  subst ha_eq
  exact heq_m.trans (heq_hi.trans (normalForm_of_single_exception d hm₀ (by omega : 2 ≤ m₀ + 1)
    hunit (Or.inr ⟨le_rfl, hlam, hchoose⟩) hghi_ord))

/-- Characteristic-free rescaling `e_1 + b ~ e_1 + c ^ (m - 1) • b` for `2 ≤ m`, homogeneous
degree-`m` symmetric `b`, and `IsUnit c`. Sharp (`m = 1` would collapse `c ^ 0 = 1`). -/
theorem normalForm_rescale (d : ℕ) {m : ℕ} (hm : 2 ≤ m) {b : symmetricSubalgebra σ R}
    (hb : b.1.IsHomogeneous m) {c : R} (hc : IsUnit c) :
    SymJordanEquiv d (esymmSym σ R 1 + b) (esymmSym σ R 1 + c ^ (m - 1) • b) := by
  let u := hc.unit
  let v : symmetricSubalgebra σ R := algebraMap R (symmetricSubalgebra σ R) ((u⁻¹ : Rˣ) : R)
  let U : UnitEquivSubst R σ :=
    ⟨fun _ => C c, fun _ => by simpa [coeff_C] using hc, fun τ _ => rename_C τ c⟩
  have heq : v * substSym U.toFun U.perm_equiv (esymmSym σ R 1 + b) =
      esymmSym σ R 1 + c ^ (m - 1) • b := Subtype.ext <| by
    simp only [v, Subalgebra.coe_mul, Subalgebra.coe_algebraMap, algebraMap_eq, substSym_coe,
      Subalgebra.coe_add, Subalgebra.coe_smul, esymmSym_coe, map_add, U,
      substHom_const_of_isHomogeneous (C c) (isHomogeneous_esymm σ R 1),
      substHom_const_of_isHomogeneous (C c) hb, pow_one]
    rw [← hc.unit_spec, mul_add, ← mul_assoc, ← map_mul, Units.inv_mul, map_one, one_mul,
      ← map_pow, ← mul_assoc, ← map_mul, ← smul_eq_C_mul,
      show ((u⁻¹ : Rˣ) : R) * (u : R) ^ m = (u : R) ^ (m - 1) by
        conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ m)]
        rw [pow_succ', ← mul_assoc, Units.inv_mul, one_mul]]
  have hsym := (SymJordanEquiv.of_mul_subst v
    (by simp [v, algebraMap_eq, coeff_C]) U (SymJordanEquiv.refl d (esymmSym σ R 1 + b))).symm
  rw [heq] at hsym
  exact hsym

end NormalForm

section UnipotentAndTheorem2

/-- Exact `esymm`-sum expansion of `unipSym R σ - e_1` over any `[CommRing R]`. -/
theorem unipSym_sub_esymm_one_eq_sum {σ R : Type*} [Fintype σ] [CommRing R] :
    (unipSym R σ - esymmSym σ R 1).1 =
      ∑ k ∈ Finset.range (Fintype.card σ - 1), esymm σ R (k + 2) := by
  change ((∏ i : σ, Polynomial.aeval (X i : MvPolynomial σ R) (1 + Polynomial.X)) - 1) -
    esymm σ R 1 = _
  simp only [map_add, map_one, Polynomial.aeval_X, prod_one_add_X_eq_sum_esymm]
  cases hcard : Fintype.card σ with
  | zero =>
    have := Fintype.card_eq_zero_iff.mp hcard
    simp [esymm_one]
  | succ n =>
    rw [Finset.sum_range_succ', esymm_zero, Finset.sum_range_succ', Nat.succ_sub_one]
    ring

/-- `unipSym R σ - e_1` has vanishing order at least `2` over any `[CommRing R]`. -/
theorem unipSym_sub_esymm_one_hasOrderGe {σ R : Type*} [Fintype σ] [CommRing R] :
    HasOrderGe 2 (unipSym R σ - esymmSym σ R 1).1 := by
  rw [unipSym_sub_esymm_one_eq_sum]
  exact HasOrderGe.sum _ _ fun k _ =>
    (HasOrderGe.of_isHomogeneous (isHomogeneous_esymm σ R (k + 2))).mono (by omega)

/-- `unipSym R σ` has vanishing constant term over any `[CommRing R]`. -/
theorem unipSym_coeff_zero {σ R : Type*} [Fintype σ] [CommRing R] :
    (unipSym R σ).1.coeff 0 = 0 := by
  rw [← constantCoeff_eq]
  simp [unipSym, prodAevalSym, map_sub, map_prod]

/-- Ring-level unipotent normal form whenever `(Fintype.card σ).factorial` is a unit in `R`
(char `0` and all char `p > Fintype.card σ`). -/
theorem unipSym_symJordanEquiv_of_isUnit_factorial {σ R : Type*} [Fintype σ] [DecidableEq σ]
    [CommRing R] (d : ℕ) (hfac : IsUnit ((Fintype.card σ).factorial : R)) :
    SymJordanEquiv d (unipSym R σ) (esymmSym σ R 1) := by
  have hnf := normalForm_of_single_exception (σ := σ) (R := R) d (m := Fintype.card σ + 2)
    (N₀ := 2) (by omega) le_rfl (lam := 0)
    (fun k hk1 hka _ => isUnit_of_dvd_unit
      (Nat.cast_dvd_cast (Nat.dvd_factorial (by omega) hka)) hfac)
    (Or.inl (by omega)) (unipSym_sub_esymm_one_hasOrderGe (σ := σ) (R := R))
  simpa [baseSym, add_sub_cancel] using hnf

/-- Explicit `LinearEquiv` conjugacy `⋀^a(J_d) - 1 ~ extShiftDeriv K a d` over any `[Field K]`
with `IsUnit (a.factorial : K)` (char `0` or char `p > a`) and all `d : ℕ` (`Subsingleton` when
`a > d` or `1 ≤ a ∧ d = 0`; `1`-dimensional when `a = 0`). -/
theorem exists_linearEquiv_exterior_unip_of_isUnit_factorial {K : Type*} [Field K]
    {a : ℕ} (hfac : IsUnit (a.factorial : K)) (d : ℕ) :
    ∃ e : ExtSpace K a d ≃ₗ[K] ExtSpace K a d,
      e.toLinearMap ∘ₗ (exteriorPower.map a (JordanBlock.unip K d) - 1) =
        extShiftDeriv K a d ∘ₗ e.toLinearMap :=
  (unipSym_symJordanEquiv_of_isUnit_factorial (σ := Fin a) (R := K) d
    (by simpa using hfac)).exists_linearEquiv_exterior unipSym_coeff_zero
    ((HasOrderGe.of_isHomogeneous (isHomogeneous_esymm (Fin a) K 1)).coeff_zero le_rfl)
    (altSubspaceEquivExterior_intertwine_unip_sub_one K a d)
    (altSubspaceEquivExterior_intertwine_esymm_one K a d)

/-- Ring-level unipotent normal form in prime characteristic `p` for `Fintype.card σ < 2 * p`:
`unipSym R σ ~ e_1 + e_p` (which equals `e_1` when `card σ < p`). -/
theorem unipSym_symJordanEquiv {σ R : Type*} [Fintype σ] [DecidableEq σ] [CommRing R]
    (d : ℕ) {p : ℕ} [Fact p.Prime] [CharP R p] (hcard : Fintype.card σ < 2 * p) :
    SymJordanEquiv d (unipSym R σ) (esymmSym σ R 1 + esymmSym σ R p) := by
  by_cases hlt : Fintype.card σ < p
  · rw [esymmSym_eq_zero_of_lt hlt, add_zero]
    exact unipSym_symJordanEquiv_of_isUnit_factorial d (Ring.isUnit_factorial_of_lt hlt)
  · have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
    obtain ⟨s, _, hs_card⟩ := Finset.exists_subset_card_eq
      (show p ≤ (Finset.univ : Finset σ).card by rw [Finset.card_univ]; omega)
    let mp : σ →₀ ℕ := ∑ i ∈ s, Finsupp.single i 1
    have hmp_deg : mp.degree = p := by simp [mp, map_sum, hs_card]
    have hmp_sqf : ∀ i, mp i ≤ 1 := fun i => by
      simp only [mp, Finsupp.finsetSum_apply, Finsupp.single_apply, Finset.sum_ite_eq']
      split_ifs <;> omega
    have hcoeff : (unipSym R σ - esymmSym σ R 1).1.coeff mp = 1 := by
      rw [unipSym_sub_esymm_one_eq_sum, coeff_sum, Finset.sum_eq_single (p - 2)]
      · rw [Nat.sub_add_cancel hp2]
        exact coeff_esymm_of_squarefree hmp_deg hmp_sqf
      · intro k _ hkp
        by_contra hne
        have hhom := isHomogeneous_esymm σ R (k + 2) hne
        simp only [Finsupp.weight_apply, Finsupp.sum, Pi.one_apply, smul_eq_mul, mul_one] at hhom
        have hkp2 : k + 2 = p := hhom.symm.trans hmp_deg
        omega
      · exact fun hnot => absurd (Finset.mem_range.mpr (by omega)) hnot
    have hnf := normalForm_of_order_two d hp2
      (fun k hk1 hka hkp => Ring.isUnit_natCast_of_not_dvd (p := p) fun ⟨q, hq⟩ => by
        have hq1 : q = 1 := by nlinarith
        exact hkp (by simpa [hq1] using hq))
      (fun j hj1 hj2 => choose_prime_eq_zero_of_natCast_eq_zero Fact.out (CharP.cast_eq_zero R p)
        hj1 hj2)
      hmp_deg hmp_sqf (unipSym_sub_esymm_one_hasOrderGe (σ := σ) (R := R))
      (hcoeff.symm ▸ isUnit_one)
    rw [add_sub_cancel, baseSym, hcoeff, one_smul] at hnf
    exact hnf

/-- Intertwining of `e_1 + e_a` on `AltSubspace R (Fin a) d` with
`extShiftDeriv R a d + extShiftMap R a d` on `⋀[R]^a (Fin d → R)` over any `[CommRing R]`. -/
theorem altSubspaceEquivExterior_intertwine_esymm_one_add_top (R : Type*) [CommRing R] (a d : ℕ) :
    (altSubspaceEquivExterior R a d).toLinearMap ∘ₗ
        mulOpAltSym R d (esymmSym (Fin a) R 1 + esymmSym (Fin a) R a).2 =
      (extShiftDeriv R a d + extShiftMap R a d) ∘ₗ
        (altSubspaceEquivExterior R a d).toLinearMap := by
  rw [show mulOpAltSym R d (esymmSym (Fin a) R 1 + esymmSym (Fin a) R a).2 =
      mulOpAltSym R d (esymm_isSymmetric (Fin a) R 1) +
        mulOpAltSym R d (esymm_isSymmetric (Fin a) R a) from
      map_add (mulOpAltSymAlgHom R (Fin a) d) (esymmSym (Fin a) R 1) (esymmSym (Fin a) R a),
    comp_add, add_comp, altSubspaceEquivExterior_intertwine_esymm_one,
    altSubspaceEquivExterior_intertwine_esymm_top]

/-- Explicit `LinearEquiv` conjugacy `⋀^p(J_d) - 1 ~ extShiftDeriv K p d + extShiftMap K p d`
over `[Field K] [Fact p.Prime] [CharP K p]` and all `d : ℕ` (all primes `p ≥ 2`, including
`p = 2`; `Subsingleton` when `p > d`, in particular at `d = 0`). -/
theorem exists_linearEquiv_exterior_unip_prime {K : Type*} [Field K]
    {p : ℕ} [Fact p.Prime] [CharP K p] (d : ℕ) :
    ∃ e : ExtSpace K p d ≃ₗ[K] ExtSpace K p d,
      e.toLinearMap ∘ₗ (exteriorPower.map p (JordanBlock.unip K d) - 1) =
        (extShiftDeriv K p d + extShiftMap K p d) ∘ₗ e.toLinearMap :=
  (unipSym_symJordanEquiv (σ := Fin p) (R := K) d (p := p)
    (by simp [two_mul, (Fact.out : p.Prime).pos])).exists_linearEquiv_exterior unipSym_coeff_zero
    (((HasOrderGe.of_isHomogeneous (isHomogeneous_esymm (Fin p) K 1)).add
      ((HasOrderGe.of_isHomogeneous (isHomogeneous_esymm (Fin p) K p)).mono
        (Fact.out : p.Prime).one_le)).coeff_zero le_rfl)
    (altSubspaceEquivExterior_intertwine_unip_sub_one K p d)
    (altSubspaceEquivExterior_intertwine_esymm_one_add_top K p d)

/-- **Theorem 2 for `⋀^p(J_{2p}) - 1`:** over `[CommRing R] [Fact p.Prime] [CharP R p]` (all
primes `p ≥ 2`, including `p = 2`), `exteriorPower.map p (JordanBlock.unip R (2 * p)) - 1` has a
unique top block `J_{p^2 - p + 2}`, zero blocks of size `p^2 - p + 1`, and zero larger blocks. -/
theorem blockCount_exterior_unip_two_mul_prime_top {R : Type*} [CommRing R]
    {p : ℕ} [Fact p.Prime] [CharP R p] :
    Module.End.blockCount (exteriorPower.map p (JordanBlock.unip R (2 * p)) - 1)
        (p ^ 2 - p + 2) = 1 ∧
      Module.End.blockCount (exteriorPower.map p (JordanBlock.unip R (2 * p)) - 1)
        (p ^ 2 - p + 1) = 0 ∧
      ∀ t, p ^ 2 - p + 2 < t →
        Module.End.blockCount (exteriorPower.map p (JordanBlock.unip R (2 * p)) - 1) t = 0 := by
  have : Nontrivial R := CharP.nontrivial_of_char_ne_one (Fact.out : p.Prime).ne_one
  let e := altSubspaceEquivExterior R p (2 * p)
  have heq := (unipSym_symJordanEquiv (σ := Fin p) (R := R) (2 * p) (p := p)
    (by simp [two_mul, (Fact.out : p.Prime).pos])).blockCount_eq
    e (altSubspaceEquivExterior_intertwine_unip_sub_one R p (2 * p))
    e (altSubspaceEquivExterior_intertwine_esymm_one_add_top R p (2 * p))
  simpa only [heq] using blockCount_extShiftDeriv_add_map_top (R := R)
    (Fact.out : p.Prime) (CharP.cast_eq_zero R p)

end UnipotentAndTheorem2

end Theory.WittBorel
