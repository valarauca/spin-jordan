/-
Copyright (c) 2026 Spin-Jordan Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Core.JordanBlock
import ForMathlib.LinearAlgebra.End.DualLayer
import ForMathlib.LinearAlgebra.ExteriorAlgebra.JordanBlockShift
import ForMathlib.RingTheory.MvPolynomial.TruncAlternant

/-!
# Alternant-Subspace Exterior-Power Bridge and Ring-Level `SymJordanEquiv`

Connects `AltSubspace R (Fin a) d` to `⋀[R]^a (Fin d → R)` over arbitrary `[CommRing R]`
(division-free, valid in all characteristics including char `2`, uniform for all `a, d : ℕ`):
* `Core.altSubspaceEquivExterior` and `Core.altSubspaceEquivExterior_symm_basis`.
* `Core.altSubspaceEquivExterior_intertwine_prodAeval` and `_sumAeval` (arbitrary `P : R[X]`),
  specializing to `e_1`, `e_a`, and `unipSym ↔ exteriorPower.map a (JordanBlock.unip R d) - 1`.
* `Core.SymJordanEquiv` over arbitrary `[Fintype σ] [DecidableEq σ] [CommRing R]`, reusing
  `Module.End.BottomLayer.mulUnitEquiv`, `MvPolynomial.truncAlgEquivOfUnitSubst`, and
  `Module.End.exists_equiv_of_finrank_bottomLayer_eq` (with sharp nilpotency `coeff 0 = 0`;
  invertible operators have trivial `BottomLayer`s regardless of conjugacy class).
-/

namespace Core

open LinearMap Module.End MvPolynomial
open scoped Polynomial

section ExteriorBridge

variable (R : Type*) [CommRing R]

/-- Single-variable linear embedding `(Fin d → R) →ₗ[R] TruncMvPoly R σ d` sending `e_k ↦ X_i^k`. -/
noncomputable def truncEmbed {σ : Type*} (d : ℕ) (i : σ) :
    (Fin d → R) →ₗ[R] TruncMvPoly R σ d where
  toFun v := ∑ k : Fin d, v k • truncMk R σ d ((X i : MvPolynomial σ R) ^ k.1)
  map_add' _ _ := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' _ _ := by simp [Finset.smul_sum, smul_smul]

theorem truncEmbed_single {σ : Type*} (d : ℕ) (i : σ) (k : Fin d) :
    truncEmbed R d i (Pi.single (M := fun _ => R) k 1) =
      truncMk R σ d ((X i : MvPolynomial σ R) ^ k.1) := by
  change ∑ j : Fin d, Pi.single (M := fun _ => R) k (1 : R) j •
    truncMk R σ d ((X i : MvPolynomial σ R) ^ j.1) = _
  rw [Finset.sum_eq_single k (fun _ _ hne => by simp [Pi.single_eq_of_ne hne])
    (fun h => absurd (Finset.mem_univ k) h), Pi.single_eq_same, one_smul]

theorem truncEmbed_shift {σ : Type*} (d : ℕ) (i : σ) (v : Fin d → R) :
    truncEmbed R d i (JordanBlock.shift R d v) =
      truncMk R σ d (X i) * truncEmbed R d i v := by
  have hlin : truncEmbed R d i ∘ₗ JordanBlock.shift R d =
      LinearMap.mulLeft R (truncMk R σ d (X i)) ∘ₗ truncEmbed R d i :=
    (Pi.basisFun R (Fin d)).ext fun k => by
      simp only [comp_apply, Pi.basisFun_apply, LinearMap.mulLeft_apply, truncEmbed_single,
        JordanBlock.shift_single]
      split_ifs with hk
      · rw [truncEmbed_single, ← map_mul, ← pow_succ']
      · rw [map_zero, ← map_mul, ← pow_succ', show k.1 + 1 = d by omega]
        exact ((truncMk_eq_zero_iff _).mpr
          ((mem_ideal_span_X_pow_iff _).mp (Ideal.subset_span ⟨i, rfl⟩))).symm
  exact LinearMap.congr_fun hlin v

theorem truncEmbed_aeval_shift {σ : Type*} (d : ℕ) (i : σ) (P : R[X]) (v : Fin d → R) :
    truncEmbed R d i (Polynomial.aeval (JordanBlock.shift R d) P v) =
      truncMk R σ d (Polynomial.aeval (X i : MvPolynomial σ R) P) * truncEmbed R d i v := by
  have hpow : ∀ n w, truncEmbed R d i ((JordanBlock.shift R d ^ n) w) =
      truncMk R σ d ((X i : MvPolynomial σ R) ^ n) * truncEmbed R d i w := by
    intro n
    induction n with
    | zero => intro w; simp [Module.End.one_eq_id]
    | succ n ih =>
      intro w
      rw [pow_succ', Module.End.mul_apply, truncEmbed_shift, ih, ← mul_assoc, ← map_mul,
        ← pow_succ']
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, LinearMap.add_apply, hp, hq, add_mul]
  | monomial n c =>
    rw [Polynomial.aeval_monomial, Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one,
      smul_mul_assoc, one_mul, LinearMap.smul_apply, map_smul, hpow n v, map_mul,
      AlgHom.commutes, mul_assoc, ← Algebra.smul_def]

theorem permAction_truncEmbed {σ : Type*} (d : ℕ) (τ : Equiv.Perm σ) (i : σ) (v : Fin d → R) :
    permAction R d τ (truncEmbed R d i v) = truncEmbed R d (τ i) v := by
  change permAction R d τ (∑ k : Fin d, v k • truncMk R σ d ((X i : MvPolynomial σ R) ^ k.1)) = _
  rw [map_sum]
  exact Finset.sum_congr rfl fun k _ => by rw [map_smul, permAction_truncMk, map_pow, rename_X]

theorem permAction_truncMk_prod_X_pow {σ : Type*} [Fintype σ] (d : ℕ) (τ : Equiv.Perm σ)
    (e : σ → ℕ) :
    permAction R d τ (truncMk R σ d (∏ i : σ, (X i : MvPolynomial σ R) ^ e i)) =
      truncMk R σ d (∏ i : σ, (X i : MvPolynomial σ R) ^ e (τ⁻¹ i)) := by
  rw [permAction_truncMk, map_prod]
  congr 1
  refine (Finset.prod_congr rfl fun i _ => by rw [map_pow, rename_X]).trans ?_
  exact (Equiv.prod_comp τ⁻¹ fun i => (X (τ i) : MvPolynomial σ R) ^ e i).symm.trans
    (Finset.prod_congr rfl fun i _ => by simp)

/-- Division-free alternating multilinear map `(Fin d → R)^a → AltSubspace R (Fin a) d`. -/
noncomputable def altMultilinear (a d : ℕ) :
    (Fin d → R) [⋀^Fin a]→ₗ[R] AltSubspace R (Fin a) d :=
  AlternatingMap.mk
    (((altMap R (Fin a) d).rangeRestrict.compMultilinearMap
      (MultilinearMap.mkPiAlgebra R (Fin a) (TruncMvPoly R (Fin a) d))).compLinearMap
      fun i => truncEmbed R d i)
    fun v i j hv hij => Subtype.ext <| by
      refine altMap_eq_zero_of_swap_fix hij ?_
      simp only [MultilinearMap.mkPiAlgebra_apply]
      rw [map_prod]
      refine (Finset.prod_congr rfl fun k _ => permAction_truncEmbed R d _ k (v k)).trans ?_
      refine (Finset.prod_congr rfl fun k _ => ?_).trans
        (Equiv.prod_comp (Equiv.swap i j) fun k => truncEmbed R d k (v k))
      congr 1
      by_cases hki : k = i
      · subst hki; simp [hv]
      · by_cases hkj : k = j
        · subst hkj; simp [hv]
        · simp [Equiv.swap_apply_of_ne_of_ne hki hkj]

/-- Canonical division-free `[CommRing R]` equivalence
`AltSubspace R (Fin a) d ≃ₗ[R] ↥(⋀[R]^a (Fin d → R))` for all `a, d : ℕ` (including char `2`).
Both sides are `Subsingleton` when `a > d` or (`1 ≤ a ∧ d = 0`). -/
noncomputable def altSubspaceEquivExterior (a d : ℕ) :
    AltSubspace R (Fin a) d ≃ₗ[R] ↥(⋀[R]^a (Fin d → R)) :=
  let b := (Pi.basisFun R (Fin d)).exteriorPower a
  let emb (t : Set.powersetCard (Fin d) a) : Fin a ↪o Fin d := t.1.orderEmbOfFin t.2
  let mon (e : Fin a → Fin d) : AltSubspace R (Fin a) d :=
    ⟨altMap R (Fin a) d (truncMk R (Fin a) d
      (∏ i : Fin a, (X i : MvPolynomial (Fin a) R) ^ (e i).1)), ⟨_, rfl⟩⟩
  let exteriorToAlt : ↥(⋀[R]^a (Fin d → R)) →ₗ[R] AltSubspace R (Fin a) d :=
    exteriorPower.alternatingMapLinearEquiv (altMultilinear R a d)
  let altToExterior : AltSubspace R (Fin a) d →ₗ[R] ↥(⋀[R]^a (Fin d → R)) :=
    { toFun := fun x => ∑ s : Set.powersetCard (Fin d) a, truncCoeff x.1 (emb s) • b s
      map_add' := fun x y => by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun s _ => by
          rw [← add_smul]
          exact congrArg (· • b s) (by simp [truncCoeff])
      map_smul' := fun _ _ => by simp [truncCoeff, map_smul, Finset.smul_sum, smul_smul] }
  have hex_basis : ∀ s : Set.powersetCard (Fin d) a, exteriorToAlt (b s) = mon (emb s) := fun s =>
    Subtype.ext <| by
      rw [exteriorPower.basis_apply, exteriorPower.ιMulti_family]
      dsimp only [exteriorToAlt]
      rw [exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
      change altMap R (Fin a) d
        (∏ i : Fin a, truncEmbed R d i (Pi.basisFun R (Fin d) (emb s i))) = _
      simp only [Pi.basisFun_apply, truncEmbed_single]
      rw [← map_prod (truncMk R (Fin a) d)]
  have hleft : altToExterior ∘ₗ exteriorToAlt = LinearMap.id :=
    b.ext fun s => by
      simp only [comp_apply, id_apply, altToExterior, LinearMap.coe_mk, AddHom.coe_mk]
      have hcoeff : ∀ s' : Set.powersetCard (Fin d) a,
          truncCoeff (exteriorToAlt (b s)).1 (emb s') = if s' = s then 1 else 0 := fun s' => by
        rw [hex_basis s, show (mon (emb s)).1 = altMap R (Fin a) d (truncMk R (Fin a) d
            (∏ i : Fin a, (X i : MvPolynomial (Fin a) R) ^ (emb s i).1)) from rfl, altMap_apply,
          show truncCoeff _ _ = ∑ τ : Equiv.Perm (Fin a), ((Equiv.Perm.sign τ : ℤ) : R) *
            truncCoeff (permAction R d τ (truncMk R (Fin a) d
              (∏ i : Fin a, (X i : MvPolynomial (Fin a) R) ^ (emb s i).1))) (emb s') by
            simp [truncCoeff, map_sum, map_smul, Finset.sum_apply, smul_eq_mul]]
        simp_rw [permAction_truncMk_prod_X_pow R d _ (fun i => (emb s i).1), truncCoeff_prod_X_pow]
        by_cases hss : s' = s
        · subst hss
          rw [ite_eq_left rfl, Finset.sum_eq_single (1 : Equiv.Perm (Fin a))]
          · simp
          · intro τ _ hτ
            have hne : (fun i => emb s' (τ⁻¹ i)) ≠ emb s' := fun heq => hτ <|
              Equiv.ext fun i => by simpa using ((emb s').injective (congrFun heq (τ i))).symm
            rw [ite_eq_right hne, mul_zero]
          · exact fun h => absurd (Finset.mem_univ 1) h
        · rw [ite_eq_right hss]
          refine Finset.sum_eq_zero fun τ _ => ?_
          have hne : (fun i => emb s (τ⁻¹ i)) ≠ emb s' := fun heq => hss <|
            Subtype.ext <| by
              ext x
              have hmem : ∀ t : Set.powersetCard (Fin d) a, x ∈ t.1 ↔ x ∈ Set.range (emb t) :=
                fun t => by rw [show Set.range (emb t) = (t.1 : Set (Fin d)) from
                  Finset.range_orderEmbOfFin t.1 t.2]; rfl
              rw [hmem s', hmem s]
              exact ⟨fun ⟨i, hi⟩ => ⟨τ⁻¹ i, (congrFun heq i).trans hi⟩,
                fun ⟨i, hi⟩ => ⟨τ i, (congrFun heq (τ i)).symm.trans (by simpa using hi)⟩⟩
          rw [ite_eq_right hne, mul_zero]
      simp_rw [hcoeff]
      rw [Finset.sum_eq_single s (fun _ _ hne => by simp [hne])
        (fun h => absurd (Finset.mem_univ s) h), ite_eq_left rfl, one_smul]
  have hright : exteriorToAlt ∘ₗ altToExterior = LinearMap.id :=
    LinearMap.ext fun z => by
      obtain ⟨y, hy⟩ := z.2
      have hmon : ∀ e : Fin a → Fin d, exteriorToAlt (altToExterior (mon e)) = mon e := fun e => by
        by_cases he : Function.Injective e
        · let s : Set.powersetCard (Fin d) a := ⟨Finset.univ.image e, by
            change (Finset.univ.image e).card = a
            rw [Finset.card_image_of_injective _ he, Finset.card_univ, Fintype.card_fin]⟩
          let e₁ : Fin a ≃ s.1 := Equiv.ofBijective (fun i => ⟨e i, Finset.mem_image_of_mem _
            (Finset.mem_univ i)⟩) ⟨fun _ _ h => he (congrArg Subtype.val h), fun ⟨_, hx⟩ => by
              obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx; exact ⟨i, rfl⟩⟩
          let τ : Equiv.Perm (Fin a) := e₁.trans (s.1.orderIsoOfFin s.2).toEquiv.symm
          have hτ : ∀ i : Fin a, emb s (τ i) = e i := fun i =>
            congrArg Subtype.val ((s.1.orderIsoOfFin s.2).apply_symm_apply (e₁ i))
          have hvec : mon e = ((Equiv.Perm.sign τ⁻¹ : ℤ) : R) • exteriorToAlt (b s) := by
            apply Subtype.ext
            rw [hex_basis s, Submodule.coe_smul_of_tower]
            change altMap R (Fin a) d _ = _
            rw [show truncMk R (Fin a) d (∏ i : Fin a, (X i : MvPolynomial (Fin a) R) ^ (e i).1) =
                permAction R d τ⁻¹ (truncMk R (Fin a) d (∏ i : Fin a,
                  (X i : MvPolynomial (Fin a) R) ^ (emb s i).1)) by
              rw [permAction_truncMk_prod_X_pow]; simp [hτ], altMap_permAction]
          rw [hvec, map_smul, map_smul, show altToExterior (exteriorToAlt (b s)) = b s from
            LinearMap.congr_fun hleft (b s)]
        · have hz : mon e = 0 := Subtype.ext (altMap_monomial_eq_zero_of_not_injective fun hinj =>
            he fun i j h => hinj (congrArg Fin.val h))
          rw [hz, map_zero, map_zero]
      have hz_sum : z = ∑ e : Fin a → Fin d, truncCoeff y e • mon e := Subtype.ext <| by
        conv_lhs => rw [← hy, truncMk_eq_sum_truncCoeff y]
        rw [map_sum, AddSubmonoidClass.coe_finsetSum]
        exact Finset.sum_congr rfl fun _ _ => by rw [map_smul]; rfl
      conv_lhs => rw [hz_sum]
      conv_rhs => rw [id_apply, hz_sum]
      simp only [comp_apply, map_sum, map_smul]
      exact Finset.sum_congr rfl fun e _ => by rw [hmon e]
  LinearEquiv.ofLinearMap altToExterior exteriorToAlt hleft hright

theorem altSubspaceEquivExterior_symm_ιMulti (a d : ℕ) (v : Fin a → Fin d → R) :
    ((altSubspaceEquivExterior R a d).symm (exteriorPower.ιMulti R a v)).1 =
      altMap R (Fin a) d (∏ i : Fin a, truncEmbed R d i (v i)) :=
  congrArg Subtype.val
    (exteriorPower.alternatingMapLinearEquiv_apply_ιMulti (altMultilinear R a d) v)

theorem altSubspaceEquivExterior_symm_basis (a d : ℕ) (s : Set.powersetCard (Fin d) a) :
    (altSubspaceEquivExterior R a d).symm ((Pi.basisFun R (Fin d)).exteriorPower a s) =
      ⟨altMap R (Fin a) d (truncMk R (Fin a) d
        (∏ i : Fin a, (X i : MvPolynomial (Fin a) R) ^ (s.1.orderEmbOfFin s.2 i).1)),
        ⟨_, rfl⟩⟩ := Subtype.ext <| by
  rw [exteriorPower.basis_apply, exteriorPower.ιMulti_family,
    altSubspaceEquivExterior_symm_ιMulti]
  simp only [Function.comp_apply, Pi.basisFun_apply, truncEmbed_single, map_prod]
  rfl

/-- Pure-wedge criterion for intertwining an exterior-power operator `T` with `mulOpAltSym f`. -/
theorem altSubspaceEquivExterior_intertwine_of_ιMulti (a d : ℕ)
    (f : symmetricSubalgebra (Fin a) R) (T : Module.End R ↥(⋀[R]^a (Fin d → R)))
    (h : ∀ v : Fin a → Fin d → R,
      ((altSubspaceEquivExterior R a d).symm (T (exteriorPower.ιMulti R a v))).1 =
        altMap R (Fin a) d (truncMk R (Fin a) d f.1 * ∏ i : Fin a, truncEmbed R d i (v i))) :
    (altSubspaceEquivExterior R a d).toLinearMap ∘ₗ mulOpAltSym R d f.2 =
      T ∘ₗ (altSubspaceEquivExterior R a d).toLinearMap := by
  have hsymm : (altSubspaceEquivExterior R a d).symm.toLinearMap ∘ₗ T =
      mulOpAltSym R d f.2 ∘ₗ (altSubspaceEquivExterior R a d).symm.toLinearMap := by
    apply exteriorPower.alternatingMapLinearEquiv.symm.injective
    ext v
    change ((altSubspaceEquivExterior R a d).symm (T (exteriorPower.ιMulti R a v))).1 =
      truncMk R (Fin a) d f.1 *
        ((altSubspaceEquivExterior R a d).symm (exteriorPower.ιMulti R a v)).1
    rw [h v, altSubspaceEquivExterior_symm_ιMulti,
      altMap_mul_left (IsPermInvariant.of_isSymmetric f.2)]
  exact symm_comp_eq_comp_symm (e₁ := (altSubspaceEquivExterior R a d).symm)
    (e₂ := (altSubspaceEquivExterior R a d).symm) hsymm

/-- Symmetric product `∏ i, P(X_i)` in `symmetricSubalgebra σ R` for arbitrary `P : R[X]`. -/
noncomputable def prodAevalSym (σ : Type*) [Fintype σ] (P : R[X]) : symmetricSubalgebra σ R :=
  ⟨∏ i : σ, Polynomial.aeval (X i : MvPolynomial σ R) P, fun τ => by
    simpa [map_prod, Polynomial.aeval_algHom_apply] using
      Equiv.prod_comp τ fun i => Polynomial.aeval (X i : MvPolynomial σ R) P⟩

/-- Symmetric sum `∑ i, P(X_i)` in `symmetricSubalgebra σ R` for arbitrary `P : R[X]`. -/
noncomputable def sumAevalSym (σ : Type*) [Fintype σ] (P : R[X]) : symmetricSubalgebra σ R :=
  ⟨∑ i : σ, Polynomial.aeval (X i : MvPolynomial σ R) P, fun τ => by
    simpa [map_sum, Polynomial.aeval_algHom_apply] using
      Equiv.sum_comp τ fun i => Polynomial.aeval (X i : MvPolynomial σ R) P⟩

/-- Symmetric polynomial `∏ i, (1 + X_i) - 1` corresponding to `⋀^a (JordanBlock.unip R d) - 1`. -/
noncomputable def unipSym (σ : Type*) [Fintype σ] : symmetricSubalgebra σ R :=
  prodAevalSym R σ (1 + Polynomial.X) - 1

/-- Master multiplicative intertwining for an arbitrary univariate polynomial `P : R[X]`. -/
theorem altSubspaceEquivExterior_intertwine_prodAeval (a d : ℕ) (P : R[X]) :
    (altSubspaceEquivExterior R a d).toLinearMap ∘ₗ
        mulOpAltSym R d (prodAevalSym R (Fin a) P).2 =
      exteriorPower.map a (Polynomial.aeval (JordanBlock.shift R d) P) ∘ₗ
        (altSubspaceEquivExterior R a d).toLinearMap :=
  altSubspaceEquivExterior_intertwine_of_ιMulti R a d _ _ fun v => by
    rw [exteriorPower.map_apply_ιMulti, altSubspaceEquivExterior_symm_ιMulti]
    congr 1
    simp only [prodAevalSym, map_prod, ← Finset.prod_mul_distrib, Function.comp_apply,
      truncEmbed_aeval_shift]

/-- Master additive (derivation) intertwining for an arbitrary univariate polynomial `P : R[X]`. -/
theorem altSubspaceEquivExterior_intertwine_sumAeval (a d : ℕ) (P : R[X]) :
    (altSubspaceEquivExterior R a d).toLinearMap ∘ₗ
        mulOpAltSym R d (sumAevalSym R (Fin a) P).2 =
      exteriorPower.deriv a (Polynomial.aeval (JordanBlock.shift R d) P) ∘ₗ
        (altSubspaceEquivExterior R a d).toLinearMap :=
  altSubspaceEquivExterior_intertwine_of_ιMulti R a d _ _ fun v => by
    rw [exteriorPower.deriv_ιMulti, map_sum, AddSubmonoidClass.coe_finsetSum]
    simp only [altSubspaceEquivExterior_symm_ιMulti, sumAevalSym, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => congrArg (altMap R (Fin a) d) ?_
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), Function.update_self,
      truncEmbed_aeval_shift, mul_assoc, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    congr 2
    exact Finset.prod_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]

theorem altSubspaceEquivExterior_intertwine_esymm_one (a d : ℕ) :
    (altSubspaceEquivExterior R a d).toLinearMap ∘ₗ
        mulOpAltSym R d (esymm_isSymmetric (Fin a) R 1) =
      exteriorPower.deriv a (JordanBlock.shift R d) ∘ₗ
        (altSubspaceEquivExterior R a d).toLinearMap := by
  have heq : (⟨esymm (Fin a) R 1, esymm_isSymmetric (Fin a) R 1⟩ :
      symmetricSubalgebra (Fin a) R) = sumAevalSym R (Fin a) Polynomial.X :=
    Subtype.ext (by simp [sumAevalSym, esymm_one])
  rw [mulOpAltSym, heq]
  simpa using altSubspaceEquivExterior_intertwine_sumAeval R a d Polynomial.X

theorem altSubspaceEquivExterior_intertwine_esymm_top (a d : ℕ) :
    (altSubspaceEquivExterior R a d).toLinearMap ∘ₗ
        mulOpAltSym R d (esymm_isSymmetric (Fin a) R a) =
      exteriorPower.map a (JordanBlock.shift R d) ∘ₗ
        (altSubspaceEquivExterior R a d).toLinearMap := by
  have heq : (⟨esymm (Fin a) R a, esymm_isSymmetric (Fin a) R a⟩ :
      symmetricSubalgebra (Fin a) R) = prodAevalSym R (Fin a) Polynomial.X := Subtype.ext <| by
    simp only [prodAevalSym, Polynomial.aeval_X]
    rw [esymm, show Finset.powersetCard a (Finset.univ : Finset (Fin a)) = {Finset.univ} by
      simpa using Finset.powersetCard_self (Finset.univ : Finset (Fin a)), Finset.sum_singleton]
  rw [mulOpAltSym, heq]
  simpa using altSubspaceEquivExterior_intertwine_prodAeval R a d Polynomial.X

theorem altSubspaceEquivExterior_intertwine_unip_sub_one (a d : ℕ) :
    (altSubspaceEquivExterior R a d).toLinearMap ∘ₗ
        mulOpAltSym R d (unipSym R (Fin a)).2 =
      (exteriorPower.map a (JordanBlock.unip R d) - 1) ∘ₗ
        (altSubspaceEquivExterior R a d).toLinearMap := by
  have hprod := altSubspaceEquivExterior_intertwine_prodAeval R a d (1 + Polynomial.X)
  rw [show Polynomial.aeval (JordanBlock.shift R d) (1 + Polynomial.X) =
      JordanBlock.unip R d by simp [JordanBlock.unip]] at hprod
  have hsub : mulOpAltSym R d (unipSym R (Fin a)).2 =
      mulOpAltSym R d (prodAevalSym R (Fin a) (1 + Polynomial.X)).2 - 1 := by
    change mulOpAltSymAlgHom R (Fin a) d (prodAevalSym R (Fin a) (1 + Polynomial.X) - 1) = _
    rw [map_sub, map_one]
  rw [hsub, comp_sub, sub_comp, hprod, Module.End.one_eq_id, comp_id, Module.End.one_eq_id, id_comp]

end ExteriorBridge

section SymJordan

variable {R σ : Type*} [CommRing R] [Fintype σ] [DecidableEq σ]

/-- Ring-level Jordan equivalence on `symmetricSubalgebra σ R` acting on `AltSubspace R σ d`:
isomorphism of all `BottomLayer` subquotients. Over a field `[Field K]`, this coincides with
`LinearEquiv` conjugacy only for nilpotent operators (`coeff 0 = 0`), since invertible operators
have trivial `BottomLayer`s regardless of conjugacy class. -/
def SymJordanEquiv (d : ℕ) (f g : symmetricSubalgebra σ R) : Prop :=
  ∀ k : ℕ, Nonempty (BottomLayer (mulOpAltSym R d f.2) k ≃ₗ[R]
    BottomLayer (mulOpAltSym R d g.2) k)

theorem SymJordanEquiv.refl (d : ℕ) (f : symmetricSubalgebra σ R) : SymJordanEquiv d f f :=
  fun _ => ⟨LinearEquiv.refl R _⟩

theorem SymJordanEquiv.symm {d : ℕ} {f g : symmetricSubalgebra σ R}
    (h : SymJordanEquiv d f g) : SymJordanEquiv d g f :=
  fun k => ⟨(h k).some.symm⟩

theorem SymJordanEquiv.trans {d : ℕ} {f g h : symmetricSubalgebra σ R}
    (h₁ : SymJordanEquiv d f g) (h₂ : SymJordanEquiv d g h) : SymJordanEquiv d f h :=
  fun k => ⟨(h₁ k).some.trans (h₂ k).some⟩

theorem SymJordanEquiv.of_truncMk_eq {d : ℕ} {f g : symmetricSubalgebra σ R}
    (h : truncMk R σ d f.1 = truncMk R σ d g.1) : SymJordanEquiv d f g := fun _ => by
  rw [show mulOpAltSym R d f.2 = mulOpAltSym R d g.2 from
    LinearMap.ext fun z => Subtype.ext (by simp [mulOpAltSym, mulOpAltSymAlgHom, h])]
  exact ⟨LinearEquiv.refl R _⟩

/-- Move 1(a): multiplying by a symmetric polynomial with unit constant term preserves all
`BottomLayer` subquotients (reuses `Module.End.BottomLayer.mulUnitEquiv`). -/
theorem SymJordanEquiv.mul_unit (d : ℕ) (u : symmetricSubalgebra σ R)
    (hu0 : IsUnit (u.1.coeff 0)) (f : symmetricSubalgebra σ R) :
    SymJordanEquiv d (u * f) f := fun k => by
  obtain ⟨v, hv⟩ := isUnit_truncMk_of_isUnit_coeff_zero (d := d) hu0
  let v' : TruncMvPoly R σ d := ((v⁻¹ : (TruncMvPoly R σ d)ˣ) : TruncMvPoly R σ d)
  have hv_inv : IsPermInvariant v' := fun τ => by
    have hτv : permAction R d τ (v : TruncMvPoly R σ d) = v := by
      rw [hv, permAction_truncMk, u.2 τ]
    calc permAction R d τ v' = permAction R d τ v' * ((v : TruncMvPoly R σ d) * v') := by simp [v']
      _ = permAction R d τ (v' * (v : TruncMvPoly R σ d)) * v' := by rw [map_mul, hτv, mul_assoc]
      _ = v' := by simp [v']
  let uEnd : (Module.End R (AltSubspace R σ d))ˣ :=
    { val := mulOpAltSym R d u.2
      inv := mulOpAlt hv_inv
      val_inv := LinearMap.ext fun z => Subtype.ext (by
        simp [mulOpAltSym, mulOpAltSymAlgHom, mulOpAlt, ← hv, ← mul_assoc, v'])
      inv_val := LinearMap.ext fun z => Subtype.ext (by
        simp [mulOpAltSym, mulOpAltSymAlgHom, mulOpAlt, ← hv, ← mul_assoc, v']) }
  have hcomm : Commute (uEnd : Module.End R (AltSubspace R σ d)) (mulOpAltSym R d f.2) :=
    LinearMap.ext fun _ => Subtype.ext (mul_left_comm _ _ _)
  rw [show mulOpAltSym R d (u * f).2 = (uEnd : Module.End R (AltSubspace R σ d)) *
      mulOpAltSym R d f.2 from map_mul (mulOpAltSymAlgHom R σ d) u f]
  exact ⟨BottomLayer.mulUnitEquiv (u := uEnd) hcomm k⟩

theorem SymJordanEquiv.of_mul_unit {d : ℕ} {f g : symmetricSubalgebra σ R}
    (u : symmetricSubalgebra σ R) (hu0 : IsUnit (u.1.coeff 0)) (h : SymJordanEquiv d f g) :
    SymJordanEquiv d (u * f) g :=
  (SymJordanEquiv.mul_unit d u hu0 f).trans h

/-- Move 1(b): applying a unit-constant permutation-equivariant substitution `X i ↦ X i * u i`
preserves all `BottomLayer` subquotients. -/
theorem SymJordanEquiv.equivSubst (d : ℕ) (U : UnitEquivSubst R σ)
    (f : symmetricSubalgebra σ R) :
    SymJordanEquiv d (substSym U.toFun U.perm_equiv f) f := fun k => by
  let φ := truncAlgEquivOfUnitSubst U.toFun U.isUnit_coeff_zero d
  have hcomm := truncAlgEquivOfUnitSubst_permAction U.toFun U.isUnit_coeff_zero d U.perm_equiv
  exact ⟨(BottomLayer.equiv (altSubspaceEquivOfAlgEquiv φ hcomm)
    (altSubspaceEquivOfAlgEquiv_intertwine φ hcomm (IsPermInvariant.of_isSymmetric f.2)) k).symm⟩

theorem SymJordanEquiv.of_mul_subst {d : ℕ} {f g : symmetricSubalgebra σ R}
    (u : symmetricSubalgebra σ R) (hu0 : IsUnit (u.1.coeff 0)) (U : UnitEquivSubst R σ)
    (h : SymJordanEquiv d f g) :
    SymJordanEquiv d (u * substSym U.toFun U.perm_equiv f) g :=
  (SymJordanEquiv.mul_unit d u hu0 _).trans ((SymJordanEquiv.equivSubst d U f).trans h)

section Transfer

variable {M₁ M₂ : Type*} [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂]
  {d : ℕ} {f g : symmetricSubalgebra σ R} {T₁ : Module.End R M₁} {T₂ : Module.End R M₂}
  (e₁ : AltSubspace R σ d ≃ₗ[R] M₁)
  (h₁ : e₁.toLinearMap ∘ₗ mulOpAltSym R d f.2 = T₁ ∘ₗ e₁.toLinearMap)
  (e₂ : AltSubspace R σ d ≃ₗ[R] M₂)
  (h₂ : e₂.toLinearMap ∘ₗ mulOpAltSym R d g.2 = T₂ ∘ₗ e₂.toLinearMap)
include e₁ h₁ e₂ h₂

theorem SymJordanEquiv.bottomLayerEquiv (h : SymJordanEquiv d f g) (k : ℕ) :
    Nonempty (BottomLayer T₁ k ≃ₗ[R] BottomLayer T₂ k) :=
  ⟨(BottomLayer.equiv e₁ h₁ k).symm.trans ((h k).some.trans (BottomLayer.equiv e₂ h₂ k))⟩

theorem SymJordanEquiv.blockCount_eq (h : SymJordanEquiv d f g) (c : ℕ) :
    Module.End.blockCount T₁ c = Module.End.blockCount T₂ c := by
  cases c with
  | zero => simp [Module.End.blockCount]
  | succ k => simp [Module.End.blockCount, (h.bottomLayerEquiv e₁ h₁ e₂ h₂ k).some.finrank_eq]

theorem SymJordanEquiv.sameModIp (p : ℕ) (h : SymJordanEquiv d f g) :
    Module.End.SameModIp p T₁ T₂ :=
  fun c _ => h.blockCount_eq e₁ h₁ e₂ h₂ c

theorem SymJordanEquiv.hasParity_iff (p ε : ℕ) (h : SymJordanEquiv d f g) :
    Module.End.HasParity p T₁ ε ↔ Module.End.HasParity p T₂ ε :=
  ⟨HasParity.of_sameModIp (h.sameModIp e₁ h₁ e₂ h₂ p),
   HasParity.of_sameModIp (h.sameModIp e₁ h₁ e₂ h₂ p).symm⟩

end Transfer

section FieldConjugacy

theorem isNilpotent_mulOpAltSym_of_coeff_zero {d : ℕ} (f : symmetricSubalgebra σ R)
    (hf0 : f.1.coeff 0 = 0) : IsNilpotent (mulOpAltSym R d f.2) :=
  ⟨Fintype.card σ * (d - 1) + 1, LinearMap.ext fun z => Subtype.ext <| by
    rw [← map_pow (mulOpAltSymAlgHom R σ d) f _]
    change truncMk R σ d (f.1 ^ (Fintype.card σ * (d - 1) + 1)) * z.1 = 0
    rw [map_pow, truncMk_pow_eq_zero_of_coeff_zero hf0, zero_mul]⟩

/-- Over any `[Field K]`, `SymJordanEquiv d f g` implies full `LinearEquiv` conjugacy between
intertwined endomorphisms under the sharp nilpotency condition `f.1.coeff 0 = 0` and
`g.1.coeff 0 = 0` (reuses `Module.End.exists_equiv_of_finrank_bottomLayer_eq`). -/
theorem SymJordanEquiv.exists_linearEquiv {K : Type*} [Field K]
    {M₁ M₂ : Type*} [AddCommGroup M₁] [Module K M₁] [AddCommGroup M₂] [Module K M₂]
    {d : ℕ} {f g : symmetricSubalgebra σ K} (h : SymJordanEquiv d f g)
    (hf0 : f.1.coeff 0 = 0) (hg0 : g.1.coeff 0 = 0)
    {T₁ : Module.End K M₁} {T₂ : Module.End K M₂}
    (e₁ : AltSubspace K σ d ≃ₗ[K] M₁)
    (h₁ : e₁.toLinearMap ∘ₗ mulOpAltSym K d f.2 = T₁ ∘ₗ e₁.toLinearMap)
    (e₂ : AltSubspace K σ d ≃ₗ[K] M₂)
    (h₂ : e₂.toLinearMap ∘ₗ mulOpAltSym K d g.2 = T₂ ∘ₗ e₂.toLinearMap) :
    ∃ e : M₁ ≃ₗ[K] M₂, e.toLinearMap ∘ₗ T₁ = T₂ ∘ₗ e.toLinearMap := by
  have : Module.Finite K (TruncMvPoly K σ d) := Module.Finite.equiv (truncMvPolyEquiv K σ d).symm
  have : Module.Finite K (AltSubspace K σ d) := Submodule.finiteDimensional_of_le le_top
  have : Module.Finite K M₁ := Module.Finite.equiv e₁
  have : Module.Finite K M₂ := Module.Finite.equiv e₂
  exact exists_equiv_of_finrank_bottomLayer_eq
    ((isNilpotent_iff_of_equiv e₁ h₁).mp (isNilpotent_mulOpAltSym_of_coeff_zero f hf0))
    ((isNilpotent_iff_of_equiv e₂ h₂).mp (isNilpotent_mulOpAltSym_of_coeff_zero g hg0))
    fun k => (h.bottomLayerEquiv e₁ h₁ e₂ h₂ k).some.finrank_eq

/-- Instantiation of `SymJordanEquiv.exists_linearEquiv` to `⋀[K]^a (Fin d → K)` via
`altSubspaceEquivExterior`. -/
theorem SymJordanEquiv.exists_linearEquiv_exterior {K : Type*} [Field K] {a d : ℕ}
    {f g : symmetricSubalgebra (Fin a) K} (h : SymJordanEquiv d f g)
    (hf0 : f.1.coeff 0 = 0) (hg0 : g.1.coeff 0 = 0)
    {T₁ T₂ : Module.End K ↥(⋀[K]^a (Fin d → K))}
    (h₁ : (altSubspaceEquivExterior K a d).toLinearMap ∘ₗ mulOpAltSym K d f.2 =
      T₁ ∘ₗ (altSubspaceEquivExterior K a d).toLinearMap)
    (h₂ : (altSubspaceEquivExterior K a d).toLinearMap ∘ₗ mulOpAltSym K d g.2 =
      T₂ ∘ₗ (altSubspaceEquivExterior K a d).toLinearMap) :
    ∃ e : ↥(⋀[K]^a (Fin d → K)) ≃ₗ[K] ↥(⋀[K]^a (Fin d → K)),
      e.toLinearMap ∘ₗ T₁ = T₂ ∘ₗ e.toLinearMap :=
  h.exists_linearEquiv hf0 hg0 (altSubspaceEquivExterior K a d) h₁
    (altSubspaceEquivExterior K a d) h₂

end FieldConjugacy

end SymJordan

end Core
