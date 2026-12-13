/-
Copyright (c) 2026 Spin-Jordan Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Core.SymondsDuality
import ForMathlib.LinearAlgebra.End.CyclicSplit
import ForMathlib.LinearAlgebra.SymmetricAlgebra.UnipMvPolynomial

/-!
# General Duality Bridges, All-`N` Lifting to `CyclicSummand`, and `N = 2` Symonds Duality

General `Module.End` `BottomLayer`/`HasParity` transfer bridges, all-`N ≥ 1` ring-level lifting
to `JordanBlock.CyclicSummand` and `BottomLayer` duality over `[CommRing R]`, and all-prime
`N = 2` integral lifting, `BottomLayer` duality, block counts, and parity bridge (`p = 2` included).
-/

open LinearMap Module Module.End
open MvPolynomial (X)
open scoped TensorProduct

namespace Module.End

/-- Block-count additivity across any `BottomLayer` product equivalence over `[DivisionRing K]`. -/
theorem blockCount_eq_of_bottomLayerEquiv_prod {K V₀ V₁ V₂ : Type*} [DivisionRing K]
    [AddCommGroup V₀] [Module K V₀] [Module.Finite K V₀]
    [AddCommGroup V₁] [Module K V₁]
    [AddCommGroup V₂] [Module K V₂] [Module.Finite K V₂]
    {N₀ : Module.End K V₀} {N₁ : Module.End K V₁} {N₂ : Module.End K V₂}
    {c₀ c₁ c₂ : ℕ} (hc₀ : 1 ≤ c₀) (hc₁ : 1 ≤ c₁) (hc₂ : 1 ≤ c₂)
    (e : BottomLayer N₁ (c₁ - 1) ≃ₗ[K] BottomLayer N₀ (c₀ - 1) × BottomLayer N₂ (c₂ - 1)) :
    blockCount N₁ c₁ = blockCount N₀ c₀ + blockCount N₂ c₂ := by
  simp only [blockCount, show c₀ ≠ 0 by omega, show c₁ ≠ 0 by omega, show c₂ ≠ 0 by omega,
    ↓reduceIte, e.finrank_eq, Module.finrank_prod]

/-- Pure block-count transfer of `HasParity` over any `[Ring R] [Nontrivial R]` when `N₁` differs
from `N₂` (possibly reversed modulo `q`) by a summand `N₀` already having `HasParity p N₀ ε₁`. -/
theorem hasParity_iff_of_blockCount_eq_add {R M₀ M₁ M₂ : Type*} [Ring R] [Nontrivial R]
    [AddCommGroup M₀] [Module R M₀] [AddCommGroup M₁] [Module R M₁]
    [AddCommGroup M₂] [Module R M₂]
    {p q ε₁ ε₂ : ℕ} {N₀ : Module.End R M₀} {N₁ : Module.End R M₁} {N₂ : Module.End R M₂}
    (hpq : p ∣ q) (h₁ : N₁ ^ q = 0) (h₂ : N₂ ^ q = 0) (h₀ : HasParity p N₀ ε₁) (rev : Bool)
    (hpar : ∀ c, 1 ≤ c → c < q →
      (c % 2 = ε₁ % 2 ↔ (if rev then q - c else c) % 2 = ε₂ % 2))
    (hbc : ∀ c, 1 ≤ c → c < q →
      blockCount N₁ c = blockCount N₀ c + blockCount N₂ (if rev then q - c else c)) :
    HasParity p N₁ ε₁ ↔ HasParity p N₂ ε₂ := by
  have hlt_q : ∀ c, ¬ p ∣ c → c ≤ q → c < q :=
    fun c hpc hle => lt_of_le_of_ne hle fun heq => hpc (heq ▸ hpq)
  have hstep : ∀ c, 1 ≤ c → c < q → ¬ p ∣ c →
      let c' := if rev then q - c else c
      1 ≤ c' ∧ c' < q ∧ ¬ p ∣ c' ∧ (if rev then q - c' else c') = c := fun c hc hcq hpc => by
    cases rev
    · exact ⟨hc, hcq, hpc, rfl⟩
    · simp only [↓reduceIte]
      exact ⟨by omega, by omega,
        fun hd => hpc ((Nat.dvd_sub_iff_right hcq.le hpq).mp hd), by omega⟩
  refine ⟨fun hN₁ c hc hpc hne => ?_, fun hN₂ c hc hpc hne => ?_⟩
  · have hcq := hlt_q c hpc (not_lt.mp fun hgt => hne (blockCount_eq_zero_of_pow_eq_zero h₂ hgt))
    obtain ⟨hc'1, hc'q, hpc', hinv⟩ := hstep c hc hcq hpc
    have hne₁ : blockCount N₁ (if rev then q - c else c) ≠ 0 := by
      rw [hbc _ hc'1 hc'q, hinv]
      omega
    exact hinv ▸ (hpar _ hc'1 hc'q).mp (hN₁ _ hc'1 hpc' hne₁)
  · have hcq := hlt_q c hpc (not_lt.mp fun hgt => hne (blockCount_eq_zero_of_pow_eq_zero h₁ hgt))
    rw [hbc c hc hcq] at hne
    by_cases h0 : blockCount N₀ c = 0
    · obtain ⟨hc'1, _, hpc', _⟩ := hstep c hc hcq hpc
      exact (hpar c hc hcq).mpr (hN₂ _ hc'1 hpc' (by omega))
    · exact h₀ c hc hpc h0

end Module.End

namespace Core

universe u

section AllNLiftBridge

variable {R : Type u} [CommRing R] {p : ℕ} (hp : p.Prime) (hp0 : (p : R) = 0)
include hp hp0

/-- Lift predicate for the Frobenius generator `e_{p^(N-1)}^p` in `Q_w` under
`symDegPKerEnd ^ (p ^ N + p ^ (N - 1) - w)`. -/
abbrev IsSymDegPKerLift {N w : ℕ} (hN : 1 ≤ N) (hw₁ : p ^ (N - 1) < w)
    (y : ↥(symDegPKer hp hp0 hN hw₁.le)) : Prop :=
  (symDegPKerEnd hp hp0 hN hw₁.le ^ (p ^ N + p ^ (N - 1) - w)) y =
    (truncSymDegPShortExact hp hp0 hN hw₁.le).i (Pi.single ⟨0, by omega⟩ 1)

/-- Prime-power nilpotency of `symDegPKerEnd` for all `N ≥ 1`, `p ^ (N - 1) ≤ w ≤ p ^ N`. -/
theorem symDegPKerEnd_pow_prime_pow {N w : ℕ} (hN : 1 ≤ N) (hw₁ : p ^ (N - 1) ≤ w)
    (hw₂ : w ≤ p ^ N) : (symDegPKerEnd hp hp0 hN hw₁) ^ (p ^ N) = 0 :=
  LinearMap.ext fun x => Subtype.ext <| by
    simpa [JordanBlock.symmetricAlgebra_mapDeg_unip_sub_one_pow_prime_pow hp hp0 hw₂] using
      LinearMap.congr_fun (Module.End.comp_pow_eq_pow_comp (show (symDegPKer hp hp0 hN hw₁).subtype
        ∘ₗ symDegPKerEnd hp hp0 hN hw₁ = (SymmetricAlgebra.mapDeg R (JordanBlock.unip R w) p - 1)
          ∘ₗ (symDegPKer hp hp0 hN hw₁).subtype from LinearMap.ext fun _ => rfl) (p ^ N)) x

/-- Any lift `y ∈ Q_w` of the Frobenius generator `e_{p^(N-1)}^p` under
`symDegPKerEnd ^ (p^N + p^(N-1) - w)` automatically pairs to `1` against the `X_{w-1}^p`
coordinate functional, producing a `JordanBlock.CyclicSummand` of size `p ^ N` for all `N ≥ 1`. -/
noncomputable def symDegPKerCyclicSummandOfLift {N w : ℕ} (hN : 1 ≤ N) (hw₁ : p ^ (N - 1) < w)
    (hw₂ : w ≤ p ^ N) (y : ↥(symDegPKer hp hp0 hN hw₁.le))
    (hy : IsSymDegPKerLift hp hp0 hN hw₁ y) :
    JordanBlock.CyclicSummand (symDegPKerEnd hp hp0 hN hw₁.le) (p ^ N) where
  pos := Nat.one_le_pow N p hp.pos
  gen := y
  pow_gen := by
    rw [symDegPKerEnd_pow_prime_pow hp hp0 hN hw₁.le hw₂]
    rfl
  dual :=
    have : 0 < w := lt_of_le_of_lt (Nat.zero_le _) hw₁
    MvPolynomial.lcoeff R (Finsupp.single (⟨w - 1, by omega⟩ : Fin w) p) ∘ₗ
      (SymmetricAlgebra.equivMvPolynomial (Pi.basisFun R (Fin w))).toLinearMap ∘ₗ
      (TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin w → R) p).subtype ∘ₗ
      (symDegPKer hp hp0 hN hw₁.le).subtype
  dual_comp_pow := by rw [symDegPKerEnd_pow_prime_pow hp hp0 hN hw₁.le hw₂, LinearMap.comp_zero]
  isUnit_pairing := by
    have hq'1 : 1 ≤ p ^ (N - 1) := Nat.one_le_pow _ _ hp.pos
    let S := truncSymDegPShortExact hp hp0 hN hw₁.le
    have hpow_y : (symDegPKerEnd hp hp0 hN hw₁.le ^ (p ^ N - 1)) y =
        S.i (Pi.single ⟨w - p ^ (N - 1) - 1, by omega⟩ 1) := by
      rw [show p ^ N - 1 = (w - p ^ (N - 1) - 1) + (p ^ N + p ^ (N - 1) - w) by omega,
        pow_add, Module.End.mul_apply, hy, ← comp_apply (f := symDegPKerEnd _ _ _ _ ^ _),
        ← Module.End.comp_pow_eq_pow_comp S.intertwine_i, comp_apply,
        JordanBlock.shift_pow_single_zero R (by omega) ⟨w - p ^ (N - 1) - 1, by omega⟩ 1]
    have hcoe : ((S.i (Pi.single ⟨w - p ^ (N - 1) - 1, by omega⟩ 1)).1.1 :
          SymmetricAlgebra R (Fin w → R)) =
        (SymmetricAlgebra.ι R (Fin w → R) (Pi.single ⟨w - 1, by omega⟩ 1)) ^ p := by
      simpa [S, truncSymDegPShortExact, show p ^ (N - 1) + (w - p ^ (N - 1) - 1) = w - 1 by omega]
        using symDegPKerFrobSubEquiv_single hp hp0 hN hw₁.le ⟨w - p ^ (N - 1) - 1, by omega⟩
    rw [hpow_y]
    simp only [comp_apply, Submodule.coe_subtype, AlgEquiv.toLinearMap_apply, hcoe, map_pow,
      ← Pi.basisFun_apply R (Fin w) ⟨w - 1, by omega⟩,
      ← SymmetricAlgebra.equivMvPolynomial_symm_X (Pi.basisFun R (Fin w)) ⟨w - 1, by omega⟩,
      AlgEquiv.apply_symm_apply, MvPolynomial.lcoeff_apply, MvPolynomial.X_pow_eq_monomial,
      MvPolynomial.coeff_monomial, ↓reduceIte]
    exact isUnit_one

/-- All-`N ≥ 1` polynomial-to-`symDegPKer` lift constructor over an arbitrary `[CommRing R]`. -/
theorem exists_symDegPKer_lift_of_mvPolynomial {N w : ℕ} (hN : 1 ≤ N)
    (hw₁ : p ^ (N - 1) < w) (hw₂ : w ≤ p ^ N) {z : MvPolynomial (Fin w) R}
    (hz : z.IsHomogeneous p)
    (hsupp : ∀ α : Fin w →₀ ℕ, (∀ r : Fin w, p ^ (N - 1) ≤ r.1 → α ≠ Finsupp.single r p) →
      ((((JordanBlock.unipMvAlgHom R w).toLinearMap - 1) ^ (p ^ N + p ^ (N - 1) - w)) z).coeff α =
        0)
    (hunit : IsUnit (((((JordanBlock.unipMvAlgHom R w).toLinearMap - 1) ^
        (p ^ N + p ^ (N - 1) - w)) z).coeff (Finsupp.single ⟨p ^ (N - 1), hw₁⟩ p))) :
    ∃ y : ↥(symDegPKer hp hp0 hN hw₁.le), IsSymDegPKerLift hp hp0 hN hw₁ y := by
  let q' := p ^ (N - 1)
  let m := p ^ N + q' - w
  let S := truncSymDegPShortExact hp hp0 hN hw₁.le
  let N_S : Module.End R ↥(TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin w → R) p) :=
    SymmetricAlgebra.mapDeg R (JordanBlock.unip R w) p - 1
  let eMv := SymmetricAlgebra.equivMvPolynomial (Pi.basisFun R (Fin w))
  let H := (((JordanBlock.unipMvAlgHom R w).toLinearMap - 1) ^ m) z
  let z_S : ↥(TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin w → R) p) :=
    ⟨eMv.symm z, (SymmetricAlgebra.equivMvPolynomial_isHomogeneous_iff R (Fin w → R)
      (Pi.basisFun R (Fin w)) p (eMv.symm z)).mp (by simpa [eMv] using hz)⟩
  have hcomp : (eMv.toLinearMap ∘ₗ (TauCeti.SymmetricAlgebra.homogeneousSubmodule R _ p).subtype) ∘ₗ
      N_S = ((JordanBlock.unipMvAlgHom R w).toLinearMap - 1) ∘ₗ
        (eMv.toLinearMap ∘ₗ (TauCeti.SymmetricAlgebra.homogeneousSubmodule R _ p).subtype) :=
    LinearMap.ext fun x => by
      simp only [comp_apply, Submodule.coe_subtype, AlgEquiv.toLinearMap_apply, N_S,
        LinearMap.sub_apply, Module.End.one_eq_id, id_apply, map_sub]
      exact congrArg (· - eMv x.1) (JordanBlock.equivMvPolynomial_map_unip R w x.1)
  have hH_eq : eMv (((N_S ^ m) z_S).1) = H := by
    simpa [eMv, z_S, H] using LinearMap.congr_fun (Module.End.comp_pow_eq_pow_comp hcomp m) z_S
  let emb : Fin (w - q') → Fin w := fun s => ⟨q' + s.1, by omega⟩
  let a : Fin (w - q') → R := fun s => H.coeff (Finsupp.single (emb s) p)
  have hH_sum : H = ∑ s : Fin (w - q'), a s • X (emb s) ^ p := by
    have h1 := JordanBlock.mvPolynomial_eq_sum_X_pow_of_support
      (s := Finset.univ.image emb) hp.ne_zero fun α hα => hsupp α fun r hr =>
        hα r (Finset.mem_image.mpr ⟨⟨r.1 - q', by omega⟩, Finset.mem_univ _,
          Fin.ext (by dsimp [emb]; omega)⟩)
    rw [Finset.sum_image (fun s₁ _ s₂ _ h =>
      Fin.ext (by have := congrArg Fin.val h; dsimp [emb] at this; omega))] at h1
    exact h1
  let e₀ : ↥(symDegPKer hp hp0 hN hw₁.le) := S.i (Pi.single ⟨0, by omega⟩ 1)
  have he_basis : ∀ s : Fin (w - q'),
      eMv.symm (X (emb s) ^ p) = (((N_S ^ s.1) e₀.1).1) := fun s => by
    have hker_pow : (N_S ^ s.1) e₀.1 = ((symDegPKerEnd hp hp0 hN hw₁.le ^ s.1) e₀).1 :=
      (LinearMap.congr_fun (Module.End.comp_pow_eq_pow_comp
        (LinearMap.ext fun _ => rfl : (symDegPKer hp hp0 hN hw₁.le).subtype ∘ₗ
          symDegPKerEnd hp hp0 hN hw₁.le = N_S ∘ₗ (symDegPKer hp hp0 hN hw₁.le).subtype) s.1)
        e₀).symm
    have hS_pow : (symDegPKerEnd hp hp0 hN hw₁.le ^ s.1) e₀ = S.i (Pi.single s 1) := by
      dsimp only [e₀]
      rw [← comp_apply (f := symDegPKerEnd _ _ _ _ ^ _),
        ← Module.End.comp_pow_eq_pow_comp S.intertwine_i, comp_apply,
        JordanBlock.shift_pow_single_zero R (by omega) s 1]
    rw [hker_pow, hS_pow, map_pow, SymmetricAlgebra.equivMvPolynomial_symm_X, Pi.basisFun_apply]
    exact (symDegPKerFrobSubEquiv_single hp hp0 hN hw₁.le s).symm
  let U : Module.End R ↥(TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin w → R) p) :=
    ∑ s : Fin (w - q'), a s • N_S ^ s.1
  have hNz_eq : (N_S ^ m) z_S = U e₀.1 := Subtype.ext <| by
    have h1 := congrArg eMv.symm (hH_eq.trans hH_sum)
    rw [AlgEquiv.symm_apply_apply, map_sum] at h1
    simp only [map_smul, he_basis] at h1
    simpa [U] using h1
  obtain ⟨hU_comm, hU_unit⟩ := Module.End.commute_and_isUnit_sum_smul_pow (N := N_S)
    (JordanBlock.symmetricAlgebra_mapDeg_unip_sub_one_pow_prime_pow hp hp0 hw₂)
    (show 1 ≤ w - q' by omega) (a := a) (by simpa [a, emb, q', H] using hunit)
  let x_S := ((hU_unit.unit⁻¹ : (Module.End R _)ˣ) : Module.End R _) z_S
  have hx_pow : (N_S ^ m) x_S = e₀.1 := by
    have hci := (Commute.units_inv_left (hU_unit.unit_spec.symm ▸ hU_comm)).pow_right m
    calc (N_S ^ m) x_S
        = ((hU_unit.unit⁻¹ : (Module.End R _)ˣ) : Module.End R _) ((N_S ^ m) z_S) :=
          LinearMap.congr_fun hci.eq.symm z_S
      _ = e₀.1 := by
          rw [hNz_eq, ← Module.End.mul_apply,
            (congrArg ((↑hU_unit.unit⁻¹ : Module.End R _) * ·) hU_unit.unit_spec.symm).trans
              hU_unit.unit.inv_mul]
          rfl
  let eSplit := symDegPSplitEquiv hp hp0 hN hw₁.le hw₂
  refine ⟨(eSplit x_S).2, ?_⟩
  have hsp := LinearMap.congr_fun (Module.End.comp_pow_eq_pow_comp
    (symDegPSplitEquiv_intertwine hp hp0 hN hw₁.le hw₂) m) x_S
  have hsnd := LinearMap.congr_fun (Module.End.comp_pow_eq_pow_comp
    (LinearMap.ext fun _ => rfl : LinearMap.snd R _ _ ∘ₗ
      (JordanBlock.shift R q').prodMap (symDegPKerEnd hp hp0 hN hw₁.le) =
      symDegPKerEnd hp hp0 hN hw₁.le ∘ₗ LinearMap.snd R _ _) m) (eSplit x_S)
  have he0_snd : (eSplit e₀.1).2 = e₀ := by
    have hi := LinearEquiv.ofSplitExact_apply_i (symDegPKer hp hp0 hN hw₁.le).subtype
      (JordanBlock.symDegPProj hp hp0 hN hw₁.le) (JordanBlock.symDegPSection hp hp0 hN hw₂)
      Subtype.val_injective (Submodule.range_subtype _)
      (JordanBlock.symDegPProj_comp_section hp hp0 hN hw₁.le hw₂) e₀
    simpa [eSplit, symDegPSplitEquiv] using congrArg Prod.fst hi
  simpa [IsSymDegPKerLift, comp_apply, LinearEquiv.coe_toLinearMap, N_S, m, q', e₀, S, eSplit,
    hx_pow, he0_snd] using hsnd.symm.trans (congrArg Prod.snd hsp.symm)

/-- All-`N ≥ 1` ring-level Symonds Duality from any `symDegPKer` lift, uniform at `w = p ^ (N - 1)`
and `p ^ (N - 1) < w ≤ p ^ N` over an arbitrary `[CommRing R]`. -/
noncomputable def truncSymDegP_bottomLayerEquiv_of_lift {N w j : ℕ} (hN : 1 ≤ N)
    (hw₁ : p ^ (N - 1) ≤ w) (hw₂ : w ≤ p ^ N)
    (hlift : ∀ h : p ^ (N - 1) < w, ∃ y, IsSymDegPKerLift hp hp0 hN h y)
    (hj : j < p ^ N - 1) :
    BottomLayer (TruncatedSymmetricAlgebra.mapDeg R p (JordanBlock.unip R w) p - 1) j ≃ₗ[R]
      BottomLayer (JordanBlock.shift R (p ^ N + p ^ (N - 1) - w)) j ×
        BottomLayer (exteriorPower.map p (JordanBlock.unip R (p ^ N - w)) - 1)
          (if Even p then j else p ^ N - 2 - j) := by
  by_cases hlt : p ^ (N - 1) < w
  · let y := (hlift hlt).choose
    have hy := (hlift hlt).choose_spec
    let D := symDegPKerCyclicSummandOfLift hp hp0 hN hlt hw₂ y hy
    exact (D.quotBottomLayerEquiv (truncSymDegPShortExact hp hp0 hN hw₁) (by omega)
      (fun _ => (show p ^ N - (w - p ^ (N - 1)) = p ^ N + p ^ (N - 1) - w by omega) ▸ hy.symm)
      (by omega)).trans ((JordanBlock.shiftBottomLayerCongr R (by omega) j).prodCongr
        (symDegPKer_bottomLayerEquiv_exterior hp hp0 hN hw₁ hw₂ hj))
  · let S := truncSymDegPShortExact hp hp0 hN hw₁
    have : IsEmpty (Fin (w - p ^ (N - 1))) := ⟨fun i => by have := i.2; omega⟩
    let eQ := LinearEquiv.ofBijective S.q ⟨(LinearMap.ker_eq_bot.mp <| by
      rw [← S.range_i_eq_ker_q, eq_bot_iff]
      rintro _ ⟨a, rfl⟩
      rw [Subsingleton.elim a 0, map_zero]
      exact Submodule.zero_mem _), S.surjective_q⟩
    have : Subsingleton (BottomLayer (JordanBlock.shift R (p ^ N + p ^ (N - 1) - w)) j) :=
      JordanBlock.subsingleton_bottomLayer R (Or.inr (by omega))
    haveI : Unique (BottomLayer (JordanBlock.shift R (p ^ N + p ^ (N - 1) - w)) j) :=
      uniqueOfSubsingleton 0
    exact ((BottomLayer.equiv eQ.symm (symm_comp_eq_comp_symm S.intertwine_q) j).trans
      (symDegPKer_bottomLayerEquiv_exterior hp hp0 hN hw₁ hw₂ hj)).trans
      LinearEquiv.uniqueProd.symm

end AllNLiftBridge

section N2IntegralLift

/-- Integral lifting theorem at `N = 2` over `ℤ` for ALL primes `p` (including `p = 2`) and
`p < w ≤ p ^ 2`. -/
theorem exists_int_lift_mvPolynomial {p w : ℕ} (hp : p.Prime) (hw₁ : p < w) (hw₂ : w ≤ p ^ 2) :
    ∃ z₀ : MvPolynomial (Fin w) ℤ, z₀.IsHomogeneous p ∧
      let H := (((JordanBlock.unipMvAlgHom ℤ w).toLinearMap - 1) ^ (p ^ 2 + p - w)) z₀
      (∀ α : Fin w →₀ ℕ, (∀ r : Fin w, α ≠ Finsupp.single r p) → (p : ℤ) ∣ H.coeff α) ∧
      (∀ r : Fin w, r.1 < p → H.coeff (Finsupp.single r p) = 0) ∧
      (p : ℤ) ∣ H.coeff (Finsupp.single ⟨p, hw₁⟩ p) + 1 := by
  let N_Z : Module.End ℤ (MvPolynomial (Fin w) ℤ) :=
    (JordanBlock.unipMvAlgHom ℤ w).toLinearMap - 1
  have hppos : 0 < p := hp.pos
  have hw0 : 0 < w := by omega
  let f : MvPolynomial (Fin w) ℤ :=
    (N_Z ^ (w - p)) (X ⟨0, hw0⟩ ^ p) - X ⟨w - p, by omega⟩ ^ p
  have hXpow : ∀ i : Fin w, (X i ^ p : MvPolynomial (Fin w) ℤ).IsHomogeneous p := fun i => by
    have h := (MvPolynomial.isHomogeneous_X ℤ i).pow p
    rwa [one_mul] at h
  have hf_hom : f.IsHomogeneous p :=
    (JordanBlock.unipMvAlgHom_sub_one_pow_isHomogeneous (w - p) (hXpow ⟨0, hw0⟩)).sub
      (hXpow ⟨w - p, by omega⟩)
  have hf_dvd : ∀ α : Fin w →₀ ℕ, (p : ℤ) ∣ f.coeff α := fun α => by
    have hf0 : MvPolynomial.map (Int.castRingHom (ZMod p)) f = 0 := by
      simp only [f, N_Z, map_sub, JordanBlock.unipMvAlgHom_sub_one_pow_map, map_pow,
        MvPolynomial.map_X,
        JordanBlock.unipMvAlgHom_sub_one_pow_X_pow_of_choose_eq_zero hp.ne_zero
          (fun r hr0 hr => choose_prime_eq_zero_of_natCast_eq_zero hp (ZMod.natCast_self p) hr0 hr),
        zero_add, show w - p < w by omega, ↓reduceDIte, sub_self]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd (f.coeff α) p).mp <| by
      change (Int.castRingHom (ZMod p)) (f.coeff α) = 0
      rw [← MvPolynomial.coeff_map, hf0, AddMonoidAlgebra.coeff_zero]
      rfl
  let z₀ : MvPolynomial (Fin w) ℤ :=
    AddMonoidAlgebra.ofCoeff (f.coeff.mapRange (· / (p : ℤ)) (Int.zero_ediv _))
  have hz₀_coeff : ∀ α, z₀.coeff α = f.coeff α / (p : ℤ) := fun α => by
    dsimp only [z₀]
    rw [AddMonoidAlgebra.coeff_ofCoeff, Finsupp.mapRange_apply]
  have hpz₀ : (p : ℤ) • z₀ = f := by
    ext α
    rw [MvPolynomial.coeff_smul, smul_eq_mul, hz₀_coeff]
    exact Int.mul_ediv_cancel' (hf_dvd α)
  let H := (N_Z ^ (p ^ 2 + p - w)) z₀
  have hpH : ∀ α : Fin w →₀ ℕ, (p : ℤ) * H.coeff α =
      ((N_Z ^ (p ^ 2)) (X ⟨0, hw0⟩ ^ p)).coeff α -
        ((N_Z ^ (p ^ 2 + p - w)) (X ⟨w - p, by omega⟩ ^ p)).coeff α := fun α => by
    have h1 : (p : ℤ) • H = (N_Z ^ (p ^ 2)) (X ⟨0, hw0⟩ ^ p) -
        (N_Z ^ (p ^ 2 + p - w)) (X ⟨w - p, by omega⟩ ^ p) := by
      rw [← map_smul, hpz₀, map_sub, ← Module.End.mul_apply, ← pow_add,
        show p ^ 2 + p - w + (w - p) = p ^ 2 by omega]
    simpa only [MvPolynomial.coeff_smul, smul_eq_mul, AddMonoidAlgebra.coeff_sub,
      Finsupp.sub_apply] using congrArg (·.coeff α) h1
  have hvan : ∀ d m, p * d < m →
      (fwdDiff (1 : ℕ))^[m] (fun k => (k.choose d : ℤ) ^ p) 0 = 0 := fun d m hlt => by
    simpa only [Finset.prod_singleton, Nat.cast_pow] using fwdDiff_iter_prod_choose_pow_eq_zero
      (R := ℤ) ({()} : Finset Unit) (fun _ => d) (fun _ => p) (by simpa using hlt) 0
  have hpure_snd : ∀ r : Fin w, r.1 ≤ p →
      ((N_Z ^ (p ^ 2 + p - w)) (X ⟨w - p, by omega⟩ ^ p)).coeff (Finsupp.single r p) = 0 :=
    fun r hr => by
      rw [JordanBlock.coeff_unipMvAlgHom_sub_one_pow_X_pow_single hp.ne_zero]
      split_ifs with hwr
      · refine hvan _ _ ?_
        have htwo := hp.two_le
        zify [hwr, show p ≤ w by omega, show w ≤ p ^ 2 + p by omega]
        nlinarith
      · rfl
  refine ⟨z₀, fun α hα => hf_hom fun h0 =>
      hα (by rw [hz₀_coeff, h0, Int.zero_ediv]), ?_, ?_, ?_⟩
  · intro α hnon
    have hpα := hpH α
    rw [JordanBlock.coeff_unipMvAlgHom_sub_one_pow_X_pow,
      JordanBlock.coeff_unipMvAlgHom_sub_one_pow_X_pow] at hpα
    by_cases hdeg : α.degree = p
    · simp only [hdeg, ↓reduceIte, ← mul_sub] at hpα
      have hsum : ∑ i : Fin w, α i = p :=
        (Finset.sum_subset (Finset.subset_univ _) fun i _ hi =>
          Finsupp.notMem_support_iff.mp hi).symm.trans (Finsupp.degree_apply α ▸ hdeg)
      have hlt_p : ∀ i : Fin w, α i < p := fun i => lt_of_le_of_ne
        (hsum ▸ Finset.single_le_sum (f := fun j : Fin w => α j) (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ i)) fun heq => hnon i (Finsupp.ext fun j => by
            have hadd := Finset.add_sum_erase Finset.univ (fun x => α x) (Finset.mem_univ i)
            rcases eq_or_ne j i with rfl | hji
            · simp [heq]
            · have hle := Finset.single_le_sum (f := fun x : Fin w => α x)
                (fun _ _ => Nat.zero_le _) (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩)
              simp [Finsupp.single_eq_of_ne hji, show α j = 0 by omega])
      have hmult : (p : ℤ) ∣ (Nat.multinomial Finset.univ α : ℤ) :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp <| by
          simpa using natCast_multinomial_eq_zero_of_choose_eq_zero (R := ZMod p) hp.ne_zero
            (fun r hr0 hr => choose_prime_eq_zero_of_natCast_eq_zero hp (ZMod.natCast_self p)
              hr0 hr) hsum fun i _ => hlt_p i
      rcases hmult with ⟨a, ha⟩
      rcases dvd_sub
        (dvd_fwdDiff_iter_prod_choose_pow (e := 2) (m := p ^ 2) hp Finset.univ
          (fun i : Fin w => (⟨0, hw0⟩ : Fin w).1 ≤ i.1) (fun i => i.1 - 0) α le_rfl
          fun i _ _ => lt_of_lt_of_le i.isLt hw₂)
        (dvd_fwdDiff_iter_prod_choose_pow (e := 1) (m := p ^ 2 + p - w) hp Finset.univ
          (fun i : Fin w => w - p ≤ i.1) (fun i => i.1 - (w - p)) α (by simp; omega)
          fun i _ _ => by have := i.2; simp; omega) with ⟨b, hb⟩
      refine ⟨a * b, Int.eq_of_mul_eq_mul_left (Nat.cast_ne_zero.mpr hp.ne_zero) ?_⟩
      rw [hpα, ha, hb]
      ring
    · simp only [hdeg, ↓reduceIte, sub_zero] at hpα
      rw [(mul_eq_zero.mp hpα).resolve_left (Nat.cast_ne_zero.mpr hp.ne_zero)]
      exact dvd_zero _
  · intro r hr
    have hpα := hpH (Finsupp.single r p)
    rw [hpure_snd r hr.le, sub_zero,
      JordanBlock.coeff_unipMvAlgHom_sub_one_pow_X_pow_single hp.ne_zero,
      ite_eq_left (Nat.zero_le _), Nat.sub_zero,
      hvan r.1 (p ^ 2) (by rw [sq]; exact Nat.mul_lt_mul_of_pos_left hr hp.pos)] at hpα
    exact (mul_eq_zero.mp hpα).resolve_left (Nat.cast_ne_zero.mpr hp.ne_zero)
  · let r₀ : Fin w := ⟨p, hw₁⟩
    have hpα := hpH (Finsupp.single r₀ p)
    rw [hpure_snd r₀ le_rfl, sub_zero,
      JordanBlock.coeff_unipMvAlgHom_sub_one_pow_X_pow_single hp.ne_zero,
      ite_eq_left (Nat.zero_le _), Nat.sub_zero] at hpα
    have hlead := mul_fwdDiff_iter_prod_choose_pow (R := ℤ) ({()} : Finset Unit)
      (fun _ => p) (fun _ => p) 0
    simp only [Finset.sum_singleton, Finset.prod_singleton, ← sq, Nat.cast_pow] at hlead
    rw [← hpα] at hlead
    have hdiv_eq := factorial_mul_eq_mul_div_div hp.one_le hp.one_le
    rw [← sq] at hdiv_eq
    have hHval : H.coeff (Finsupp.single r₀ p) =
        ((((p ^ 2).factorial / p.factorial ^ p) / p : ℕ) : ℤ) :=
      Int.eq_of_mul_eq_mul_left (Nat.cast_ne_zero.mpr hp.ne_zero) <|
        Int.eq_of_mul_eq_mul_left (pow_ne_zero p (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero p)))
          (hlead.trans (by exact_mod_cast hdiv_eq))
    refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp ?_
    rw [hHval, Int.cast_add, Int.cast_natCast, Int.cast_one,
      natCast_factorial_sq_div_factorial_pow_div hp (ZMod.natCast_self p), neg_add_cancel]

/-- `symDegPKer` lift at `N = 2` over an arbitrary `[CommRing R]` for ALL primes `p`
(including `p = 2`) and `p < w ≤ p ^ 2`. -/
theorem exists_symDegPKer_lift_sq {R : Type u} [CommRing R] {p w : ℕ}
    (hp : p.Prime) (hp0 : (p : R) = 0) (hw₁ : p < w) (hw₂ : w ≤ p ^ 2) :
    ∃ y : ↥(symDegPKer hp hp0 (N := 2) (by omega) (by simpa using hw₁.le)),
      IsSymDegPKerLift hp hp0 (N := 2) (by omega) (by simpa using hw₁) y := by
  obtain ⟨z₀, hz₀, hnon, hlt, htop⟩ := exists_int_lift_mvPolynomial hp hw₁ hw₂
  have hdvd_zero : ∀ c : ℤ, (p : ℤ) ∣ c → (c : R) = 0 := fun c ⟨k, hk⟩ => by
    rw [hk, Int.cast_mul, Int.cast_natCast, hp0, zero_mul]
  let z : MvPolynomial (Fin w) R := MvPolynomial.map (Int.castRingHom R) z₀
  have hHmap : (((JordanBlock.unipMvAlgHom R w).toLinearMap - 1) ^ (p ^ 2 + p ^ (2 - 1) - w)) z =
      MvPolynomial.map (Int.castRingHom R)
        ((((JordanBlock.unipMvAlgHom ℤ w).toLinearMap - 1) ^ (p ^ 2 + p - w)) z₀) := by
    simpa [z] using
      (JordanBlock.unipMvAlgHom_sub_one_pow_map (Int.castRingHom R) w (p ^ 2 + p - w) z₀).symm
  exact exists_symDegPKer_lift_of_mvPolynomial hp hp0 (N := 2) (by omega)
    (by simpa using hw₁) hw₂ (z := z) (hz₀.map (Int.castRingHom R))
    (fun α hα => by
      rw [hHmap, MvPolynomial.coeff_map]
      simp only [Int.coe_castRingHom]
      by_cases hpure : ∃ r : Fin w, α = Finsupp.single r p
      · rcases hpure with ⟨r, rfl⟩
        rw [hlt r (lt_of_not_ge fun hge => hα r (by simpa using hge) rfl), Int.cast_zero]
      · push Not at hpure
        exact hdvd_zero _ (hnon α hpure))
    (by
      rw [hHmap, MvPolynomial.coeff_map, Int.coe_castRingHom]
      have h1 : (((((JordanBlock.unipMvAlgHom ℤ w).toLinearMap - 1) ^ (p ^ 2 + p - w)) z₀).coeff
          (Finsupp.single ⟨p, hw₁⟩ p) : R) + 1 = 0 := by simpa using hdvd_zero _ htop
      simp [eq_neg_of_add_eq_zero_left h1])

end N2IntegralLift

section N2SymondsDuality

/-- All-prime `N = 2` ring-level Symonds Duality (`BottomLayer` equivalence) over `[CommRing R]`
for every `p ≤ w ≤ p ^ 2` and `j < p ^ 2 - 1`. -/
noncomputable def truncSymDegP_bottomLayerEquiv_sq {R : Type u} [CommRing R] {p w j : ℕ}
    (hp : p.Prime) (hp0 : (p : R) = 0) (hw₁ : p ≤ w) (hw₂ : w ≤ p ^ 2) (hj : j < p ^ 2 - 1) :
    BottomLayer (TruncatedSymmetricAlgebra.mapDeg R p (JordanBlock.unip R w) p - 1) j ≃ₗ[R]
      BottomLayer (JordanBlock.shift R (p ^ 2 + p - w)) j ×
        BottomLayer (exteriorPower.map p (JordanBlock.unip R (p ^ 2 - w)) - 1)
          (if Even p then j else p ^ 2 - 2 - j) :=
  (truncSymDegP_bottomLayerEquiv_of_lift hp hp0 (N := 2) (by omega) (by simpa using hw₁) hw₂
    (fun h => exists_symDegPKer_lift_sq hp hp0 (by simpa using h) hw₂) hj).trans
    ((JordanBlock.shiftBottomLayerCongr R (by simp) j).prodCongr (LinearEquiv.refl R _))

/-- All-prime `N = 2` Symonds Duality block-count formula over `[Field K]` (including `p = 2`)
for `p ≤ w ≤ p ^ 2` and `1 ≤ c < p ^ 2`. -/
theorem blockCount_truncSymDegP_sq {K : Type u} [Field K] {p w c : ℕ}
    (hp : p.Prime) (hp0 : (p : K) = 0) (hw₁ : p ≤ w) (hw₂ : w ≤ p ^ 2)
    (hc₁ : 1 ≤ c) (hc₂ : c < p ^ 2) :
    blockCount (TruncatedSymmetricAlgebra.mapDeg K p (JordanBlock.unip K w) p - 1) c =
      blockCount (exteriorPower.map p (JordanBlock.unip K (p ^ 2 - w)) - 1)
          (if Even p then c else p ^ 2 - c) +
        if c = p ^ 2 + p - w then 1 else 0 := by
  have : Module.Finite K ↥(⋀[K]^p (Fin (p ^ 2 - w) → K)) :=
    (Core.exteriorExpAlg K).finite (Fin (p ^ 2 - w) → K) p
  have hidx : (if Even p then c else p ^ 2 - c) - 1 =
      if Even p then c - 1 else p ^ 2 - 2 - (c - 1) := by split_ifs <;> omega
  have hbc := blockCount_eq_of_bottomLayerEquiv_prod
    (c₀ := c) (c₁ := c) (c₂ := if Even p then c else p ^ 2 - c) hc₁ hc₁ (by split_ifs <;> omega)
    ((truncSymDegP_bottomLayerEquiv_sq hp hp0 hw₁ hw₂ (j := c - 1) (by omega)).trans
      ((LinearEquiv.refl K _).prodCongr
        (Submodule.subquotientEquivOfEq (by rw [hidx]) (by rw [hidx]))))
  rw [hbc, blockCount_shift, add_comm]
  simp [show p ^ 2 + p - w ≠ 0 by have := hp.pos; omega]

/-- All-prime `N = 2` Symonds Duality parity bridge over `[Field K]` (including `p = 2`) for every
`p ≤ w ≤ p ^ 2`. -/
theorem hasParity_truncSymDegP_sq_iff {K : Type u} [Field K] {p w : ℕ}
    (hp : p.Prime) (hp0 : (p : K) = 0) (hw₁ : p ≤ w) (hw₂ : w ≤ p ^ 2) :
    HasParity p (TruncatedSymmetricAlgebra.mapDeg K p (JordanBlock.unip K w) p - 1) w ↔
      HasParity p (exteriorPower.map p (JordanBlock.unip K (p ^ 2 - w)) - 1) (p ^ 2 - w) := by
  have h1 : (TruncatedSymmetricAlgebra.mapDeg K p (JordanBlock.unip K w) p - 1) ^ (p ^ 2) = 0 :=
    (truncSymDegPShortExact hp hp0 (N := 2) (by omega) (by simpa using hw₁)).pow_eq_zero_right
      (symDegPKerEnd_pow_prime_pow hp hp0 (N := 2) (by omega) (by simpa using hw₁) hw₂)
  have h2 : (exteriorPower.map p (JordanBlock.unip K (p ^ 2 - w)) - 1) ^ (p ^ 2) = 0 :=
    sub_one_pow_eq_zero_of_pow_eq_one _ (Nat.one_le_pow 2 p hp.pos)
      (fun r hr0 hr => natCast_end_eq_zero_of_natCast_eq_zero
        (choose_prime_pow_eq_zero_of_natCast_eq_zero hp hp0 2 r hr0 hr))
      (JordanBlock.exteriorPower_unip_pow_prime_pow_eq_one hp hp0 (Nat.sub_le (p ^ 2) w) p)
  have hshift : HasParity p (JordanBlock.shift K (p ^ 2 + p - w)) w :=
    HasParity.shift fun _ => by
      obtain ⟨m, hm⟩ : Even (p ^ 2 + p) := by
        simpa [show p * (p + 1) = p ^ 2 + p by ring] using Nat.even_mul_succ_self p
      omega
  refine hasParity_iff_of_blockCount_eq_add (dvd_pow_self p (by omega)) h1 h2 hshift
    (decide (¬ Even p)) (fun c hc₁ hc₂ => ?_) (fun c hc₁ hc₂ => ?_)
  · by_cases hev : Even p
    · rcases hev.pow_of_ne_zero (by omega : 2 ≠ 0) with ⟨m, hm⟩
      simp only [hev, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]
      omega
    · rcases (Nat.not_even_iff_odd.mp hev).pow (n := 2) with ⟨m, hm⟩
      simp only [hev, not_false_eq_true, decide_true, ↓reduceIte]
      omega
  · rw [blockCount_truncSymDegP_sq hp hp0 hw₁ hw₂ hc₁ hc₂, blockCount_shift, add_comm]
    have hpos : p ^ 2 + p - w ≠ 0 := by have := hp.pos; omega
    by_cases hev : Even p <;> simp [hpos, hev]

end N2SymondsDuality

end Core
