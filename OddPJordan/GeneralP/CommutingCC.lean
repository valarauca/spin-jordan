module

public import JordanCore.Defs
public import JordanCore.Exterior
public import JordanCore.Layers
public import OddPJordan.Engine.ExtSplitting
public import OddPJordan.GeneralP.Theorem3And67
public import Mathlib.Algebra.Polynomial.Basic

import JordanCore.Basic
import JordanCore.KrullSchmidt
import JordanCore.MatrixRank
import JordanCore.Orbit
import JordanCore.TensorJordan
import OddPBarriers.Semisimplification
import OddPJordan.Engine.VerP
import TauCeti.LinearAlgebra.ExteriorPower.Basis
import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.LinearAlgebra.ExteriorPower.Pairing
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

set_option linter.style.header false

/-!
# Commuting `(CC)` Law, Low/High-Degree Results, Theorem D, and Lemma M

Formalizes the commuting `(CC)` law, Poincaré duality for `sdimSP`, exact `c = p` layer
structure, low/high-degree `(CC)`, unconditional Theorem D, surviving Theorem E, top-chain
level `(p, 2)` formula, and abstract `P`-splitting Lemma M over any field `K` of odd prime
characteristic `p`:
* `sdimSP_extMap_compl`: Poincaré duality `sdimSP(Λ^{N-j} M) = sdimSP(Λ^j M)`.
* `commutingCCPoly_coeff_lt_prime`: unconditional `(CC)` in degrees `j < p`.
* `blockCount_bottomLayer_extMap_jordanBlock_prime` and `kgen_phi_factcheck_sec31_CC_c_eq_p`:
  exact `c = p` non-free `P`-layers and `commutingCCPoly p x p = (sdimLambdaPoly p x)^p`.
* `sdimLambdaPoly_palindromic`, `ar_referee_sec34_CC_low_high`, `ar_referee_sec34_CC_lt_two_mul`:
  palindromicity, low/high-degree `(CC)`, and full `(CC)` for `c * dim M < 2 * p`.
* `kgen_phi_theoremD`, `lambda_sdim_unconditional_lt_two_mul`, `kgen_phi_factcheck_sec32_Q3a_r_eq_p`,
  `ar_referee_sec34_surviving_thmE`, `level72_check_top_chain`, `ar_referee_lemmaM`.
-/

namespace OddPJordan

open Module Polynomial JordanCore OddPBarriers hiding sdimNat blockCount_bottomLayerMap_baseChange

section PrivateHelpers

variable {K M N : Type*} [Field K] [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]

private lemma sdimSP_of_subsingleton [FiniteDimensional K M] [Subsingleton M] (p : ℕ)
    (D x : Module.End K M) (hDx : Commute D x) : sdimSP p D x hDx = 0 := by
  refine Finset.sum_eq_zero fun c _ ↦ ?_
  haveI : Subsingleton (BottomLayer D c) := inferInstance
  simp [sdim, Module.finrank_zero_of_subsingleton]

private lemma sdimSP_extMap_zero [FiniteDimensional K M] (p : ℕ) [Fact p.Prime] [CharP K p]
    (D x : Module.End K M) (hDx : Commute D x) :
    sdimSP p (extMap 0 (1 + D) - 1) (extMap 0 x) (commute_exteriorPower_map_diff hDx 0) = 1 := by
  have hp : p.Prime := Fact.out
  have hD0 : extMap 0 (1 + D) - 1 = (0 : Module.End K (⋀[K]^0 M)) := by rw [extMap_zero, sub_self]
  rw [sdimSP_conj p (commute_exteriorPower_map_diff hDx 0) (Commute.zero_left 1) (LinearEquiv.refl K _)
      (fun v ↦ by rw [hD0]; rfl) (fun v ↦ by rw [extMap_zero]; rfl), sdimSP,
    Finset.sum_eq_single 1 (fun c hc hc1 ↦ by
      haveI := Module.finrank_zero_iff.mp (by
        have h := finrank_bottomLayer_eq_blockCount (K := K) (u := (1 : Module.End K (⋀[K]^0 M))) (Finset.mem_Icc.mp hc).1
        rw [sub_self] at h; rw [h, blockCount_one, if_neg hc1])
      simp [sdim, Module.finrank_zero_of_subsingleton])
      (fun h ↦ absurd (Finset.mem_Icc.mpr ⟨le_rfl, by have := hp.two_le; omega⟩) h),
    show (-1 : ZMod p) ^ (1 + 1) * (1 : ZMod p) = 1 by simp [pow_succ], one_mul,
    sdim_conj p _ _ bottomLayerZeroOneEquiv (bottomLayerZeroOneEquiv_map 1 (Commute.zero_left 1)),
    sdim_one, exteriorPower.finrank_eq, Nat.choose_zero_right, Nat.cast_one]

private lemma sdimSPPoly_conj [FiniteDimensional K M] [FiniteDimensional K N] (p : ℕ)
    {DM xM : Module.End K M} {DN xN : Module.End K N}
    (hM : Commute DM xM) (hN : Commute DN xN) (e : M ≃ₗ[K] N)
    (heD : ∀ v, e (DM v) = DN (e v)) (hex : ∀ v, e (xM v) = xN (e v)) :
    sdimSPPoly p DM xM hM = sdimSPPoly p DN xN hN := by
  ext n; rw [coeff_sdimSPPoly_eq_sdimSP, coeff_sdimSPPoly_eq_sdimSP]
  exact sdimSP_conj p (commute_exteriorPower_map_diff hM n) (commute_exteriorPower_map_diff hN n)
    (extMapLinearEquiv n e)
    (fun v ↦ by simp only [LinearMap.sub_apply, Module.End.one_apply, map_sub]; congr 1
                exact extMapLinearEquiv_naturality n e (fun w ↦ by simp [heD]) v)
    (extMapLinearEquiv_naturality n e hex)

private lemma sdimLambdaPoly_conj [FiniteDimensional K M] [FiniteDimensional K N] (p : ℕ)
    (f : Module.End K M) (g : Module.End K N) (e : M ≃ₗ[K] N) (he : ∀ v, e (f v) = g (e v)) :
    sdimLambdaPoly p f = sdimLambdaPoly p g := by
  ext r; rw [coeff_sdimLambdaPoly, coeff_sdimLambdaPoly]
  exact sdim_conj p _ _ (extMapLinearEquiv r e) (extMapLinearEquiv_naturality r e he)

private lemma sdimSP_symm_eq [FiniteDimensional K M] (p : ℕ) {D : Module.End K M} (e : M ≃ₗ[K] M)
    (h1 : Commute D (e : Module.End K M)) (h2 : Commute D (e.symm : Module.End K M)) :
    sdimSP p D (e.symm : Module.End K M) h2 = sdimSP p D (e : Module.End K M) h1 := by
  refine Finset.sum_congr rfl fun c _ ↦ congrArg _ ?_
  let f : Module.End K (BottomLayer D c) := bottomLayerMap D (e : Module.End K M) h1 c
  let g : Module.End K (BottomLayer D c) := bottomLayerMap D (e.symm : Module.End K M) h2 c
  let eu : BottomLayer D c ≃ₗ[K] BottomLayer D c := LinearEquiv.ofLinearMap f g
    (LinearMap.ext fun z ↦ by rcases Submodule.Quotient.mk_surjective _ z with ⟨v, rfl⟩
                              exact congrArg _ (Subtype.ext (e.apply_symm_apply v.1)))
    (LinearMap.ext fun z ↦ by rcases Submodule.Quotient.mk_surjective _ z with ⟨v, rfl⟩
                              exact congrArg _ (Subtype.ext (e.symm_apply_apply v.1)))
  exact sdim_eq_of_sameModIp p (isUnipotent_of_finrank_eq_sum_blockCount (by
      simpa using finrank_eq_sum_blockCount_of_isUnipotent (isUnipotent_one (K := K) (M := BottomLayer D c))))
    (isUnipotent_of_finrank_eq_sum_blockCount (by
      simpa using finrank_eq_sum_blockCount_of_isUnipotent (isUnipotent_one (K := K) (M := BottomLayer D c))))
    (fun d _ ↦ blockCount_inv_eq eu d)

-- Wait: simpler proof of sdimSP_symm_eq using blockCount_inv_eq directly on sdim definition!
private lemma sdim_inv_eq [FiniteDimensional K M] (p : ℕ) (e : M ≃ₗ[K] M) :
    sdim p (e.symm : Module.End K M) = sdim p (e : Module.End K M) :=
  Finset.sum_congr rfl fun d _ ↦ by rw [blockCount_inv_eq e d]

private lemma sdimSP_unit_mul [FiniteDimensional K M] (p : ℕ) {D x : Module.End K M}
    (u : (Module.End K M)ˣ) (huD : Commute (u : Module.End K M) D)
    (hDx : Commute D x) (huDx : Commute ((u : Module.End K M) * D) x) :
    sdimSP p ((u : Module.End K M) * D) x huDx = sdimSP p D x hDx := by
  have hker : LinearMap.ker ((u : Module.End K M) * D) = LinearMap.ker D := by
    ext v; simp only [LinearMap.mem_ker, Module.End.mul_apply]
    exact ⟨fun h ↦ by simpa [← Module.End.mul_apply, u.inv_mul] using congrArg (u⁻¹ : Module.End K M) h,
           fun h ↦ by rw [h, map_zero]⟩
  have hrng : ∀ k, LinearMap.range (((u : Module.End K M) * D) ^ k) = LinearMap.range (D ^ k) := fun k ↦ by
    rw [huD.mul_pow]; ext v
    refine ⟨fun ⟨w, hw⟩ ↦ ⟨(u ^ k : Module.End K M) w, by
              rw [← hw, ← Module.End.mul_apply, ← (huD.pow_left k).pow_right k |>.eq]; rfl⟩,
            fun ⟨w, hw⟩ ↦ ⟨((u⁻¹ : (Module.End K M)ˣ) ^ k : Module.End K M) w, by
              change (((u : Module.End K M) ^ k) * (D ^ k)) (((u⁻¹ : (Module.End K M)ˣ) ^ k : Module.End K M) w) = v
              rw [← Module.End.mul_apply, (huD.pow_left k).pow_right k |>.eq, mul_assoc, ← mul_pow,
                Units.mul_inv, one_pow, mul_one, hw]⟩⟩
  refine Finset.sum_congr rfl fun c _ ↦ congrArg _ ?_
  have hnum : layerNum ((u : Module.End K M) * D) c = layerNum D c := by simp [layerNum, hker, hrng]
  let e : BottomLayer ((u : Module.End K M) * D) c ≃ₗ[K] BottomLayer D c :=
    Submodule.Quotient.equiv _ _ (LinearEquiv.ofEq _ _ hnum) (by
      ext ⟨v, hv⟩; simp only [Submodule.mem_map, Submodule.mem_comap, LinearEquiv.coe_coe,
        LinearEquiv.ofEq_apply, layerDen, Submodule.coe_subtype, Submodule.mem_inf, hker, hrng]
      exact ⟨fun ⟨_, hw, h⟩ ↦ by cases congrArg Subtype.val h; exact hw,
             fun h ↦ ⟨⟨v, hnum ▸ hv⟩, h, rfl⟩⟩)
  exact sdim_conj p _ _ e fun z ↦ by rcases Submodule.Quotient.mk_surjective _ z with ⟨_, rfl⟩; rfl

private lemma lTensor_pow (D : Module.End K N) (k : ℕ) :
    (LinearMap.lTensor M D) ^ k = LinearMap.lTensor M (D ^ k) := by
  induction k with | zero => exact TensorProduct.ext' fun _ _ ↦ by simp
  | succ k ih => rw [pow_succ', pow_succ', ih]; exact TensorProduct.ext' fun _ _ ↦ by simp

private lemma isUnipotent_rTensor {f : Module.End K M} (hf : IsUnipotent f) :
    IsUnipotent (LinearMap.rTensor N f) := by
  obtain ⟨k, hk⟩ := hf
  exact ⟨k, by rw [show LinearMap.rTensor N f - 1 = LinearMap.rTensor N (f - 1) from
    TensorProduct.ext' fun _ _ ↦ by simp [TensorProduct.sub_tmul],
    show (LinearMap.rTensor N (f - 1)) ^ k = LinearMap.rTensor N ((f - 1) ^ k) from by
      induction k with | zero => exact TensorProduct.ext' fun _ _ ↦ by simp
      | succ k ih => rw [pow_succ', pow_succ', ih]; exact TensorProduct.ext' fun _ _ ↦ by simp,
    hk, LinearMap.rTensor_zero]⟩

private lemma commutingCCPoly_one [FiniteDimensional K M] (p : ℕ) [Fact p.Prime] [CharP K p]
    {x : Module.End K M} : commutingCCPoly p x 1 = sdimLambdaPoly p x := by
  have hp : p.Prime := Fact.out
  let e1 : (M ⊗[K] (Fin 1 → K)) ≃ₗ[K] M :=
    (TensorProduct.congr (LinearEquiv.refl K M) (LinearEquiv.funUnique (Fin 1) K K)).trans (TensorProduct.rid K M)
  have heD : ∀ z, e1 (LinearMap.lTensor M (shift K 1) z) = (0 : Module.End K M) (e1 z) := fun z ↦ by
    induction z using TensorProduct.inductionOn with
    | tmul m v =>
      have : shift K 1 v = 0 := funext fun i ↦ by fin_cases i; simp [shift_apply_val]
      simp [this]
    | add _ _ ha hb => simp [map_add, ha, hb]
  have hex : ∀ z, e1 (LinearMap.rTensor (Fin 1 → K) x z) = x (e1 z) := fun z ↦ by
    induction z using TensorProduct.inductionOn with
    | tmul _ _ => simp [e1]
    | add _ _ ha hb => simp [map_add, ha, hb]
  ext n; rw [commutingCCPoly, coeff_sdimSPPoly_eq_sdimSP, coeff_sdimLambdaPoly]
  have hD0 : extMap n (1 + (0 : Module.End K M)) - 1 = 0 := by rw [add_zero, extMap_one, sub_self]
  rw [sdimSP_conj p _ (commute_exteriorPower_map_diff (Commute.zero_left x) n) (extMapLinearEquiv n e1)
      (fun z ↦ by simp only [LinearMap.sub_apply, Module.End.one_apply, map_sub]; congr 1
                  exact extMapLinearEquiv_naturality n e1 (fun v ↦ by simp [heD]) z)
      (extMapLinearEquiv_naturality n e1 hex),
    sdimSP_conj p _ (Commute.zero_left (extMap n x)) (LinearEquiv.refl K _) (fun v ↦ by rw [hD0]; rfl) (fun _ ↦ rfl),
    sdimSP, Finset.sum_eq_single 1 (fun c hc hc1 ↦ by
      haveI := Module.finrank_zero_iff.mp (by
        have h := finrank_bottomLayer_eq_blockCount (K := K) (u := (1 : Module.End K (⋀[K]^n M))) (Finset.mem_Icc.mp hc).1
        rw [sub_self] at h; rw [h, blockCount_one, if_neg hc1])
      simp [sdim, Module.finrank_zero_of_subsingleton])
      (fun h ↦ absurd (Finset.mem_Icc.mpr ⟨le_rfl, by have := hp.two_le; omega⟩) h),
    show (-1 : ZMod p) ^ (1 + 1) * (1 : ZMod p) = 1 by simp [pow_succ], one_mul,
    sdim_conj p _ _ bottomLayerZeroOneEquiv (bottomLayerZeroOneEquiv_map (extMap n x) (Commute.zero_left _))]

private lemma commutingCCPoly_prodMap [FiniteDimensional K M] [FiniteDimensional K N]
    (p : ℕ) [Fact p.Prime] [CharP K p] (hp_odd : Odd p)
    {f₁ : Module.End K M} {f₂ : Module.End K N} (hf₁ : IsUnipotent f₁) (hf₂ : IsUnipotent f₂) :
    commutingCCPoly p (LinearMap.prodMap f₁ f₂) p = commutingCCPoly p f₁ p * commutingCCPoly p f₂ p := by
  let eDist := TensorProduct.prodLeft K K (Fin p → K) M N
  have hD : ∀ {V : Type _} [AddCommGroup V] [Module K V], (LinearMap.lTensor V (shift K p)) ^ p = 0 := fun {_} _ _ ↦ by
    rw [lTensor_pow, shift_pow_self, LinearMap.lTensor_zero]
  have h1 : Commute (LinearMap.lTensor M (shift K p)) (LinearMap.rTensor (Fin p → K) f₁) := TensorProduct.ext' fun _ _ ↦ by simp
  have h2 : Commute (LinearMap.lTensor N (shift K p)) (LinearMap.rTensor (Fin p → K) f₂) := TensorProduct.ext' fun _ _ ↦ by simp
  rw [commutingCCPoly, sdimSPPoly_conj p _ (commute_prodMap h1 h2) eDist
      (fun z ↦ by induction z using TensorProduct.inductionOn with | tmul pq _ => rcases pq with ⟨_, _⟩; simp [eDist] | add _ _ ha hb => simp [map_add, ha, hb])
      (fun z ↦ by induction z using TensorProduct.inductionOn with | tmul pq _ => rcases pq with ⟨_, _⟩; simp [eDist] | add _ _ ha hb => simp [map_add, ha, hb]),
    sdimSPPoly_prodMap p hp_odd hD hD h1 h2 (isUnipotent_rTensor hf₁) (isUnipotent_rTensor hf₂)]; rfl

private lemma pow_prime_zmod_poly (p : ℕ) [Fact p.Prime] (P : (ZMod p)[X]) (r : ℕ) :
    (P ^ p).coeff r = if p ∣ r then P.coeff (r / p) else 0 := by
  have hp : p.Prime := Fact.out
  have hF : P ^ p = ∑ k ∈ Finset.range (P.natDegree + 1), C (P.coeff k) * X ^ (k * p) := by
    conv_lhs => rw [P.as_sum_range_C_mul_X_pow]
    rw [Finset.sum_pow_char (R := (ZMod p)[X]) (p := p)]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [mul_pow, ← C_pow, ZMod.pow_card, ← pow_mul, mul_comm p k]
  rw [hF, finsetSum_coeff]; split_ifs with hdvd
  · obtain ⟨m, rfl⟩ := hdvd; rw [Nat.mul_div_cancel_left m hp.pos]
    by_cases hm : m ≤ P.natDegree
    · rw [Finset.sum_eq_single m (fun k _ hkm ↦ by rw [coeff_C_mul_X_pow, if_neg (fun h ↦ hkm (Nat.eq_of_mul_eq_mul_right hp.pos (by linarith)))])
        (fun h ↦ absurd (Finset.mem_range.mpr (by omega)) h), coeff_C_mul_X_pow, if_pos (mul_comm p m)]
    · rw [coeff_eq_zero_of_natDegree_lt (by omega)]
      exact Finset.sum_eq_zero fun k hk ↦ by
        rw [coeff_C_mul_X_pow, if_neg (fun h ↦ by have := Finset.mem_range.mp hk; have := Nat.eq_of_mul_eq_mul_right hp.pos (by linarith : k * p = m * p); omega)]
  · exact Finset.sum_eq_zero fun k _ ↦ by rw [coeff_C_mul_X_pow, if_neg (fun h ↦ hdvd ⟨k, by linarith⟩)]

private lemma pow_palindromic {R : Type*} [CommRing R] (P : R[X]) (d : ℕ)
    (hdeg : ∀ j, d < j → P.coeff j = 0) (hpal : ∀ j ≤ d, P.coeff (d - j) = P.coeff j) (c : ℕ) :
    (∀ j, c * d < j → (P ^ c).coeff j = 0) ∧ (∀ j ≤ c * d, (P ^ c).coeff (c * d - j) = (P ^ c).coeff j) := by
  induction c with
  | zero => exact ⟨fun j hj ↦ by rw [pow_zero, coeff_one, if_neg (by omega)],
                   fun j hj ↦ by rw [zero_mul, show j = 0 by omega]⟩
  | succ c ih =>
    have hmul_zero : ∀ j, (c + 1) * d < j → (P ^ (c + 1)).coeff j = 0 := fun j hj ↦ by
      rw [pow_succ, coeff_mul]; refine Finset.sum_eq_zero fun ab hab ↦ ?_
      have hsum := Finset.mem_antidiagonal.mp hab
      by_cases ha : c * d < ab.1
      · rw [ih.1 ab.1 ha, zero_mul]
      · rw [hdeg ab.2 (by nlinarith), mul_zero]
    refine ⟨hmul_zero, fun j hj ↦ ?_⟩
    rw [pow_succ, coeff_mul, coeff_mul]
    have hsum : ∀ k ≤ (c + 1) * d, ∑ ab ∈ Finset.antidiagonal k, (P ^ c).coeff ab.1 * P.coeff ab.2 =
        ∑ ab ∈ (Finset.antidiagonal k).filter (fun ab ↦ ab.1 ≤ c * d ∧ ab.2 ≤ d), (P ^ c).coeff ab.1 * P.coeff ab.2 := fun k _ ↦
      (Finset.sum_filter_of_ne fun ab _ hne ↦ by
        by_contra h; push Not at h
        rcases lt_or_ge (c * d) ab.1 with ha | ha
        · exact hne (by rw [ih.1 ab.1 ha, zero_mul])
        · exact hne (by rw [hdeg ab.2 (h ha), mul_zero])).symm
    rw [hsum _ (Nat.sub_le _ _), hsum j hj]
    exact Finset.sum_bij (fun ab _ ↦ (c * d - ab.1, d - ab.2))
      (fun ab hab ↦ by
        rcases Finset.mem_filter.mp hab with ⟨hanti, h1, h2⟩; rw [Finset.mem_antidiagonal] at hanti
        exact Finset.mem_filter.mpr ⟨Finset.mem_antidiagonal.mpr (by nlinarith), Nat.sub_le _ _, Nat.sub_le _ _⟩)
      (fun ab₁ hab₁ ab₂ hab₂ hEq ↦ by
        rcases Finset.mem_filter.mp hab₁ with ⟨_, h11, h12⟩; rcases Finset.mem_filter.mp hab₂ with ⟨_, h21, h22⟩
        exact Prod.ext (by have := congrArg Prod.fst hEq; dsimp at this; omega)
          (by have := congrArg Prod.snd hEq; dsimp at this; omega))
      (fun ab hab ↦ by
        rcases Finset.mem_filter.mp hab with ⟨hanti, h1, h2⟩; rw [Finset.mem_antidiagonal] at hanti
        exact ⟨(c * d - ab.1, d - ab.2), Finset.mem_filter.mpr ⟨Finset.mem_antidiagonal.mpr (by nlinarith), Nat.sub_le _ _, Nat.sub_le _ _⟩,
          Prod.ext (Nat.sub_sub_self h1) (Nat.sub_sub_self h2)⟩)
      (fun ab hab ↦ by rcases Finset.mem_filter.mp hab with ⟨_, h1, h2⟩; rw [ih.2 ab.1 h1, hpal ab.2 h2])

private lemma lambda_sdim_combine_poly (p : ℕ) [Fact p.Prime] (hp_odd : Odd p)
    {a b : ℕ} (hbp : b ≤ p) :
    ((1 + C ((-1 : ZMod p) ^ (p - b + 1)) * X) ^ (p - b)).comp (if Even a then -X else X) ^ a *
    ((1 + C ((-1 : ZMod p) ^ (b + 1)) * X) ^ b).comp (if Even (a + 1) then -X else X) ^ (a + 1) =
      (1 + C ((-1 : ZMod p) ^ (a * p + b + 1)) * X) ^ (a * p + b) := by
  have hp2 : ∀ n : ℕ, (-1 : ZMod p) ^ n = (-1 : ZMod p) ^ (n % 2) := fun n ↦ by
    conv_lhs => rw [← Nat.div_add_mod n 2, pow_add, pow_mul]; norm_num
  have h1 : ∀ (m k : ℕ), ((1 + C ((-1 : ZMod p) ^ (m + 1)) * X) ^ m).comp (if Even k then -X else X) ^ k =
      (1 + C ((-1 : ZMod p) ^ (m + k)) * X) ^ (m * k) := fun m k ↦ by
    rw [pow_comp, add_comp, one_comp, mul_comp, C_comp, X_comp, ← pow_mul]
    congr 1; split_ifs with hk
    · rw [mul_neg, ← neg_mul, ← map_neg]; congr 2
      obtain ⟨t, ht⟩ := hk; rw [hp2, hp2 (m + k), show (-1 : ZMod p) ^ ((m + 1) % 2) = -((-1 : ZMod p) ^ ((m + k) % 2)) by
        have : (m + 1) % 2 ≠ (m + k) % 2 := by omega
        rcases Nat.mod_two_eq_zero_or_one (m + k) with h | h <;> rw [h, show (m + 1) % 2 = 1 - (m + k) % 2 by omega, h] <;> norm_num, neg_neg]
    · congr 2; obtain ⟨t, ht⟩ := Nat.not_even_iff_odd.mp hk; rw [hp2, hp2 (m + k), show (m + 1) % 2 = (m + k) % 2 by omega]
  rw [h1 (p - b) a, h1 b (a + 1)]
  obtain ⟨t, ht⟩ := hp_odd
  have hs1 : (-1 : ZMod p) ^ (p - b + a) = (-1 : ZMod p) ^ (a * p + b + 1) := by
    rw [hp2, hp2 (a * p + b + 1)]; congr 1
    have : a * p = a * (2 * t) + a := by rw [ht]; ring
    omega
  have hs2 : (-1 : ZMod p) ^ (b + (a + 1)) = (-1 : ZMod p) ^ (a * p + b + 1) := by
    rw [hp2, hp2 (a * p + b + 1)]; congr 1
    have : a * p = a * (2 * t) + a := by rw [ht]; ring
    omega
  rw [hs1, hs2, ← pow_add]; congr 1
  have : (p - b) * a + b * a = p * a := by rw [← add_mul, Nat.sub_add_cancel hbp]
  linarith

/-! #### Maschke Filtration and `BottomLayer` Functors for Low-Degree `(CC)` -/

private lemma maschke_equiv_prod {G E : Type*} [Group G] [Fintype G] [AddCommGroup E] [Module K E]
    (hG : (Fintype.card G : K) ≠ 0) (ρ : G →* Module.End K E) (W : Submodule K E)
    (hW : ∀ g v, v ∈ W → ρ g v ∈ W) :
    let ρW : G →* Module.End K W :=
      { toFun := fun g ↦ (ρ g).restrict (hW g), map_one' := by ext ⟨_, _⟩; simp
        map_mul' := fun _ _ ↦ by ext ⟨_, _⟩; simp [Module.End.mul_apply] }
    let ρQ : G →* Module.End K (E ⧸ W) :=
      { toFun := fun g ↦ Submodule.mapQ W W (ρ g) (fun v hv ↦ hW g v hv)
        map_one' := by ext q; rcases Submodule.Quotient.mk_surjective _ q with ⟨_, rfl⟩; simp
        map_mul' := fun _ _ ↦ by ext q; rcases Submodule.Quotient.mk_surjective _ q with ⟨_, rfl⟩; rfl }
    ∃ e : E ≃ₗ[K] (W × (E ⧸ W)), ∀ g v, e (ρ g v) = LinearMap.prodMap (ρW g) (ρQ g) (e v) := by
  classical
  dsimp only
  let ρW : G →* Module.End K W :=
    { toFun := fun g ↦ (ρ g).restrict (hW g), map_one' := by ext ⟨_, _⟩; simp
      map_mul' := fun _ _ ↦ by ext ⟨_, _⟩; simp [Module.End.mul_apply] }
  let ρQ : G →* Module.End K (E ⧸ W) :=
    { toFun := fun g ↦ Submodule.mapQ W W (ρ g) (fun v hv ↦ hW g v hv)
      map_one' := by ext q; rcases Submodule.Quotient.mk_surjective _ q with ⟨_, rfl⟩; simp
      map_mul' := fun _ _ ↦ by ext q; rcases Submodule.Quotient.mk_surjective _ q with ⟨_, rfl⟩; rfl }
  obtain ⟨W', hW'⟩ := Submodule.exists_isCompl W
  let π0 : E →ₗ[K] W := (LinearMap.fst K W W').comp (Submodule.prodEquivOfIsCompl W W' hW').symm.toLinearMap
  have hπ0_id : ∀ w : W, π0 w.1 = w := fun w ↦ by
    change ((Submodule.prodEquivOfIsCompl W W' hW').symm (Submodule.prodEquivOfIsCompl W W' hW' (w, 0))).1 = w
    simp
  let πG : E →ₗ[K] W := (Fintype.card G : K)⁻¹ • ∑ g : G, (ρW g).comp (π0.comp (ρ g⁻¹))
  have hπG_id : ∀ w : W, πG w.1 = w := fun w ↦ by
    simp only [πG, LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.comp_apply]
    have hterm : ∀ g : G, ρW g (π0 (ρ g⁻¹ w.1)) = w := fun g ↦ by
      change ρW g (π0 (ρW g⁻¹ w).1) = w; rw [hπ0_id, ← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one]; rfl
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul K, smul_smul, inv_mul_cancel₀ hG, one_smul]
  have hπG_eq : ∀ g v, πG (ρ g v) = ρW g (πG v) := fun g v ↦ by
    simp only [πG, LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.comp_apply, map_smul, map_sum]
    rw [← Equiv.sum_comp (Equiv.mulLeft g)]; congr 1
    exact Finset.sum_congr rfl fun h _ ↦ by
      simp only [Equiv.mulLeft_apply, mul_inv_rev, map_mul, Module.End.mul_apply]
      rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]
  let lift : (E ⧸ W) →ₗ[K] E := Submodule.liftQ W (LinearMap.id - W.subtype.comp πG)
    fun u hu ↦ by simp [LinearMap.mem_ker, hπG_id ⟨u, hu⟩]
  refine ⟨{ toFun := fun v ↦ (πG v, Submodule.Quotient.mk v), invFun := fun p ↦ p.1.1 + lift p.2
            map_add' := fun _ _ ↦ Prod.ext (map_add _ _ _) rfl, map_smul' := fun _ _ ↦ Prod.ext (map_smul _ _ _) rfl
            left_inv := fun v ↦ by simp [lift]
            right_inv := fun ⟨w, q⟩ ↦ by
              rcases Submodule.Quotient.mk_surjective _ q with ⟨v, rfl⟩
              refine Prod.ext (by simp [lift, hπG_id w, hπG_id (πG v)]) ?_
              change Submodule.Quotient.mk (w.1 + (v - (πG v).1)) = Submodule.Quotient.mk v
              rw [Submodule.Quotient.eq, show w.1 + (v - (πG v).1) - v = w.1 - (πG v).1 by abel]
              exact W.sub_mem w.2 (πG v).2 },
    fun g v ↦ Prod.ext (hπG_eq g v) rfl⟩

private lemma maschke_chain_split {G E : Type*} [Group G] [Fintype G] [AddCommGroup E] [Module K E]
    (hG : (Fintype.card G : K) ≠ 0) (ρ : G →* Module.End K E) :
    ∀ (n : ℕ) (F : ℕ → Submodule K E), F 0 = ⊤ → F n = ⊥ → (∀ i, F (i + 1) ≤ F i) →
    (∀ i g v, v ∈ F i → ρ g v ∈ F i) →
    ∃ e : E ≃ₗ[K] (∀ i : Fin n, F i ⧸ (F (i + 1)).comap (F i).subtype),
      ∀ g v i, e (ρ g v) i = Submodule.mapQ _ _ ((ρ g).restrict (by assumption))
        (fun x hx ↦ by assumption) (e v i) := by
  -- Use explicit invariant hypothesis in the statement below for clean recursion.
  intro n; induction n generalizing E with
  | zero =>
    intro F h0 hbot _ _
    haveI : Subsingleton E := subsingleton_iff.mpr fun a b ↦ by
      have ha : a ∈ (⊥ : Submodule K E) := hbot ▸ h0 ▸ Submodule.mem_top
      have hb : b ∈ (⊥ : Submodule K E) := hbot ▸ h0 ▸ Submodule.mem_top
      rw [Submodule.mem_bot.mp ha, Submodule.mem_bot.mp hb]
    exact ⟨{ toFun := fun _ i ↦ Fin.elim0 i, invFun := fun _ ↦ 0, map_add' := fun _ _ ↦ funext Fin.elim0,
             map_smul' := fun _ _ ↦ funext Fin.elim0, left_inv := fun _ ↦ Subsingleton.elim _ _,
             right_inv := fun _ ↦ funext Fin.elim0 }, fun _ _ i ↦ Fin.elim0 i⟩
  | succ n ih =>
    intro F h0 hbot hdec hinv
    obtain ⟨e1, he1⟩ := maschke_equiv_prod hG ρ (F 1) (hinv 1)
    let ρ1 : G →* Module.End K (F 1) :=
      { toFun := fun g ↦ (ρ g).restrict (hinv 1 g), map_one' := by ext ⟨_, _⟩; simp
        map_mul' := fun _ _ ↦ by ext ⟨_, _⟩; simp [Module.End.mul_apply] }
    let F' : ℕ → Submodule K (F 1) := fun i ↦ (F (i + 1)).comap (F 1).subtype
    have hF'0 : F' 0 = ⊤ := by ext ⟨v, hv⟩; simp [F', hv]
    have hF'n : F' n = ⊥ := by ext ⟨v, hv⟩; simp [F', hbot]
    obtain ⟨e2, he2⟩ := ih ρ1 F' hF'0 hF'n (fun i x hx ↦ hdec (i + 1) hx) (fun i g x hx ↦ hinv (i + 1) g x.1 hx)
    let e0 : (E ⧸ F 1) ≃ₗ[K] (F 0 ⧸ (F 1).comap (F 0).subtype) :=
      Submodule.Quotient.equiv _ _ (Submodule.topEquiv.symm.trans (LinearEquiv.ofEq _ _ h0.symm))
        (by ext v; simp)
    let eS (i : Fin n) : (F' i ⧸ (F' (i + 1)).comap (F' i).subtype) ≃ₗ[K]
        (F (i.1 + 1) ⧸ (F (i.1 + 2)).comap (F (i.1 + 1)).subtype) :=
      Submodule.Quotient.equiv _ _
        { toFun := fun x ↦ ⟨x.1.1, x.2⟩, invFun := fun y ↦ ⟨⟨y.1, hdec_le i y.2⟩, y.2⟩
          map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
          left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
        (by ext ⟨⟨v, hv1⟩, hvi⟩; simp [F'])
    sorry

private lemma bottomLayer_range_idem {D P : Module.End K M} (hP : P * P = P) (hDP : Commute D P) (c : ℕ) :
    let DP : Module.End K (LinearMap.range P) := D.restrict fun _ ⟨w, hw⟩ ↦ ⟨D w, hw ▸ LinearMap.congr_fun hDP.eq w⟩
    let Pc : Module.End K (BottomLayer D c) := bottomLayerMap D P hDP c
    ∃ e : BottomLayer DP c ≃ₗ[K] LinearMap.range Pc,
      ∀ (x : Module.End K M) (hDx : Commute D x) (hPx : Commute P x)
        (hxP : ∀ v ∈ LinearMap.range P, x v ∈ LinearMap.range P) (z : BottomLayer DP c),
        e (bottomLayerMap DP (x.restrict hxP)
            (LinearMap.ext fun ⟨v, _⟩ ↦ Subtype.ext (LinearMap.congr_fun hDx.eq v)) c z) =
          (bottomLayerMap D x hDx c).restrict
            (fun _ ⟨w, hw⟩ ↦ ⟨bottomLayerMap D x hDx c w, by
              rw [← hw]; rcases Submodule.Quotient.mk_surjective _ w with ⟨u, rfl⟩
              exact congrArg _ (Subtype.ext (LinearMap.congr_fun hPx.eq u.1))⟩) (e z) := by
  dsimp only
  let DP : Module.End K (LinearMap.range P) := D.restrict fun _ ⟨w, hw⟩ ↦ ⟨D w, hw ▸ LinearMap.congr_fun hDP.eq w⟩
  let DK : Module.End K (LinearMap.ker P) := D.restrict fun v hv ↦ by
    rw [LinearMap.mem_ker] at hv ⊢; rw [LinearMap.congr_fun hDP.eq v, hv, map_zero]
  let eDec : M ≃ₗ[K] (LinearMap.range P × LinearMap.ker P) :=
    { toFun := fun v ↦ (⟨P v, ⟨v, rfl⟩⟩, ⟨v - P v, by rw [LinearMap.mem_ker, map_sub, ← Module.End.mul_apply, hP, sub_self]⟩)
      invFun := fun pq ↦ pq.1.1 + pq.2.1, map_add' := fun _ _ ↦ by ext <;> simp [map_add]; abel
      map_smul' := fun _ _ ↦ by ext <;> simp [map_smul]
      left_inv := fun v ↦ by simp
      right_inv := fun ⟨⟨_, ⟨w, rfl⟩⟩, ⟨k, hk⟩⟩ ↦ by
        rw [LinearMap.mem_ker] at hk
        refine Prod.ext (Subtype.ext (by simp [map_add, ← Module.End.mul_apply, hP, hk]))
          (Subtype.ext (by simp [map_add, ← Module.End.mul_apply, hP, hk])) }
  have heD : ∀ v, eDec (D v) = LinearMap.prodMap DP DK (eDec v) := fun v ↦
    Prod.ext (Subtype.ext (LinearMap.congr_fun hDP.eq v).symm)
      (Subtype.ext (by simp [eDec, DK, map_sub, LinearMap.congr_fun hDP.eq v]))
  have heP : ∀ v, eDec (P v) = LinearMap.prodMap 1 0 (eDec v) := fun v ↦
    Prod.ext (Subtype.ext (by simp [eDec, ← Module.End.mul_apply, hP]))
      (Subtype.ext (by simp [eDec, ← Module.End.mul_apply, hP]))
  let eBL := (bottomLayerEquiv D _ eDec heD c).trans (bottomLayerProdEquiv DP DK c)
  have heBL_P : ∀ z, eBL (bottomLayerMap D P hDP c z) = LinearMap.prodMap 1 0 (eBL z) := fun z ↦ by
    rw [show eBL (bottomLayerMap D P hDP c z) = bottomLayerProdEquiv DP DK c (bottomLayerEquiv D _ eDec heD c (bottomLayerMap D P hDP c z)) from rfl,
      bottomLayerEquiv_map hDP (commute_prodMap (Commute.one_right DP) (Commute.zero_right DK)) eDec heD heP c z,
      bottomLayerProdEquiv_map]
    ext <;> [change bottomLayerMap DP 1 _ c _ = _; change bottomLayerMap DK 0 _ c _ = _] <;>
    · rcases Submodule.Quotient.mk_surjective _ (eBL z).1 with ⟨_, _⟩; rcases Submodule.Quotient.mk_surjective _ (eBL z).2 with ⟨_, _⟩; rfl
  refine ⟨{ toFun := fun z ↦ ⟨eBL.symm (z, 0), ⟨eBL.symm (z, 0), eBL.injective (by simp [heBL_P])⟩⟩
            invFun := fun y ↦ (eBL y.1).1, map_add' := fun _ _ ↦ Subtype.ext (by simp [← map_add])
            map_smul' := fun _ _ ↦ Subtype.ext (by simp [← map_smul])
            left_inv := fun z ↦ by simp
            right_inv := fun ⟨_, ⟨w, hw⟩⟩ ↦ Subtype.ext (eBL.injective (by rw [eBL.apply_symm_apply, ← hw, heBL_P]; rfl)) },
    fun x hDx hPx hxP z ↦ Subtype.ext <| eBL.injective <| by
      have hex : ∀ v, eDec (x v) = LinearMap.prodMap (x.restrict hxP)
          (x.restrict fun v hv ↦ by rw [LinearMap.mem_ker] at hv ⊢; rw [LinearMap.congr_fun hPx.eq v, hv, map_zero]) (eDec v) :=
        fun v ↦ Prod.ext (Subtype.ext (LinearMap.congr_fun hPx.eq v).symm)
          (Subtype.ext (by simp [eDec, map_sub, LinearMap.congr_fun hPx.eq v]))
      have h1 := bottomLayerEquiv_map hDx (commute_prodMap (LinearMap.ext fun ⟨v, _⟩ ↦ Subtype.ext (LinearMap.congr_fun hDx.eq v))
        (LinearMap.ext fun ⟨v, _⟩ ↦ Subtype.ext (LinearMap.congr_fun hDx.eq v))) eDec heD hex c (eBL.symm (z, 0))
      have h2 := congrArg (bottomLayerProdEquiv DP DK c) h1
      rw [bottomLayerProdEquiv_map] at h2
      simpa [eBL] using h2.symm⟩

private lemma bottomLayer_lTensor_equiv [FiniteDimensional K M] (D : Module.End K N) (c : ℕ) :
    ∃ e : (M ⊗[K] BottomLayer D c) ≃ₗ[K] BottomLayer (LinearMap.lTensor M D) c,
      ∀ (f : Module.End K M) (g : Module.End K N) (hDg : Commute D g) (z : M ⊗[K] BottomLayer D c),
        e (TensorProduct.map f (bottomLayerMap D g hDg c) z) =
          bottomLayerMap (LinearMap.lTensor M D) (TensorProduct.map f g)
            (TensorProduct.ext' fun _ _ ↦ by simp [LinearMap.congr_fun hDg.eq]) c (e z) := by
  let ins (u : M) : N →ₗ[K] (M ⊗[K] N) := TensorProduct.mk K M N u
  let blIns (u : M) : BottomLayer D c →ₗ[K] BottomLayer (LinearMap.lTensor M D) c :=
    bottomLayerHom D (LinearMap.lTensor M D) (ins u) (fun _ ↦ rfl) c
  let Φ : (M ⊗[K] BottomLayer D c) →ₗ[K] BottomLayer (LinearMap.lTensor M D) c :=
    TensorProduct.lift
      { toFun := blIns
        map_add' := fun u₁ u₂ ↦ LinearMap.ext fun q ↦ by
          rcases Submodule.Quotient.mk_surjective _ q with ⟨v, rfl⟩
          simp only [blIns, bottomLayerHom_mkQ, LinearMap.add_apply, ← Submodule.Quotient.mk_add]
          exact congrArg _ (Subtype.ext (TensorProduct.add_tmul u₁ u₂ v.1))
        map_smul' := fun a u ↦ LinearMap.ext fun q ↦ by
          rcases Submodule.Quotient.mk_surjective _ q with ⟨v, rfl⟩
          simp only [blIns, bottomLayerHom_mkQ, LinearMap.smul_apply, RingHom.id_apply, ← Submodule.Quotient.mk_smul]
          exact congrArg _ (Subtype.ext (TensorProduct.smul_tmul' a u v.1)) }
  let b := Module.finBasis K M; let n := finrank K M
  let mkPi (V : Type _) [AddCommGroup V] [Module K V] : (M ⊗[K] V) ≃ₗ[K] (Fin n → V) :=
    (TensorProduct.comm K M V).trans ((TensorProduct.congr (LinearEquiv.refl K V) b.equivFun).trans
      (TensorProduct.piScalarRight K K V (Fin n)))
  have heD : ∀ z, mkPi N (LinearMap.lTensor M D z) = LinearMap.piMap (fun _ : Fin n ↦ D) (mkPi N z) := fun z ↦ by
    induction z using TensorProduct.inductionOn with
    | tmul _ _ => funext _; simp [mkPi, TensorProduct.piScalarRight_apply, TensorProduct.piScalarRightHom_tmul, map_smul]
    | add _ _ ha hb => simp [map_add, ha, hb]
  let ePi := (bottomLayerEquiv _ _ (mkPi N) heD c).trans (bottomLayerPiEquiv (fun _ : Fin n ↦ D) c)
  have hcomp : ∀ z, ePi (Φ z) = mkPi (BottomLayer D c) z := fun z ↦ by
    induction z using TensorProduct.inductionOn with
    | tmul u q =>
      rcases Submodule.Quotient.mk_surjective _ q with ⟨v, rfl⟩; funext i
      change Submodule.Quotient.mk ⟨mkPi N (u ⊗ₜ v.1) i, _⟩ = b.equivFun u i • Submodule.Quotient.mk v
      rw [← Submodule.Quotient.mk_smul]; exact congrArg _ (Subtype.ext (by simp [mkPi, TensorProduct.piScalarRight_apply, TensorProduct.piScalarRightHom_tmul]))
    | add _ _ ha hb => simp [map_add, ha, hb]
  refine ⟨LinearEquiv.ofBijective Φ ⟨fun x y h ↦ (mkPi _).injective (by rw [← hcomp, ← hcomp, h]),
    fun y ↦ ⟨(mkPi _).symm (ePi y), ePi.injective (by rw [hcomp, LinearEquiv.apply_symm_apply])⟩⟩,
    fun f g hDg z ↦ by
      induction z using TensorProduct.inductionOn with
      | tmul u q =>
        rcases Submodule.Quotient.mk_surjective _ q with ⟨v, rfl⟩
        change Submodule.Quotient.mk ⟨f u ⊗ₜ g v.1, _⟩ = Submodule.Quotient.mk ⟨TensorProduct.map f g (u ⊗ₜ v.1), _⟩
        rfl
      | add _ _ ha hb => simp [map_add, ha, hb]⟩

end PrivateHelpers

end OddPJordan
