module

public import JordanCore.Defs
public import JordanCore.Exterior
public import JordanCore.Orbit
public import OddPJordan.Ten.TenHeller
public import OddPJordan.Ten.LucasClosure
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.GroupTheory.Perm.Sign

import JordanCore.Basic
import JordanCore.KrullSchmidt
import JordanCore.TensorJordan
import OddPJordan.Engine.VerP
import OddPJordan.Ten.TheoremT
import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Log
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

set_option linter.style.header false

/-!
# Unconditional Theorems 3, 6, 7, Proposition 4, and Below-`p` Parity (`OddPJordan.GeneralP.Theorem3And67`)
-/

namespace OddPJordan

open Module JordanCore Polynomial
open scoped TensorProduct

/-! ### Private Helpers -/

section PrivateHelpers

variable {K : Type*} [Field K]

private lemma commute_apply {V : Type*} [AddCommGroup V] [Module K V]
    {P f : Module.End K V} (h : Commute P f) (x : V) : P (f x) = f (P x) :=
  LinearMap.congr_fun h.eq x

private lemma pi_eq_sum_single {ι : Type*} [Fintype ι] [DecidableEq ι] (v : ι → K) :
    v = ∑ x : ι, v x • Pi.single x (1 : K) := funext fun y ↦ by
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single y (fun _ _ h ↦ by simp [Pi.single_eq_of_ne (Ne.symm h)])
    (fun h ↦ absurd (Finset.mem_univ _) h), Pi.single_eq_same, mul_one]

private lemma isUnipotent_restrict {V : Type*} [AddCommGroup V] [Module K V]
    {f : Module.End K V} {S : Submodule K V} (hf : IsUnipotent f) (hS : ∀ x ∈ S, f x ∈ S) :
    IsUnipotent (LinearMap.restrict f hS) := by
  obtain ⟨n, hn⟩ := hf
  have hpow : ∀ m (x : S), (((LinearMap.restrict f hS - 1) ^ m) x : V) = ((f - 1) ^ m) x.1 := fun m ↦ by
    induction m with
    | zero => intro _; rfl
    | succ m ih => intro x; rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, ← ih]; rfl
  exact ⟨n, LinearMap.ext fun x ↦ Subtype.ext (by rw [hpow n x, hn]; rfl)⟩

private lemma isUnipotent_extMapBasisOp {d : ℕ} (b : ℕ) {h : Module.End K (Fin d → K)}
    (hh : IsUnipotent h) : IsUnipotent (extMapBasisOp b h) := by
  let B := (Pi.basisFun K (Fin d)).exteriorPower b
  exact isUnipotent_conj B.equivFun.symm (fun _ ↦ by
    simp only [extMapBasisOp, B, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearEquiv.symm_apply_apply]) (isUnipotent_extMap hh b)

private lemma neg_one_pow_succ_of_even {p n : ℕ} (hn : Even n) : (-1 : ZMod p) ^ (n + 1) = -1 := by
  obtain ⟨r, hr⟩ := hn; rw [hr, show r + r + 1 = 2 * r + 1 by omega, pow_succ, pow_mul]; norm_num

private lemma even_p_sq_sub_p_add_two {p : ℕ} (hp : p.Prime) (hp_odd : Odd p) :
    Even (p ^ 2 - p + 2) := by
  obtain ⟨s, hs⟩ := hp_odd.pow (n := 2); obtain ⟨t, ht⟩ := hp_odd
  have : p ≤ p ^ 2 := by nlinarith [hp.two_le]
  exact ⟨s - t + 1, by omega⟩

private lemma sum_fiberwise_nonDvd (p B : ℕ) {k : ℕ} (a : Fin k → ℕ) (ha_pos : ∀ j, 1 ≤ a j)
    (cnt : ℕ → ℕ) (hcard : ∀ d, 1 ≤ d → cnt d = (Finset.univ.filter fun j : Fin k ↦ a j = d).card)
    (hbound : ∀ j, a j ≤ B) (F : ℕ → ℕ) (hF_dvd : ∀ j, p ∣ a j → F (a j) = 0) :
    (∑ j : Fin k, F (a j)) = ∑ d ∈ (Finset.Icc 1 B).filter (fun d ↦ ¬ p ∣ d), cnt d * F d := by
  classical
  have hsplit : (∑ j : Fin k, F (a j)) = ∑ j ∈ Finset.univ.filter (fun j : Fin k ↦ ¬ p ∣ a j), F (a j) := by
    rw [← Finset.sum_subset (Finset.filter_subset _ Finset.univ)]
    intro j _ hnot; simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hnot
    exact hF_dvd j hnot
  have hmaps : ∀ j ∈ Finset.univ.filter (fun j : Fin k ↦ ¬ p ∣ a j),
      a j ∈ (Finset.Icc 1 B).filter (fun d ↦ ¬ p ∣ d) := fun j hj ↦ by
    rw [Finset.mem_filter] at hj ⊢; exact ⟨Finset.mem_Icc.mpr ⟨ha_pos j, hbound j⟩, hj.2⟩
  rw [hsplit, ← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  rw [Finset.mem_filter, Finset.mem_Icc] at hd
  rw [Finset.sum_congr rfl (fun j hj ↦ by rw [(Finset.mem_filter.mp hj).2]),
    Finset.sum_const, smul_eq_mul, hcard d hd.1.1]
  congr 2; ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨h ▸ hd.2, h⟩⟩

private lemma jordanBlock_bound_of_piMap {V : Type*} [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] {f : Module.End K V} (hf : IsUnipotent f) {k : ℕ} {a : Fin k → ℕ}
    (ha_pos : ∀ j, 0 < a j)
    (hcard : ∀ d, 0 < d → blockCount f d = (Finset.univ.filter fun j : Fin k ↦ a j = d).card)
    (j : Fin k) : a j ≤ finrank K V := by
  have hpos : 0 < blockCount f (a j) := by
    rw [hcard (a j) (ha_pos j)]
    exact Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, rfl⟩⟩
  by_contra hgt; have := blockCount_eq_zero_of_isUnipotent hf (by omega : finrank K V < a j); omega

private lemma blockCount_tenOp_jordanBlock_one (p : ℕ) [Fact p.Prime] [CharP K p] (c : ℕ) :
    blockCount (tenOp K p (jordanBlock K 1)) c = blockCount (jordanBlock K 1) c := by
  have hfin : finrank K ((Fin p → Fin 1) → K) = 1 := by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_pi]; simp
  rw [eq_one_of_isUnipotent_of_finrank_le_one (isUnipotent_tenOp p (isUnipotent_jordanBlock K 1)) hfin.le,
    blockCount_one, hfin, blockCount_jordanBlock K one_pos]

private def sigmaJordanOp {k : ℕ} (a : Fin k → ℕ) : Module.End K ((Σ j : Fin k, Fin (a j)) → K) where
  toFun v ji := jordanBlock K (a ji.1) (fun i ↦ v ⟨ji.1, i⟩) ji.2
  map_add' _ _ := funext fun ji ↦ by
    change jordanBlock K (a ji.1) ((fun i ↦ _ ⟨ji.1, i⟩) + (fun i ↦ _ ⟨ji.1, i⟩)) ji.2 = _; rw [map_add]; rfl
  map_smul' c _ := funext fun ji ↦ by
    change jordanBlock K (a ji.1) (c • fun i ↦ _ ⟨ji.1, i⟩) ji.2 = _; rw [map_smul]; rfl

private lemma sigmaJordanOp_conj_piMap {k : ℕ} (a : Fin k → ℕ) :
    ∃ e : ((Σ j : Fin k, Fin (a j)) → K) ≃ₗ[K] (∀ j : Fin k, Fin (a j) → K),
      ∀ v, e (sigmaJordanOp a v) = LinearMap.piMap (fun j ↦ jordanBlock K (a j)) (e v) :=
  ⟨{ toFun := fun v j i ↦ v ⟨j, i⟩, invFun := fun w ji ↦ w ji.1 ji.2
     map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl },
   fun _ ↦ rfl⟩

private lemma isUnipotent_sigmaJordanOp {k : ℕ} (a : Fin k → ℕ) : IsUnipotent (sigmaJordanOp (K := K) a) := by
  obtain ⟨e, he⟩ := sigmaJordanOp_conj_piMap (K := K) a
  exact isUnipotent_conj e.symm (fun w ↦ e.injective (by rw [he, e.apply_symm_apply, e.apply_symm_apply]))
    (isUnipotent_piMap fun j ↦ isUnipotent_jordanBlock K (a j))

private lemma tenOp_sigmaJordanOp_sameModIp (p : ℕ) [Fact p.Prime] [CharP K p] :
    ∀ (k : ℕ) (a : Fin k → ℕ) (c : ℕ), ¬ p ∣ c →
      blockCount (tenOp K p (sigmaJordanOp (K := K) a)) c =
        ∑ j : Fin k, blockCount (tenOp K p (jordanBlock K (a j))) c := by
  intro k; induction k with
  | zero =>
    intro a c _; simp only [Finset.univ_eq_empty, Finset.sum_empty]
    haveI : IsEmpty (Fin p → (Σ j : Fin 0, Fin (a j))) := ⟨fun f ↦ Fin.elim0 (f ⟨0, (Fact.out : p.Prime).pos⟩).1⟩
    exact blockCount_of_subsingleton _ c
  | succ k ih =>
    intro a c hc
    let eIdx : (Σ j : Fin (k + 1), Fin (a j)) ≃ Fin (a 0) ⊕ (Σ j : Fin k, Fin (a j.succ)) :=
      { toFun := fun ji ↦ Fin.cases Sum.inl (fun j i ↦ Sum.inr ⟨j, i⟩) ji.1 ji.2
        invFun := fun s ↦ Sum.casesOn s (fun i ↦ ⟨0, i⟩) (fun ji ↦ ⟨ji.1.succ, ji.2⟩)
        left_inv := fun ⟨j, _⟩ ↦ by cases j using Fin.cases with | zero => rfl | succ _ => rfl
        right_inv := fun s ↦ by cases s with | inl _ => rfl | inr _ => rfl }
    let eLin : ((Σ j : Fin (k + 1), Fin (a j)) → K) ≃ₗ[K] ((Fin (a 0) ⊕ (Σ j : Fin k, Fin (a j.succ))) → K) :=
      { toFun := fun v s ↦ v (eIdx.symm s), invFun := fun w ji ↦ w (eIdx ji)
        map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
        left_inv := fun v ↦ funext fun ji ↦ congrArg v (eIdx.left_inv ji)
        right_inv := fun w ↦ funext fun s ↦ congrArg w (eIdx.right_inv s) }
    rw [blockCount_tenOp_conj p eLin (fun _ ↦ funext fun s ↦ by cases s <;> rfl) c,
      tenOp_prodMap_sameModIp p (isUnipotent_jordanBlock K (a 0)) (isUnipotent_sigmaJordanOp fun j ↦ a j.succ) c hc,
      blockCount_prodMap, ih (fun j ↦ a j.succ) c hc, Fin.sum_univ_succ]

private lemma sumFunOp_equiv {I₁ I₂ : Type*} :
    ∃ e : ((I₁ ⊕ I₂) → K) ≃ₗ[K] ((I₁ → K) × (I₂ → K)),
      ∀ (h₁ : Module.End K (I₁ → K)) (h₂ : Module.End K (I₂ → K)) v,
        e (sumFunOp h₁ h₂ v) = LinearMap.prodMap h₁ h₂ (e v) :=
  ⟨{ toFun := fun v ↦ (v ∘ Sum.inl, v ∘ Sum.inr), invFun := fun p' s ↦ Sum.casesOn s p'.1 p'.2
     map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
     left_inv := fun v ↦ funext fun s ↦ by cases s <;> rfl, right_inv := fun _ ↦ rfl }, fun _ _ _ ↦ rfl⟩

private lemma sumFunOp_isUnipotent {I₁ I₂ : Type*} {h₁ : Module.End K (I₁ → K)} {h₂ : Module.End K (I₂ → K)}
    (hh₁ : IsUnipotent h₁) (hh₂ : IsUnipotent h₂) : IsUnipotent (sumFunOp h₁ h₂) := by
  obtain ⟨e, he⟩ := sumFunOp_equiv (K := K) (I₁ := I₁) (I₂ := I₂)
  exact isUnipotent_conj e.symm (fun w ↦ e.injective (by rw [he, e.apply_symm_apply, e.apply_symm_apply]))
    (isUnipotent_prodMap hh₁ hh₂)

private lemma blockCount_sumFunOp {I₁ I₂ : Type*} [Finite I₁] [Finite I₂]
    (h₁ : Module.End K (I₁ → K)) (h₂ : Module.End K (I₂ → K)) (c : ℕ) :
    blockCount (sumFunOp h₁ h₂) c = blockCount h₁ c + blockCount h₂ c := by
  haveI : Fintype I₁ := Fintype.ofFinite I₁; haveI : Fintype I₂ := Fintype.ofFinite I₂
  obtain ⟨e, he⟩ := sumFunOp_equiv (K := K) (I₁ := I₁) (I₂ := I₂)
  rw [blockCount_conj _ _ e (he h₁ h₂) c, blockCount_prodMap]

private lemma prodFunOp_isUnipotent {I₁ I₂ : Type*} [Fintype I₁] [DecidableEq I₁] [Fintype I₂] [DecidableEq I₂]
    {h₁ : Module.End K (I₁ → K)} {h₂ : Module.End K (I₂ → K)} (hh₁ : IsUnipotent h₁) (hh₂ : IsUnipotent h₂) :
    IsUnipotent (prodFunOp h₁ h₂) :=
  isUnipotent_conj (prodFunEquivTensor K I₁ I₂).symm
    (fun w ↦ (prodFunEquivTensor K I₁ I₂).injective (by
      rw [prodFunEquivTensor_map, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]))
    (isUnipotent_tensorMap hh₁ hh₂)

private lemma green_step_lt_prime (p : ℕ) [Fact p.Prime] [CharP K p] {m : ℕ} (hm3 : 3 ≤ m) (hmp : m < p) :
    SameModIp p (TensorProduct.map (jordanBlock K 2) (jordanBlock K (m - 1)))
      (sumFunOp (jordanBlock K m) (jordanBlock K (m - 2))) := fun c _ ↦ by
  rw [blockCount_tensor_jordanBlock_two p (by omega : 1 ≤ m - 1) c,
    if_neg (Nat.not_dvd_of_pos_of_lt (by omega) (by omega)), blockCount_sumFunOp,
    blockCount_jordanBlock K (by omega) c, blockCount_jordanBlock K (by omega) c]
  simp [show m - 1 + 1 = m by omega, show 2 ≤ m - 1 by omega, show m - 1 - 1 = m - 2 by omega]

private lemma green_step_q_add (p : ℕ) [Fact p.Prime] [CharP K p] {i b : ℕ} (hi : 1 ≤ i) (hb1 : 1 ≤ b) (hbq : b < p ^ i) :
    SameModIp p (TensorProduct.map (jordanBlock K (p ^ i + 1)) (jordanBlock K b))
      (jordanBlock K (p ^ i + b)) := fun c hc ↦ by
  rw [blockCount_tensor_jordanBlock_add_one_le p hb1 hbq.le c, blockCount_jordanBlock K (by omega) c]
  simp [show c ≠ p ^ i from fun h ↦ hc (h ▸ dvd_pow_self p (by omega))]

private lemma green_step_general (p : ℕ) [Fact p.Prime] [CharP K p] {i a' b : ℕ}
    (hi : 1 ≤ i) (ha'1 : 1 ≤ a') (ha'2 : a' ≤ p - 2) (hb1 : 1 ≤ b) (hbq : b < p ^ i) :
    SameModIp p (TensorProduct.map (jordanBlock K (p ^ i + 1)) (jordanBlock K (a' * p ^ i + b)))
      (sumFunOp (prodFunOp (jordanBlock K (p ^ i - 1)) (jordanBlock K (a' * p ^ i + b)))
        (sumFunOp (jordanBlock K ((a' + 1) * p ^ i + b)) (jordanBlock K ((a' - 1) * p ^ i + b)))) := fun c hc ↦ by
  rw [green_recurrence_mod_Ip (K := K) p hi ha'1 ha'2 hb1 hbq c hc,
    blockCount_prodMap, blockCount_prodMap, blockCount_sumFunOp, blockCount_sumFunOp,
    blockCount_conj _ _ (prodFunEquivTensor K (Fin (p ^ i - 1)) (Fin (a' * p ^ i + b))) (prodFunEquivTensor_map _ _) c]

private lemma blockCount_extMap_jordanBlock_sub_one_lt_prime (p : ℕ) [Fact p.Prime] [CharP K p]
    {a : ℕ} (ha : a < p) (c : ℕ) (hc : ¬ p ∣ c) :
    blockCount (extMap a (jordanBlock K (p - 1))) c =
      if Even a then (if c = 1 then 1 else 0) else (if c = p - 1 then 1 else 0) := by
  have hp : p.Prime := Fact.out
  induction a generalizing c with
  | zero => rw [blockCount_extMap_zero]; simp [Even.zero]
  | succ a ih =>
    have hndvd : ¬ p ∣ (a + 1) := Nat.not_dvd_of_pos_of_lt (Nat.succ_pos a) ha
    have hJ_pow : ∀ {n : ℕ}, n ≤ p → (extMap (a + 1) (jordanBlock K n) - 1) ^ p = 0 := fun {n} hn ↦ by
      have h1 : (jordanBlock K n - 1) ^ p = 0 := by
        rw [jordanBlock_sub_one]; exact LinearMap.ext fun _ ↦ funext fun i ↦ by
          rw [shift_pow_apply]; simp [show ¬ i.1 + p < n by omega]
      have hp1 : jordanBlock K n ^ p = 1 := by
        have hsub := sub_one_pow_prime_pow (K := K) p (jordanBlock K n) 1; simp only [pow_one] at hsub
        rwa [← sub_eq_zero, ← hsub]
      have hsub2 := sub_one_pow_prime_pow (K := K) p (extMap (a + 1) (jordanBlock K n)) 1
      simp only [pow_one] at hsub2; rw [hsub2, extMap_pow, hp1, extMap_one, sub_self]
    by_cases hc0 : c = 0
    · exact absurd (hc0 ▸ dvd_zero p) hc
    · by_cases hcp : c < p
      · obtain ⟨ι, π, hι_inj, hπ_surj, hexact, _, _, hι_ext, hπ_ext⟩ := gysin_short_exact_jordanBlock (K := K) (p - 1) a
        have hq : (extMap (a + 1) (jordanBlock K (p - 1 + 1)) - 1) ^ p = 0 := hJ_pow (by omega)
        have hfree : ∀ d, d ≠ p → blockCount (extMap (a + 1) (jordanBlock K (p - 1 + 1))) d = 0 := fun d hd ↦ by
          by_cases hd0 : d = 0
          · subst hd0; simp [blockCount]
          · by_cases hdp : d < p
            · have hcast : ∀ n, n = p * 1 → blockCount (extMap (a + 1) (jordanBlock K n)) d = 0 := by
                rintro _ rfl; exact extMap_jordanBlock_mul_prime_inIp p le_rfl hndvd d (Nat.not_dvd_of_pos_of_lt (by omega) hdp)
              exact hcast (p - 1 + 1) (by omega)
            · exact blockCount_eq_zero_of_sub_one_pow_eq_zero hq (by omega)
        rw [(heller_shift_blockCount ι π hι_inj hπ_surj hexact hι_ext hπ_ext hq hfree).1 c (by omega) hcp,
          ih (by omega) (p - c) (fun h ↦ hc (by have := Nat.dvd_sub (dvd_refl p) h; rwa [Nat.sub_sub_self hcp.le] at this))]
        by_cases hea : Even a
        · simp only [hea, show ¬ Even (a + 1) by rw [Nat.even_add_one]; exact not_not.mpr hea, ↓reduceIte]
          by_cases h : c = p - 1 <;> simp [h, show p - c = 1 ↔ c = p - 1 by omega]
        · simp only [hea, show Even (a + 1) by rw [Nat.even_add_one]; exact hea, ↓reduceIte]
          by_cases h : c = 1 <;> simp [h, show p - c = p - 1 ↔ c = 1 by omega]
      · rw [blockCount_eq_zero_of_sub_one_pow_eq_zero (hJ_pow (by omega)) (by have : c ≠ p := fun h ↦ hc (h ▸ dvd_refl p); omega)]
        simp [show c ≠ 1 by have := hp.two_le; omega, show c ≠ p - 1 by omega]

private lemma blockCount_tensor_jordanBlock_sub_one_prime (p : ℕ) [Fact p.Prime] [CharP K p] (c : ℕ) :
    blockCount (TensorProduct.map (jordanBlock K (p - 1)) (jordanBlock K (p - 1))) c =
      (if c = 1 then 1 else 0) + (if c = p then p - 2 else 0) := by
  have hp : p.Prime := Fact.out
  have h1 := blockCount_tensor_jordanBlock_sub_one (K := K) p (i := 1) (b := p - 1) le_rfl (by have := hp.two_le; omega) (by simp) c
  have hcast : ∀ n, n = p ^ 1 → blockCount (TensorProduct.map (jordanBlock K (n - 1)) (jordanBlock K (p - 1))) c =
      (if p - 1 < p ^ 1 ∧ c = p ^ 1 - (p - 1) then 1 else 0) + (if c = p ^ 1 then p - 1 - 1 else 0) := by rintro _ rfl; exact h1
  rw [hcast p (pow_one p).symm, pow_one]
  simp [Nat.sub_lt hp.pos one_pos, show p - (p - 1) = 1 by have := hp.two_le; omega, show p - 1 - 1 = p - 2 by omega]

private lemma exists_trivial_retract_of_n1_pos {V : Type*} [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] {f : Module.End K V} (hf : IsUnipotent f) (hn1 : 0 < blockCount f 1) :
    ∃ (ι : K →ₗ[K] V) (π : V →ₗ[K] K), π.comp ι = LinearMap.id ∧ (∀ r, f (ι r) = ι r) ∧ (∀ v, π (f v) = π v) := by
  classical
  obtain ⟨k, a, e, _, he, hcard⟩ := exists_piMap_jordanBlock hf
  rw [hcard 1 one_pos] at hn1; obtain ⟨j₀, hj₀⟩ := Finset.card_pos.mp hn1
  have haj₀ : a j₀ = 1 := (Finset.mem_filter.mp hj₀).2
  have hjb_j₀ : jordanBlock K (a j₀) = 1 := by
    have hjb1 : jordanBlock K 1 = 1 := LinearMap.ext fun w ↦ funext fun i ↦ by
      fin_cases i; change w 0 + (if h : (0 : ℕ) + 1 < 1 then w ⟨1, h⟩ else 0) = w 0; simp
    exact (by rintro _ rfl; exact hjb1 : ∀ n, n = 1 → jordanBlock K n = 1) (a j₀) haj₀
  refine ⟨{ toFun := fun r ↦ e.symm (Pi.single j₀ (fun _ ↦ r))
            map_add' := fun _ _ ↦ by rw [← map_add]; congr 1; funext j; by_cases hj : j = j₀; · subst hj; funext _; simp
                                     · simp [Pi.single_eq_of_ne hj]
            map_smul' := fun _ _ ↦ by rw [← map_smul]; congr 1; funext j; by_cases hj : j = j₀; · subst hj; funext _; simp
                                      · simp [Pi.single_eq_of_ne hj] },
    { toFun := fun v ↦ e v j₀ ⟨0, by omega⟩, map_add' := fun _ _ ↦ by simp, map_smul' := fun _ _ ↦ by simp },
    LinearMap.ext fun _ ↦ by simp,
    fun r ↦ e.injective (by
      rw [he]; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearEquiv.apply_symm_apply]; funext j
      by_cases hj : j = j₀
      · subst hj; change jordanBlock K (a j) _ = _; rw [hjb_j₀, Module.End.one_apply]
      · change jordanBlock K (a j) (Pi.single (M := fun j : Fin k ↦ Fin (a j) → K) j₀ _ j) = _; rw [Pi.single_eq_of_ne hj, map_zero]),
    fun v ↦ by simp only [LinearMap.coe_mk, AddHom.coe_mk, he]; change jordanBlock K (a j₀) (e v j₀) ⟨0, by omega⟩ = _; rw [hjb_j₀, Module.End.one_apply]⟩

private lemma solve_prop64_retract_Z (p : ℕ) [Fact p.Prime] [CharP K p] {d a : ℕ} (c : ℕ) :
    let J := jordanBlock K (p - 1); let Y := prodFunOp J (jordanBlock K d); let Z := prodFunOp J Y
    blockCount (extMap a (jordanBlock K d)) c ≤ blockCount (extMap a Z) c := by
  intro J Y Z
  obtain ⟨ι₀, π₀, hπι₀, hι₀_eq, hπ₀_eq⟩ := exists_trivial_retract_of_n1_pos
    (isUnipotent_tensorMap (isUnipotent_jordanBlock K (p - 1)) (isUnipotent_jordanBlock K (p - 1)))
    (by change 0 < blockCount (TensorProduct.map (jordanBlock K (p - 1)) (jordanBlock K (p - 1))) 1
        rw [blockCount_tensor_jordanBlock_sub_one_prime p 1]; simp)
  let eAssoc := ((prodFunEquivTensor K (Fin (p - 1)) (Fin (p - 1) × Fin d)).trans
    (TensorProduct.congr (LinearEquiv.refl K _) (prodFunEquivTensor K (Fin (p - 1)) (Fin d)))).trans
    (TensorProduct.assoc K _ _ _).symm
  have heAssoc : ∀ w, eAssoc (Z w) = TensorProduct.map (TensorProduct.map J J) (jordanBlock K d) (eAssoc w) := fun w ↦ by
    dsimp only [eAssoc, LinearEquiv.trans_apply]; rw [prodFunEquivTensor_map]
    induction prodFunEquivTensor K (Fin (p - 1)) (Fin (p - 1) × Fin d) w using TensorProduct.inductionOn with
    | tmul _ v =>
      simp only [TensorProduct.map_tmul, TensorProduct.congr_tmul, LinearEquiv.refl_apply, prodFunEquivTensor_map]
      induction prodFunEquivTensor K (Fin (p - 1)) (Fin d) v using TensorProduct.inductionOn with
      | tmul _ _ => simp | add _ _ hx hy => simp [TensorProduct.tmul_add, map_add, hx, hy]
    | add _ _ hx hy => simp [map_add, hx, hy]
  let ιZ := eAssoc.symm.toLinearMap.comp ((LinearMap.rTensor (Fin d → K) ι₀).comp (TensorProduct.lid K (Fin d → K)).symm.toLinearMap)
  let πZ := (TensorProduct.lid K (Fin d → K)).toLinearMap.comp ((LinearMap.rTensor (Fin d → K) π₀).comp eAssoc.toLinearMap)
  have hπιZ : ∀ v, πZ (ιZ v) = v := fun v ↦ by
    simp only [πZ, ιZ, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply, TensorProduct.lid_symm_apply, LinearMap.rTensor_tmul]
    have h1 := LinearMap.congr_fun hπι₀ (1 : K); simp only [LinearMap.comp_apply, LinearMap.id_apply] at h1
    rw [h1, TensorProduct.lid_tmul, one_smul]
  have hιZ_eq : ∀ v, Z (ιZ v) = ιZ (jordanBlock K d v) := fun v ↦ eAssoc.injective <| by
    rw [heAssoc]; simp only [ιZ, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply,
      TensorProduct.lid_symm_apply, LinearMap.rTensor_tmul, TensorProduct.map_tmul]; exact congrArg (· ⊗ₜ[K] _) (hι₀_eq 1)
  have hπZ_eq : ∀ w, πZ (Z w) = jordanBlock K d (πZ w) := fun w ↦ by
    simp only [πZ, LinearMap.comp_apply, LinearEquiv.coe_coe, heAssoc]
    induction eAssoc w using TensorProduct.inductionOn with
    | tmul u _ => simp only [TensorProduct.map_tmul, LinearMap.rTensor_tmul, TensorProduct.lid_tmul, map_smul, hπ₀_eq u]
    | add _ _ hx hy => simp [map_add, hx, hy]
  exact blockCount_le_of_retract (exteriorPower.map a ιZ) (exteriorPower.map a πZ)
    (LinearMap.congr_fun (by apply exteriorPower.linearMap_ext; apply AlternatingMap.ext; intro v
                             simp only [LinearMap.compAlternatingMap_apply, LinearMap.comp_apply, exteriorPower.map_apply_ιMulti, LinearMap.id_apply]
                             congr 1; funext j; exact hπιZ (v j)))
    (LinearMap.congr_fun (by apply exteriorPower.linearMap_ext; apply AlternatingMap.ext; intro v
                             simp only [LinearMap.compAlternatingMap_apply, LinearMap.comp_apply, extMap, exteriorPower.map_apply_ιMulti]
                             congr 1; funext j; exact (hιZ_eq (v j)).symm))
    (LinearMap.congr_fun (by apply exteriorPower.linearMap_ext; apply AlternatingMap.ext; intro v
                             simp only [LinearMap.compAlternatingMap_apply, LinearMap.comp_apply, extMap, exteriorPower.map_apply_ιMulti]
                             congr 1; funext j; exact hπZ_eq (v j))) c

private lemma rTensor_proj_conj {V W : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddCommGroup W] [Module K W] [FiniteDimensional K W] {R f : Module.End K V} (g : Module.End K W)
    {S : Submodule K V} {T : Submodule K (V ⊗[K] W)} (p : V →ₗ[K] S)
    (hS : ∀ x ∈ S, f x ∈ S) (hT : ∀ z ∈ T, TensorProduct.map f g z ∈ T)
    (hp_sub : ∀ v, (p v : V) = R v) (hp_mem : ∀ x : S, p x.1 = x)
    (hp_f : ∀ v, p (f v) = LinearMap.restrict f hS (p v))
    (hT_im : ∀ t : S ⊗[K] W, LinearMap.rTensor W S.subtype t ∈ T)
    (hT_fix : ∀ z ∈ T, LinearMap.rTensor W R z = z) (c : ℕ) :
    blockCount (LinearMap.restrict (TensorProduct.map f g) hT) c =
      blockCount (TensorProduct.map (LinearMap.restrict f hS) g) c := by
  let e : T ≃ₗ[K] (S ⊗[K] W) :=
    { toFun := fun z ↦ LinearMap.rTensor W p z.1
      invFun := fun t ↦ ⟨LinearMap.rTensor W S.subtype t, hT_im t⟩
      map_add' := fun _ _ ↦ map_add _ _ _, map_smul' := fun _ _ ↦ map_smul _ _ _
      left_inv := fun ⟨z, hz⟩ ↦ Subtype.ext <| by
        have hid : ∀ t, LinearMap.rTensor W S.subtype (LinearMap.rTensor W p t) = LinearMap.rTensor W R t := fun t ↦ by
          induction t using TensorProduct.inductionOn with
          | tmul u _ => simp [LinearMap.rTensor_tmul, hp_sub u] | add _ _ ha hb => simp [map_add, ha, hb]
        exact (hid z).trans (hT_fix z hz)
      right_inv := fun t ↦ by
        induction t using TensorProduct.inductionOn with
        | tmul x _ => simp only [LinearMap.rTensor_tmul, Submodule.coe_subtype, hp_mem x]
        | add _ _ ha hb => simp [map_add, ha, hb] }
  refine blockCount_conj _ _ e (fun ⟨z, _⟩ ↦ ?_) c
  induction z using TensorProduct.inductionOn with
  | tmul u _ => simp only [e, LinearEquiv.coe_mk, TensorProduct.map_tmul, LinearMap.rTensor_tmul, hp_f u]
  | add _ _ hx hy => simp [e, map_add, hx, hy]

private lemma blockCount_rTensor_idempotent_ker_range {V W : Type*}
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    {P f : Module.End K V} (g : Module.End K W) (hP : P * P = P) (hcomm : Commute P f) (c : ℕ) :
    let Q := LinearMap.rTensor W P; let fAll := TensorProduct.map f g
    have hQc : Commute Q fAll := TensorProduct.ext' fun x _ ↦ by
      simp only [Module.End.mul_apply, Q, fAll, LinearMap.rTensor_tmul, TensorProduct.map_tmul]; congr 1; exact commute_apply hcomm x
    blockCount (LinearMap.restrict fAll (fun x hx ↦ by rw [LinearMap.mem_ker] at hx ⊢; rw [commute_apply hQc x, hx, map_zero])) c =
      blockCount (TensorProduct.map (LinearMap.restrict f (fun x hx ↦ by rw [LinearMap.mem_ker] at hx ⊢; rw [commute_apply hcomm x, hx, map_zero])) g) c ∧
    blockCount (LinearMap.restrict fAll (fun x hx ↦ by obtain ⟨y, rfl⟩ := hx; exact ⟨fAll y, commute_apply hQc y⟩)) c =
      blockCount (TensorProduct.map (LinearMap.restrict f (fun x hx ↦ by obtain ⟨y, rfl⟩ := hx; exact ⟨f y, commute_apply hcomm y⟩)) g) c := by
  intro Q fAll hQc
  have hQ_idem : Q * Q = Q := TensorProduct.ext' fun _ _ ↦ by
    simp only [Module.End.mul_apply, Q, LinearMap.rTensor_tmul]; rw [← Module.End.mul_apply, hP]
  constructor
  · exact rTensor_proj_conj (R := 1 - P) g
      { toFun := fun v ↦ ⟨v - P v, by rw [LinearMap.mem_ker, map_sub]; change P v - (P * P) v = 0; rw [hP, sub_self]⟩
        map_add' := fun _ _ ↦ Subtype.ext (by simp [map_add]; abel)
        map_smul' := fun _ _ ↦ Subtype.ext (by simp [map_smul, smul_sub]) }
      _ _ (fun _ ↦ rfl) (fun x ↦ Subtype.ext (by change x.1 - P x.1 = x.1; rw [LinearMap.mem_ker.mp x.2, sub_zero]))
      (fun u ↦ Subtype.ext (by change f u - P (f u) = f (u - P u); rw [map_sub, commute_apply hcomm u]))
      (fun t ↦ LinearMap.mem_ker.mpr <| by
        induction t using TensorProduct.inductionOn with
        | tmul x _ => change Q (LinearMap.rTensor W _ _) = 0; rw [LinearMap.rTensor_tmul, Submodule.coe_subtype]
                      change P x.1 ⊗ₜ[K] _ = 0; rw [LinearMap.mem_ker.mp x.2, TensorProduct.zero_tmul]
        | add _ _ hu hv => simp [map_add, hu, hv])
      (fun z hz ↦ by
        have h1 : ∀ t, LinearMap.rTensor W (1 - P) t = t - Q t := fun t ↦ by
          induction t using TensorProduct.inductionOn with
          | tmul _ _ => simp [LinearMap.rTensor_tmul, Q, TensorProduct.sub_tmul] | add _ _ ha hb => simp [map_add, ha, hb]; abel
        rw [h1 z, LinearMap.mem_ker.mp hz, sub_zero]) c
  · exact rTensor_proj_conj (R := P) g
      { toFun := fun v ↦ ⟨P v, ⟨v, rfl⟩⟩, map_add' := fun _ _ ↦ Subtype.ext (map_add P _ _), map_smul' := fun _ _ ↦ Subtype.ext (map_smul P _ _) }
      _ _ (fun _ ↦ rfl) (fun ⟨_, w, hw⟩ ↦ Subtype.ext (by change P _ = _; rw [← hw]; exact LinearMap.congr_fun hP w))
      (fun u ↦ Subtype.ext (commute_apply hcomm u))
      (fun t ↦ by
        induction t using TensorProduct.inductionOn with
        | tmul x y => obtain ⟨w, hw⟩ := x.2; exact ⟨w ⊗ₜ[K] y, by change P w ⊗ₜ[K] y = _; rw [LinearMap.rTensor_tmul, Submodule.coe_subtype, hw]⟩
        | add _ _ hu hv => obtain ⟨u', hu'⟩ := hu; obtain ⟨v', hv'⟩ := hv; exact ⟨u' + v', by rw [map_add, map_add, hu', hv']⟩)
      (fun _ ⟨w, hw⟩ ↦ by rw [← hw]; exact LinearMap.congr_fun hQ_idem w) c

private lemma blockCount_range_le_ker_add_range {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {Q PZ fAll : Module.End K V} (hQ : Q * Q = Q) (hPZ : PZ * PZ = PZ)
    (hQ_f : Commute Q fAll) (hPZ_f : Commute PZ fAll) (hQ_PZ : Commute Q PZ) (c : ℕ) :
    blockCount (LinearMap.restrict fAll (fun x hx ↦ by obtain ⟨y, rfl⟩ := hx; exact ⟨fAll y, commute_apply hPZ_f y⟩)) c ≤
    blockCount (LinearMap.restrict fAll (fun x hx ↦ by rw [LinearMap.mem_ker] at hx ⊢; rw [commute_apply hQ_f x, hx, map_zero])) c +
    blockCount (LinearMap.restrict fAll (fun x hx ↦ by obtain ⟨y, rfl⟩ := hx; exact ⟨fAll y, commute_apply hQ_f y⟩)) c := by
  let Q_res : Module.End K (LinearMap.range PZ) :=
    LinearMap.restrict Q (fun x hx ↦ by obtain ⟨y, rfl⟩ := hx; exact ⟨Q y, (commute_apply hQ_PZ y).symm⟩)
  let f_res : Module.End K (LinearMap.range PZ) :=
    LinearMap.restrict fAll (fun x hx ↦ by obtain ⟨y, rfl⟩ := hx; exact ⟨fAll y, commute_apply hPZ_f y⟩)
  have hQ_res_idem : Q_res * Q_res = Q_res := LinearMap.ext fun ⟨x, _⟩ ↦ Subtype.ext (LinearMap.congr_fun hQ x)
  have hQ_res_comm : Commute Q_res f_res := LinearMap.ext fun ⟨x, _⟩ ↦ Subtype.ext (commute_apply hQ_f x)
  rw [blockCount_idempotent_split hQ_res_idem hQ_res_comm c, add_comm]
  have hle_ker := blockCount_le_of_retract
    (g := LinearMap.restrict f_res (fun x hx ↦ by rw [LinearMap.mem_ker] at hx ⊢; rw [commute_apply hQ_res_comm x, hx, map_zero]))
    (h := LinearMap.restrict fAll (fun x hx ↦ by rw [LinearMap.mem_ker] at hx ⊢; rw [commute_apply hQ_f x, hx, map_zero]))
    { toFun := fun x ↦ ⟨x.1.1, LinearMap.mem_ker.mpr (congrArg Subtype.val (LinearMap.mem_ker.mp x.2))⟩
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    { toFun := fun x ↦ ⟨⟨PZ x.1, ⟨x.1, rfl⟩⟩, LinearMap.mem_ker.mpr <| Subtype.ext (by
        change Q (PZ x.1) = 0; rw [commute_apply hQ_PZ x.1, LinearMap.mem_ker.mp x.2, map_zero])⟩
      map_add' := fun _ _ ↦ Subtype.ext (Subtype.ext (map_add PZ _ _)), map_smul' := fun _ _ ↦ Subtype.ext (Subtype.ext (map_smul PZ _ _)) }
    (fun x ↦ Subtype.ext (Subtype.ext (by obtain ⟨w, hw⟩ := x.1.2; change PZ x.1.1 = x.1.1; rw [← hw]; exact LinearMap.congr_fun hPZ w)))
    (fun _ ↦ rfl) (fun x ↦ Subtype.ext (Subtype.ext (commute_apply hPZ_f x.1))) c
  have hle_rng := blockCount_le_of_retract
    (g := LinearMap.restrict f_res (fun x hx ↦ by obtain ⟨y, rfl⟩ := hx; exact ⟨f_res y, commute_apply hQ_res_comm y⟩))
    (h := LinearMap.restrict fAll (fun x hx ↦ by obtain ⟨y, rfl⟩ := hx; exact ⟨fAll y, commute_apply hQ_f y⟩))
    { toFun := fun x ↦ ⟨x.1.1, by obtain ⟨y, hy⟩ := x.2; exact ⟨y.1, congrArg Subtype.val hy⟩⟩
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    { toFun := fun x ↦ ⟨⟨PZ x.1, ⟨x.1, rfl⟩⟩, by obtain ⟨y, hy⟩ := x.2; exact ⟨⟨PZ y, ⟨y, rfl⟩⟩, Subtype.ext (by change Q (PZ y) = PZ x.1; rw [commute_apply hQ_PZ y, hy])⟩⟩
      map_add' := fun _ _ ↦ Subtype.ext (Subtype.ext (map_add PZ _ _)), map_smul' := fun _ _ ↦ Subtype.ext (Subtype.ext (map_smul PZ _ _)) }
    (fun x ↦ Subtype.ext (Subtype.ext (by obtain ⟨w, hw⟩ := x.1.2; change PZ x.1.1 = x.1.1; rw [← hw]; exact LinearMap.congr_fun hPZ w)))
    (fun _ ↦ rfl) (fun x ↦ Subtype.ext (Subtype.ext (commute_apply hPZ_f x.1))) c
  omega

private lemma blockCount_restrict_range_conj {V W : Type*}
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    (e : V ≃ₗ[K] W) {P f : Module.End K V} {Q g : Module.End K W}
    (hPf : Commute P f) (hQg : Commute Q g) (heP : ∀ x, e (P x) = Q (e x)) (hef : ∀ x, e (f x) = g (e x)) (c : ℕ) :
    blockCount (LinearMap.restrict f (fun x hx ↦ by obtain ⟨y, rfl⟩ := hx; exact ⟨f y, commute_apply hPf y⟩)) c =
    blockCount (LinearMap.restrict g (fun x hx ↦ by obtain ⟨y, rfl⟩ := hx; exact ⟨g y, commute_apply hQg y⟩)) c :=
  blockCount_conj _ _
    { toFun := fun x ↦ ⟨e x.1, by obtain ⟨w, hw⟩ := x.2; exact ⟨e w, by rw [← heP, hw]⟩⟩
      invFun := fun x ↦ ⟨e.symm x.1, by obtain ⟨w, hw⟩ := x.2; exact ⟨e.symm w, e.injective (by rw [heP, e.apply_symm_apply, e.apply_symm_apply, hw])⟩⟩
      map_add' := fun _ _ ↦ Subtype.ext (map_add e _ _), map_smul' := fun _ _ ↦ Subtype.ext (map_smul e _ _)
      left_inv := fun ⟨y, _⟩ ↦ Subtype.ext (e.symm_apply_apply y), right_inv := fun ⟨y, _⟩ ↦ Subtype.ext (e.apply_symm_apply y) }
    (fun ⟨y, _⟩ ↦ Subtype.ext (hef y)) c

end PrivateHelpers

/-! ### Public Theorems -/

public section

/-! #### 1. Unconditional `(A)`, tensor congruence mod `I_p`, and `tenOp` congruence -/

section TenCongruence

variable {K : Type*} [Field K]

/-- Unconditional Property `(A)` (`TensorParityLaw K p`) from `Ver_p` bottom-layer monoidality. -/
theorem tensorParityLaw_unconditional (p : ℕ) [Fact p.Prime] [CharP K p] (hp_odd : Odd p) :
    TensorParityLaw K p := by
  have hp2 : p ≠ 2 := by obtain ⟨t, ht⟩ := hp_odd; omega
  intro m n c hm hn hc hpos
  have hjb : ∀ {k : ℕ}, 1 ≤ k → HasParity p (jordanBlock K k) (k : ZMod 2) := fun hk d _ hne ↦ by
    rw [blockCount_jordanBlock K hk d] at hne; have : d = k := by by_contra h; simp [h] at hne
    rw [this]
  have hten := hasParity_tensor_unconditional p hp2 (isUnipotent_jordanBlock K m) (isUnipotent_jordanBlock K n)
    (hjb (Nat.pos_of_ne_zero fun h ↦ hm (h ▸ dvd_zero p))) (hjb (Nat.pos_of_ne_zero fun h ↦ hn (h ▸ dvd_zero p))) c hc hpos.ne'
  rw [hten, Nat.cast_sub (by have := Nat.pos_of_ne_zero fun h ↦ hm (h ▸ dvd_zero p); omega), Nat.cast_add, Nat.cast_one]
  exact (by decide : ∀ x : ZMod 2, x + 1 = x - 1) ((m : ZMod 2) + (n : ZMod 2))

lemma hasParity_of_le_nonDvd {M N : Type*} [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
    {p : ℕ} {f : Module.End K M} {g : Module.End K N}
    (hle : ∀ c, ¬ p ∣ c → blockCount f c ≤ blockCount g c) {ε : ZMod 2} (hpg : HasParity p g ε) :
    HasParity p f ε := fun c hc hne ↦ hpg c hc (by have := hle c hc; omega)

lemma hasParity_of_inIp {M : Type*} [AddCommGroup M] [Module K M] {p : ℕ} {f : Module.End K M}
    (hip : InIp p f) (ε : ZMod 2) : HasParity p f ε := fun c hc hne ↦ absurd (hip c hc) hne

lemma hasParity_jordanBlock (p : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    HasParity p (jordanBlock K m) (m : ZMod 2) := fun c _ hne ↦ by
  rw [blockCount_jordanBlock K hm c] at hne; have : c = m := by by_contra h; simp [h] at hne
  rw [this]

/-- `SameModIp` is preserved by tensoring on the right with a unipotent operator. -/
theorem sameModIp_tensor_right (p : ℕ) [Fact p.Prime] [CharP K p] {M N₁ N₂ : Type*}
    [AddCommGroup M] [Module K M] [FiniteDimensional K M] [AddCommGroup N₁] [Module K N₁] [FiniteDimensional K N₁]
    [AddCommGroup N₂] [Module K N₂] [FiniteDimensional K N₂]
    {f : Module.End K M} {g₁ : Module.End K N₁} {g₂ : Module.End K N₂}
    (hf : IsUnipotent f) (hg₁ : IsUnipotent g₁) (hg₂ : IsUnipotent g₂) (hsame : SameModIp p g₁ g₂) :
    SameModIp p (TensorProduct.map f g₁) (TensorProduct.map f g₂) := by
  classical
  obtain ⟨k₁, a₁, e₁, ha₁_pos, he₁, hcard₁⟩ := exists_piMap_jordanBlock hg₁
  obtain ⟨k₂, a₂, e₂, ha₂_pos, he₂, hcard₂⟩ := exists_piMap_jordanBlock hg₂
  let B := max (finrank K N₁) (finrank K N₂); intro c hc
  rw [blockCount_tensor_conj (LinearEquiv.refl K M) (fun _ ↦ rfl) e₁ he₁ c,
    blockCount_tensor_conj (LinearEquiv.refl K M) (fun _ ↦ rfl) e₂ he₂ c,
    blockCount_tensor_piMap_right, blockCount_tensor_piMap_right]
  have hF : ∀ {k : ℕ} (a : Fin k → ℕ), (∀ j, 0 < a j) → ∀ j, p ∣ a j →
      blockCount (TensorProduct.map f (jordanBlock K (a j))) c = 0 := fun a ha j hdvd ↦
    inIp_tensor_right p hf (isUnipotent_jordanBlock K (a j)) (fun d hd ↦ by
      rw [blockCount_jordanBlock K (ha j) d]; simp [show d ≠ a j from fun h ↦ hd (h ▸ hdvd)]) c hc
  rw [sum_fiberwise_nonDvd p B a₁ ha₁_pos (blockCount g₁) hcard₁
        (fun j ↦ (jordanBlock_bound_of_piMap hg₁ ha₁_pos hcard₁ j).trans (le_max_left _ _)) _ (hF a₁ ha₁_pos),
      sum_fiberwise_nonDvd p B a₂ ha₂_pos (blockCount g₂) hcard₂
        (fun j ↦ (jordanBlock_bound_of_piMap hg₂ ha₂_pos hcard₂ j).trans (le_max_right _ _)) _ (hF a₂ ha₂_pos)]
  exact Finset.sum_congr rfl fun d hd ↦ by rw [hsame d (Finset.mem_filter.mp hd).2]

/-- `SameModIp` is preserved by tensoring on the left with a unipotent operator. -/
theorem sameModIp_tensor_left (p : ℕ) [Fact p.Prime] [CharP K p] {M₁ M₂ N : Type*}
    [AddCommGroup M₁] [Module K M₁] [FiniteDimensional K M₁] [AddCommGroup M₂] [Module K M₂] [FiniteDimensional K M₂]
    [AddCommGroup N] [Module K N] [FiniteDimensional K N]
    {f₁ : Module.End K M₁} {f₂ : Module.End K M₂} {g : Module.End K N}
    (hf₁ : IsUnipotent f₁) (hf₂ : IsUnipotent f₂) (hg : IsUnipotent g) (hsame : SameModIp p f₁ f₂) :
    SameModIp p (TensorProduct.map f₁ g) (TensorProduct.map f₂ g) := fun c hc ↦ by
  rw [blockCount_tensor_comm, blockCount_tensor_comm f₂ g]
  exact sameModIp_tensor_right p hg hf₁ hf₂ hsame c hc

/-- `tenOp` kills any Jordan block of size divisible by `p`. -/
theorem tenOp_jordanBlock_inIp_of_dvd (p : ℕ) [Fact p.Prime] [CharP K p] {m : ℕ} (hdvd : p ∣ m) :
    InIp p (tenOp K p (jordanBlock K m)) := by
  by_cases hm0 : m = 0
  · subst hm0; intro c _
    haveI : IsEmpty (Fin p → Fin 0) := ⟨fun f ↦ Fin.elim0 (f ⟨0, (Fact.out : p.Prime).pos⟩)⟩
    exact blockCount_of_subsingleton _ c
  · obtain ⟨e, rfl⟩ := hdvd
    obtain ⟨eqv, heqv⟩ := exists_equiv_cyclicIndOp_jordanBlock (K := K) p (Nat.pos_of_ne_zero fun h0 ↦ hm0 (by rw [h0, mul_zero]))
    let eC : ((Fin p × Fin e) → K) ≃ₗ[K] (Fin p → Fin e → K) :=
      { toFun := fun v cx x ↦ v (cx, x), invFun := fun w cx ↦ w cx.1 cx.2
        map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
    have heC : ∀ v, eC (curryIndOp p (jordanBlock K e) v) = cyclicIndOp K p (jordanBlock K e) (eC v) :=
      fun _ ↦ funext fun j ↦ funext fun _ ↦ by
        simp only [eC, curryIndOp, cyclicIndOp_apply, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
        by_cases h0 : j.1 = 0 <;> simp [h0]
    let eAll := eqv.symm.trans eC.symm
    have heAll : ∀ v, eAll (jordanBlock K (p * e) v) = curryIndOp p (jordanBlock K e) (eAll v) := fun v ↦ eC.injective <| by
      simp only [eAll, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply, heC]
      have h1 := heqv (eqv.symm v); rw [eqv.apply_symm_apply] at h1; exact eqv.symm_apply_eq.mpr h1.symm
    intro c hc; rw [blockCount_tenOp_conj p eAll heAll c]
    exact tenOp_cyclicIndOp_inIp p (isUnipotent_jordanBlock K e) c hc

/-- `tenOp` congruence modulo `I_p` (`solve.md` Lemma 7.2). -/
theorem tenOp_congr_sameModIp (p : ℕ) [Fact p.Prime] [CharP K p] {I₁ I₂ : Type*}
    [Fintype I₁] [DecidableEq I₁] [Fintype I₂] [DecidableEq I₂]
    {f : Module.End K (I₁ → K)} {g : Module.End K (I₂ → K)}
    (hf : IsUnipotent f) (hg : IsUnipotent g) (hsame : SameModIp p f g) :
    SameModIp p (tenOp K p f) (tenOp K p g) := by
  classical
  obtain ⟨k₁, a₁, e₁, ha₁_pos, he₁, hcard₁⟩ := exists_piMap_jordanBlock hf
  obtain ⟨k₂, a₂, e₂, ha₂_pos, he₂, hcard₂⟩ := exists_piMap_jordanBlock hg
  obtain ⟨es₁, hes₁⟩ := sigmaJordanOp_conj_piMap (K := K) a₁
  obtain ⟨es₂, hes₂⟩ := sigmaJordanOp_conj_piMap (K := K) a₂
  let B := max (finrank K (I₁ → K)) (finrank K (I₂ → K)); intro c hc
  rw [blockCount_tenOp_conj p (e₁.trans es₁.symm)
        (fun _ ↦ es₁.injective (by simp only [LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply, he₁, hes₁])) c,
      blockCount_tenOp_conj p (e₂.trans es₂.symm)
        (fun _ ↦ es₂.injective (by simp only [LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply, he₂, hes₂])) c,
      tenOp_sigmaJordanOp_sameModIp p k₁ a₁ c hc, tenOp_sigmaJordanOp_sameModIp p k₂ a₂ c hc,
      sum_fiberwise_nonDvd p B a₁ ha₁_pos (blockCount f) hcard₁
        (fun j ↦ (jordanBlock_bound_of_piMap hf ha₁_pos hcard₁ j).trans (le_max_left _ _)) _
        (fun _ hdvd ↦ tenOp_jordanBlock_inIp_of_dvd p hdvd c hc),
      sum_fiberwise_nonDvd p B a₂ ha₂_pos (blockCount g) hcard₂
        (fun j ↦ (jordanBlock_bound_of_piMap hg ha₂_pos hcard₂ j).trans (le_max_right _ _)) _
        (fun _ hdvd ↦ tenOp_jordanBlock_inIp_of_dvd p hdvd c hc)]
  exact Finset.sum_congr rfl fun d hd ↦ by rw [hsame d (Finset.mem_filter.mp hd).2]

private lemma tenOp_tensor_sameModIp (p : ℕ) [Fact p.Prime] [CharP K p] {I₁ I₂ J : Type*}
    [Fintype I₁] [DecidableEq I₁] [Fintype I₂] [DecidableEq I₂] [Fintype J] [DecidableEq J]
    {f₁ : Module.End K (I₁ → K)} {f₂ : Module.End K (I₂ → K)} {g : Module.End K (J → K)}
    (hf₁ : IsUnipotent f₁) (hf₂ : IsUnipotent f₂) (hg : IsUnipotent g)
    (hsame : SameModIp p (TensorProduct.map f₁ f₂) g) :
    SameModIp p (TensorProduct.map (tenOp K p f₁) (tenOp K p f₂)) (tenOp K p g) := fun c hc ↦ by
  rw [← blockCount_tenOp_prodFunOp p f₁ f₂ c]
  exact tenOp_congr_sameModIp p (prodFunOp_isUnipotent hf₁ hf₂) hg
    (fun d hd ↦ by rw [blockCount_conj _ _ (prodFunEquivTensor K I₁ I₂) (prodFunEquivTensor_map f₁ f₂) d]; exact hsame d hd) c hc

end TenCongruence

/-! #### 2. Unconditional Theorems 6 & 7 and `(Λ-sdim)` -/

section Theorems6And7

variable {K : Type*} [Field K]

/-- Unified strong induction for Theorem 6 (parity) and Theorem 7 (`sdim`) on `tenOp K p (J_m)`. -/
private lemma tenOp_jordanBlock_parity_and_sdim (p : ℕ) [Fact p.Prime] [CharP K p] (hp_odd : Odd p) :
    ∀ m : ℕ, 1 ≤ m →
      HasParity p (tenOp K p (jordanBlock K m)) (m : ZMod 2) ∧
      sdim p (tenOp K p (jordanBlock K m)) = sdim p (jordanBlock K m) := by
  have hp : p.Prime := Fact.out
  have hp3 : 3 ≤ p := by obtain ⟨t, ht⟩ := hp_odd; have := hp.two_le; omega
  have hp2 : p ≠ 2 := by omega
  have hp0 : (p : ZMod p) = 0 := ZMod.natCast_self p
  intro m; induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hm1
    by_cases hpdvd : p ∣ m
    · exact ⟨hasParity_of_inIp (tenOp_jordanBlock_inIp_of_dvd p hpdvd) (m : ZMod 2), by
        rw [sdim_eq_zero_of_inIp p (tenOp_jordanBlock_inIp_of_dvd p hpdvd), sdim_jordanBlock p hm1,
          (ZMod.natCast_eq_zero_iff m p).mpr hpdvd, mul_zero]⟩
    · by_cases hm1' : m = 1
      · subst hm1'
        exact ⟨fun c _ hne ↦ by
            rw [blockCount_tenOp_jordanBlock_one p c, blockCount_jordanBlock K one_pos c] at hne
            have : c = 1 := by by_contra h; simp [h] at hne
            rw [this],
          sdim_eq_of_sameModIp p (isUnipotent_tenOp p (isUnipotent_jordanBlock K 1))
            (isUnipotent_jordanBlock K 1) (fun c _ ↦ blockCount_tenOp_jordanBlock_one p c)⟩
      · by_cases hm2 : m = 2
        · subst hm2
          refine ⟨hasParity_of_sameModIp (fun c hc ↦ (tenOp_jordanBlock_two_sameModIp p hp_odd c hc).symm) ?_, ?_⟩
          · rw [← show ((p ^ 2 - p + 2 : ℕ) : ZMod 2) = ((2 : ℕ) : ZMod 2) by
              rw [zmod2_cast_even (even_p_sq_sub_p_add_two hp hp_odd)]; rfl]
            exact hasParity_jordanBlock p (by nlinarith)
          · rw [sdim_eq_of_sameModIp p (isUnipotent_tenOp p (isUnipotent_jordanBlock K 2))
                (isUnipotent_jordanBlock K (p ^ 2 - p + 2)) (tenOp_jordanBlock_two_sameModIp p hp_odd),
              sdim_jordanBlock p (by nlinarith), sdim_jordanBlock p (by omega),
              neg_one_pow_succ_of_even (even_p_sq_sub_p_add_two hp hp_odd),
              show ((p ^ 2 - p + 2 : ℕ) : ZMod p) = 2 by rw [Nat.cast_add, Nat.cast_sub (by nlinarith), Nat.cast_pow, hp0]; simp]
            norm_num
        · by_cases hltp : m < p
          · have hmul := green_step_lt_prime (K := K) p (by omega) hltp
            have huS := sumFunOp_isUnipotent (isUnipotent_jordanBlock K m) (isUnipotent_jordanBlock K (m - 2))
            have hten := tenOp_tensor_sameModIp p (isUnipotent_jordanBlock K 2) (isUnipotent_jordanBlock K (m - 1)) huS hmul
            refine ⟨?_, ?_⟩
            · have hpar := hasParity_tensor_unconditional p hp2 (isUnipotent_tenOp p _) (isUnipotent_tenOp p _)
                (ih 2 (by omega) (by omega)).1 (ih (m - 1) (by omega) (by omega)).1
              rw [show ((2 : ℕ) : ZMod 2) + ((m - 1 : ℕ) : ZMod 2) + 1 = (m : ZMod 2) by rw [show m = (m - 1) + 1 by omega]; push_cast; simp] at hpar
              exact hasParity_of_le_nonDvd (fun c hc ↦ by
                rw [hten c hc, tenOp_prodMap_sameModIp p (isUnipotent_jordanBlock K m) (isUnipotent_jordanBlock K (m - 2)) c hc, blockCount_prodMap]; omega) hpar
            · have h1 : sdim p (tenOp K p (jordanBlock K 2)) * sdim p (tenOp K p (jordanBlock K (m - 1))) =
                  sdim p (tenOp K p (jordanBlock K m)) + sdim p (tenOp K p (jordanBlock K (m - 2))) := by
                rw [← sdim_tensorMap p hp2 (isUnipotent_tenOp p _) (isUnipotent_tenOp p _),
                  sdim_eq_of_sameModIp p (isUnipotent_tensorMap (isUnipotent_tenOp p _) (isUnipotent_tenOp p _)) (isUnipotent_tenOp p huS) hten,
                  sdim_eq_of_sameModIp p (isUnipotent_tenOp p huS) (isUnipotent_prodMap (isUnipotent_tenOp p _) (isUnipotent_tenOp p _))
                    (tenOp_prodMap_sameModIp p (isUnipotent_jordanBlock K m) (isUnipotent_jordanBlock K (m - 2))),
                  sdim_prodMap p (isUnipotent_tenOp p _) (isUnipotent_tenOp p _)]
              have h2 : sdim p (jordanBlock K 2) * sdim p (jordanBlock K (m - 1)) =
                  sdim p (jordanBlock K m) + sdim p (jordanBlock K (m - 2)) := by
                rw [← sdim_tensorMap p hp2 (isUnipotent_jordanBlock K 2) (isUnipotent_jordanBlock K (m - 1)),
                  sdim_eq_of_sameModIp p (isUnipotent_tensorMap _ _) huS hmul,
                  sdim_eq_of_sameModIp p huS (isUnipotent_prodMap _ _) (fun c _ ↦ by rw [blockCount_sumFunOp, blockCount_prodMap]),
                  sdim_prodMap p (isUnipotent_jordanBlock K m) (isUnipotent_jordanBlock K (m - 2))]
              rw [(ih 2 (by omega) (by omega)).2, (ih (m - 1) (by omega) (by omega)).2, (ih (m - 2) (by omega) (by omega)).2, h2] at h1
              exact add_right_cancel h1.symm
          · have hgtp : p < m := by have : m ≠ p := fun h ↦ hpdvd (h ▸ dvd_refl p); omega
            set i := Nat.log p m; have hi : 1 ≤ i := Nat.le_log_of_pow_le hp.one_lt (by rw [pow_one]; omega)
            set q := p ^ i with hq_def; have hq_pos : 1 ≤ q := pow_pos hp.pos i
            have hq_odd : Odd q := hp_odd.pow
            have hq0 : (q : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff q p).mpr (dvd_pow_self p (by omega))
            have hm_lt : m < p * q := by have := Nat.lt_pow_succ_log_self hp.one_lt m; rwa [pow_succ', ← hq_def] at this
            set a := m / q; set b := m % q
            have hm_eq : a * q + b = m := by rw [mul_comm]; exact Nat.div_add_mod m q
            have ha1 : 1 ≤ a := Nat.div_pos (Nat.pow_log_le_self p (by omega)) hq_pos
            have ha_le : a ≤ p - 1 := by have : a < p := by rw [Nat.div_lt_iff_lt_mul hq_pos]; linarith
                                         omega
            have hb_lt : b < q := Nat.mod_lt m hq_pos
            have hb1 : 1 ≤ b := by
              by_contra h0; exact hpdvd (by rw [← hm_eq, show b = 0 by omega, add_zero]; exact dvd_mul_of_dvd_right (dvd_pow_self p (by omega)) a)
            by_cases ha_eq1 : a = 1
            · rw [ha_eq1, one_mul] at hm_eq
              by_cases hb_eq1 : b = 1
              · have hm_q1 : m = q + 1 := by omega
                rw [hm_q1]; refine ⟨?_, ?_⟩
                · rw [zmod2_cast_even hq_odd.add_one]; intro c hc hne; by_contra hne0
                  rcases Nat.even_or_odd c with he | ho
                  · exact hne0 (zmod2_cast_even he)
                  · exact hne (theoremT_even_parity p hp_odd hi c hc ho)
                · rw [sdim_eq_of_sameModIp p (isUnipotent_tenOp p (isUnipotent_jordanBlock K (q + 1)))
                      (isUnipotent_prodMap (isUnipotent_jordanBlock K (p ^ 2 * q - p + 2)) (isUnipotent_jordanBlock K (p * q - 1)))
                      (by simpa only [← hq_def] using theoremT (K := K) p hp_odd hi),
                    sdim_prodMap p (isUnipotent_jordanBlock K _) (isUnipotent_jordanBlock K _),
                    sdim_jordanBlock p (by nlinarith), sdim_jordanBlock p (by nlinarith), sdim_jordanBlock p (by omega)]
                  have hev1 : Even (p ^ 2 * q - p + 2) := by
                    obtain ⟨s, hs⟩ := (hp_odd.pow (n := 2)).mul hq_odd; obtain ⟨t, ht⟩ := hp_odd; have : p ≤ p ^ 2 * q := by nlinarith
                    exact ⟨s - t + 1, by omega⟩
                  have hev2 : Even (p * q - 1) := by obtain ⟨s, hs⟩ := hp_odd.mul hq_odd; exact ⟨s, by omega⟩
                  rw [neg_one_pow_succ_of_even hev1, neg_one_pow_succ_of_even hev2, neg_one_pow_succ_of_even hq_odd.add_one,
                    show ((p ^ 2 * q - p + 2 : ℕ) : ZMod p) = 2 by rw [Nat.cast_add, Nat.cast_sub (by nlinarith), Nat.cast_mul, Nat.cast_pow, hp0]; simp,
                    show ((p * q - 1 : ℕ) : ZMod p) = -1 by rw [Nat.cast_sub (by nlinarith), Nat.cast_mul, hp0]; simp,
                    show ((q + 1 : ℕ) : ZMod p) = 1 by rw [Nat.cast_add, hq0]; simp]; ring
              · have hm_qb : m = q + b := by omega
                have hsame := hm_qb ▸ green_step_q_add (K := K) p hi hb1 hb_lt
                have hten := tenOp_tensor_sameModIp p (isUnipotent_jordanBlock K (q + 1)) (isUnipotent_jordanBlock K b) (isUnipotent_jordanBlock K m) hsame
                refine ⟨?_, ?_⟩
                · have hpar := hasParity_tensor_unconditional p hp2 (isUnipotent_tenOp p _) (isUnipotent_tenOp p _)
                    (ih (q + 1) (by omega) (by omega)).1 (ih b (by omega) hb1).1
                  rw [show ((q + 1 : ℕ) : ZMod 2) + (b : ZMod 2) + 1 = (m : ZMod 2) by rw [hm_qb]; push_cast; ring_nf; rw [zmod2_two_eq_zero]; ring] at hpar
                  exact hasParity_of_sameModIp hten hpar
                · rw [← sdim_eq_of_sameModIp p (isUnipotent_tensorMap (isUnipotent_tenOp p _) (isUnipotent_tenOp p _)) (isUnipotent_tenOp p _) hten,
                    sdim_tensorMap p hp2 (isUnipotent_tenOp p _) (isUnipotent_tenOp p _),
                    (ih (q + 1) (by omega) (by omega)).2, (ih b (by omega) hb1).2,
                    ← sdim_tensorMap p hp2 (isUnipotent_jordanBlock K _) (isUnipotent_jordanBlock K _),
                    sdim_eq_of_sameModIp p (isUnipotent_tensorMap _ _) (isUnipotent_jordanBlock K _) hsame]
            · set a' := a - 1
              have ha'succ : (a' + 1) * q + b = m := by rw [show a' + 1 = a by omega, hm_eq]
              have hq1_lt : q + 1 < m := by have : 2 * q ≤ a * q := Nat.mul_le_mul_right q (by omega); omega
              have ha'm_lt : a' * q + b < m := by have : (a' + 1) * q = a' * q + q := by ring; omega
              have ha'm1_lt : (a' - 1) * q + b < m := by have : (a' - 1) * q ≤ a' * q := Nat.mul_le_mul_right q (Nat.sub_le _ _); omega
              have hpf_u := prodFunOp_isUnipotent (isUnipotent_jordanBlock K (q - 1)) (isUnipotent_jordanBlock K (a' * q + b))
              have hsum2_u := sumFunOp_isUnipotent (isUnipotent_jordanBlock K m) (isUnipotent_jordanBlock K ((a' - 1) * q + b))
              have hten := tenOp_tensor_sameModIp p (isUnipotent_jordanBlock K (q + 1)) (isUnipotent_jordanBlock K (a' * q + b))
                (sumFunOp_isUnipotent hpf_u hsum2_u) (ha'succ ▸ green_step_general (K := K) p hi (by omega) (by omega) hb1 hb_lt)
              refine ⟨?_, ?_⟩
              · have hpar := hasParity_tensor_unconditional p hp2 (isUnipotent_tenOp p _) (isUnipotent_tenOp p _)
                  (ih (q + 1) hq1_lt (by omega)).1 (ih (a' * q + b) ha'm_lt (by omega)).1
                rw [show ((q + 1 : ℕ) : ZMod 2) + ((a' * q + b : ℕ) : ZMod 2) + 1 = (m : ZMod 2) by
                  rw [show m = q + (a' * q + b) by have : (a' + 1) * q = a' * q + q := by ring; omega]; push_cast; ring_nf; rw [zmod2_two_eq_zero]; ring] at hpar
                exact hasParity_of_le_nonDvd (fun c hc ↦ by
                  rw [hten c hc, tenOp_prodMap_sameModIp p hpf_u hsum2_u c hc, blockCount_prodMap,
                    tenOp_prodMap_sameModIp p (isUnipotent_jordanBlock K m) (isUnipotent_jordanBlock K ((a' - 1) * q + b)) c hc, blockCount_prodMap]; omega) hpar
              · have hEqTen : sdim p (tenOp K p (jordanBlock K (q + 1))) * sdim p (tenOp K p (jordanBlock K (a' * q + b))) =
                    sdim p (tenOp K p (jordanBlock K (q - 1))) * sdim p (tenOp K p (jordanBlock K (a' * q + b))) +
                      (sdim p (tenOp K p (jordanBlock K m)) + sdim p (tenOp K p (jordanBlock K ((a' - 1) * q + b)))) := by
                  rw [← sdim_tensorMap p hp2 (isUnipotent_tenOp p _) (isUnipotent_tenOp p _),
                    ← sdim_tensorMap p hp2 (isUnipotent_tenOp p (isUnipotent_jordanBlock K (q - 1))) (isUnipotent_tenOp p _),
                    sdim_eq_of_sameModIp p (isUnipotent_tensorMap (isUnipotent_tenOp p _) (isUnipotent_tenOp p _)) (isUnipotent_tenOp p (sumFunOp_isUnipotent hpf_u hsum2_u)) hten,
                    sdim_eq_of_sameModIp p (isUnipotent_tenOp p (sumFunOp_isUnipotent hpf_u hsum2_u)) (isUnipotent_prodMap (isUnipotent_tenOp p hpf_u) (isUnipotent_tenOp p hsum2_u)) (tenOp_prodMap_sameModIp p hpf_u hsum2_u),
                    sdim_prodMap p (isUnipotent_tenOp p hpf_u) (isUnipotent_tenOp p hsum2_u),
                    sdim_eq_of_sameModIp p (isUnipotent_tenOp p hpf_u) (isUnipotent_tensorMap (isUnipotent_tenOp p _) (isUnipotent_tenOp p _)) (fun c _ ↦ blockCount_tenOp_prodFunOp p _ _ c),
                    sdim_eq_of_sameModIp p (isUnipotent_tenOp p hsum2_u) (isUnipotent_prodMap (isUnipotent_tenOp p _) (isUnipotent_tenOp p _))
                      (tenOp_prodMap_sameModIp p (isUnipotent_jordanBlock K m) (isUnipotent_jordanBlock K ((a' - 1) * q + b))),
                    sdim_prodMap p (isUnipotent_tenOp p _) (isUnipotent_tenOp p _)]
                have hEqPlain : sdim p (jordanBlock K (q + 1)) * sdim p (jordanBlock K (a' * q + b)) =
                    sdim p (jordanBlock K (q - 1)) * sdim p (jordanBlock K (a' * q + b)) +
                      (sdim p (jordanBlock K m) + sdim p (jordanBlock K ((a' - 1) * q + b))) := by
                  have hu1 := isUnipotent_tensorMap (isUnipotent_jordanBlock K (q - 1)) (isUnipotent_jordanBlock K (a' * q + b))
                  have hu2 := isUnipotent_prodMap (isUnipotent_jordanBlock K m) (isUnipotent_jordanBlock K ((a' - 1) * q + b))
                  rw [← sdim_tensorMap p hp2 (isUnipotent_jordanBlock K _) (isUnipotent_jordanBlock K _),
                    ← sdim_tensorMap p hp2 (isUnipotent_jordanBlock K (q - 1)) (isUnipotent_jordanBlock K _),
                    sdim_eq_of_sameModIp p (isUnipotent_tensorMap _ _) (isUnipotent_prodMap hu1 hu2)
                      (fun c hc ↦ by have hg := green_recurrence_mod_Ip (K := K) p hi (by omega) (by omega) hb1 (by rwa [← hq_def]) c hc; rwa [← hq_def, ha'succ] at hg),
                    sdim_prodMap p hu1 hu2, sdim_prodMap p (isUnipotent_jordanBlock K _) (isUnipotent_jordanBlock K _)]
                rw [(ih (q + 1) hq1_lt (by omega)).2, (ih (a' * q + b) ha'm_lt (by omega)).2,
                  (ih (q - 1) (by omega) (by omega)).2, (ih ((a' - 1) * q + b) ha'm1_lt (by omega)).2, hEqPlain] at hEqTen
                exact add_right_cancel (add_left_cancel hEqTen.symm)

theorem theorem6_conjectureC_jordanBlock (p : ℕ) [Fact p.Prime] [CharP K p] (hp_odd : Odd p)
    (m : ℕ) (hm : 1 ≤ m) : HasParity p (tenOp K p (jordanBlock K m)) (m : ZMod 2) :=
  (tenOp_jordanBlock_parity_and_sdim p hp_odd m hm).1

theorem theorem6_conjectureC (p : ℕ) [Fact p.Prime] [CharP K p] (hp_odd : Odd p)
    {I : Type*} [Fintype I] [DecidableEq I] {f : Module.End K (I → K)}
    (hf : IsUnipotent f) {ε : ZMod 2} (hpf : HasParity p f ε) : HasParity p (tenOp K p f) ε := by
  classical
  obtain ⟨k, a, e, ha_pos, he, hcard⟩ := exists_piMap_jordanBlock hf
  obtain ⟨es, hes⟩ := sigmaJordanOp_conj_piMap (K := K) a
  intro c hc hne
  rw [blockCount_tenOp_conj p (e.trans es.symm)
      (fun _ ↦ es.injective (by simp only [LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply, he, hes])) c,
    tenOp_sigmaJordanOp_sameModIp p k a c hc] at hne
  obtain ⟨j, _, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  have haj_par : (a j : ZMod 2) = ε := hpf (a j) (fun hdvd ↦ hj (tenOp_jordanBlock_inIp_of_dvd p hdvd c hc)) (by
    rw [hcard (a j) (ha_pos j)]; exact (Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, rfl⟩⟩).ne')
  rw [← haj_par]; exact theorem6_conjectureC_jordanBlock p hp_odd (a j) (ha_pos j) c hc hj

theorem solve_prop74 (p : ℕ) [Fact p.Prime] [CharP K p] (hp_odd : Odd p) {e : ℕ} (he : 1 ≤ e)
    (hPe : ∀ b, HasParity p (extMap b (jordanBlock K e)) ((b * (e - 1) + 1 : ℕ) : ZMod 2)) :
    ∀ r, HasParity p (extMap r (jordanBlock K (p * e))) ((r * (p * e - 1) + 1 : ℕ) : ZMod 2) := fun r ↦ by
  by_cases hpr : p ∣ r
  · obtain ⟨b, rfl⟩ := hpr
    have hten := theorem6_conjectureC p hp_odd (isUnipotent_extMapBasisOp b (isUnipotent_jordanBlock K e))
      (fun c hc hne ↦ hPe b c hc (by rwa [blockCount_extMapBasisOp] at hne))
    have hpeq : ((b * (e - 1) + 1 : ℕ) : ZMod 2) = ((p * b * (p * e - 1) + 1 : ℕ) : ZMod 2) := by
      have hpe1 : 1 ≤ p * e := Nat.mul_pos (Fact.out : p.Prime).pos he
      rw [Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub he,
        Nat.cast_sub hpe1, Nat.cast_mul, zmod2_cast_odd hp_odd]; ring
    rw [← hpeq]; exact hasParity_of_sameModIp (fun c hc ↦ (extMap_jordanBlock_mul_prime_sameModIp (K := K) p hp_odd he b c hc).symm) hten
  · exact hasParity_of_inIp (extMap_jordanBlock_mul_prime_inIp p he hpr) _

theorem theorem6_mul_prime_pow (p : ℕ) [Fact p.Prime] [CharP K p] (hp_odd : Odd p)
    {e : ℕ} (he : 1 ≤ e) (k : ℕ)
    (hPe : ∀ b, HasParity p (extMap b (jordanBlock K e)) ((b * (e - 1) + 1 : ℕ) : ZMod 2)) :
    ∀ r, HasParity p (extMap r (jordanBlock K (p ^ k * e))) ((r * (p ^ k * e - 1) + 1 : ℕ) : ZMod 2) := by
  induction k with
  | zero => rw [pow_zero, one_mul]; exact hPe
  | succ k ih => rw [pow_succ', mul_assoc]; exact solve_prop74 p hp_odd (Nat.mul_pos (pow_pos (Fact.out : p.Prime).pos k) he) ih

theorem theorem7_sdim_tenOp_jordanBlock (p : ℕ) [Fact p.Prime] [CharP K p] (hp_odd : Odd p)
    (m : ℕ) (hm : 1 ≤ m) : sdim p (tenOp K p (jordanBlock K m)) = sdim p (jordanBlock K m) :=
  (tenOp_jordanBlock_parity_and_sdim p hp_odd m hm).2

theorem theorem7_sdim_tenOp (p : ℕ) [Fact p.Prime] [CharP K p] (hp_odd : Odd p)
    {I : Type*} [Fintype I] [DecidableEq I] {f : Module.End K (I → K)} (hf : IsUnipotent f) :
    sdim p (tenOp K p f) = sdim p f := by
  classical
  obtain ⟨k, a, e, ha_pos, he, _⟩ := exists_piMap_jordanBlock hf
  obtain ⟨es, hes⟩ := sigmaJordanOp_conj_piMap (K := K) a
  have hsame : SameModIp p (tenOp K p f) (LinearMap.piMap fun j : Fin k ↦ tenOp K p (jordanBlock K (a j))) := fun c hc ↦ by
    rw [blockCount_tenOp_conj p (e.trans es.symm)
        (fun _ ↦ es.injective (by simp only [LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply, he, hes])) c,
      tenOp_sigmaJordanOp_sameModIp p k a c hc, blockCount_piMap]
  rw [sdim_eq_of_sameModIp p (isUnipotent_tenOp p hf) (isUnipotent_piMap fun j ↦ isUnipotent_tenOp p (isUnipotent_jordanBlock K (a j))) hsame,
    sdim_piMap p _ (fun j ↦ isUnipotent_tenOp p (isUnipotent_jordanBlock K (a j))),
    sdim_conj p f _ e he, sdim_piMap p _ (fun j ↦ isUnipotent_jordanBlock K (a j))]
  exact Finset.sum_congr rfl fun j _ ↦ theorem7_sdim_tenOp_jordanBlock p hp_odd (a j) (ha_pos j)

@[expose] noncomputable def sdimLambdaPoly {M : Type*} [AddCommGroup M] [Module K M]
    [FiniteDimensional K M] (p : ℕ) (f : Module.End K M) : Polynomial (ZMod p) :=
  ∑ r ∈ Finset.range (finrank K M + 1), Polynomial.C (sdim p (extMap r f)) * Polynomial.X ^ r

@[expose] def HasLambdaSdim {M : Type*} [AddCommGroup M] [Module K M] [FiniteDimensional K M]
    (p : ℕ) (f : Module.End K M) : Prop :=
  sdimLambdaPoly p f = (1 + Polynomial.C ((-1 : ZMod p) ^ (finrank K M + 1)) * Polynomial.X) ^ finrank K M

lemma coeff_sdimLambdaPoly {M : Type*} [AddCommGroup M] [Module K M] [FiniteDimensional K M]
    (p : ℕ) (f : Module.End K M) (r : ℕ) : (sdimLambdaPoly p f).coeff r = sdim p (extMap r f) := by
  dsimp only [sdimLambdaPoly]; rw [Polynomial.finsetSum_coeff]
  by_cases hr : r ≤ finrank K M
  · rw [Finset.sum_eq_single r (fun _ _ hk ↦ by simp [Ne.symm hk]) (fun h ↦ absurd (Finset.mem_range.mpr (by omega)) h)]; simp
  · rw [Finset.sum_eq_zero fun _ hk ↦ by simp [show r ≠ _ by have := Finset.mem_range.mp hk; omega]]
    exact (sdim_eq_zero_of_inIp p fun d _ ↦ blockCount_extMap_of_finrank_lt f (by omega) d).symm

theorem sdimLambdaPoly_prodMap (p : ℕ) [Fact p.Prime] [CharP K p] (hp_odd : Odd p) {M N : Type*}
    [AddCommGroup M] [Module K M] [FiniteDimensional K M] [AddCommGroup N] [Module K N] [FiniteDimensional K N]
    {f : Module.End K M} {g : Module.End K N} (hf : IsUnipotent f) (hg : IsUnipotent g) :
    sdimLambdaPoly p (LinearMap.prodMap f g) = sdimLambdaPoly p f * sdimLambdaPoly p g := by
  have hp2 : p ≠ 2 := by obtain ⟨t, ht⟩ := hp_odd; omega
  ext r; rw [coeff_sdimLambdaPoly, Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ]
  have hpi : sdim p (extMap r (LinearMap.prodMap f g)) =
      ∑ i : Fin (r + 1), sdim p (TensorProduct.map (extMap i.1 f) (extMap (r - i.1) g)) := by
    rw [← sdim_piMap p _ (fun i : Fin (r + 1) ↦ isUnipotent_tensorMap (isUnipotent_extMap hf i.1) (isUnipotent_extMap hg (r - i.1)))]
    exact (sdim_conj p _ _ (extProdEquiv K M N r) (extProdEquiv_naturality f g r)).symm
  rw [hpi, Fin.sum_univ_eq_sum_range (fun i ↦ sdim p (TensorProduct.map (extMap i f) (extMap (r - i) g)))]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [sdim_tensorMap p hp2 (isUnipotent_extMap hf i) (isUnipotent_extMap hg (r - i)), coeff_sdimLambdaPoly, coeff_sdimLambdaPoly]

theorem sdimLambdaPoly_piMap (p : ℕ) [Fact p.Prime] [CharP K p] (hp_odd : Odd p) {k : ℕ}
    {M : Fin k → Type*} [∀ i, AddCommGroup (M i)] [∀ i, Module K (M i)] [∀ i, FiniteDimensional K (M i)]
    (f : ∀ i, Module.End K (M i)) (hf : ∀ i, IsUnipotent (f i)) :
    sdimLambdaPoly p (LinearMap.piMap f) = ∏ i : Fin k, sdimLambdaPoly p (f i) := by
  induction k with
  | zero =>
    ext r; rw [Finset.univ_eq_empty, Finset.prod_empty, coeff_sdimLambdaPoly]
    have hfin : finrank K (∀ i : Fin 0, M i) = 0 := by rw [Module.finrank_pi_fintype]; simp
    cases r with
    | zero => simp [extMap_zero, sdim_one, exteriorPower.finrank_eq, hfin]
    | succ r => simp only [Polynomial.coeff_one, Nat.succ_ne_zero, ↓reduceIte]
                exact sdim_eq_zero_of_inIp p fun d _ ↦ blockCount_extMap_of_finrank_lt _ (by omega) d
  | succ k ih =>
    let e : (∀ i : Fin (k + 1), M i) ≃ₗ[K] (M 0 × (∀ i : Fin k, M i.succ)) :=
      { toFun := fun v ↦ (v 0, fun i ↦ v i.succ), invFun := fun p' i ↦ Fin.cases p'.1 p'.2 i
        map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
        left_inv := fun _ ↦ funext fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i, right_inv := fun _ ↦ rfl }
    have hconj : sdimLambdaPoly p (LinearMap.piMap f) =
        sdimLambdaPoly p (LinearMap.prodMap (f 0) (LinearMap.piMap fun i : Fin k ↦ f i.succ)) := by
      ext r; rw [coeff_sdimLambdaPoly, coeff_sdimLambdaPoly]
      exact sdim_conj p _ _ (extMapLinearEquiv r e) (extMapLinearEquiv_naturality r e (fun _ ↦ rfl))
    rw [hconj, sdimLambdaPoly_prodMap p hp_odd (hf 0) (isUnipotent_piMap fun i ↦ hf i.succ),
      ih (fun i ↦ f i.succ) (fun i ↦ hf i.succ), Fin.prod_univ_succ]

theorem theorem7_lambda_sdim_mul_prime_pow (p : ℕ) [Fact p.Prime] [CharP K p] (hp_odd : Odd p)
    {e : ℕ} (he : 1 ≤ e) (k : ℕ) (hL : HasLambdaSdim p (jordanBlock K e)) :
    HasLambdaSdim p (jordanBlock K (p ^ k * e)) := by
  have hp : p.Prime := Fact.out
  induction k with
  | zero => rw [pow_zero, one_mul]; exact hL
  | succ k ih =>
    set m := p ^ k * e; have hm1 : 1 ≤ m := Nat.mul_pos (pow_pos hp.pos k) he
    rw [pow_succ', mul_assoc]; dsimp only [HasLambdaSdim] at ih ⊢; rw [finrank_fin_fun] at ih ⊢
    have hcomp : sdimLambdaPoly p (jordanBlock K (p * m)) = (sdimLambdaPoly p (jordanBlock K m)).comp (Polynomial.X ^ p) := by
      ext r; rw [coeff_sdimLambdaPoly]
      have hcc : ((sdimLambdaPoly p (jordanBlock K m)).comp (Polynomial.X ^ p)).coeff r =
          if p ∣ r then (sdimLambdaPoly p (jordanBlock K m)).coeff (r / p) else 0 := by
        conv_lhs => dsimp only [sdimLambdaPoly]
        rw [Polynomial.sum_comp, Polynomial.finsetSum_coeff]
        simp only [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_pow_comp, ← pow_mul]
        by_cases hpr : p ∣ r
        · obtain ⟨b, rfl⟩ := hpr; simp only [dvd_mul_right, ↓reduceIte, Nat.mul_div_cancel_left b hp.pos]
          by_cases hbm : b ≤ m
          · rw [Finset.sum_eq_single b
              (fun j _ hjb ↦ by rw [Polynomial.coeff_C_mul_X_pow]; simp [show p * b ≠ p * j from fun h ↦ hjb (Nat.eq_of_mul_eq_mul_left hp.pos h.symm)])
              (fun h ↦ absurd (Finset.mem_range.mpr (by rw [finrank_fin_fun]; omega)) h),
              mul_comm p b, Polynomial.coeff_C_mul_X_pow, if_pos rfl, coeff_sdimLambdaPoly]
          · rw [Finset.sum_eq_zero (fun j hj ↦ by
                rw [Finset.mem_range, finrank_fin_fun] at hj; rw [Polynomial.coeff_C_mul_X_pow]
                simp [show p * b ≠ p * j from fun h ↦ by have := Nat.eq_of_mul_eq_mul_left hp.pos h; omega]), coeff_sdimLambdaPoly]
            exact (sdim_eq_zero_of_inIp p fun d _ ↦ blockCount_extMap_of_finrank_lt (jordanBlock K m) (by rw [finrank_fin_fun]; omega) d).symm
        · simp only [hpr, ↓reduceIte]
          exact Finset.sum_eq_zero fun j _ ↦ by rw [Polynomial.coeff_C_mul_X_pow]; simp [show r ≠ p * j from fun h ↦ hpr ⟨j, h⟩]
      rw [hcc]; split_ifs with hpr
      · obtain ⟨b, rfl⟩ := hpr; rw [Nat.mul_div_cancel_left b hp.pos, coeff_sdimLambdaPoly]
        have hbu := isUnipotent_extMapBasisOp b (isUnipotent_jordanBlock K m)
        rw [sdim_eq_of_sameModIp p (isUnipotent_extMap (isUnipotent_jordanBlock K (p * m)) (p * b)) (isUnipotent_tenOp p hbu)
            (extMap_jordanBlock_mul_prime_sameModIp p hp_odd hm1 b),
          theorem7_sdim_tenOp p hp_odd hbu,
          sdim_eq_of_sameModIp p hbu (isUnipotent_extMap (isUnipotent_jordanBlock K m) b) (fun d _ ↦ blockCount_extMapBasisOp b (jordanBlock K m) d)]
      · exact sdim_eq_zero_of_inIp p (extMap_jordanBlock_mul_prime_inIp p hm1 hpr)
    rw [hcomp, ih, Polynomial.pow_comp, Polynomial.add_comp, Polynomial.one_comp, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_comp]
    have hsign : (-1 : ZMod p) ^ (m + 1) = (-1 : ZMod p) ^ (p * m + 1) := by
      have hpow2 : ∀ n : ℕ, (-1 : ZMod p) ^ n = (-1 : ZMod p) ^ (n % 2) := fun n ↦ by
        conv_lhs => rw [← Nat.div_add_mod n 2, pow_add, pow_mul]; norm_num
      obtain ⟨t, ht⟩ := hp_odd; rw [hpow2 (m + 1), hpow2 (p * m + 1)]
      congr 1; rw [ht, show (2 * t + 1) * m + 1 = 2 * (t * m) + (m + 1) by ring]; omega
    rw [hsign]; conv_rhs => rw [pow_mul]
    congr 1; rw [add_pow_char (R := Polynomial (ZMod p)) (p := p), one_pow, mul_pow, ← Polynomial.C_pow]
    congr 2; rw [← pow_mul, mul_comm _ p, pow_mul, hp_odd.neg_one_pow]

theorem half_spin_sep_of_per_block_lambda_sdim (p : ℕ) [Fact p.Prime] [CharP K p] (hp_odd : Odd p)
    {k : ℕ} (d : Fin k → ℕ) (hd_even : ∀ i, Even (d i)) (hL : ∀ i, HasLambdaSdim p (jordanBlock K (d i))) :
    let u : Module.End K (∀ i : Fin k, Fin (d i) → K) := LinearMap.piMap fun i ↦ jordanBlock K (d i)
    sdim p (extEven u) - sdim p (extOdd u) = (2 : ZMod p) ^ (∑ i : Fin k, d i) ∧
    ¬ ∃ e : ExtEven K (∀ i : Fin k, Fin (d i) → K) ≃ₗ[K] ExtOdd K (∀ i : Fin k, Fin (d i) → K),
      ∀ x, e (extEven u x) = extOdd u (e x) := by
  intro u
  have hpoly : sdimLambdaPoly p u = (1 - Polynomial.X) ^ (∑ i : Fin k, d i) := by
    rw [sdimLambdaPoly_piMap p hp_odd _ (fun i ↦ isUnipotent_jordanBlock K (d i))]
    have hfac : ∀ i : Fin k, sdimLambdaPoly p (jordanBlock K (d i)) = (1 - Polynomial.X) ^ (d i) := fun i ↦ by
      have hi := hL i; dsimp only [HasLambdaSdim] at hi; rw [finrank_fin_fun] at hi
      rw [hi, neg_one_pow_succ_of_even (hd_even i), map_neg, map_one, neg_mul, one_mul, ← sub_eq_add_neg]
    simp_rw [hfac, Finset.prod_pow_eq_pow_sum]
  have hdiff : sdim p (extEven u) - sdim p (extOdd u) = (2 : ZMod p) ^ (∑ i : Fin k, d i) := by
    rw [sdim_extEven_sub_extOdd p (isUnipotent_piMap fun i ↦ isUnipotent_jordanBlock K (d i))]
    have heval := congrArg (Polynomial.eval (-1 : ZMod p)) hpoly
    simp only [Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X,
      sub_neg_eq_add, show (1 : ZMod p) + 1 = 2 by ring] at heval
    rw [← heval]; dsimp only [sdimLambdaPoly]; rw [Polynomial.eval_finsetSum]
    exact Finset.sum_congr rfl fun _ _ ↦ by
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]; exact mul_comm _ _
  refine ⟨hdiff, half_spin_sep_of_sdim_ne p fun hEq ↦ pow_ne_zero _ (fun h20 ↦ ?_) (by rw [← hdiff, hEq, sub_self])⟩
  have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h20)
  obtain ⟨t, ht⟩ := hp_odd; have := Nat.le_of_dvd (by decide) hdvd; have := (Fact.out : p.Prime).two_le; omega

theorem hasLambdaSdim_of_hasParity (p : ℕ) [Fact p.Prime] [CharP K p] {m : ℕ}
    (hP : ∀ r, HasParity p (extMap r (jordanBlock K m)) ((r * (m - 1) + 1 : ℕ) : ZMod 2)) :
    HasLambdaSdim p (jordanBlock K m) := by
  dsimp only [HasLambdaSdim]; rw [finrank_fin_fun]; ext r; rw [coeff_sdimLambdaPoly]
  by_cases hrm : r ≤ m
  · have hcoeff : ((1 + Polynomial.C ((-1 : ZMod p) ^ (m + 1)) * Polynomial.X) ^ m).coeff r =
        (-1 : ZMod p) ^ (r * (m + 1)) * (m.choose r : ZMod p) := by
      rw [add_comm, add_pow, Polynomial.finsetSum_coeff, Finset.sum_eq_single r
        (fun _ _ hkr ↦ by rw [one_pow, mul_one, mul_pow, ← Polynomial.C_pow, Polynomial.coeff_mul_natCast, Polynomial.coeff_C_mul_X_pow]; simp [Ne.symm hkr])
        (fun h ↦ absurd (Finset.mem_range.mpr (by omega)) h),
        one_pow, mul_one, mul_pow, ← Polynomial.C_pow, ← pow_mul, mul_comm (m + 1) r, Polynomial.coeff_mul_natCast, Polynomial.coeff_C_mul_X_pow]; simp
    have hsdim := sdim_of_hasParity p (isUnipotent_extMap (isUnipotent_jordanBlock K m) r) (hP r)
    rw [exteriorPower.finrank_eq, finrank_fin_fun] at hsdim; rw [hcoeff, hsdim]; congr 1
    by_cases hm0 : m = 0
    · subst hm0; have : r = 0 := by omega
      subst this; simp
    · have hpar_eq : ((r * (m - 1) + 1 : ℕ) : ZMod 2) = 0 ↔ Odd (r * (m + 1)) := by
        have hsame : (r * (m - 1) + 1 : ℕ) % 2 = (r * (m + 1) + 1 : ℕ) % 2 := by
          have : r * (m + 1) = r * (m - 1) + 2 * r := by have := Nat.sub_add_cancel (by omega : 1 ≤ m); nlinarith
          omega
        rw [← ZMod.natCast_mod _ 2, hsame, ZMod.natCast_mod]
        rcases Nat.even_or_odd (r * (m + 1)) with he | ho
        · simp [Nat.not_odd_iff_even.mpr he, zmod2_cast_odd he.add_one]
        · simp [ho, zmod2_cast_even ho.add_one]
      split_ifs with h0
      · exact (hpar_eq.mp h0).neg_one_pow.symm
      · exact (Nat.not_odd_iff_even.mp (mt hpar_eq.mpr h0)).neg_one_pow.symm
  · rw [sdim_eq_zero_of_inIp p fun d _ ↦ blockCount_extMap_of_finrank_lt (jordanBlock K m) (by rw [finrank_fin_fun]; omega) d]
    symm; apply Polynomial.coeff_eq_zero_of_natDegree_lt
    calc ((1 + Polynomial.C ((-1 : ZMod p) ^ (m + 1)) * Polynomial.X) ^ m).natDegree
        ≤ m * (1 + Polynomial.C ((-1 : ZMod p) ^ (m + 1)) * Polynomial.X).natDegree := Polynomial.natDegree_pow_le
      _ ≤ m * 1 := Nat.mul_le_mul_left m <| (Polynomial.natDegree_add_le _ _).trans
            (max_le (by simp) ((Polynomial.natDegree_C_mul_le _ _).trans (by simp)))
      _ < r := by omega

end Theorems6And7

/-! #### 3. Below-`p` Parity, Theorem 3, Proposition 4, and §3 Half-Spin Separation -/

section BelowPAndTheorem3

variable {K : Type*} [Field K]

@[expose] def tensorPowOp (a : ℕ) {I : Type*} [Fintype I] [DecidableEq I]
    (f : Module.End K (I → K)) : Module.End K ((Fin a → I) → K) where
  toFun v α := ∑ β : Fin a → I, (∏ j : Fin a, f (Pi.single (β j) 1) (α j)) * v β
  map_add' _ _ := funext fun _ ↦ by simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' _ _ := funext fun _ ↦ by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

@[expose] def permAct {a : ℕ} {I : Type*} (σ : Equiv.Perm (Fin a)) : Module.End K ((Fin a → I) → K) where
  toFun v α := v (α ∘ σ); map_add' _ _ := rfl; map_smul' _ _ := rfl

lemma permAct_comm_tensorPowOp (a : ℕ) {I : Type*} [Fintype I] [DecidableEq I]
    (f : Module.End K (I → K)) (σ : Equiv.Perm (Fin a)) :
    Commute (permAct (K := K) (I := I) σ) (tensorPowOp a f) :=
  LinearMap.ext fun v ↦ funext fun α ↦ by
    simp only [Module.End.mul_apply, permAct, tensorPowOp, LinearMap.coe_mk, AddHom.coe_mk, Function.comp_apply]
    rw [← Equiv.sum_comp (Equiv.arrowCongr σ (Equiv.refl I)).symm]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    change (∏ j : Fin a, f (Pi.single (β (σ j)) 1) (α (σ j))) * v (β ∘ σ) = _
    rw [Equiv.prod_comp σ fun j ↦ f (Pi.single (β j) 1) (α j)]

private lemma tensorPowOp_zero_eq_one {I : Type*} [Fintype I] [DecidableEq I] (f : Module.End K (I → K)) :
    tensorPowOp 0 f = 1 := LinearMap.ext fun v ↦ funext fun _ ↦ by
  simp only [tensorPowOp, LinearMap.coe_mk, AddHom.coe_mk, Finset.univ_unique, Finset.sum_singleton,
    Finset.univ_eq_empty, Finset.prod_empty, one_mul, Module.End.one_apply]
  exact congrArg v (funext fun j ↦ Fin.elim0 j)

private lemma tensorPowOp_succ_conj (a : ℕ) {I : Type*} [Fintype I] [DecidableEq I] (f : Module.End K (I → K)) :
    ∃ e : ((Fin (a + 1) → I) → K) ≃ₗ[K] ((I → K) ⊗[K] ((Fin a → I) → K)),
      ∀ v, e (tensorPowOp (a + 1) f v) = TensorProduct.map f (tensorPowOp a f) (e v) := by
  let eIdx : (Fin (a + 1) → I) ≃ I × (Fin a → I) :=
    { toFun := fun α ↦ (α 0, fun j ↦ α j.succ), invFun := fun p j ↦ Fin.cases p.1 p.2 j
      left_inv := fun _ ↦ funext fun j ↦ Fin.cases rfl (fun _ ↦ rfl) j, right_inv := fun _ ↦ rfl }
  let eLin : ((Fin (a + 1) → I) → K) ≃ₗ[K] ((I × (Fin a → I)) → K) :=
    { toFun := fun v p ↦ v (eIdx.symm p), invFun := fun w α ↦ w (eIdx α)
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
      left_inv := fun v ↦ funext fun α ↦ congrArg v (eIdx.left_inv α), right_inv := fun w ↦ funext fun p ↦ congrArg w (eIdx.right_inv p) }
  refine ⟨eLin.trans (prodFunEquivTensor K I (Fin a → I)), fun _ ↦ ?_⟩
  simp only [LinearEquiv.trans_apply, ← prodFunEquivTensor_map]; congr 1; funext ⟨_, α⟩
  simp only [eLin, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, tensorPowOp, prodFunOp]
  rw [← Equiv.sum_comp eIdx.symm, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun β _ ↦ ?_
  have hsingle : (∑ γ : Fin a → I, (∏ j : Fin a, f (Pi.single (γ j) 1) (α j)) * Pi.single (M := fun _ : Fin a → I ↦ K) β (1 : K) γ) =
      ∏ j : Fin a, f (Pi.single (β j) 1) (α j) := by
    rw [Finset.sum_eq_single β (fun _ _ hne ↦ by simp [Pi.single_eq_of_ne (M := fun _ : Fin a → I ↦ K) hne])
      (fun h ↦ absurd (Finset.mem_univ _) h)]; simp
  rw [hsingle, Fin.prod_univ_succ]; rfl

lemma isUnipotent_tensorPowOp (a : ℕ) {I : Type*} [Fintype I] [DecidableEq I]
    {f : Module.End K (I → K)} (hf : IsUnipotent f) : IsUnipotent (tensorPowOp a f) := by
  induction a with
  | zero => rw [tensorPowOp_zero_eq_one]; exact isUnipotent_one
  | succ a ih =>
    obtain ⟨e, he⟩ := tensorPowOp_succ_conj a f
    exact isUnipotent_conj e.symm (fun w ↦ e.injective (by rw [he, e.apply_symm_apply, e.apply_symm_apply])) (isUnipotent_tensorMap hf ih)

lemma tensorPowOp_pow_eq_one (a k : ℕ) {I : Type*} [Fintype I] [DecidableEq I]
    {f : Module.End K (I → K)} (hf : f ^ k = 1) : tensorPowOp a f ^ k = 1 := by
  induction a with
  | zero => rw [tensorPowOp_zero_eq_one, one_pow]
  | succ a ih =>
    obtain ⟨e, he⟩ := tensorPowOp_succ_conj a f
    have he_pow : ∀ m v, e ((tensorPowOp (a + 1) f ^ m) v) = TensorProduct.map (f ^ m) (tensorPowOp a f ^ m) (e v) := fun m ↦ by
      induction m with
      | zero => intro _; simp
      | succ m ihm => intro v; rw [pow_succ', Module.End.mul_apply, he, ihm, pow_succ', pow_succ',
          Module.End.mul_eq_comp, Module.End.mul_eq_comp, ← LinearMap.comp_apply, ← TensorProduct.map_comp]
    refine LinearMap.ext fun v ↦ e.injective ?_; rw [he_pow k v, hf, ih]
    induction e v using TensorProduct.inductionOn with
    | tmul _ _ => simp | add _ _ hx hy => rw [map_add, hx, hy]

lemma hasParity_tensorPowOp (p : ℕ) [Fact p.Prime] [CharP K p] (hp_odd : Odd p)
    (a : ℕ) {I : Type*} [Fintype I] [DecidableEq I] {f : Module.End K (I → K)} {ε : ZMod 2}
    (hf : IsUnipotent f) (hpf : HasParity p f ε) :
    HasParity p (tensorPowOp a f) ((a : ZMod 2) * (ε + 1) + 1) := by
  have hp2 : p ≠ 2 := by obtain ⟨t, ht⟩ := hp_odd; omega
  induction a with
  | zero =>
    rw [tensorPowOp_zero_eq_one]; intro c _ hne; rw [blockCount_one] at hne
    have : c = 1 := by by_contra h; simp [h] at hne
    rw [this]; simp
  | succ a ih =>
    obtain ⟨e, he⟩ := tensorPowOp_succ_conj a f
    have hten := hasParity_tensor_unconditional p hp2 hf (isUnipotent_tensorPowOp a hf) hpf ih
    rw [show ε + ((a : ZMod 2) * (ε + 1) + 1) + 1 = ((a + 1 : ℕ) : ZMod 2) * (ε + 1) + 1 by push_cast; ring] at hten
    exact hasParity_of_sameModIp (fun c _ ↦ (blockCount_conj _ _ e he c).symm) hten

@[expose] noncomputable def altProj (a : ℕ) {I : Type*} : Module.End K ((Fin a → I) → K) :=
  (Nat.factorial a : K)⁻¹ • ∑ σ : Equiv.Perm (Fin a), (Equiv.Perm.sign σ : K) • permAct (K := K) (I := I) σ

private lemma permAct_comp_altProj {a : ℕ} {I : Type*} (τ : Equiv.Perm (Fin a)) :
    permAct (K := K) (I := I) τ * altProj a = (Equiv.Perm.sign τ : K) • altProj a :=
  LinearMap.ext fun _ ↦ funext fun α ↦ by
    simp only [Module.End.mul_apply, altProj, LinearMap.smul_apply, LinearMap.coe_sum, Finset.sum_apply,
      permAct, LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [← Equiv.sum_comp (Equiv.mulLeft τ⁻¹)]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    have hcomp : (α ∘ τ) ∘ (Equiv.mulLeft τ⁻¹ σ) = α ∘ σ := funext fun _ ↦ by simp
    have hsgn : (Equiv.Perm.sign (Equiv.mulLeft τ⁻¹ σ) : K) = (Equiv.Perm.sign τ : K) * (Equiv.Perm.sign σ : K) := by
      change (Equiv.Perm.sign (τ⁻¹ * σ) : K) = _; rw [map_mul, map_inv, Int.units_inv_eq_self, Units.val_mul, Int.cast_mul]
    rw [hcomp, hsgn]; ring

private lemma altProj_comp_permAct {a : ℕ} {I : Type*} (τ : Equiv.Perm (Fin a)) :
    altProj (K := K) (I := I) a * permAct τ = (Equiv.Perm.sign τ : K) • altProj a :=
  LinearMap.ext fun _ ↦ funext fun α ↦ by
    simp only [Module.End.mul_apply, altProj, LinearMap.smul_apply, LinearMap.coe_sum, Finset.sum_apply,
      permAct, LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [← Equiv.sum_comp (Equiv.mulRight τ⁻¹)]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    have hcomp : (α ∘ (Equiv.mulRight τ⁻¹ σ)) ∘ τ = α ∘ σ := funext fun _ ↦ by simp
    have hsgn : (Equiv.Perm.sign (Equiv.mulRight τ⁻¹ σ) : K) = (Equiv.Perm.sign τ : K) * (Equiv.Perm.sign σ : K) := by
      change (Equiv.Perm.sign (σ * τ⁻¹) : K) = _; rw [map_mul, map_inv, Int.units_inv_eq_self, Units.val_mul, Int.cast_mul]; ring
    rw [hcomp, hsgn]; ring

lemma altProj_idem {a : ℕ} {I : Type*} (ha : (Nat.factorial a : K) ≠ 0) :
    altProj (K := K) (I := I) a * altProj a = altProj a := by
  have h1 : altProj (K := K) (I := I) a * altProj a = (Nat.factorial a : K)⁻¹ •
      ∑ σ : Equiv.Perm (Fin a), (Equiv.Perm.sign σ : K) • (permAct σ * altProj a) := by
    conv_lhs => arg 1; dsimp only [altProj]
    rw [smul_mul_assoc, Finset.sum_mul]; simp_rw [smul_mul_assoc]
  rw [h1]
  have hterm : ∀ σ : Equiv.Perm (Fin a), (Equiv.Perm.sign σ : K) • (permAct (K := K) (I := I) σ * altProj a) = altProj a := fun σ ↦ by
    rw [permAct_comp_altProj, smul_smul]
    rw [show ((Equiv.Perm.sign σ : ℤ) : K) * ((Equiv.Perm.sign σ : ℤ) : K) = 1 by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h], one_smul]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul K, smul_smul, inv_mul_cancel₀ ha, one_smul]

lemma altProj_comm_tensorPowOp (a : ℕ) {I : Type*} [Fintype I] [DecidableEq I]
    (f : Module.End K (I → K)) : Commute (altProj (K := K) (I := I) a) (tensorPowOp a f) :=
  Commute.smul_left (Commute.sum_left _ _ _ fun σ _ ↦ (permAct_comm_tensorPowOp a f σ).smul_left _) _

lemma extMap_equiv_range_altProj_forall {a : ℕ} {I : Type*} [Fintype I] [DecidableEq I]
    (ha : (Nat.factorial a : K) ≠ 0) :
    ∃ e : (⋀[K]^a (I → K)) ≃ₗ[K] LinearMap.range (altProj (K := K) (I := I) a),
      ∀ (f : Module.End K (I → K)) (x : ⋀[K]^a (I → K)), e (extMap a f x) =
        LinearMap.restrict (tensorPowOp a f)
          (fun _ hy ↦ by obtain ⟨w, rfl⟩ := hy; exact ⟨tensorPowOp a f w, commute_apply (altProj_comm_tensorPowOp a f) w⟩) (e x) := by
  let mult : MultilinearMap K (fun _ : Fin a ↦ (I → K)) ((Fin a → I) → K) :=
    { toFun := fun v α ↦ ∏ j : Fin a, v j (α j)
      map_update_add' := fun v j x y ↦ funext fun α ↦ by
        simp only [Pi.add_apply]
        have hup : ∀ (u : I → K) t, (Function.update v j u) t (α t) = Function.update (fun i ↦ v i (α i)) j (u (α j)) t :=
          fun _ t ↦ by by_cases ht : t = j; · subst ht; simp
                       · simp [Function.update_of_ne ht]
        simp_rw [hup]; simpa [MultilinearMap.mkPiRing_apply] using
          (MultilinearMap.mkPiRing K (Fin a) (1 : K)).map_update_add (fun i ↦ v i (α i)) j (x (α j)) (y (α j))
      map_update_smul' := fun v j c x ↦ funext fun α ↦ by
        simp only [Pi.smul_apply, smul_eq_mul]
        have hup : ∀ (u : I → K) t, (Function.update v j u) t (α t) = Function.update (fun i ↦ v i (α i)) j (u (α j)) t :=
          fun _ t ↦ by by_cases ht : t = j; · subst ht; simp
                       · simp [Function.update_of_ne ht]
        simp_rw [hup]; simpa [MultilinearMap.mkPiRing_apply] using
          (MultilinearMap.mkPiRing K (Fin a) (1 : K)).map_update_smul (fun i ↦ v i (α i)) j c (x (α j)) }
  let Φ : (⋀[K]^a (I → K)) →ₗ[K] ((Fin a → I) → K) := exteriorPower.alternatingMapLinearEquiv mult.alternatization
  have hΦ_ι : ∀ (v : Fin a → (I → K)) (α : Fin a → I),
      Φ (exteriorPower.ιMulti K a v) α = ∑ σ : Equiv.Perm (Fin a), (Equiv.Perm.sign σ : K) * ∏ j : Fin a, v (σ j) (α j) := fun _ _ ↦ by
    dsimp only [Φ]; rw [exteriorPower.alternatingMapLinearEquiv_apply_ιMulti, MultilinearMap.alternatization_apply, Finset.sum_apply]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [Pi.smul_apply, Units.smul_def, zsmul_eq_mul, MultilinearMap.domDomCongr_apply]; rfl
  let Ψ : ((Fin a → I) → K) →ₗ[K] (⋀[K]^a (I → K)) := (Pi.basisFun K (Fin a → I)).constr K fun α ↦
    (Nat.factorial a : K)⁻¹ • exteriorPower.ιMulti K a (fun j ↦ Pi.single (α j) (1 : K))
  have hΨ_apply : ∀ w : (Fin a → I) → K, Ψ w = (Nat.factorial a : K)⁻¹ • ∑ α : Fin a → I,
      w α • exteriorPower.ιMulti K a (fun j ↦ Pi.single (α j) (1 : K)) := fun w ↦ by
    conv_lhs => rw [pi_eq_sum_single w, map_sum]
    rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by simp only [map_smul, Ψ, ← Pi.basisFun_apply, Basis.constr_basis]; rw [smul_comm]
  have hι_expand : ∀ v : Fin a → (I → K), ∑ α : Fin a → I, (∏ j : Fin a, v j (α j)) •
      exteriorPower.ιMulti K a (fun j ↦ Pi.single (α j) (1 : K)) = exteriorPower.ιMulti K a v := fun v ↦ by
    have hsum := (exteriorPower.ιMulti K a (M := I → K)).toMultilinearMap.map_sum_finset
      (fun (j : Fin a) (x : I) ↦ v j x • Pi.single (M := fun _ : I ↦ K) x (1 : K)) (fun _ : Fin a ↦ Finset.univ)
    simp only [Fintype.piFinset_univ] at hsum
    conv_rhs => rw [show v = fun j ↦ ∑ x : I, v j x • Pi.single x (1 : K) from funext fun j ↦ pi_eq_sum_single (v j)]
    change _ = (exteriorPower.ιMulti K a (M := I → K)).toMultilinearMap _; rw [hsum]
    exact Finset.sum_congr rfl fun α _ ↦ ((exteriorPower.ιMulti K a (M := I → K)).toMultilinearMap.map_smul_univ
      (fun j ↦ v j (α j)) (fun j ↦ Pi.single (M := fun _ : I ↦ K) (α j) (1 : K))).symm
  have hΨΦ : ∀ x, Ψ (Φ x) = x := LinearMap.congr_fun <| by
    apply exteriorPower.linearMap_ext; apply AlternatingMap.ext; intro v
    change Ψ (Φ (exteriorPower.ιMulti K a v)) = exteriorPower.ιMulti K a v
    rw [hΨ_apply]; simp_rw [hΦ_ι, Finset.sum_smul]; rw [Finset.sum_comm]
    have hterm : ∀ σ : Equiv.Perm (Fin a), (∑ α : Fin a → I, ((Equiv.Perm.sign σ : K) * ∏ j : Fin a, v (σ j) (α j)) •
        exteriorPower.ιMulti K a (fun j ↦ Pi.single (α j) (1 : K))) = exteriorPower.ιMulti K a v := fun σ ↦ by
      rw [show _ = (Equiv.Perm.sign σ : K) • ∑ α : Fin a → I, (∏ j : Fin a, (v ∘ σ) j (α j)) •
          exteriorPower.ιMulti K a (fun j ↦ Pi.single (M := fun _ : I ↦ K) (α j) (1 : K)) by
        rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by rw [mul_smul]; rfl,
        hι_expand (v ∘ σ), (exteriorPower.ιMulti K a).map_perm, Units.smul_def, ← Int.cast_smul_eq_zsmul K, smul_smul,
        show ((Equiv.Perm.sign σ : ℤ) : K) * ((Equiv.Perm.sign σ : ℤ) : K) = 1 by
          rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h], one_smul]
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
      ← Nat.cast_smul_eq_nsmul K, smul_smul, inv_mul_cancel₀ ha, one_smul]
  have hΦΨ : ∀ w, Φ (Ψ w) = altProj a w := LinearMap.congr_fun <| by
    apply (Pi.basisFun K (Fin a → I)).ext; intro α; funext β
    rw [LinearMap.comp_apply]; dsimp only [Ψ]; rw [Basis.constr_basis, map_smul, Pi.smul_apply, smul_eq_mul, hΦ_ι]
    simp only [altProj, LinearMap.smul_apply, LinearMap.coe_sum, Finset.sum_apply, permAct,
      LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, smul_eq_mul, Pi.basisFun_apply]
    congr 1; rw [← Equiv.sum_comp (Equiv.inv (Equiv.Perm (Fin a)))]; refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [show (Equiv.Perm.sign (Equiv.inv (Equiv.Perm (Fin a)) σ) : K) = (Equiv.Perm.sign σ : K) by
      change (Equiv.Perm.sign σ⁻¹ : K) = _; rw [map_inv, Int.units_inv_eq_self]]
    congr 1; simp only [Equiv.inv_apply]
    by_cases hEq : β ∘ σ = α
    · rw [Finset.prod_eq_one (fun j _ ↦ by rw [show α (σ⁻¹ j) = β j by rw [← hEq]; simp, Pi.single_eq_same]), hEq, Pi.single_eq_same]
    · have ⟨j, hj⟩ : ∃ j : Fin a, α (σ⁻¹ j) ≠ β j := by by_contra hall; push Not at hall; apply hEq; funext j; simpa using (hall (σ j)).symm
      rw [Finset.prod_eq_zero (Finset.mem_univ j) (Pi.single_eq_of_ne hj.symm _), Pi.single_eq_of_ne (M := fun _ : Fin a → I ↦ K) hEq 1]
  have hΦ_map : ∀ (f : Module.End K (I → K)) (x : ⋀[K]^a (I → K)), Φ (extMap a f x) = tensorPowOp a f (Φ x) :=
    fun f ↦ LinearMap.congr_fun <| by
      apply exteriorPower.linearMap_ext; apply AlternatingMap.ext; intro v; funext α
      change Φ (extMap a f (exteriorPower.ιMulti K a v)) α = tensorPowOp a f (Φ (exteriorPower.ιMulti K a v)) α
      rw [extMap, exteriorPower.map_apply_ιMulti, hΦ_ι]
      dsimp only [tensorPowOp, LinearMap.coe_mk, AddHom.coe_mk]; simp_rw [hΦ_ι, Finset.mul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      rw [show (∑ β : Fin a → I, (∏ j : Fin a, f (Pi.single (β j) 1) (α j)) * ((Equiv.Perm.sign σ : K) * ∏ j : Fin a, v (σ j) (β j))) =
            (Equiv.Perm.sign σ : K) * ∑ β : Fin a → I, ∏ j : Fin a, (v (σ j) (β j) * f (Pi.single (β j) 1) (α j)) by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by rw [Finset.prod_mul_distrib]; ring]
      congr 1
      calc (∏ j : Fin a, (f ∘ v) (σ j) (α j))
          = ∏ j : Fin a, ∑ x : I, v (σ j) x * f (Pi.single x (1 : K)) (α j) :=
            Finset.prod_congr rfl fun j _ ↦ by conv_lhs => rw [Function.comp_apply, pi_eq_sum_single (v (σ j)), map_sum]; simp [Finset.sum_apply]
        _ = ∑ β : Fin a → I, ∏ j : Fin a, v (σ j) (β j) * f (Pi.single (β j) (1 : K)) (α j) := Fintype.prod_sum _
  refine ⟨{ toFun := fun x ↦ ⟨Φ x, ⟨Φ x, by rw [← hΦΨ, hΨΦ]⟩⟩, invFun := fun y ↦ Ψ y.1
            map_add' := fun _ _ ↦ Subtype.ext (map_add Φ _ _), map_smul' := fun _ _ ↦ Subtype.ext (map_smul Φ _ _)
            left_inv := hΨΦ
            right_inv := fun ⟨y, ⟨w, hw⟩⟩ ↦ Subtype.ext (by change Φ (Ψ y) = y; rw [hΦΨ, ← hw]; exact LinearMap.congr_fun (altProj_idem ha) w) },
    fun f x ↦ Subtype.ext (hΦ_map f x)⟩

lemma tensorPowOp_prodFunOp_split_forall (a : ℕ) {I₁ I₂ : Type*}
    [Fintype I₁] [DecidableEq I₁] [Fintype I₂] [DecidableEq I₂] :
    ∃ e : ((Fin a → I₁ × I₂) → K) ≃ₗ[K] (((Fin a → I₁) → K) ⊗[K] ((Fin a → I₂) → K)),
      (∀ (f : Module.End K (I₁ → K)) (g : Module.End K (I₂ → K)) w,
        e (tensorPowOp a (prodFunOp f g) w) = TensorProduct.map (tensorPowOp a f) (tensorPowOp a g) (e w)) ∧
      (∀ σ : Equiv.Perm (Fin a), ∀ w, e (permAct σ w) = TensorProduct.map (permAct σ) (permAct σ) (e w)) := by
  let eArr : (Fin a → I₁ × I₂) ≃ (Fin a → I₁) × (Fin a → I₂) :=
    { toFun := fun α ↦ (fun j ↦ (α j).1, fun j ↦ (α j).2), invFun := fun p' j ↦ (p'.1 j, p'.2 j)
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  let eArrLin : ((Fin a → I₁ × I₂) → K) ≃ₗ[K] (((Fin a → I₁) × (Fin a → I₂)) → K) :=
    { toFun := fun v p' ↦ v (eArr.symm p'), invFun := fun w α ↦ w (eArr α), map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
      left_inv := fun v ↦ funext fun α ↦ congrArg v (eArr.left_inv α), right_inv := fun w ↦ funext fun p' ↦ congrArg w (eArr.right_inv p') }
  refine ⟨eArrLin.trans (prodFunEquivTensor K (Fin a → I₁) (Fin a → I₂)), fun f g _ ↦ ?_, fun σ _ ↦ ?_⟩
  · simp only [LinearEquiv.trans_apply, ← prodFunEquivTensor_map]; congr 1; funext ⟨α₁, α₂⟩
    simp only [eArrLin, LinearEquiv.coe_mk, tensorPowOp, prodFunOp, LinearMap.coe_mk, AddHom.coe_mk]
    rw [← Equiv.sum_comp eArr.symm, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun β₁ _ ↦ Finset.sum_congr rfl fun β₂ _ ↦ ?_
    have hprod : (∏ j : Fin a, prodFunOp f g (Pi.single (β₁ j, β₂ j) 1) (α₁ j, α₂ j)) =
        (∏ j : Fin a, f (Pi.single (β₁ j) 1) (α₁ j)) * (∏ j : Fin a, g (Pi.single (β₂ j) 1) (α₂ j)) := by
      rw [← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl fun j _ ↦ ?_
      dsimp only [prodFunOp, LinearMap.coe_mk, AddHom.coe_mk]
      rw [Finset.sum_eq_single (β₁ j) (fun _ _ hx ↦ Finset.sum_eq_zero fun _ _ ↦ by
            rw [Pi.single_eq_of_ne (M := fun _ : I₁ × I₂ ↦ K) (fun h ↦ hx (Prod.mk.inj h).1) 1, mul_zero]) (fun h ↦ absurd (Finset.mem_univ _) h),
        Finset.sum_eq_single (β₂ j) (fun _ _ hy ↦ by rw [Pi.single_eq_of_ne (M := fun _ : I₁ × I₂ ↦ K) (fun h ↦ hy (Prod.mk.inj h).2) 1, mul_zero])
          (fun h ↦ absurd (Finset.mem_univ _) h)]; simp
    have hs : ∀ {J : Type*} [Fintype J] [DecidableEq J] (h : Module.End K (J → K)) (α β : Fin a → J),
        (∑ γ : Fin a → J, (∏ j : Fin a, h (Pi.single (γ j) 1) (α j)) * Pi.single (M := fun _ : Fin a → J ↦ K) β (1 : K) γ) =
          ∏ j : Fin a, h (Pi.single (β j) 1) (α j) := fun h α β ↦ by
      rw [Finset.sum_eq_single β (fun _ _ hne ↦ by simp [Pi.single_eq_of_ne (M := fun _ ↦ K) hne]) (fun h ↦ absurd (Finset.mem_univ _) h)]; simp
    rw [hs f α₁ β₁, hs g α₂ β₂, ← hprod]; rfl
  · simp only [LinearEquiv.trans_apply, ← prodFunEquivTensor_map]; congr 1; funext ⟨α₁, α₂⟩
    simp only [eArrLin, LinearEquiv.coe_mk, prodFunOp, permAct, LinearMap.coe_mk, AddHom.coe_mk]; symm
    rw [Finset.sum_eq_single (α₁ ∘ σ) (fun _ _ hne ↦ Finset.sum_eq_zero fun _ _ ↦ by
          rw [Pi.single_eq_of_ne (M := fun _ : Fin a → I₁ ↦ K) (Ne.symm hne) 1, zero_mul, zero_mul]) (fun h ↦ absurd (Finset.mem_univ _) h),
      Finset.sum_eq_single (α₂ ∘ σ) (fun _ _ hne ↦ by
        rw [Pi.single_eq_of_ne (M := fun _ : Fin a → I₂ ↦ K) (Ne.symm hne) 1, mul_zero, zero_mul]) (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp only [Pi.single_eq_same, one_mul]; rfl

private lemma blockCount_tensorPowOp_jordanBlock_sub_one (p : ℕ) [Fact p.Prime] [CharP K p] (a c : ℕ) (hc : ¬ p ∣ c) :
    blockCount (tensorPowOp a (jordanBlock K (p - 1))) c =
      if Even a then (if c = 1 then 1 else 0) else (if c = p - 1 then 1 else 0) := by
  have hp : p.Prime := Fact.out
  induction a generalizing c with
  | zero =>
    rw [tensorPowOp_zero_eq_one, blockCount_one, show finrank K ((Fin 0 → Fin (p - 1)) → K) = 1 by
      rw [Module.finrank_fintype_fun_eq_card, Fintype.card_pi]; simp]; simp
  | succ a ih =>
    obtain ⟨e, he⟩ := tensorPowOp_succ_conj a (jordanBlock K (p - 1))
    rw [blockCount_conj _ _ e he c]
    by_cases hea : Even a
    · simp only [show ¬ Even (a + 1) by rw [Nat.even_add_one]; exact not_not.mpr hea, ↓reduceIte]
      rw [sameModIp_tensor_right p (isUnipotent_jordanBlock K (p - 1)) (isUnipotent_tensorPowOp a (isUnipotent_jordanBlock K (p - 1)))
          (isUnipotent_jordanBlock K 1) (fun d hd ↦ by rw [ih d hd, blockCount_jordanBlock K one_pos d]; simp [hea]) c hc,
        blockCount_tensor_jordanBlock_one_right, blockCount_jordanBlock K (by have := hp.two_le; omega) c]
    · simp only [show Even (a + 1) by rw [Nat.even_add_one]; exact hea, ↓reduceIte]
      rw [sameModIp_tensor_right p (isUnipotent_jordanBlock K (p - 1)) (isUnipotent_tensorPowOp a (isUnipotent_jordanBlock K (p - 1)))
          (isUnipotent_jordanBlock K (p - 1)) (fun d hd ↦ by rw [ih d hd, blockCount_jordanBlock K (by have := hp.two_le; omega) d]; simp [hea]) c hc,
        blockCount_tensor_jordanBlock_sub_one_prime p c]; simp [show c ≠ p from fun h ↦ hc (h ▸ dvd_refl p)]

theorem solve_prop64 (p : ℕ) [Fact p.Prime] [CharP K p] (hp_odd : Odd p) {d a : ℕ} (hd : 1 ≤ d) (ha : a < p) :
    HasParity p (extMap a (jordanBlock K d)) ((a * (d - 1) + 1 : ℕ) : ZMod 2) := by
  have hp : p.Prime := Fact.out
  have hp3 : 3 ≤ p := by obtain ⟨t, ht⟩ := hp_odd; have := hp.two_le; omega
  have hp2 : p ≠ 2 := by omega
  have hfac_ne : (Nat.factorial a : K) ≠ 0 := natCast_factorial_ne_zero p ha
  have hpow1 : ∀ {I : Type*} [Fintype I] [DecidableEq I] {f : Module.End K (I → K)},
      IsUnipotent f → HasParity p f 1 → HasParity p (tensorPowOp a f) 1 := fun hf hpf ↦ by
    simpa [zmod2_add_self] using hasParity_tensorPowOp p hp_odd a hf hpf
  by_cases ha0 : a = 0
  · subst ha0; intro c _ hne; rw [blockCount_extMap_zero] at hne
    have : c = 1 := by by_contra h; simp [h] at hne
    rw [this]; simp
  · by_cases hpdvd : p ∣ d
    · obtain ⟨e, rfl⟩ := hpdvd
      exact hasParity_of_inIp (extMap_jordanBlock_mul_prime_inIp p (by nlinarith) (Nat.not_dvd_of_pos_of_lt (by omega) ha)) _
    · rcases Nat.even_or_odd d with hd_even | hd_odd
      · rw [zmod2_mul_even_sub_one_add_one hd_even hd]
        let J := jordanBlock K (p - 1); let IY := Fin (p - 1) × Fin d; let Y := prodFunOp J (jordanBlock K d)
        let IZ := Fin (p - 1) × IY; let Z := prodFunOp J Y
        refine hasParity_of_le_nonDvd (fun c _ ↦ solve_prop64_retract_Z p c) ?_
        obtain ⟨eZ, heZ⟩ := extMap_equiv_range_altProj_forall (K := K) (I := IZ) hfac_ne
        apply hasParity_of_sameModIp (fun c _ ↦ (blockCount_conj _ _ eZ (heZ Z) c).symm)
        obtain ⟨eSplit, heSplit_Z, heSplit_perm⟩ := tensorPowOp_prodFunOp_split_forall (K := K) a (I₁ := Fin (p - 1)) (I₂ := IY)
        let PJ := altProj (K := K) (I := Fin (p - 1)) a; let Q := LinearMap.rTensor ((Fin a → IY) → K) PJ
        let fAll := TensorProduct.map (tensorPowOp a J) (tensorPowOp a Y)
        let PZ_ten : Module.End K (((Fin a → Fin (p - 1)) → K) ⊗[K] ((Fin a → IY) → K)) :=
          (Nat.factorial a : K)⁻¹ • ∑ σ : Equiv.Perm (Fin a), (Equiv.Perm.sign σ : K) • TensorProduct.map (permAct σ) (permAct σ)
        have heSplit_alt : ∀ w, eSplit (altProj a w) = PZ_ten (eSplit w) := fun _ ↦ by
          simp only [altProj, PZ_ten, map_smul, map_sum, LinearMap.smul_apply, LinearMap.coe_sum, Finset.sum_apply, heSplit_perm]
        have hQ_idem : Q * Q = Q := TensorProduct.ext' fun _ _ ↦ by
          simp only [Module.End.mul_apply, Q, LinearMap.rTensor_tmul]; rw [← Module.End.mul_apply, altProj_idem hfac_ne]
        have hPZ_idem : PZ_ten * PZ_ten = PZ_ten := LinearMap.ext fun t ↦ by
          simpa only [Module.End.mul_apply, heSplit_alt, eSplit.apply_symm_apply] using
            congrArg eSplit (LinearMap.congr_fun (altProj_idem (I := IZ) hfac_ne) (eSplit.symm t))
        have hQ_f : Commute Q fAll := TensorProduct.ext' fun x _ ↦ by
          simp only [Module.End.mul_apply, Q, fAll, LinearMap.rTensor_tmul, TensorProduct.map_tmul]; congr 1; exact commute_apply (altProj_comm_tensorPowOp a J) x
        have hPZ_f : Commute PZ_ten fAll := LinearMap.ext fun t ↦ by
          simpa only [Module.End.mul_apply, heSplit_alt, heSplit_Z J Y, eSplit.apply_symm_apply] using
            congrArg eSplit (commute_apply (altProj_comm_tensorPowOp a Z) (eSplit.symm t))
        have hQ_PZ : Commute Q PZ_ten := TensorProduct.ext' fun x _ ↦ by
          simp only [Module.End.mul_apply, Q, PZ_ten, LinearMap.smul_apply, LinearMap.coe_sum, Finset.sum_apply,
            TensorProduct.map_tmul, map_smul, map_sum, LinearMap.rTensor_tmul]
          congr 1; refine Finset.sum_congr rfl fun σ _ ↦ ?_; congr 2
          rw [LinearMap.congr_fun (altProj_comp_permAct (K := K) (I := Fin (p - 1)) σ) x]
          exact (LinearMap.congr_fun (permAct_comp_altProj (K := K) (I := Fin (p - 1)) σ) x).symm
        apply hasParity_of_sameModIp (fun c _ ↦
          (blockCount_restrict_range_conj eSplit (altProj_comm_tensorPowOp a Z) hPZ_f heSplit_alt (heSplit_Z J Y) c).symm)
        intro c hc hne
        have hbound := blockCount_range_le_ker_add_range hQ_idem hPZ_idem hQ_f hPZ_f hQ_PZ c
        obtain ⟨hkerQ_eq, hrngQ_eq⟩ := blockCount_rTensor_idempotent_ker_range (tensorPowOp a Y)
          (altProj_idem (I := Fin (p - 1)) hfac_ne) (altProj_comm_tensorPowOp a J) c
        obtain ⟨eJ, heJ⟩ := extMap_equiv_range_altProj_forall (K := K) (I := Fin (p - 1)) hfac_ne
        have hker_inIp : InIp p (LinearMap.restrict (tensorPowOp a J) (fun x hx ↦ by
            rw [LinearMap.mem_ker] at hx ⊢; rw [commute_apply (altProj_comm_tensorPowOp a J) x, hx, map_zero])) := fun t ht ↦ by
          have hsp := blockCount_idempotent_split (altProj_idem (I := Fin (p - 1)) hfac_ne) (altProj_comm_tensorPowOp a J) t
          rw [← blockCount_conj _ _ eJ (heJ J) t, blockCount_tensorPowOp_jordanBlock_sub_one p a t ht,
            blockCount_extMap_jordanBlock_sub_one_lt_prime p ha t ht] at hsp; omega
        have hY_unip : IsUnipotent Y := prodFunOp_isUnipotent (isUnipotent_jordanBlock K (p - 1)) (isUnipotent_jordanBlock K d)
        have hker_zero : blockCount (LinearMap.restrict fAll (fun x hx ↦ by
            rw [LinearMap.mem_ker] at hx ⊢; rw [commute_apply hQ_f x, hx, map_zero])) c = 0 := by
          rw [hkerQ_eq]; exact inIp_tensor_left p (isUnipotent_restrict (isUnipotent_tensorPowOp a (isUnipotent_jordanBlock K (p - 1))) _)
            (isUnipotent_tensorPowOp a hY_unip) hker_inIp c hc
        have hrng_ne : blockCount (TensorProduct.map (LinearMap.restrict (tensorPowOp a J) (fun _ hx ↦ by
            obtain ⟨y, rfl⟩ := hx; exact ⟨tensorPowOp a J y, commute_apply (altProj_comm_tensorPowOp a J) y⟩)) (tensorPowOp a Y)) c ≠ 0 := by
          rw [hker_zero, zero_add, hrngQ_eq] at hbound; omega
        have hpar_rngJ : HasParity p (LinearMap.restrict (tensorPowOp a J) (fun _ hx ↦ by
            obtain ⟨y, rfl⟩ := hx; exact ⟨tensorPowOp a J y, commute_apply (altProj_comm_tensorPowOp a J) y⟩)) ((a + 1 : ℕ) : ZMod 2) := fun t ht htn ↦ by
          rw [← blockCount_conj _ _ eJ (heJ J) t, blockCount_extMap_jordanBlock_sub_one_lt_prime p ha t ht] at htn
          by_cases hea : Even a
          · simp only [hea, ↓reduceIte] at htn; have : t = 1 := by by_contra h; simp [h] at htn
            rw [this, zmod2_cast_odd hea.add_one]; simp
          · simp only [hea, ↓reduceIte] at htn; have : t = p - 1 := by by_contra h; simp [h] at htn
            obtain ⟨s, hs⟩ := hp_odd; rw [this, zmod2_cast_even (Nat.not_even_iff_odd.mp hea).add_one, zmod2_cast_even ⟨s, by omega⟩]
        have hY_par : HasParity p Y 1 := by
          obtain ⟨s, hs⟩ := hp_odd
          have hten := hasParity_tensor_unconditional p hp2 (isUnipotent_jordanBlock K (p - 1)) (isUnipotent_jordanBlock K d)
            (by simpa [zmod2_cast_even (⟨s, by omega⟩ : Even (p - 1))] using hasParity_jordanBlock (K := K) p (by omega : 1 ≤ p - 1))
            (by simpa [zmod2_cast_even hd_even] using hasParity_jordanBlock (K := K) p hd)
          exact hasParity_of_sameModIp (fun t _ ↦ (blockCount_conj _ _ (prodFunEquivTensor K (Fin (p - 1)) (Fin d))
            (prodFunEquivTensor_map J (jordanBlock K d)) t).symm) (by simpa using hten)
        have hten_final := hasParity_tensor_unconditional p hp2
          (isUnipotent_restrict (isUnipotent_tensorPowOp a (isUnipotent_jordanBlock K (p - 1))) _)
          (isUnipotent_tensorPowOp a hY_unip) hpar_rngJ (hpow1 hY_unip hY_par)
        rw [show ((a + 1 : ℕ) : ZMod 2) + 1 + 1 = ((a + 1 : ℕ) : ZMod 2) by ring_nf; rw [zmod2_two_eq_zero]; ring] at hten_final
        exact hten_final c hc hrng_ne
      · obtain ⟨t, ht⟩ := hd_odd
        rw [show ((a * (d - 1) + 1 : ℕ) : ZMod 2) = 1 by rw [show d - 1 = 2 * t by omega]; push_cast; rw [zmod2_two_eq_zero]; ring]
        obtain ⟨eD, heD⟩ := extMap_equiv_range_altProj_forall (K := K) (I := Fin d) hfac_ne
        refine hasParity_of_le_nonDvd (fun c _ ↦ by
          rw [blockCount_conj _ _ eD (heD (jordanBlock K d)) c,
            blockCount_idempotent_split (altProj_idem (I := Fin d) hfac_ne) (altProj_comm_tensorPowOp a (jordanBlock K d)) c]; omega)
          (hpow1 (isUnipotent_jordanBlock K d) (by simpa [zmod2_cast_odd ⟨t, ht⟩] using hasParity_jordanBlock (K := K) p hd))

theorem solve_cor65 (p : ℕ) [Fact p.Prime] [CharP K p] (hp_odd : Odd p)
    {d a : ℕ} (hd : 1 ≤ d) (had : a ≤ d) (hcompl : d - a < p) :
    HasParity p (extMap a (jordanBlock K d)) ((a * (d - 1) + 1 : ℕ) : ZMod 2) := by
  have hpar_eq : (((d - a) * (d - 1) + 1 : ℕ) : ZMod 2) = ((a * (d - 1) + 1 : ℕ) : ZMod 2) := by
    rcases Nat.even_or_odd d with hd_ev | ⟨t, ht⟩
    · rw [zmod2_mul_even_sub_one_add_one hd_ev hd, zmod2_mul_even_sub_one_add_one hd_ev hd,
        ← ZMod.natCast_mod (d - a + 1) 2, ← ZMod.natCast_mod (a + 1) 2]
      obtain ⟨s, hs⟩ := hd_ev; congr 1; omega
    · rw [show d - 1 = 2 * t by omega]; push_cast; rw [zmod2_two_eq_zero]; ring
  rw [← hpar_eq]
  exact hasParity_of_sameModIp (fun c _ ↦ (blockCount_extMap_compl (isUnipotent_jordanBlock K d)
    (by rw [finrank_fin_fun]; exact Nat.add_sub_of_le had) c).symm) (solve_prop64 (K := K) p hp_odd hd hcompl)

theorem theorem3_prime_pow_mul (p : ℕ) [Fact p.Prime] [CharP K p] (hp_odd : Odd p)
    {e : ℕ} (he1 : 1 ≤ e) (hep : e < p) (k r : ℕ) :
    HasParity p (extMap r (jordanBlock K (p ^ k * e))) ((r * (p ^ k * e - 1) + 1 : ℕ) : ZMod 2) :=
  theorem6_mul_prime_pow p hp_odd he1 k (fun b ↦
    if hbe : b ≤ e then solve_prop64 p hp_odd he1 (by omega)
    else hasParity_of_inIp (fun c _ ↦ blockCount_extMap_of_finrank_lt (jordanBlock K e) (by rw [finrank_fin_fun]; omega) c) _) r

theorem adams_extend_propE7_3 (p : ℕ) [Fact p.Prime] [CharP K p] (hp_odd : Odd p) (k r : ℕ) :
    HasParity p (extMap r (jordanBlock K (p ^ k))) ((r * (p ^ k - 1) + 1 : ℕ) : ZMod 2) :=
  (by rintro _ rfl; exact theorem3_prime_pow_mul (K := K) p hp_odd le_rfl (Fact.out : p.Prime).one_lt k r :
    ∀ n, n = p ^ k * 1 → HasParity p (extMap r (jordanBlock K n)) ((r * (n - 1) + 1 : ℕ) : ZMod 2)) (p ^ k) (mul_one _).symm

theorem adams_extend_r2_rem2 (p : ℕ) [Fact p.Prime] [CharP K p] (hp_odd : Odd p) :
    (∀ e, 1 ≤ e → e < p → HasParity p (tenOp K p (jordanBlock K e)) (e : ZMod 2)) ∧
    SameModIp p (extMap p (jordanBlock K (2 * p))) (jordanBlock K (p ^ 2 - p + 2)) := by
  refine ⟨fun e he1 _ ↦ theorem6_conjectureC_jordanBlock p hp_odd e he1, fun c hc ↦ ?_⟩
  have h1 := extMap_jordanBlock_mul_prime_sameModIp (K := K) p hp_odd (e := 2) (by omega) 1
  rw [mul_one, mul_comm p 2] at h1
  rw [h1 c hc, tenOp_congr_sameModIp p (isUnipotent_extMapBasisOp 1 (isUnipotent_jordanBlock K 2)) (isUnipotent_jordanBlock K 2)
    (fun _ _ ↦ by rw [blockCount_extMapBasisOp, blockCount_extMap_one]) c hc]
  exact tenOp_jordanBlock_two_sameModIp p hp_odd c hc

theorem proposition4_reduction (p : ℕ) [Fact p.Prime] [CharP K p] (hp_odd : Odd p) :
    ((∀ d, Even d → 2 ≤ d → ∀ r, HasParity p (extMap r (jordanBlock K d)) ((r + 1 : ℕ) : ZMod 2)) ↔
      ((∀ d, Even d → ¬ p ∣ d → ∀ r, HasParity p (extMap r (jordanBlock K d)) ((r + 1 : ℕ) : ZMod 2)) ∧
        (∀ i, 1 ≤ i → HasParity p (tenOp K p (jordanBlock K (p ^ i + 1))) 0))) ∧
    (∀ i, 1 ≤ i → (HasParity p (tenOp K p (jordanBlock K (p ^ i + 1))) 0 ↔
      HasParity p (extMap p (jordanBlock K (p * (p ^ i + 1)))) 0)) ∧
    ((∀ d, Even d → 2 ≤ d → ∀ r, HasParity p (extMap r (jordanBlock K d)) ((r + 1 : ℕ) : ZMod 2)) ↔
      (∀ d, Even d → ¬ p ∣ d → ∀ r, HasParity p (extMap r (jordanBlock K d)) ((r + 1 : ℕ) : ZMod 2))) := by
  have hp : p.Prime := Fact.out
  have hcond2 : ∀ i, 1 ≤ i → HasParity p (tenOp K p (jordanBlock K (p ^ i + 1))) 0 := fun i _ ↦ by
    rw [← zmod2_cast_even (hp_odd.pow (n := i)).add_one]; exact theorem6_conjectureC_jordanBlock p hp_odd (p ^ i + 1) (by omega)
  have hequiv_lp : ∀ i, 1 ≤ i → (HasParity p (tenOp K p (jordanBlock K (p ^ i + 1))) 0 ↔
      HasParity p (extMap p (jordanBlock K (p * (p ^ i + 1)))) 0) := fun i _ ↦ by
    have h1 := extMap_jordanBlock_mul_prime_sameModIp (K := K) p hp_odd (e := p ^ i + 1) (by omega) 1; rw [mul_one] at h1
    have hsame : SameModIp p (extMap p (jordanBlock K (p * (p ^ i + 1)))) (tenOp K p (jordanBlock K (p ^ i + 1))) := fun c hc ↦ by
      rw [h1 c hc, tenOp_congr_sameModIp p (isUnipotent_extMapBasisOp 1 (isUnipotent_jordanBlock K (p ^ i + 1)))
        (isUnipotent_jordanBlock K (p ^ i + 1)) (fun _ _ ↦ by rw [blockCount_extMapBasisOp, blockCount_extMap_one]) c hc]
    exact ⟨hasParity_of_sameModIp (fun c hc ↦ (hsame c hc).symm), hasParity_of_sameModIp hsame⟩
  have hmain : (∀ d, Even d → 2 ≤ d → ∀ r, HasParity p (extMap r (jordanBlock K d)) ((r + 1 : ℕ) : ZMod 2)) ↔
      (∀ d, Even d → ¬ p ∣ d → ∀ r, HasParity p (extMap r (jordanBlock K d)) ((r + 1 : ℕ) : ZMod 2)) :=
    ⟨fun hall d hde hndvd r ↦ hall d hde (by obtain ⟨t, ht⟩ := hde; by_contra hlt; exact hndvd ((show d = 0 by omega) ▸ dvd_zero p)) r,
     fun hprime d ↦ by
      induction d using Nat.strong_induction_on with
      | h d ih =>
        intro hde hd2 r
        by_cases hpd : p ∣ d
        · obtain ⟨e, rfl⟩ := hpd
          have he_even : Even e := (Nat.even_or_odd e).resolve_right fun ho ↦ Nat.not_odd_iff_even.mpr hde (hp_odd.mul ho)
          have he2 : 2 ≤ e := by obtain ⟨t, ht⟩ := he_even; have : e ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at hd2; omega
                                 omega
          have hres := solve_prop74 p hp_odd (by omega : 1 ≤ e) (fun b ↦ by
            rw [zmod2_mul_even_sub_one_add_one he_even (by omega)]; exact ih e (by have := hp.two_le; nlinarith) he_even he2 b) r
          rwa [zmod2_mul_even_sub_one_add_one hde (by omega)] at hres
        · exact hprime d hde hpd r⟩
  exact ⟨⟨fun hall ↦ ⟨hmain.mp hall, hcond2⟩, fun ⟨hprime, _⟩ ↦ hmain.mpr hprime⟩, hequiv_lp, hmain⟩

theorem hasParity_extMap_piMap_of_blocks (p : ℕ) [Fact p.Prime] [CharP K p] (hp_odd : Odd p)
    {k : ℕ} (d : Fin k → ℕ)
    (hP : ∀ i r, HasParity p (extMap r (jordanBlock K (d i))) ((r + 1 : ℕ) : ZMod 2)) (r : ℕ) :
    HasParity p (extMap r (LinearMap.piMap fun i : Fin k ↦ jordanBlock K (d i))) ((r + 1 : ℕ) : ZMod 2) := by
  have hp2 : p ≠ 2 := by obtain ⟨t, ht⟩ := hp_odd; omega
  induction k generalizing r with
  | zero =>
    cases r with
    | zero => intro c _ hne; rw [blockCount_extMap_zero] at hne; have : c = 1 := by by_contra h; simp [h] at hne
              rw [this]
    | succ r => exact hasParity_of_inIp (fun c _ ↦ blockCount_extMap_of_finrank_lt _ (by rw [Module.finrank_pi_fintype]; simp) c) _
  | succ k ih =>
    let e : (∀ i : Fin (k + 1), Fin (d i) → K) ≃ₗ[K] ((Fin (d 0) → K) × (∀ i : Fin k, Fin (d i.succ) → K)) :=
      { toFun := fun v ↦ (v 0, fun i ↦ v i.succ), invFun := fun p' i ↦ Fin.cases p'.1 p'.2 i
        map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
        left_inv := fun _ ↦ funext fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i, right_inv := fun _ ↦ rfl }
    intro c hc hne; rw [blockCount_extMap_conj e (fun _ ↦ rfl) r c, blockCount_extMap_prodMap] at hne
    obtain ⟨j, _, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    have hten := hasParity_tensor_unconditional p hp2 (isUnipotent_extMap (isUnipotent_jordanBlock K (d 0)) j.1)
      (isUnipotent_extMap (isUnipotent_piMap fun i ↦ isUnipotent_jordanBlock K (d i.succ)) (r - j.1))
      (hP 0 j.1) (ih (fun i ↦ d i.succ) (fun i ↦ hP i.succ) (r - j.1)) c hc hj
    rw [hten]
    calc ((j.1 + 1 : ℕ) : ZMod 2) + ((r - j.1 + 1 : ℕ) : ZMod 2) + 1
        = ((j.1 + (r - j.1) : ℕ) : ZMod 2) + 2 + 1 := by push_cast; ring
      _ = ((r + 1 : ℕ) : ZMod 2) := by rw [Nat.add_sub_of_le (Nat.lt_succ_iff.mp j.2), zmod2_two_eq_zero, add_zero]; push_cast; rfl

theorem hasParity_extMap_jordanBlock_lt_two_mul (p : ℕ) [Fact p.Prime] [CharP K p] (hp_odd : Odd p)
    {d : ℕ} (hd_even : Even d) (hd_lt : d < 2 * p) (r : ℕ) :
    HasParity p (extMap r (jordanBlock K d)) ((r + 1 : ℕ) : ZMod 2) := by
  by_cases hd0 : d = 0
  · subst hd0; cases r with
    | zero => intro c _ hne; rw [blockCount_extMap_zero] at hne; have : c = 1 := by by_contra h; simp [h] at hne
              rw [this]
    | succ r => exact hasParity_of_inIp (fun c _ ↦ blockCount_extMap_of_finrank_lt _ (by simp) c) _
  · by_cases hrd : r ≤ d
    · exact hasParity_extMap_of_bCore p hp_odd (tensorParityLaw_unconditional p hp_odd)
        (isUnipotent_jordanBlock K d) (by rwa [finrank_fin_fun])
        (fun a ha _ ↦ by have h64 := solve_prop64 (K := K) p hp_odd (by omega : 1 ≤ d) ha
                         rwa [zmod2_mul_even_sub_one_add_one hd_even (by omega)] at h64)
        (fun j hj hle ↦ by rw [finrank_fin_fun] at hle
                           have : p ≤ p ^ j := by simpa using Nat.pow_le_pow_right (Fact.out : p.Prime).pos hj
                           omega)
        r (by rwa [finrank_fin_fun])
    · exact hasParity_of_inIp (fun c _ ↦ blockCount_extMap_of_finrank_lt (jordanBlock K d) (by rw [finrank_fin_fun]; omega) c) _

theorem corollary_sec3_half_spin_sep (p : ℕ) [Fact p.Prime] [CharP K p] (hp_odd : Odd p)
    {k : ℕ} (d : Fin k → ℕ) (hdim2 : 2 ≤ ∑ i : Fin k, d i)
    (hform : ∀ i, ∃ (ki ei : ℕ), Even ei ∧ d i = p ^ ki * ei ∧
      (ei < 2 * p ∨ (∃ j, ei = p ^ j - 1) ∨ (∃ j, ei = p ^ j + 1))) :
    let u : Module.End K (∀ i : Fin k, Fin (d i) → K) := LinearMap.piMap fun i ↦ jordanBlock K (d i)
    (∀ r, HasParity p (extMap r u) ((r + 1 : ℕ) : ZMod 2)) ∧
    n1 (extOdd u) = 0 ∧ 2 ≤ n1 (extEven u) ∧
    ¬ ∃ e : ExtEven K (∀ i : Fin k, Fin (d i) → K) ≃ₗ[K] ExtOdd K (∀ i : Fin k, Fin (d i) → K),
      ∀ x, e (extEven u x) = extOdd u (e x) := by
  intro u
  have hd_even : ∀ i, Even (d i) := fun i ↦ by obtain ⟨_, _, hei, hdi, _⟩ := hform i; rw [hdi]; exact hei.mul_left _
  have hblocks : ∀ i r, HasParity p (extMap r (jordanBlock K (d i))) ((r + 1 : ℕ) : ZMod 2) := fun i r ↦ by
    obtain ⟨ki, ei, hei, hdi, hcase⟩ := hform i
    by_cases hei0 : ei = 0
    · rw [hdi, hei0, mul_zero]; cases r with
      | zero => intro c _ hne; rw [blockCount_extMap_zero] at hne; have : c = 1 := by by_contra h; simp [h] at hne
                rw [this]
      | succ r => exact hasParity_of_inIp (fun c _ ↦ blockCount_extMap_of_finrank_lt _ (by simp) c) _
    · have hPar_ei : ∀ b, HasParity p (extMap b (jordanBlock K ei)) ((b + 1 : ℕ) : ZMod 2) := fun b ↦ by
        rcases hcase with hlt | ⟨j₀, rfl⟩ | ⟨j₀, rfl⟩
        · exact hasParity_extMap_jordanBlock_lt_two_mul p hp_odd hei hlt b
        · exact theorem1_sub_one p hp_odd j₀ b
        · exact theorem1_add_one p hp_odd j₀ b
      have hres := theorem6_mul_prime_pow p hp_odd (by omega : 1 ≤ ei) ki
        (fun b ↦ by rw [zmod2_mul_even_sub_one_add_one hei (by omega)]; exact hPar_ei b) r
      rw [← hdi] at hres
      have hdi1 : 1 ≤ d i := by rw [hdi]; exact Nat.mul_pos (pow_pos (Fact.out : p.Prime).pos ki) (by omega)
      rwa [zmod2_mul_even_sub_one_add_one (hd_even i) hdi1] at hres
  have hall := hasParity_extMap_piMap_of_blocks p hp_odd d hblocks
  have hu_unip : IsUnipotent u := isUnipotent_piMap fun i ↦ isUnipotent_jordanBlock K (d i)
  have hfin : finrank K (∀ i : Fin k, Fin (d i) → K) = ∑ i : Fin k, d i := by simp [Module.finrank_pi_fintype]
  have hev_tot : Even (finrank K (∀ i : Fin k, Fin (d i) → K)) := by rw [hfin]; exact Finset.even_sum _ fun i _ ↦ hd_even i
  have hn1_odd : n1 (extOdd u) = 0 := n1_extOdd_eq_zero_of_parity p u fun r hr ↦ by
    have hpar := hall r.1; rwa [zmod2_cast_even hr.add_one] at hpar
  exact ⟨hall, hn1_odd, n1_extEven_ge_two hu_unip hev_tot (by omega), half_spin_sep_of_n1_extOdd_zero hu_unip hev_tot (by omega) hn1_odd⟩

end BelowPAndTheorem3

end

end OddPJordan
