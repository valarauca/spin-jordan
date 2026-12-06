module

public import JordanCore.Exterior
import JordanCore.Basic
import JordanCore.KrullSchmidt
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Module.Torsion.Field
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Int.Cast.Lemmas
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Pi
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

set_option linter.style.header false

/-!
# Characteristic-`0` Half-Spin Separation

Formalizes Theorem 3.1 (`results/half-spin-oddp-solve.md` §3): over any field `K` of
characteristic `0`, the `sl_2` representation on `⋀^r L` forces every Jordan block of
`extMap a (jordanBlock K d)` to have parity `a * (d - 1) + 1`, and for any finite-dimensional
unipotent endomorphism `u` with all even Jordan blocks (`0 < finrank K L`), every block of
`extMap a u` has parity `a + 1`, yielding `n1 (extOdd u) = 0`, `2 ≤ n1 (extEven u)`, and
`ExtEven K L ≇ ExtOdd K L`.
-/

namespace OddPJordan

open Module JordanCore
open scoped TensorProduct

/-! ### Private Truncated Exponential & `sl_2` Machinery -/

section ExpHelpers

variable {K : Type*} [Field K]

/-- Truncated exponential operator `∑_{j < D} (j!)⁻¹ • N^j`. -/
private noncomputable def expOp {V : Type*} [AddCommGroup V] [Module K V]
    (N : Module.End K V) (D : ℕ) : Module.End K V :=
  ∑ j ∈ Finset.range D, ((j.factorial : K)⁻¹) • N ^ j

/-- Factor `∑_{j < D - 1} ((j + 1)!)⁻¹ • N^j` in `expOp N D - 1 = N * expFactor N D`. -/
private noncomputable def expFactor {V : Type*} [AddCommGroup V] [Module K V]
    (N : Module.End K V) (D : ℕ) : Module.End K V :=
  ∑ j ∈ Finset.range (D - 1), (((j + 1).factorial : K)⁻¹) • N ^ j

private lemma expOp_sub_one {V : Type*} [AddCommGroup V] [Module K V]
    (N : Module.End K V) {D : ℕ} (hD : 1 ≤ D) : expOp N D - 1 = N * expFactor N D := by
  change (∑ j ∈ Finset.range D, ((j.factorial : K)⁻¹) • N ^ j) - 1 = N * expFactor N D
  rw [show D = (D - 1) + 1 from (Nat.sub_add_cancel hD).symm, Finset.sum_range_succ']
  simp only [Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, one_smul, add_sub_cancel_right]
  rw [expFactor, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [Algebra.mul_smul_comm, ← pow_succ']

private lemma commute_expFactor {V : Type*} [AddCommGroup V] [Module K V]
    (N : Module.End K V) (D : ℕ) : Commute N (expFactor N D) :=
  Commute.sum_right _ _ _ fun j _ ↦ (Commute.pow_right (Commute.refl N) j).smul_right _

private lemma isUnipotent_expOp {V : Type*} [AddCommGroup V] [Module K V]
    {N : Module.End K V} {D : ℕ} (hD : 1 ≤ D) (hN : N ^ D = 0) : IsUnipotent (expOp N D) :=
  ⟨D, by rw [expOp_sub_one N hD, (commute_expFactor N D).mul_pow, hN, zero_mul]⟩

/-- `expOp N D` and `1 + N` have identical Jordan types whenever `N ^ D = 0` and `1 ≤ D`. -/
private lemma blockCount_expOp_eq_one_add {V : Type*} [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] {N : Module.End K V} {D : ℕ} (hD : 1 ≤ D) (hN : N ^ D = 0) (c : ℕ) :
    blockCount (expOp N D) c = blockCount (1 + N) c := by
  by_cases hD1 : D = 1
  · subst hD1; have hN0 : N = 0 := by simpa using hN
    simp [expOp, hN0]
  · let U := expFactor N D
    let Q : Module.End K V := ∑ j ∈ Finset.range (D - 2), (((j + 2).factorial : K)⁻¹) • N ^ j
    let R : Module.End K V := -(N * Q)
    have hU_eq : U = 1 - R := by
      have hUs : U =
          (∑ j ∈ Finset.range (D - 2), (((j + 2).factorial : K)⁻¹) • N ^ (j + 1)) + 1 := by
        change ∑ j ∈ Finset.range (D - 1), _ = _
        rw [show D - 1 = (D - 2) + 1 by omega, Finset.sum_range_succ']
        simp only [Nat.zero_add, Nat.factorial_one, Nat.cast_one, inv_one, pow_zero, one_smul]
      rw [hUs, show 1 - R = 1 + N * Q by simp [R], add_comm, Finset.mul_sum]; congr 1
      exact Finset.sum_congr rfl fun _ _ ↦ by rw [Algebra.mul_smul_comm, ← pow_succ']
    have hcomm_Q : Commute N Q :=
      Commute.sum_right _ _ _ fun j _ ↦ (Commute.pow_right (Commute.refl N) j).smul_right _
    have hR_nilp : R ^ D = 0 := by
      rw [show R = -(N * Q) from rfl, neg_pow, hcomm_Q.mul_pow, hN, zero_mul, mul_zero]
    let Uinv : Module.End K V := ∑ j ∈ Finset.range D, R ^ j
    have hcomm_RU : Commute Uinv (1 - R) := Commute.sum_left _ _ _ fun j _ ↦
      (Commute.one_right _).sub_right (Commute.pow_left (Commute.refl R) j)
    have hUUinv : U * Uinv = 1 := by rw [hU_eq, ← hcomm_RU, geom_sum_mul_neg, hR_nilp, sub_zero]
    have hcomm_Uinv : Commute U Uinv := by
      rw [Commute, SemiconjBy, hUUinv, hU_eq, geom_sum_mul_neg, hR_nilp, sub_zero]
    have hrank_eq : ∀ n : ℕ, rankSeq (expOp N D) n = rankSeq (1 + N) n := fun n ↦ by
      rw [rankSeq, rankSeq, add_sub_cancel_left, expOp_sub_one N hD,
        (commute_expFactor N D).mul_pow]
      have hsurj : LinearMap.range (U ^ n) = ⊤ := LinearMap.range_eq_top.mpr fun y ↦
        ⟨(Uinv ^ n) y, by
          change (U ^ n * Uinv ^ n) y = y; rw [← hcomm_Uinv.mul_pow, hUUinv, one_pow]; rfl⟩
      exact congrArg (finrank K) (LinearMap.range_comp_of_range_eq_top (N ^ n) hsurj)
    simp only [blockCount, hrank_eq]

private lemma add_pow_eq_zero_of_commute {V : Type*} [AddCommGroup V] [Module K V]
    {A B : Module.End K V} (hAB : Commute A B) {m n : ℕ} (hA : A ^ m = 0) (hB : B ^ n = 0) :
    (A + B) ^ (m + n) = 0 := by
  rw [hAB.add_pow]; refine Finset.sum_eq_zero fun k hk ↦ ?_; rw [Finset.mem_range] at hk
  by_cases hkm : m ≤ k
  · rw [show k = (k - m) + m by omega, pow_add, hA, mul_zero, zero_mul, zero_mul]
  · rw [show m + n - k = (m + n - k - n) + n by omega, pow_add, hB, mul_zero, mul_zero, zero_mul]

/-- Cauchy product `expOp A m * expOp B n = expOp (A + B) (m + n)` for commuting nilpotents. -/
private lemma expOp_mul_expOp [CharZero K] {V : Type*} [AddCommGroup V] [Module K V]
    {A B : Module.End K V} (hAB : Commute A B) {m n : ℕ} (hA : A ^ m = 0) (hB : B ^ n = 0) :
    expOp A m * expOp B n = expOp (A + B) (m + n) := by
  have hpow0 : ∀ {T : Module.End K V} {d k : ℕ}, T ^ d = 0 → d ≤ k → T ^ k = 0 := fun hT hdk ↦ by
    rw [show k = (k - d) + d by omega, pow_add, hT, mul_zero]
  simp only [expOp, Finset.sum_mul, Finset.mul_sum, Algebra.smul_mul_assoc,
    Algebra.mul_smul_comm, smul_smul]; rw [← Finset.sum_product']
  have hrhs : ∑ k ∈ Finset.range (m + n), ((k.factorial : K)⁻¹) • (A + B) ^ k =
      ∑ p ∈ (Finset.range (m + n)).sigma (fun k ↦ Finset.range (k + 1)),
        (((p.2.factorial : K)⁻¹ * ((p.1 - p.2).factorial : K)⁻¹)) •
          (A ^ p.2 * B ^ (p.1 - p.2)) := by
    rw [Finset.sum_sigma]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hAB.add_pow, Finset.smul_sum]; refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [← nsmul_eq_mul', ← Nat.cast_smul_eq_nsmul K, smul_smul]; congr 1
    have hfac := congrArg (Nat.cast (R := K)) (Nat.choose_mul_factorial_mul_factorial hik)
    push_cast at hfac
    have hne : ∀ t : ℕ, (t.factorial : K) ≠ 0 := fun t ↦
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero t)
    have hmul : (k.factorial : K) * ((i.factorial : K)⁻¹ * ((k - i).factorial : K)⁻¹) =
        (k.choose i : K) :=
      calc (k.factorial : K) * ((i.factorial : K)⁻¹ * ((k - i).factorial : K)⁻¹)
          = (k.choose i : K) * ((i.factorial : K) * (i.factorial : K)⁻¹) *
              (((k - i).factorial : K) * ((k - i).factorial : K)⁻¹) := by rw [← hfac]; ring
        _ = (k.choose i : K) := by
            rw [mul_inv_cancel₀ (hne i), mul_inv_cancel₀ (hne _), mul_one, mul_one]
    rw [← hmul, ← mul_assoc, inv_mul_cancel₀ (hne k), one_mul]
  rw [hrhs, ← Finset.sum_subset
    (Finset.filter_subset (fun p : Σ _ : ℕ, ℕ ↦ p.2 < m ∧ p.1 - p.2 < n) _)]
  · refine Finset.sum_bij (fun p _ ↦ ⟨p.1 + p.2, p.1⟩) ?_ ?_ ?_ (fun _ _ ↦ by simp)
    · rintro ⟨i, j⟩ hp; simp only [Finset.mem_product, Finset.mem_range] at hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr (by omega),
        Finset.mem_range.mpr (by omega)⟩, hp.1, by omega⟩
    · rintro ⟨i₁, j₁⟩ _ ⟨i₂, j₂⟩ _ h
      have := congrArg Sigma.fst h; exact Prod.ext (congrArg Sigma.snd h) (by omega)
    · rintro ⟨k, i⟩ hp; simp only [Finset.mem_filter, Finset.mem_sigma, Finset.mem_range] at hp
      exact ⟨(i, k - i), Finset.mem_product.mpr ⟨Finset.mem_range.mpr hp.2.1,
        Finset.mem_range.mpr hp.2.2⟩, Sigma.ext (by omega) HEq.rfl⟩
  · rintro ⟨k, i⟩ hmem hnot
    simp only [Finset.mem_filter, hmem, true_and, not_and, not_lt] at hnot
    by_cases him : i < m
    · rw [hpow0 hB (hnot him), mul_zero, smul_zero]
    · rw [hpow0 hA (Nat.le_of_not_lt him), zero_mul, smul_zero]

private lemma derivationExt_wedge {V : Type*} [AddCommGroup V] [Module K V]
    (N : Module.End K V) (a b : ℕ) (x : ⋀[K]^a V) (y : ⋀[K]^b V) :
    derivationExt (a + b) N (exteriorPower.wedge K V a b x y) =
      exteriorPower.wedge K V a b (derivationExt a N x) y +
      exteriorPower.wedge K V a b x (derivationExt b N y) := by
  have hEq : (exteriorPower.wedge K V a b).compr₂ (derivationExt (a + b) N) =
      (exteriorPower.wedge K V a b).compl₁₂ (derivationExt a N) LinearMap.id +
      (exteriorPower.wedge K V a b).compl₁₂ LinearMap.id (derivationExt b N) := by
    apply exteriorPower.linearMap_ext; apply AlternatingMap.ext; intro u
    apply exteriorPower.linearMap_ext; apply AlternatingMap.ext; intro v
    change derivationExt (a + b) N
      (exteriorPower.wedge K V a b (exteriorPower.ιMulti K a u) (exteriorPower.ιMulti K b v)) = _
    simp only [exteriorPower.wedge_ιMulti, derivationExt_ιMulti, map_sum, LinearMap.sum_apply,
      Fin.sum_univ_add]
    refine congrArg₂ (· + ·)
      (Finset.sum_congr rfl fun i _ ↦ congrArg _ <| funext fun k ↦ Fin.addCases
        (fun j ↦ if hji : j = i then (by subst hji; simp [Fin.append_left]) else by
          rw [Function.update_of_ne (fun h ↦ hji (Fin.ext (by simpa using congrArg Fin.val h))),
            Fin.append_left, Function.update_of_ne hji])
        (fun _ ↦ by rw [Function.update_of_ne
          (fun h ↦ by have := congrArg Fin.val h; simp at this; omega), Fin.append_right]) k)
      (Finset.sum_congr rfl fun i _ ↦ congrArg _ <| funext fun k ↦ Fin.addCases
        (fun _ ↦ by rw [Function.update_of_ne
          (fun h ↦ by have := congrArg Fin.val h; simp at this; omega), Fin.append_left])
        (fun j ↦ if hji : j = i then (by subst hji; simp [Fin.append_right]) else by
          rw [Function.update_of_ne (fun h ↦ hji (Fin.ext (by
            have := congrArg Fin.val h; simp at this; omega))),
            Fin.append_right, Function.update_of_ne hji]) k)
  exact LinearMap.congr_fun (LinearMap.congr_fun hEq x) y

/-- `extMap r (expOp N D) = expOp (derivationExt r N) (r * D + 1)` and nilpotency. -/
private lemma extMap_expOp_and_nilp [CharZero K] {V : Type*} [AddCommGroup V] [Module K V]
    (r D : ℕ) {N : Module.End K V} (hN : N ^ D = 0) :
    extMap r (expOp N D) = expOp (derivationExt r N) (r * D + 1) ∧
    derivationExt r N ^ (r * D + 1) = 0 := by
  have hder1 : derivationExt 1 N = extMap 1 N := by
    apply exteriorPower.linearMap_ext; apply AlternatingMap.ext; intro v
    simp only [LinearMap.compAlternatingMap_apply, derivationExt_ιMulti, Fin.sum_univ_one,
      extMap, exteriorPower.map_apply_ιMulti]; congr 1; funext i; fin_cases i; simp
  have hext1 : ∀ (f : Module.End K V) (x : ⋀[K]^1 V),
      exteriorPower.oneEquiv K V (extMap 1 f x) = f (exteriorPower.oneEquiv K V x) :=
    fun f x ↦ LinearMap.congr_fun (exteriorPower.oneEquiv_naturality f) x
  have hcast_pow : ∀ {a b} (h : a = b) (k : ℕ) (z : ⋀[K]^a V),
      (derivationExt b N ^ k) (extCastEquiv h z) = extCastEquiv h ((derivationExt a N ^ k) z) := by
    rintro a _ rfl _ _; rfl
  have hcast_exp : ∀ {a b} (h : a = b) (M : ℕ) (z : ⋀[K]^a V),
      expOp (derivationExt b N) M (extCastEquiv h z) =
        extCastEquiv h (expOp (derivationExt a N) M z) := by rintro a _ rfl _ _; rfl
  have hι_succ : ∀ (m : ℕ) (v : Fin (m + 1) → V),
      exteriorPower.ιMulti K (m + 1) v = extCastEquiv (Nat.add_comm 1 m)
        (exteriorPower.wedge K V 1 m (exteriorPower.ιMulti K 1 fun _ ↦ v 0)
          (exteriorPower.ιMulti K m (v ∘ Fin.succ))) := fun m v ↦ by
    rw [exteriorPower.wedge_ιMulti, extCastEquiv_ιMulti]; congr 1
    refine funext <| Fin.cases ?_ fun j ↦ ?_
    · change v 0 = Fin.append _ _ (Fin.cast (Nat.add_comm 1 m).symm 0)
      rw [show Fin.cast (Nat.add_comm 1 m).symm 0 = Fin.castAdd m (0 : Fin 1) from Fin.ext rfl,
        Fin.append_left]
    · change v j.succ = Fin.append _ _ (Fin.cast (Nat.add_comm 1 m).symm j.succ)
      rw [show Fin.cast (Nat.add_comm 1 m).symm j.succ = Fin.natAdd 1 j from
        Fin.ext (by simp [Nat.add_comm]), Fin.append_right]; rfl
  induction r with
  | zero =>
    have h0 : derivationExt 0 N = 0 := by
      apply exteriorPower.linearMap_ext; apply AlternatingMap.ext; intro v; simp
    exact ⟨by simp [extMap_zero, expOp], by simp [h0]⟩
  | succ r ih =>
    obtain ⟨ih_eq, ih_nilp⟩ := ih
    let L := TensorProduct.lift (exteriorPower.wedge K V 1 r)
    have hL_tmul : ∀ a b, L (a ⊗ₜ[K] b) = exteriorPower.wedge K V 1 r a b := TensorProduct.lift.tmul
    let D₁ : Module.End K ((⋀[K]^1 V) ⊗[K] (⋀[K]^r V)) := TensorProduct.map (derivationExt 1 N) 1
    let D₂ : Module.End K ((⋀[K]^1 V) ⊗[K] (⋀[K]^r V)) := TensorProduct.map 1 (derivationExt r N)
    have hcomm : Commute D₁ D₂ := by
      rw [Commute, SemiconjBy]; apply TensorProduct.ext'; intro _ _; simp [D₁, D₂]
    have htp : ∀ {U W : Type*} [AddCommGroup U] [Module K U] [AddCommGroup W] [Module K W]
        (f : Module.End K U) (g : Module.End K W) (k : ℕ),
        TensorProduct.map f g ^ k = TensorProduct.map (f ^ k) (g ^ k) := fun f g k ↦ by
      induction k with
      | zero => apply TensorProduct.ext'; intro _ _; simp
      | succ k ihk =>
        rw [pow_succ', ihk, pow_succ', pow_succ']; apply TensorProduct.ext'; intro _ _; simp
    have h1 : derivationExt 1 N ^ D = 0 := LinearMap.ext fun x ↦
      (exteriorPower.oneEquiv K V).injective (by rw [hder1, extMap_pow, hN, hext1]; simp)
    have hD₁ : D₁ ^ D = 0 := by rw [htp, h1, TensorProduct.map_zero_left]
    have hD₂ : D₂ ^ (r * D + 1) = 0 := by rw [htp, ih_nilp, TensorProduct.map_zero_right]
    have hinter : ∀ k z, (derivationExt (1 + r) N ^ k) (L z) = L (((D₁ + D₂) ^ k) z) := fun k ↦ by
      induction k with
      | zero => intro _; rfl
      | succ k ihk =>
        intro z; rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, ihk]
        generalize ((D₁ + D₂) ^ k) z = w
        induction w using TensorProduct.inductionOn with
        | tmul a b => simpa [L, D₁, D₂] using derivationExt_wedge N 1 r a b
        | add _ _ hu hv => simp [map_add, hu, hv]
    have hsz : D + (r * D + 1) = (r + 1) * D + 1 := by ring
    have hD12 : (D₁ + D₂) ^ ((r + 1) * D + 1) = 0 := hsz ▸ add_pow_eq_zero_of_commute hcomm hD₁ hD₂
    have hexp1 : expOp (derivationExt 1 N) D = extMap 1 (expOp N D) := LinearMap.ext fun x ↦
      (exteriorPower.oneEquiv K V).injective (by
        simp only [expOp, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul,
          hder1, extMap_pow, hext1])
    have hD₁_tmul : ∀ a b, expOp D₁ D (a ⊗ₜ[K] b) = extMap 1 (expOp N D) a ⊗ₜ[K] b := fun a b ↦ by
      rw [← hexp1]; simp only [expOp, D₁, LinearMap.sum_apply, LinearMap.smul_apply, htp, one_pow,
        TensorProduct.map_tmul, Module.End.one_apply, TensorProduct.sum_tmul,
        TensorProduct.smul_tmul']
    have hD₂_tmul : ∀ a b, expOp D₂ (r * D + 1) (a ⊗ₜ[K] b) = a ⊗ₜ[K] extMap r (expOp N D) b :=
      fun a b ↦ by
        rw [ih_eq]; simp only [expOp, D₂, LinearMap.sum_apply, LinearMap.smul_apply, htp, one_pow,
          TensorProduct.map_tmul, Module.End.one_apply, TensorProduct.tmul_sum,
          TensorProduct.tmul_smul]
    refine ⟨?_, ?_⟩
    · apply exteriorPower.linearMap_ext; apply AlternatingMap.ext; intro v
      change extMap (r + 1) (expOp N D) (exteriorPower.ιMulti K (r + 1) v) =
        expOp (derivationExt (r + 1) N) ((r + 1) * D + 1) (exteriorPower.ιMulti K (r + 1) v)
      rw [hι_succ r v, ← extCastEquiv_extMap, hcast_exp (Nat.add_comm 1 r)]; congr 1
      have hL_exp : ∀ z, expOp (derivationExt (1 + r) N) ((r + 1) * D + 1) (L z) =
          L (expOp (D₁ + D₂) ((r + 1) * D + 1) z) := fun z ↦ by
        simp only [expOp, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul, hinter]
      rw [← hL_tmul, hL_exp, ← hsz, ← expOp_mul_expOp hcomm hD₁ hD₂, Module.End.mul_apply,
        hD₂_tmul, hD₁_tmul, hL_tmul, hL_tmul, extMap_wedge]
    · apply exteriorPower.linearMap_ext; apply AlternatingMap.ext; intro v
      change (derivationExt (r + 1) N ^ ((r + 1) * D + 1)) (exteriorPower.ιMulti K (r + 1) v) = 0
      rw [hι_succ r v, hcast_pow (Nat.add_comm 1 r), ← hL_tmul, hinter, hD12,
        LinearMap.zero_apply, map_zero, map_zero]

end ExpHelpers

section Sl2Helpers

/-- Bundled `sl_2`-triple `(E, F, H)` acting on a `K`-vector space `W`. -/
private structure Sl2Triple (K W : Type*) [Field K] [AddCommGroup W] [Module K W] where
  E : Module.End K W
  F : Module.End K W
  H : Module.End K W
  hEF : E * F - F * E = H
  hHE : H * E - E * H = (2 : K) • E
  hHF : H * F - F * H = (-2 : K) • F

variable {K W : Type*} [Field K] [AddCommGroup W] [Module K W]

private def Sl2Triple.weightSpace (T : Sl2Triple K W) (z : ℤ) : Submodule K W :=
  T.H.eigenspace (z : K)
private lemma Sl2Triple.mem_weightSpace (T : Sl2Triple K W) (z : ℤ) (x : W) :
    x ∈ T.weightSpace z ↔ T.H x = (z : K) • x := Module.End.mem_eigenspace_iff
private lemma Sl2Triple.weightSpace_iSupIndep [CharZero K] (T : Sl2Triple K W) :
    iSupIndep (fun z : ℤ ↦ T.weightSpace z) :=
  T.H.eigenspaces_iSupIndep.comp (Int.cast_injective (α := K))

private lemma Sl2Triple.E_mem_weightSpace (T : Sl2Triple K W) {z : ℤ} {x : W}
    (hx : x ∈ T.weightSpace z) : T.E x ∈ T.weightSpace (z + 2) := by
  rw [T.mem_weightSpace] at hx ⊢; have h1 := LinearMap.congr_fun T.hHE x
  simp only [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.smul_apply, hx, map_smul] at h1
  rw [eq_add_of_sub_eq' h1, ← add_smul]; congr 1; push_cast; ring

private lemma Sl2Triple.F_mem_weightSpace (T : Sl2Triple K W) {z : ℤ} {x : W}
    (hx : x ∈ T.weightSpace z) : T.F x ∈ T.weightSpace (z - 2) := by
  rw [T.mem_weightSpace] at hx ⊢; have h1 := LinearMap.congr_fun T.hHF x
  simp only [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.smul_apply, hx, map_smul] at h1
  rw [eq_add_of_sub_eq' h1, ← add_smul]; congr 1; push_cast; ring

private lemma Sl2Triple.E_pow_mem_weightSpace (T : Sl2Triple K W) {z : ℤ} {x : W}
    (hx : x ∈ T.weightSpace z) (t : ℕ) : (T.E ^ t) x ∈ T.weightSpace (z + 2 * (t : ℤ)) := by
  induction t with
  | zero => simpa using hx
  | succ t iht =>
    rw [pow_succ', Module.End.mul_apply]; convert T.E_mem_weightSpace iht using 2; push_cast; ring

private lemma Sl2Triple.F_pow_mem_weightSpace (T : Sl2Triple K W) {z : ℤ} {x : W}
    (hx : x ∈ T.weightSpace z) (t : ℕ) : (T.F ^ t) x ∈ T.weightSpace (z - 2 * (t : ℤ)) := by
  induction t with
  | zero => simpa using hx
  | succ t iht =>
    rw [pow_succ', Module.End.mul_apply]; convert T.F_mem_weightSpace iht using 2; push_cast; ring

private lemma Sl2Triple.E_F_pow_apply (T : Sl2Triple K W) {z : ℤ} {v : W}
    (hv : v ∈ T.weightSpace z) (hEv : T.E v = 0) (k : ℕ) :
    T.E ((T.F ^ (k + 1)) v) = (((k + 1 : ℕ) : K) * ((z : K) - (k : K))) • (T.F ^ k) v := by
  induction k with
  | zero =>
    have h1 := LinearMap.congr_fun T.hEF v
    simp only [LinearMap.sub_apply, Module.End.mul_apply, hEv, map_zero, sub_zero,
      (T.mem_weightSpace z v).mp hv] at h1; simp [h1]
  | succ k ihk =>
    have h1 := LinearMap.congr_fun T.hEF ((T.F ^ (k + 1)) v)
    simp only [LinearMap.sub_apply, Module.End.mul_apply] at h1
    have hHFk := (T.mem_weightSpace _ _).mp (T.F_pow_mem_weightSpace hv (k + 1))
    rw [pow_succ', Module.End.mul_apply, eq_add_of_sub_eq h1, hHFk, ihk,
      map_smul, ← Module.End.mul_apply, ← pow_succ', ← add_smul]; congr 1; push_cast; ring

private lemma Sl2Triple.E_pow_F_pow_apply (T : Sl2Triple K W) {z : ℤ} {v : W}
    (hv : v ∈ T.weightSpace z) (hEv : T.E v = 0) (n : ℕ) :
    (T.E ^ n) ((T.F ^ n) v) =
      (∏ t ∈ Finset.range n, (((t + 1 : ℕ) : K) * ((z : K) - (t : K)))) • v := by
  induction n with
  | zero => simp
  | succ n ihn =>
    rw [pow_succ, Module.End.mul_apply, T.E_F_pow_apply hv hEv n, map_smul, ihn,
      smul_smul, Finset.prod_range_succ, mul_comm]

private lemma Sl2Triple.H_mul_E_pow (T : Sl2Triple K W) (t : ℕ) :
    T.H * T.E ^ t = T.E ^ t * (T.H + ((2 * t : ℕ) : K) • (1 : Module.End K W)) := by
  have hHE_eq : T.H * T.E = T.E * (T.H + (2 : K) • 1) := by
    rw [eq_add_of_sub_eq T.hHE, mul_add, Algebra.mul_smul_comm, mul_one, add_comm]
  induction t with
  | zero => simp
  | succ t iht =>
    have hstep : T.E * (T.H + (2 : K) • 1) + ((2 * t : ℕ) : K) • T.E =
        T.E * (T.H + ((2 * (t + 1) : ℕ) : K) • 1) := by
      simp only [mul_add, Algebra.mul_smul_comm, mul_one, add_assoc, ← add_smul]
      congr 2; push_cast; ring
    rw [pow_succ, ← mul_assoc, iht, mul_assoc, add_mul, Algebra.smul_mul_assoc, one_mul,
      hHE_eq, hstep, ← mul_assoc, ← pow_succ]

private lemma Sl2Triple.E_pow_mul_F (T : Sl2Triple K W) (j : ℕ) :
    T.E ^ (j + 1) * T.F = T.F * T.E ^ (j + 1) +
      ((j + 1 : ℕ) : K) • (T.E ^ j * (T.H + (j : K) • (1 : Module.End K W))) := by
  have hEF' : T.E * T.F = T.F * T.E + T.H := by rw [add_comm]; exact eq_add_of_sub_eq T.hEF
  induction j with
  | zero => simp [hEF']
  | succ j ihj =>
    calc T.E ^ (j + 2) * T.F = T.E * (T.E ^ (j + 1) * T.F) := by rw [pow_succ', mul_assoc]
      _ = T.F * T.E ^ (j + 2) + (T.H * T.E ^ (j + 1) +
            ((j + 1 : ℕ) : K) • (T.E ^ (j + 1) * (T.H + (j : K) • 1))) := by
          rw [ihj, mul_add, ← mul_assoc, Algebra.mul_smul_comm, ← mul_assoc, ← pow_succ',
            hEF', add_mul, mul_assoc, ← pow_succ', add_assoc]
      _ = T.F * T.E ^ (j + 2) +
            ((j + 2 : ℕ) : K) • (T.E ^ (j + 1) * (T.H + ((j + 1 : ℕ) : K) • 1)) := by
          congr 1
          simp only [T.H_mul_E_pow, mul_add, Algebra.mul_smul_comm, mul_one, smul_add, smul_smul]
          rw [add_add_add_comm]; congr 1
          · nth_rw 1 [← one_smul K (T.E ^ (j + 1) * T.H)]
            rw [← add_smul]; congr 1; push_cast; ring
          · rw [← add_smul]; congr 1; push_cast; ring

private lemma exists_sum_mem_of_mem_biSup {ι : Type*} [DecidableEq ι] (S : Finset ι)
    (P : ι → Submodule K W) {x : W} (hx : x ∈ ⨆ i ∈ S, P i) :
    ∃ g : ι → W, (∀ i ∈ S, g i ∈ P i) ∧ x = ∑ i ∈ S, g i :=
  (iSup_le fun i ↦ iSup_le fun hi y hy ↦
    ⟨fun j ↦ if j = i then y else 0,
      fun j _ ↦ by split_ifs with h; · exact h ▸ hy; · exact (P j).zero_mem,
      by rw [Finset.sum_eq_single i (fun _ _ hji ↦ if_neg hji) (fun h ↦ absurd hi h), if_pos rfl]⟩ :
    ⨆ i ∈ S, P i ≤
      ({ carrier := {y | ∃ g : ι → W, (∀ i ∈ S, g i ∈ P i) ∧ y = ∑ i ∈ S, g i}
         add_mem' := by
           rintro _ _ ⟨g₁, hg₁, rfl⟩ ⟨g₂, hg₂, rfl⟩
           exact ⟨fun i ↦ g₁ i + g₂ i, fun i hi ↦ (P i).add_mem (hg₁ i hi) (hg₂ i hi),
             Finset.sum_add_distrib.symm⟩
         zero_mem' := ⟨fun _ ↦ 0, fun i _ ↦ (P i).zero_mem, by simp⟩
         smul_mem' := by
           rintro c _ ⟨g, hg, rfl⟩
           exact ⟨fun i ↦ c • g i, fun i hi ↦ (P i).smul_mem c (hg i hi),
             Finset.smul_sum.symm⟩ } : Submodule K W)) hx

/-- If `u` has weight `z` with `z + k < 0` and `E^(k+1) u = 0`, then `E^k u = 0` in char `0`. -/
private lemma Sl2Triple.E_pow_eq_zero_of_weight_add_lt_zero [CharZero K] (T : Sl2Triple K W)
    {zMin : ℤ} (hbot : ∀ z : ℤ, z < zMin → T.weightSpace z = ⊥) :
    ∀ (d k : ℕ) (z : ℤ) (u : W), z < zMin + 2 * (d : ℤ) → u ∈ T.weightSpace z →
      z + (k : ℤ) < 0 → (T.E ^ (k + 1)) u = 0 → (T.E ^ k) u = 0 := by
  intro d
  induction d with
  | zero => intro k z u hz hu _ _; rw [(Submodule.mem_bot K).mp (hbot z (by omega) ▸ hu), map_zero]
  | succ d ih =>
    intro k z u hz hu hzk hEk1
    have hHu : ∀ t : ℕ, T.H u + (t : K) • u = ((z + (t : ℤ) : ℤ) : K) • u := fun t ↦ by
      rw [(T.mem_weightSpace z u).mp hu, ← add_smul]; congr 1; push_cast; ring
    have hEk2_Fu : (T.E ^ (k + 2)) (T.F u) = 0 := by
      have h1 := LinearMap.congr_fun (T.E_pow_mul_F (k + 1)) u
      simp only [Module.End.mul_apply, LinearMap.add_apply, LinearMap.smul_apply,
        Module.End.one_apply] at h1
      have hEk2 : (T.E ^ (k + 2)) u = 0 := by rw [pow_succ', Module.End.mul_apply, hEk1, map_zero]
      rw [h1, hEk2, map_zero, zero_add, hHu (k + 1), map_smul, hEk1, smul_zero, smul_zero]
    have hEk1_Fu : (T.E ^ (k + 1)) (T.F u) = 0 :=
      ih (k + 1) (z - 2) (T.F u) (by omega) (T.F_mem_weightSpace hu) (by omega) hEk2_Fu
    have h1 := LinearMap.congr_fun (T.E_pow_mul_F k) u
    simp only [Module.End.mul_apply, LinearMap.add_apply, LinearMap.smul_apply,
      Module.End.one_apply] at h1
    rw [hEk1_Fu, hEk1, map_zero, zero_add, hHu k, map_smul, smul_smul] at h1
    exact (smul_eq_zero.mp h1.symm).resolve_left <|
      mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)) (Int.cast_ne_zero.mpr (by omega))

/-- Characteristic-`0` `sl_2` Jordan block parity: if `H`-eigenspaces over `S` span `W` and
every `w ∈ S` has `w % 2 = par`, then every Jordan block `J_m` of `1 + E` has
`(m : ℤ) % 2 = (par + 1) % 2`. -/
private lemma Sl2Triple.block_parity [CharZero K] [FiniteDimensional K W]
    (T : Sl2Triple K W) (S : Finset ℤ) (par : ℤ)
    (hpar : ∀ w ∈ S, w % 2 = par) (hspan : ⨆ w ∈ S, T.weightSpace w = ⊤)
    (m : ℕ) (hne : blockCount (1 + T.E) m ≠ 0) : (m : ℤ) % 2 = (par + 1) % 2 := by
  cases m with
  | zero => simp at hne
  | succ k =>
    have hlt_fin :
        finrank K (LinearMap.ker T.E ⊓ LinearMap.range (T.E ^ (k + 1)) : Submodule K W) <
        finrank K (LinearMap.ker T.E ⊓ LinearMap.range (T.E ^ k) : Submodule K W) := by
      have h1 := rankSeq_sub_succ_eq_finrank_ker_inf_range (1 + T.E) k
      have h2 := rankSeq_sub_succ_eq_finrank_ker_inf_range (1 + T.E) (k + 1)
      simp only [add_sub_cancel_left] at h1 h2; simp only [blockCount, Nat.add_sub_cancel] at hne
      omega
    have hex_v : ∃ v ∈ LinearMap.ker T.E ⊓ LinearMap.range (T.E ^ k),
        v ∉ LinearMap.range (T.E ^ (k + 1)) := by
      by_contra hall; push_neg at hall
      have := Submodule.finrank_mono (show (LinearMap.ker T.E ⊓ LinearMap.range (T.E ^ k) :
        Submodule K W) ≤ LinearMap.ker T.E ⊓ LinearMap.range (T.E ^ (k + 1)) from
        fun v hv ↦ ⟨hv.1, hall v hv⟩); omega
    obtain ⟨_, ⟨hv_ker, ⟨u, rfl⟩⟩, hv_not⟩ := hex_v
    obtain ⟨g, hg, hu_eq⟩ := exists_sum_mem_of_mem_biSup S T.weightSpace
      (show u ∈ ⨆ w ∈ S, T.weightSpace w by rw [hspan]; trivial)
    have hv_sum : (T.E ^ k) u = ∑ z ∈ S, (T.E ^ k) (g z) := by rw [hu_eq, map_sum]
    have hEz_zero : ∀ z ∈ S, T.E ((T.E ^ k) (g z)) = 0 := fun z₀ hz₀ ↦ by
      have htot : ∑ z ∈ S, T.E ((T.E ^ k) (g z)) = 0 := by
        rw [← map_sum, ← hv_sum]; exact LinearMap.mem_ker.mp hv_ker
      have hneg : T.E ((T.E ^ k) (g z₀)) = - ∑ z ∈ S.erase z₀, T.E ((T.E ^ k) (g z)) :=
        eq_neg_of_add_eq_zero_left <| by
          rw [Finset.add_sum_erase S (fun z ↦ T.E ((T.E ^ k) (g z))) hz₀, htot]
      have hmem2 : T.E ((T.E ^ k) (g z₀)) ∈
          ⨆ (w : ℤ) (_ : w ≠ z₀ + 2 * (k : ℤ) + 2), T.weightSpace w := by
        rw [hneg]; refine Submodule.neg_mem _ (Submodule.sum_mem _ fun z hz ↦ ?_)
        have := Finset.ne_of_mem_erase hz
        exact Submodule.mem_iSup_of_mem (z + 2 * (k : ℤ) + 2) (Submodule.mem_iSup_of_mem (by omega)
          (T.E_mem_weightSpace (T.E_pow_mem_weightSpace (hg z (Finset.mem_of_mem_erase hz)) k)))
      exact (Submodule.mem_bot K).mp <| Submodule.disjoint_def.mp (T.weightSpace_iSupIndep _) _
        (T.E_mem_weightSpace (T.E_pow_mem_weightSpace (hg z₀ hz₀) k)) hmem2
    have hex_z : ∃ z ∈ S, (T.E ^ k) (g z) ∉ LinearMap.range (T.E ^ (k + 1)) := by
      by_contra hall; push_neg at hall; exact hv_not (hv_sum ▸ Submodule.sum_mem _ hall)
    obtain ⟨z₀, hz₀, hx_not⟩ := hex_z
    set w : ℤ := z₀ + 2 * (k : ℤ)
    have hx_wt : (T.E ^ k) (g z₀) ∈ T.weightSpace w := T.E_pow_mem_weightSpace (hg z₀ hz₀) k
    have hx_ker : T.E ((T.E ^ k) (g z₀)) = 0 := hEz_zero z₀ hz₀
    have hw_le : w ≤ (k : ℤ) := by
      by_contra hgt; push_neg at hgt
      let c : K := ∏ t ∈ Finset.range (k + 1), (((t + 1 : ℕ) : K) * ((w : K) - (t : K)))
      have hc_ne : c ≠ 0 := Finset.prod_ne_zero_iff.mpr fun t ht ↦ by
        have ht_lt : t < k + 1 := Finset.mem_range.mp ht
        refine mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero t)) (sub_ne_zero.mpr fun h ↦ ?_)
        have : w = (t : ℤ) := Int.cast_injective (by simpa using h : (w : K) = ((t : ℤ) : K))
        omega
      refine hx_not ⟨c⁻¹ • (T.F ^ (k + 1)) ((T.E ^ k) (g z₀)), ?_⟩
      rw [map_smul, T.E_pow_F_pow_apply hx_wt hx_ker (k + 1), smul_smul,
        inv_mul_cancel₀ hc_ne, one_smul]
    have hw_ge : (k : ℤ) ≤ w := by
      by_contra hlt; push_neg at hlt
      let zMin : ℤ := S.min' ⟨z₀, hz₀⟩
      have hzMin_le : zMin ≤ z₀ := Finset.min'_le S z₀ hz₀
      have hbot : ∀ z : ℤ, z < zMin → T.weightSpace z = ⊥ := fun z hz ↦ by
        have hz_not : z ∉ S := fun hm ↦ not_lt_of_ge (Finset.min'_le S z hm) hz
        have hdisj : Disjoint (T.weightSpace z) (⨆ z' ∈ S, T.weightSpace z') :=
          (T.weightSpace_iSupIndep z).mono_right <|
            iSup_le fun z' ↦ iSup_le fun hz' ↦ le_iSup₂_of_le z' (fun h ↦ hz_not (h ▸ hz')) le_rfl
        rwa [hspan, disjoint_top] at hdisj
      have hto : ((z₀ - zMin).toNat : ℤ) = z₀ - zMin := Int.toNat_of_nonneg (by omega)
      have hEk1 : (T.E ^ (k + 1)) (g z₀) = 0 := by rw [pow_succ', Module.End.mul_apply, hx_ker]
      exact hx_not <|
        (T.E_pow_eq_zero_of_weight_add_lt_zero hbot ((z₀ - zMin).toNat + 1) k z₀ (g z₀)
          (by push_cast; omega) (hg z₀ hz₀) (by omega) hEk1) ▸ Submodule.zero_mem _
    have := hpar z₀ hz₀; omega

/-- Standard `sl_2` lowering operator `F_d` on `Fin d → K`. -/
private noncomputable def sl2Lower (K : Type*) [Field K] (d : ℕ) : Module.End K (Fin d → K) where
  toFun v i :=
    if h : 1 ≤ i.1 then ((i.1 : K) * ((d - i.1 : ℕ) : K)) * v ⟨i.1 - 1, by omega⟩ else 0
  map_add' _ _ := funext fun _ ↦ by simp only [Pi.add_apply]; split_ifs <;> ring
  map_smul' _ _ := funext fun _ ↦ by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> ring

/-- Standard `sl_2` Cartan operator `H_d` on `Fin d → K` with eigenvalue `d - 1 - 2j` on `e_j`. -/
private noncomputable def sl2Cartan (K : Type*) [Field K] (d : ℕ) : Module.End K (Fin d → K) where
  toFun v i := (((d : ℤ) - 1 - 2 * (i.1 : ℤ) : ℤ) : K) * v i
  map_add' _ _ := funext fun _ ↦ by simp [mul_add]
  map_smul' _ _ := funext fun _ ↦ by simp [mul_left_comm]

/-- Standard `sl_2`-triple `(shift K d, sl2Lower K d, sl2Cartan K d)` on `Fin d → K`. -/
private noncomputable def sl2Triple_jordanBlock (K : Type*) [Field K] (d : ℕ) :
    Sl2Triple K (Fin d → K) where
  E := shift K d
  F := sl2Lower K d
  H := sl2Cartan K d
  hEF := LinearMap.ext fun v ↦ funext fun i ↦ by
    let c (j : ℕ) : K := ((j : ℤ) * ((d : ℤ) - (j : ℤ)) : ℤ)
    have h1 : (shift K d * sl2Lower K d) v i = c (i.1 + 1) * v i := by
      change shift K d (sl2Lower K d v) i = _; rw [shift_apply_val]; split_ifs with h
      · simp only [sl2Lower, LinearMap.coe_mk, AddHom.coe_mk, show 1 ≤ i.1 + 1 by omega,
          ↓reduceDIte, show (⟨i.1 + 1 - 1, by omega⟩ : Fin d) = i from Fin.ext (by simp)]
        congr 1; rw [Nat.cast_sub (by omega : i.1 + 1 ≤ d)]; simp only [c]; push_cast; ring
      · rw [show i.1 + 1 = d by omega]; simp [c]
    have h2 : (sl2Lower K d * shift K d) v i = c i.1 * v i := by
      change sl2Lower K d (shift K d v) i = _; simp only [sl2Lower, LinearMap.coe_mk, AddHom.coe_mk]
      split_ifs with h
      · rw [shift_apply_val, dif_pos (by omega),
          show (⟨i.1 - 1 + 1, by omega⟩ : Fin d) = i from Fin.ext (by simp; omega)]
        congr 1; rw [Nat.cast_sub (by omega : i.1 ≤ d)]; simp only [c]; push_cast; ring
      · rw [show i.1 = 0 by omega]; simp [c]
    change (shift K d * sl2Lower K d) v i - (sl2Lower K d * shift K d) v i = sl2Cartan K d v i
    rw [h1, h2, ← sub_mul]; simp only [sl2Cartan, LinearMap.coe_mk, AddHom.coe_mk]
    congr 1; simp only [c]; push_cast; ring
  hHE := LinearMap.ext fun v ↦ funext fun i ↦ by
    simp only [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.smul_apply, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul, shift, sl2Cartan, LinearMap.pi_apply, LinearMap.coe_mk,
      AddHom.coe_mk]
    split_ifs with h1
    · simp only [LinearMap.proj_apply, ← sub_mul]; congr 1
      exact_mod_cast (by omega :
        ((d : ℤ) - 1 - 2 * (i.1 : ℤ)) - ((d : ℤ) - 1 - 2 * ((i.1 + 1 : ℕ) : ℤ)) = 2)
    · simp
  hHF := LinearMap.ext fun v ↦ funext fun i ↦ by
    simp only [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.smul_apply, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul, sl2Lower, sl2Cartan, LinearMap.coe_mk, AddHom.coe_mk]
    split_ifs with h1
    · have hc : ((((d : ℤ) - 1 - 2 * (i.1 : ℤ) : ℤ) : K) -
          (((d : ℤ) - 1 - 2 * ((i.1 - 1 : ℕ) : ℤ) : ℤ) : K)) = -2 := by
        exact_mod_cast (by omega :
          ((d : ℤ) - 1 - 2 * (i.1 : ℤ)) - ((d : ℤ) - 1 - 2 * ((i.1 - 1 : ℕ) : ℤ)) = -2)
      linear_combination ((i.1 : K) * ((d - i.1 : ℕ) : K) * v ⟨i.1 - 1, by omega⟩) * hc
    · simp

private noncomputable def sl2Triple_piMap {k : ℕ} (d : Fin k → ℕ) :
    Sl2Triple K (∀ i : Fin k, Fin (d i) → K) where
  E := LinearMap.piMap fun i : Fin k ↦ shift K (d i)
  F := LinearMap.piMap fun i : Fin k ↦ sl2Lower K (d i)
  H := LinearMap.piMap fun i : Fin k ↦ sl2Cartan K (d i)
  hEF := LinearMap.ext fun x ↦ funext fun i ↦
    LinearMap.congr_fun (sl2Triple_jordanBlock K (d i)).hEF (x i)
  hHE := LinearMap.ext fun x ↦ funext fun i ↦
    LinearMap.congr_fun (sl2Triple_jordanBlock K (d i)).hHE (x i)
  hHF := LinearMap.ext fun x ↦ funext fun i ↦
    LinearMap.congr_fun (sl2Triple_jordanBlock K (d i)).hHF (x i)

private noncomputable def Sl2Triple.derivationExt (T : Sl2Triple K W) (r : ℕ) :
    Sl2Triple K (⋀[K]^r W) where
  E := JordanCore.derivationExt r T.E
  F := JordanCore.derivationExt r T.F
  H := JordanCore.derivationExt r T.H
  hEF := by rw [derivationExt_bracket, T.hEF]
  hHE := by rw [derivationExt_bracket, T.hHE, derivationExt_smul]
  hHF := by rw [derivationExt_bracket, T.hHF, derivationExt_smul]

private def piMapBasisWt {k : ℕ} (d : Fin k → ℕ) (p : Σ i : Fin k, Fin (d i)) : ℤ :=
  (d p.1 : ℤ) - 1 - 2 * (p.2.1 : ℤ)

private noncomputable def piMapExtWeights {k : ℕ} (d : Fin k → ℕ) (r : ℕ) : Finset ℤ :=
  Finset.univ.image (fun g : Fin r → Σ i : Fin k, Fin (d i) ↦ ∑ t : Fin r, piMapBasisWt d (g t))

/-- The `H`-eigenspaces of `derivationExt r H_L` over `piMapExtWeights d r` span `⋀^r L`. -/
private lemma sl2Triple_piMap_derivationExt_weightSpan {k : ℕ} (d : Fin k → ℕ) (r : ℕ) :
    ⨆ w ∈ piMapExtWeights d r,
      ((sl2Triple_piMap (K := K) d).derivationExt r).weightSpace w = ⊤ := by
  let L := ∀ i : Fin k, Fin (d i) → K; let T_L := sl2Triple_piMap (K := K) d
  let B := Σ i : Fin k, Fin (d i); let eB (p : B) : L := Pi.single p.1 (Pi.single p.2 1)
  rw [eq_top_iff, ← exteriorPower.ιMulti_span K r L, Submodule.span_le]; rintro _ ⟨v, rfl⟩
  have hv_decomp : v = fun t : Fin r ↦ ∑ p : B, (v t p.1 p.2) • eB p := funext fun t ↦
    funext fun i ↦ funext fun j ↦ by
      rw [Finset.sum_apply, Finset.sum_apply, Finset.sum_eq_single ⟨i, j⟩]
      · simp [eB]
      · rintro ⟨pi, pj⟩ _ hne; by_cases h1 : pi = i
        · subst h1; simp [eB, Pi.single_eq_of_ne (show j ≠ pj from fun h ↦ hne (by subst h; rfl))]
        · simp [eB, Pi.single_eq_of_ne (Ne.symm h1)]
      · exact fun h ↦ (h (Finset.mem_univ _)).elim
  rw [hv_decomp]; change (exteriorPower.ιMulti K r).toMultilinearMap _ ∈ _
  rw [(exteriorPower.ιMulti K r).toMultilinearMap.map_sum_finset]
  refine Submodule.sum_mem _ fun g _ ↦ ?_
  rw [(exteriorPower.ιMulti K r).toMultilinearMap.map_smul_univ]; refine Submodule.smul_mem _ _ ?_
  let w : ℤ := ∑ t : Fin r, piMapBasisWt d (g t)
  refine Submodule.mem_iSup_of_mem w
    (Submodule.mem_iSup_of_mem (Finset.mem_image.mpr ⟨g, Finset.mem_univ _, rfl⟩) ?_)
  rw [(T_L.derivationExt r).mem_weightSpace]
  change JordanCore.derivationExt r T_L.H (exteriorPower.ιMulti K r fun t ↦ eB (g t)) =
    (w : K) • exteriorPower.ιMulti K r fun t ↦ eB (g t)
  rw [derivationExt_ιMulti]
  have hH_eB : ∀ p : B, T_L.H (eB p) = (piMapBasisWt d p : K) • eB p := fun p ↦
    funext fun i ↦ funext fun j ↦ by
      change sl2Cartan K (d i) ((Pi.single p.1 (Pi.single p.2 (1 : K)) : L) i) j =
        (piMapBasisWt d p : K) * (Pi.single p.1 (Pi.single p.2 (1 : K)) : L) i j
      by_cases h1 : i = p.1
      · subst h1; simp only [Pi.single_eq_same, sl2Cartan, LinearMap.coe_mk, AddHom.coe_mk]
        by_cases h2 : j = p.2
        · subst h2; simp [piMapBasisWt]
        · simp [Pi.single_eq_of_ne h2]
      · simp [Pi.single_eq_of_ne h1, sl2Cartan]
  have hterm : ∀ t : Fin r,
      exteriorPower.ιMulti K r (Function.update (fun s ↦ eB (g s)) t (T_L.H (eB (g t)))) =
      (piMapBasisWt d (g t) : K) • exteriorPower.ιMulti K r fun s ↦ eB (g s) := fun t ↦ by
    rw [hH_eB (g t), (exteriorPower.ιMulti K r).map_update_smul,
      show Function.update (fun s ↦ eB (g s)) t (eB (g t)) = fun s ↦ eB (g s) from
        funext fun s ↦ by by_cases hs : s = t <;> simp [hs]]
  rw [Finset.sum_congr rfl fun t _ ↦ hterm t, ← Finset.sum_smul]; simp [w]

/-- Unified characteristic-`0` exterior block-parity theorem for a direct sum of Jordan blocks
whose positive sizes share a common parity `d i - 1 ≡ par (mod 2)`. -/
private lemma charZero_extMap_piMap_parity [CharZero K] {k : ℕ} (d : Fin k → ℕ) (par : ℕ)
    (hpar_d : ∀ i : Fin k, 0 < d i → (d i - 1) % 2 = par % 2) (r m : ℕ)
    (hne : blockCount (extMap r (LinearMap.piMap fun i : Fin k ↦ jordanBlock K (d i))) m ≠ 0) :
    m % 2 = (r * par + 1) % 2 := by
  let L := ∀ i : Fin k, Fin (d i) → K; let D : ℕ := Finset.univ.sup d + 1
  have hD_pos : 1 ≤ D := Nat.succ_le_succ (Nat.zero_le _)
  let T_L := sl2Triple_piMap (K := K) d
  let f : Module.End K L := LinearMap.piMap fun i : Fin k ↦ jordanBlock K (d i)
  have hEL_D : T_L.E ^ D = 0 := by
    have hpow : ∀ t (x : L) i, (T_L.E ^ t) x i = (shift K (d i) ^ t) (x i) := fun t ↦ by
      induction t with
      | zero => intro _ _; rfl
      | succ t iht =>
        intro x i; rw [pow_succ', Module.End.mul_apply, pow_succ', Module.End.mul_apply]
        exact congrArg (shift K (d i)) (iht x i)
    refine LinearMap.ext fun x ↦ funext fun i ↦ ?_
    have hle : d i ≤ D := le_trans (Finset.le_sup (Finset.mem_univ i)) (Nat.le_succ _)
    rw [hpow D x i, shift_pow_eq_zero_of_le K hle]; rfl
  have hf_eq : f = 1 + T_L.E := LinearMap.ext fun x ↦ funext fun i ↦ by
    change jordanBlock K (d i) (x i) = x i + shift K (d i) (x i); simp [jordanBlock]
  obtain ⟨eL, heL⟩ := exists_linearEquiv_of_blockCount_eq
    (isUnipotent_piMap fun i ↦ isUnipotent_jordanBlock K (d i))
    (isUnipotent_expOp hD_pos hEL_D)
    (fun c ↦ by rw [hf_eq, blockCount_expOp_eq_one_add hD_pos hEL_D c])
  obtain ⟨hexp_r, hnilp_r⟩ := extMap_expOp_and_nilp r D hEL_D
  have hbc_eq : blockCount (extMap r f) m = blockCount (1 + (T_L.derivationExt r).E) m := by
    rw [blockCount_extMap_conj eL heL r m, hexp_r]
    exact blockCount_expOp_eq_one_add (Nat.succ_le_succ (Nat.zero_le _)) hnilp_r m
  rw [hbc_eq] at hne
  have hpar : ∀ w ∈ piMapExtWeights d r, w % 2 = ((r * par : ℕ) : ℤ) % 2 := by
    intro w hw; obtain ⟨g, _, rfl⟩ := Finset.mem_image.mp hw
    have hwt : ∀ t : Fin r, piMapBasisWt d (g t) % 2 = (par : ℤ) % 2 := fun t ↦ by
      have hp := hpar_d (g t).1 (by have := (g t).2.2; omega); simp only [piMapBasisWt]; omega
    have hsum_mod : ∀ s : Finset (Fin r),
        (∑ t ∈ s, piMapBasisWt d (g t)) % 2 = ((s.card * par : ℕ) : ℤ) % 2 := fun s ↦ by
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s' ha ihs =>
        rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha, Nat.succ_mul, Nat.cast_add]
        have := hwt a; omega
    simpa using hsum_mod Finset.univ
  have hres := (T_L.derivationExt r).block_parity (piMapExtWeights d r) (((r * par : ℕ) : ℤ) % 2)
    hpar (sl2Triple_piMap_derivationExt_weightSpan d r) m hne
  omega

end Sl2Helpers

/-! ### Public Theorem 3.1 Characteristic-`0` Exports -/

public section

section CharZeroHalfSpin

variable {K : Type*} [Field K] [CharZero K]

/-- **Characteristic-`0` single-block exterior parity**:
over any field `K` of characteristic `0`, every Jordan block `J_m` of `extMap a (jordanBlock K d)`
(`blockCount ≠ 0`) satisfies `m % 2 = (a * (d - 1) + 1) % 2`. -/
theorem solve_thm31_charZero_single_block_parity (d a m : ℕ)
    (hne : blockCount (extMap a (jordanBlock K d)) m ≠ 0) :
    m % 2 = (a * (d - 1) + 1) % 2 := by
  let e : (Fin d → K) ≃ₗ[K] (∀ _ : Fin 1, Fin d → K) :=
    (LinearEquiv.funUnique (Fin 1) K (Fin d → K)).symm
  have he : ∀ x, e (jordanBlock K d x) =
      LinearMap.piMap (fun _ : Fin 1 ↦ jordanBlock K d) (e x) := fun _ ↦ funext fun _ ↦ rfl
  rw [blockCount_extMap_conj e he a m] at hne
  exact charZero_extMap_piMap_parity (fun _ : Fin 1 ↦ d) (d - 1) (fun _ _ ↦ rfl) a m hne

/-- **Solve Theorem 3.1 (Characteristic-`0` exterior block parity for a direct sum)**:
over any field `K` of characteristic `0`, if `L = ⊕_{i : Fin k} J_{d_i}` has every `d_i` even,
then every Jordan block `J_m` of `Λ^a(L)` (`blockCount ≠ 0`) has `m % 2 = (a + 1) % 2`. -/
theorem solve_thm31_charZero_block_parity_piMap {k : ℕ} (d : Fin k → ℕ)
    (heven : ∀ i, Even (d i)) (a m : ℕ)
    (hne : blockCount (extMap a (LinearMap.piMap fun i : Fin k ↦ jordanBlock K (d i))) m ≠ 0) :
    m % 2 = (a + 1) % 2 := by
  have hpar_d : ∀ i : Fin k, 0 < d i → (d i - 1) % 2 = 1 % 2 := fun i hi ↦ by
    obtain ⟨t, ht⟩ := heven i; omega
  simpa using charZero_extMap_piMap_parity d 1 hpar_d a m hne

/-- **Solve Theorem 3.1 (Characteristic-`0` exterior block parity)**
(`results/half-spin-oddp-solve.md` §3 Theorem 3.1):
over any field `K` of characteristic `0`, for any finite-dimensional space `L` and unipotent
endomorphism `u` whose Jordan blocks all have even size (`∀ c, Odd c → blockCount u c = 0`),
every Jordan block `J_m` of `extMap a u` (`blockCount ≠ 0`) has `m % 2 = (a + 1) % 2`. -/
theorem solve_thm31_charZero_block_parity
    {L : Type*} [AddCommGroup L] [Module K L] [FiniteDimensional K L]
    {u : Module.End K L} (hu : IsUnipotent u)
    (heven : ∀ c, Odd c → blockCount u c = 0) (a m : ℕ)
    (hne : blockCount (extMap a u) m ≠ 0) :
    m % 2 = (a + 1) % 2 := by
  obtain ⟨k, d, e, hd_pos, he, hcard⟩ := exists_piMap_jordanBlock hu
  have hd_even : ∀ i : Fin k, Even (d i) := fun i ↦ by
    rcases Nat.even_or_odd (d i) with h | hodd
    · exact h
    · exfalso
      have h0 : blockCount u (d i) = 0 := heven (d i) hodd
      rw [hcard (d i) (hd_pos i)] at h0
      have := Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩⟩; omega
  rw [blockCount_extMap_conj e he a m] at hne
  exact solve_thm31_charZero_block_parity_piMap d hd_even a m hne

/-- **Solve Theorem 3.1 (Characteristic-`0` half-spin separation)**
(`results/half-spin-oddp-solve.md` §3 Theorem 3.1):
over any field `K` of characteristic `0`, for any finite-dimensional space `L` with
`0 < finrank K L` and any unipotent endomorphism `u : End K L` whose Jordan blocks all have even
size (`∀ c, Odd c → blockCount u c = 0`):
1. `n1 (extOdd u) = 0`,
2. `2 ≤ n1 (extEven u)`, and
3. `ExtEven K L` and `ExtOdd K L` are not conjugate (`S⁺ ≇ S⁻`). -/
theorem solve_thm31_charZero_half_spin_sep
    {L : Type*} [AddCommGroup L] [Module K L] [FiniteDimensional K L]
    {u : Module.End K L} (hu : IsUnipotent u)
    (heven : ∀ c, Odd c → blockCount u c = 0)
    (hpos : 0 < finrank K L) :
    n1 (extOdd u) = 0 ∧
    2 ≤ n1 (extEven u) ∧
    ¬ ∃ e : ExtEven K L ≃ₗ[K] ExtOdd K L,
      ∀ v, e (extEven u v) = extOdd u (e v) := by
  have hodd0 : n1 (extOdd u) = 0 := by
    dsimp [n1]; rw [extOdd, blockCount_piMap]
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    by_contra hne
    have hpar := solve_thm31_charZero_block_parity hu heven r.1.1 1 hne
    obtain ⟨t, ht⟩ := r.2; omega
  have hfin_even : Even (finrank K L) := by
    rw [finrank_eq_sum_blockCount_of_isUnipotent hu]
    have hterm : ∀ c, Even (blockCount u c * c) := fun c ↦
      (Nat.even_or_odd c).elim (fun hc ↦ hc.mul_left _) fun hodd ↦ by
        rw [heven c hodd, zero_mul]; exact Even.zero
    have hsum : ∀ s : Finset ℕ, Even (∑ c ∈ s, blockCount u c * c) := fun s ↦ by
      induction s using Finset.induction_on with
      | empty => exact Even.zero
      | insert a t hat ih => rw [Finset.sum_insert hat]; exact (hterm a).add ih
    exact hsum _
  have h2 : 2 ≤ finrank K L := by obtain ⟨t, ht⟩ := hfin_even; omega
  exact ⟨hodd0, n1_extEven_ge_two hu hfin_even h2,
    half_spin_sep_of_n1_extOdd_zero hu hfin_even h2 hodd0⟩

/-- **Solve Theorem 3.1 (Characteristic-`0` half-spin separation for a direct sum)**:
specialization of `solve_thm31_charZero_half_spin_sep` to
`f = LinearMap.piMap fun i : Fin k ↦ jordanBlock K (d i)` with all `d i` even and `∃ i, 0 < d i`. -/
theorem solve_thm31_charZero_half_spin_sep_piMap {k : ℕ} (d : Fin k → ℕ)
    (heven : ∀ i, Even (d i)) (hpos : ∃ i, 0 < d i) :
    let f : Module.End K (∀ i : Fin k, Fin (d i) → K) :=
      LinearMap.piMap fun i : Fin k ↦ jordanBlock K (d i)
    n1 (extOdd f) = 0 ∧
    2 ≤ n1 (extEven f) ∧
    ¬ ∃ e : ExtEven K (∀ i : Fin k, Fin (d i) → K) ≃ₗ[K]
            ExtOdd K (∀ i : Fin k, Fin (d i) → K),
      ∀ x, e (extEven f x) = extOdd f (e x) := by
  dsimp only
  refine solve_thm31_charZero_half_spin_sep
    (isUnipotent_piMap fun i ↦ isUnipotent_jordanBlock K (d i)) (fun c hodd ↦ ?_) ?_
  · rw [blockCount_piMap]; refine Finset.sum_eq_zero fun i _ ↦ ?_
    rcases Nat.eq_zero_or_pos (d i) with h0 | hdpos
    · have : Subsingleton (Fin (d i) → K) :=
        Module.finrank_zero_iff.mp (by rw [Module.finrank_fin_fun, h0])
      exact blockCount_of_subsingleton _ c
    · rw [blockCount_jordanBlock K hdpos c, if_neg]
      rintro rfl; exact (Nat.not_even_iff_odd.mpr hodd) (heven i)
  · obtain ⟨i₀, hi₀⟩ := hpos; rw [Module.finrank_pi_fintype]
    have hle := Finset.single_le_sum (f := fun i : Fin k ↦ finrank K (Fin (d i) → K))
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i₀)
    rw [Module.finrank_fin_fun] at hle; omega

end CharZeroHalfSpin

end

end OddPJordan
