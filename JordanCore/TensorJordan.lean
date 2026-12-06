module

public import JordanCore.KrullSchmidt
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Trace

set_option linter.style.header false

/-!
# JordanCore.TensorJordan

Unified characteristic-`p` tensor-product engine for Jordan blocks `J_a ⊗ J_b`:
`tensorDiff`, `J_1` absorption, prime-power & free absorption, `J_p` and the two-sided ideal `I_p`,
`J_2 ⊗ J_d` and `Ver_p` Clebsch–Gordan, `J_{q ± 1} ⊗ J_b` / CEO Eq. (5.4) level shifts, and Benson–Carlson `n_1`.
-/

namespace JordanCore

open Module
open scoped TensorProduct

section PrivateHelpers

variable {K M N P : Type*} [Field K]
variable [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N] [AddCommGroup P] [Module K P]

private lemma jordanBlock_one (K : Type*) [Field K] : jordanBlock K 1 = 1 :=
  LinearMap.ext fun _ ↦ funext fun i ↦ by fin_cases i; simp [jordanBlock]
private lemma tensorMap_pow_aux (f : Module.End K M) (g : Module.End K N) (k : ℕ) :
    (TensorProduct.map f g) ^ k = TensorProduct.map (f ^ k) (g ^ k) := by
  induction k with
  | zero => exact TensorProduct.ext' fun _ _ ↦ by simp
  | succ k ih => rw [pow_succ', pow_succ', pow_succ', ih]; exact TensorProduct.ext' fun _ _ ↦ by simp
private lemma tensorMap_jordanBlock_sub_one_pow_prime_pow (p : ℕ) [Fact p.Prime] [CharP K p]
    {i a b : ℕ} (ha : a ≤ p ^ i) (hb : b ≤ p ^ i) :
    (TensorProduct.map (jordanBlock K a) (jordanBlock K b) - 1) ^ (p ^ i) = 0 := by
  rw [sub_one_pow_prime_pow p _ i, tensorMap_pow_aux, jordanBlock_pow_prime_pow p ha, jordanBlock_pow_prime_pow p hb,
    show TensorProduct.map (1 : Module.End K (Fin a → K)) (1 : Module.End K (Fin b → K)) = 1
      from TensorProduct.ext' fun _ _ ↦ by simp, sub_self]
private lemma pow_intertwine {f : Module.End K M} {g : Module.End K N}
    (φ : M →ₗ[K] N) (hφ : ∀ x, φ (f x) = g (φ x)) (k : ℕ) (x : M) : φ ((f ^ k) x) = (g ^ k) (φ x) := by
  induction k with | zero => rfl | succ k ih => rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, hφ, ih]
private lemma rankSeq_tensor_comm [FiniteDimensional K M] [FiniteDimensional K N]
    (f : Module.End K M) (g : Module.End K N) (j : ℕ) :
    rankSeq (TensorProduct.map f g) j = rankSeq (TensorProduct.map g f) j :=
  rankSeq_conj _ _ (TensorProduct.comm K M N) (fun z ↦ by
    induction z using TensorProduct.inductionOn with | tmul _ _ => rfl | add _ _ hx hy => simp [map_add, hx, hy]) j
private lemma rankSeq_sum_diff [FiniteDimensional K M] (f : Module.End K M) (a k : ℕ) :
    ∑ j ∈ Finset.range k, (rankSeq f (a + j) - rankSeq f (a + j + 1)) = rankSeq f a - rankSeq f (a + k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]; have := rankSeq_antitone f (Nat.le_add_right a k)
    have h2 := rankSeq_succ_le f (a + k); rw [Nat.add_assoc] at h2 ⊢; omega
private lemma rankSeq_diff_antitone [FiniteDimensional K M] (f : Module.End K M) :
    Antitone fun j ↦ rankSeq f j - rankSeq f (j + 1) :=
  antitone_nat_of_succ_le fun j ↦ by simpa using rankSeq_convex f (d := j + 1) (Nat.succ_pos j)

private lemma rankSeq_of_flat_prefix [FiniteDimensional K M] (f : Module.End K M) (L r : ℕ)
    (hker : finrank K (LinearMap.ker (f - 1)) = r) (hsum : rankSeq f 0 = L * r + rankSeq f L) :
    ∀ j, j ≤ L → rankSeq f j = (L - j) * r + rankSeq f L := by
  have hδ0 : rankSeq f 0 - rankSeq f 1 = r := by
    rw [rankSeq_sub_succ_eq_finrank_ker_inf_range, pow_zero, LinearMap.range_one, inf_top_eq, hker]
  have hδ_le : ∀ j, rankSeq f j - rankSeq f (j + 1) ≤ r := fun j ↦ (rankSeq_diff_antitone f (Nat.zero_le j)).trans_eq hδ0
  have hflat : ∀ j, j < L → rankSeq f j - rankSeq f (j + 1) = r := fun j hj ↦ by
    by_contra hne
    have hlt := Finset.sum_lt_sum (fun i _ ↦ hδ_le i) ⟨j, Finset.mem_range.mpr hj, lt_of_le_of_ne (hδ_le j) hne⟩
    have htele := rankSeq_sum_diff f 0 L; simp only [zero_add] at htele
    simp only [htele, Finset.sum_const, Finset.card_range, smul_eq_mul] at hlt; omega
  intro j hj; induction j with
  | zero => simpa using hsum
  | succ j ih =>
    have h1 := ih (by omega); have h2 := hflat j (by omega); have := rankSeq_succ_le f j
    have : (L - j) * r = (L - (j + 1)) * r + r := by rw [← add_one_mul, show L - (j + 1) + 1 = L - j by omega]
    omega

private lemma blockCount_of_rankSeq_two [FiniteDimensional K M] (f : Module.End K M)
    (k₁ s₁ k₂ s₂ : ℕ) (h : ∀ j, rankSeq f j = k₁ * (s₁ - j) + k₂ * (s₂ - j)) (c : ℕ) :
    blockCount f c = (if 0 < s₁ ∧ c = s₁ then k₁ else 0) + (if 0 < s₂ ∧ c = s₂ then k₂ else 0) := by
  have hstep : ∀ k s j, k * (s - j) - k * (s - (j + 1)) = if j < s then k else 0 := fun k s j ↦ by
    rw [← Nat.mul_sub_left_distrib]; split_ifs
    · rw [show s - j - (s - (j + 1)) = 1 by omega, mul_one]
    · rw [show s - j = 0 by omega, show s - (j + 1) = 0 by omega, Nat.sub_self, mul_zero]
  have hdiff : ∀ j, rankSeq f j - rankSeq f (j + 1) = (if j < s₁ then k₁ else 0) + (if j < s₂ then k₂ else 0) := fun j ↦ by
    rw [h j, h (j + 1)]; have := hstep k₁ s₁ j; have := hstep k₂ s₂ j
    have := Nat.mul_le_mul_left k₁ (show s₁ - (j + 1) ≤ s₁ - j by omega)
    have := Nat.mul_le_mul_left k₂ (show s₂ - (j + 1) ≤ s₂ - j by omega); omega
  rcases Nat.eq_zero_or_pos c with rfl | hc; · simp
  have h1 := hdiff (c - 1); rw [Nat.sub_add_cancel hc] at h1; rw [blockCount, h1, hdiff c]; split_ifs <;> omega

private noncomputable def invJ (K : Type*) [Field K] (m : ℕ) : Module.End K (Fin m → K) := (jordanEquiv K m).symm.toLinearMap
private noncomputable def conjHom (K : Type*) [Field K] (m n : ℕ) : Module.End K ((Fin m → K) →ₗ[K] (Fin n → K)) where
  toFun A := (jordanBlock K n).comp (A.comp (invJ K m))
  map_add' _ _ := LinearMap.ext fun _ ↦ by simp [map_add]
  map_smul' _ _ := LinearMap.ext fun _ ↦ by simp [map_smul]
private lemma exists_equiv_tensor_jordanBlock_conjHom (K : Type*) [Field K] (m n : ℕ) :
    ∃ e : ((Fin m → K) ⊗[K] (Fin n → K)) ≃ₗ[K] ((Fin m → K) →ₗ[K] (Fin n → K)),
      ∀ z, e (TensorProduct.map (jordanBlock K m) (jordanBlock K n) z) = conjHom K m n (e z) := by
  have hJi : jordanBlock K m * invJ K m = 1 := LinearMap.ext fun v ↦ (jordanEquiv K m).apply_symm_apply v
  have hiJ : invJ K m * jordanBlock K m = 1 := LinearMap.ext fun v ↦ (jordanEquiv K m).symm_apply_apply v
  have hinv_nil : (invJ K m - 1) ^ m = 0 := by
    have h1 : invJ K m - 1 = (-invJ K m) * (jordanBlock K m - 1) := by rw [mul_sub, neg_mul, hiJ, mul_one]; abel
    have hcomm : Commute (-invJ K m) (jordanBlock K m - 1) := by rw [Commute, SemiconjBy, mul_sub, sub_mul, neg_mul, mul_neg, hJi, hiJ]; abel
    rw [h1, hcomm.mul_pow, jordanBlock_sub_one, shift_pow_self, mul_zero]
  have hdual_u : IsUnipotent (invJ K m).dualMap := ⟨m, LinearMap.range_eq_bot.mp <| Submodule.finrank_eq_zero.mp <| by
    change rankSeq (invJ K m).dualMap m = 0; rw [rankSeq_dualMap, rankSeq, hinv_nil, LinearMap.range_zero, finrank_bot]⟩
  obtain ⟨eM, heM⟩ := exists_linearEquiv_of_blockCount_eq (isUnipotent_jordanBlock K m) hdual_u (fun c ↦ (blockCount_dual_inv_eq hJi hiJ c).symm)
  refine ⟨(TensorProduct.congr eM (LinearEquiv.refl K (Fin n → K))).trans (dualTensorHomEquiv K (Fin m → K) (Fin n → K)), fun z ↦ ?_⟩
  induction z using TensorProduct.inductionOn with
  | tmul u v =>
    refine LinearMap.ext fun x ↦ ?_
    simp only [LinearEquiv.trans_apply, TensorProduct.map_tmul, TensorProduct.congr_tmul, LinearEquiv.refl_apply, heM]
    change ((invJ K m).dualMap (eM u) x) • jordanBlock K n v = jordanBlock K n ((eM u (invJ K m x)) • v)
    rw [LinearMap.dualMap_apply, LinearMap.comp_apply, map_smul]
  | add _ _ ha hb => simp [map_add, ha, hb]

private def toepBasis (K : Type*) [Field K] (m n : ℕ) (d : Fin (min m n)) : (Fin m → K) →ₗ[K] (Fin n → K) :=
  LinearMap.pi fun i ↦ if h : i.1 + (m - 1 - d.1) < m then LinearMap.proj ⟨i.1 + (m - 1 - d.1), h⟩ else 0
private lemma toepBasis_apply (K : Type*) [Field K] (m n : ℕ) (d : Fin (min m n)) (v : Fin m → K) (i : Fin n) :
    toepBasis K m n d v i = if h : i.1 + (m - 1 - d.1) < m then v ⟨i.1 + (m - 1 - d.1), h⟩ else 0 := by
  by_cases h : i.1 + (m - 1 - d.1) < m <;> simp [toepBasis, h]
private lemma toepBasis_shift (K : Type*) [Field K] (m n : ℕ) (d : Fin (min m n)) (v : Fin m → K) :
    toepBasis K m n d (shift K m v) = shift K n (toepBasis K m n d v) := funext fun i ↦ by
  have hdm := lt_of_lt_of_le d.2 (min_le_left m n); have hdn := lt_of_lt_of_le d.2 (min_le_right m n)
  rw [toepBasis_apply, shift_apply_val]; by_cases h1 : i.1 + (m - 1 - d.1) + 1 < m
  · have h0 : i.1 + (m - 1 - d.1) < m := by omega
    have hn : i.1 + 1 < n := by omega
    have h2 : i.1 + 1 + (m - 1 - d.1) < m := by omega
    simp only [h0, hn, h1, h2, ↓reduceDIte, shift_apply_val, toepBasis_apply,
      show (⟨i.1 + (m - 1 - d.1) + 1, h1⟩ : Fin m) = ⟨i.1 + 1 + (m - 1 - d.1), h2⟩ from Fin.ext (by dsimp; omega)]
  · by_cases h0 : i.1 + (m - 1 - d.1) < m <;> by_cases hn : i.1 + 1 < n <;>
      simp [h0, hn, h1, shift_apply_val, toepBasis_apply, show ¬ i.1 + 1 + (m - 1 - d.1) < m by omega]
private lemma toepBasis_eLast (K : Type*) [Field K] {m n : ℕ} (hm : 0 < m) (d : Fin (min m n)) (i : Fin n) :
    toepBasis K m n d (Pi.single ⟨m - 1, by omega⟩ 1) i = if d.1 = i.1 then 1 else 0 := by
  have := lt_of_lt_of_le d.2 (min_le_left m n); rw [toepBasis_apply]; split_ifs with h1 h2
  · simp [show (⟨i.1 + (m - 1 - d.1), h1⟩ : Fin m) = ⟨m - 1, by omega⟩ from Fin.ext (by dsimp; omega)]
  · simp [Pi.single_eq_of_ne (show (⟨i.1 + (m - 1 - d.1), h1⟩ : Fin m) ≠ ⟨m - 1, by omega⟩ from
      fun h ↦ h2 (by have := congrArg Fin.val h; dsimp at this; omega))]
  · exfalso; omega
  · rfl
private def toepLin (K : Type*) [Field K] (m n : ℕ) : (Fin (min m n) → K) →ₗ[K] ((Fin m → K) →ₗ[K] (Fin n → K)) where
  toFun a := ∑ d : Fin (min m n), a d • toepBasis K m n d
  map_add' _ _ := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' _ _ := by simp [mul_smul, Finset.smul_sum]
private lemma toepLin_eLast (K : Type*) [Field K] {m n : ℕ} (hm : 0 < m) (a : Fin (min m n) → K) (i : Fin n) :
    toepLin K m n a (Pi.single ⟨m - 1, by omega⟩ 1) i = if h : i.1 < min m n then a ⟨i.1, h⟩ else 0 := by
  simp only [toepLin, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.sum_apply, LinearMap.smul_apply,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul, toepBasis_eLast K hm]
  split_ifs with hilt
  · rw [Finset.sum_eq_single ⟨i.1, hilt⟩ (fun d _ hne ↦ by simp [show d.1 ≠ i.1 from fun h ↦ hne (Fin.ext h)])
      (fun h ↦ absurd (Finset.mem_univ _) h)]; simp
  · exact Finset.sum_eq_zero fun d _ ↦ by simp [show d.1 ≠ i.1 from fun h ↦ hilt (h ▸ d.2)]
private lemma toepLin_injective (K : Type*) [Field K] (m n : ℕ) : Function.Injective (toepLin K m n) := by
  rw [injective_iff_map_eq_zero]; intro a ha; funext d
  have hm : 0 < m := lt_of_le_of_lt (Nat.zero_le _) (lt_of_lt_of_le d.2 (min_le_left m n))
  simpa [toepLin_eLast K hm, d.2] using
    congr_fun (LinearMap.congr_fun ha (Pi.single ⟨m - 1, by omega⟩ 1)) ⟨d.1, lt_of_lt_of_le d.2 (min_le_right m n)⟩
private lemma mem_ker_conjHom_iff_shift (K : Type*) [Field K] (m n : ℕ) (A : (Fin m → K) →ₗ[K] (Fin n → K)) :
    A ∈ LinearMap.ker (conjHom K m n - 1) ↔ ∀ v, A (shift K m v) = shift K n (A v) := by
  rw [LinearMap.mem_ker, LinearMap.sub_apply, Module.End.one_apply, sub_eq_zero]; constructor
  · intro hA v; have hJ := LinearMap.congr_fun hA (jordanBlock K m v)
    simp only [conjHom, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.comp_apply,
      show invJ K m (jordanBlock K m v) = v from (jordanEquiv K m).symm_apply_apply v,
      jordanBlock, LinearMap.add_apply, Module.End.one_apply, map_add] at hJ
    exact (add_left_cancel hJ).symm
  · intro hS; refine LinearMap.ext fun v ↦ ?_; change jordanBlock K n (A (invJ K m v)) = A v
    rw [show jordanBlock K n (A (invJ K m v)) = A (jordanBlock K m (invJ K m v)) by simp [jordanBlock, map_add, hS],
      show jordanBlock K m (invJ K m v) = v from (jordanEquiv K m).apply_symm_apply v]
private lemma ker_conjHom_eq_range_toepLin (K : Type*) [Field K] (m n : ℕ) :
    LinearMap.ker (conjHom K m n - 1) = LinearMap.range (toepLin K m n) := by
  ext A; rw [mem_ker_conjHom_iff_shift, LinearMap.mem_range]; constructor
  · intro hA_sh
    rcases Nat.eq_zero_or_pos m with rfl | hm_pos; · exact ⟨0, LinearMap.ext fun v ↦ by rw [Subsingleton.elim v 0, map_zero, map_zero]⟩
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos; · exact ⟨0, LinearMap.ext fun _ ↦ Subsingleton.elim _ _⟩
    let eLast : Fin m → K := Pi.single ⟨m - 1, by omega⟩ 1
    let a : Fin (min m n) → K := fun d ↦ A eLast ⟨d.1, lt_of_lt_of_le d.2 (min_le_right m n)⟩
    have hgen : ∀ j : Fin m, (shift K m ^ (m - 1 - j.1)) eLast = Pi.single j 1 := fun j ↦ funext fun i ↦ by
      rw [shift_pow_apply]; have := i.2; have := j.2; by_cases hij : i = j
      · subst hij; simp [show i.1 + (m - 1 - i.1) < m by omega, eLast,
          show (⟨i.1 + (m - 1 - i.1), by omega⟩ : Fin m) = ⟨m - 1, by omega⟩ from Fin.ext (by dsimp; omega)]
      · rw [Pi.single_eq_of_ne hij]; split_ifs with hlt
        · simp [eLast, Pi.single_eq_of_ne (show (⟨i.1 + (m - 1 - j.1), hlt⟩ : Fin m) ≠ ⟨m - 1, by omega⟩ from
            fun h ↦ hij (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)))]
        · rfl
    have hLast : toepLin K m n a eLast = A eLast := funext fun i ↦ by
      rw [toepLin_eLast K hm_pos]; split_ifs with hilt; · rfl
      have hmi : m ≤ i.1 := not_lt.mp fun h ↦ hilt (lt_min h i.2)
      have h0 := congr_fun (pow_intertwine A hA_sh m eLast) ⟨i.1 - m, by have := i.2; omega⟩
      rw [shift_pow_self, LinearMap.zero_apply, map_zero, Pi.zero_apply, shift_pow_apply] at h0
      have hlt : i.1 - m + m < n := by have := i.2; omega
      simpa [hlt, show (⟨i.1 - m + m, hlt⟩ : Fin n) = i from Fin.ext (by dsimp; omega)] using h0
    refine ⟨a, LinearMap.ext fun v ↦ ?_⟩
    have hv : v = ∑ j : Fin m, v j • Pi.single j (1 : K) := by funext j; simp [Finset.sum_apply, Pi.single_apply]
    have hT_sh : ∀ w, toepLin K m n a (shift K m w) = shift K n (toepLin K m n a w) := fun w ↦ by
      simp only [toepLin, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul, toepBasis_shift]
    rw [hv, map_sum, map_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, map_smul, ← hgen j, pow_intertwine _ hT_sh, pow_intertwine _ hA_sh, hLast]
  · rintro ⟨a, rfl⟩ v
    simp only [toepLin, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul, toepBasis_shift]
private lemma finrank_ker_tensor_jordanBlock_sub_one (K : Type*) [Field K] (m n : ℕ) :
    finrank K (LinearMap.ker (TensorProduct.map (jordanBlock K m) (jordanBlock K n) - 1)) = min m n := by
  obtain ⟨e, he⟩ := exists_equiv_tensor_jordanBlock_conjHom K m n
  have h1 := rankSeq_sub_succ_eq_finrank_ker_inf_range (TensorProduct.map (jordanBlock K m) (jordanBlock K n)) 0
  have h2 := rankSeq_sub_succ_eq_finrank_ker_inf_range (conjHom K m n) 0
  simp only [pow_zero, LinearMap.range_one, inf_top_eq] at h1 h2
  rw [← h1, rankSeq_conj _ _ e he 0, rankSeq_conj _ _ e he 1, h2, ker_conjHom_eq_range_toepLin,
    LinearMap.finrank_range_of_inj (toepLin_injective K m n), finrank_fin_fun]

private def embedFin (K : Type*) [Field K] {a b : ℕ} (_ : a ≤ b) : (Fin a → K) →ₗ[K] (Fin b → K) :=
  LinearMap.pi fun k ↦ if h : k.1 < a then LinearMap.proj ⟨k.1, h⟩ else 0
private lemma embedFin_jordanBlock (K : Type*) [Field K] {a b : ℕ} (hab : a ≤ b) (v : Fin a → K) :
    embedFin K hab (jordanBlock K a v) = jordanBlock K b (embedFin K hab v) := by
  have hsh : embedFin K hab (shift K a v) = shift K b (embedFin K hab v) := funext fun k ↦ by
    rw [shift_apply_val]; simp only [embedFin, LinearMap.pi_apply, LinearMap.proj_apply]
    by_cases h : k.1 < a <;> (simp only [h, ↓reduceDIte, shift_apply_val]; split_ifs <;> first | rfl | omega)
  simp [jordanBlock, map_add, hsh]
private lemma embedFin_tensor_inj {a b c : ℕ} (hab : a ≤ b) :
    Function.Injective (TensorProduct.map (embedFin K hab) (1 : Module.End K (Fin c → K))) := by
  let retr : (Fin b → K) →ₗ[K] (Fin a → K) := LinearMap.pi fun k ↦ LinearMap.proj ⟨k.1, by have := k.2; omega⟩
  exact Function.LeftInverse.injective (g := TensorProduct.map retr 1) fun z ↦ by
    induction z using TensorProduct.inductionOn with
    | tmul _ _ => simp only [TensorProduct.map_tmul, Module.End.one_apply]; congr 1; funext k; simp [retr, embedFin, k.2]
    | add _ _ hx hy => simp [map_add, hx, hy]
private lemma embedFin_tensor_pow {a b c : ℕ} (hab : a ≤ b) (j : ℕ) (z : (Fin a → K) ⊗[K] (Fin c → K)) :
    TensorProduct.map (embedFin K hab) (1 : Module.End K (Fin c → K)) (((TensorProduct.map (jordanBlock K a) (jordanBlock K c) - 1) ^ j) z) =
      ((TensorProduct.map (jordanBlock K b) (jordanBlock K c) - 1) ^ j) (TensorProduct.map (embedFin K hab) (1 : Module.End K (Fin c → K)) z) :=
  pow_intertwine (TensorProduct.map (embedFin K hab) (1 : Module.End K (Fin c → K))) (fun w ↦ by
    simp only [LinearMap.sub_apply, Module.End.one_apply, map_sub]; congr 1
    induction w using TensorProduct.inductionOn with
    | tmul _ _ => simp [embedFin_jordanBlock] | add _ _ hx hy => simp [map_add, hx, hy]) j z

private lemma rankSeq_tensor_jordanBlock_add_mul_prime_pow (p : ℕ) [Fact p.Prime] [CharP K p]
    {i a d b : ℕ} (hb : b ≤ p ^ i) (had : a * p ^ i ≤ d) (j : ℕ) :
    rankSeq (TensorProduct.map (jordanBlock K d) (jordanBlock K b)) (a * p ^ i + j) =
      rankSeq (TensorProduct.map (jordanBlock K (d - a * p ^ i)) (jordanBlock K b)) j := by
  set q := p ^ i; set L := a * q
  set u := TensorProduct.map (jordanBlock K d) (jordanBlock K b)
  set u' := TensorProduct.map (jordanBlock K (d - L)) (jordanBlock K b)
  have hq_pow : (u - 1) ^ q = TensorProduct.map (shift K d ^ q) 1 := by
    rw [sub_one_pow_prime_pow p u i, tensorMap_pow_aux, jordanBlock_pow_prime_pow p hb]
    refine TensorProduct.ext' fun x _ ↦ ?_
    simp only [LinearMap.sub_apply, TensorProduct.map_tmul, Module.End.one_apply, ← TensorProduct.sub_tmul]; congr 1
    have hq := sub_one_pow_prime_pow p (jordanBlock K d) i; rw [jordanBlock_sub_one] at hq; exact (LinearMap.congr_fun hq x).symm
  have hL_pow : (u - 1) ^ L = TensorProduct.map (shift K d ^ L) 1 := by
    rw [show L = q * a by ring, pow_mul, hq_pow, tensorMap_pow_aux, ← pow_mul, one_pow, mul_comm q a]
  let π₀ : (Fin d → K) →ₗ[K] (Fin (d - L) → K) := LinearMap.pi fun k ↦ LinearMap.proj ⟨k.1 + L, by have := k.2; omega⟩
  let sect₀ : (Fin (d - L) → K) →ₗ[K] (Fin d → K) :=
    LinearMap.pi fun m ↦ if h : L ≤ m.1 then LinearMap.proj ⟨m.1 - L, by have := m.2; omega⟩ else 0
  let ιT := TensorProduct.map (embedFin K (Nat.sub_le d L)) (1 : Module.End K (Fin b → K))
  let πT := TensorProduct.map π₀ (1 : Module.End K (Fin b → K))
  have hπT_surj : Function.Surjective πT := Function.RightInverse.surjective (g := TensorProduct.map sect₀ 1) fun z ↦ by
    induction z using TensorProduct.inductionOn with
    | tmul _ _ => simp only [πT, TensorProduct.map_tmul, Module.End.one_apply]; congr 1; funext k; simp [π₀, sect₀, Nat.le_add_left]
    | add _ _ hx hy => simp [map_add, hx, hy]
  have hfacT : (u - 1) ^ L = ιT.comp πT := by
    rw [hL_pow]; refine TensorProduct.ext' fun _ _ ↦ ?_
    simp only [LinearMap.comp_apply, ιT, πT, TensorProduct.map_tmul, Module.End.one_apply]; congr 1
    funext k; rw [shift_pow_apply]; simp only [embedFin, π₀, LinearMap.pi_apply, LinearMap.proj_apply]
    by_cases h : k.1 < d - L <;> simp [h, show k.1 + L < d ↔ k.1 < d - L by omega]
  have hιT_pow : ((u - 1) ^ j).comp ιT = ιT.comp ((u' - 1) ^ j) := LinearMap.ext fun z ↦ (embedFin_tensor_pow (Nat.sub_le d L) j z).symm
  rw [rankSeq, rankSeq, add_comm L j, pow_add, Module.End.mul_eq_comp, hfacT, ← LinearMap.comp_assoc, hιT_pow,
    LinearMap.comp_assoc, LinearMap.range_comp, LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr hπT_surj)]
  exact (Submodule.equivMapOfInjective ιT (embedFin_tensor_inj (Nat.sub_le d L)) _).symm.finrank_eq

private lemma rankSeq_tensor_jordanBlock_shift_two (p : ℕ) [Fact p.Prime] [CharP K p]
    {i a t b k₁ s₁ k₂ s₂ : ℕ} (hb : b ≤ p ^ i) (hbd : b ≤ a * p ^ i + t) (hk : k₁ + k₂ = b)
    (ht : ∀ j, rankSeq (TensorProduct.map (jordanBlock K t) (jordanBlock K b)) j = k₁ * (s₁ - j) + k₂ * (s₂ - j)) (j : ℕ) :
    rankSeq (TensorProduct.map (jordanBlock K (a * p ^ i + t)) (jordanBlock K b)) j =
      k₁ * (a * p ^ i + s₁ - j) + k₂ * (a * p ^ i + s₂ - j) := by
  set L := a * p ^ i; set u := TensorProduct.map (jordanBlock K (L + t)) (jordanBlock K b)
  have htail : ∀ r, rankSeq u (L + r) = k₁ * (s₁ - r) + k₂ * (s₂ - r) := fun r ↦ by
    have h1 := rankSeq_tensor_jordanBlock_add_mul_prime_pow (K := K) p hb (Nat.le_add_right L t) r
    rw [Nat.add_sub_cancel_left] at h1; rw [h1, ht r]
  by_cases hj : j ≤ L
  · have hker : finrank K (LinearMap.ker (u - 1)) = b := by rw [finrank_ker_tensor_jordanBlock_sub_one, Nat.min_eq_right hbd]
    have hr0 : rankSeq u 0 = L * b + rankSeq u L := by
      have h1 := rankSeq_tensor_jordanBlock_add_mul_prime_pow (K := K) p hb (Nat.le_add_right L t) 0
      rw [add_zero, Nat.add_sub_cancel_left] at h1
      rw [h1, rankSeq_zero, rankSeq_zero, Module.finrank_tensorProduct, Module.finrank_tensorProduct,
        finrank_fin_fun, finrank_fin_fun, finrank_fin_fun, add_mul]
    have hL0 := htail 0; rw [add_zero, Nat.sub_zero, Nat.sub_zero] at hL0
    rw [rankSeq_of_flat_prefix u L b hker hr0 j hj, hL0, ← hk,
      show L + s₁ - j = (L - j) + s₁ by omega, show L + s₂ - j = (L - j) + s₂ by omega]; ring
  · have h1 := htail (j - L); rw [Nat.add_sub_of_le (by omega : L ≤ j)] at h1
    rw [h1, show s₁ - (j - L) = L + s₁ - j by omega, show s₂ - (j - L) = L + s₂ - j by omega]

private lemma rankSeq_tensor_jordanBlock_prime_pow_zero (p : ℕ) [Fact p.Prime] [CharP K p]
    {i a b : ℕ} (ha : 1 ≤ a) (hb : b ≤ p ^ i) (j : ℕ) :
    rankSeq (TensorProduct.map (jordanBlock K (a * p ^ i)) (jordanBlock K b)) j = b * (a * p ^ i - j) + 0 * (0 - j) := by
  have h0 : ∀ r, rankSeq (TensorProduct.map (jordanBlock K 0) (jordanBlock K b)) r = b * (0 - r) + 0 * (0 - r) := fun r ↦ by
    have hle := rankSeq_antitone (TensorProduct.map (jordanBlock K 0) (jordanBlock K b)) (Nat.zero_le r)
    rw [rankSeq_zero, Module.finrank_tensorProduct, finrank_fin_fun, zero_mul] at hle; simp; omega
  simpa using rankSeq_tensor_jordanBlock_shift_two (K := K) p (t := 0) (k₁ := b) (s₁ := 0) (k₂ := 0) (s₂ := 0)
    hb (le_trans hb (Nat.le_mul_of_pos_left _ ha)) (add_zero b) h0 j

private lemma rankSeq_tensor_jordanBlock_sub_one (p : ℕ) [Fact p.Prime] [CharP K p]
    {i b : ℕ} (hi : 1 ≤ i) (hb1 : 1 ≤ b) (hbq : b ≤ p ^ i) (j : ℕ) :
    rankSeq (TensorProduct.map (jordanBlock K (p ^ i - 1)) (jordanBlock K b)) j =
      1 * (p ^ i - b - j) + (b - 1) * (p ^ i - j) := by
  have hp : p.Prime := Fact.out; set q := p ^ i
  have hq2 : 2 ≤ q := by have := Nat.pow_le_pow_right hp.pos hi; rw [pow_one] at this; have := hp.two_le; omega
  set fA := TensorProduct.map (jordanBlock K (q - 1)) (jordanBlock K b)
  set fF := TensorProduct.map (jordanBlock K q) (jordanBlock K b)
  by_cases hj : q ≤ j
  · have hA_pow := tensorMap_jordanBlock_sub_one_pow_prime_pow (K := K) p (show q - 1 ≤ q by omega) hbq
    rw [rankSeq, ← Nat.sub_add_cancel hj, pow_add, hA_pow, mul_zero, LinearMap.range_zero, finrank_bot,
      show q - b - j = 0 by omega, show q - j = 0 by omega]; simp
  set k := q - j
  have hdim : ∀ n, finrank K ((Fin n → K) ⊗[K] (Fin b → K)) = n * b := fun n ↦ by rw [Module.finrank_tensorProduct, finrank_fin_fun, finrank_fin_fun]
  let ι := TensorProduct.map (embedFin K (Nat.sub_le q 1)) (1 : Module.End K (Fin b → K))
  let π : ((Fin q → K) ⊗[K] (Fin b → K)) →ₗ[K] (Fin b → K) := (TensorProduct.lid K (Fin b → K)).toLinearMap.comp
    (TensorProduct.map (LinearMap.proj (R := K) (φ := fun _ : Fin q ↦ K) ⟨q - 1, by omega⟩) (1 : Module.End K (Fin b → K)))
  have hι_inj : Function.Injective ι := embedFin_tensor_inj (Nat.sub_le q 1)
  have hπ_surj : Function.Surjective π := fun y ↦ ⟨Pi.single ⟨q - 1, by omega⟩ 1 ⊗ₜ[K] y, by simp [π]⟩
  have hexact : LinearMap.range ι = LinearMap.ker π := Submodule.eq_of_le_of_finrank_eq
    (by rintro _ ⟨z, rfl⟩; rw [LinearMap.mem_ker]; induction z using TensorProduct.inductionOn with
      | tmul _ _ => simp [ι, π, embedFin] | add _ _ hx hy => simp [map_add, hx, hy])
    (by have hrn := LinearMap.finrank_range_add_finrank_ker π
        rw [LinearMap.range_eq_top.mpr hπ_surj, finrank_top, hdim, finrank_fin_fun] at hrn
        rw [LinearMap.finrank_range_of_inj hι_inj, hdim]
        have : (q - 1) * b + b = q * b := by rw [← add_one_mul, Nat.sub_add_cancel (by omega : 1 ≤ q)]
        omega)
  have hι_pow : ∀ t z, ι (((fA - 1) ^ t) z) = ((fF - 1) ^ t) (ι z) := embedFin_tensor_pow (Nat.sub_le q 1)
  have hπ_pow := pow_intertwine π fun z ↦ by
    simp only [LinearMap.sub_apply, Module.End.one_apply, map_sub]; congr 1
    induction z using TensorProduct.inductionOn with
    | tmul _ _ =>
      simp only [π, fF, LinearMap.comp_apply, TensorProduct.map_tmul, Module.End.one_apply,
        LinearMap.proj_apply, LinearEquiv.coe_toLinearMap, TensorProduct.lid_tmul, map_smul]
      congr 1; simp [jordanBlock, show ¬ (q - 1 + 1 < q) by omega]
    | add _ _ hx hy => simp [map_add, hx, hy]
  have hrF : ∀ t, rankSeq fF t = b * (q - t) := fun t ↦ by simpa [one_mul] using rankSeq_tensor_jordanBlock_prime_pow_zero (K := K) p le_rfl hbq t
  have hkerF : finrank K (LinearMap.ker ((fF - 1) ^ j)) = b * j := by
    have hrn := LinearMap.finrank_range_add_finrank_ker ((fF - 1) ^ j)
    change rankSeq fF j + _ = _ at hrn; rw [hrF j, hdim] at hrn
    have : b * (q - j) + b * j = q * b := by rw [← mul_add, Nat.sub_add_cancel (by omega : j ≤ q), mul_comm]
    omega
  have hkrF : LinearMap.range ((fF - 1) ^ k) = LinearMap.ker ((fF - 1) ^ j) := Submodule.eq_of_le_of_finrank_eq
    (fun _ ⟨x, hx⟩ ↦ hx ▸ by
      rw [LinearMap.mem_ker, ← Module.End.mul_apply, ← pow_add, show j + k = q by omega,
        tensorMap_jordanBlock_sub_one_pow_prime_pow p le_rfl hbq, LinearMap.zero_apply])
    (by change rankSeq fF k = _; rw [hrF k, hkerF, show q - k = j by omega])
  let ψ : LinearMap.range ((fF - 1) ^ k) →ₗ[K] (Fin b → K) := π.comp (LinearMap.range ((fF - 1) ^ k)).subtype
  have hrg_ψ : LinearMap.range ψ = LinearMap.range ((jordanBlock K b - 1) ^ k) := by
    ext y; exact ⟨fun ⟨⟨_, x, rfl⟩, hy⟩ ↦ ⟨π x, by rw [← hπ_pow k x]; exact hy⟩,
      fun ⟨w, hw⟩ ↦ let ⟨x, hx⟩ := hπ_surj w; ⟨⟨_, x, rfl⟩, by change π _ = _; rw [hπ_pow k x, hx]; exact hw⟩⟩
  have hker_ψ : Submodule.map (LinearMap.range ((fF - 1) ^ k)).subtype (LinearMap.ker ψ) =
      Submodule.map ι (LinearMap.ker ((fA - 1) ^ j)) := by
    ext z; simp only [Submodule.mem_map, LinearMap.mem_ker]; constructor
    · rintro ⟨⟨_, hz⟩, hπz, rfl⟩
      obtain ⟨a, ha⟩ := hexact.symm ▸ (LinearMap.mem_ker.mpr (hπz : π _ = 0))
      exact ⟨a, hι_inj (by rw [hι_pow j, ha, map_zero]; exact LinearMap.mem_ker.mp (hkrF ▸ hz)), ha⟩
    · rintro ⟨a, ha, rfl⟩
      have hz : ι a ∈ LinearMap.range ((fF - 1) ^ k) := hkrF.symm ▸ LinearMap.mem_ker.mpr (by rw [← hι_pow j, ha, map_zero])
      exact ⟨⟨ι a, hz⟩, LinearMap.mem_ker.mp (hexact ▸ (⟨a, rfl⟩ : ι a ∈ LinearMap.range ι)), rfl⟩
  have hrn_ψ := LinearMap.finrank_range_add_finrank_ker ψ
  rw [hrg_ψ, (Submodule.equivMapOfInjective (LinearMap.range ((fF - 1) ^ k)).subtype Subtype.val_injective _).finrank_eq,
    hker_ψ, (Submodule.equivMapOfInjective ι hι_inj _).symm.finrank_eq] at hrn_ψ
  change rankSeq (jordanBlock K b) k + _ = rankSeq fF k at hrn_ψ
  rw [rankSeq_jordanBlock, hrF k, show q - k = j by omega] at hrn_ψ
  have hrnA := LinearMap.finrank_range_add_finrank_ker ((fA - 1) ^ j)
  change rankSeq fA j + _ = _ at hrnA; rw [hdim] at hrnA
  have h1 : (q - 1) * b + b = q * b := by rw [← add_one_mul, Nat.sub_add_cancel (by omega : 1 ≤ q)]
  have h2 : (b - 1) * k + k = b * k := by rw [← add_one_mul, Nat.sub_add_cancel hb1]
  have h3 : b * j + b * k = q * b := by rw [← mul_add, show j + k = q by omega, mul_comm]
  omega

private lemma blockCount_tensor_jordanBlock_mul_add_one (p : ℕ) [Fact p.Prime] [CharP K p]
    {i a b : ℕ} (ha : 1 ≤ a) (hb1 : 1 ≤ b) (hbq : b ≤ p ^ i) (m : ℕ) :
    blockCount (TensorProduct.map (jordanBlock K (a * p ^ i + 1)) (jordanBlock K b)) m =
      (if m = a * p ^ i + b then 1 else 0) + (if m = a * p ^ i then b - 1 else 0) := by
  have hL : 0 < a * p ^ i := Nat.mul_pos ha (pow_pos (Fact.out : p.Prime).pos i)
  have h1 : ∀ j, rankSeq (TensorProduct.map (jordanBlock K 1) (jordanBlock K b)) j = 1 * (b - j) + (b - 1) * (0 - j) := fun j ↦ by
    rw [rankSeq_conj _ (jordanBlock K b)
      ((TensorProduct.congr (LinearEquiv.funUnique (Fin 1) K K) (LinearEquiv.refl K _)).trans (TensorProduct.lid K _))
      (fun z ↦ by induction z using TensorProduct.inductionOn with
        | tmul _ _ => simp [jordanBlock_one, map_smul] | add _ _ hx hy => simp [map_add, hx, hy]) j, rankSeq_jordanBlock]; simp
  simpa [hL, show 0 < a * p ^ i + b by omega] using
    blockCount_of_rankSeq_two _ 1 (a * p ^ i + b) (b - 1) (a * p ^ i + 0)
      (rankSeq_tensor_jordanBlock_shift_two (K := K) p (i := i) (a := a) (t := 1) (b := b)
        (k₁ := 1) (s₁ := b) (k₂ := b - 1) (s₂ := 0) hbq (by nlinarith) (by omega) h1) m

end PrivateHelpers

public section

variable {K M N P : Type*} [Field K]
variable [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N] [AddCommGroup P] [Module K P]

/-! ### 1. Tensor difference operator and prime-power nilpotency -/

/-- The nilpotent tensor difference `((1 + DM) ⊗ (1 + DN)) - 1` on `M ⊗[K] N`. -/
@[expose] def tensorDiff (DM : Module.End K M) (DN : Module.End K N) : Module.End K (M ⊗[K] N) :=
  TensorProduct.map (1 + DM) (1 + DN) - 1

theorem tensorMap_pow (f : Module.End K M) (g : Module.End K N) (k : ℕ) :
    (TensorProduct.map f g) ^ k = TensorProduct.map (f ^ k) (g ^ k) := tensorMap_pow_aux f g k

theorem one_add_tensorDiff (DM : Module.End K M) (DN : Module.End K N) :
    1 + tensorDiff DM DN = TensorProduct.map (1 + DM) (1 + DN) := by simp [tensorDiff]

theorem tensorDiff_pow_prime (p : ℕ) [Fact p.Prime] [CharP K p]
    {DM : Module.End K M} {DN : Module.End K N} (hDM : DM ^ p = 0) (hDN : DN ^ p = 0) :
    tensorDiff DM DN ^ p = 0 := by
  have h1 : ∀ {V : Type*} [AddCommGroup V] [Module K V] {D : Module.End K V}, D ^ p = 0 → (1 + D) ^ p = 1 :=
    fun hD ↦ sub_eq_zero.mp ((by simpa [pow_one] using (sub_one_pow_prime_pow p (1 + _) 1).symm).trans hD)
  have hpow : (TensorProduct.map (1 + DM) (1 + DN)) ^ p = 1 := by
    rw [tensorMap_pow, h1 hDM, h1 hDN]; exact TensorProduct.ext' fun _ _ ↦ by simp
  have h := sub_one_pow_prime_pow p (TensorProduct.map (1 + DM) (1 + DN)) 1
  simp only [pow_one] at h; rw [tensorDiff, h, hpow, sub_self]

theorem tensorMap_sub_one_pow_prime (p : ℕ) [Fact p.Prime] [CharP K p]
    {u : Module.End K M} {v : Module.End K N} (hu : (u - 1) ^ p = 0) (hv : (v - 1) ^ p = 0) :
    (TensorProduct.map u v - 1) ^ p = 0 := by
  have h1 := one_add_tensorDiff (u - 1) (v - 1); simp only [add_sub_cancel] at h1
  rw [show TensorProduct.map u v - 1 = tensorDiff (u - 1) (v - 1) by rw [← h1, add_sub_cancel_left]]
  exact tensorDiff_pow_prime p hu hv

theorem commute_tensorDiff_tensorMap {DM xM : Module.End K M} {DN xN : Module.End K N}
    (hM : Commute DM xM) (hN : Commute DN xN) : Commute (tensorDiff DM DN) (TensorProduct.map xM xN) :=
  TensorProduct.ext' fun m n ↦ by
    have hm := LinearMap.congr_fun hM.eq m; have hn := LinearMap.congr_fun hN.eq n
    simp only [Module.End.mul_apply] at hm hn ⊢
    simp only [tensorDiff, LinearMap.sub_apply, Module.End.one_apply, TensorProduct.map_tmul, LinearMap.add_apply, map_sub, map_add, hm, hn]

/-! ### 2. Unit Jordan block `J_1` and tensor associativity -/

theorem blockCount_tensor_jordanBlock_one_right [FiniteDimensional K M] (f : Module.End K M) (d : ℕ) :
    blockCount (TensorProduct.map f (jordanBlock K 1)) d = blockCount f d := by
  rw [jordanBlock_one, blockCount_tensor_id_right, finrank_fin_fun, one_mul]

theorem blockCount_tensor_jordanBlock_one_left [FiniteDimensional K N] (g : Module.End K N) (d : ℕ) :
    blockCount (TensorProduct.map (jordanBlock K 1) g) d = blockCount g d := by
  rw [jordanBlock_one, blockCount_tensor_id_left, finrank_fin_fun, one_mul]

theorem blockCount_tensor_assoc [FiniteDimensional K M] [FiniteDimensional K N] [FiniteDimensional K P]
    (f : Module.End K M) (g : Module.End K N) (h : Module.End K P) (d : ℕ) :
    blockCount (TensorProduct.map f (TensorProduct.map g h)) d = blockCount (TensorProduct.map (TensorProduct.map f g) h) d :=
  blockCount_conj _ _ (TensorProduct.assoc K M N P).symm (fun z ↦ by
    induction z using TensorProduct.inductionOn with
    | tmul _ yz => induction yz using TensorProduct.inductionOn with
      | tmul _ _ => simp | add _ _ hu hv => simp only [TensorProduct.tmul_add, map_add] at hu hv ⊢; rw [hu, hv]
    | add _ _ hu hv => simp [map_add, hu, hv]) d

/-! ### 3. Prime-power blocks, `I_p` tensor ideal, and free absorption -/

/-- For `q = p^i` and `g ^ q = 1` (e.g. `J_m` for `m ≤ p^i`), `J_q ⊗ g ≅ (finrank K M) · J_q`. -/
theorem blockCount_tensor_jordanBlock_prime_pow (p : ℕ) [Fact p.Prime] [CharP K p] [FiniteDimensional K M]
    (i : ℕ) {g : Module.End K M} (hg : g ^ (p ^ i) = 1) (c : ℕ) :
    blockCount (TensorProduct.map (jordanBlock K (p ^ i)) g) c = if c = p ^ i then finrank K M else 0 := by
  obtain ⟨k, a, e, ha, he, _⟩ := exists_piMap_jordanBlock_of_pow_eq_zero
    (by rw [sub_one_pow_prime_pow p g i, hg, sub_self] : (g - 1) ^ (p ^ i) = 0)
  rw [blockCount_tensor_conj (LinearEquiv.refl K _) (fun _ ↦ rfl) e he c, blockCount_tensor_piMap_right]
  have hterm : ∀ j : Fin k, blockCount (TensorProduct.map (jordanBlock K (p ^ i)) (jordanBlock K (a j))) c = if c = p ^ i then a j else 0 := fun j ↦ by
    simpa [one_mul, pow_pos (Fact.out : p.Prime).pos i] using blockCount_of_rankSeq_two _ (a j) (p ^ i) 0 0
      (fun t ↦ by simpa [one_mul] using rankSeq_tensor_jordanBlock_prime_pow_zero (K := K) p le_rfl (ha j).2 t) c
  simp_rw [hterm]; split_ifs
  · rw [e.finrank_eq, Module.finrank_pi_fintype]; exact Finset.sum_congr rfl fun _ _ ↦ (finrank_fin_fun K).symm
  · simp

/-- Free tensor absorption (right): `f ⊗ g` is free of rank `blockCount g (p^k) * finrank K M`. -/
theorem blockCount_tensor_of_free_right [FiniteDimensional K M] [FiniteDimensional K N]
    (p : ℕ) [Fact p.Prime] [CharP K p] (k : ℕ) (f : Module.End K M) (hf : f ^ (p ^ k) = 1)
    (g : Module.End K N) (hg : (g - 1) ^ (p ^ k) = 0) (hfree : ∀ c, c ≠ p ^ k → blockCount g c = 0) (c : ℕ) :
    blockCount (TensorProduct.map f g) c = if c = p ^ k then blockCount g (p ^ k) * finrank K M else 0 := by
  obtain ⟨m, a, e, ha, he, hcard⟩ := exists_piMap_jordanBlock_of_pow_eq_zero hg
  have ha_eq : ∀ j : Fin m, a j = p ^ k := fun j ↦ by
    by_contra hne; have h0 := hfree (a j) hne; rw [hcard (a j) (ha j).1] at h0
    have := Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, rfl⟩⟩; omega
  have hm_eq : m = blockCount g (p ^ k) := by rw [hcard (p ^ k) (pow_pos (Fact.out : p.Prime).pos k)]; simp [ha_eq]
  rw [blockCount_tensor_conj (LinearEquiv.refl K M) (fun _ ↦ rfl) e he c, blockCount_tensor_piMap_right]
  have hterm : ∀ j : Fin m, blockCount (TensorProduct.map f (jordanBlock K (a j))) c = if c = p ^ k then finrank K M else 0 :=
    fun j ↦ by rw [ha_eq j, blockCount_tensor_comm, blockCount_tensor_jordanBlock_prime_pow p k hf c]
  simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, hm_eq]; split_ifs <;> simp

/-- Free tensor absorption (left): symmetric form of `blockCount_tensor_of_free_right`. -/
theorem blockCount_tensor_of_free_left [FiniteDimensional K M] [FiniteDimensional K N]
    (p : ℕ) [Fact p.Prime] [CharP K p] (k : ℕ) (f : Module.End K M) (hf : (f - 1) ^ (p ^ k) = 0)
    (hfree : ∀ c, c ≠ p ^ k → blockCount f c = 0) (g : Module.End K N) (hg : g ^ (p ^ k) = 1) (c : ℕ) :
    blockCount (TensorProduct.map f g) c = if c = p ^ k then blockCount f (p ^ k) * finrank K N else 0 := by
  rw [blockCount_tensor_comm]; exact blockCount_tensor_of_free_right p k g hg f hf hfree c

/-- For any unipotent `f` in char `p`, `f ⊗ J_p ∈ I_p` and `blockCount (f ⊗ J_p) (p * m) = blockCount (f ^ p) m`. -/
theorem blockCount_tensor_jordanBlock_prime (p : ℕ) [Fact p.Prime] [CharP K p] [FiniteDimensional K M]
    {f : Module.End K M} (hf : IsUnipotent f) :
    InIp p (TensorProduct.map f (jordanBlock K p)) ∧
      ∀ m, 1 ≤ m → blockCount (TensorProduct.map f (jordanBlock K p)) (p * m) = blockCount (f ^ p) m := by
  have hp : p.Prime := Fact.out
  have hJ : ∀ d, InIp p (TensorProduct.map (jordanBlock K d) (jordanBlock K p)) ∧
      ∀ m, 1 ≤ m → blockCount (TensorProduct.map (jordanBlock K d) (jordanBlock K p)) (p * m) = blockCount (jordanBlock K d ^ p) m := fun d ↦ by
    set q := d / p; set r := d % p; have hrlt : r < p := Nat.mod_lt d hp.pos
    have hd_eq : q * p + r = d := by rw [mul_comm, Nat.div_add_mod]
    have hrp : ∀ j, rankSeq (TensorProduct.map (jordanBlock K r) (jordanBlock K p)) j = r * (p - j) + (p - r) * (0 - j) := fun j ↦ by
      rw [rankSeq_tensor_comm]; simpa [one_mul, pow_one] using rankSeq_tensor_jordanBlock_prime_pow_zero (K := K) p (i := 1) le_rfl (by simpa using hrlt.le) j
    have hsh : ∀ j, rankSeq (TensorProduct.map (jordanBlock K d) (jordanBlock K p)) j = r * ((q + 1) * p - j) + (p - r) * (q * p - j) := fun j ↦ by
      rcases Nat.eq_zero_or_pos q with hq0 | hq_pos
      · simpa [hq0, show d = r by omega] using hrp j
      · simpa [pow_one, hd_eq, add_mul, one_mul, add_zero] using
          rankSeq_tensor_jordanBlock_shift_two (K := K) p (i := 1) (a := q) (t := r) (b := p)
            (k₁ := r) (s₁ := p) (k₂ := p - r) (s₂ := 0) (by simp) (by rw [pow_one]; nlinarith [hp.pos]) (Nat.add_sub_of_le hrlt.le) hrp j
    have hbc := blockCount_of_rankSeq_two _ r ((q + 1) * p) (p - r) (q * p) hsh
    refine ⟨fun c hc ↦ by rw [hbc c]; simp [show c ≠ (q + 1) * p from fun h ↦ hc (h ▸ dvd_mul_left p _),
      show c ≠ q * p from fun h ↦ hc (h ▸ dvd_mul_left p _)], fun m hm ↦ ?_⟩
    rw [hbc (p * m), blockCount_jordanBlock_pow_prime p d hm]
    simp [Nat.mul_pos (Nat.succ_pos q) hp.pos,
      show p * m = (q + 1) * p ↔ m = q + 1 from ⟨fun h ↦ by nlinarith [hp.pos], fun h ↦ by rw [h]; ring⟩,
      show (0 < q * p ∧ p * m = q * p) ↔ m = q from ⟨fun ⟨_, h⟩ ↦ by nlinarith [hp.pos], fun h ↦ ⟨by rw [← h]; exact Nat.mul_pos hm hp.pos, by rw [h]; ring⟩⟩]
  obtain ⟨k, a, e, _, he, _⟩ := exists_piMap_jordanBlock hf
  have he_p : ∀ t x, e ((f ^ t) x) = LinearMap.piMap (fun i ↦ jordanBlock K (a i) ^ t) (e x) := fun t ↦ by
    induction t with | zero => intro _; rfl | succ t ih => intro x; rw [pow_succ', Module.End.mul_apply, he, ih]; funext i; simp [pow_succ']
  refine ⟨fun c hc ↦ ?_, fun m hm ↦ ?_⟩
  · rw [blockCount_tensor_conj e he (LinearEquiv.refl K _) (fun _ ↦ rfl) c, blockCount_tensor_piMap_left]; exact Finset.sum_eq_zero fun i _ ↦ (hJ (a i)).1 c hc
  · rw [blockCount_tensor_conj e he (LinearEquiv.refl K _) (fun _ ↦ rfl), blockCount_tensor_piMap_left,
      blockCount_conj _ _ e (he_p p), blockCount_piMap]; exact Finset.sum_congr rfl fun i _ ↦ (hJ (a i)).2 m hm

/-- In characteristic `p`, tensoring any unipotent operator with `J_p` lies in `I_p`. -/
theorem inIp_tensor_jordanBlock_prime (p : ℕ) [Fact p.Prime] [CharP K p] [FiniteDimensional K M] {f : Module.End K M} (hf : IsUnipotent f) :
    InIp p (TensorProduct.map f (jordanBlock K p)) := (blockCount_tensor_jordanBlock_prime p hf).1

/-- Two-sided tensor ideal `I_p` (right): if `f, g` are unipotent and `g ∈ I_p`, then `f ⊗ g ∈ I_p`. -/
theorem inIp_tensor_right (p : ℕ) [Fact p.Prime] [CharP K p] [FiniteDimensional K M] [FiniteDimensional K N]
    {f : Module.End K M} {g : Module.End K N} (hf : IsUnipotent f) (hg : IsUnipotent g) (hgIp : InIp p g) :
    InIp p (TensorProduct.map f g) := by
  have hp : p.Prime := Fact.out
  obtain ⟨k, a, eg, hpos, heg, hcard⟩ := exists_piMap_jordanBlock hg
  have hg_abs : ∀ d, blockCount (TensorProduct.map g (jordanBlock K p)) d = blockCount (LinearMap.piMap fun _ : Fin p ↦ g) d := fun d ↦ by
    rw [blockCount_tensor_conj eg heg (LinearEquiv.refl K _) (fun _ ↦ rfl) d, blockCount_tensor_piMap_left,
      blockCount_piMap, Finset.sum_const, Finset.card_fin, smul_eq_mul, blockCount_conj _ _ eg heg d, blockCount_piMap, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hdvd : p ∣ a i := by
      by_contra hnd; have h0 := hgIp (a i) hnd; rw [hcard (a i) (hpos i)] at h0
      have := Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩⟩; omega
    obtain ⟨m, hm⟩ := hdvd; have hm1 : 1 ≤ m := by have := hpos i; rw [hm] at this; nlinarith [hp.pos]
    rw [show a i = m * p by rw [hm, mul_comm], blockCount_jordanBlock K (Nat.mul_pos hm1 hp.pos) d,
      blockCount_of_rankSeq_two _ p (m * p) 0 0 (fun t ↦ by simpa [pow_one] using rankSeq_tensor_jordanBlock_prime_pow_zero (K := K) p (i := 1) hm1 (by simp) t) d]
    by_cases hdm : d = m * p <;> simp [hdm, Nat.mul_pos hm1 hp.pos]
  intro c hc
  have hmul : p * blockCount (TensorProduct.map f g) c = 0 := by
    calc p * blockCount (TensorProduct.map f g) c
        = blockCount (TensorProduct.map f (LinearMap.piMap fun _ : Fin p ↦ g)) c := by rw [blockCount_tensor_piMap_right]; simp
      _ = blockCount (TensorProduct.map f (TensorProduct.map g (jordanBlock K p))) c :=
            blockCount_tensor_congr hf hf (isUnipotent_piMap fun _ ↦ hg) (isUnipotent_tensorMap hg (isUnipotent_jordanBlock K p))
              (fun _ ↦ rfl) (fun d ↦ (hg_abs d).symm) c
      _ = blockCount (TensorProduct.map (TensorProduct.map f g) (jordanBlock K p)) c := blockCount_tensor_assoc f g _ c
      _ = 0 := inIp_tensor_jordanBlock_prime p (isUnipotent_tensorMap hf hg) c hc
  exact (Nat.mul_eq_zero.mp hmul).resolve_left hp.ne_zero

/-- Two-sided tensor ideal `I_p` (left): if `f, g` are unipotent and `f ∈ I_p`, then `f ⊗ g ∈ I_p`. -/
theorem inIp_tensor_left (p : ℕ) [Fact p.Prime] [CharP K p] [FiniteDimensional K M] [FiniteDimensional K N]
    {f : Module.End K M} {g : Module.End K N} (hf : IsUnipotent f) (hg : IsUnipotent g) (hfIp : InIp p f) :
    InIp p (TensorProduct.map f g) := fun c hc ↦ by rw [blockCount_tensor_comm]; exact inIp_tensor_right p hg hf hfIp c hc

/-! ### 4. General `J_2 ⊗ J_d` Clebsch–Gordan decomposition -/

/-- General `J_2 ⊗ J_d` decomposition in char `p` (`d ≥ 1`): `2·J_d` if `p ∣ d`, else `J_{d+1} ⊕ J_{d-1}`. -/
theorem blockCount_tensor_jordanBlock_two (p : ℕ) [Fact p.Prime] [CharP K p] {d : ℕ} (hd : 1 ≤ d) (c : ℕ) :
    blockCount (TensorProduct.map (jordanBlock K 2) (jordanBlock K d)) c =
      if p ∣ d then (if c = d then 2 else 0)
      else (if c = d + 1 then 1 else 0) + (if 2 ≤ d ∧ c = d - 1 then 1 else 0) := by
  have hp : p.Prime := Fact.out
  by_cases hd1 : d = 1
  · subst hd1; rw [blockCount_tensor_jordanBlock_one_right, blockCount_jordanBlock K (by decide : 0 < 2) c]; simp [hp.not_dvd_one]
  by_cases hdvd : p ∣ d
  · simp only [hdvd, ↓reduceIte]; rcases hdvd with ⟨q, rfl⟩; have hq : 1 ≤ q := by nlinarith [hp.pos]
    rw [blockCount_tensor_comm, mul_comm p q]
    simpa [pow_one, Nat.mul_pos hq hp.pos] using blockCount_of_rankSeq_two _ 2 (q * p) 0 0
      (fun j ↦ by simpa [pow_one] using rankSeq_tensor_jordanBlock_prime_pow_zero (K := K) p (i := 1) hq (by simpa using hp.two_le) j) c
  have hd2 : 2 ≤ d := by omega
  simp only [hdvd, ↓reduceIte, hd2, true_and]
  set u := TensorProduct.map (jordanBlock K 2) (jordanBlock K d); set N := u - 1; set β := shift K d
  let e0 : Fin 2 → K := Pi.single 0 1; let e1 : Fin 2 → K := Pi.single 1 1
  have hv2 : ∀ v : Fin 2 → K, v = v 0 • e0 + v 1 • e1 := fun v ↦ by ext i; fin_cases i <;> simp [e0, e1]
  have hJ0 : jordanBlock K 2 e0 = e0 := funext fun i ↦ by fin_cases i <;> simp [jordanBlock, e0, Pi.single_apply, Fin.ext_iff]
  have hJ1 : jordanBlock K 2 e1 = e1 + e0 := funext fun i ↦ by fin_cases i <;> simp [jordanBlock, e0, e1, Pi.single_apply, Fin.ext_iff]
  have hN0 : ∀ x, N (e0 ⊗ₜ[K] x) = e0 ⊗ₜ[K] (β x) := fun x ↦ by
    change jordanBlock K 2 e0 ⊗ₜ[K] jordanBlock K d x - e0 ⊗ₜ[K] x = _; rw [hJ0]; simp [jordanBlock, TensorProduct.tmul_add]
  have hN1 : ∀ x, N (e1 ⊗ₜ[K] x) = e1 ⊗ₜ[K] (β x) + e0 ⊗ₜ[K] (x + β x) := fun x ↦ by
    change jordanBlock K 2 e1 ⊗ₜ[K] jordanBlock K d x - e1 ⊗ₜ[K] x = _
    rw [hJ1, TensorProduct.add_tmul]; simp only [jordanBlock, LinearMap.add_apply, Module.End.one_apply, TensorProduct.tmul_add]; abel
  have hβs : ∀ t x, β ((β ^ t) x) = (β ^ (t + 1)) x := fun t x ↦ by rw [pow_succ', Module.End.mul_apply]
  have hN_pow : ∀ k, 1 ≤ k → ∀ x, (N ^ k) (e0 ⊗ₜ[K] x) = e0 ⊗ₜ[K] ((β ^ k) x) ∧
      (N ^ k) (e1 ⊗ₜ[K] x) = e1 ⊗ₜ[K] ((β ^ k) x) + e0 ⊗ₜ[K] ((k : K) • ((β ^ (k - 1)) x) + (k : K) • ((β ^ k) x)) := fun k ↦ by
    induction k with | zero => intro h; omega | succ k ih =>
      intro _ x; rcases Nat.eq_zero_or_pos k with rfl | hk; · simp [hN0, hN1]
      obtain ⟨h0, h1⟩ := ih hk x
      refine ⟨by rw [pow_succ', Module.End.mul_apply, h0, hN0, hβs], ?_⟩
      rw [pow_succ', Module.End.mul_apply, h1, map_add, hN1, hN0]
      simp only [map_add, map_smul, hβs, Nat.add_sub_cancel, Nat.sub_add_cancel hk, Nat.cast_succ, add_smul, one_smul, TensorProduct.tmul_add]; abel
  have hNd : ∀ x, (N ^ d) (e0 ⊗ₜ[K] x) = 0 ∧ (N ^ d) (e1 ⊗ₜ[K] x) = e0 ⊗ₜ[K] ((d : K) • ((β ^ (d - 1)) x)) := fun x ↦ by
    obtain ⟨h0, h1⟩ := hN_pow d hd x; rw [shift_pow_self] at h0 h1; simpa using And.intro h0 h1
  have hNd1 : N ^ (d + 1) = 0 := LinearMap.ext fun z ↦ by
    induction z using TensorProduct.inductionOn with
    | tmul v x =>
      rw [hv2 v, TensorProduct.add_tmul, ← TensorProduct.smul_tmul', ← TensorProduct.smul_tmul', map_add, map_smul, map_smul]
      simp only [pow_succ', Module.End.mul_apply, (hNd x).1, (hNd x).2, map_zero, hN0, map_smul, hβs, Nat.sub_add_cancel hd, shift_pow_self]; simp
    | add _ _ ha hb => simp [map_add, ha, hb]
  have hd_ne : (d : K) ≠ 0 := fun h0 ↦ hdvd ((CharP.cast_eq_zero_iff K p d).mp h0)
  have hβtop : ∀ y : Fin d → K, (β ^ (d - 1)) y = y ⟨d - 1, by omega⟩ • Pi.single ⟨0, by omega⟩ 1 := fun y ↦ funext fun i ↦ by
    rw [shift_pow_apply]; by_cases hi0 : i = ⟨0, by omega⟩
    · subst hi0; simp [show 0 + (d - 1) < d by omega, show (⟨0 + (d - 1), by omega⟩ : Fin d) = ⟨d - 1, by omega⟩ from Fin.ext (by dsimp; omega)]
    · have : i.1 ≠ 0 := fun h ↦ hi0 (Fin.ext h); simp [show ¬ i.1 + (d - 1) < d by omega, Pi.single_eq_of_ne hi0]
  let z0 : (Fin 2 → K) ⊗[K] (Fin d → K) := e0 ⊗ₜ[K] Pi.single ⟨0, by omega⟩ 1
  let φ : (Fin 2 → K) ⊗[K] (Fin d → K) →ₗ[K] K := (TensorProduct.lid K K).toLinearMap.comp
    (TensorProduct.map (LinearMap.proj (R := K) (φ := fun _ : Fin 2 ↦ K) 0) (LinearMap.proj (R := K) (φ := fun _ : Fin d ↦ K) ⟨0, by omega⟩))
  have hrd : rankSeq u d = 1 := by
    have hle1 : rankSeq u d ≤ 1 := (Submodule.finrank_mono (by
      rintro _ ⟨z, rfl⟩; induction z using TensorProduct.inductionOn with
      | tmul v x =>
        rw [hv2 v, TensorProduct.add_tmul, ← TensorProduct.smul_tmul', ← TensorProduct.smul_tmul', map_add, map_smul, map_smul,
          (hNd x).1, (hNd x).2, smul_zero, zero_add, hβtop, smul_smul, TensorProduct.tmul_smul, smul_smul]
        exact Submodule.mem_span_singleton.mpr ⟨_, rfl⟩
      | add _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb : LinearMap.range (N ^ d) ≤ Submodule.span K {z0})).trans_eq
      (finrank_span_singleton fun h ↦ by have := congrArg φ h; simp [φ, z0, e0] at this)
    have hne0 : rankSeq u d ≠ 0 := fun h0 ↦ hd_ne <| by
      have hzero := LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp h0)
      simpa [(hNd _).2, hβtop, TensorProduct.tmul_smul, φ, e0] using
        congrArg φ (LinearMap.congr_fun hzero (e1 ⊗ₜ[K] Pi.single ⟨d - 1, by omega⟩ 1))
    omega
  have hge1 : ∀ k, d + 1 ≤ k → rankSeq u k = 0 := fun k hk ↦ by
    rw [rankSeq, ← Nat.sub_add_cancel hk, pow_add, show (u - 1) ^ (d + 1) = 0 from hNd1, mul_zero, LinearMap.range_zero, finrank_bot]
  have hker : finrank K (LinearMap.ker (u - 1)) = 2 := by rw [finrank_ker_tensor_jordanBlock_sub_one, Nat.min_eq_left hd2]
  have hr0 : rankSeq u 0 = 2 * d := by rw [rankSeq_zero, Module.finrank_tensorProduct, finrank_fin_fun, finrank_fin_fun]
  have hrdm1 : rankSeq u (d - 1) = 2 := by
    have hanti := rankSeq_diff_antitone u
    have h0 : rankSeq u 0 - rankSeq u 1 = 2 := by rw [rankSeq_sub_succ_eq_finrank_ker_inf_range, pow_zero, LinearMap.range_one, inf_top_eq, hker]
    have h1 : 1 ≤ rankSeq u (d - 1) - 1 := by simpa [hrd, hge1 (d + 1) le_rfl] using rankSeq_convex u hd
    have h2 : rankSeq u (d - 1) - 1 ≤ 2 := by simpa [Nat.sub_add_cancel hd, hrd] using (hanti (Nat.zero_le (d - 1))).trans_eq h0
    have hne : rankSeq u (d - 1) - 1 ≠ 2 := fun h ↦ by
      have hs := rankSeq_sum_diff u 0 d; simp only [zero_add] at hs
      rw [Finset.sum_congr rfl fun j hj ↦ le_antisymm ((hanti (Nat.zero_le j)).trans_eq h0)
        (by have := hanti (show j ≤ d - 1 by have := Finset.mem_range.mp hj; omega); rwa [Nat.sub_add_cancel hd, hrd, h] at this),
        Finset.sum_const, Finset.card_range, smul_eq_mul, hr0, hrd] at hs; omega
    omega
  have hflat := rankSeq_of_flat_prefix u (d - 1) 2 hker (by rw [hr0, hrdm1]; omega)
  simpa [show 0 < d + 1 by omega, show 0 < d - 1 by omega] using
    blockCount_of_rankSeq_two u 1 (d + 1) 1 (d - 1) (fun j ↦ by
      by_cases hj : j ≤ d - 1; · rw [hflat j hj, hrdm1]; omega
      by_cases hjd : j = d; · subst hjd; rw [hrd]; omega
      rw [hge1 j (by omega)]; omega) c

/-- Specialization of `blockCount_tensor_jordanBlock_two` to `1 ≤ m ≤ p`. -/
theorem blockCount_tensor_jordanBlock_two_le_prime (p : ℕ) [Fact p.Prime] [CharP K p] {m : ℕ} (hm1 : 1 ≤ m) (hmp : m ≤ p) (c : ℕ) :
    blockCount (TensorProduct.map (jordanBlock K 2) (jordanBlock K m)) c =
      if m = p then (if c = p then 2 else 0) else (if c = m + 1 then 1 else 0) + (if 2 ≤ m ∧ c = m - 1 then 1 else 0) := by
  have hdvd : p ∣ m ↔ m = p := ⟨fun h ↦ le_antisymm hmp (Nat.le_of_dvd hm1 h), fun h ↦ h ▸ dvd_rfl⟩
  rw [blockCount_tensor_jordanBlock_two p hm1 c]; by_cases h : m = p; · subst h; simp [hdvd]; · simp [h, mt hdvd.mp h]

/-! ### 5. Truncated `Ver_p` Clebsch–Gordan rule -/

/-- Exact truncated Clebsch–Gordan rule in `Ver_p` for `1 ≤ a, b, c < p`. -/
theorem verP_clebsch_gordan (p : ℕ) [Fact p.Prime] [CharP K p]
    {a b c : ℕ} (ha1 : 1 ≤ a) (hap : a < p) (hb1 : 1 ≤ b) (hbp : b < p) (hc1 : 1 ≤ c) (hcp : c < p) :
    blockCount (TensorProduct.map (jordanBlock K a) (jordanBlock K b)) c =
      if b + 1 ≤ a + c ∧ a + c ≤ 2 * p - 1 - b ∧ a + 1 ≤ b + c ∧ c + 1 ≤ a + b ∧ (a + b + c) % 2 = 1 then 1 else 0 := by
  have hp : p.Prime := Fact.out
  let cg : ℕ → ℕ → ℕ := fun a' c' ↦
    if b + 1 ≤ a' + c' ∧ a' + c' ≤ 2 * p - 1 - b ∧ a' + 1 ≤ b + c' ∧ c' + 1 ≤ a' + b ∧ (a' + b + c') % 2 = 1 then 1 else 0
  change blockCount (TensorProduct.map (jordanBlock K a) (jordanBlock K b)) c = cg a c
  have hstep : ∀ k, k + 1 < p →
      (∀ c', 1 ≤ c' → c' < p → blockCount (TensorProduct.map (jordanBlock K (k + 1)) (jordanBlock K b)) c' = cg (k + 1) c') ∧
      (k + 2 < p → ∀ c', 1 ≤ c' → c' < p → blockCount (TensorProduct.map (jordanBlock K (k + 2)) (jordanBlock K b)) c' = cg (k + 2) c') := by
    intro k; induction k with
    | zero =>
      intro _; refine ⟨fun c' _ _ ↦ ?_, fun _ c' _ _ ↦ ?_⟩
      · rw [blockCount_tensor_jordanBlock_one_left, blockCount_jordanBlock K hb1 c']; dsimp only [cg]; split_ifs <;> omega
      · rw [blockCount_tensor_jordanBlock_two_le_prime p hb1 hbp.le c']; simp only [show b ≠ p by omega, ↓reduceIte]; dsimp only [cg]; split_ifs <;> omega
    | succ k ih =>
      intro hk1; have hprev := ih (by omega); refine ⟨hprev.2 hk1, fun hk2 c' hc1' hcp' ↦ ?_⟩
      have htd_2k2 := tensorMap_jordanBlock_sub_one_pow_prime_pow (K := K) p (i := 1) (by simpa using hp.two_le) (by simpa using (by omega : k + 2 ≤ p))
      have htd_k2b := tensorMap_jordanBlock_sub_one_pow_prime_pow (K := K) p (i := 1) (by simpa using (by omega : k + 2 ≤ p)) (by simpa using hbp.le)
      rw [pow_one] at htd_2k2 htd_k2b
      have hleft : blockCount (TensorProduct.map (jordanBlock K 2) (TensorProduct.map (jordanBlock K (k + 2)) (jordanBlock K b))) c' =
          blockCount (TensorProduct.map (jordanBlock K (k + 3)) (jordanBlock K b)) c' +
          blockCount (TensorProduct.map (jordanBlock K (k + 1)) (jordanBlock K b)) c' := by
        rw [blockCount_tensor_assoc, blockCount_tensor_congr ⟨p, htd_2k2⟩
          (isUnipotent_prodMap (isUnipotent_jordanBlock K (k + 3)) (isUnipotent_jordanBlock K (k + 1)))
          (isUnipotent_jordanBlock K b) (isUnipotent_jordanBlock K b) (fun d ↦ by
            rw [blockCount_tensor_jordanBlock_two_le_prime p (by omega : 1 ≤ k + 2) (by omega) d, blockCount_prodMap,
              blockCount_jordanBlock K (by omega : 0 < k + 3) d, blockCount_jordanBlock K (by omega : 0 < k + 1) d]; simp [show k + 2 ≠ p by omega])
          (fun _ ↦ rfl) c', blockCount_tensor_prodMap_left]
      obtain ⟨r, m, e, hm, he, hm_card⟩ := exists_piMap_jordanBlock_of_pow_eq_zero htd_k2b
      have hright : blockCount (TensorProduct.map (jordanBlock K 2) (TensorProduct.map (jordanBlock K (k + 2)) (jordanBlock K b))) c' =
          (if 2 ≤ c' then blockCount (TensorProduct.map (jordanBlock K (k + 2)) (jordanBlock K b)) (c' - 1) else 0) +
          (if c' + 1 < p then blockCount (TensorProduct.map (jordanBlock K (k + 2)) (jordanBlock K b)) (c' + 1) else 0) := by
        rw [blockCount_tensor_conj (LinearEquiv.refl K _) (fun _ ↦ rfl) e he c', blockCount_tensor_piMap_right]
        have hterm : ∀ j : Fin r, blockCount (TensorProduct.map (jordanBlock K 2) (jordanBlock K (m j))) c' =
            (if 2 ≤ c' ∧ m j = c' - 1 then 1 else 0) + (if c' + 1 < p ∧ m j = c' + 1 then 1 else 0) := fun j ↦ by
          rw [blockCount_tensor_jordanBlock_two_le_prime p (hm j).1 (hm j).2 c']; have := (hm j).1; have := (hm j).2; split_ifs <;> omega
        simp_rw [hterm, Finset.sum_add_distrib]; congr 1
        · by_cases hc2 : 2 ≤ c'; · simp only [hc2, ↓reduceIte, true_and, hm_card (c' - 1) (by omega), Finset.card_filter]; · simp [hc2]
        · by_cases hcp1 : c' + 1 < p; · simp only [hcp1, ↓reduceIte, true_and, hm_card (c' + 1) (by omega), Finset.card_filter]; · simp [hcp1]
      have hcomb : blockCount (TensorProduct.map (jordanBlock K (k + 3)) (jordanBlock K b)) c' + cg (k + 1) c' =
          (if 2 ≤ c' then cg (k + 2) (c' - 1) else 0) + (if c' + 1 < p then cg (k + 2) (c' + 1) else 0) := by
        rw [← hprev.1 c' hc1' hcp', ← hleft, hright]; congr 1
        · split_ifs; · exact hprev.2 hk1 (c' - 1) (by omega) (by omega); · rfl
        · split_ifs with hcp1; · exact hprev.2 hk1 (c' + 1) (by omega) hcp1; · rfl
      have hcg_rec : cg (k + 3) c' + cg (k + 1) c' =
          (if 2 ≤ c' then cg (k + 2) (c' - 1) else 0) + (if c' + 1 < p then cg (k + 2) (c' + 1) else 0) := by dsimp only [cg]; split_ifs <;> omega
      rw [show k + 1 + 2 = k + 3 by omega]; omega
  simpa [Nat.sub_add_cancel ha1] using (hstep (a - 1) (by omega)).1 c hc1 hcp

/-! ### 6. `J_{q ± 1} ⊗ J_b` and CEO Eq. (5.4) level-shift formulas -/

/-- For `q = p^i` (`i ≥ 1`) and `1 ≤ b ≤ q`, `J_{q - 1} ⊗ J_b ≅ J_{q - b} ⊕ (b - 1) · J_q`. -/
theorem blockCount_tensor_jordanBlock_sub_one (p : ℕ) [Fact p.Prime] [CharP K p] {i b : ℕ} (hi : 1 ≤ i) (hb1 : 1 ≤ b) (hbq : b ≤ p ^ i) (c : ℕ) :
    blockCount (TensorProduct.map (jordanBlock K (p ^ i - 1)) (jordanBlock K b)) c =
      (if b < p ^ i ∧ c = p ^ i - b then 1 else 0) + (if c = p ^ i then b - 1 else 0) := by
  simpa [pow_pos (Fact.out : p.Prime).pos i, show 0 < p ^ i - b ↔ b < p ^ i by omega] using
    blockCount_of_rankSeq_two _ 1 (p ^ i - b) (b - 1) (p ^ i) (rankSeq_tensor_jordanBlock_sub_one (K := K) p hi hb1 hbq) c

/-- For `q = p^i` and `1 ≤ b ≤ q`, `J_{q + 1} ⊗ J_b ≅ J_{q + b} ⊕ (b - 1) · J_q`. -/
theorem blockCount_tensor_jordanBlock_add_one_le (p : ℕ) [Fact p.Prime] [CharP K p] {i b : ℕ} (hb1 : 1 ≤ b) (hbq : b ≤ p ^ i) (m : ℕ) :
    blockCount (TensorProduct.map (jordanBlock K (p ^ i + 1)) (jordanBlock K b)) m =
      (if m = p ^ i + b then 1 else 0) + (if m = p ^ i then b - 1 else 0) := by
  simpa [one_mul] using blockCount_tensor_jordanBlock_mul_add_one (K := K) p (a := 1) le_rfl hb1 hbq m

/-- CEO Eq. (5.4), `+` branch: `J_{a * p^i + 1} ⊗ J_r ≡ J_{a * p^i + r} (mod I_p)`. -/
theorem sameModIp_tensor_jordanBlock_mul_add_one (p : ℕ) [Fact p.Prime] [CharP K p] {i a r : ℕ} (hi : 1 ≤ i) (ha1 : 1 ≤ a) (hr1 : 1 ≤ r) (hr : r < p ^ i) :
    SameModIp p (TensorProduct.map (jordanBlock K (a * p ^ i + 1)) (jordanBlock K r)) (jordanBlock K (a * p ^ i + r)) := fun c hc ↦ by
  rw [blockCount_tensor_jordanBlock_mul_add_one p ha1 hr1 hr.le c, blockCount_jordanBlock K (by omega : 0 < a * p ^ i + r) c]
  simp [show c ≠ a * p ^ i from fun h ↦ hc (h ▸ dvd_mul_of_dvd_right (dvd_pow_self p (by omega)) a)]

/-- CEO Eq. (5.4), `-` branch: `J_{a * p^i - 1} ⊗ J_r ≡ J_{a * p^i - r} (mod I_p)`. -/
theorem sameModIp_tensor_jordanBlock_mul_sub_one (p : ℕ) [Fact p.Prime] [CharP K p] {i a r : ℕ} (hi : 1 ≤ i) (ha1 : 1 ≤ a) (hr1 : 1 ≤ r) (hr : r < p ^ i) :
    SameModIp p (TensorProduct.map (jordanBlock K (a * p ^ i - 1)) (jordanBlock K r)) (jordanBlock K (a * p ^ i - r)) := fun c hc ↦ by
  have hp : p.Prime := Fact.out; set q := p ^ i
  have hq2 : 2 ≤ q := by have := Nat.pow_le_pow_right hp.pos hi; rw [pow_one] at this; have := hp.two_le; omega
  have haq : (a - 1) * q + q = a * q := by rw [← add_one_mul, Nat.sub_add_cancel ha1]
  have hbc := blockCount_of_rankSeq_two _ 1 ((a - 1) * q + (q - r)) (r - 1) ((a - 1) * q + q)
    (rankSeq_tensor_jordanBlock_shift_two (K := K) p (i := i) (a := a - 1) (t := q - 1) (b := r)
      (k₁ := 1) (s₁ := q - r) (k₂ := r - 1) (s₂ := q) hr.le (by omega) (by omega)
      (rankSeq_tensor_jordanBlock_sub_one (K := K) p hi hr1 hr.le)) c
  rw [show (a - 1) * q + (q - 1) = a * q - 1 by omega, show (a - 1) * q + (q - r) = a * q - r by omega, haq] at hbc
  have hpos : 0 < a * q - r := by have := Nat.le_mul_of_pos_left q ha1; omega
  rw [hbc, blockCount_jordanBlock K hpos c]
  simp [show c ≠ a * q from fun h ↦ hc (h ▸ dvd_mul_of_dvd_right (dvd_pow_self p (by omega)) a), hpos]

/-! ### 7. Benson–Carlson `n_1(J_m ⊗ J_n)` criterion -/

/-- **Benson–Carlson `n_1` formula**: `blockCount (J_m ⊗ J_n) 1 = if m = n ∧ ¬ p ∣ m then 1 else 0`. -/
theorem n1_tensor_jordanBlock_iff (p : ℕ) [Fact p.Prime] [CharP K p] (m n : ℕ) :
    blockCount (TensorProduct.map (jordanBlock K m) (jordanBlock K n)) 1 = if m = n ∧ ¬ p ∣ m then 1 else 0 := by
  obtain ⟨eConj, heConj⟩ := exists_equiv_tensor_jordanBlock_conjHom K m n
  rw [blockCount_conj _ _ eConj heConj 1]; set Φ := conjHom K m n
  have hiJ : invJ K m * jordanBlock K m = 1 := LinearMap.ext fun v ↦ (jordanEquiv K m).symm_apply_apply v
  have hdimK : finrank K (LinearMap.ker (Φ - 1)) = min m n := by
    rw [ker_conjHom_eq_range_toepLin, LinearMap.finrank_range_of_inj (toepLin_injective K m n), finrank_fin_fun]
  let trPair : ((Fin m → K) →ₗ[K] (Fin n → K)) →ₗ[K] (Fin (min n m) → K) := LinearMap.pi fun d ↦
    { toFun := fun A ↦ LinearMap.trace K (Fin m → K) ((toepBasis K n m d).comp A)
      map_add' := fun _ _ ↦ by rw [LinearMap.comp_add, map_add]
      map_smul' := fun r A ↦ by
        rw [show (toepBasis K n m d).comp (r • A) = r • ((toepBasis K n m d).comp A) from LinearMap.ext fun _ ↦ map_smul _ _ _, map_smul]; rfl }
  have htr_surj : Function.Surjective trPair := fun w ↦ by
    rcases Nat.eq_zero_or_pos (min n m) with h0 | hpos; · exact ⟨0, funext fun d ↦ absurd (h0 ▸ d.2) (Nat.not_lt_zero _)⟩
    have hn : 0 < n := lt_of_lt_of_le hpos (min_le_left n m)
    let mkE (e : Fin (min n m)) : (Fin m → K) →ₗ[K] (Fin n → K) :=
      (LinearMap.proj (R := K) (φ := fun _ : Fin m ↦ K) ⟨e.1, lt_of_lt_of_le e.2 (min_le_right n m)⟩).smulRight (Pi.single ⟨n - 1, by omega⟩ 1)
    refine ⟨∑ e : Fin (min n m), w e • mkE e, funext fun d ↦ ?_⟩
    simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    have hcomp : ∀ e : Fin (min n m), trPair (mkE e) d = if d.1 = e.1 then 1 else 0 := fun e ↦ by
      change LinearMap.trace K (Fin m → K) ((toepBasis K n m d).comp (mkE e)) = _
      rw [show (toepBasis K n m d).comp (mkE e) =
        (LinearMap.proj (R := K) (φ := fun _ : Fin m ↦ K) ⟨e.1, lt_of_lt_of_le e.2 (min_le_right n m)⟩).smulRight
          (toepBasis K n m d (Pi.single ⟨n - 1, by omega⟩ 1)) from LinearMap.ext fun _ ↦ by simp [mkE, LinearMap.smulRight_apply, map_smul],
        LinearMap.trace_smulRight, LinearMap.proj_apply, toepBasis_eLast K hn]
    simp_rw [hcomp]; rw [Finset.sum_eq_single d (fun e _ hne ↦ by simp [show d.1 ≠ e.1 from fun h ↦ hne (Fin.ext h.symm)])
      (fun h ↦ absurd (Finset.mem_univ _) h)]; simp
  have hrange_Φ : LinearMap.range (Φ - 1) = LinearMap.ker trPair := Submodule.eq_of_le_of_finrank_eq
    (by rintro _ ⟨X, rfl⟩; rw [LinearMap.mem_ker]; funext d
        change LinearMap.trace K (Fin m → K) ((toepBasis K n m d).comp ((Φ - 1) X)) = 0
        have hcomp : (toepBasis K n m d).comp ((Φ - 1) X) = (jordanBlock K m * ((toepBasis K n m d).comp X)) * invJ K m - (toepBasis K n m d).comp X :=
          LinearMap.ext fun _ ↦ by
            simp only [LinearMap.comp_apply, LinearMap.sub_apply, Module.End.one_apply, Module.End.mul_apply, Φ, conjHom, LinearMap.coe_mk, AddHom.coe_mk, map_sub]
            congr 1; simp [jordanBlock, map_add, toepBasis_shift]
        rw [hcomp, map_sub, LinearMap.trace_mul_comm K (jordanBlock K m * ((toepBasis K n m d).comp X)) (invJ K m), ← mul_assoc, hiJ, one_mul, sub_self])
    (by have hr1 := LinearMap.finrank_range_add_finrank_ker (Φ - 1); have hr2 := LinearMap.finrank_range_add_finrank_ker trPair
        rw [hdimK] at hr1; rw [LinearMap.range_eq_top.mpr htr_surj, finrank_top, finrank_fin_fun, min_comm] at hr2; omega)
  let G : (Fin (min m n) → K) →ₗ[K] (Fin (min n m) → K) := trPair.comp (toepLin K m n)
  have hbc1 : blockCount Φ 1 = finrank K (LinearMap.range G) := by
    have hmap : Submodule.map (toepLin K m n) (LinearMap.ker G) = LinearMap.ker (Φ - 1) ⊓ LinearMap.range (Φ - 1) := by
      rw [hrange_Φ, ker_conjHom_eq_range_toepLin]; ext A; simp only [Submodule.mem_map, Submodule.mem_inf, LinearMap.mem_ker, LinearMap.mem_range]
      exact ⟨fun ⟨a, ha, rfl⟩ ↦ ⟨⟨a, rfl⟩, ha⟩, fun ⟨⟨a, rfl⟩, ha⟩ ↦ ⟨a, ha, rfl⟩⟩
    have hrG := LinearMap.finrank_range_add_finrank_ker G
    rw [(Submodule.equivMapOfInjective (toepLin K m n) (toepLin_injective K m n) _).finrank_eq, hmap, finrank_fin_fun] at hrG
    simp only [blockCount, Nat.sub_self]; rw [rankSeq_sub_succ_eq_finrank_ker_inf_range, rankSeq_sub_succ_eq_finrank_ker_inf_range]
    simp only [pow_zero, pow_one, LinearMap.range_one, inf_top_eq]; rw [hdimK]; omega
  have htr_eq : ∀ f : Module.End K (Fin m → K), LinearMap.trace K (Fin m → K) f = ∑ i : Fin m, f (Pi.single i 1) i := fun f ↦ by
    have hf : f = ∑ i : Fin m, (LinearMap.proj (R := K) (φ := fun _ : Fin m ↦ K) i).smulRight (f (Pi.single i 1)) := LinearMap.ext fun v ↦ by
      have hv : v = ∑ i : Fin m, v i • Pi.single i (1 : K) := by funext j; simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hv]
      simp [map_sum, map_smul, LinearMap.sum_apply]
    conv_lhs => rw [hf]
    simp [map_sum, LinearMap.trace_smulRight]
  have hG_apply : ∀ a d, G a d = ∑ e : Fin (min m n), a e * (if m = n ∧ d.1 = n - 1 ∧ e.1 = m - 1 then (m : K) else 0) := fun a d ↦ by
    change trPair (∑ e : Fin (min m n), a e • toepBasis K m n e) d = _
    simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun e _ ↦ by
      congr 1; change LinearMap.trace K (Fin m → K) ((toepBasis K n m d).comp (toepBasis K m n e)) = _
      have hdm := lt_of_lt_of_le d.2 (min_le_right n m); have hdn := lt_of_lt_of_le d.2 (min_le_left n m)
      have hem := lt_of_lt_of_le e.2 (min_le_left m n); have hen := lt_of_lt_of_le e.2 (min_le_right m n)
      rw [htr_eq]; split_ifs with h
      · rcases h with ⟨rfl, hd, he⟩
        rw [Finset.sum_congr rfl (g := fun _ ↦ (1 : K)) fun i _ ↦ by simp [toepBasis_apply, hd, he, i.2],
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      · refine Finset.sum_eq_zero fun i _ ↦ ?_; rw [LinearMap.comp_apply, toepBasis_apply]; split_ifs with h1
        · rw [toepBasis_apply]; split_ifs with h2
          · exact Pi.single_eq_of_ne (fun heq ↦ h (by have := congrArg Fin.val heq; dsimp at this; exact ⟨by omega, by omega, by omega⟩)) 1
          · rfl
        · rfl
  rw [hbc1]; by_cases hcond : m = n ∧ ¬ p ∣ m
  · simp only [hcond, ↓reduceIte]; rcases hcond with ⟨rfl, hndvd⟩
    have hm_pos : 0 < m := Nat.pos_of_ne_zero fun h0 ↦ hndvd (h0 ▸ dvd_zero p)
    have hm_ne : (m : K) ≠ 0 := fun h0 ↦ hndvd ((CharP.cast_eq_zero_iff K p m).mp h0)
    let w0 : Fin (min m m) → K := Pi.single ⟨m - 1, by simp; omega⟩ 1
    have hG_eq : ∀ a, G a = (a ⟨m - 1, by simp; omega⟩ * (m : K)) • w0 := fun a ↦ funext fun d ↦ by
      rw [hG_apply]; by_cases hd : d = ⟨m - 1, by simp; omega⟩
      · subst hd; rw [Finset.sum_eq_single ⟨m - 1, by simp; omega⟩ (fun e _ hne ↦ by simp [show e.1 ≠ m - 1 from fun h ↦ hne (Fin.ext h)])
          (fun h ↦ absurd (Finset.mem_univ _) h)]; simp [w0]
      · rw [Finset.sum_eq_zero fun e _ ↦ by simp [show d.1 ≠ m - 1 from fun h ↦ hd (Fin.ext h)]]; simp [w0, Pi.single_eq_of_ne hd]
    have hrg : LinearMap.range G = Submodule.span K {w0} := by
      ext y; rw [LinearMap.mem_range, Submodule.mem_span_singleton]
      exact ⟨fun ⟨a, ha⟩ ↦ ⟨_, ha ▸ (hG_eq a).symm⟩,
        fun ⟨r, hr⟩ ↦ ⟨(r * (m : K)⁻¹) • w0, by rw [hG_eq, ← hr]; congr 1; simp [w0, mul_assoc, inv_mul_cancel₀ hm_ne]⟩⟩
    rw [hrg]; exact finrank_span_singleton fun h0 ↦ by have := congr_fun h0 ⟨m - 1, by simp; omega⟩; simp [w0] at this
  · simp only [hcond, ↓reduceIte]
    have hG0 : G = 0 := LinearMap.ext fun a ↦ funext fun d ↦ by
      rw [hG_apply]; exact Finset.sum_eq_zero fun e _ ↦ by
        split_ifs with h
        · rw [(CharP.cast_eq_zero_iff K p m).mpr (by by_contra hnd; exact hcond ⟨h.1, hnd⟩), mul_zero]
        · exact mul_zero _
    rw [hG0, LinearMap.range_zero, finrank_bot]

/-- If `¬ p ∣ k` in characteristic `p`, then `J_k ⊗ J_k` contains a trivial summand `J_1`. -/
theorem n1_tensor_self_pos (p : ℕ) [Fact p.Prime] [CharP K p] {k : ℕ} (hndvd : ¬ p ∣ k) :
    1 ≤ n1 (TensorProduct.map (jordanBlock K k) (jordanBlock K k)) := by
  rw [n1, n1_tensor_jordanBlock_iff p k k]; simp [hndvd]

end

end JordanCore
