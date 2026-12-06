module

public import JordanCore.Defs
import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.TensorProduct.Basic

set_option linter.style.header false

/-!
# JordanCore.Basic

Core theory of `rankSeq`, `blockCount`, `IsUnipotent`, `sdim`, `InIp`, `SameModIp`, `HasParity`,
equivariant retractions/idempotents, direct sums, duality, and prime/permutation arithmetic.
-/

namespace JordanCore

open Module
open scoped TensorProduct

private def extendByZero (K : Type*) [Field K] (d j : ℕ) :
    (Fin (d - j) → K) →ₗ[K] (Fin d → K) :=
  LinearMap.pi fun i ↦ if h : i.1 < d - j then LinearMap.proj ⟨i.1, h⟩ else 0

private lemma extendByZero_apply (K : Type*) [Field K] (d j : ℕ) (v : Fin (d - j) → K)
    (i : Fin d) :
    extendByZero K d j v i = if h : i.1 < d - j then v ⟨i.1, h⟩ else 0 := by
  by_cases h : i.1 < d - j <;> simp [extendByZero, h]

private lemma extendByZero_injective (K : Type*) [Field K] (d j : ℕ) :
    Function.Injective (extendByZero K d j) := fun v w hvw ↦ funext fun i ↦ by
  have := congr_fun hvw ⟨i.1, by omega⟩
  simpa [extendByZero_apply, i.2] using this

private lemma range_shift_pow (K : Type*) [Field K] (d j : ℕ) :
    LinearMap.range (shift K d ^ j) = LinearMap.range (extendByZero K d j) := by
  ext w; simp only [LinearMap.mem_range]; constructor
  · rintro ⟨v, rfl⟩
    refine ⟨fun i ↦ v ⟨i.1 + j, by omega⟩, funext fun i ↦ ?_⟩
    rw [extendByZero_apply, shift_pow_apply]
    by_cases h : i.1 < d - j <;> simp [h, show i.1 + j < d ↔ i.1 < d - j by omega]
  · rintro ⟨v, rfl⟩
    refine ⟨fun m ↦ if h : j ≤ m.1 then v ⟨m.1 - j, by omega⟩ else 0, funext fun i ↦ ?_⟩
    rw [extendByZero_apply, shift_pow_apply]
    by_cases h : i.1 < d - j
    · simp [h, show i.1 + j < d by omega, show j ≤ i.1 + j by omega]
    · simp [h, show ¬ i.1 + j < d by omega]

public section

section PrimeAndPerm

lemma exists_mul_mod_prime_eq_one {p t : ℕ} (hp : p.Prime) (ht0 : 0 < t) (htp : t < p) :
    ∃ a : ℕ, (a * t) % p = 1 := by
  have hcop : Nat.Coprime t p :=
    (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt ht0 htp)).symm
  have hg := Nat.gcd_eq_gcd_ab t p
  rw [hcop.gcd_eq_one, Nat.cast_one] at hg
  let a_int : ℤ := Nat.gcdA t p
  have hp_int : (p : ℤ) > 0 := by exact_mod_cast hp.pos
  refine ⟨(a_int % (p : ℤ)).toNat, ?_⟩
  have ha_cast : (((a_int % (p : ℤ)).toNat : ℕ) : ℤ) = a_int % (p : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg a_int hp_int.ne')
  have hmod : ((((a_int % (p : ℤ)).toNat * t : ℕ) : ℤ)) % (p : ℤ) = 1 := by
    rw [Nat.cast_mul, ha_cast, Int.mul_emod, Int.emod_emod, ← Int.mul_emod]
    have h2 : a_int * (t : ℤ) = 1 - (p : ℤ) * Nat.gcdB t p := by linarith
    rw [h2, sub_eq_add_neg, show -(↑p * Nat.gcdB t p) = (p : ℤ) * (-Nat.gcdB t p) by ring,
      Int.add_mul_emod_self_left, Int.emod_eq_of_lt zero_le_one (by exact_mod_cast hp.one_lt)]
  exact_mod_cast hmod

lemma perm_fix_of_pow_prime_fix {α : Type*} {p : ℕ} (hp : p.Prime)
    {τ : Equiv.Perm α} (hτp : τ ^ p = 1) {u : α} {t : ℕ} (ht0 : 0 < t) (htp : t < p)
    (hfix : (τ ^ t) u = u) : τ u = u := by
  obtain ⟨a, ha⟩ := exists_mul_mod_prime_eq_one hp ht0 htp
  have hstab : ∀ k : ℕ, (τ ^ (k * t)) u = u := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.succ_mul, pow_add, Equiv.Perm.mul_apply, hfix, ih]
  have h1 := hstab a
  have hmod : τ ^ (a * t) = τ ^ ((a * t) % p) := by
    conv_lhs => rw [← Nat.div_add_mod (a * t) p]
    rw [pow_add, pow_mul, hτp, one_pow, one_mul]
  rwa [hmod, ha, pow_one] at h1

lemma perm_sign_eq_one_of_pow_prime {α : Type*} [Fintype α] [DecidableEq α]
    {p : ℕ} (hp_odd : Odd p) {π : Equiv.Perm α} (hπp : π ^ p = 1) :
    Equiv.Perm.sign π = 1 := by
  have hsp : (Equiv.Perm.sign π) ^ p = 1 := by rw [← map_pow, hπp, map_one]
  rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h1 | hneg
  · exact h1
  · exfalso; rw [hneg] at hsp
    have hval : ((-1 : ℤ) ^ p) = 1 := by
      simpa [Units.val_pow_eq_pow_val] using congrArg Units.val hsp
    rw [hp_odd.neg_one_pow] at hval; exact absurd hval (by decide)

lemma prime_not_dvd_factorial {p : ℕ} (hp : p.Prime) {m : ℕ} (hm : m < p) :
    ¬ p ∣ m.factorial := by
  induction m with
  | zero => exact hp.not_dvd_one
  | succ m ih =>
    rw [Nat.factorial_succ, hp.dvd_mul]; rintro (h1 | h2)
    · exact Nat.not_dvd_of_pos_of_lt (Nat.succ_pos m) hm h1
    · exact ih (by omega) h2

lemma natCast_factorial_ne_zero {K : Type*} [Field K] (p : ℕ) [Fact p.Prime] [CharP K p]
    {k : ℕ} (hk : k < p) : (k.factorial : K) ≠ 0 := fun h0 ↦
  prime_not_dvd_factorial (Fact.out : p.Prime) hk ((CharP.cast_eq_zero_iff K p k.factorial).mp h0)

lemma prime_dvd_choose_self {p k : ℕ} (hp : p.Prime) (hk1 : 1 ≤ k) (hkp : k < p) :
    p ∣ Nat.choose p k := by
  have hdvd : p ∣ Nat.choose p k * k.factorial * (p - k).factorial := by
    rw [Nat.choose_mul_factorial_mul_factorial hkp.le]; exact Nat.dvd_factorial hp.pos le_rfl
  rcases hp.dvd_mul.mp hdvd with h1 | h2
  · rcases hp.dvd_mul.mp h1 with h11 | h12
    · exact h11
    · exact absurd h12 (prime_not_dvd_factorial hp hkp)
  · exact absurd h2 (prime_not_dvd_factorial hp (by omega))

end PrimeAndPerm

section JordanAndRank

variable {K M N : Type*} [Field K] [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]

@[simp] theorem jordanBlock_sub_one (K : Type*) [Field K] (d : ℕ) :
    jordanBlock K d - 1 = shift K d := by simp [jordanBlock]

@[simp] theorem shift_pow_self (K : Type*) [Field K] (d : ℕ) : shift K d ^ d = 0 :=
  LinearMap.ext fun v ↦ funext fun i ↦ by rw [shift_pow_apply]; simp

theorem shift_pow_eq_zero_of_le (K : Type*) [Field K] {d k : ℕ} (h : d ≤ k) :
    shift K d ^ k = 0 := by
  rw [← Nat.sub_add_cancel h, pow_add, shift_pow_self, mul_zero]

theorem jordanBlock_sub_one_pow_eq_zero (K : Type*) [Field K] {d k : ℕ} (h : d ≤ k) :
    (jordanBlock K d - 1) ^ k = 0 := by
  rw [jordanBlock_sub_one]; exact shift_pow_eq_zero_of_le K h

@[simp] theorem rankSeq_jordanBlock (K : Type*) [Field K] (d j : ℕ) :
    rankSeq (jordanBlock K d) j = d - j := by
  rw [rankSeq, jordanBlock_sub_one, range_shift_pow,
    LinearMap.finrank_range_of_inj (extendByZero_injective K d j), finrank_fin_fun]

theorem blockCount_jordanBlock (K : Type*) [Field K] {d : ℕ} (hd : 0 < d) (e : ℕ) :
    blockCount (jordanBlock K d) e = if e = d then 1 else 0 := by
  simp only [blockCount, rankSeq_jordanBlock]; split_ifs <;> omega

theorem isUnipotent_jordanBlock (K : Type*) [Field K] (d : ℕ) :
    IsUnipotent (jordanBlock K d) := by
  rw [IsUnipotent, jordanBlock_sub_one]; exact isNilpotent_shift K d

theorem isRegularUnipotent_jordanBlock (K : Type*) [Field K] {d : ℕ} (hd : 0 < d) :
    IsRegularUnipotent (jordanBlock K d) := by
  refine ⟨by rw [finrank_fin_fun, jordanBlock_sub_one, shift_pow_self], fun h ↦ ?_⟩
  rw [finrank_fin_fun, jordanBlock_sub_one] at h
  have h0 := congr_fun (LinearMap.congr_fun h (Pi.single ⟨d - 1, by omega⟩ 1)) ⟨0, hd⟩
  rw [shift_pow_apply] at h0
  simp [show 0 + (d - 1) < d by omega, show (⟨0 + (d - 1), by omega⟩ : Fin d) = ⟨d - 1, by omega⟩
    from Fin.ext (by omega)] at h0

@[simp] theorem rankSeq_zero (f : Module.End K M) : rankSeq f 0 = finrank K M := by
  simp [rankSeq]

@[simp] theorem blockCount_zero (f : Module.End K M) : blockCount f 0 = 0 := by
  simp [blockCount]

theorem rankSeq_succ_le [FiniteDimensional K M] (f : Module.End K M) (j : ℕ) :
    rankSeq f (j + 1) ≤ rankSeq f j :=
  Submodule.finrank_mono fun _ ⟨x, hx⟩ ↦ hx ▸ ⟨(f - 1) x, by rw [pow_succ, Module.End.mul_apply]⟩

theorem rankSeq_antitone [FiniteDimensional K M] (f : Module.End K M) : Antitone (rankSeq f) :=
  antitone_nat_of_succ_le (rankSeq_succ_le f)

theorem rankSeq_sub_succ_eq_finrank_ker_inf_range [FiniteDimensional K M]
    (f : Module.End K M) (j : ℕ) :
    rankSeq f j - rankSeq f (j + 1) =
      finrank K (LinearMap.ker (f - 1) ⊓ LinearMap.range ((f - 1) ^ j) : Submodule K M) := by
  set T := f - 1
  let g : LinearMap.range (T ^ j) →ₗ[K] M := T.comp (LinearMap.range (T ^ j)).subtype
  have hrg : LinearMap.range g = LinearMap.range (T ^ (j + 1)) := by
    ext y; simp only [g, LinearMap.mem_range, LinearMap.comp_apply, Submodule.coe_subtype, Subtype.exists]
    constructor
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩; exact ⟨x, by rw [pow_succ', Module.End.mul_apply]⟩
    · rintro ⟨x, rfl⟩; exact ⟨(T ^ j) x, ⟨x, rfl⟩, by rw [pow_succ', Module.End.mul_apply]⟩
  have hker : finrank K (LinearMap.ker g) =
      finrank K (LinearMap.ker T ⊓ LinearMap.range (T ^ j) : Submodule K M) :=
    LinearEquiv.finrank_eq
      { toFun := fun v ↦ ⟨v.1.1, v.2, v.1.2⟩, invFun := fun v ↦ ⟨⟨v.1, v.2.2⟩, v.2.1⟩
        map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  have hrn := LinearMap.finrank_range_add_finrank_ker g
  rw [hrg, hker] at hrn; change finrank K (LinearMap.range (T ^ j)) - finrank K (LinearMap.range (T ^ (j + 1))) = _
  omega

theorem rankSeq_convex [FiniteDimensional K M] (f : Module.End K M) {d : ℕ} (hd : 1 ≤ d) :
    rankSeq f d - rankSeq f (d + 1) ≤ rankSeq f (d - 1) - rankSeq f d := by
  have hd' : d - 1 + 1 = d := by omega
  rw [rankSeq_sub_succ_eq_finrank_ker_inf_range, rankSeq_sub_succ_eq_finrank_ker_inf_range]
  refine Submodule.finrank_mono (inf_le_inf_left _ ?_)
  rintro _ ⟨x, rfl⟩
  exact ⟨(f - 1) x, by rw [← hd', pow_succ, Module.End.mul_apply, Nat.add_sub_cancel]⟩

theorem finrank_range_eq_of_conj (A : Module.End K M) (B : Module.End K N) (e : M ≃ₗ[K] N)
    (h : e.toLinearMap ∘ₗ A = B ∘ₗ e.toLinearMap) :
    finrank K (LinearMap.range B) = finrank K (LinearMap.range A) := by
  have hB : B = e.toLinearMap ∘ₗ A ∘ₗ e.symm.toLinearMap := by
    rw [← LinearMap.comp_assoc, h, LinearMap.comp_assoc]; simp
  rw [hB, LinearMap.range_comp, LinearMap.range_comp,
    LinearMap.range_eq_top.mpr e.symm.surjective, Submodule.map_top]
  exact LinearEquiv.finrank_map_eq e _

theorem finrank_range_piMap {ι : Type*} [Fintype ι] {P : ι → Type*}
    [∀ i, AddCommGroup (P i)] [∀ i, Module K (P i)] [∀ i, FiniteDimensional K (P i)]
    (g : ∀ i, P i →ₗ[K] P i) :
    finrank K (LinearMap.range (LinearMap.piMap g)) =
      ∑ i, finrank K (LinearMap.range (g i)) := by
  have hcomp : LinearMap.piMap g = LinearMap.piMap (fun i ↦ (LinearMap.range (g i)).subtype) ∘ₗ
      LinearMap.piMap (fun i ↦ (g i).rangeRestrict) := by ext x i; simp
  have hsurj : LinearMap.range (LinearMap.piMap (fun i ↦ (g i).rangeRestrict)) = ⊤ := by
    rw [LinearMap.range_eq_top]; intro y
    choose x hx using fun i ↦ (g i).surjective_rangeRestrict (y i)
    exact ⟨x, funext hx⟩
  have hinj : Function.Injective (LinearMap.piMap (fun i ↦ (LinearMap.range (g i)).subtype)) :=
    fun x y hxy ↦ funext fun i ↦ Subtype.ext (congr_fun hxy i)
  rw [hcomp, LinearMap.range_comp_of_range_eq_top _ hsurj, LinearMap.finrank_range_of_inj hinj,
    Module.finrank_pi_fintype]

theorem pow_sub_one_conj {f : Module.End K M} {g : Module.End K N} (e : M ≃ₗ[K] N)
    (he : ∀ x, e (f x) = g (e x)) (j : ℕ) (x : M) :
    e (((f - 1) ^ j) x) = ((g - 1) ^ j) (e x) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, ← ih]
    simp [map_sub, he]

theorem rankSeq_conj (f : Module.End K M) (g : Module.End K N) (e : M ≃ₗ[K] N)
    (he : ∀ x, e (f x) = g (e x)) (j : ℕ) : rankSeq f j = rankSeq g j :=
  (finrank_range_eq_of_conj _ _ e (LinearMap.ext fun x ↦ pow_sub_one_conj e he j x)).symm

theorem blockCount_conj (f : Module.End K M) (g : Module.End K N) (e : M ≃ₗ[K] N)
    (he : ∀ x, e (f x) = g (e x)) (d : ℕ) : blockCount f d = blockCount g d := by
  simp only [blockCount, rankSeq_conj f g e he]

theorem rankSeq_piMap {ι : Type*} [Fintype ι] {P : ι → Type*}
    [∀ i, AddCommGroup (P i)] [∀ i, Module K (P i)] [∀ i, FiniteDimensional K (P i)]
    (f : ∀ i, Module.End K (P i)) (j : ℕ) :
    rankSeq (LinearMap.piMap f) j = ∑ i, rankSeq (f i) j := by
  have hpow : (LinearMap.piMap f - 1) ^ j = LinearMap.piMap fun i ↦ (f i - 1) ^ j := by
    have h1 : LinearMap.piMap f - 1 = LinearMap.piMap fun i ↦ f i - 1 := by ext x i; simp
    rw [h1]; induction j with
    | zero => ext x i; simp
    | succ j ih => rw [pow_succ', ih]; ext x i; simp [pow_succ']
  rw [rankSeq, hpow, finrank_range_piMap]; rfl

theorem blockCount_piMap {ι : Type*} [Fintype ι] {P : ι → Type*}
    [∀ i, AddCommGroup (P i)] [∀ i, Module K (P i)] [∀ i, FiniteDimensional K (P i)]
    (f : ∀ i, Module.End K (P i)) (d : ℕ) :
    blockCount (LinearMap.piMap f) d = ∑ i, blockCount (f i) d := by
  cases d with
  | zero => simp
  | succ d =>
    simp only [blockCount, Nat.add_sub_cancel, rankSeq_piMap]
    rw [← Finset.sum_tsub_distrib _ (fun i _ ↦ rankSeq_succ_le (f i) d),
      ← Finset.sum_tsub_distrib _ (fun i _ ↦ rankSeq_succ_le (f i) (d + 1)),
      ← Finset.sum_tsub_distrib _ (fun i _ ↦ rankSeq_convex (f i) (Nat.succ_pos d))]

theorem rankSeq_prodMap [FiniteDimensional K M] [FiniteDimensional K N]
    (f : Module.End K M) (g : Module.End K N) (j : ℕ) :
    rankSeq (LinearMap.prodMap f g) j = rankSeq f j + rankSeq g j := by
  let P : Bool → Type _ := fun b ↦ cond b M N
  let F : ∀ b, Module.End K (P b) := fun b ↦ match b with | true => f | false => g
  let e : M × N ≃ₗ[K] ∀ b, P b :=
    { toFun := fun p b ↦ match b with | true => p.1 | false => p.2
      invFun := fun v ↦ (v true, v false)
      map_add' := fun _ _ ↦ funext fun b ↦ by cases b <;> rfl
      map_smul' := fun _ _ ↦ funext fun b ↦ by cases b <;> rfl
      left_inv := fun _ ↦ rfl
      right_inv := fun v ↦ funext fun b ↦ by cases b <;> rfl }
  have he : ∀ p, e (LinearMap.prodMap f g p) = LinearMap.piMap F (e p) := fun p ↦
    funext fun b ↦ by cases b <;> rfl
  rw [rankSeq_conj _ _ e he, rankSeq_piMap, Fintype.sum_bool]; rfl

theorem blockCount_prodMap [FiniteDimensional K M] [FiniteDimensional K N]
    (f : Module.End K M) (g : Module.End K N) (d : ℕ) :
    blockCount (LinearMap.prodMap f g) d = blockCount f d + blockCount g d := by
  cases d with
  | zero => simp
  | succ d =>
    simp only [blockCount, Nat.add_sub_cancel, rankSeq_prodMap]
    have h1 := rankSeq_succ_le f d; have h2 := rankSeq_succ_le f (d + 1)
    have h3 := rankSeq_convex f (Nat.succ_pos d)
    have g1 := rankSeq_succ_le g d; have g2 := rankSeq_succ_le g (d + 1)
    have g3 := rankSeq_convex g (Nat.succ_pos d); omega

theorem blockCount_of_subsingleton [Subsingleton M] (f : Module.End K M) (d : ℕ) :
    blockCount f d = 0 := by
  have : ∀ j, rankSeq f j = 0 := fun j ↦ by
    rw [rankSeq]; exact Module.finrank_zero_of_subsingleton
  simp [blockCount, this]

theorem blockCount_one [FiniteDimensional K M] (d : ℕ) :
    blockCount (1 : Module.End K M) d = if d = 1 then finrank K M else 0 := by
  have h0 : rankSeq (1 : Module.End K M) 0 = finrank K M := rankSeq_zero 1
  have hpos : ∀ j, 0 < j → rankSeq (1 : Module.End K M) j = 0 := fun j hj ↦ by
    rw [rankSeq, sub_self, zero_pow hj.ne', LinearMap.range_zero, finrank_bot]
  rcases d with _ | _ | d
  · simp
  · simp [blockCount, h0, hpos 1 one_pos, hpos 2 two_pos]
  · simp [blockCount, hpos (d + 1) (Nat.succ_pos _), hpos (d + 2) (Nat.succ_pos _)]

theorem pow_finrank_eq_zero_of_isNilpotent [FiniteDimensional K M]
    {T : Module.End K M} (hT : IsNilpotent T) : T ^ finrank K M = 0 := by
  obtain ⟨m, hm⟩ := hT
  have hst : ∀ k, LinearMap.range (T ^ (k + 1)) = LinearMap.range (T ^ k) →
      LinearMap.range (T ^ k) = ⊥ := fun k heq ↦ by
    have hconst : ∀ t, LinearMap.range (T ^ (k + t)) = LinearMap.range (T ^ k) := fun t ↦ by
      induction t with
      | zero => simp
      | succ t ih =>
        rw [← add_assoc, pow_succ', LinearMap.range_comp, ih, ← LinearMap.range_comp, ← pow_succ', heq]
    have h0 : LinearMap.range (T ^ (k + m)) = ⊥ := by
      rw [pow_add, hm, mul_zero, LinearMap.range_zero]
    rw [← hconst m, h0]
  have hdec : ∀ k, LinearMap.range (T ^ k) ≠ ⊥ → finrank K (LinearMap.range (T ^ k)) + k ≤ finrank K M := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hne
      have hne' : LinearMap.range (T ^ k) ≠ ⊥ := fun h0 ↦ hne <| by
        rw [pow_succ', LinearMap.range_comp, h0, Submodule.map_bot]
      have hle : LinearMap.range (T ^ (k + 1)) ≤ LinearMap.range (T ^ k) :=
        fun _ ⟨x, hx⟩ ↦ hx ▸ ⟨T x, by rw [pow_succ, Module.End.mul_apply]⟩
      have hlt : LinearMap.range (T ^ (k + 1)) < LinearMap.range (T ^ k) :=
        lt_of_le_of_ne hle fun heq ↦ hne' (hst k heq)
      have hfl := Submodule.finrank_lt_finrank_of_lt hlt
      have := ih hne'; omega
  by_contra hne
  have hrb : LinearMap.range (T ^ finrank K M) ≠ ⊥ := fun h0 ↦ hne <| LinearMap.ext fun x ↦ by
    have : (T ^ finrank K M) x ∈ (⊥ : Submodule K M) := h0 ▸ LinearMap.mem_range_self _ x
    simpa using this
  have hpos : 0 < finrank K (LinearMap.range (T ^ finrank K M)) :=
    Module.finrank_pos_iff_exists_ne_zero.mpr <|
      let ⟨v, hv, hvn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hrb
      ⟨⟨v, hv⟩, fun h ↦ hvn (congrArg Subtype.val h)⟩
  have := hdec (finrank K M) hrb; omega

theorem sub_one_pow_finrank_of_isUnipotent [FiniteDimensional K M]
    {f : Module.End K M} (hf : IsUnipotent f) : (f - 1) ^ finrank K M = 0 :=
  pow_finrank_eq_zero_of_isNilpotent hf

theorem blockCount_eq_zero_of_sub_one_pow_eq_zero [FiniteDimensional K M]
    {f : Module.End K M} {n d : ℕ} (hpow : (f - 1) ^ n = 0) (hd : n < d) :
    blockCount f d = 0 := by
  have hz : ∀ k, n ≤ k → rankSeq f k = 0 := fun k hk ↦ by
    rw [rankSeq, ← Nat.sub_add_cancel hk, pow_add, hpow, mul_zero, LinearMap.range_zero, finrank_bot]
  simp [blockCount, hz (d - 1) (by omega), hz d (by omega), hz (d + 1) (by omega)]

theorem blockCount_eq_zero_of_isUnipotent [FiniteDimensional K M]
    {f : Module.End K M} (hf : IsUnipotent f) {d : ℕ} (hd : finrank K M < d) :
    blockCount f d = 0 :=
  blockCount_eq_zero_of_sub_one_pow_eq_zero (sub_one_pow_finrank_of_isUnipotent hf) hd

theorem rankSeq_eq_sum_blockCount_of_pow_eq_zero [FiniteDimensional K M]
    {f : Module.End K M} {n : ℕ} (hpow : (f - 1) ^ n = 0) (j : ℕ) :
    rankSeq f j = ∑ c ∈ Finset.Icc 1 n, blockCount f c * (c - j) := by
  have hz : ∀ k, n ≤ k → rankSeq f k = 0 := fun k hk ↦ by
    rw [rankSeq, ← Nat.sub_add_cancel hk, pow_add, hpow, mul_zero, LinearMap.range_zero, finrank_bot]
  have hdiff : ∀ k, rankSeq f k - rankSeq f (k + 1) = ∑ c ∈ Finset.Icc (k + 1) n, blockCount f c := by
    intro k
    by_cases hkn : n ≤ k
    · rw [hz k hkn, hz (k + 1) (by omega), Nat.sub_self]
      exact (Finset.sum_eq_zero fun c hc ↦ by simp [Finset.mem_Icc] at hc; omega).symm
    · have hrec : ∀ t, k + t ≤ n →
          rankSeq f (n - t) - rankSeq f (n - t + 1) = ∑ c ∈ Finset.Icc (n - t + 1) n, blockCount f c := by
        intro t
        induction t with
        | zero =>
          intro _; rw [Nat.sub_zero, hz n le_rfl, hz (n + 1) (by omega), Nat.sub_self]
          exact (Finset.sum_eq_zero fun c hc ↦ by simp [Finset.mem_Icc] at hc; omega).symm
        | succ t ih =>
          intro ht
          have h1 : n - (t + 1) + 1 = n - t := by omega
          have h2 : Finset.Icc (n - (t + 1) + 1) n = insert (n - t) (Finset.Icc (n - t + 1) n) := by
            ext c; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [h2, Finset.sum_insert (by simp), ← ih (by omega), h1]
          have hbc : blockCount f (n - t) =
              (rankSeq f (n - (t + 1)) - rankSeq f (n - t)) - (rankSeq f (n - t) - rankSeq f (n - t + 1)) := by
            simp [blockCount, show n - t - 1 = n - (t + 1) by omega]
          have hconv := rankSeq_convex f (d := n - t) (by omega)
          rw [show n - t - 1 = n - (t + 1) by omega] at hconv
          omega
      have := hrec (n - k) (by omega)
      rwa [show n - (n - k) = k by omega] at this
  have hr : ∀ t, j + t ≤ n →
      rankSeq f (n - t) = ∑ c ∈ Finset.Icc 1 n, blockCount f c * (c - (n - t)) := by
    intro t
    induction t with
    | zero =>
      intro _; rw [Nat.sub_zero, hz n le_rfl]
      exact (Finset.sum_eq_zero fun c hc ↦ by simp [Finset.mem_Icc] at hc; simp [Nat.sub_eq_zero_of_le hc.2]).symm
    | succ t ih =>
      intro ht
      have hstep : rankSeq f (n - (t + 1)) = (rankSeq f (n - (t + 1)) - rankSeq f (n - t)) + rankSeq f (n - t) := by
        have := rankSeq_succ_le f (n - (t + 1))
        rw [show n - (t + 1) + 1 = n - t by omega] at this; omega
      rw [hstep, show n - t = n - (t + 1) + 1 by omega, hdiff (n - (t + 1)),
        show n - (t + 1) + 1 = n - t by omega, ih (by omega)]
      have hsplit : ∑ c ∈ Finset.Icc (n - t) n, blockCount f c =
          ∑ c ∈ Finset.Icc 1 n, blockCount f c * (if n - t ≤ c then 1 else 0) := by
        rw [← Finset.sum_filter]; refine Finset.sum_congr ?_ fun c _ ↦ by simp
        ext c; simp only [Finset.mem_Icc, Finset.mem_filter]; omega
      rw [hsplit, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun c hc ↦ ?_
      rw [← mul_add]; congr 1; split_ifs <;> omega
  by_cases hjn : n ≤ j
  · rw [hz j hjn]
    exact (Finset.sum_eq_zero fun c hc ↦ by simp [Finset.mem_Icc] at hc; simp [Nat.sub_eq_zero_of_le (le_trans hc.2 hjn)]).symm
  · have := hr (n - j) (by omega); rwa [show n - (n - j) = j by omega] at this

theorem finrank_eq_sum_blockCount_of_pow_eq_zero [FiniteDimensional K M]
    {f : Module.End K M} {n : ℕ} (hpow : (f - 1) ^ n = 0) :
    finrank K M = ∑ c ∈ Finset.Icc 1 n, blockCount f c * c := by
  simpa using rankSeq_eq_sum_blockCount_of_pow_eq_zero hpow 0

theorem finrank_eq_sum_blockCount_of_isUnipotent [FiniteDimensional K M]
    {f : Module.End K M} (hf : IsUnipotent f) :
    finrank K M = ∑ c ∈ Finset.Icc 1 (finrank K M), blockCount f c * c :=
  finrank_eq_sum_blockCount_of_pow_eq_zero (sub_one_pow_finrank_of_isUnipotent hf)

theorem blockCount_eq_single_of_finrank_ker_eq_one [FiniteDimensional K M]
    {f : Module.End K M} (hf : IsUnipotent f) (hker : finrank K (LinearMap.ker (f - 1)) = 1) (c : ℕ) :
    blockCount f c = if c = finrank K M then 1 else 0 := by
  have hsum_bc : ∑ k ∈ Finset.Icc 1 (finrank K M), blockCount f k = 1 := by
    have h1 := rankSeq_sub_succ_eq_finrank_ker_inf_range f 0
    simp only [pow_zero, LinearMap.range_one, inf_top_eq, rankSeq_zero, hker] at h1
    have h2 : rankSeq f 0 - rankSeq f 1 = ∑ k ∈ Finset.Icc 1 (finrank K M), blockCount f k := by
      rw [rankSeq_eq_sum_blockCount_of_pow_eq_zero (sub_one_pow_finrank_of_isUnipotent hf) 0,
        rankSeq_eq_sum_blockCount_of_pow_eq_zero (sub_one_pow_finrank_of_isUnipotent hf) 1,
        ← Finset.sum_tsub_distrib _ (fun k _ ↦ Nat.mul_le_mul_left _ (Nat.sub_le k 1))]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      rw [← Nat.mul_sub_left_distrib, show k - 0 - (k - 1) = 1 by omega, mul_one]
    omega
  obtain ⟨d, hd_mem, hd_pos⟩ : ∃ d ∈ Finset.Icc 1 (finrank K M), 0 < blockCount f d := by
    by_contra hall; push_neg at hall
    have : ∑ k ∈ Finset.Icc 1 (finrank K M), blockCount f k = 0 :=
      Finset.sum_eq_zero fun k hk ↦ Nat.eq_zero_of_le_zero (hall k hk)
    omega
  have hd_eq : blockCount f d = 1 ∧ ∀ k ∈ Finset.Icc 1 (finrank K M), k ≠ d → blockCount f k = 0 := by
    have hle := Finset.single_le_sum (f := blockCount f) (fun _ _ ↦ Nat.zero_le _) hd_mem
    refine ⟨by omega, fun k hk hkd ↦ ?_⟩
    have hpair : blockCount f d + blockCount f k ≤ ∑ j ∈ Finset.Icc 1 (finrank K M), blockCount f j := by
      rw [← Finset.sum_pair hkd.symm]
      exact Finset.sum_le_sum_of_subset_of_nonneg (fun x hx ↦ by simp at hx; rcases hx with rfl | rfl <;> assumption)
        (fun _ _ _ ↦ Nat.zero_le _)
    omega
  have hfin := finrank_eq_sum_blockCount_of_isUnipotent hf
  rw [Finset.sum_eq_single d (fun k hk hkd ↦ by simp [hd_eq.2 k hk hkd]) (fun h ↦ absurd hd_mem h),
    hd_eq.1, one_mul] at hfin
  subst hfin
  split_ifs with hc
  · subst hc; exact hd_eq.1
  · by_cases hmem : c ∈ Finset.Icc 1 d
    · exact hd_eq.2 c hmem hc
    · simp only [Finset.mem_Icc, not_and_or, not_le] at hmem
      rcases hmem with h0 | hgt
      · rw [show c = 0 by omega]; simp
      · exact blockCount_eq_zero_of_isUnipotent hf (by rw [← hfin]; exact hgt)

theorem rankSeq_dualMap [FiniteDimensional K M] (f : Module.End K M) (j : ℕ) :
    rankSeq f.dualMap j = rankSeq f j := by
  have hsub : (f.dualMap - 1) ^ j = ((f - 1) ^ j).dualMap := by
    have h1 : f.dualMap - 1 = (f - 1).dualMap := by ext φ x; simp
    rw [h1]; induction j with
    | zero => ext φ x; simp
    | succ j ih => rw [pow_succ', ih, pow_succ, Module.Dual.transpose_comp]; rfl
  rw [rankSeq, hsub, LinearMap.finrank_range_dualMap_eq_finrank_range]; rfl

theorem blockCount_dualMap [FiniteDimensional K M] (f : Module.End K M) (d : ℕ) :
    blockCount f.dualMap d = blockCount f d := by simp only [blockCount, rankSeq_dualMap]

theorem isUnit_of_isUnipotent {f : Module.End K M} (hf : IsUnipotent f) : IsUnit f := by
  have h := hf.isUnit_one_add; rwa [add_sub_cancel] at h

theorem isUnipotent_conj {f : Module.End K M} {g : Module.End K N} (e : M ≃ₗ[K] N)
    (he : ∀ x, e (f x) = g (e x)) (hf : IsUnipotent f) : IsUnipotent g := by
  obtain ⟨k, hk⟩ := hf
  refine ⟨k, LinearMap.ext fun y ↦ ?_⟩
  have h := pow_sub_one_conj e he k (e.symm y)
  rw [hk, LinearMap.zero_apply, map_zero, e.apply_symm_apply] at h; exact h.symm

theorem isUnipotent_one : IsUnipotent (1 : Module.End K M) := ⟨1, by simp⟩

theorem isUnipotent_prodMap {f : Module.End K M} {g : Module.End K N}
    (hf : IsUnipotent f) (hg : IsUnipotent g) : IsUnipotent (LinearMap.prodMap f g) := by
  obtain ⟨a, ha⟩ := hf; obtain ⟨b, hb⟩ := hg
  refine ⟨a + b, LinearMap.ext fun ⟨x, y⟩ ↦ ?_⟩
  have hpow : ∀ k (p : M × N), ((LinearMap.prodMap f g - 1) ^ k) p =
      (((f - 1) ^ k) p.1, ((g - 1) ^ k) p.2) := fun k ↦ by
    induction k with
    | zero => intro p; rfl
    | succ k ih => intro p; rw [pow_succ', Module.End.mul_apply, ih]; simp [pow_succ']
  rw [hpow, pow_add, pow_add, Module.End.mul_apply, Module.End.mul_apply,
    show ((f - 1) ^ a) (((f - 1) ^ b) x) = 0 by rw [ha]; rfl,
    show ((g - 1) ^ b) y = 0 by rw [hb]; rfl, map_zero]; rfl

theorem isUnipotent_piMap {ι : Type*} [Fintype ι] {P : ι → Type*}
    [∀ i, AddCommGroup (P i)] [∀ i, Module K (P i)] {f : ∀ i, Module.End K (P i)}
    (hf : ∀ i, IsUnipotent (f i)) : IsUnipotent (LinearMap.piMap f) := by
  classical
  choose n hn using hf
  refine ⟨Finset.univ.sup n, ?_⟩
  have h1 : LinearMap.piMap f - 1 = LinearMap.piMap fun i ↦ f i - 1 := by ext x i; simp
  rw [h1]
  have hpow : ∀ k, (LinearMap.piMap fun i ↦ f i - 1) ^ k = LinearMap.piMap fun i ↦ (f i - 1) ^ k := fun k ↦ by
    induction k with
    | zero => ext x i; simp
    | succ k ih => rw [pow_succ', ih]; ext x i; simp [pow_succ']
  rw [hpow]; ext x i
  have hle : n i ≤ Finset.univ.sup n := Finset.le_sup (Finset.mem_univ i)
  rw [LinearMap.piMap_apply, ← Nat.sub_add_cancel hle, pow_add, hn i, mul_zero]; rfl

theorem isUnipotent_tensorMap {f : Module.End K M} {g : Module.End K N}
    (hf : IsUnipotent f) (hg : IsUnipotent g) : IsUnipotent (TensorProduct.map f g) := by
  have hsplit : TensorProduct.map f g - 1 =
      TensorProduct.map (f - 1) g + TensorProduct.map (1 : Module.End K M) (g - 1) := by
    apply TensorProduct.ext'; intro m n
    simp [TensorProduct.sub_tmul, TensorProduct.tmul_sub]
  have hcomm : Commute (TensorProduct.map (f - 1) g) (TensorProduct.map (1 : Module.End K M) (g - 1)) := by
    rw [Commute, SemiconjBy]; apply TensorProduct.ext'; intro m n
    simp [TensorProduct.map_tmul, map_sub]
  have h1 : IsNilpotent (TensorProduct.map (f - 1) g) := by
    obtain ⟨a, ha⟩ := hf; refine ⟨a, ?_⟩
    have hp : ∀ k, TensorProduct.map (f - 1) g ^ k = TensorProduct.map ((f - 1) ^ k) (g ^ k) := fun k ↦ by
      induction k with
      | zero => apply TensorProduct.ext'; intro m n; simp
      | succ k ih => rw [pow_succ', ih, pow_succ', pow_succ']; apply TensorProduct.ext'; intro m n; simp
    rw [hp, ha, TensorProduct.map_zero_left]
  have h2 : IsNilpotent (TensorProduct.map (1 : Module.End K M) (g - 1)) := by
    obtain ⟨b, hb⟩ := hg; refine ⟨b, ?_⟩
    have hp : ∀ k, TensorProduct.map (1 : Module.End K M) (g - 1) ^ k =
        TensorProduct.map (1 : Module.End K M) ((g - 1) ^ k) := fun k ↦ by
      induction k with
      | zero => apply TensorProduct.ext'; intro m n; simp
      | succ k ih => rw [pow_succ', ih, pow_succ']; apply TensorProduct.ext'; intro m n; simp
    rw [hp, hb, TensorProduct.map_zero_right]
  rw [IsUnipotent, hsplit]; exact hcomm.isNilpotent_add h1 h2

theorem blockCount_inv_eq [FiniteDimensional K M] {f g : Module.End K M}
    (hfg : f * g = 1) (hgf : g * f = 1) (d : ℕ) : blockCount g d = blockCount f d := by
  have hr : ∀ j, rankSeq g j = rankSeq f j := fun j ↦ by
    have hEq : (g - 1) ^ j = (-g) ^ j * (f - 1) ^ j := by
      have h1 : g - 1 = (-g) * (f - 1) := by
        rw [mul_sub, neg_mul, hgf, mul_one]; abel
      have hcomm : Commute (-g) (f - 1) := by
        rw [Commute, SemiconjBy, mul_sub, sub_mul, neg_mul, mul_neg, hfg, hgf]; abel
      rw [h1, hcomm.mul_pow]
    have hunit : IsUnit ((-g) ^ j) :=
      IsUnit.pow j ⟨⟨-g, -f, by rw [neg_mul_neg, hgf], by rw [neg_mul_neg, hfg]⟩, rfl⟩
    let e : M ≃ₗ[K] M := LinearMap.GeneralLinearGroup.generalLinearEquiv K M hunit.unit
    rw [rankSeq, rankSeq, hEq]
    change finrank K (LinearMap.range (e.toLinearMap.comp ((f - 1) ^ j))) = _
    rw [LinearMap.range_comp, LinearEquiv.finrank_map_eq]
  simp only [blockCount, hr]

theorem blockCount_dual_inv_eq [FiniteDimensional K M] {f g : Module.End K M}
    (hfg : f * g = 1) (hgf : g * f = 1) (d : ℕ) :
    blockCount g.dualMap d = blockCount f d := by
  rw [blockCount_dualMap, blockCount_inv_eq hfg hgf]

theorem bijective_of_finrank_le_one {U V : Type*}
    [AddCommGroup U] [Module K U] [FiniteDimensional K U]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (f : U →ₗ[K] V) (hdim : finrank K U = finrank K V)
    (hne : finrank K U = 1 → ∃ u, f u ≠ 0) (h01 : finrank K U = 0 ∨ finrank K U = 1) :
    Function.Bijective f := by
  have hinj : Function.Injective f := by
    rcases h01 with h0 | h1
    · have : Subsingleton U := (Module.finrank_zero_iff (R := K)).mp h0
      exact fun x y _ ↦ Subsingleton.elim x y
    · obtain ⟨u, hu⟩ := hne h1
      rw [← LinearMap.ker_eq_bot]; by_contra hne_bot
      obtain ⟨v, hv_mem, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
      have hpos : 0 < finrank K (LinearMap.ker f) :=
        Module.finrank_pos_iff_exists_ne_zero.mpr ⟨⟨v, hv_mem⟩, fun h ↦ hv_ne (congrArg Subtype.val h)⟩
      have hle := Submodule.finrank_le (LinearMap.ker f)
      exact hu (LinearMap.mem_ker.mp ((Submodule.eq_top_of_finrank_eq (by omega)) ▸ Submodule.mem_top))
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hinj⟩

theorem eq_one_of_isUnipotent_of_finrank_le_one [FiniteDimensional K M]
    {f : Module.End K M} (hf : IsUnipotent f) (hle : finrank K M ≤ 1) : f = 1 := by
  have h1 := sub_one_pow_finrank_of_isUnipotent hf
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with h0 | h1'
  · have : Subsingleton M := (Module.finrank_zero_iff (R := K)).mp h0
    exact Subsingleton.elim f 1
  · rw [h1', pow_one] at h1; exact sub_eq_zero.mp h1

theorem blockCount_eq_add_of_retract [FiniteDimensional K M] [FiniteDimensional K N]
    {g : Module.End K M} {h : Module.End K N}
    (ι : M →ₗ[K] N) (π : N →ₗ[K] M) (hπι : ∀ x, π (ι x) = x)
    (hι : ∀ x, ι (g x) = h (ι x)) (hπ : ∀ y, π (h y) = g (π y)) (c : ℕ) :
    blockCount h c = blockCount g c +
      blockCount (LinearMap.restrict h (fun z hz ↦ by
        rw [LinearMap.mem_ker, hπ, LinearMap.mem_ker.mp hz, map_zero] :
          ∀ z ∈ LinearMap.ker π, h z ∈ LinearMap.ker π)) c := by
  have hker : ∀ z ∈ LinearMap.ker π, h z ∈ LinearMap.ker π := fun z hz ↦ by
    rw [LinearMap.mem_ker, hπ, LinearMap.mem_ker.mp hz, map_zero]
  let e : N ≃ₗ[K] M × LinearMap.ker π :=
    { toFun := fun y ↦ (π y, ⟨y - ι (π y), by rw [LinearMap.mem_ker, map_sub, hπι, sub_self]⟩)
      invFun := fun p ↦ ι p.1 + p.2.1
      map_add' := fun _ _ ↦ Prod.ext (map_add π _ _) (Subtype.ext (by simp [map_add]; abel))
      map_smul' := fun _ _ ↦ Prod.ext (map_smul π _ _) (Subtype.ext (by simp [map_smul, smul_sub]))
      left_inv := fun y ↦ by dsimp; abel
      right_inv := fun ⟨x, ⟨z, hz⟩⟩ ↦ by
        have hπz : π z = 0 := LinearMap.mem_ker.mp hz
        exact Prod.ext (by dsimp; rw [map_add, hπι, hπz, add_zero])
          (Subtype.ext (by dsimp; rw [map_add, hπι, hπz, add_zero, add_sub_cancel_left])) }
  rw [blockCount_conj h (LinearMap.prodMap g (LinearMap.restrict h hker)) e
      (fun y ↦ Prod.ext (hπ y) (Subtype.ext (by change h y - ι (π (h y)) = h (y - ι (π y)); rw [hπ, hι, map_sub]))) c,
    blockCount_prodMap]

theorem blockCount_le_of_retract [FiniteDimensional K M] [FiniteDimensional K N]
    {g : Module.End K M} {h : Module.End K N}
    (ι : M →ₗ[K] N) (π : N →ₗ[K] M) (hπι : ∀ x, π (ι x) = x)
    (hι : ∀ x, ι (g x) = h (ι x)) (hπ : ∀ y, π (h y) = g (π y)) (c : ℕ) :
    blockCount g c ≤ blockCount h c := by
  rw [blockCount_eq_add_of_retract ι π hπι hι hπ c]; exact Nat.le_add_right _ _

theorem blockCount_idempotent_split [FiniteDimensional K M] {P f : Module.End K M}
    (hP : P * P = P) (hcomm : Commute P f) (c : ℕ) :
    blockCount f c =
      blockCount (LinearMap.restrict f (fun x hx ↦ by
        obtain ⟨y, rfl⟩ := hx; exact ⟨f y, LinearMap.congr_fun hcomm.eq y⟩ :
          ∀ x ∈ LinearMap.range P, f x ∈ LinearMap.range P)) c +
      blockCount (LinearMap.restrict f (fun x hx ↦ by
        rw [LinearMap.mem_ker] at hx ⊢; rw [LinearMap.congr_fun hcomm.eq x, hx, map_zero] :
          ∀ x ∈ LinearMap.ker P, f x ∈ LinearMap.ker P)) c := by
  let π := P.rangeRestrict
  have hπι : ∀ x : LinearMap.range P, π (Submodule.subtype _ x) = x := fun ⟨x, y, hy⟩ ↦
    Subtype.ext (by change P x = x; rw [← hy]; exact LinearMap.congr_fun hP y)
  have hker_eq : LinearMap.ker π = LinearMap.ker P := by
    ext v; simp [π, LinearMap.mem_ker, Subtype.ext_iff]
  rw [blockCount_eq_add_of_retract (Submodule.subtype _) π hπι (fun _ ↦ rfl)
    (fun y ↦ Subtype.ext (LinearMap.congr_fun hcomm.eq y)) c]
  congr 1
  exact blockCount_conj _ _ (LinearEquiv.ofEq _ _ hker_eq) (fun _ ↦ rfl) c

theorem blockCount_tensor_id_right [FiniteDimensional K M] [FiniteDimensional K N]
    (f : Module.End K M) (d : ℕ) :
    blockCount (TensorProduct.map f (1 : Module.End K N)) d = finrank K N * blockCount f d := by
  let b := Module.finBasis K N
  let e : M ⊗[K] N ≃ₗ[K] (Fin (finrank K N) → M) :=
    (TensorProduct.congr (LinearEquiv.refl K M) b.equivFun).trans
      ((TensorProduct.piScalarRight K K M (Fin (finrank K N))).symm)
  have he : ∀ z, e (TensorProduct.map f (1 : Module.End K N) z) =
      LinearMap.piMap (fun _ : Fin (finrank K N) ↦ f) (e z) := fun z ↦ by
    induction z using TensorProduct.inductionOn with
    | tmul m n => funext i; simp [e]
    | add x y hx hy => simp [map_add, hx, hy]
  rw [blockCount_conj _ _ e he d, blockCount_piMap, Finset.sum_const, Finset.card_fin, smul_eq_mul]

theorem blockCount_tensor_id_left [FiniteDimensional K M] [FiniteDimensional K N]
    (g : Module.End K N) (d : ℕ) :
    blockCount (TensorProduct.map (1 : Module.End K M) g) d = finrank K M * blockCount g d := by
  rw [blockCount_conj _ _ (TensorProduct.comm K M N) (fun z ↦ by
    induction z using TensorProduct.inductionOn with
    | tmul m n => rfl
    | add x y hx hy => simp [map_add, hx, hy]) d, blockCount_tensor_id_right]

end JordanAndRank

section CharPAndSdim

variable {K M N : Type*} [Field K] [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]

theorem sub_one_pow_prime_pow (p : ℕ) [Fact p.Prime] [CharP K p]
    (f : Module.End K M) (e : ℕ) : (f - 1) ^ (p ^ e) = f ^ (p ^ e) - 1 := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [pow_succ, pow_mul, ih, pow_mul]
    have hcomm : Commute (f ^ p ^ e) (-1 : Module.End K M) := Commute.neg_right (Commute.one_right _)
    rw [sub_eq_add_neg, add_pow_char_of_commute (R := Module.End K M) p hcomm,
      ← pow_mul, show (-1 : Module.End K M) ^ p = -1 by
        rcases (Fact.out : p.Prime).eq_two_or_odd with rfl | hodd
        · have h2 : (2 : K) = 0 := CharP.cast_eq_zero K 2
          ext x; simp [show (-1 : K) = 1 by linear_combination -h2]
        · exact (Nat.odd_iff.mpr hodd).neg_one_pow,
      sub_eq_add_neg]

theorem jordanBlock_pow_prime_pow (p : ℕ) [Fact p.Prime] [CharP K p] {d e : ℕ} (hd : d ≤ p ^ e) :
    jordanBlock K d ^ (p ^ e) = 1 := by
  have h := sub_one_pow_prime_pow p (jordanBlock K d) e
  rw [jordanBlock_sub_one, shift_pow_eq_zero_of_le K hd] at h
  exact sub_eq_zero.mp h.symm

theorem isUnipotent_iff_exists_pow_prime_pow_eq_one (p : ℕ) [Fact p.Prime] [CharP K p]
    {f : Module.End K M} : IsUnipotent f ↔ ∃ e : ℕ, f ^ (p ^ e) = 1 := by
  constructor
  · rintro ⟨m, hm⟩
    have hle : m ≤ p ^ m := Nat.le_of_lt (Nat.lt_pow_self (Fact.out : p.Prime).one_lt)
    refine ⟨m, sub_eq_zero.mp ?_⟩
    rw [← sub_one_pow_prime_pow p f m, ← Nat.sub_add_cancel hle, pow_add, hm, mul_zero]
  · rintro ⟨e, he⟩
    exact ⟨p ^ e, by rw [sub_one_pow_prime_pow p f e, he, sub_self]⟩

theorem commute_pow_sub_one (f : Module.End K M) (k : ℕ) : Commute (f ^ k - 1) f :=
  (Commute.pow_self f k).sub_left (Commute.one_left f)

theorem map_one_add_sub_one_pow_prime {R : Type*} [Ring R] (p : ℕ) [Fact p.Prime] [CharP R p]
    (Φ : Module.End K M →* R) {D : Module.End K M} (hD : D ^ p = 0) :
    (Φ (1 + D) - 1) ^ p = 0 := by
  have h1 : (1 + D) ^ p = 1 := by
    have := sub_one_pow_prime_pow (K := K) p (1 + D) 1
    simp only [pow_one, add_sub_cancel_left] at this
    exact sub_eq_zero.mp (this.symm.trans hD)
  have hcomm : Commute (Φ (1 + D)) (-1 : R) := Commute.neg_right (Commute.one_right _)
  have hpow : (Φ (1 + D) - 1) ^ p = Φ (1 + D) ^ p - 1 := by
    rw [sub_eq_add_neg, add_pow_char_of_commute (R := R) p hcomm]
    have hneg : (-1 : R) ^ p = -1 := by
      rcases (Fact.out : p.Prime).eq_two_or_odd with rfl | hodd
      · have h2 : (2 : R) = 0 := CharP.cast_eq_zero R 2
        have : (-1 : R) = 1 := by linear_combination -h2
        simp [this]
      · exact (Nat.odd_iff.mpr hodd).neg_one_pow
    rw [hneg, sub_eq_add_neg]
  rw [hpow, ← map_pow, h1, map_one, sub_self]

theorem sdim_eq_sum_of_le (p : ℕ) [FiniteDimensional K M] {f : Module.End K M} {m : ℕ}
    (hf : IsUnipotent f) (hm : finrank K M ≤ m) :
    sdim p f = ∑ c ∈ Finset.Icc 1 m,
      (blockCount f c : ZMod p) * ((-1 : ZMod p) ^ (c + 1) * (c : ZMod p)) := by
  rw [sdim]; refine Finset.sum_subset (Finset.Icc_subset_Icc_right hm) fun c _ hc ↦ ?_
  have hgt : finrank K M < c := by
    simp only [Finset.mem_Icc, not_and_or, not_le] at hc; rcases hc with h0 | hgt
    · exfalso; omega
    · exact hgt
  simp [blockCount_eq_zero_of_isUnipotent hf hgt]

theorem sdim_jordanBlock (p : ℕ) {d : ℕ} (hd : 0 < d) :
    sdim p (jordanBlock K d) = (-1 : ZMod p) ^ (d + 1) * (d : ZMod p) := by
  rw [sdim, finrank_fin_fun]
  rw [Finset.sum_eq_single d (fun c _ hcd ↦ by simp [blockCount_jordanBlock K hd c, hcd])
    (fun h ↦ absurd (Finset.mem_Icc.mpr ⟨hd, le_rfl⟩) h)]
  simp [blockCount_jordanBlock K hd d]

theorem sdim_conj (p : ℕ) [FiniteDimensional K M] [FiniteDimensional K N]
    (f : Module.End K M) (g : Module.End K N) (e : M ≃ₗ[K] N)
    (he : ∀ x, e (f x) = g (e x)) : sdim p f = sdim p g := by
  simp only [sdim, e.finrank_eq, blockCount_conj f g e he]

theorem sdim_piMap (p : ℕ) {ι : Type*} [Fintype ι] {P : ι → Type*}
    [∀ i, AddCommGroup (P i)] [∀ i, Module K (P i)] [∀ i, FiniteDimensional K (P i)]
    (f : ∀ i, Module.End K (P i)) (hf : ∀ i, IsUnipotent (f i)) :
    sdim p (LinearMap.piMap f) = ∑ i, sdim p (f i) := by
  have hle : ∀ i, finrank K (P i) ≤ finrank K (∀ j, P j) := fun i ↦ by
    rw [Module.finrank_pi_fintype]
    exact Finset.single_le_sum (f := fun j ↦ finrank K (P j)) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
  rw [sdim]; simp_rw [sdim_eq_sum_of_le p (hf _) (hle _), blockCount_piMap, Nat.cast_sum, Finset.sum_mul]
  exact Finset.sum_comm

theorem sdim_prodMap (p : ℕ) [FiniteDimensional K M] [FiniteDimensional K N]
    {f : Module.End K M} {g : Module.End K N} (hf : IsUnipotent f) (hg : IsUnipotent g) :
    sdim p (LinearMap.prodMap f g) = sdim p f + sdim p g := by
  have h1 := sdim_eq_sum_of_le p hf (m := finrank K (M × N)) (by rw [Module.finrank_prod]; omega)
  have h2 := sdim_eq_sum_of_le p hg (m := finrank K (M × N)) (by rw [Module.finrank_prod]; omega)
  rw [sdim, h1, h2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ ↦ by rw [blockCount_prodMap, Nat.cast_add, add_mul]

theorem sdim_dualMap (p : ℕ) [FiniteDimensional K M] (f : Module.End K M) :
    sdim p f.dualMap = sdim p f := by
  simp only [sdim, Subspace.dual_finrank_eq, blockCount_dualMap]

theorem sdim_eq_zero_of_inIp (p : ℕ) [FiniteDimensional K M] {f : Module.End K M}
    (hf : InIp p f) : sdim p f = 0 := by
  rw [sdim]; refine Finset.sum_eq_zero fun c _ ↦ ?_
  by_cases h : p ∣ c
  · simp [(ZMod.natCast_eq_zero_iff c p).mpr h]
  · simp [hf c h]

theorem sdim_eq_of_sameModIp (p : ℕ) [FiniteDimensional K M] [FiniteDimensional K N]
    {f : Module.End K M} {g : Module.End K N} (hf : IsUnipotent f) (hg : IsUnipotent g)
    (h : SameModIp p f g) : sdim p f = sdim p g := by
  let m := max (finrank K M) (finrank K N)
  rw [sdim_eq_sum_of_le p hf (le_max_left _ _), sdim_eq_sum_of_le p hg (le_max_right _ _)]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  by_cases hd : p ∣ c
  · simp [(ZMod.natCast_eq_zero_iff c p).mpr hd]
  · rw [h c hd]

theorem sdim_of_hasParity (p : ℕ) [FiniteDimensional K M] {f : Module.End K M} {ε : ZMod 2}
    (hf : IsUnipotent f) (hpar : HasParity p f ε) :
    sdim p f = (if ε = 0 then -1 else 1) * (finrank K M : ZMod p) := by
  rw [finrank_eq_sum_blockCount_of_isUnipotent hf, Nat.cast_sum, Finset.mul_sum, sdim]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  by_cases hd : p ∣ c
  · simp [(ZMod.natCast_eq_zero_iff c p).mpr hd]
  · by_cases hbc : blockCount f c = 0
    · simp [hbc]
    · have hc := hpar c hd hbc
      have hsign : (-1 : ZMod p) ^ (c + 1) = if ε = 0 then -1 else 1 := by
        fin_cases ε
        · have hev : Even c := by
            rw [Nat.even_iff]; have := congrArg ZMod.val hc; simpa using this
          obtain ⟨k, rfl⟩ := hev; simp [pow_add, pow_mul]
        · have hodd : Odd c := by
            rw [Nat.odd_iff]; have := congrArg ZMod.val hc; simpa using this
          obtain ⟨k, rfl⟩ := hodd; simp [show 2 * k + 1 + 1 = 2 * (k + 1) by ring, pow_mul]
      rw [hsign]; push_cast; ring

theorem sdim_eq_rankSeq_sum [FiniteDimensional K M] (p : ℕ) {u : Module.End K M}
    (hu : IsUnipotent u) :
    sdim p u = (rankSeq u 0 : ZMod p) +
      4 * ∑ k ∈ Finset.Icc 1 (finrank K M),
        ((-1 : ZMod p) ^ k * (k : ZMod p)) * (rankSeq u k : ZMod p) := by
  let n := finrank K M
  have hzero : ∀ k, n ≤ k → rankSeq u k = 0 := fun k hk ↦ by
    rw [rankSeq, ← Nat.sub_add_cancel hk, pow_add, sub_one_pow_finrank_of_isUnipotent hu,
      mul_zero, LinearMap.range_zero, finrank_bot]
  have hbc : ∀ c ∈ Finset.Icc 1 n, (blockCount u c : ℤ) =
      (rankSeq u (c - 1) : ℤ) - 2 * (rankSeq u c : ℤ) + (rankSeq u (c + 1) : ℤ) := fun c hc ↦ by
    have hc1 : 1 ≤ c := (Finset.mem_Icc.mp hc).1
    have := rankSeq_antitone u (Nat.sub_le c 1)
    have := rankSeq_antitone u (Nat.le_succ c)
    have := rankSeq_convex u hc1
    cases c with | zero => omega | succ c => simp only [blockCount, Nat.add_sub_cancel]; omega
  have hstep : ∀ m : ℕ,
      ∑ c ∈ Finset.Icc 1 m, ((-1 : ℤ) ^ (c + 1) * (c : ℤ)) *
        ((rankSeq u (c - 1) : ℤ) - 2 * (rankSeq u c : ℤ) + (rankSeq u (c + 1) : ℤ)) =
      (rankSeq u 0 : ℤ) + 4 * (∑ k ∈ Finset.Icc 1 m, ((-1 : ℤ) ^ k * (k : ℤ)) * (rankSeq u k : ℤ)) -
        ((-1 : ℤ) ^ m * ((m + 1 : ℕ) : ℤ)) * (rankSeq u m : ℤ) +
        ((-1 : ℤ) ^ (m + 1) * (m : ℤ)) * (rankSeq u (m + 1) : ℤ) := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      have hI : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hI, Finset.sum_insert (by simp), Finset.sum_insert (by simp), ih]
      simp only [Nat.add_sub_cancel]; push_cast
      have h1 : (-1 : ℤ) ^ (m + 1) = -((-1 : ℤ) ^ m) := by rw [pow_succ]; ring
      have h2 : (-1 : ℤ) ^ (m + 1 + 1) = (-1 : ℤ) ^ m := by rw [pow_succ, h1]; ring
      rw [h2, h1]; ring
  have hint : ∑ c ∈ Finset.Icc 1 n, ((-1 : ℤ) ^ (c + 1) * (c : ℤ)) * (blockCount u c : ℤ) =
      (rankSeq u 0 : ℤ) + 4 * ∑ k ∈ Finset.Icc 1 n, ((-1 : ℤ) ^ k * (k : ℤ)) * (rankSeq u k : ℤ) := by
    rw [Finset.sum_congr rfl fun c hc ↦ by rw [hbc c hc], hstep n, hzero n le_rfl, hzero (n + 1) (by omega)]
    simp
  have hcast := congrArg (Int.cast (R := ZMod p)) hint
  push_cast at hcast
  rw [sdim]; convert hcast using 1
  refine Finset.sum_congr rfl fun c _ ↦ by ring

theorem inIp_prodMap [FiniteDimensional K M] [FiniteDimensional K N] {p : ℕ}
    {f : Module.End K M} {g : Module.End K N} (hf : InIp p f) (hg : InIp p g) :
    InIp p (LinearMap.prodMap f g) := fun c hc ↦ by
  rw [blockCount_prodMap, hf c hc, hg c hc, add_zero]

theorem inIp_piMap {ι : Type*} [Fintype ι] {P : ι → Type*}
    [∀ i, AddCommGroup (P i)] [∀ i, Module K (P i)] [∀ i, FiniteDimensional K (P i)]
    {p : ℕ} {f : ∀ i, Module.End K (P i)} (hf : ∀ i, InIp p (f i)) :
    InIp p (LinearMap.piMap f) := fun c hc ↦ by
  rw [blockCount_piMap]; exact Finset.sum_eq_zero fun i _ ↦ hf i c hc

theorem hasParity_prodMap [FiniteDimensional K M] [FiniteDimensional K N] {p : ℕ} {ε : ZMod 2}
    {f : Module.End K M} {g : Module.End K N} (hf : HasParity p f ε) (hg : HasParity p g ε) :
    HasParity p (LinearMap.prodMap f g) ε := fun c hc hne ↦ by
  rw [blockCount_prodMap] at hne
  by_cases h1 : blockCount f c = 0
  · exact hg c hc (by omega)
  · exact hf c hc h1

theorem hasParity_piMap {ι : Type*} [Fintype ι] {P : ι → Type*}
    [∀ i, AddCommGroup (P i)] [∀ i, Module K (P i)] [∀ i, FiniteDimensional K (P i)]
    {p : ℕ} {ε : ZMod 2} {f : ∀ i, Module.End K (P i)} (hf : ∀ i, HasParity p (f i) ε) :
    HasParity p (LinearMap.piMap f) ε := fun c hc hne ↦ by
  rw [blockCount_piMap] at hne
  obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  exact hf i c hc hi

theorem hasParity_conj {p : ℕ} {ε : ZMod 2} {f : Module.End K M} {g : Module.End K N}
    (e : M ≃ₗ[K] N) (he : ∀ x, e (f x) = g (e x)) (hf : HasParity p f ε) :
    HasParity p g ε := fun c hc hne ↦ hf c hc (by rwa [blockCount_conj f g e he])

theorem hasParity_of_sameModIp {p : ℕ} {ε : ZMod 2} {f : Module.End K M} {g : Module.End K N}
    (h : SameModIp p f g) (hf : HasParity p f ε) : HasParity p g ε :=
  fun c hc hne ↦ hf c hc (by rwa [h c hc])

theorem blockCount_of_sq_zero [FiniteDimensional K M] {f : Module.End K M}
    (hsq : (f - 1) ^ 2 = 0) (d : ℕ) :
    blockCount f d =
      if d = 1 then finrank K M - 2 * rankSeq f 1
      else if d = 2 then rankSeq f 1
      else 0 := by
  have hr2 : ∀ j, 2 ≤ j → rankSeq f j = 0 := fun j hj ↦ by
    rw [rankSeq, ← Nat.sub_add_cancel hj, pow_add, hsq, mul_zero, LinearMap.range_zero, finrank_bot]
  rcases d with _ | _ | _ | d
  · simp
  · simp [blockCount, rankSeq_zero, hr2 2 le_rfl]; omega
  · simp [blockCount, hr2 2 le_rfl, hr2 3 (by omega)]
  · simp [blockCount, hr2 (d + 2) (by omega), hr2 (d + 3) (by omega), hr2 (d + 4) (by omega)]

theorem sdim_of_sq_zero (p : ℕ) [FiniteDimensional K M] {f : Module.End K M}
    (hsq : (f - 1) ^ 2 = 0) :
    sdim p f = (finrank K M : ZMod p) - 4 * (rankSeq f 1 : ZMod p) := by
  have hu : IsUnipotent f := ⟨2, hsq⟩
  rw [sdim_eq_rankSeq_sum p hu, rankSeq_zero]
  have hr2 : ∀ k, 2 ≤ k → rankSeq f k = 0 := fun k hk ↦ by
    rw [rankSeq, ← Nat.sub_add_cancel hk, pow_add, hsq, mul_zero, LinearMap.range_zero, finrank_bot]
  by_cases h0 : finrank K M = 0
  · have : Subsingleton M := (Module.finrank_zero_iff (R := K)).mp h0
    have hr1 : rankSeq f 1 = 0 := by rw [rankSeq]; exact Module.finrank_zero_of_subsingleton
    simp [h0, hr1]
  · rw [Finset.sum_eq_single 1 (fun k hk hk1 ↦ by
        have hk2 : 2 ≤ k := by have := (Finset.mem_Icc.mp hk).1; omega
        simp [hr2 k hk2])
      (fun h ↦ absurd (Finset.mem_Icc.mpr ⟨le_rfl, Nat.pos_of_ne_zero h0⟩) h)]
    simp; ring

theorem sdim_one (p : ℕ) [FiniteDimensional K M] :
    sdim p (1 : Module.End K M) = (finrank K M : ZMod p) := by
  have hsq : ((1 : Module.End K M) - 1) ^ 2 = 0 := by simp
  rw [sdim_of_sq_zero p hsq]
  have : rankSeq (1 : Module.End K M) 1 = 0 := by simp [rankSeq]
  simp [this]

end CharPAndSdim

end JordanCore
