module

public import OddPBarrier.Defs
public import SpinJordan.Sanity
public import SpinJordan.Bridge.KrullSchmidt
public import Mathlib.Algebra.CharP.Frobenius
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.ExteriorPower.Basis
public import TauCeti.LinearAlgebra.ExteriorPower.Basic
public import TauCeti.LinearAlgebra.ExteriorPower.Basis
public import TauCeti.LinearAlgebra.ExteriorPower.WedgePairing

set_option linter.style.header false

/-!
# Core lemmas for odd-characteristic half-spin proof barriers (COD-338 / COD-343)

Shared algebraic machinery for the barrier modules:
* Monotonicity, convexity, direct-sum additivity, conjugacy invariance, dual invariance, and
  inverse invariance of `rankSeq` and `blockCount`.
* Characteristic-`p` unipotency via `T^(p^e) = 1`, tensor products, exterior powers, and
  symmetric powers.
* `sdim` formulas: Jordan blocks, `p`-divisible blocks, direct sums, conjugacy, `SameModIp`,
  `InIp`, and square-zero operators `(f - 1)^2 = 0`.
* Exterior duality: for any unipotent `f` on `M` of dimension `d`, `blockCount (extMap r f) c =
  blockCount (extMap (d - r) f) c` via the wedge pairing, giving odd-dimension cancellation
  `blockCount (extEven f) c = blockCount (extOdd f) c` whenever `Odd (finrank K M)`.
* **Barrier B5** (`finrank_extEven_eq_extOdd`, `results/half-spin-oddp-n1-dossier.md` §6,
  `632c10a`): `dim Λ^ev(M) = dim Λ^odd(M)` for every nonzero finite-dimensional `M`.
-/

@[expose] public section

namespace OddPBarrier

open Module SpinJordan
open scoped TensorProduct

section RankBlock

variable {K M N : Type*} [Field K] [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]

/-- `rankSeq` is nonincreasing: `rank N^(j + 1) ≤ rank N^j`. -/
theorem rankSeq_succ_le [FiniteDimensional K M] (f : Module.End K M) (j : ℕ) :
    rankSeq f (j + 1) ≤ rankSeq f j := by
  refine Submodule.finrank_mono ?_
  rintro _ ⟨x, rfl⟩
  exact ⟨(f - 1) x, by rw [pow_succ, Module.End.mul_apply]⟩

/-- `rankSeq` is antitone. -/
theorem rankSeq_antitone [FiniteDimensional K M] (f : Module.End K M) :
    Antitone (rankSeq f) :=
  antitone_nat_of_succ_le (rankSeq_succ_le f)

/-- `rank N^j - rank N^(j + 1) = dim (ker N ∩ im N^j)`. -/
theorem rankSeq_sub_succ_eq_finrank_ker_inf_range [FiniteDimensional K M]
    (f : Module.End K M) (j : ℕ) :
    rankSeq f j - rankSeq f (j + 1) =
      finrank K (LinearMap.ker (f - 1) ⊓ LinearMap.range ((f - 1) ^ j) : Submodule K M) := by
  set T := f - 1
  let g : LinearMap.range (T ^ j) →ₗ[K] M := T.comp (LinearMap.range (T ^ j)).subtype
  have hrg : LinearMap.range g = LinearMap.range (T ^ (j + 1)) := by
    ext y
    simp only [g, LinearMap.mem_range, LinearMap.comp_apply, Submodule.coe_subtype, Subtype.exists]
    constructor
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
      exact ⟨x, by rw [pow_succ', Module.End.mul_apply]⟩
    · rintro ⟨x, rfl⟩
      exact ⟨(T ^ j) x, ⟨x, rfl⟩, by rw [pow_succ', Module.End.mul_apply]⟩
  have hker : finrank K (LinearMap.ker g) =
      finrank K (LinearMap.ker T ⊓ LinearMap.range (T ^ j) : Submodule K M) := by
    let e : LinearMap.ker g ≃ₗ[K] (LinearMap.ker T ⊓ LinearMap.range (T ^ j) : Submodule K M) :=
      { toFun := fun v ↦ ⟨v.1.1, v.2, v.1.2⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        invFun := fun v ↦ ⟨⟨v.1, v.2.2⟩, v.2.1⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    exact e.finrank_eq
  have hrn := LinearMap.finrank_range_add_finrank_ker g
  rw [hrg, hker] at hrn
  change finrank K (LinearMap.range (T ^ j)) - finrank K (LinearMap.range (T ^ (j + 1))) = _
  omega

/-- Convexity of `rankSeq`: `r(d) - r(d + 1) ≤ r(d - 1) - r(d)` for `1 ≤ d`
(Frobenius rank inequality, proved directly from `ker N ∩ im N^d ≤ ker N ∩ im N^(d - 1)`). -/
theorem rankSeq_convex [FiniteDimensional K M] (f : Module.End K M) {d : ℕ} (hd : 1 ≤ d) :
    rankSeq f d - rankSeq f (d + 1) ≤ rankSeq f (d - 1) - rankSeq f d := by
  have hd' : d - 1 + 1 = d := by omega
  have h1 := rankSeq_sub_succ_eq_finrank_ker_inf_range f d
  have h2 := rankSeq_sub_succ_eq_finrank_ker_inf_range f (d - 1)
  rw [hd'] at h2
  rw [h1, h2]
  refine Submodule.finrank_mono (inf_le_inf_left _ ?_)
  rintro _ ⟨x, rfl⟩
  exact ⟨(f - 1) x, by rw [← hd', pow_succ, Module.End.mul_apply, Nat.add_sub_cancel]⟩

/-- `rankSeq` of a finite product endomorphism is the sum of the `rankSeq`s. -/
theorem rankSeq_piMap {ι : Type*} [Fintype ι] {P : ι → Type*}
    [∀ i, AddCommGroup (P i)] [∀ i, Module K (P i)] [∀ i, FiniteDimensional K (P i)]
    (g : ∀ i, Module.End K (P i)) (j : ℕ) :
    rankSeq (LinearMap.piMap g) j = ∑ i, rankSeq (g i) j := by
  have hsub : LinearMap.piMap g - 1 = LinearMap.piMap (fun i ↦ g i - 1) := by
    ext x i; simp
  have hpow : (LinearMap.piMap g - 1) ^ j = LinearMap.piMap (fun i ↦ (g i - 1) ^ j) := by
    rw [hsub]
    induction j with
    | zero => ext x i; simp
    | succ j ih =>
      rw [pow_succ, ih]
      ext x i
      simp [pow_succ, Module.End.mul_apply]
  rw [rankSeq, hpow, finrank_range_piMap]
  rfl

/-- `blockCount` is additive over finite direct sums (`LinearMap.piMap`). -/
theorem blockCount_piMap {ι : Type*} [Fintype ι] {P : ι → Type*}
    [∀ i, AddCommGroup (P i)] [∀ i, Module K (P i)] [∀ i, FiniteDimensional K (P i)]
    (g : ∀ i, Module.End K (P i)) (d : ℕ) :
    blockCount (LinearMap.piMap g) d = ∑ i, blockCount (g i) d := by
  by_cases hd : d = 0
  · subst hd
    simp [blockCount]
  · have hd1 : 1 ≤ d := by omega
    simp only [blockCount, rankSeq_piMap]
    rw [← Finset.sum_tsub_distrib _ (fun i _ ↦ rankSeq_antitone (g i) (by omega : d - 1 ≤ d)),
      ← Finset.sum_tsub_distrib _ (fun i _ ↦ rankSeq_succ_le (g i) d),
      ← Finset.sum_tsub_distrib _ (fun i _ ↦ rankSeq_convex (g i) hd1)]

/-- `blockCount` is additive over binary direct sums (`LinearMap.prodMap`). -/
theorem blockCount_prodMap [FiniteDimensional K M] [FiniteDimensional K N]
    (f : Module.End K M) (g : Module.End K N) (d : ℕ) :
    blockCount (LinearMap.prodMap f g) d = blockCount f d + blockCount g d := by
  by_cases hd : d = 0
  · subst hd; simp [blockCount]
  · have hd1 : 1 ≤ d := by omega
    have ha1 := rankSeq_antitone f (by omega : d - 1 ≤ d)
    have ha2 := rankSeq_antitone g (by omega : d - 1 ≤ d)
    have hb1 := rankSeq_succ_le f d
    have hb2 := rankSeq_succ_le g d
    have hc1 := rankSeq_convex f hd1
    have hc2 := rankSeq_convex g hd1
    simp only [blockCount, rankSeq_prodMap]
    omega

/-- `blockCount` is invariant under conjugacy (`f` and `g` intertwined by `e : M ≃ₗ[K] N`). -/
theorem blockCount_conj' (f : Module.End K M) (g : Module.End K N) (e : M ≃ₗ[K] N)
    (he : ∀ x, e (f x) = g (e x)) (d : ℕ) :
    blockCount f d = blockCount g d :=
  (blockCount_conj f g e (LinearMap.ext fun x ↦ (he x).symm) d).symm

/-- On a subsingleton module, `rankSeq f j = 0` and `blockCount f d = 0`. -/
theorem blockCount_of_subsingleton [Subsingleton M] (f : Module.End K M) (d : ℕ) :
    blockCount f d = 0 := by
  have hr : ∀ j, rankSeq f j = 0 := fun j ↦ by
    rw [rankSeq]
    exact finrank_zero_of_subsingleton
  simp [blockCount, hr]

/-- On a `0`-dimensional module, `blockCount f d = 0` for all `d`. -/
theorem blockCount_of_finrank_zero [FiniteDimensional K M] (hdim : finrank K M = 0)
    (f : Module.End K M) (d : ℕ) : blockCount f d = 0 := by
  have : Subsingleton M := Module.finrank_zero_iff.mp hdim
  exact blockCount_of_subsingleton f d

/-- On the identity endomorphism `1`, `blockCount 1 d` equals `finrank K M` if `d = 1`, else `0`. -/
theorem blockCount_one [FiniteDimensional K M] (d : ℕ) :
    blockCount (1 : Module.End K M) d = if d = 1 then finrank K M else 0 := by
  have hr0 : rankSeq (1 : Module.End K M) 0 = finrank K M := by
    rw [rankSeq, pow_zero, Module.End.one_eq_id, LinearMap.range_id, finrank_top]
  have hrpos : ∀ j, 0 < j → rankSeq (1 : Module.End K M) j = 0 := fun j hj ↦ by
    rw [rankSeq, sub_self, zero_pow hj.ne', LinearMap.range_zero, finrank_bot]
  rcases d with _ | _ | d
  · simp [blockCount]
  · simp [blockCount, hr0, hrpos 1 one_pos, hrpos 2 (by omega)]
  · simp [blockCount, hrpos (d + 1) (by omega), hrpos (d + 2) (by omega), hrpos (d + 3) (by omega)]

/-- For a nilpotent endomorphism `N` on a finite-dimensional space `M`, `N ^ finrank K M = 0`. -/
theorem pow_finrank_eq_zero_of_isNilpotent [FiniteDimensional K M] {N : Module.End K M}
    (hN : IsNilpotent N) : N ^ finrank K M = 0 := by
  obtain ⟨k, hk⟩ := hN
  have hdrop : ∀ j,
      finrank K (LinearMap.range (N ^ (j + 1))) = finrank K (LinearMap.range (N ^ j)) →
      LinearMap.range (N ^ j) = ⊥ := by
    intro j heq
    have hle : LinearMap.range (N ^ (j + 1)) ≤ LinearMap.range (N ^ j) := by
      rintro _ ⟨x, rfl⟩
      exact ⟨N x, by rw [pow_succ, Module.End.mul_apply]⟩
    have hreq : LinearMap.range (N ^ (j + 1)) = LinearMap.range (N ^ j) :=
      Submodule.eq_of_le_of_finrank_eq hle heq
    have hconst : ∀ m, LinearMap.range (N ^ (j + m)) = LinearMap.range (N ^ j) := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [← Nat.add_assoc, pow_succ', Module.End.mul_eq_comp, LinearMap.range_comp, ih,
          ← LinearMap.range_comp, ← Module.End.mul_eq_comp, ← pow_succ', hreq]
    have h0 : LinearMap.range (N ^ (j + k)) = ⊥ := by
      rw [pow_add, hk, mul_zero, LinearMap.range_zero]
    rw [← hconst k, h0]
  have hbound : ∀ j, finrank K (LinearMap.range (N ^ j)) ≤ finrank K M - j := by
    intro j
    induction j with
    | zero =>
      rw [pow_zero, Module.End.one_eq_id, LinearMap.range_id, finrank_top, Nat.sub_zero]
    | succ j ih =>
      have hle : finrank K (LinearMap.range (N ^ (j + 1))) ≤
          finrank K (LinearMap.range (N ^ j)) := by
        refine Submodule.finrank_mono ?_
        rintro _ ⟨x, rfl⟩
        exact ⟨N x, by rw [pow_succ, Module.End.mul_apply]⟩
      by_cases heq : finrank K (LinearMap.range (N ^ (j + 1))) = finrank K (LinearMap.range (N ^ j))
      · rw [heq, hdrop j heq, finrank_bot]
        exact Nat.zero_le _
      · omega
  have hfin := hbound (finrank K M)
  rw [Nat.sub_self, Nat.le_zero] at hfin
  have hbot : LinearMap.range (N ^ finrank K M) = ⊥ :=
    Submodule.finrank_eq_zero.mp hfin
  exact LinearMap.range_eq_bot.mp hbot

/-- For unipotent `f` on `M`, `(f - 1) ^ finrank K M = 0`. -/
theorem sub_one_pow_finrank_of_isUnipotent [FiniteDimensional K M] {f : Module.End K M}
    (hf : IsUnipotent f) : (f - 1) ^ finrank K M = 0 :=
  pow_finrank_eq_zero_of_isNilpotent hf

/-- For unipotent `f` on `M`, `rankSeq f j = 0` for all `j ≥ finrank K M`. -/
theorem rankSeq_eq_zero_of_isUnipotent [FiniteDimensional K M] {f : Module.End K M}
    (hf : IsUnipotent f) {j : ℕ} (hj : finrank K M ≤ j) : rankSeq f j = 0 := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hj
  rw [rankSeq, pow_add, sub_one_pow_finrank_of_isUnipotent hf, zero_mul, LinearMap.range_zero,
    finrank_bot]

/-- For unipotent `f` on `M`, `blockCount f d = 0` whenever `finrank K M < d`. -/
theorem blockCount_eq_zero_of_isUnipotent [FiniteDimensional K M] {f : Module.End K M}
    (hf : IsUnipotent f) {d : ℕ} (hd : finrank K M < d) : blockCount f d = 0 := by
  simp [blockCount, rankSeq_eq_zero_of_isUnipotent hf (by omega : finrank K M ≤ d - 1),
    rankSeq_eq_zero_of_isUnipotent hf (by omega : finrank K M ≤ d),
    rankSeq_eq_zero_of_isUnipotent hf (by omega : finrank K M ≤ d + 1)]

/-- Telescoping formula for `rankSeq` in terms of `blockCount` when `(f - 1) ^ q = 0`:
for all `k ≤ q`, `rankSeq f k = ∑ c ∈ Finset.Icc (k + 1) q, (c - k) * blockCount f c`. -/
theorem rankSeq_eq_sum_blockCount_of_pow_eq_zero [FiniteDimensional K M]
    {f : Module.End K M} {q : ℕ} (hq : (f - 1) ^ q = 0) :
    ∀ k, k ≤ q → rankSeq f k = ∑ c ∈ Finset.Icc (k + 1) q, (c - k) * blockCount f c := by
  have hrq : ∀ j, q ≤ j → rankSeq f j = 0 := fun j hj ↦ by
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hj
    rw [rankSeq, pow_add, hq, zero_mul, LinearMap.range_zero, finrank_bot]
  have hdiff : ∀ j, j ≤ q →
      rankSeq f j - rankSeq f (j + 1) = ∑ c ∈ Finset.Icc (j + 1) q, blockCount f c := by
    intro j hj
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hj
    induction d generalizing j with
    | zero =>
      have hjq : j = q := by omega
      rw [hjq, hrq q le_rfl, hrq (q + 1) (by omega), Nat.sub_self,
        Finset.Icc_eq_empty (by omega), Finset.sum_empty]
    | succ d ih =>
      have hj1 : j + 1 ≤ q := by omega
      have hrec := ih (j + 1) hj1 (by omega)
      rw [show j + 1 + 1 = j + 2 from rfl] at hrec
      have hIcc : Finset.Icc (j + 1) q = insert (j + 1) (Finset.Icc (j + 2) q) := by
        ext c; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnotmem : j + 1 ∉ Finset.Icc (j + 2) q := by simp
      rw [hIcc, Finset.sum_insert hnotmem, ← hrec]
      have hbc : blockCount f (j + 1) =
          (rankSeq f j - rankSeq f (j + 1)) - (rankSeq f (j + 1) - rankSeq f (j + 2)) := by
        simp [blockCount]
      have hconv := rankSeq_convex f (d := j + 1) (by omega)
      rw [Nat.add_sub_cancel, show j + 1 + 1 = j + 2 from rfl] at hconv
      rw [hbc]
      omega
  intro k hk
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hk
  induction d generalizing k with
  | zero =>
    have hkq : k = q := by omega
    rw [hkq, hrq q le_rfl, Finset.Icc_eq_empty (by omega), Finset.sum_empty]
  | succ d ih =>
    have hk1 : k + 1 ≤ q := by omega
    have hrec := ih (k + 1) hk1 (by omega)
    have hanti := rankSeq_succ_le f k
    have hstep := hdiff k hk
    have hsum : ∑ c ∈ Finset.Icc (k + 1) q, (c - k) * blockCount f c =
        ∑ c ∈ Finset.Icc (k + 1) q, blockCount f c +
          ∑ c ∈ Finset.Icc (k + 2) q, (c - (k + 1)) * blockCount f c := by
      have hIcc : Finset.Icc (k + 1) q = insert (k + 1) (Finset.Icc (k + 2) q) := by
        ext c; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnotmem : k + 1 ∉ Finset.Icc (k + 2) q := by simp
      rw [hIcc, Finset.sum_insert hnotmem, Finset.sum_insert hnotmem, Nat.add_sub_cancel_left,
        one_mul, add_assoc]
      congr 1
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun c hc ↦ ?_
      simp only [Finset.mem_Icc] at hc
      have h1 : c - k = 1 + (c - (k + 1)) := by omega
      rw [h1, add_mul, one_mul]
    rw [hsum, ← hstep, ← hrec]
    omega

/-- Dimension equals `∑_{c=1}^B c * blockCount f c` whenever `(f - 1) ^ B = 0`. -/
theorem finrank_eq_sum_blockCount_of_pow_eq_zero [FiniteDimensional K M]
    {f : Module.End K M} {B : ℕ} (hf : (f - 1) ^ B = 0) :
    finrank K M = ∑ c ∈ Finset.Icc 1 B, c * blockCount f c := by
  have h0 := rankSeq_eq_sum_blockCount_of_pow_eq_zero hf 0 (Nat.zero_le B)
  have hr0 : rankSeq f 0 = finrank K M := by
    rw [rankSeq, pow_zero, Module.End.one_eq_id, LinearMap.range_id, finrank_top]
  simpa only [hr0, zero_add, Nat.sub_zero] using h0

/-- Dimension equals `∑_{c=1}^{dim M} c * blockCount f c` for any unipotent `f`. -/
theorem finrank_eq_sum_blockCount_of_isUnipotent [FiniteDimensional K M]
    {f : Module.End K M} (hf : IsUnipotent f) :
    finrank K M = ∑ c ∈ Finset.Icc 1 (finrank K M), c * blockCount f c :=
  finrank_eq_sum_blockCount_of_pow_eq_zero (sub_one_pow_finrank_of_isUnipotent hf)

/-- `rankSeq` of the dual endomorphism `f.dualMap` equals `rankSeq f`. -/
theorem rankSeq_dualMap [FiniteDimensional K M] (f : Module.End K M) (j : ℕ) :
    rankSeq f.dualMap j = rankSeq f j := by
  have hpow : (f.dualMap - 1) ^ j = ((f - 1) ^ j).dualMap := by
    induction j with
    | zero => ext φ x; simp
    | succ j ih =>
      rw [pow_succ, pow_succ', ih]
      ext φ x
      simp [Module.End.mul_apply]
  rw [rankSeq, hpow, LinearMap.finrank_range_dualMap_eq_finrank_range, rankSeq]

/-- `blockCount` of the dual endomorphism `f.dualMap` equals `blockCount f`. -/
theorem blockCount_dualMap [FiniteDimensional K M] (f : Module.End K M) (d : ℕ) :
    blockCount f.dualMap d = blockCount f d := by
  simp [blockCount, rankSeq_dualMap]

/-- If `e : M ≃ₗ[K] M` is a linear automorphism, `e⁻¹` and `e` have the same `rankSeq` and
`blockCount`. -/
theorem rankSeq_symm_eq [FiniteDimensional K M] (e : M ≃ₗ[K] M) (j : ℕ) :
    rankSeq (e.symm : Module.End K M) j = rankSeq (e : Module.End K M) j := by
  have hsub : (e.symm : Module.End K M) - 1 =
      -(e.symm : Module.End K M) * ((e : Module.End K M) - 1) := by
    ext x
    simp [Module.End.mul_apply]
  have hcomm : Commute (-(e.symm : Module.End K M)) ((e : Module.End K M) - 1) := by
    rw [Commute, SemiconjBy]
    ext x
    simp [Module.End.mul_apply]
  have hpow : ((e.symm : Module.End K M) - 1) ^ j =
      (-(e.symm : Module.End K M)) ^ j * ((e : Module.End K M) - 1) ^ j := by
    rw [hsub, hcomm.mul_pow]
  have hinj : Function.Injective ((-(e.symm : Module.End K M)) ^ j) := by
    clear hpow
    induction j with
    | zero =>
      simp only [pow_zero, Module.End.one_eq_id]
      exact Function.injective_id
    | succ j ih =>
      intro x y hxy
      rw [pow_succ, Module.End.mul_apply, Module.End.mul_apply] at hxy
      exact e.symm.injective (neg_inj.mp (ih hxy))
  rw [rankSeq, hpow, Module.End.mul_eq_comp, LinearMap.range_comp, rankSeq]
  exact (Submodule.equivMapOfInjective _ hinj _).symm.finrank_eq

/-- An automorphism and its inverse have the same `blockCount`. -/
theorem blockCount_symm_eq [FiniteDimensional K M] (e : M ≃ₗ[K] M) (d : ℕ) :
    blockCount (e.symm : Module.End K M) d = blockCount (e : Module.End K M) d := by
  simp [blockCount, rankSeq_symm_eq]

/-- For an operator with `(f - 1)^2 = 0`, `blockCount f` is determined explicitly by `dim M` and
`rank (f - 1)`: `dim M - 2 * rank (f - 1)` blocks of size 1, `rank (f - 1)` blocks of size 2,
and no blocks of size `≥ 3`. -/
theorem blockCount_of_sq_zero [FiniteDimensional K M] {f : Module.End K M}
    (h2 : (f - 1) ^ 2 = 0) :
    blockCount f 1 = finrank K M - 2 * rankSeq f 1 ∧
      blockCount f 2 = rankSeq f 1 ∧
      ∀ d, 3 ≤ d → blockCount f d = 0 := by
  have hr0 : rankSeq f 0 = finrank K M := by
    rw [rankSeq, pow_zero, Module.End.one_eq_id, LinearMap.range_id, finrank_top]
  have hr2 : ∀ j, 2 ≤ j → rankSeq f j = 0 := fun j hj ↦ by
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hj
    rw [rankSeq, pow_add, h2, zero_mul, LinearMap.range_zero, finrank_bot]
  have hle : rankSeq f 1 ≤ finrank K M := by
    rw [← hr0]; exact rankSeq_succ_le f 0
  refine ⟨?_, ?_, ?_⟩
  · simp only [blockCount, Nat.sub_self, hr0, hr2 2 le_rfl, Nat.sub_zero]
    omega
  · simp only [blockCount, show (2 : ℕ) - 1 = 1 from rfl, hr2 2 le_rfl, hr2 3 (by omega),
      Nat.sub_zero]
  · intro d hd
    simp only [blockCount, hr2 (d - 1) (by omega), hr2 d (by omega), hr2 (d + 1) (by omega),
      Nat.sub_zero]

end RankBlock

section UnipotentHelpers

variable {K : Type*} [Field K]

/-- The identity endomorphism is unipotent. -/
theorem isUnipotent_one {M : Type*} [AddCommGroup M] [Module K M] :
    IsUnipotent (1 : Module.End K M) :=
  ⟨1, by simp⟩

/-- Unipotency transfers along any linear equivalence intertwining `f` and `g`. -/
theorem isUnipotent_conj {M N : Type*} [AddCommGroup M] [Module K M]
    [AddCommGroup N] [Module K N] {f : Module.End K M} {g : Module.End K N}
    (e : M ≃ₗ[K] N) (he : ∀ x, e (f x) = g (e x)) (hg : IsUnipotent g) : IsUnipotent f := by
  obtain ⟨k, hk⟩ := hg
  refine ⟨k, ?_⟩
  have hpow : ∀ t x, e (((f - 1 : Module.End K M) ^ t) x) =
      ((g - 1 : Module.End K N) ^ t) (e x) := fun t ↦ by
    induction t with
    | zero => intro x; simp
    | succ t ih =>
      intro x
      rw [pow_succ, Module.End.mul_apply, ih, pow_succ, Module.End.mul_apply]
      congr 1
      simp only [LinearMap.sub_apply, Module.End.one_apply, map_sub, he]
  apply LinearMap.ext; intro x; apply e.injective
  rw [hpow, hk, LinearMap.zero_apply, LinearMap.zero_apply, map_zero]

/-- Unipotency passes to any invariant submodule restriction. -/
theorem isUnipotent_restrict {M : Type*} [AddCommGroup M] [Module K M]
    {f : Module.End K M} (hf : IsUnipotent f) {S : Submodule K M} (hS : ∀ x ∈ S, f x ∈ S) :
    IsUnipotent (LinearMap.restrict f hS) := by
  obtain ⟨k, hk⟩ := hf
  refine ⟨k, LinearMap.ext fun x ↦ Subtype.ext ?_⟩
  have hpow : ∀ t (v : S),
      (((LinearMap.restrict f hS - 1 : Module.End K S) ^ t) v).1 =
        ((f - 1 : Module.End K M) ^ t) v.1 := fun t ↦ by
    induction t with
    | zero => intro v; rfl
    | succ t ih =>
      intro v
      rw [pow_succ, Module.End.mul_apply, ih, pow_succ, Module.End.mul_apply]
      rfl
  rw [hpow, hk]; rfl

/-- Unipotency passes to the quotient endomorphism `Submodule.mapQ P P f hP`. -/
theorem isUnipotent_mapQ {M : Type*} [AddCommGroup M] [Module K M]
    {f : Module.End K M} (hf : IsUnipotent f) {P : Submodule K M} (hP : ∀ x ∈ P, f x ∈ P) :
    IsUnipotent (Submodule.mapQ P P f hP) := by
  obtain ⟨k, hk⟩ := hf
  refine ⟨k, ?_⟩
  have hpow : ∀ (m : ℕ) (x : M),
      ((Submodule.mapQ P P f hP - 1) ^ m) (Submodule.Quotient.mk x) =
        Submodule.Quotient.mk (((f - 1) ^ m) x) := fun m ↦ by
    induction m with
    | zero => intro x; rfl
    | succ m ih =>
      intro x
      rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, ih x]
      rfl
  apply LinearMap.ext; intro q
  rcases Submodule.Quotient.mk_surjective _ q with ⟨x, rfl⟩
  rw [hpow k x, hk]; rfl

/-- Direct sum `LinearMap.prodMap f g` of two unipotent endomorphisms is unipotent. -/
theorem isUnipotent_prodMap {M N : Type*} [AddCommGroup M] [Module K M]
    [AddCommGroup N] [Module K N] {f : Module.End K M} {g : Module.End K N}
    (hf : IsUnipotent f) (hg : IsUnipotent g) : IsUnipotent (LinearMap.prodMap f g) := by
  obtain ⟨N₁, hN₁⟩ := hf
  obtain ⟨N₂, hN₂⟩ := hg
  refine ⟨max N₁ N₂, ?_⟩
  have hpow : ∀ t, (LinearMap.prodMap f g - 1 : Module.End K (M × N)) ^ t =
      LinearMap.prodMap ((f - 1 : Module.End K M) ^ t) ((g - 1 : Module.End K N) ^ t) := fun t ↦ by
    induction t with
    | zero => apply LinearMap.ext; rintro ⟨x, y⟩; rfl
    | succ t ih =>
      rw [pow_succ, ih]; apply LinearMap.ext; rintro ⟨x, y⟩
      simp [pow_succ, Module.End.mul_apply]
  rw [hpow]
  have h1 : (f - 1) ^ max N₁ N₂ = 0 := by
    rw [← Nat.add_sub_of_le (le_max_left N₁ N₂), pow_add, hN₁, zero_mul]
  have h2 : (g - 1) ^ max N₁ N₂ = 0 := by
    rw [← Nat.add_sub_of_le (le_max_right N₁ N₂), pow_add, hN₂, zero_mul]
  rw [h1, h2]; apply LinearMap.ext; rintro ⟨x, y⟩; rfl

/-- Finite direct sum `LinearMap.piMap f` of unipotent endomorphisms is unipotent. -/
theorem isUnipotent_piMap {ι : Type*} [Finite ι] {P : ι → Type*}
    [∀ i, AddCommGroup (P i)] [∀ i, Module K (P i)]
    (f : ∀ i, Module.End K (P i)) (hf : ∀ i, IsUnipotent (f i)) :
    IsUnipotent (LinearMap.piMap f) := by
  have : Fintype ι := Fintype.ofFinite ι
  let N : ι → ℕ := fun i ↦ Classical.choose (hf i)
  refine ⟨Finset.univ.sup N, ?_⟩
  have hpow : ∀ t, (LinearMap.piMap f - 1 : Module.End K (∀ i, P i)) ^ t =
      LinearMap.piMap fun i ↦ (f i - 1 : Module.End K (P i)) ^ t := fun t ↦ by
    induction t with
    | zero => apply LinearMap.ext; intro v; funext i; simp
    | succ t ih =>
      rw [pow_succ, ih]; apply LinearMap.ext; intro v; funext i
      simp [pow_succ, Module.End.mul_apply]
  rw [hpow]
  apply LinearMap.ext; intro v; funext i
  have hle : N i ≤ Finset.univ.sup N := Finset.le_sup (Finset.mem_univ i)
  have hz : (f i - 1) ^ (Finset.univ.sup N) = 0 := by
    rw [← Nat.add_sub_of_le hle, pow_add, Classical.choose_spec (hf i), zero_mul]
  change ((f i - 1) ^ (Finset.univ.sup N)) (v i) = 0; rw [hz]; rfl

end UnipotentHelpers

section UnipotentCharP

variable {K M N : Type*} [Field K] [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]

/-- Tensor product of two unipotent operators is unipotent (in any characteristic). -/
theorem IsUnipotent.tensorMap {f : Module.End K M} {g : Module.End K N}
    (hf : IsUnipotent f) (hg : IsUnipotent g) : IsUnipotent (TensorProduct.map f g) := by
  set A := TensorProduct.map (f - 1) g
  set B := TensorProduct.map (1 : Module.End K M) (g - 1)
  have hsplit : TensorProduct.map f g - 1 = A + B := by
    apply TensorProduct.ext'
    intro x y
    simp only [A, B, LinearMap.sub_apply, LinearMap.add_apply, Module.End.one_apply,
      TensorProduct.map_tmul, TensorProduct.sub_tmul, TensorProduct.tmul_sub]
    abel
  have hcomm : Commute A B := by
    rw [Commute, SemiconjBy]
    apply TensorProduct.ext'
    intro x y
    simp only [A, B, Module.End.mul_apply, TensorProduct.map_tmul, Module.End.one_apply,
      LinearMap.sub_apply]
    have hgy : g (g y - y) = g (g y) - g y := map_sub g (g y) y
    rw [hgy]
  have hA : IsNilpotent A := by
    obtain ⟨n, hn⟩ := hf
    refine ⟨n, ?_⟩
    have hp : A ^ n = TensorProduct.map ((f - 1) ^ n) (g ^ n) := by
      clear hn
      induction n with
      | zero => ext x y; simp
      | succ n ih =>
        rw [pow_succ, pow_succ, pow_succ, ih]
        apply TensorProduct.ext'
        intro x y
        simp [A, Module.End.mul_apply]
    rw [hp, hn, TensorProduct.map_zero_left]
  have hB : IsNilpotent B := by
    obtain ⟨n, hn⟩ := hg
    refine ⟨n, ?_⟩
    have hp : B ^ n = TensorProduct.map (1 : Module.End K M) ((g - 1) ^ n) := by
      clear hn
      induction n with
      | zero => ext x y; simp
      | succ n ih =>
        rw [pow_succ, pow_succ, ih]
        apply TensorProduct.ext'
        intro x y
        simp [B, Module.End.mul_apply]
    rw [hp, hn, TensorProduct.map_zero_right]
  rw [IsUnipotent, hsplit]
  exact hcomm.isNilpotent_add hA hB

/-- The `d`-th power of the `d × d` shift matrix vanishes. -/
theorem shift_pow_self (K : Type*) [Field K] (d : ℕ) : shift K d ^ d = 0 :=
  LinearMap.ext fun v ↦ funext fun i ↦ by rw [shift_pow_apply]; simp [show ¬ i.1 + d < d by omega]

/-- Every power `k ≥ d` of the `d × d` shift matrix vanishes. -/
theorem shift_pow_eq_zero_of_le (K : Type*) [Field K] {d k : ℕ} (h : d ≤ k) :
    shift K d ^ k = 0 := by
  rw [← Nat.add_sub_of_le h, pow_add, shift_pow_self, zero_mul]

/-- `extMap 0 f = 1` for every endomorphism `f`. -/
theorem extMap_zero (f : Module.End K M) : extMap 0 f = 1 := by
  apply exteriorPower.linearMap_ext
  apply AlternatingMap.ext
  intro v
  simp only [LinearMap.compAlternatingMap_apply, extMap, exteriorPower.map_apply_ιMulti,
    Module.End.one_apply]
  congr 1
  funext i
  exact Fin.elim0 i

/-- `extMap r 1 = 1` for every `r : ℕ`. -/
theorem extMap_one (r : ℕ) : extMap r (1 : Module.End K M) = 1 := by
  rw [extMap, Module.End.one_eq_id, exteriorPower.map_id, Module.End.one_eq_id]

/-- `extMap r` commutes with powers: `(extMap r f) ^ k = extMap r (f ^ k)`. -/
theorem extMap_pow (r : ℕ) (f : Module.End K M) (k : ℕ) :
    (extMap r f) ^ k = extMap r (f ^ k) := by
  induction k with
  | zero => rw [pow_zero, pow_zero, extMap_one]
  | succ k ih =>
    rw [pow_succ, pow_succ, ih, extMap, extMap, Module.End.mul_eq_comp, Module.End.mul_eq_comp,
      ← exteriorPower.map_comp]
    rfl

/-- `(extEven f) ^ k = extEven (f ^ k)`. -/
theorem extEven_pow [FiniteDimensional K M] (f : Module.End K M) (k : ℕ) :
    (extEven f) ^ k = extEven (f ^ k) := by
  induction k with
  | zero =>
    refine LinearMap.ext fun v ↦ funext fun r ↦ ?_
    change v r = extMap r.1.1 (1 : Module.End K M) (v r)
    rw [extMap_one]; rfl
  | succ k ih =>
    rw [pow_succ, ih]
    refine LinearMap.ext fun v ↦ funext fun r ↦ ?_
    change extMap r.1.1 (f ^ k) (extMap r.1.1 f (v r)) = extMap r.1.1 (f ^ k * f) (v r)
    rw [← Module.End.mul_apply, ← extMap_pow, ← pow_succ, extMap_pow, pow_succ]

/-- `(extOdd f) ^ k = extOdd (f ^ k)`. -/
theorem extOdd_pow [FiniteDimensional K M] (f : Module.End K M) (k : ℕ) :
    (extOdd f) ^ k = extOdd (f ^ k) := by
  induction k with
  | zero =>
    refine LinearMap.ext fun v ↦ funext fun r ↦ ?_
    change v r = extMap r.1.1 (1 : Module.End K M) (v r)
    rw [extMap_one]; rfl
  | succ k ih =>
    rw [pow_succ, ih]
    refine LinearMap.ext fun v ↦ funext fun r ↦ ?_
    change extMap r.1.1 (f ^ k) (extMap r.1.1 f (v r)) = extMap r.1.1 (f ^ k * f) (v r)
    rw [← Module.End.mul_apply, ← extMap_pow, ← pow_succ, extMap_pow, pow_succ]

/-- Cast between exterior powers of equal degrees. -/
noncomputable def extCast {r s : ℕ} (h : r = s) : (⋀[K]^r M) ≃ₗ[K] (⋀[K]^s M) :=
  LinearEquiv.ofEq _ _ (congrArg (fun d ↦ ⋀[K]^d M) h)

/-- `extCast` acts on alternating multilinear generators by `Fin.cast`. -/
theorem extCast_ιMulti {r s : ℕ} (h : r = s) (f : Fin r → M) :
    extCast h (exteriorPower.ιMulti K r f) = exteriorPower.ιMulti K s (f ∘ Fin.cast h.symm) := by
  subst h; rfl

/-- `extCast` intertwines `extMap`. -/
theorem extCast_extMap (u : Module.End K M) {r s : ℕ} (h : r = s) (x : ⋀[K]^r M) :
    extCast h (extMap r u x) = extMap s u (extCast h x) := by
  subst h; rfl

/-- Transporting `extMap` along a degree equality `a = b`. -/
theorem extMap_ofEq {a b : ℕ} (h : a = b) (T : Module.End K M) (x : ⋀[K]^a M) :
    extMap b T (LinearEquiv.ofEq _ _ (congrArg (fun d ↦ ⋀[K]^d M) h) x) =
      LinearEquiv.ofEq _ _ (congrArg (fun d ↦ ⋀[K]^d M) h) (extMap a T x) := by
  subst h; rfl

/-- Naturality of the exterior wedge product with respect to `extMap`. -/
theorem extMap_wedge (u : Module.End K M) (r s : ℕ) (x : ⋀[K]^r M) (y : ⋀[K]^s M) :
    extMap (r + s) u (exteriorPower.wedge K M r s x y) =
      exteriorPower.wedge K M r s (extMap r u x) (extMap s u y) := by
  have hEq : (exteriorPower.wedge K M r s).compr₂ (extMap (r + s) u) =
      (exteriorPower.wedge K M r s).compl₁₂ (extMap r u) (extMap s u) := by
    apply exteriorPower.linearMap_ext
    apply AlternatingMap.ext; intro f
    apply exteriorPower.linearMap_ext
    apply AlternatingMap.ext; intro g
    change extMap (r + s) u (exteriorPower.wedge K M r s
      (exteriorPower.ιMulti K r f) (exteriorPower.ιMulti K s g)) =
      exteriorPower.wedge K M r s (extMap r u (exteriorPower.ιMulti K r f))
        (extMap s u (exteriorPower.ιMulti K s g))
    simp only [exteriorPower.wedge_ιMulti, extMap, exteriorPower.map_apply_ιMulti]
    congr 1; funext i; cases i using Fin.addCases <;> simp
  exact LinearMap.congr_fun (LinearMap.congr_fun hEq x) y

/-- Linear equivalence on `⋀[K]^r` induced by a linear equivalence `e : M ≃ₗ[K] N`. -/
noncomputable def extMapLinearEquiv (r : ℕ) (e : M ≃ₗ[K] N) : (⋀[K]^r M) ≃ₗ[K] (⋀[K]^r N) :=
  LinearEquiv.ofLinearMap
    (exteriorPower.map r e.toLinearMap)
    (exteriorPower.map r e.symm.toLinearMap)
    (by rw [← exteriorPower.map_comp, LinearEquiv.comp_coe, LinearEquiv.symm_trans_self,
      LinearEquiv.refl_toLinearMap, exteriorPower.map_id])
    (by rw [← exteriorPower.map_comp, LinearEquiv.comp_coe, LinearEquiv.self_trans_symm,
      LinearEquiv.refl_toLinearMap, exteriorPower.map_id])

/-- Naturality of `extMapLinearEquiv`: conjugacy on `M ≃ₗ[K] N` lifts to `⋀[K]^r`. -/
theorem extMapLinearEquiv_naturality (r : ℕ) {f : Module.End K M} {g : Module.End K N}
    (e : M ≃ₗ[K] N) (he : ∀ x, e (f x) = g (e x)) (z : ⋀[K]^r M) :
    extMapLinearEquiv r e (extMap r f z) = extMap r g (extMapLinearEquiv r e z) := by
  have hcomp : (exteriorPower.map r e.toLinearMap).comp (extMap r f) =
      (extMap r g).comp (exteriorPower.map r e.toLinearMap) := by
    rw [extMap, extMap, ← exteriorPower.map_comp, ← exteriorPower.map_comp]
    congr 1; exact LinearMap.ext he
  exact LinearMap.congr_fun hcomp z

/-- Conjugate endomorphisms induce exterior powers with identical `blockCount`. -/
theorem blockCount_extMap_conj {f : Module.End K M} {g : Module.End K N} (e : M ≃ₗ[K] N)
    (he : ∀ x, e (f x) = g (e x)) (r d : ℕ) :
    blockCount (extMap r f) d = blockCount (extMap r g) d :=
  blockCount_conj' (extMap r f) (extMap r g) (extMapLinearEquiv r e)
    (extMapLinearEquiv_naturality r e he) d

variable (p : ℕ) [Fact p.Prime] [CharP K p]

/-- In characteristic `p`, `(f - 1) ^ (p ^ e) = f ^ (p ^ e) - 1`. -/
theorem sub_one_pow_prime_pow (f : Module.End K M) (e : ℕ) :
    (f - 1) ^ (p ^ e) = f ^ (p ^ e) - 1 := by
  by_cases hM : Subsingleton M
  · exact Subsingleton.elim _ _
  · have : Nontrivial M := not_subsingleton_iff_nontrivial.mp hM
    obtain ⟨m, hm⟩ := exists_ne (0 : M)
    have hinj : Function.Injective (algebraMap K (Module.End K M)) := by
      intro a b hab
      have h1 : (a - b) • m = 0 := by
        have := LinearMap.congr_fun hab m
        simp only [Module.algebraMap_end_apply] at this
        rw [sub_smul, this, sub_self]
      exact sub_eq_zero.mp ((smul_eq_zero.mp h1).resolve_right hm)
    have : CharP (Module.End K M) p := charP_of_injective_ringHom hinj p
    simpa only [one_pow] using sub_pow_char_pow_of_commute p e (Commute.one_right f)

/-- In characteristic `p`, `f` is unipotent iff `f ^ (p ^ e) = 1` for some `e`. -/
theorem isUnipotent_iff_exists_pow_prime_pow_eq_one (f : Module.End K M) :
    IsUnipotent f ↔ ∃ e : ℕ, f ^ (p ^ e) = 1 := by
  constructor
  · rintro ⟨n, hn⟩
    have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
    refine ⟨n, ?_⟩
    have hle : n ≤ p ^ n := (Nat.lt_pow_self (by omega : 1 < p)).le
    obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le hle
    have h0 : (f - 1) ^ (p ^ n) = 0 := by rw [ht, pow_add, hn, zero_mul]
    rw [sub_one_pow_prime_pow p f n, sub_eq_zero] at h0
    exact h0
  · rintro ⟨e, he⟩
    exact ⟨p ^ e, by rw [sub_one_pow_prime_pow p f e, he, sub_self]⟩

include p in
/-- In characteristic `p`, `extMap r f` is unipotent whenever `f` is unipotent. -/
theorem isUnipotent_extMap {f : Module.End K M} (hf : IsUnipotent f) (r : ℕ) :
    IsUnipotent (extMap r f) := by
  rw [isUnipotent_iff_exists_pow_prime_pow_eq_one p] at hf ⊢
  obtain ⟨e, he⟩ := hf
  exact ⟨e, by rw [extMap_pow, he, extMap_one]⟩

include p in
/-- In characteristic `p`, `extEven f` is unipotent whenever `f` is unipotent. -/
theorem isUnipotent_extEven [FiniteDimensional K M] {f : Module.End K M} (hf : IsUnipotent f) :
    IsUnipotent (extEven f) := by
  rw [isUnipotent_iff_exists_pow_prime_pow_eq_one p] at hf ⊢
  obtain ⟨e, he⟩ := hf
  refine ⟨e, ?_⟩
  rw [extEven_pow, he]
  refine LinearMap.ext fun x ↦ funext fun r ↦ ?_
  change extMap r.1.1 (1 : Module.End K M) (x r) = x r
  rw [extMap_one]; rfl

include p in
/-- In characteristic `p`, `extOdd f` is unipotent whenever `f` is unipotent. -/
theorem isUnipotent_extOdd [FiniteDimensional K M] {f : Module.End K M} (hf : IsUnipotent f) :
    IsUnipotent (extOdd f) := by
  rw [isUnipotent_iff_exists_pow_prime_pow_eq_one p] at hf ⊢
  obtain ⟨e, he⟩ := hf
  refine ⟨e, ?_⟩
  rw [extOdd_pow, he]
  refine LinearMap.ext fun x ↦ funext fun r ↦ ?_
  change extMap r.1.1 (1 : Module.End K M) (x r) = x r
  rw [extMap_one]; rfl

/-- In characteristic `p`, `jordanBlock K d ^ (p ^ e) = 1` for `d ≤ p ^ e`. -/
theorem jordanBlock_pow_prime_pow {d e : ℕ} (hd : d ≤ p ^ e) :
    jordanBlock K d ^ (p ^ e) = 1 := by
  have hN : shift K d ^ (p ^ e) = 0 := by
    rw [show p ^ e = d + (p ^ e - d) by omega, pow_add, shift_pow_self, zero_mul]
  have h := sub_one_pow_prime_pow p (jordanBlock K d) e
  rw [jordanBlock_sub_one, hN] at h
  exact (sub_eq_zero.mp h.symm)

end UnipotentCharP

section SdimLemmas

variable {K M N : Type*} [Field K] [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]

/-- `sdim p (jordanBlock K d) = (-1)^(d + 1) * d` in `ZMod p` for `1 ≤ d`. -/
theorem sdim_jordanBlock (p : ℕ) {d : ℕ} (hd : 1 ≤ d) :
    sdim p (jordanBlock K d) = (-1 : ZMod p) ^ (d + 1) * (d : ZMod p) := by
  rw [sdim, finrank_fin_fun]
  rw [Finset.sum_eq_single d]
  · rw [blockCount_jordanBlock K (by omega : 0 < d) d]
    simp
  · intro c _ hcd
    rw [blockCount_jordanBlock K (by omega : 0 < d) c]
    simp [hcd]
  · intro hnot
    exact absurd (Finset.mem_Icc.mpr ⟨hd, le_rfl⟩) hnot

/-- `sdim p (jordanBlock K d) = 0` when `p ∣ d`. -/
theorem sdim_jordanBlock_of_dvd (p : ℕ) {d : ℕ} (hd : 1 ≤ d) (hdvd : p ∣ d) :
    sdim p (jordanBlock K d) = 0 := by
  rw [sdim_jordanBlock p hd, (ZMod.natCast_eq_zero_iff d p).mpr hdvd, mul_zero]

/-- `sdim p 1 = finrank K M` in `ZMod p`. -/
theorem sdim_one (p : ℕ) [FiniteDimensional K M] :
    sdim p (1 : Module.End K M) = (finrank K M : ZMod p) := by
  by_cases h0 : finrank K M = 0
  · rw [sdim, h0]
    simp
  · rw [sdim, Finset.sum_eq_single 1]
    · rw [blockCount_one]
      simp
    · intro c _ hc1
      rw [blockCount_one]
      simp [hc1]
    · intro hnot
      exact absurd (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩) hnot

/-- `sdim p` is invariant under conjugacy. -/
theorem sdim_conj (p : ℕ) [FiniteDimensional K M] [FiniteDimensional K N]
    (f : Module.End K M) (g : Module.End K N) (e : M ≃ₗ[K] N)
    (he : ∀ x, e (f x) = g (e x)) :
    sdim p f = sdim p g := by
  rw [sdim, sdim, e.finrank_eq]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [blockCount_conj' f g e he c]

/-- Extending the summation bound of `sdim` beyond `finrank K M` does not change its value for a
unipotent operator. -/
theorem sdim_eq_sum_of_le (p : ℕ) [FiniteDimensional K M] {f : Module.End K M}
    (hf : IsUnipotent f) {B : ℕ} (hB : finrank K M ≤ B) :
    sdim p f = ∑ c ∈ Finset.Icc 1 B,
      (blockCount f c : ZMod p) * ((-1 : ZMod p) ^ (c + 1) * (c : ZMod p)) := by
  rw [sdim]
  refine Finset.sum_subset (Finset.Icc_subset_Icc_right hB) fun c hc hnot ↦ ?_
  simp only [Finset.mem_Icc] at hc hnot
  have hlt : finrank K M < c := by omega
  rw [blockCount_eq_zero_of_isUnipotent hf hlt, Nat.cast_zero, zero_mul]

/-- `sdim` is additive over direct sums of unipotent operators. -/
theorem sdim_prodMap (p : ℕ) [FiniteDimensional K M] [FiniteDimensional K N]
    {f : Module.End K M} {g : Module.End K N} (hf : IsUnipotent f) (hg : IsUnipotent g) :
    sdim p (LinearMap.prodMap f g) = sdim p f + sdim p g := by
  have hfin : finrank K (M × N) = finrank K M + finrank K N := Module.finrank_prod
  rw [sdim, hfin, sdim_eq_sum_of_le p hf (Nat.le_add_right _ _),
    sdim_eq_sum_of_le p hg (Nat.le_add_left _ _), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [blockCount_prodMap, Nat.cast_add, add_mul]

/-- `sdim` vanishes on `I_p`. -/
theorem sdim_eq_zero_of_inIp (p : ℕ) [FiniteDimensional K M] {f : Module.End K M}
    (h : InIp p f) : sdim p f = 0 := by
  rw [sdim]
  refine Finset.sum_eq_zero fun c _ ↦ ?_
  by_cases hdvd : p ∣ c
  · rw [(ZMod.natCast_eq_zero_iff c p).mpr hdvd, mul_zero, mul_zero]
  · rw [h c hdvd, Nat.cast_zero, zero_mul]

/-- Unipotent operators that agree modulo `I_p` have the same `sdim`. -/
theorem sdim_eq_of_sameModIp (p : ℕ) [FiniteDimensional K M] [FiniteDimensional K N]
    {f : Module.End K M} {g : Module.End K N} (hf : IsUnipotent f) (hg : IsUnipotent g)
    (h : SameModIp p f g) : sdim p f = sdim p g := by
  set B := max (finrank K M) (finrank K N)
  rw [sdim_eq_sum_of_le p hf (le_max_left _ _), sdim_eq_sum_of_le p hg (le_max_right _ _)]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  by_cases hdvd : p ∣ c
  · rw [(ZMod.natCast_eq_zero_iff c p).mpr hdvd, mul_zero, mul_zero, mul_zero]
  · rw [h c hdvd]

/-- For `(f - 1)^2 = 0` with `2 ≤ finrank K M`, `sdim p f = finrank K M - 4 * rank (f - 1)`
in `ZMod p`. -/
theorem sdim_of_sq_zero (p : ℕ) [FiniteDimensional K M] {f : Module.End K M}
    (h2 : (f - 1) ^ 2 = 0) (hdim : 2 ≤ finrank K M) :
    sdim p f = (finrank K M : ZMod p) - 4 * (rankSeq f 1 : ZMod p) := by
  obtain ⟨hb1, hb2, hb3⟩ := blockCount_of_sq_zero h2
  have h2r : 2 * rankSeq f 1 ≤ finrank K M := by
    have hrn := LinearMap.finrank_range_add_finrank_ker (f - 1)
    have hle : LinearMap.range (f - 1) ≤ LinearMap.ker (f - 1) := by
      rintro _ ⟨x, rfl⟩
      rw [LinearMap.mem_ker, ← Module.End.mul_apply, ← sq, h2, LinearMap.zero_apply]
    have hfin := Submodule.finrank_mono hle
    rw [rankSeq, pow_one]
    omega
  rw [sdim]
  have hsub : ({1, 2} : Finset ℕ) ⊆ Finset.Icc 1 (finrank K M) := by
    intro c hc
    simp only [Finset.mem_insert, Finset.mem_singleton] at hc
    simp only [Finset.mem_Icc]
    omega
  rw [← Finset.sum_subset hsub]
  · rw [Finset.sum_pair (by omega : (1 : ℕ) ≠ 2), hb1, hb2, Nat.cast_sub h2r, Nat.cast_mul,
      Nat.cast_ofNat]
    simp only [Nat.cast_one, pow_succ, pow_zero]
    ring
  · intro c hc hnot
    simp only [Finset.mem_Icc] at hc
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
    rw [hb3 c (by omega), Nat.cast_zero, zero_mul]

end SdimLemmas

section ExteriorDuality

variable {K M : Type*} [Field K] [AddCommGroup M] [Module K M]

/-- The determinant of a unipotent endomorphism on a finite-dimensional vector space is `1`
(in any characteristic). -/
theorem det_eq_one_of_isUnipotent [FiniteDimensional K M] {f : Module.End K M}
    (hf : IsUnipotent f) : LinearMap.det f = 1 := by
  let b := Module.finBasis K M
  let eM := LinearMap.toMatrixAlgEquiv b
  let A := eM (-(f - 1))
  have hA : IsNilpotent A := by
    obtain ⟨k, hk⟩ := hf.neg
    refine ⟨k, ?_⟩
    rw [← map_pow, hk, map_zero]
  have hcp : A.charpoly = Polynomial.X ^ Fintype.card (Fin (finrank K M)) := by
    have hnil := Matrix.isNilpotent_charpoly_sub_pow_of_isNilpotent hA
    exact sub_eq_zero.mp (IsReduced.eq_zero _ hnil)
  have hev : A.charpoly.eval 1 = (1 - A).det := by
    rw [Matrix.charpoly, ← Polynomial.coe_evalRingHom, RingHom.map_det]
    congr 1
    ext i j
    simp [Matrix.charmatrix, Matrix.scalar_apply, Matrix.one_apply, Matrix.diagonal_apply,
      apply_ite]
  have h1A : 1 - A = LinearMap.toMatrix b b f := by
    have : 1 - A = eM f := by
      dsimp [A]
      rw [map_neg, sub_neg_eq_add, map_sub, map_one, add_sub_cancel]
    exact this
  rw [← LinearMap.det_toMatrix b, ← h1A, ← hev, hcp, Polynomial.eval_pow, Polynomial.eval_X,
    one_pow]

/-- `extMap 0 f` is conjugate to `1` on `K`, so it is a single Jordan block `J_1`. -/
theorem blockCount_extMap_zero (f : Module.End K M) (d : ℕ) :
    blockCount (extMap 0 f) d = if d = 1 then 1 else 0 := by
  rw [blockCount_conj' (extMap 0 f) (1 : Module.End K K) (exteriorPower.zeroEquiv K M)
    (fun x ↦ by
      have h := LinearMap.congr_fun (exteriorPower.zeroEquiv_naturality f) x
      simpa [extMap] using h) d, blockCount_one, finrank_self]

/-- `extMap 1 f` is conjugate to `f`, so it has the same Jordan blocks. -/
theorem blockCount_extMap_one (f : Module.End K M) (d : ℕ) :
    blockCount (extMap 1 f) d = blockCount f d :=
  blockCount_conj' (extMap 1 f) f (exteriorPower.oneEquiv K M)
    (fun x ↦ LinearMap.congr_fun (exteriorPower.oneEquiv_naturality f) x) d

/-- For unipotent `f` on `M` of dimension `n`, `extMap n f = 1`, so `Λ^n(f) ≅ J_1`. -/
theorem extMap_finrank_eq_one [FiniteDimensional K M] {f : Module.End K M}
    (hf : IsUnipotent f) : extMap (finrank K M) f = 1 := by
  rw [extMap, LinearMap.map_exteriorPower_finrank_eq_det_smul, det_eq_one_of_isUnipotent hf,
    one_smul, Module.End.one_eq_id]

/-- For unipotent `f` on `M` of dimension `n`, `Λ^n(f)` has a single Jordan block `J_1`. -/
theorem blockCount_extMap_finrank [FiniteDimensional K M] {f : Module.End K M}
    (hf : IsUnipotent f) (d : ℕ) :
    blockCount (extMap (finrank K M) f) d = if d = 1 then 1 else 0 := by
  rw [extMap_finrank_eq_one hf, blockCount_one, exteriorPower.finrank_eq, Nat.choose_self]

/-- `extMap r f` is invertible whenever `f` is unipotent, with inverse `extMap r f⁻¹`. -/
noncomputable def extMapEquiv [FiniteDimensional K M] {f : Module.End K M}
    (hf : IsUnipotent f) (r : ℕ) : (⋀[K]^r M) ≃ₗ[K] (⋀[K]^r M) := by
  let u : (Module.End K M)ˣ := hf.isUnit_one_add.unit
  have hu : (u : Module.End K M) = f := by
    change 1 + (f - 1) = f
    abel
  refine LinearEquiv.ofLinearMap (extMap r f)
    (extMap r ((u⁻¹ : (Module.End K M)ˣ) : Module.End K M)) ?_ ?_
  · rw [extMap, extMap, ← exteriorPower.map_comp, ← Module.End.mul_eq_comp, ← hu, Units.mul_inv,
      Module.End.one_eq_id, exteriorPower.map_id]
  · rw [extMap, extMap, ← exteriorPower.map_comp, ← Module.End.mul_eq_comp, ← hu, Units.inv_mul,
      Module.End.one_eq_id, exteriorPower.map_id]

/-- **Exterior duality for Jordan types** (`results/half-spin-oddp-solve.md` Cor. 6.5, `f21407e`):
for any unipotent `f` on `M` of dimension `n` and `r + s = n`, `Λ^r(f)` and `Λ^s(f)` have the
exact same Jordan block counts. -/
theorem blockCount_extMap_compl [FiniteDimensional K M] {f : Module.End K M}
    (hf : IsUnipotent f) {r s : ℕ} (hrs : r + s = finrank K M) (d : ℕ) :
    blockCount (extMap r f) d = blockCount (extMap s f) d := by
  classical
  let b := Module.finBasis K M
  let vol : (⋀[K]^(finrank K M) M) ≃ₗ[K] K := b.exteriorPowerTopEquiv
  let B : (⋀[K]^r M) →ₗ[K] (⋀[K]^s M) →ₗ[K] K := exteriorPower.wedgePairing vol hrs
  have hB : (exteriorPower.wedgePairing vol hrs).IsPerfPair := inferInstance
  let e : (⋀[K]^r M) ≃ₗ[K] Module.Dual K (⋀[K]^s M) :=
    LinearEquiv.ofBijective B hB.bijective_left
  have hinv : ∀ x y, B (extMap r f x) (extMap s f y) = B x y := by
    have hcomp : B.compl₁₂ (extMap r f) (extMap s f) = B := by
      apply exteriorPower.linearMap_ext
      apply AlternatingMap.ext
      intro u
      apply exteriorPower.linearMap_ext
      apply AlternatingMap.ext
      intro v
      simp only [LinearMap.compAlternatingMap_apply, LinearMap.compl₁₂_apply,
        extMap, exteriorPower.map_apply_ιMulti, B, exteriorPower.wedgePairing,
        LinearMap.compr₂_apply, exteriorPower.wedge_ιMulti]
      have happ : Fin.append (f ∘ u) (f ∘ v) = f ∘ Fin.append u v := by
        funext i
        refine Fin.addCases ?_ ?_ i <;> intro j <;>
          simp only [Fin.append_left, Fin.append_right, Function.comp_apply]
      rw [happ]
      have hmap : ∀ {n : ℕ} (h : r + s = n) (vol' : (⋀[K]^n M) ≃ₗ[K] K)
          (h1 : extMap n f = 1),
          (h ▸ (vol' : (⋀[K]^n M) →ₗ[K] K))
            (exteriorPower.ιMulti K (r + s) (f ∘ Fin.append u v)) =
          (h ▸ (vol' : (⋀[K]^n M) →ₗ[K] K))
            (exteriorPower.ιMulti K (r + s) (Fin.append u v)) := by
        intro n h vol' h1
        subst h
        change vol' (exteriorPower.ιMulti K (r + s) (f ∘ Fin.append u v)) =
          vol' (exteriorPower.ιMulti K (r + s) (Fin.append u v))
        rw [← exteriorPower.map_apply_ιMulti, ← extMap, h1, Module.End.one_apply]
      exact hmap hrs vol (extMap_finrank_eq_one hf)
    intro x y
    exact LinearMap.congr_fun (LinearMap.congr_fun hcomp x) y
  let es : (⋀[K]^s M) ≃ₗ[K] (⋀[K]^s M) := extMapEquiv hf s
  have hconj : ∀ x, e (extMap r f x) = (es.symm : Module.End K (⋀[K]^s M)).dualMap (e x) := by
    intro x
    refine LinearMap.ext fun y ↦ ?_
    change B (extMap r f x) y = B x (es.symm y)
    have hy : y = extMap s f (es.symm y) := (es.apply_symm_apply y).symm
    conv_lhs => rw [hy]
    exact hinv x (es.symm y)
  rw [blockCount_conj' (extMap r f) (es.symm : Module.End K (⋀[K]^s M)).dualMap e hconj d,
    blockCount_dualMap, blockCount_symm_eq es d]
  rfl

/-- **Odd-dimension exterior cancellation** (`results/half-spin-oddp-n1-contra.md` §7.1, `632c10a`):
if `M` has odd dimension and `f` is unipotent, then `Λ^ev(f)` and `Λ^odd(f)` have the exact same
Jordan block counts (`δ(J_k) = 0` for odd `k`). -/
theorem blockCount_extEven_eq_extOdd_of_odd_finrank [FiniteDimensional K M]
    {f : Module.End K M} (hf : IsUnipotent f) (hodd : Odd (finrank K M)) (d : ℕ) :
    blockCount (extEven f) d = blockCount (extOdd f) d := by
  rw [extEven, extOdd, blockCount_piMap, blockCount_piMap]
  let n := finrank K M
  let φ : {r : Fin (n + 1) // Even r.1} ≃ {r : Fin (n + 1) // Odd r.1} :=
    { toFun := fun r ↦ ⟨⟨n - r.1.1, by omega⟩, by
        have hr := r.1.2
        obtain ⟨k, hk⟩ := hodd
        obtain ⟨m, hm⟩ := r.2
        exact ⟨k - m, by dsimp; omega⟩⟩
      invFun := fun r ↦ ⟨⟨n - r.1.1, by omega⟩, by
        have hr := r.1.2
        obtain ⟨k, hk⟩ := hodd
        obtain ⟨m, hm⟩ := r.2
        exact ⟨k - m, by dsimp; omega⟩⟩
      left_inv := fun r ↦ Subtype.ext (Fin.ext (by have := r.1.2; dsimp; omega))
      right_inv := fun r ↦ Subtype.ext (Fin.ext (by have := r.1.2; dsimp; omega)) }
  refine Fintype.sum_equiv φ _ _ fun r ↦ ?_
  have hr := r.1.2
  exact blockCount_extMap_compl hf (by dsimp [φ, n]; omega) d

/-- **Barrier B5 (Dimension blindness)** (`results/half-spin-oddp-n1-dossier.md` §6, `632c10a`):
for every finite-dimensional space `M` with `1 ≤ dim M`, `dim Λ^ev(M) = dim Λ^odd(M)`.
In particular, any argument using only dimensions cannot distinguish `S⁺` from `S⁻`. -/
theorem finrank_extEven_eq_extOdd [FiniteDimensional K M] (hdim : 1 ≤ finrank K M) :
    finrank K (ExtEven K M) = finrank K (ExtOdd K M) := by
  rw [Module.finrank_pi_fintype, Module.finrank_pi_fintype]
  simp only [exteriorPower.finrank_eq]
  set n := finrank K M
  have hcast : ∀ (P : ℕ → Prop) [DecidablePred P],
      (∑ r : {r : Fin (n + 1) // P r.1}, (n.choose r.1.1 : ℤ)) =
        ∑ r ∈ (Finset.range (n + 1)).filter P, (n.choose r : ℤ) := by
    intro P _
    refine Finset.sum_bij (fun r _ ↦ r.1.1)
      (fun r _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_range.mpr r.1.2, r.2⟩)
      (fun r₁ _ r₂ _ h ↦ Subtype.ext (Fin.ext h))
      (fun k hk ↦ ⟨⟨⟨k, (Finset.mem_range.mp (Finset.mem_filter.mp hk).1)⟩,
        (Finset.mem_filter.mp hk).2⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ ↦ rfl)
  suffices hsub :
      ((∑ r : {r : Fin (n + 1) // Even r.1}, n.choose r.1.1 : ℕ) : ℤ) -
      ((∑ r : {r : Fin (n + 1) // Odd r.1}, n.choose r.1.1 : ℕ) : ℤ) = 0 by
    omega
  push_cast
  rw [hcast Even, hcast Odd]
  have halt := Int.alternating_sum_range_choose_of_ne (by omega : n ≠ 0)
  have hsplit : ∑ m ∈ Finset.range (n + 1), (-1 : ℤ) ^ m * (n.choose m : ℤ) =
      (∑ m ∈ (Finset.range (n + 1)).filter Even, (n.choose m : ℤ)) -
        ∑ m ∈ (Finset.range (n + 1)).filter Odd, (n.choose m : ℤ) := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (n + 1)) Even]
    have hev : ∑ m ∈ (Finset.range (n + 1)).filter Even, (-1 : ℤ) ^ m * (n.choose m : ℤ) =
        ∑ m ∈ (Finset.range (n + 1)).filter Even, (n.choose m : ℤ) := by
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      rw [(Finset.mem_filter.mp hm).2.neg_one_pow, one_mul]
    have hodd : ∑ m ∈ (Finset.range (n + 1)).filter (fun x ↦ ¬ Even x),
          (-1 : ℤ) ^ m * (n.choose m : ℤ) =
        -(∑ m ∈ (Finset.range (n + 1)).filter Odd, (n.choose m : ℤ)) := by
      have hfil : (Finset.range (n + 1)).filter (fun x ↦ ¬ Even x) =
          (Finset.range (n + 1)).filter Odd := by
        ext m; simp [Nat.not_even_iff_odd]
      rw [hfil, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      rw [(Finset.mem_filter.mp hm).2.neg_one_pow, neg_one_mul]
    rw [hev, hodd, sub_eq_add_neg]
  rw [← hsplit, halt]

end ExteriorDuality

end OddPBarrier
