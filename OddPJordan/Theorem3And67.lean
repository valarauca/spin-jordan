module

public import OddPJordan.VerPAndGreenRecurrence
public import OddPJordan.TheoremT
public import OddPJordan.LucasClosureAndJ1Algebra
public import OddPJordan.QuietSpeciesAndSdim
public import OddPJordan.K1AndTheorem1
public import Mathlib.Data.Nat.Log

set_option linter.style.header false

/-!
# Unconditional Theorems 3, 6, 7, Proposition 4, and `solve.md` Theorems 4.1 / 6.8 / 6.9

Formalizes, completely unconditionally over any field `K` of odd prime characteristic `p` (with zero
external axioms and without assuming `(A)` or Coulembier–Etingof–Ostrik):

1. **Unconditional Property `(A)` and `Ten` congruence modulo `I_p`**:
   * `tensorParityLaw_unconditional` (`results/half-spin-oddp-solve.md` Thm. 5.2, `f21407e`).
   * `sameModIp_tensor_right`, `sameModIp_tensor_left`, `tenOp_congr_sameModIp`.
2. **Unconditional Theorem 6 (Conjecture `(C)` & `P(e) ⇒ P(p^k e)`) and `solve.md` Prop. 7.4**
   (`papers/oddp-parity-note/oddp-parity-note.md` §§3, 6, `a392de0`; `solve.md` §7, `f21407e`):
   * `theorem6_conjectureC`: `HasParity p f ε → HasParity p (tenOp K p f) ε` for ALL unipotent `f`.
   * `theorem6_mul_prime_pow` & `solve_prop74`: `P(e) → P(p^k * e)` for ALL `e ≥ 1` and `k ≥ 0`.
3. **Unconditional Theorem 7 (`sdim ∘ Ten = sdim` & `(Λ-sdim)` propagation)**
   (`oddp-parity-note.md` §§3, 6, `a392de0`; `results/half-spin-oddp-gauss-reduction.md`
   Cor. 4.4(d), `57de803`):
   * `theorem7_sdim_tenOp`: `sdim p (tenOp K p f) = sdim p f` for ALL unipotent `f`.
   * `sdimLambdaPoly`, `HasLambdaSdim`, `sdimLambdaPoly_prodMap`, `sdimLambdaPoly_piMap`.
   * `theorem7_lambda_sdim_mul_prime_pow`: `(Λ-sdim)` at `J_e` implies `(Λ-sdim)` at `J_{p^k * e}`.
   * `half_spin_sep_of_per_block_lambda_sdim`: multi-block `(Λ-sdim)` implies `S^+ ≇ S^-`.
4. **Unconditional Below-`p` Parity, Theorem 3, Prop. 4, and `solve.md` Thms. 4.1 / 6.8 / 6.9**
   (`solve.md` §§4, 6, `f21407e`; `oddp-parity-note.md` §§3, 6, `a392de0`;
   `results/half-spin-oddp-adams-extend-r2.md` §3 Rem. 2 & `results/half-spin-oddp-adams-extend.md`
   Prop. E7(3), `3bb4c16`):
   * `solve_prop64` & `solve_cor65`: `P(d)` in degrees `a < p` and `d - a < p` (even & odd `d`).
   * `theorem3_prime_pow_mul`: `P(p^k * e)` for all `1 ≤ e < p`, `k ≥ 0` (even & odd `e`).
   * `adams_extend_r2_rem2`: `Ten(J_e)` parity for `e < p` and `Λ^p(J_{2p}) ≡ J_{p² - p + 2}`.
   * `proposition4_reduction` & `proposition4_unconditional`: reduction of `P(d)` for all even `d`
     to `p ∤ d` (with condition `(ii)` discharged unconditionally by Theorem T).
   * `solve_thm41`, `solve_thm68`, `solve_thm69`, `adams_extend_propE7_3`, and
     `corollary_sec3_half_spin_sep` (multi-block half-spin separation).
-/

@[expose] public section

namespace OddPJordan

open Module SpinJordan OddPBarrier Polynomial
open scoped TensorProduct

/-! ### 1. Unconditional `(A)`, tensor congruence mod `I_p`, and `tenOp` congruence -/

section TenCongruence

variable {K : Type*} [Field K]

private lemma isUnipotent_of_conj {M N : Type*} [AddCommGroup M] [Module K M]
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

private lemma isUnipotent_restrict {V : Type*} [AddCommGroup V] [Module K V]
    {f : Module.End K V} (hf : IsUnipotent f) {S : Submodule K V} (hS : ∀ x ∈ S, f x ∈ S) :
    IsUnipotent (LinearMap.restrict f hS) := by
  obtain ⟨k, hk⟩ := hf
  refine ⟨k, LinearMap.ext fun x ↦ Subtype.ext ?_⟩
  have hpow : ∀ t (v : S),
      (((LinearMap.restrict f hS - 1 : Module.End K S) ^ t) v).1 =
      ((f - 1 : Module.End K V) ^ t) v.1 := fun t ↦ by
    induction t with
    | zero => intro v; rfl
    | succ t ih =>
      intro v
      rw [pow_succ, Module.End.mul_apply, ih, pow_succ, Module.End.mul_apply]
      rfl
  rw [hpow, hk]; rfl

private lemma commute_apply {V : Type*} [AddCommGroup V] [Module K V]
    {P f : Module.End K V} (h : Commute P f) (x : V) : P (f x) = f (P x) :=
  LinearMap.congr_fun h.eq x

private lemma isUnipotent_prodMap {M N : Type*} [AddCommGroup M] [Module K M]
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

private lemma isUnipotent_piMap {ι : Type*} [Finite ι] {M : ι → Type*}
    [∀ i, AddCommGroup (M i)] [∀ i, Module K (M i)]
    (f : ∀ i, Module.End K (M i)) (hf : ∀ i, IsUnipotent (f i)) :
    IsUnipotent (LinearMap.piMap f) := by
  have : Fintype ι := Fintype.ofFinite ι
  let N : ι → ℕ := fun i ↦ Classical.choose (hf i)
  refine ⟨Finset.univ.sup N, ?_⟩
  have hpow : ∀ t, (LinearMap.piMap f - 1 : Module.End K (∀ i, M i)) ^ t =
      LinearMap.piMap fun i ↦ (f i - 1 : Module.End K (M i)) ^ t := fun t ↦ by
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

private lemma isUnipotent_extMapBasisOp (p : ℕ) [Fact p.Prime] [CharP K p] {d : ℕ} (b : ℕ)
    {h : Module.End K (Fin d → K)} (hh : IsUnipotent h) : IsUnipotent (extMapBasisOp b h) := by
  let B := (Pi.basisFun K (Fin d)).exteriorPower b
  refine isUnipotent_of_conj B.equivFun.symm (fun x ↦ ?_) (isUnipotent_extMap p hh b)
  dsimp only [extMapBasisOp, B]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]

private lemma odd_pow_nat {n : ℕ} (hn : Odd n) (k : ℕ) : Odd (n ^ k) := by
  induction k with
  | zero => exact odd_one
  | succ k ih => rw [pow_succ]; exact ih.mul hn

/-- **Unconditional Property `(A)` (`TensorParityLaw K p`)** (`results/half-spin-oddp-solve.md`
Thm. 5.2, `f21407e`; proved from scratch via `Ver_p` bottom-layer monoidality in
`VerPAndGreenRecurrence.lean`). -/
theorem tensorParityLaw_unconditional (p : ℕ) [Fact p.Prime] [CharP K p] (hp_odd : Odd p) :
    TensorParityLaw K p := by
  have hp2 : p ≠ 2 := by obtain ⟨t, ht⟩ := hp_odd; omega
  intro m n c hm hn hc hpos
  have hm_pos : 1 ≤ m := by
    by_contra h0
    have hm0 : m = 0 := by omega
    exact hm (hm0 ▸ dvd_zero p)
  have hn_pos : 1 ≤ n := by
    by_contra h0
    have hn0 : n = 0 := by omega
    exact hn (hn0 ▸ dvd_zero p)
  have hpm : HasParity p (jordanBlock K m) (m : ZMod 2) := fun d _ hne ↦ by
    rw [blockCount_jordanBlock K hm_pos d] at hne
    have hdm : d = m := by by_contra h; simp [h] at hne
    rw [hdm]
  have hpn : HasParity p (jordanBlock K n) (n : ZMod 2) := fun d _ hne ↦ by
    rw [blockCount_jordanBlock K hn_pos d] at hne
    have hdn : d = n := by by_contra h; simp [h] at hne
    rw [hdn]
  have hten := hasParity_tensor_unconditional p hp2
    (isUnipotent_jordanBlock K m) (isUnipotent_jordanBlock K n) hpm hpn c hc hpos.ne'
  rw [hten, Nat.cast_sub (by omega : 1 ≤ m + n), Nat.cast_add, Nat.cast_one]
  have hsub_add : ∀ x : ZMod 2, x + 1 = x - 1 := fun x ↦ by fin_cases x <;> decide
  exact hsub_add ((m : ZMod 2) + (n : ZMod 2))

/-- `HasParity` transfers across `SameModIp`. -/
lemma hasParity_of_sameModIp {M N : Type*} [AddCommGroup M] [Module K M]
    [AddCommGroup N] [Module K N] {p : ℕ} {f : Module.End K M} {g : Module.End K N}
    (hsame : SameModIp p f g) {ε : ZMod 2} (hpf : HasParity p f ε) :
    HasParity p g ε := fun c hc hne ↦ hpf c hc (by rwa [hsame c hc])

/-- `HasParity` is inherited by any operator bounded above on non-`p`-divisible blocks. -/
lemma hasParity_of_le_nonDvd {M N : Type*} [AddCommGroup M] [Module K M]
    [AddCommGroup N] [Module K N] {p : ℕ} {f : Module.End K M} {g : Module.End K N}
    (hle : ∀ c, ¬ p ∣ c → blockCount f c ≤ blockCount g c) {ε : ZMod 2}
    (hpg : HasParity p g ε) : HasParity p f ε := fun c hc hne ↦ by
  apply hpg c hc
  have := hle c hc
  omega

/-- `HasParity` is preserved by `LinearMap.prodMap`. -/
lemma hasParity_prodMap {M N : Type*} [AddCommGroup M] [Module K M] [FiniteDimensional K M]
    [AddCommGroup N] [Module K N] [FiniteDimensional K N] {p : ℕ}
    {f : Module.End K M} {g : Module.End K N} {ε : ZMod 2}
    (hf : HasParity p f ε) (hg : HasParity p g ε) :
    HasParity p (LinearMap.prodMap f g) ε := fun c hc hne ↦ by
  rw [blockCount_prodMap] at hne
  by_cases h1 : blockCount f c = 0
  · exact hg c hc (by omega)
  · exact hf c hc h1

/-- `HasParity` is preserved by `LinearMap.piMap`. -/
lemma hasParity_piMap {ι : Type*} [Finite ι] {M : ι → Type*}
    [∀ i, AddCommGroup (M i)] [∀ i, Module K (M i)] [∀ i, FiniteDimensional K (M i)]
    {p : ℕ} (f : ∀ i, Module.End K (M i)) {ε : ZMod 2}
    (hf : ∀ i, HasParity p (f i) ε) :
    HasParity p (LinearMap.piMap f) ε := fun c hc hne ↦ by
  have : Fintype ι := Fintype.ofFinite ι
  rw [blockCount_piMap] at hne
  obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  exact hf i c hc hi

/-- `HasParity` holds vacuously for any operator in `I_p`. -/
lemma hasParity_of_inIp {M : Type*} [AddCommGroup M] [Module K M] {p : ℕ}
    {f : Module.End K M} (hip : InIp p f) (ε : ZMod 2) : HasParity p f ε :=
  fun c hc hne ↦ absurd (hip c hc) hne

/-- `HasParity p (jordanBlock K m) (m : ZMod 2)` for every `m ≥ 1`. -/
lemma hasParity_jordanBlock (p : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    HasParity p (jordanBlock K m) (m : ZMod 2) := fun c _ hne ↦ by
  rw [blockCount_jordanBlock K hm c] at hne
  have hcm : c = m := by by_contra h; simp [h] at hne
  rw [hcm]

/-- `SameModIp` is preserved by tensoring on the right with a unipotent operator. -/
theorem sameModIp_tensor_right (p : ℕ) [Fact p.Prime] [CharP K p] {M N₁ N₂ : Type*}
    [AddCommGroup M] [Module K M] [FiniteDimensional K M]
    [AddCommGroup N₁] [Module K N₁] [FiniteDimensional K N₁]
    [AddCommGroup N₂] [Module K N₂] [FiniteDimensional K N₂]
    {f : Module.End K M} {g₁ : Module.End K N₁} {g₂ : Module.End K N₂}
    (hf : IsUnipotent f) (hg₁ : IsUnipotent g₁) (hg₂ : IsUnipotent g₂)
    (hsame : SameModIp p g₁ g₂) :
    SameModIp p (TensorProduct.map f g₁) (TensorProduct.map f g₂) := by
  classical
  have hp : p.Prime := Fact.out
  obtain ⟨k₁, a₁, e₁, ha₁_pos, he₁, hcard₁⟩ := exists_piMap_jordanBlock hg₁
  obtain ⟨k₂, a₂, e₂, ha₂_pos, he₂, hcard₂⟩ := exists_piMap_jordanBlock hg₂
  let B := max (finrank K N₁) (finrank K N₂)
  intro c hc
  rw [blockCount_tensor_conj (f := f) (f' := f) (LinearEquiv.refl K M) e₁ (fun _ ↦ rfl) he₁ c,
    blockCount_tensor_conj (f := f) (f' := f) (LinearEquiv.refl K M) e₂ (fun _ ↦ rfl) he₂ c,
    blockCount_tensor_piMap_right, blockCount_tensor_piMap_right]
  have hgroup : ∀ {k : ℕ} (a : Fin k → ℕ) (ha_pos : ∀ j, 1 ≤ a j)
      (cnt : ℕ → ℕ) (hcard : ∀ d, 1 ≤ d → cnt d =
        (Finset.univ.filter fun j : Fin k ↦ a j = d).card)
      (hbound : ∀ j, a j ≤ B),
      (∑ j : Fin k, blockCount (TensorProduct.map f (jordanBlock K (a j))) c) =
      ∑ d ∈ (Finset.Icc 1 B).filter (fun d ↦ ¬ p ∣ d),
        cnt d * blockCount (TensorProduct.map f (jordanBlock K d)) c := by
    intro k a ha_pos cnt hcard hbound
    have hsplit : (∑ j : Fin k, blockCount (TensorProduct.map f (jordanBlock K (a j))) c) =
        ∑ j ∈ Finset.univ.filter (fun j : Fin k ↦ ¬ p ∣ a j),
          blockCount (TensorProduct.map f (jordanBlock K (a j))) c := by
      rw [← Finset.sum_subset (Finset.filter_subset (fun j : Fin k ↦ ¬ p ∣ a j) Finset.univ)]
      intro j _ hnot
      rw [Finset.mem_filter, not_and, not_not] at hnot
      have hdvd : p ∣ a j := hnot (Finset.mem_univ j)
      have hJa_ip : InIp p (jordanBlock K (a j)) := fun d hd ↦ by
        rw [blockCount_jordanBlock K (ha_pos j) d]
        have hne : d ≠ a j := fun h ↦ hd (h ▸ hdvd)
        simp [hne]
      exact inIp_tensor_right p hf (isUnipotent_jordanBlock K (a j)) hJa_ip c hc
    rw [hsplit]
    have hmaps : ∀ j ∈ Finset.univ.filter (fun j : Fin k ↦ ¬ p ∣ a j),
        a j ∈ (Finset.Icc 1 B).filter (fun d ↦ ¬ p ∣ d) := fun j hj ↦ by
      rw [Finset.mem_filter] at hj ⊢
      exact ⟨Finset.mem_Icc.mpr ⟨ha_pos j, hbound j⟩, hj.2⟩
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    rw [Finset.mem_filter, Finset.mem_Icc] at hd
    rw [Finset.sum_congr rfl (fun j hj ↦ by rw [(Finset.mem_filter.mp hj).2]),
      Finset.sum_const, smul_eq_mul, hcard d hd.1.1]
    congr 2
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨_, heq⟩ ↦ heq, fun heq ↦ ⟨heq ▸ hd.2, heq⟩⟩
  have hb₁ : ∀ j, a₁ j ≤ B := fun j ↦ by
    have hpos : 0 < blockCount g₁ (a₁ j) := by
      rw [hcard₁ (a₁ j) (ha₁_pos j)]
      exact Finset.card_pos.mpr ⟨j, (Finset.mem_filter (p := fun j₁ ↦ a₁ j₁ = a₁ j)).mpr
        ⟨Finset.mem_univ j, rfl⟩⟩
    have hle : a₁ j ≤ finrank K N₁ := by
      by_contra hgt
      have h0 := blockCount_eq_zero_of_isUnipotent hg₁ (by omega : finrank K N₁ < a₁ j)
      omega
    exact le_trans hle (le_max_left _ _)
  have hb₂ : ∀ j, a₂ j ≤ B := fun j ↦ by
    have hpos : 0 < blockCount g₂ (a₂ j) := by
      rw [hcard₂ (a₂ j) (ha₂_pos j)]
      exact Finset.card_pos.mpr ⟨j, (Finset.mem_filter (p := fun j₁ ↦ a₂ j₁ = a₂ j)).mpr
        ⟨Finset.mem_univ j, rfl⟩⟩
    have hle : a₂ j ≤ finrank K N₂ := by
      by_contra hgt
      have h0 := blockCount_eq_zero_of_isUnipotent hg₂ (by omega : finrank K N₂ < a₂ j)
      omega
    exact le_trans hle (le_max_right _ _)
  rw [hgroup a₁ ha₁_pos (blockCount g₁) hcard₁ hb₁,
    hgroup a₂ ha₂_pos (blockCount g₂) hcard₂ hb₂]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  rw [Finset.mem_filter] at hd
  rw [hsame d hd.2]

/-- `SameModIp` is preserved by tensoring on the left with a unipotent operator. -/
theorem sameModIp_tensor_left (p : ℕ) [Fact p.Prime] [CharP K p] {M₁ M₂ N : Type*}
    [AddCommGroup M₁] [Module K M₁] [FiniteDimensional K M₁]
    [AddCommGroup M₂] [Module K M₂] [FiniteDimensional K M₂]
    [AddCommGroup N] [Module K N] [FiniteDimensional K N]
    {f₁ : Module.End K M₁} {f₂ : Module.End K M₂} {g : Module.End K N}
    (hf₁ : IsUnipotent f₁) (hf₂ : IsUnipotent f₂) (hg : IsUnipotent g)
    (hsame : SameModIp p f₁ f₂) :
    SameModIp p (TensorProduct.map f₁ g) (TensorProduct.map f₂ g) := fun c hc ↦ by
  rw [blockCount_tensor_comm, blockCount_tensor_comm f₂ g]
  exact sameModIp_tensor_right p hg hf₁ hf₂ hsame c hc

/-- `tenOp K p (jordanBlock K 1)` is conjugate to `jordanBlock K 1`. -/
lemma blockCount_tenOp_jordanBlock_one (p : ℕ) [Fact p.Prime] (c : ℕ) :
    blockCount (tenOp K p (jordanBlock K 1)) c = blockCount (jordanBlock K 1) c := by
  have hjb1 : jordanBlock K 1 = 1 := by
    apply LinearMap.ext; intro w; funext i
    fin_cases i
    change w 0 + (if h : (0 : ℕ) + 1 < 1 then w ⟨1, h⟩ else 0) = w 0
    simp
  have h1 : tenOp K p (jordanBlock K 1) = 1 := by
    apply LinearMap.ext; intro v; funext α
    have hp : p.Prime := Fact.out
    change (coordAct ⟨0, hp.pos⟩ (jordanBlock K 1) (cycShiftTuple K p (Fin 1) v)) α = v α
    simp only [coordAct, cycShiftTuple, LinearMap.coe_mk, AddHom.coe_mk]
    rw [hjb1, Finset.sum_eq_single (α ⟨0, hp.pos⟩)]
    · simp only [Module.End.one_apply, Pi.single_eq_same, one_mul]
      exact congrArg v (funext fun j ↦ Subsingleton.elim _ _)
    · intro x _ hx; exact absurd (Subsingleton.elim x _) hx
    · intro h; exact absurd (Finset.mem_univ _) h
  let e : ((Fin p → Fin 1) → K) ≃ₗ[K] (Fin 1 → K) :=
    { toFun := fun v _ ↦ v (fun _ ↦ 0)
      invFun := fun w _ ↦ w 0
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun v ↦ funext fun α ↦ congrArg v (funext fun j ↦ Subsingleton.elim _ _)
      right_inv := fun w ↦ funext fun i ↦ congrArg w (Subsingleton.elim _ _) }
  rw [h1, hjb1]
  exact blockCount_conj' _ _ e (fun _ ↦ rfl) c

/-- Uncurried direct-sum operator on `(Σ j : Fin k, Fin (a j)) → K` induced by a family of
Jordan blocks `a : Fin k → ℕ`. -/
private def sigmaJordanOp {k : ℕ} (a : Fin k → ℕ) :
    Module.End K ((Σ j : Fin k, Fin (a j)) → K) where
  toFun v ji := jordanBlock K (a ji.1) (fun i ↦ v ⟨ji.1, i⟩) ji.2
  map_add' v w := funext fun ji ↦ by
    change jordanBlock K (a ji.1) ((fun i ↦ v ⟨ji.1, i⟩) + (fun i ↦ w ⟨ji.1, i⟩)) ji.2 = _
    rw [map_add]; rfl
  map_smul' c v := funext fun ji ↦ by
    change jordanBlock K (a ji.1) (c • fun i ↦ v ⟨ji.1, i⟩) ji.2 = _
    rw [map_smul]; rfl

private lemma sigmaJordanOp_conj_piMap {k : ℕ} (a : Fin k → ℕ) :
    ∃ e : ((Σ j : Fin k, Fin (a j)) → K) ≃ₗ[K] (∀ j : Fin k, Fin (a j) → K),
      ∀ v, e (sigmaJordanOp a v) = LinearMap.piMap (fun j ↦ jordanBlock K (a j)) (e v) := by
  refine ⟨{ toFun := fun v j i ↦ v ⟨j, i⟩
            invFun := fun w ji ↦ w ji.1 ji.2
            map_add' := fun _ _ ↦ rfl
            map_smul' := fun _ _ ↦ rfl
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl }, fun _ ↦ rfl⟩

private lemma isUnipotent_sigmaJordanOp {k : ℕ} (a : Fin k → ℕ) :
    IsUnipotent (sigmaJordanOp (K := K) a) := by
  obtain ⟨e, he⟩ := sigmaJordanOp_conj_piMap (K := K) a
  exact isUnipotent_of_conj e he
    (isUnipotent_piMap (fun j ↦ jordanBlock K (a j)) (fun j ↦ isUnipotent_jordanBlock K (a j)))

private lemma tenOp_sigmaJordanOp_sameModIp (p : ℕ) [Fact p.Prime] [CharP K p] :
    ∀ (k : ℕ) (a : Fin k → ℕ),
      ∀ c, ¬ p ∣ c →
        blockCount (tenOp K p (sigmaJordanOp (K := K) a)) c =
          ∑ j : Fin k, blockCount (tenOp K p (jordanBlock K (a j))) c := by
  intro k
  induction k with
  | zero =>
    intro a c _
    simp only [Finset.univ_eq_empty, Finset.sum_empty]
    have hsub : Subsingleton ((Fin p → (Σ j : Fin 0, Fin (a j))) → K) := by
      have hemp : IsEmpty (Fin p → (Σ j : Fin 0, Fin (a j))) := by
        refine ⟨fun f ↦ ?_⟩
        exact Fin.elim0 (f ⟨0, (Fact.out : p.Prime).pos⟩).1
      exact inferInstance
    exact blockCount_of_subsingleton _ c
  | succ k ih =>
    intro a c hc
    let a' : Fin k → ℕ := fun j ↦ a j.succ
    let eIdx : (Σ j : Fin (k + 1), Fin (a j)) ≃ Fin (a 0) ⊕ (Σ j : Fin k, Fin (a' j)) :=
      { toFun := fun ji ↦ Fin.cases (fun i ↦ Sum.inl i) (fun j i ↦ Sum.inr ⟨j, i⟩) ji.1 ji.2
        invFun := fun s ↦ Sum.casesOn s (fun i ↦ ⟨0, i⟩) (fun ji ↦ ⟨ji.1.succ, ji.2⟩)
        left_inv := fun ⟨j, i⟩ ↦ by cases j using Fin.cases with | zero => rfl | succ j => rfl
        right_inv := fun s ↦ by cases s with | inl i => rfl | inr ji => rfl }
    let eLin : ((Σ j : Fin (k + 1), Fin (a j)) → K) ≃ₗ[K]
        ((Fin (a 0) ⊕ (Σ j : Fin k, Fin (a' j))) → K) :=
      { toFun := fun v s ↦ v (eIdx.symm s)
        invFun := fun w ji ↦ w (eIdx ji)
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        left_inv := fun v ↦ funext fun ji ↦ congrArg v (eIdx.left_inv ji)
        right_inv := fun w ↦ funext fun s ↦ congrArg w (eIdx.right_inv s) }
    have heLin : ∀ v, eLin (sigmaJordanOp (K := K) a v) =
        sumFunOp (jordanBlock K (a 0)) (sigmaJordanOp (K := K) a') (eLin v) := fun v ↦ by
      funext s
      cases s with
      | inl i => rfl
      | inr ji => rfl
    rw [blockCount_tenOp_conj p eLin heLin c,
      tenOp_prodMap_sameModIp p (isUnipotent_jordanBlock K (a 0))
        (isUnipotent_sigmaJordanOp a') c hc,
      blockCount_prodMap, ih a' c hc, Fin.sum_univ_succ]

/-- `tenOp` kills any Jordan block of size divisible by `p`. -/
theorem tenOp_jordanBlock_inIp_of_dvd (p : ℕ) [Fact p.Prime] [CharP K p]
    {m : ℕ} (hdvd : p ∣ m) : InIp p (tenOp K p (jordanBlock K m)) := by
  by_cases hm0 : m = 0
  · subst hm0
    intro c _
    have hemp : IsEmpty (Fin p → Fin 0) :=
      ⟨fun f ↦ Fin.elim0 (f ⟨0, (Fact.out : p.Prime).pos⟩)⟩
    exact blockCount_of_subsingleton _ c
  · obtain ⟨e, rfl⟩ := hdvd
    have he : 1 ≤ e := Nat.pos_of_ne_zero fun h0 ↦ hm0 (by rw [h0, mul_zero])
    obtain ⟨eqv, heqv⟩ := exists_equiv_cyclicIndOp_jordanBlock (K := K) p he
    let eC : ((Fin p × Fin e) → K) ≃ₗ[K] (Fin p → Fin e → K) :=
      { toFun := fun v cx x ↦ v (cx, x)
        invFun := fun w cx ↦ w cx.1 cx.2
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    have heC : ∀ v, eC (curryIndOp p (jordanBlock K e) v) =
        cyclicIndOp K p (jordanBlock K e) (eC v) := fun v ↦ by
      funext j x
      dsimp only [eC, curryIndOp, cyclicIndOp, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
      by_cases h0 : j.1 = 0 <;> simp [h0]
    let eAll : (Fin (p * e) → K) ≃ₗ[K] ((Fin p × Fin e) → K) := eqv.symm.trans eC.symm
    have heAll : ∀ v, eAll (jordanBlock K (p * e) v) =
        curryIndOp p (jordanBlock K e) (eAll v) := fun v ↦ by
      apply eC.injective
      simp only [eAll, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply, heC]
      have h1 := heqv (eqv.symm v)
      rw [eqv.apply_symm_apply] at h1
      exact eqv.symm_apply_eq.mpr h1.symm
    intro c hc
    rw [blockCount_tenOp_conj p eAll heAll c]
    exact tenOp_cyclicIndOp_inIp p (isUnipotent_jordanBlock K e) c hc

/-- **`tenOp` congruence modulo `I_p`** (`results/half-spin-oddp-solve.md` Lemma 7.2, `f21407e`):
if `f : End K (I₁ → K)` and `g : End K (I₂ → K)` are unipotent with `SameModIp p f g`, then
`SameModIp p (tenOp K p f) (tenOp K p g)`. -/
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
  have h1 : ∀ v, (e₁.trans es₁.symm) (f v) = sigmaJordanOp a₁ ((e₁.trans es₁.symm) v) := fun v ↦ by
    apply es₁.injective
    simp only [LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply, he₁, hes₁]
  have h2 : ∀ v, (e₂.trans es₂.symm) (g v) = sigmaJordanOp a₂ ((e₂.trans es₂.symm) v) := fun v ↦ by
    apply es₂.injective
    simp only [LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply, he₂, hes₂]
  let B := max (Fintype.card I₁) (Fintype.card I₂)
  intro c hc
  rw [blockCount_tenOp_conj p (e₁.trans es₁.symm) h1 c,
    blockCount_tenOp_conj p (e₂.trans es₂.symm) h2 c,
    tenOp_sigmaJordanOp_sameModIp p k₁ a₁ c hc,
    tenOp_sigmaJordanOp_sameModIp p k₂ a₂ c hc]
  have hgroup : ∀ {k : ℕ} (a : Fin k → ℕ) (ha_pos : ∀ j, 1 ≤ a j)
      (cnt : ℕ → ℕ) (hbound : ∀ j, a j ≤ B)
      (hcard : ∀ d, 1 ≤ d → cnt d = (Finset.univ.filter fun j : Fin k ↦ a j = d).card),
      (∑ j : Fin k, blockCount (tenOp K p (jordanBlock K (a j))) c) =
      ∑ d ∈ (Finset.Icc 1 B).filter (fun d ↦ ¬ p ∣ d),
        cnt d * blockCount (tenOp K p (jordanBlock K d)) c := by
    intro k a ha_pos cnt hbound hcard
    have hsplit : (∑ j : Fin k, blockCount (tenOp K p (jordanBlock K (a j))) c) =
        ∑ j ∈ Finset.univ.filter (fun j : Fin k ↦ ¬ p ∣ a j),
          blockCount (tenOp K p (jordanBlock K (a j))) c := by
      rw [← Finset.sum_subset (Finset.filter_subset (fun j : Fin k ↦ ¬ p ∣ a j) Finset.univ)]
      intro j _ hnot
      rw [Finset.mem_filter, not_and, not_not] at hnot
      exact tenOp_jordanBlock_inIp_of_dvd p (hnot (Finset.mem_univ j)) c hc
    rw [hsplit]
    have hmaps : ∀ j ∈ Finset.univ.filter (fun j : Fin k ↦ ¬ p ∣ a j),
        a j ∈ (Finset.Icc 1 B).filter (fun d ↦ ¬ p ∣ d) := fun j hj ↦ by
      rw [Finset.mem_filter] at hj ⊢
      exact ⟨Finset.mem_Icc.mpr ⟨ha_pos j, hbound j⟩, hj.2⟩
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    rw [Finset.mem_filter, Finset.mem_Icc] at hd
    rw [Finset.sum_congr rfl (fun j hj ↦ by rw [(Finset.mem_filter.mp hj).2]),
      Finset.sum_const, smul_eq_mul, hcard d hd.1.1]
    congr 2
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨_, heq⟩ ↦ heq, fun heq ↦ ⟨heq ▸ hd.2, heq⟩⟩
  have hb₁ : ∀ j, a₁ j ≤ B := fun j ↦ by
    have hpos : 0 < blockCount f (a₁ j) := by
      rw [hcard₁ (a₁ j) (ha₁_pos j)]
      exact Finset.card_pos.mpr ⟨j, (Finset.mem_filter (p := fun j₁ ↦ a₁ j₁ = a₁ j)).mpr
        ⟨Finset.mem_univ j, rfl⟩⟩
    have hle : a₁ j ≤ finrank K (I₁ → K) := by
      by_contra hgt
      have h0 := blockCount_eq_zero_of_isUnipotent hf (by omega : finrank K (I₁ → K) < a₁ j)
      omega
    rw [Module.finrank_fintype_fun_eq_card] at hle
    exact le_trans hle (le_max_left _ _)
  have hb₂ : ∀ j, a₂ j ≤ B := fun j ↦ by
    have hpos : 0 < blockCount g (a₂ j) := by
      rw [hcard₂ (a₂ j) (ha₂_pos j)]
      exact Finset.card_pos.mpr ⟨j, (Finset.mem_filter (p := fun j₁ ↦ a₂ j₁ = a₂ j)).mpr
        ⟨Finset.mem_univ j, rfl⟩⟩
    have hle : a₂ j ≤ finrank K (I₂ → K) := by
      by_contra hgt
      have h0 := blockCount_eq_zero_of_isUnipotent hg (by omega : finrank K (I₂ → K) < a₂ j)
      omega
    rw [Module.finrank_fintype_fun_eq_card] at hle
    exact le_trans hle (le_max_right _ _)
  rw [hgroup a₁ ha₁_pos (blockCount f) hb₁ hcard₁,
    hgroup a₂ ha₂_pos (blockCount g) hb₂ hcard₂]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  rw [Finset.mem_filter] at hd
  rw [hsame d hd.2]

/-- `tenOp` on `sumFunOp` and `prodFunOp`: if `J_a ⊗ J_b ≡ u (mod I_p)`, then
`Ten(J_a) ⊗ Ten(J_b) ≡ Ten(u) (mod I_p)`. -/
private lemma tenOp_tensor_sameModIp (p : ℕ) [Fact p.Prime] [CharP K p] {I₁ I₂ J : Type*}
    [Fintype I₁] [DecidableEq I₁] [Fintype I₂] [DecidableEq I₂]
    [Fintype J] [DecidableEq J]
    {f₁ : Module.End K (I₁ → K)} {f₂ : Module.End K (I₂ → K)} {g : Module.End K (J → K)}
    (hf₁ : IsUnipotent f₁) (hf₂ : IsUnipotent f₂) (hg : IsUnipotent g)
    (hsame : SameModIp p (TensorProduct.map f₁ f₂) g) :
    SameModIp p (TensorProduct.map (tenOp K p f₁) (tenOp K p f₂)) (tenOp K p g) := by
  have hpf_unip : IsUnipotent (prodFunOp f₁ f₂) :=
    isUnipotent_of_conj (prodFunEquivTensor K I₁ I₂) (prodFunEquivTensor_map f₁ f₂)
      (OddPBarrier.IsUnipotent.tensorMap hf₁ hf₂)
  have hsame_pf : SameModIp p (prodFunOp f₁ f₂) g := fun c hc ↦ by
    rw [blockCount_conj' _ _ (prodFunEquivTensor K I₁ I₂) (prodFunEquivTensor_map f₁ f₂) c]
    exact hsame c hc
  intro c hc
  rw [← blockCount_tenOp_prodFunOp p f₁ f₂ c]
  exact tenOp_congr_sameModIp p hpf_unip hg hsame_pf c hc

end TenCongruence

/-! ### 2. Unconditional Theorems 6 & 7 and `solve.md` Prop. 7.4 -/

section Theorems6And7

variable {K : Type*} [Field K]

private lemma sumFunOp_isUnipotent {I₁ I₂ : Type*}
    {h₁ : Module.End K (I₁ → K)} {h₂ : Module.End K (I₂ → K)}
    (hh₁ : IsUnipotent h₁) (hh₂ : IsUnipotent h₂) :
    IsUnipotent (sumFunOp h₁ h₂) := by
  let eS : ((I₁ ⊕ I₂) → K) ≃ₗ[K] ((I₁ → K) × (I₂ → K)) :=
    { toFun := fun v ↦ (v ∘ Sum.inl, v ∘ Sum.inr)
      invFun := fun p' s ↦ Sum.casesOn s p'.1 p'.2
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun v ↦ funext fun s ↦ by cases s <;> rfl
      right_inv := fun _ ↦ rfl }
  exact isUnipotent_of_conj eS (fun _ ↦ rfl) (isUnipotent_prodMap hh₁ hh₂)

private lemma blockCount_sumFunOp {I₁ I₂ : Type*} [Finite I₁] [Finite I₂]
    (h₁ : Module.End K (I₁ → K)) (h₂ : Module.End K (I₂ → K)) (c : ℕ) :
    blockCount (sumFunOp h₁ h₂) c = blockCount h₁ c + blockCount h₂ c := by
  have : Fintype I₁ := Fintype.ofFinite I₁
  have : Fintype I₂ := Fintype.ofFinite I₂
  let eS : ((I₁ ⊕ I₂) → K) ≃ₗ[K] ((I₁ → K) × (I₂ → K)) :=
    { toFun := fun v ↦ (v ∘ Sum.inl, v ∘ Sum.inr)
      invFun := fun p' s ↦ Sum.casesOn s p'.1 p'.2
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun v ↦ funext fun s ↦ by cases s <;> rfl
      right_inv := fun _ ↦ rfl }
  rw [blockCount_conj' _ (LinearMap.prodMap h₁ h₂) eS (fun _ ↦ rfl) c, blockCount_prodMap]

private lemma prodFunOp_isUnipotent {I₁ I₂ : Type*} [Fintype I₁] [DecidableEq I₁]
    [Fintype I₂] [DecidableEq I₂]
    {h₁ : Module.End K (I₁ → K)} {h₂ : Module.End K (I₂ → K)}
    (hh₁ : IsUnipotent h₁) (hh₂ : IsUnipotent h₂) :
    IsUnipotent (prodFunOp h₁ h₂) :=
  isUnipotent_of_conj (prodFunEquivTensor K I₁ I₂) (prodFunEquivTensor_map h₁ h₂)
    (OddPBarrier.IsUnipotent.tensorMap hh₁ hh₂)

/-- **Unconditional Theorem 6 on single Jordan blocks**
(`papers/oddp-parity-note/oddp-parity-note.md` §§3, 6, `a392de0`):
for every odd prime `p`, field `K` of characteristic `p`, and `m ≥ 1`,
`HasParity p (tenOp K p (jordanBlock K m)) (m : ZMod 2)` (proved unconditionally from
Theorem 2, Theorem T, `n1-contra` Lemma 4.2, and Green's recurrence mod `I_p`, without CEO). -/
theorem theorem6_conjectureC_jordanBlock (p : ℕ) [Fact p.Prime] [CharP K p] (hp_odd : Odd p) :
    ∀ m : ℕ, 1 ≤ m → HasParity p (tenOp K p (jordanBlock K m)) (m : ZMod 2) := by
  have hp : p.Prime := Fact.out
  have hp3 : 3 ≤ p := by rcases hp_odd with ⟨t, ht⟩; have := hp.two_le; omega
  have hp2 : p ≠ 2 := by omega
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hm1
    by_cases hpdvd : p ∣ m
    · exact hasParity_of_inIp (tenOp_jordanBlock_inIp_of_dvd p hpdvd) (m : ZMod 2)
    · by_cases hm_eq1 : m = 1
      · subst hm_eq1
        intro c _ hne
        rw [blockCount_tenOp_jordanBlock_one p c, blockCount_jordanBlock K one_pos c] at hne
        have hc1 : c = 1 := by by_contra h; simp [h] at hne
        rw [hc1]
      · by_cases hm_eq2 : m = 2
        · subst hm_eq2
          apply hasParity_of_sameModIp
            (fun c hc ↦ (tenOp_jordanBlock_two_sameModIp p hp_odd c hc).symm)
          have hpos : 1 ≤ p ^ 2 - p + 2 := by nlinarith
          have hev : ((p ^ 2 - p + 2 : ℕ) : ZMod 2) = ((2 : ℕ) : ZMod 2) := by
            have h1 : Even (p ^ 2 - p + 2) := by
              obtain ⟨s, hs⟩ := odd_pow_nat hp_odd 2
              obtain ⟨t, ht⟩ := hp_odd
              have hge : p ≤ p ^ 2 := by nlinarith
              exact ⟨s - t + 1, by omega⟩
            rcases h1 with ⟨r, hr⟩
            rw [hr, show r + r = 2 * r by omega, Nat.cast_mul,
              show ((2 : ℕ) : ZMod 2) = 0 from rfl, zero_mul]
          rw [← hev]
          exact hasParity_jordanBlock p hpos
        · by_cases hltp : m < p
          · set k := m - 1
            have hk2 : 2 ≤ k := by omega
            have hk_ndvd : ¬ p ∣ k := fun h ↦ by
              have := Nat.le_of_dvd (by omega) h; omega
            have hmul_same : SameModIp p
                (TensorProduct.map (jordanBlock K 2) (jordanBlock K k))
                (sumFunOp (jordanBlock K (k + 1)) (jordanBlock K (k - 1))) := fun c _ ↦ by
              rw [blockCount_tensor_jordanBlock_two p hk2 hk_ndvd c,
                blockCount_sumFunOp, blockCount_jordanBlock K (by omega) c,
                blockCount_jordanBlock K (by omega) c]
            have hten_same := tenOp_tensor_sameModIp p
              (isUnipotent_jordanBlock K 2) (isUnipotent_jordanBlock K k)
              (sumFunOp_isUnipotent (isUnipotent_jordanBlock K (k + 1))
                (isUnipotent_jordanBlock K (k - 1))) hmul_same
            have hpar_lhs : HasParity p
                (TensorProduct.map (tenOp K p (jordanBlock K 2))
                  (tenOp K p (jordanBlock K k))) (m : ZMod 2) := by
              have h2 := ih 2 (by omega) (by omega)
              have hk := ih k (by omega) (by omega)
              have hten := hasParity_tensor_unconditional p hp2
                (isUnipotent_tenOp p (isUnipotent_jordanBlock K 2))
                (isUnipotent_tenOp p (isUnipotent_jordanBlock K k)) h2 hk
              have hpar_eq : ((2 : ℕ) : ZMod 2) + (k : ZMod 2) + 1 = (m : ZMod 2) := by
                have hm_eq : m = k + 1 := by omega
                rw [hm_eq, Nat.cast_add, Nat.cast_one]
                have h2z : ((2 : ℕ) : ZMod 2) = 0 := rfl
                rw [h2z, zero_add]
              rwa [hpar_eq] at hten
            refine hasParity_of_le_nonDvd ?_ hpar_lhs
            intro c hc
            rw [hten_same c hc,
              tenOp_prodMap_sameModIp p (isUnipotent_jordanBlock K (k + 1))
                (isUnipotent_jordanBlock K (k - 1)) c hc,
              blockCount_prodMap]
            have hm_eq : k + 1 = m := by omega
            rw [hm_eq]; omega
          · have hgtp : p < m := by
              have hne : m ≠ p := fun h ↦ hpdvd (h ▸ dvd_refl p)
              omega
            set i := Nat.log p m
            have hi : 1 ≤ i := Nat.le_log_of_pow_le hp.one_lt (by rw [pow_one]; omega)
            set q := p ^ i with hq_def
            have hq_le : q ≤ m := Nat.pow_log_le_self p (by omega)
            have hm_lt : m < p * q := by
              have hlt := Nat.lt_pow_succ_log_self hp.one_lt m
              rw [pow_succ', ← hq_def] at hlt; exact hlt
            have hq_pos : 1 ≤ q := pow_pos hp.pos i
            have hq_odd : Odd q := odd_pow_nat hp_odd i
            set a := m / q
            set b := m % q
            have hm_eq : a * q + b = m := by rw [mul_comm]; exact Nat.div_add_mod m q
            have ha1 : 1 ≤ a := Nat.div_pos hq_le hq_pos
            have ha_le : a ≤ p - 1 := by
              have : a < p := by
                rw [Nat.div_lt_iff_lt_mul hq_pos]; linarith
              omega
            have hb_lt : b < q := Nat.mod_lt m hq_pos
            have hb1 : 1 ≤ b := by
              by_contra h0
              have hb0 : b = 0 := by omega
              have hdvd : p ∣ m := by
                have hqp : p ∣ q := dvd_pow_self p (by omega)
                rw [← hm_eq, hb0, add_zero]; exact dvd_mul_of_dvd_right hqp a
              exact hpdvd hdvd
            by_cases ha_eq1 : a = 1
            · rw [ha_eq1, one_mul] at hm_eq
              by_cases hb_eq1 : b = 1
              · have hm_q1 : m = q + 1 := by omega
                rw [hm_q1]
                have hpar0 : ((q + 1 : ℕ) : ZMod 2) = 0 := by
                  obtain ⟨t, ht⟩ := hq_odd
                  rw [ht, show 2 * t + 1 + 1 = 2 * (t + 1) by omega, Nat.cast_mul,
                    show ((2 : ℕ) : ZMod 2) = 0 from rfl, zero_mul]
                rw [hpar0]
                intro c hc hne
                by_contra hne0
                have hc_odd : Odd c := by
                  rcases Nat.even_or_odd c with ⟨t, ht⟩ | ho
                  · exfalso; apply hne0
                    rw [ht, show t + t = 2 * t by omega, Nat.cast_mul,
                      show ((2 : ℕ) : ZMod 2) = 0 from rfl, zero_mul]
                  · exact ho
                exact hne (theoremT_even_parity p hp_odd hi c hc hc_odd)
              · have hm_qb : m = q + b := by omega
                have hsame_qb : SameModIp p
                    (TensorProduct.map (jordanBlock K (q + 1)) (jordanBlock K b))
                    (jordanBlock K m) := fun c hc ↦ by
                  rw [hq_def, blockCount_tensor_jordanBlock_add_one_le p hb1 (by omega) c,
                    ← hq_def, blockCount_jordanBlock K hm1 c]
                  have hc_neq : c ≠ q := fun h ↦ hc (h ▸ dvd_pow_self p (by omega))
                  simp [hc_neq, hm_qb]
                have hten_same := tenOp_tensor_sameModIp p
                  (isUnipotent_jordanBlock K (q + 1)) (isUnipotent_jordanBlock K b)
                  (isUnipotent_jordanBlock K m) hsame_qb
                have hq1_lt : q + 1 < m := by omega
                have hb_lt_m : b < m := by omega
                have hten := hasParity_tensor_unconditional p hp2
                  (isUnipotent_tenOp p (isUnipotent_jordanBlock K (q + 1)))
                  (isUnipotent_tenOp p (isUnipotent_jordanBlock K b))
                  (ih (q + 1) hq1_lt (by omega)) (ih b hb_lt_m hb1)
                have hpar_eq : ((q + 1 : ℕ) : ZMod 2) + (b : ZMod 2) + 1 = (m : ZMod 2) := by
                  rw [hm_qb]; push_cast
                  ring_nf; rw [show (2 : ZMod 2) = 0 from rfl]; ring
                rw [hpar_eq] at hten
                exact hasParity_of_sameModIp hten_same hten
            · set a' := a - 1
              have ha'1 : 1 ≤ a' := by omega
              have ha'2 : a' ≤ p - 2 := by omega
              have ha'succ : (a' + 1) * q + b = m := by
                rw [show a' + 1 = a by omega, hm_eq]
              let rhsSum := sumFunOp
                (prodFunOp (jordanBlock K (q - 1)) (jordanBlock K (a' * q + b)))
                (sumFunOp (jordanBlock K m) (jordanBlock K ((a' - 1) * q + b)))
              have hgreen : SameModIp p
                  (TensorProduct.map (jordanBlock K (q + 1)) (jordanBlock K (a' * q + b)))
                  rhsSum := fun c hc ↦ by
                have hg := green_recurrence_mod_Ip (K := K) p hi ha'1 ha'2 hb1
                  (by rwa [← hq_def]) c hc
                rw [← hq_def, ha'succ] at hg
                rw [hg, blockCount_prodMap, blockCount_prodMap,
                  blockCount_sumFunOp, blockCount_sumFunOp,
                  blockCount_conj' _ _ (prodFunEquivTensor K (Fin (q - 1)) (Fin (a' * q + b)))
                    (prodFunEquivTensor_map _ _) c]
              have hrhs_unip : IsUnipotent rhsSum :=
                sumFunOp_isUnipotent
                  (prodFunOp_isUnipotent (isUnipotent_jordanBlock K (q - 1))
                    (isUnipotent_jordanBlock K (a' * q + b)))
                  (sumFunOp_isUnipotent (isUnipotent_jordanBlock K m)
                    (isUnipotent_jordanBlock K ((a' - 1) * q + b)))
              have hten_same := tenOp_tensor_sameModIp p
                (isUnipotent_jordanBlock K (q + 1)) (isUnipotent_jordanBlock K (a' * q + b))
                hrhs_unip hgreen
              have hq1_lt : q + 1 < m := by
                have : 2 * q ≤ a * q := Nat.mul_le_mul_right q (by omega)
                omega
              have ha'm_lt : a' * q + b < m := by
                have : (a' + 1) * q = a' * q + q := by ring
                omega
              have hpar_lhs : HasParity p
                  (TensorProduct.map (tenOp K p (jordanBlock K (q + 1)))
                    (tenOp K p (jordanBlock K (a' * q + b)))) (m : ZMod 2) := by
                have hten := hasParity_tensor_unconditional p hp2
                  (isUnipotent_tenOp p (isUnipotent_jordanBlock K (q + 1)))
                  (isUnipotent_tenOp p (isUnipotent_jordanBlock K (a' * q + b)))
                  (ih (q + 1) hq1_lt (by omega)) (ih (a' * q + b) ha'm_lt (by omega))
                have hpar_eq : ((q + 1 : ℕ) : ZMod 2) + ((a' * q + b : ℕ) : ZMod 2) + 1 =
                    (m : ZMod 2) := by
                  have hmeq2 : m = q + (a' * q + b) := by
                    have : (a' + 1) * q = a' * q + q := by ring
                    omega
                  rw [hmeq2]; push_cast
                  ring_nf; rw [show (2 : ZMod 2) = 0 from rfl]; ring
                rwa [hpar_eq] at hten
              refine hasParity_of_le_nonDvd ?_ hpar_lhs
              intro c hc
              rw [hten_same c hc,
                tenOp_prodMap_sameModIp p
                  (prodFunOp_isUnipotent (isUnipotent_jordanBlock K (q - 1))
                    (isUnipotent_jordanBlock K (a' * q + b)))
                  (sumFunOp_isUnipotent (isUnipotent_jordanBlock K m)
                    (isUnipotent_jordanBlock K ((a' - 1) * q + b))) c hc,
                blockCount_prodMap,
                tenOp_prodMap_sameModIp p (isUnipotent_jordanBlock K m)
                  (isUnipotent_jordanBlock K ((a' - 1) * q + b)) c hc,
                blockCount_prodMap]
              omega

/-- **Unconditional Theorem 6 (Conjecture `(C)` for arbitrary unipotent modules)**
(`papers/oddp-parity-note/oddp-parity-note.md` §§3, 6, `a392de0`;
`results/half-spin-oddp-solve.md` §7 Conjecture `(C)`, `f21407e`):
for every odd prime `p`, field `K` of characteristic `p`, unipotent `f : End K (I → K)`, and
`ε : ZMod 2`, `HasParity p f ε → HasParity p (tenOp K p f) ε`. -/
theorem theorem6_conjectureC (p : ℕ) [Fact p.Prime] [CharP K p] (hp_odd : Odd p)
    {I : Type*} [Fintype I] [DecidableEq I] {f : Module.End K (I → K)}
    (hf : IsUnipotent f) {ε : ZMod 2} (hpf : HasParity p f ε) :
    HasParity p (tenOp K p f) ε := by
  classical
  obtain ⟨k, a, e, ha_pos, he, hcard⟩ := exists_piMap_jordanBlock hf
  obtain ⟨es, hes⟩ := sigmaJordanOp_conj_piMap (K := K) a
  have hconj : ∀ v, (e.trans es.symm) (f v) = sigmaJordanOp a ((e.trans es.symm) v) := fun v ↦ by
    apply es.injective
    simp only [LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply, he, hes]
  intro c hc hne
  rw [blockCount_tenOp_conj p (e.trans es.symm) hconj c,
    tenOp_sigmaJordanOp_sameModIp p k a c hc] at hne
  obtain ⟨j, _, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  have haj_ndvd : ¬ p ∣ a j := fun hdvd ↦
    hj (tenOp_jordanBlock_inIp_of_dvd p hdvd c hc)
  have haj_par : (a j : ZMod 2) = ε := by
    apply hpf (a j) haj_ndvd
    rw [hcard (a j) (ha_pos j)]
    exact (Finset.card_pos.mpr
      ⟨j, (Finset.mem_filter (p := fun j₁ ↦ a j₁ = a j)).mpr ⟨Finset.mem_univ j, rfl⟩⟩).ne'
  rw [← haj_par]
  exact theorem6_conjectureC_jordanBlock p hp_odd (a j) (ha_pos j) c hc hj

/-- **Unconditional `solve.md` Proposition 7.4 (`P(e) ⇒ P(p * e)`)**
(`results/half-spin-oddp-solve.md` §7 Prop. 7.4, `f21407e`):
for every odd prime `p`, field `K` of characteristic `p`, and `e ≥ 1` (even OR odd),
the parity law `P(e)` implies `P(p * e)`. -/
theorem solve_prop74 (p : ℕ) [Fact p.Prime] [CharP K p] (hp_odd : Odd p)
    {e : ℕ} (he : 1 ≤ e)
    (hPe : ∀ b, HasParity p (extMap b (jordanBlock K e)) ((b * (e - 1) + 1 : ℕ) : ZMod 2)) :
    ∀ r, HasParity p (extMap r (jordanBlock K (p * e)))
      ((r * (p * e - 1) + 1 : ℕ) : ZMod 2) := by
  intro r
  by_cases hpr : p ∣ r
  · obtain ⟨b, rfl⟩ := hpr
    have hsame := extMap_jordanBlock_mul_prime_sameModIp (K := K) p hp_odd he b
    have hb_par : HasParity p (extMapBasisOp b (jordanBlock K e))
        ((b * (e - 1) + 1 : ℕ) : ZMod 2) := fun c hc hne ↦ by
      rw [blockCount_extMapBasisOp b (jordanBlock K e) c] at hne
      exact hPe b c hc hne
    have hten := theorem6_conjectureC p hp_odd
      (isUnipotent_extMapBasisOp p b (isUnipotent_jordanBlock K e)) hb_par
    have hpar_eq : ((b * (e - 1) + 1 : ℕ) : ZMod 2) =
        ((p * b * (p * e - 1) + 1 : ℕ) : ZMod 2) := by
      obtain ⟨t, ht⟩ := hp_odd
      have hpe1 : 1 ≤ p * e := Nat.mul_pos (Fact.out : p.Prime).pos he
      rw [Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul,
        Nat.cast_sub he, Nat.cast_sub hpe1, ht]
      push_cast
      have h2 : (2 : ZMod 2) = 0 := rfl
      rw [h2]; ring
    rw [← hpar_eq]
    exact hasParity_of_sameModIp (fun c hc ↦ (hsame c hc).symm) hten
  · exact hasParity_of_inIp (extMap_jordanBlock_mul_prime_inIp p he hpr) _

/-- **Unconditional Theorem 6 (`P(e) ⇒ P(p^k * e)`)**
(`papers/oddp-parity-note/oddp-parity-note.md` §§3, 6, `a392de0`):
for every odd prime `p`, field `K` of characteristic `p`, `e ≥ 1` (even or odd), and `k ≥ 0`,
`P(e)` implies `P(p^k * e)`. -/
theorem theorem6_mul_prime_pow (p : ℕ) [Fact p.Prime] [CharP K p] (hp_odd : Odd p)
    {e : ℕ} (he : 1 ≤ e) (k : ℕ)
    (hPe : ∀ b, HasParity p (extMap b (jordanBlock K e)) ((b * (e - 1) + 1 : ℕ) : ZMod 2)) :
    ∀ r, HasParity p (extMap r (jordanBlock K (p ^ k * e)))
      ((r * (p ^ k * e - 1) + 1 : ℕ) : ZMod 2) := by
  induction k with
  | zero => rw [pow_zero, one_mul]; exact hPe
  | succ k ih =>
    have hpe : 1 ≤ p ^ k * e := Nat.mul_pos (pow_pos (Fact.out : p.Prime).pos k) he
    have hmul : p ^ (k + 1) * e = p * (p ^ k * e) := by rw [pow_succ', mul_assoc]
    rw [hmul]
    exact solve_prop74 p hp_odd hpe ih

/-- **Unconditional Theorem 7 on single Jordan blocks**
(`papers/oddp-parity-note/oddp-parity-note.md` §§3, 6, `a392de0`):
for every odd prime `p`, field `K` of characteristic `p`, and `m ≥ 1`,
`sdim p (tenOp K p (jordanBlock K m)) = sdim p (jordanBlock K m)` (proved unconditionally from
Theorem 2, Theorem T, `n1-contra` Lemma 4.2, and Green's recurrence mod `I_p`, without CEO). -/
theorem theorem7_sdim_tenOp_jordanBlock (p : ℕ) [Fact p.Prime] [CharP K p] (hp_odd : Odd p) :
    ∀ m : ℕ, 1 ≤ m → sdim p (tenOp K p (jordanBlock K m)) = sdim p (jordanBlock K m) := by
  have hp : p.Prime := Fact.out
  have hp3 : 3 ≤ p := by rcases hp_odd with ⟨t, ht⟩; have := hp.two_le; omega
  have hp2 : p ≠ 2 := by omega
  have hp0 : (p : ZMod p) = 0 := ZMod.natCast_self p
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hm1
    by_cases hpdvd : p ∣ m
    · rw [sdim_eq_zero_of_inIp p (tenOp_jordanBlock_inIp_of_dvd p hpdvd),
        sdim_jordanBlock p hm1, (ZMod.natCast_eq_zero_iff m p).mpr hpdvd, mul_zero]
    · by_cases hm_eq1 : m = 1
      · subst hm_eq1
        exact sdim_eq_of_sameModIp p
          (isUnipotent_tenOp p (isUnipotent_jordanBlock K 1))
          (isUnipotent_jordanBlock K 1) (fun c _ ↦ blockCount_tenOp_jordanBlock_one p c)
      · by_cases hm_eq2 : m = 2
        · subst hm_eq2
          have hpos : 1 ≤ p ^ 2 - p + 2 := by nlinarith
          rw [sdim_eq_of_sameModIp p
              (isUnipotent_tenOp p (isUnipotent_jordanBlock K 2))
              (isUnipotent_jordanBlock K (p ^ 2 - p + 2))
              (tenOp_jordanBlock_two_sameModIp p hp_odd),
            sdim_jordanBlock p hpos, sdim_jordanBlock p (by omega)]
          have hev : Even (p ^ 2 - p + 2) := by
            obtain ⟨s, hs⟩ := odd_pow_nat hp_odd 2
            obtain ⟨t, ht⟩ := hp_odd
            have hge : p ≤ p ^ 2 := by nlinarith
            exact ⟨s - t + 1, by omega⟩
          have hsign : (-1 : ZMod p) ^ (p ^ 2 - p + 2 + 1) = -1 := by
            obtain ⟨r, hr⟩ := hev
            rw [hr, show r + r + 1 = 2 * r + 1 by omega, pow_succ, pow_mul]; norm_num
          have hcast : ((p ^ 2 - p + 2 : ℕ) : ZMod p) = 2 := by
            have hge : p ≤ p ^ 2 := by nlinarith
            rw [Nat.cast_add, Nat.cast_sub hge, Nat.cast_pow, hp0]; simp
          rw [hsign, hcast]; norm_num
        · by_cases hltp : m < p
          · set k := m - 1
            have hk2 : 2 ≤ k := by omega
            have hk_ndvd : ¬ p ∣ k := fun h ↦ by
              have := Nat.le_of_dvd (by omega) h; omega
            have hmul_same : SameModIp p
                (TensorProduct.map (jordanBlock K 2) (jordanBlock K k))
                (sumFunOp (jordanBlock K m) (jordanBlock K (k - 1))) := fun c _ ↦ by
              rw [blockCount_tensor_jordanBlock_two p hk2 hk_ndvd c,
                blockCount_sumFunOp, blockCount_jordanBlock K hm1 c,
                blockCount_jordanBlock K (by omega) c, show k + 1 = m by omega]
            have hten_same := tenOp_tensor_sameModIp p
              (isUnipotent_jordanBlock K 2) (isUnipotent_jordanBlock K k)
              (sumFunOp_isUnipotent (isUnipotent_jordanBlock K m)
                (isUnipotent_jordanBlock K (k - 1))) hmul_same
            have hEq1 : sdim p (TensorProduct.map (tenOp K p (jordanBlock K 2))
                  (tenOp K p (jordanBlock K k))) =
                sdim p (tenOp K p (jordanBlock K m)) +
                  sdim p (tenOp K p (jordanBlock K (k - 1))) := by
              rw [sdim_eq_of_sameModIp p
                  (OddPBarrier.IsUnipotent.tensorMap
                    (isUnipotent_tenOp p (isUnipotent_jordanBlock K 2))
                    (isUnipotent_tenOp p (isUnipotent_jordanBlock K k)))
                  (isUnipotent_tenOp p (sumFunOp_isUnipotent (isUnipotent_jordanBlock K m)
                    (isUnipotent_jordanBlock K (k - 1)))) hten_same,
                sdim_eq_of_sameModIp p
                  (isUnipotent_tenOp p (sumFunOp_isUnipotent (isUnipotent_jordanBlock K m)
                    (isUnipotent_jordanBlock K (k - 1))))
                  (isUnipotent_prodMap
                    (isUnipotent_tenOp p (isUnipotent_jordanBlock K m))
                    (isUnipotent_tenOp p (isUnipotent_jordanBlock K (k - 1))))
                  (tenOp_prodMap_sameModIp p (isUnipotent_jordanBlock K m)
                    (isUnipotent_jordanBlock K (k - 1))),
                sdim_prodMap p (isUnipotent_tenOp p (isUnipotent_jordanBlock K m))
                  (isUnipotent_tenOp p (isUnipotent_jordanBlock K (k - 1)))]
            have hEq2 : sdim p (TensorProduct.map (jordanBlock K 2) (jordanBlock K k)) =
                sdim p (jordanBlock K m) + sdim p (jordanBlock K (k - 1)) := by
              rw [sdim_eq_of_sameModIp p
                  (OddPBarrier.IsUnipotent.tensorMap (isUnipotent_jordanBlock K 2)
                    (isUnipotent_jordanBlock K k))
                  (sumFunOp_isUnipotent (isUnipotent_jordanBlock K m)
                    (isUnipotent_jordanBlock K (k - 1))) hmul_same,
                sdim_eq_of_sameModIp p
                  (sumFunOp_isUnipotent (isUnipotent_jordanBlock K m)
                    (isUnipotent_jordanBlock K (k - 1)))
                  (isUnipotent_prodMap (isUnipotent_jordanBlock K m)
                    (isUnipotent_jordanBlock K (k - 1)))
                  (fun c _ ↦ by rw [blockCount_sumFunOp, blockCount_prodMap]),
                sdim_prodMap p (isUnipotent_jordanBlock K m) (isUnipotent_jordanBlock K (k - 1))]
            rw [sdim_tensorMap p hp2 (isUnipotent_tenOp p (isUnipotent_jordanBlock K 2))
                (isUnipotent_tenOp p (isUnipotent_jordanBlock K k)),
              ih 2 (by omega) (by omega), ih k (by omega) (by omega),
              ih (k - 1) (by omega) (by omega),
              ← sdim_tensorMap p hp2 (isUnipotent_jordanBlock K 2) (isUnipotent_jordanBlock K k),
              hEq2] at hEq1
            exact add_right_cancel hEq1.symm
          · have hgtp : p < m := by
              have hne : m ≠ p := fun h ↦ hpdvd (h ▸ dvd_refl p)
              omega
            set i := Nat.log p m
            have hi : 1 ≤ i := Nat.le_log_of_pow_le hp.one_lt (by rw [pow_one]; omega)
            set q := p ^ i with hq_def
            have hq_le : q ≤ m := Nat.pow_log_le_self p (by omega)
            have hm_lt : m < p * q := by
              have hlt := Nat.lt_pow_succ_log_self hp.one_lt m
              rw [pow_succ', ← hq_def] at hlt; exact hlt
            have hq_pos : 1 ≤ q := pow_pos hp.pos i
            have hq_odd : Odd q := odd_pow_nat hp_odd i
            have hq0 : (q : ZMod p) = 0 :=
              (ZMod.natCast_eq_zero_iff q p).mpr (dvd_pow_self p (by omega))
            set a := m / q
            set b := m % q
            have hm_eq : a * q + b = m := by rw [mul_comm]; exact Nat.div_add_mod m q
            have ha1 : 1 ≤ a := Nat.div_pos hq_le hq_pos
            have ha_le : a ≤ p - 1 := by
              have : a < p := by rw [Nat.div_lt_iff_lt_mul hq_pos]; linarith
              omega
            have hb_lt : b < q := Nat.mod_lt m hq_pos
            have hb1 : 1 ≤ b := by
              by_contra h0
              have hb0 : b = 0 := by omega
              have hqp : p ∣ q := dvd_pow_self p (by omega)
              exact hpdvd (by rw [← hm_eq, hb0, add_zero]; exact dvd_mul_of_dvd_right hqp a)
            by_cases ha_eq1 : a = 1
            · rw [ha_eq1, one_mul] at hm_eq
              by_cases hb_eq1 : b = 1
              · have hm_q1 : m = q + 1 := by omega
                rw [hm_q1]
                have hpos1 : 1 ≤ p ^ 2 * q - p + 2 := by nlinarith
                have hpos2 : 1 ≤ p * q - 1 := by
                  have h3 : 3 ≤ p * q := by nlinarith
                  omega
                rw [sdim_eq_of_sameModIp p
                    (isUnipotent_tenOp p (isUnipotent_jordanBlock K (q + 1)))
                    (isUnipotent_prodMap
                      (isUnipotent_jordanBlock K (p ^ 2 * q - p + 2))
                      (isUnipotent_jordanBlock K (p * q - 1)))
                    (by simpa only [← hq_def] using theoremT (K := K) p hp_odd hi),
                  sdim_prodMap p (isUnipotent_jordanBlock K (p ^ 2 * q - p + 2))
                    (isUnipotent_jordanBlock K (p * q - 1)),
                  sdim_jordanBlock p hpos1, sdim_jordanBlock p hpos2,
                  sdim_jordanBlock p (by omega)]
                have hev1 : Even (p ^ 2 * q - p + 2) := by
                  obtain ⟨s, hs⟩ := (odd_pow_nat hp_odd 2).mul hq_odd
                  obtain ⟨t, ht⟩ := hp_odd
                  have hge : p ≤ p ^ 2 * q := by nlinarith
                  exact ⟨s - t + 1, by omega⟩
                have hev2 : Even (p * q - 1) := by
                  obtain ⟨s, hs⟩ := hp_odd.mul hq_odd
                  exact ⟨s, by omega⟩
                have hev3 : Even (q + 1) := by
                  obtain ⟨s, hs⟩ := hq_odd; exact ⟨s + 1, by omega⟩
                have hneg : ∀ n, Even n → (-1 : ZMod p) ^ (n + 1) = -1 := fun n ⟨r, hr⟩ ↦ by
                  rw [hr, show r + r + 1 = 2 * r + 1 by omega, pow_succ, pow_mul]; norm_num
                rw [hneg _ hev1, hneg _ hev2, hneg _ hev3]
                have hc1 : ((p ^ 2 * q - p + 2 : ℕ) : ZMod p) = 2 := by
                  have hge : p ≤ p ^ 2 * q := by nlinarith
                  rw [Nat.cast_add, Nat.cast_sub hge, Nat.cast_mul, Nat.cast_pow, hp0]; simp
                have hc2 : ((p * q - 1 : ℕ) : ZMod p) = -1 := by
                  have hge : 1 ≤ p * q := by nlinarith
                  rw [Nat.cast_sub hge, Nat.cast_mul, hp0]; simp
                have hc3 : ((q + 1 : ℕ) : ZMod p) = 1 := by rw [Nat.cast_add, hq0]; simp
                rw [hc1, hc2, hc3]; ring
              · have hm_qb : m = q + b := by omega
                have hsame_qb : SameModIp p
                    (TensorProduct.map (jordanBlock K (q + 1)) (jordanBlock K b))
                    (jordanBlock K m) := fun c hc ↦ by
                  rw [hq_def, blockCount_tensor_jordanBlock_add_one_le p hb1 (by omega) c,
                    ← hq_def, blockCount_jordanBlock K hm1 c]
                  have hc_neq : c ≠ q := fun h ↦ hc (h ▸ dvd_pow_self p (by omega))
                  simp [hc_neq, hm_qb]
                have hten_same := tenOp_tensor_sameModIp p
                  (isUnipotent_jordanBlock K (q + 1)) (isUnipotent_jordanBlock K b)
                  (isUnipotent_jordanBlock K m) hsame_qb
                rw [← sdim_eq_of_sameModIp p
                    (OddPBarrier.IsUnipotent.tensorMap
                      (isUnipotent_tenOp p (isUnipotent_jordanBlock K (q + 1)))
                      (isUnipotent_tenOp p (isUnipotent_jordanBlock K b)))
                    (isUnipotent_tenOp p (isUnipotent_jordanBlock K m)) hten_same,
                  sdim_tensorMap p hp2
                    (isUnipotent_tenOp p (isUnipotent_jordanBlock K (q + 1)))
                    (isUnipotent_tenOp p (isUnipotent_jordanBlock K b)),
                  ih (q + 1) (by omega) (by omega), ih b (by omega) hb1,
                  ← sdim_tensorMap p hp2 (isUnipotent_jordanBlock K (q + 1))
                    (isUnipotent_jordanBlock K b),
                  sdim_eq_of_sameModIp p
                    (OddPBarrier.IsUnipotent.tensorMap (isUnipotent_jordanBlock K (q + 1))
                      (isUnipotent_jordanBlock K b))
                    (isUnipotent_jordanBlock K m) hsame_qb]
            · set a' := a - 1
              have ha'1 : 1 ≤ a' := by omega
              have ha'2 : a' ≤ p - 2 := by omega
              have ha'succ : (a' + 1) * q + b = m := by
                rw [show a' + 1 = a by omega, hm_eq]
              let rhsSum := sumFunOp
                (prodFunOp (jordanBlock K (q - 1)) (jordanBlock K (a' * q + b)))
                (sumFunOp (jordanBlock K m) (jordanBlock K ((a' - 1) * q + b)))
              have hgreen : SameModIp p
                  (TensorProduct.map (jordanBlock K (q + 1)) (jordanBlock K (a' * q + b)))
                  rhsSum := fun c hc ↦ by
                have hg := green_recurrence_mod_Ip (K := K) p hi ha'1 ha'2 hb1
                  (by rwa [← hq_def]) c hc
                rw [← hq_def, ha'succ] at hg
                rw [hg, blockCount_prodMap, blockCount_prodMap,
                  blockCount_sumFunOp, blockCount_sumFunOp,
                  blockCount_conj' _ _ (prodFunEquivTensor K (Fin (q - 1)) (Fin (a' * q + b)))
                    (prodFunEquivTensor_map _ _) c]
              have hrhs_unip : IsUnipotent rhsSum :=
                sumFunOp_isUnipotent
                  (prodFunOp_isUnipotent (isUnipotent_jordanBlock K (q - 1))
                    (isUnipotent_jordanBlock K (a' * q + b)))
                  (sumFunOp_isUnipotent (isUnipotent_jordanBlock K m)
                    (isUnipotent_jordanBlock K ((a' - 1) * q + b)))
              have hten_same := tenOp_tensor_sameModIp p
                (isUnipotent_jordanBlock K (q + 1)) (isUnipotent_jordanBlock K (a' * q + b))
                hrhs_unip hgreen
              have hq1_lt : q + 1 < m := by
                have : 2 * q ≤ a * q := Nat.mul_le_mul_right q (by omega)
                omega
              have ha'm_lt : a' * q + b < m := by
                have : (a' + 1) * q = a' * q + q := by ring
                omega
              have ha'm1_lt : (a' - 1) * q + b < m := by
                have : (a' - 1) * q ≤ a' * q := Nat.mul_le_mul_right q (Nat.sub_le _ _)
                omega
              have hpf_unip := prodFunOp_isUnipotent (isUnipotent_jordanBlock K (q - 1))
                (isUnipotent_jordanBlock K (a' * q + b))
              have hsum2_unip := sumFunOp_isUnipotent (isUnipotent_jordanBlock K m)
                (isUnipotent_jordanBlock K ((a' - 1) * q + b))
              have hEqTen : sdim p (tenOp K p (jordanBlock K (q + 1))) *
                    sdim p (tenOp K p (jordanBlock K (a' * q + b))) =
                  sdim p (tenOp K p (jordanBlock K (q - 1))) *
                    sdim p (tenOp K p (jordanBlock K (a' * q + b))) +
                  (sdim p (tenOp K p (jordanBlock K m)) +
                    sdim p (tenOp K p (jordanBlock K ((a' - 1) * q + b)))) := by
                rw [← sdim_tensorMap p hp2
                    (isUnipotent_tenOp p (isUnipotent_jordanBlock K (q + 1)))
                    (isUnipotent_tenOp p (isUnipotent_jordanBlock K (a' * q + b))),
                  ← sdim_tensorMap p hp2
                    (isUnipotent_tenOp p (isUnipotent_jordanBlock K (q - 1)))
                    (isUnipotent_tenOp p (isUnipotent_jordanBlock K (a' * q + b))),
                  sdim_eq_of_sameModIp p
                    (OddPBarrier.IsUnipotent.tensorMap
                      (isUnipotent_tenOp p (isUnipotent_jordanBlock K (q + 1)))
                      (isUnipotent_tenOp p (isUnipotent_jordanBlock K (a' * q + b))))
                    (isUnipotent_tenOp p hrhs_unip) hten_same,
                  sdim_eq_of_sameModIp p (isUnipotent_tenOp p hrhs_unip)
                    (isUnipotent_prodMap (isUnipotent_tenOp p hpf_unip)
                      (isUnipotent_tenOp p hsum2_unip))
                    (tenOp_prodMap_sameModIp p hpf_unip hsum2_unip),
                  sdim_prodMap p (isUnipotent_tenOp p hpf_unip) (isUnipotent_tenOp p hsum2_unip)]
                congr 1
                · exact sdim_eq_of_sameModIp p (isUnipotent_tenOp p hpf_unip)
                    (OddPBarrier.IsUnipotent.tensorMap
                      (isUnipotent_tenOp p (isUnipotent_jordanBlock K (q - 1)))
                      (isUnipotent_tenOp p (isUnipotent_jordanBlock K (a' * q + b))))
                    (fun c _ ↦ blockCount_tenOp_prodFunOp p _ _ c)
                · rw [sdim_eq_of_sameModIp p (isUnipotent_tenOp p hsum2_unip)
                      (isUnipotent_prodMap
                        (isUnipotent_tenOp p (isUnipotent_jordanBlock K m))
                        (isUnipotent_tenOp p (isUnipotent_jordanBlock K ((a' - 1) * q + b))))
                      (tenOp_prodMap_sameModIp p (isUnipotent_jordanBlock K m)
                        (isUnipotent_jordanBlock K ((a' - 1) * q + b))),
                    sdim_prodMap p (isUnipotent_tenOp p (isUnipotent_jordanBlock K m))
                      (isUnipotent_tenOp p (isUnipotent_jordanBlock K ((a' - 1) * q + b)))]
              have hEqPlain : sdim p (jordanBlock K (q + 1)) *
                    sdim p (jordanBlock K (a' * q + b)) =
                  sdim p (jordanBlock K (q - 1)) *
                    sdim p (jordanBlock K (a' * q + b)) +
                  (sdim p (jordanBlock K m) +
                    sdim p (jordanBlock K ((a' - 1) * q + b))) := by
                have hu1 := OddPBarrier.IsUnipotent.tensorMap
                  (isUnipotent_jordanBlock K (q - 1)) (isUnipotent_jordanBlock K (a' * q + b))
                have hu2 := isUnipotent_prodMap (isUnipotent_jordanBlock K m)
                  (isUnipotent_jordanBlock K ((a' - 1) * q + b))
                rw [← sdim_tensorMap p hp2 (isUnipotent_jordanBlock K (q + 1))
                    (isUnipotent_jordanBlock K (a' * q + b)),
                  ← sdim_tensorMap p hp2 (isUnipotent_jordanBlock K (q - 1))
                    (isUnipotent_jordanBlock K (a' * q + b)),
                  sdim_eq_of_sameModIp p
                    (OddPBarrier.IsUnipotent.tensorMap (isUnipotent_jordanBlock K (q + 1))
                      (isUnipotent_jordanBlock K (a' * q + b)))
                    (isUnipotent_prodMap hu1 hu2)
                    (fun c hc ↦ by
                      have hg := green_recurrence_mod_Ip (K := K) p hi ha'1 ha'2 hb1
                        (by rwa [← hq_def]) c hc
                      rwa [← hq_def, ha'succ] at hg),
                  sdim_prodMap p hu1 hu2,
                  sdim_prodMap p (isUnipotent_jordanBlock K m)
                    (isUnipotent_jordanBlock K ((a' - 1) * q + b))]
              rw [ih (q + 1) hq1_lt (by omega), ih (a' * q + b) ha'm_lt (by omega),
                ih (q - 1) (by omega) (by omega),
                ih ((a' - 1) * q + b) ha'm1_lt (by omega)] at hEqTen
              rw [hEqPlain] at hEqTen
              exact add_right_cancel (add_left_cancel hEqTen.symm)

/-- **Unconditional Theorem 7 (`sdim ∘ Ten = sdim` for arbitrary unipotent modules)**
(`papers/oddp-parity-note/oddp-parity-note.md` §§3, 6, `a392de0`):
for every odd prime `p`, field `K` of characteristic `p`, and unipotent `f : End K (I → K)`,
`sdim p (tenOp K p f) = sdim p f`. -/
theorem theorem7_sdim_tenOp (p : ℕ) [Fact p.Prime] [CharP K p] (hp_odd : Odd p)
    {I : Type*} [Fintype I] [DecidableEq I] {f : Module.End K (I → K)} (hf : IsUnipotent f) :
    sdim p (tenOp K p f) = sdim p f := by
  classical
  obtain ⟨k, a, e, ha_pos, he, _⟩ := exists_piMap_jordanBlock hf
  obtain ⟨es, hes⟩ := sigmaJordanOp_conj_piMap (K := K) a
  have hconj : ∀ v, (e.trans es.symm) (f v) = sigmaJordanOp a ((e.trans es.symm) v) := fun v ↦ by
    apply es.injective
    simp only [LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply, he, hes]
  have hsame : SameModIp p (tenOp K p f)
      (LinearMap.piMap fun j : Fin k ↦ tenOp K p (jordanBlock K (a j))) := fun c hc ↦ by
    rw [blockCount_tenOp_conj p (e.trans es.symm) hconj c,
      tenOp_sigmaJordanOp_sameModIp p k a c hc, blockCount_piMap]
  have hpi_unip : IsUnipotent
      (LinearMap.piMap fun j : Fin k ↦ tenOp K p (jordanBlock K (a j))) :=
    isUnipotent_piMap _ fun j ↦ isUnipotent_tenOp p (isUnipotent_jordanBlock K (a j))
  rw [sdim_eq_of_sameModIp p (isUnipotent_tenOp p hf) hpi_unip hsame,
    sdim_piMap p _ (fun j ↦ isUnipotent_tenOp p (isUnipotent_jordanBlock K (a j))),
    sdim_conj p f _ e he, sdim_piMap p _ (fun j ↦ isUnipotent_jordanBlock K (a j))]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  exact theorem7_sdim_tenOp_jordanBlock p hp_odd (a j) (ha_pos j)

/-- The `λ`-superdimension generating polynomial `∑_{r=0}^{dim M} sdim(Λ^r f) * X^r ∈ (ZMod p)[X]`
(`papers/oddp-parity-note/oddp-parity-note.md` §7, `a392de0`;
`results/half-spin-oddp-gauss-reduction.md` §4, `57de803`). -/
noncomputable def sdimLambdaPoly {M : Type*} [AddCommGroup M] [Module K M] [FiniteDimensional K M]
    (p : ℕ) (f : Module.End K M) : Polynomial (ZMod p) :=
  ∑ r ∈ Finset.range (finrank K M + 1), Polynomial.C (sdim p (extMap r f)) * Polynomial.X ^ r

/-- The `(Λ-sdim)` condition for a single operator `f` on `M`:
`∑_r sdim(Λ^r f) X^r = (1 + (-1)^(dim M + 1) X)^(dim M)` in `(ZMod p)[X]`. -/
def HasLambdaSdim {M : Type*} [AddCommGroup M] [Module K M] [FiniteDimensional K M]
    (p : ℕ) (f : Module.End K M) : Prop :=
  sdimLambdaPoly p f =
    (1 + Polynomial.C ((-1 : ZMod p) ^ (finrank K M + 1)) * Polynomial.X) ^ finrank K M

lemma coeff_sdimLambdaPoly {M : Type*} [AddCommGroup M] [Module K M] [FiniteDimensional K M]
    (p : ℕ) (f : Module.End K M) (r : ℕ) :
    (sdimLambdaPoly p f).coeff r = sdim p (extMap r f) := by
  dsimp only [sdimLambdaPoly]
  rw [Polynomial.finsetSum_coeff]
  by_cases hr : r ≤ finrank K M
  · rw [Finset.sum_eq_single r]
    · simp
    · intro k _ hk; simp [Ne.symm hk]
    · intro h; exfalso; apply h; rw [Finset.mem_range]; omega
  · rw [Finset.sum_eq_zero]
    · symm
      have h0 : ∀ d, blockCount (extMap r f) d = 0 :=
        blockCount_extMap_of_finrank_lt f (by omega)
      exact sdim_eq_zero_of_inIp p (fun d _ ↦ h0 d)
    · intro k hk; rw [Finset.mem_range] at hk
      simp [show r ≠ k by omega]

/-- Multiplicativity of `sdimLambdaPoly` across direct sums `LinearMap.prodMap`. -/
theorem sdimLambdaPoly_prodMap (p : ℕ) [Fact p.Prime] [CharP K p] (hp_odd : Odd p) {M N : Type*}
    [AddCommGroup M] [Module K M] [FiniteDimensional K M]
    [AddCommGroup N] [Module K N] [FiniteDimensional K N]
    {f : Module.End K M} {g : Module.End K N} (hf : IsUnipotent f) (hg : IsUnipotent g) :
    sdimLambdaPoly p (LinearMap.prodMap f g) = sdimLambdaPoly p f * sdimLambdaPoly p g := by
  have hp2 : p ≠ 2 := by obtain ⟨t, ht⟩ := hp_odd; omega
  ext r
  rw [coeff_sdimLambdaPoly, Polynomial.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j ↦ (sdimLambdaPoly p f).coeff i * (sdimLambdaPoly p g).coeff j)]
  have hpi : sdim p (extMap r (LinearMap.prodMap f g)) =
      ∑ i : Fin (r + 1), sdim p (TensorProduct.map (extMap i.1 f) (extMap (r - i.1) g)) := by
    rw [← sdim_piMap p _ (fun i : Fin (r + 1) ↦
      OddPBarrier.IsUnipotent.tensorMap (isUnipotent_extMap p hf i.1)
        (isUnipotent_extMap p hg (r - i.1)))]
    exact sdim_conj p _ _ (extProdEquiv K M N r).symm
      (fun x ↦ by
        apply (extProdEquiv K M N r).injective
        rw [LinearEquiv.apply_symm_apply]
        have hnat := extProdEquiv_naturality f g r ((extProdEquiv K M N r).symm x)
        rw [LinearEquiv.apply_symm_apply] at hnat
        exact hnat.symm)
  rw [hpi, Fin.sum_univ_eq_sum_range
    (fun i ↦ sdim p (TensorProduct.map (extMap i f) (extMap (r - i) g)))]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [sdim_tensorMap p hp2 (isUnipotent_extMap p hf i) (isUnipotent_extMap p hg (r - i)),
    coeff_sdimLambdaPoly, coeff_sdimLambdaPoly]

/-- Multiplicativity of `sdimLambdaPoly` across finite direct sums `LinearMap.piMap`. -/
theorem sdimLambdaPoly_piMap (p : ℕ) [Fact p.Prime] [CharP K p] (hp_odd : Odd p) {k : ℕ}
    {M : Fin k → Type*}
    [∀ i, AddCommGroup (M i)] [∀ i, Module K (M i)] [∀ i, FiniteDimensional K (M i)]
    (f : ∀ i, Module.End K (M i)) (hf : ∀ i, IsUnipotent (f i)) :
    sdimLambdaPoly p (LinearMap.piMap f) = ∏ i : Fin k, sdimLambdaPoly p (f i) := by
  induction k with
  | zero =>
    ext r
    rw [Finset.univ_eq_empty, Finset.prod_empty, coeff_sdimLambdaPoly]
    have hfin : finrank K (∀ i : Fin 0, M i) = 0 := by rw [Module.finrank_pi_fintype]; simp
    cases r with
    | zero =>
      simp only [Polynomial.coeff_one_zero]
      rw [extMap_zero, sdim_one, exteriorPower.finrank_eq, hfin, Nat.choose_zero_right]
      simp
    | succ r =>
      simp only [Polynomial.coeff_one, Nat.succ_ne_zero, ↓reduceIte]
      exact sdim_eq_zero_of_inIp p fun d _ ↦ blockCount_extMap_of_finrank_lt _ (by omega) d
  | succ k ih =>
    let e : (∀ i : Fin (k + 1), M i) ≃ₗ[K] (M 0 × (∀ i : Fin k, M i.succ)) :=
      { toFun := fun v ↦ (v 0, fun i ↦ v i.succ)
        invFun := fun p' i ↦ Fin.cases p'.1 p'.2 i
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        left_inv := fun v ↦ funext fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i
        right_inv := fun _ ↦ rfl }
    have he : ∀ v, e (LinearMap.piMap f v) =
        LinearMap.prodMap (f 0) (LinearMap.piMap fun i : Fin k ↦ f i.succ) (e v) := fun _ ↦ rfl
    have hconj_poly : sdimLambdaPoly p (LinearMap.piMap f) =
        sdimLambdaPoly p (LinearMap.prodMap (f 0) (LinearMap.piMap fun i : Fin k ↦ f i.succ)) := by
      ext r
      rw [coeff_sdimLambdaPoly, coeff_sdimLambdaPoly]
      exact sdim_conj p _ _ (extMapLinearEquiv r e) (extMapLinearEquiv_naturality r e he)
    have hpi_unip : IsUnipotent (LinearMap.piMap fun i : Fin k ↦ f i.succ) :=
      isUnipotent_piMap _ fun i ↦ hf i.succ
    rw [hconj_poly, sdimLambdaPoly_prodMap p hp_odd (hf 0) hpi_unip,
      ih (fun i ↦ f i.succ) (fun i ↦ hf i.succ), Fin.prod_univ_succ]

/-- **Unconditional Theorem 7 (`(Λ-sdim)` propagation `J_e ⇒ J_{p^k * e}`)**
(`papers/oddp-parity-note/oddp-parity-note.md` §§3, 6, `a392de0`):
for every odd prime `p`, field `K` of characteristic `p`, `e ≥ 1`, and `k ≥ 0`,
`HasLambdaSdim p (jordanBlock K e) → HasLambdaSdim p (jordanBlock K (p ^ k * e))`. -/
theorem theorem7_lambda_sdim_mul_prime_pow (p : ℕ) [Fact p.Prime] [CharP K p] (hp_odd : Odd p)
    {e : ℕ} (he : 1 ≤ e) (k : ℕ) (hL : HasLambdaSdim p (jordanBlock K e)) :
    HasLambdaSdim p (jordanBlock K (p ^ k * e)) := by
  have hp : p.Prime := Fact.out
  induction k with
  | zero => rw [pow_zero, one_mul]; exact hL
  | succ k ih =>
    set m := p ^ k * e
    have hm1 : 1 ≤ m := Nat.mul_pos (pow_pos hp.pos k) he
    have hmul : p ^ (k + 1) * e = p * m := by rw [pow_succ', mul_assoc]
    rw [hmul]
    dsimp only [HasLambdaSdim] at ih ⊢
    rw [finrank_fin_fun] at ih ⊢
    have hcomp : sdimLambdaPoly p (jordanBlock K (p * m)) =
        (sdimLambdaPoly p (jordanBlock K m)).comp (Polynomial.X ^ p) := by
      ext r
      rw [coeff_sdimLambdaPoly]
      have hcoeff_comp : ((sdimLambdaPoly p (jordanBlock K m)).comp (Polynomial.X ^ p)).coeff r =
          if p ∣ r then (sdimLambdaPoly p (jordanBlock K m)).coeff (r / p) else 0 := by
        conv_lhs => dsimp only [sdimLambdaPoly]
        rw [Polynomial.sum_comp, Polynomial.finsetSum_coeff]
        simp only [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_pow_comp, ← pow_mul]
        by_cases hpr : p ∣ r
        · simp only [hpr, ↓reduceIte]
          obtain ⟨b, rfl⟩ := hpr
          rw [Nat.mul_div_cancel_left b hp.pos]
          by_cases hbm : b ≤ m
          · rw [Finset.sum_eq_single b]
            · rw [mul_comm p b, Polynomial.coeff_C_mul_X_pow]
              simp only [↓reduceIte]
              exact (coeff_sdimLambdaPoly p (jordanBlock K m) b).symm
            · intro j _ hjb
              rw [Polynomial.coeff_C_mul_X_pow]
              have hne : p * b ≠ p * j := fun h ↦ hjb (Nat.eq_of_mul_eq_mul_left hp.pos h.symm)
              simp [hne]
            · intro hnot; exfalso; apply hnot; rw [Finset.mem_range, finrank_fin_fun]; omega
          · rw [Finset.sum_eq_zero]
            · rw [coeff_sdimLambdaPoly]
              symm
              exact sdim_eq_zero_of_inIp p fun d _ ↦
                blockCount_extMap_of_finrank_lt (jordanBlock K m) (by rw [finrank_fin_fun]; omega) d
            · intro j hj
              rw [Finset.mem_range, finrank_fin_fun] at hj
              rw [Polynomial.coeff_C_mul_X_pow]
              have hne : p * b ≠ p * j := fun h ↦ by
                have := Nat.eq_of_mul_eq_mul_left hp.pos h; omega
              simp [hne]
        · simp only [hpr, ↓reduceIte]
          refine Finset.sum_eq_zero fun j _ ↦ ?_
          rw [Polynomial.coeff_C_mul_X_pow]
          have hne : r ≠ p * j := fun h ↦ hpr ⟨j, h⟩
          simp [hne]
      rw [hcoeff_comp]
      by_cases hpr : p ∣ r
      · simp only [hpr, ↓reduceIte]
        obtain ⟨b, rfl⟩ := hpr
        rw [Nat.mul_div_cancel_left b hp.pos, coeff_sdimLambdaPoly]
        have hsame := extMap_jordanBlock_mul_prime_sameModIp (K := K) p hp_odd hm1 b
        let B := (Pi.basisFun K (Fin m)).exteriorPower b
        have heqv : ∀ x, B.equivFun.symm (extMapBasisOp b (jordanBlock K m) x) =
            extMap b (jordanBlock K m) (B.equivFun.symm x) := fun x ↦ by
          dsimp only [extMapBasisOp, B]
          simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
        have hbasis_unip : IsUnipotent (extMapBasisOp b (jordanBlock K m)) :=
          isUnipotent_extMapBasisOp p b (isUnipotent_jordanBlock K m)
        rw [sdim_eq_of_sameModIp p
            (isUnipotent_extMap p (isUnipotent_jordanBlock K (p * m)) (p * b))
            (isUnipotent_tenOp p hbasis_unip) hsame,
          theorem7_sdim_tenOp p hp_odd hbasis_unip,
          sdim_conj p _ _ B.equivFun.symm heqv]
      · simp only [hpr, ↓reduceIte]
        exact sdim_eq_zero_of_inIp p (extMap_jordanBlock_mul_prime_inIp p hm1 hpr)
    rw [hcomp, ih, Polynomial.pow_comp, Polynomial.add_comp, Polynomial.one_comp,
      Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_comp]
    have hsign : (-1 : ZMod p) ^ (m + 1) = (-1 : ZMod p) ^ (p * m + 1) := by
      have hpar : (p * m + 1) % 2 = (m + 1) % 2 := by
        obtain ⟨t, ht⟩ := hp_odd
        rw [ht, show (2 * t + 1) * m + 1 = 2 * (t * m) + (m + 1) by ring]
        omega
      have hpow2 : ∀ n : ℕ, (-1 : ZMod p) ^ n = (-1 : ZMod p) ^ (n % 2) := fun n ↦ by
        conv_lhs => rw [← Nat.div_add_mod n 2, pow_add, pow_mul]
        norm_num
      rw [hpow2 (m + 1), hpow2 (p * m + 1), hpar]
    rw [hsign]
    conv_rhs => rw [pow_mul]
    congr 1
    rw [add_pow_char (R := Polynomial (ZMod p)) (p := p), one_pow, mul_pow, ← Polynomial.C_pow]
    congr 2
    have hpow_eps : ((-1 : ZMod p) ^ (p * m + 1)) ^ p = (-1 : ZMod p) ^ (p * m + 1) := by
      rw [← pow_mul, mul_comm _ p, pow_mul, hp_odd.neg_one_pow]
    rw [hpow_eps]

/-- **Multi-block `gauss-reduction.md` Cor. 4.4(d)** (`results/half-spin-oddp-gauss-reduction.md`
§4, `57de803`; `papers/oddp-parity-note/oddp-parity-note.md` §7, `a392de0`):
for any odd prime `p`, field `K` of characteristic `p`, and all-even multi-block operator
`L = ⨁_{i : Fin k} J_{d_i}` (`∑ d_i ≥ 2`) where EVERY block `J_{d_i}` satisfies `(Λ-sdim)`,
we have `sdim(S⁺) - sdim(S⁻) = 2^(∑ d_i) ≠ 0` in `ZMod p`, and hence `S⁺ ≇ S⁻`. -/
theorem half_spin_sep_of_per_block_lambda_sdim (p : ℕ) [Fact p.Prime] [CharP K p] (hp_odd : Odd p)
    {k : ℕ} (d : Fin k → ℕ) (hd_even : ∀ i, Even (d i))
    (hL : ∀ i, HasLambdaSdim p (jordanBlock K (d i))) :
    let u : Module.End K (∀ i : Fin k, Fin (d i) → K) :=
      LinearMap.piMap fun i ↦ jordanBlock K (d i)
    sdim p (extEven u) - sdim p (extOdd u) = (2 : ZMod p) ^ (∑ i : Fin k, d i) ∧
    ¬ ∃ e : ExtEven K (∀ i : Fin k, Fin (d i) → K) ≃ₗ[K] ExtOdd K (∀ i : Fin k, Fin (d i) → K),
      ∀ x, e (extEven u x) = extOdd u (e x) := by
  intro u
  have hpoly : sdimLambdaPoly p u = (1 - Polynomial.X) ^ (∑ i : Fin k, d i) := by
    rw [sdimLambdaPoly_piMap p hp_odd _ (fun i ↦ isUnipotent_jordanBlock K (d i))]
    have hfac : ∀ i : Fin k, sdimLambdaPoly p (jordanBlock K (d i)) = (1 - Polynomial.X) ^ (d i) :=
      fun i ↦ by
        have hi := hL i
        dsimp only [HasLambdaSdim] at hi
        rw [finrank_fin_fun] at hi
        have hneg : (-1 : ZMod p) ^ (d i + 1) = -1 := by
          obtain ⟨r, hr⟩ := hd_even i
          rw [hr, show r + r + 1 = 2 * r + 1 by omega, pow_succ, pow_mul]; norm_num
        rw [hi, hneg, map_neg, map_one, neg_mul, one_mul, ← sub_eq_add_neg]
    simp_rw [hfac, Finset.prod_pow_eq_pow_sum]
  have hdiff : sdim p (extEven u) - sdim p (extOdd u) = (2 : ZMod p) ^ (∑ i : Fin k, d i) := by
    rw [sdim_extEven_sub_extOdd p (isUnipotent_piMap _ fun i ↦ isUnipotent_jordanBlock K (d i))]
    have heval := congrArg (Polynomial.eval (-1 : ZMod p)) hpoly
    simp only [Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X,
      sub_neg_eq_add] at heval
    have h11 : (1 : ZMod p) + 1 = 2 := by ring
    rw [h11] at heval
    rw [← heval]
    dsimp only [sdimLambdaPoly]
    rw [Polynomial.eval_finsetSum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    exact mul_comm _ _
  refine ⟨hdiff, ?_⟩
  apply half_spin_sep_of_sdim_ne p
  intro hEq
  have h0 : sdim p (extEven u) - sdim p (extOdd u) = 0 := sub_eq_zero.mpr hEq
  rw [hdiff] at h0
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h20
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h20)
    have hp : p.Prime := Fact.out
    rcases hp_odd with ⟨t, ht⟩
    have := Nat.le_of_dvd (by decide) hdvd; have := hp.two_le; omega
  exact pow_ne_zero _ h2ne h0

/-- `HasParity` on all exterior powers of `J_m` implies `HasLambdaSdim` (both even and odd `m`). -/
theorem hasLambdaSdim_of_hasParity (p : ℕ) [Fact p.Prime] [CharP K p] {m : ℕ}
    (hP : ∀ r, HasParity p (extMap r (jordanBlock K m)) ((r * (m - 1) + 1 : ℕ) : ZMod 2)) :
    HasLambdaSdim p (jordanBlock K m) := by
  dsimp only [HasLambdaSdim]
  rw [finrank_fin_fun]
  ext r
  rw [coeff_sdimLambdaPoly]
  by_cases hrm : r ≤ m
  · have hcoeff : ((1 + Polynomial.C ((-1 : ZMod p) ^ (m + 1)) * Polynomial.X) ^ m).coeff r =
        (-1 : ZMod p) ^ (r * (m + 1)) * (m.choose r : ZMod p) := by
      rw [add_comm, add_pow, Polynomial.finsetSum_coeff]
      have h1 : r ∈ Finset.range (m + 1) := Finset.mem_range.mpr (by omega)
      rw [Finset.sum_eq_single r]
      · rw [one_pow, mul_one, mul_pow, ← Polynomial.C_pow, ← pow_mul, mul_comm (m + 1) r,
          Polynomial.coeff_mul_natCast, Polynomial.coeff_C_mul_X_pow]
        simp
      · intro k _ hkr
        rw [one_pow, mul_one, mul_pow, ← Polynomial.C_pow, Polynomial.coeff_mul_natCast,
          Polynomial.coeff_C_mul_X_pow]
        simp [Ne.symm hkr]
      · intro hnot; exact absurd h1 hnot
    rw [hcoeff]
    have hpar := hP r
    have hsdim := sdim_of_hasParity p (isUnipotent_extMap p (isUnipotent_jordanBlock K m) r) hpar
    rw [exteriorPower.finrank_eq, finrank_fin_fun] at hsdim
    rw [hsdim]
    congr 1
    by_cases hm0 : m = 0
    · subst hm0
      have hr0 : r = 0 := by omega
      subst hr0; simp
    · have hpar_eq : ((r * (m - 1) + 1 : ℕ) : ZMod 2) = 1 ↔ Even (r * (m + 1)) := by
        rcases Nat.even_or_odd (r * (m + 1)) with he | ho
        · have h1 : Even (r * (m - 1)) := by
            rcases Nat.even_or_odd r with hr | hr
            · exact hr.mul_right _
            · have hm_odd : Even (m + 1) := by
                rcases Nat.even_or_odd (m + 1) with h | h
                · exact h
                · exact absurd (hr.mul h) (Nat.not_odd_iff_even.mpr he)
              obtain ⟨t, ht⟩ := hm_odd
              exact (show Even (m - 1) from ⟨t - 1, by omega⟩).mul_left r
          obtain ⟨s, hs⟩ := h1
          simp only [he, hs, show s + s + 1 = 2 * s + 1 by omega, Nat.cast_add,
            Nat.cast_mul, show ((2 : ℕ) : ZMod 2) = 0 from rfl, zero_mul, zero_add, Nat.cast_one]
        · have h1 : Odd (r * (m - 1)) := by
            obtain ⟨hr, hm1⟩ := Nat.odd_mul.mp ho
            refine hr.mul ?_
            obtain ⟨t, ht⟩ := hm1
            exact ⟨t - 1, by omega⟩
          obtain ⟨s, hs⟩ := h1
          have hne : ¬ Even (r * (m + 1)) := Nat.not_even_iff_odd.mpr ho
          simp only [hne, iff_false, hs, show 2 * s + 1 + 1 = 2 * (s + 1) by omega, Nat.cast_mul,
            show ((2 : ℕ) : ZMod 2) = 0 from rfl, zero_mul]
          decide
      by_cases h1 : ((r * (m - 1) + 1 : ℕ) : ZMod 2) = 1
      · have hne0 : ((r * (m - 1) + 1 : ℕ) : ZMod 2) ≠ 0 := by rw [h1]; decide
        simp only [hne0, ↓reduceIte]
        exact (hpar_eq.mp h1).neg_one_pow.symm
      · have h0 : ((r * (m - 1) + 1 : ℕ) : ZMod 2) = 0 := by
          generalize ((r * (m - 1) + 1 : ℕ) : ZMod 2) = z at h1 ⊢
          fin_cases z
          · rfl
          · exact absurd rfl h1
        simp only [h0, ↓reduceIte]
        have ho : Odd (r * (m + 1)) := Nat.not_even_iff_odd.mp (mt hpar_eq.mpr h1)
        exact ho.neg_one_pow.symm
  · have h0 : ∀ d, blockCount (extMap r (jordanBlock K m)) d = 0 :=
      blockCount_extMap_of_finrank_lt (jordanBlock K m) (by rw [finrank_fin_fun]; omega)
    rw [sdim_eq_zero_of_inIp p (fun d _ ↦ h0 d)]
    symm
    apply Polynomial.coeff_eq_zero_of_natDegree_lt
    calc ((1 + Polynomial.C ((-1 : ZMod p) ^ (m + 1)) * Polynomial.X) ^ m).natDegree
        ≤ m * (1 + Polynomial.C ((-1 : ZMod p) ^ (m + 1)) * Polynomial.X).natDegree :=
          Polynomial.natDegree_pow_le
      _ ≤ m * 1 := by
          apply Nat.mul_le_mul_left
          exact (Polynomial.natDegree_add_le _ _).trans
            (max_le (by simp) ((Polynomial.natDegree_C_mul_le _ _).trans (by simp)))
      _ < r := by omega

end Theorems6And7

/-! ### 3. Unconditional Below-`p` Parity (`solve.md` Prop. 6.4 / Cor. 6.5), Theorem 3,
Proposition 4, and `solve.md` Theorems 4.1 / 6.8 / 6.9 -/

section BelowPAndTheorem3

variable {K : Type*} [Field K]

/-- Coordinate-wise `a`-th tensor power of `f : End K (I → K)` on `(Fin a → I) → K`. -/
def tensorPowOp (a : ℕ) {I : Type*} [Fintype I] [DecidableEq I] (f : Module.End K (I → K)) :
    Module.End K ((Fin a → I) → K) where
  toFun v α := ∑ β : Fin a → I, (∏ j : Fin a, f (Pi.single (β j) 1) (α j)) * v β
  map_add' v w := funext fun α ↦ by
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c v := funext fun α ↦ by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun β _ ↦ by ring

/-- Permutation action `(σ · v) α = v (α ∘ σ)` on `(Fin a → I) → K`. -/
def permAct {a : ℕ} {I : Type*} (σ : Equiv.Perm (Fin a)) :
    Module.End K ((Fin a → I) → K) where
  toFun v α := v (α ∘ σ)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma permAct_comm_tensorPowOp (a : ℕ) {I : Type*} [Fintype I] [DecidableEq I]
    (f : Module.End K (I → K)) (σ : Equiv.Perm (Fin a)) :
    Commute (permAct (K := K) (I := I) σ) (tensorPowOp a f) := by
  apply LinearMap.ext; intro v; funext α
  simp only [Module.End.mul_apply, permAct, tensorPowOp, LinearMap.coe_mk, AddHom.coe_mk,
    Function.comp_apply]
  let e : (Fin a → I) ≃ (Fin a → I) := Equiv.arrowCongr σ (Equiv.refl I)
  rw [← Equiv.sum_comp e.symm]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  have hprod : (∏ j : Fin a, f (Pi.single (β (σ j)) 1) (α (σ j))) =
      ∏ j : Fin a, f (Pi.single (β j) 1) (α j) :=
    Equiv.prod_comp σ fun j ↦ f (Pi.single (β j) 1) (α j)
  change (∏ j : Fin a, f (Pi.single (β (σ j)) 1) (α (σ j))) * v (β ∘ σ) = _
  rw [hprod]

private lemma tensorPowOp_zero_eq_one {I : Type*} [Fintype I] [DecidableEq I]
    (f : Module.End K (I → K)) : tensorPowOp 0 f = 1 := by
  apply LinearMap.ext; intro v; funext α
  simp only [tensorPowOp, LinearMap.coe_mk, AddHom.coe_mk, Finset.univ_unique, Finset.sum_singleton,
    Finset.univ_eq_empty, Finset.prod_empty, one_mul, Module.End.one_apply]
  exact congrArg v (funext fun j ↦ Fin.elim0 j)

private lemma tensorPowOp_succ_conj (a : ℕ) {I : Type*} [Fintype I] [DecidableEq I]
    (f : Module.End K (I → K)) :
    ∃ e : ((Fin (a + 1) → I) → K) ≃ₗ[K] ((I → K) ⊗[K] ((Fin a → I) → K)),
      ∀ v, e (tensorPowOp (a + 1) f v) = TensorProduct.map f (tensorPowOp a f) (e v) := by
  let eIdx : (Fin (a + 1) → I) ≃ I × (Fin a → I) :=
    { toFun := fun α ↦ (α 0, fun j ↦ α j.succ)
      invFun := fun p j ↦ Fin.cases p.1 p.2 j
      left_inv := fun α ↦ funext fun j ↦ Fin.cases rfl (fun _ ↦ rfl) j
      right_inv := fun _ ↦ rfl }
  let eLin : ((Fin (a + 1) → I) → K) ≃ₗ[K] ((I × (Fin a → I)) → K) :=
    { toFun := fun v p ↦ v (eIdx.symm p)
      invFun := fun w α ↦ w (eIdx α)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun v ↦ funext fun α ↦ congrArg v (eIdx.left_inv α)
      right_inv := fun w ↦ funext fun p ↦ congrArg w (eIdx.right_inv p) }
  refine ⟨eLin.trans (prodFunEquivTensor K I (Fin a → I)), fun v ↦ ?_⟩
  simp only [LinearEquiv.trans_apply, ← prodFunEquivTensor_map]
  congr 1
  funext ⟨x, α⟩
  simp only [eLin, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, tensorPowOp, prodFunOp]
  rw [← Equiv.sum_comp eIdx.symm, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  have hprod : (∏ j : Fin (a + 1), f (Pi.single (eIdx.symm (y, β) j) 1) (eIdx.symm (x, α) j)) =
      f (Pi.single y 1) x * ∏ j : Fin a, f (Pi.single (β j) 1) (α j) := by
    rw [Fin.prod_univ_succ]; rfl
  have hsingle : (∑ γ : Fin a → I,
      (∏ j : Fin a, f (Pi.single (γ j) 1) (α j)) *
        Pi.single (M := fun _ : Fin a → I ↦ K) β (1 : K) γ) =
      ∏ j : Fin a, f (Pi.single (β j) 1) (α j) := by
    rw [Finset.sum_eq_single β]
    · simp
    · intro γ _ hne; simp [Pi.single_eq_of_ne (M := fun _ : Fin a → I ↦ K) hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hprod, hsingle]

lemma isUnipotent_tensorPowOp (a : ℕ) {I : Type*}
    [Fintype I] [DecidableEq I] {f : Module.End K (I → K)} (hf : IsUnipotent f) :
    IsUnipotent (tensorPowOp a f) := by
  induction a with
  | zero =>
    rw [tensorPowOp_zero_eq_one]; exact ⟨1, by simp⟩
  | succ a ih =>
    obtain ⟨e, he⟩ := tensorPowOp_succ_conj a f
    exact isUnipotent_of_conj e he (OddPBarrier.IsUnipotent.tensorMap hf ih)

lemma tensorPowOp_pow_eq_one (a k : ℕ) {I : Type*}
    [Fintype I] [DecidableEq I] {f : Module.End K (I → K)} (hf : f ^ k = 1) :
    tensorPowOp a f ^ k = 1 := by
  induction a with
  | zero => rw [tensorPowOp_zero_eq_one, one_pow]
  | succ a ih =>
    obtain ⟨e, he⟩ := tensorPowOp_succ_conj a f
    have he_pow : ∀ m v, e ((tensorPowOp (a + 1) f ^ m) v) =
        TensorProduct.map (f ^ m) (tensorPowOp a f ^ m) (e v) := fun m ↦ by
      induction m with
      | zero => intro v; simp
      | succ m ihm =>
        intro v
        rw [pow_succ', Module.End.mul_apply, he, ihm, pow_succ', pow_succ',
          Module.End.mul_eq_comp, Module.End.mul_eq_comp, ← LinearMap.comp_apply,
          ← TensorProduct.map_comp]
    apply LinearMap.ext; intro v
    apply e.injective
    rw [he_pow k v, hf, ih]
    change TensorProduct.map (1 : Module.End K (I → K)) (1 : Module.End K _) (e v) = e v
    induction e v using TensorProduct.inductionOn with
    | tmul x y => simp
    | add x y hx hy => rw [map_add, hx, hy]

lemma hasParity_tensorPowOp (p : ℕ) [Fact p.Prime] [CharP K p] (hp_odd : Odd p)
    (a : ℕ) {I : Type*} [Fintype I] [DecidableEq I] {f : Module.End K (I → K)} {ε : ZMod 2}
    (hf : IsUnipotent f) (hpf : HasParity p f ε) :
    HasParity p (tensorPowOp a f) ((a : ZMod 2) * (ε + 1) + 1) := by
  have hp2 : p ≠ 2 := by obtain ⟨t, ht⟩ := hp_odd; omega
  induction a with
  | zero =>
    rw [tensorPowOp_zero_eq_one]
    intro c _ hne
    rw [blockCount_one] at hne
    have hc1 : c = 1 := by by_contra h; simp [h] at hne
    rw [hc1]; simp
  | succ a ih =>
    obtain ⟨e, he⟩ := tensorPowOp_succ_conj a f
    have hten := hasParity_tensor_unconditional p hp2 hf (isUnipotent_tensorPowOp a hf) hpf ih
    have hpar : ε + ((a : ZMod 2) * (ε + 1) + 1) + 1 =
        (((a + 1 : ℕ) : ZMod 2) * (ε + 1) + 1) := by
      push_cast; ring
    rw [hpar] at hten
    exact hasParity_of_sameModIp (fun c _ ↦ (blockCount_conj' _ _ e he c).symm) hten

private lemma hasParity_tensorPowOp_one (p : ℕ) [Fact p.Prime] [CharP K p] (hp_odd : Odd p)
    (a : ℕ) {I : Type*} [Fintype I] [DecidableEq I] {f : Module.End K (I → K)}
    (hf : IsUnipotent f) (hpf : HasParity p f 1) :
    HasParity p (tensorPowOp a f) 1 := by
  have h := hasParity_tensorPowOp p hp_odd a hf hpf
  have h1 : (a : ZMod 2) * (1 + 1) + 1 = 1 := by
    have h2 : (1 + 1 : ZMod 2) = 0 := by decide
    rw [h2, mul_zero, zero_add]
  rwa [h1] at h

/-- Antisymmetrizer idempotent `altProj a = (a!)⁻¹ ∑_σ sgn(σ) permAct σ` on `(Fin a → I) → K`. -/
noncomputable def altProj (a : ℕ) {I : Type*} : Module.End K ((Fin a → I) → K) :=
  (Nat.factorial a : K)⁻¹ •
    ∑ σ : Equiv.Perm (Fin a), (Equiv.Perm.sign σ : K) • permAct (K := K) (I := I) σ

private lemma permAct_comp_altProj {a : ℕ} {I : Type*} (τ : Equiv.Perm (Fin a)) :
    permAct (K := K) (I := I) τ * altProj a = (Equiv.Perm.sign τ : K) • altProj a := by
  apply LinearMap.ext; intro v; funext α
  simp only [Module.End.mul_apply, altProj, LinearMap.smul_apply, LinearMap.coe_sum,
    Finset.sum_apply, permAct, LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, smul_eq_mul,
    Finset.mul_sum]
  rw [← Equiv.sum_comp (Equiv.mulLeft τ⁻¹)]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  have hcomp : (α ∘ τ) ∘ (Equiv.mulLeft τ⁻¹ σ) = α ∘ σ := by
    funext j; simp [Function.comp_apply]
  have hsgn : (Equiv.Perm.sign (Equiv.mulLeft τ⁻¹ σ) : K) =
      (Equiv.Perm.sign τ : K) * (Equiv.Perm.sign σ : K) := by
    change (Equiv.Perm.sign (τ⁻¹ * σ) : K) = _
    rw [map_mul, map_inv, Int.units_inv_eq_self, Units.val_mul, Int.cast_mul]
  rw [hcomp, hsgn]; ring

lemma altProj_idem {a : ℕ} {I : Type*} (ha : (Nat.factorial a : K) ≠ 0) :
    altProj (K := K) (I := I) a * altProj a = altProj a := by
  have h1 : altProj (K := K) (I := I) a * altProj a =
      (Nat.factorial a : K)⁻¹ •
        ∑ σ : Equiv.Perm (Fin a), (Equiv.Perm.sign σ : K) • (permAct σ * altProj a) := by
    conv_lhs => arg 1; dsimp only [altProj]
    rw [smul_mul_assoc, Finset.sum_mul]
    simp_rw [smul_mul_assoc]
  rw [h1]
  have hterm : ∀ σ : Equiv.Perm (Fin a),
      (Equiv.Perm.sign σ : K) • (permAct (K := K) (I := I) σ * altProj a) = altProj a := fun σ ↦ by
    rw [permAct_comp_altProj, smul_smul]
    have hsq : ((Equiv.Perm.sign σ : ℤ) : K) * ((Equiv.Perm.sign σ : ℤ) : K) = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
    rw [hsq, one_smul]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul K, smul_smul, inv_mul_cancel₀ ha, one_smul]

lemma altProj_comm_tensorPowOp (a : ℕ) {I : Type*} [Fintype I] [DecidableEq I]
    (f : Module.End K (I → K)) : Commute (altProj (K := K) (I := I) a) (tensorPowOp a f) := by
  dsimp only [altProj]
  refine Commute.smul_left (Commute.sum_left _ _ _ fun σ _ ↦ ?_) _
  exact (permAct_comm_tensorPowOp a f σ).smul_left _

/-- Splitting a finite-dimensional module along a commuting idempotent `P`:
`blockCount f c = blockCount (f|_{range P}) c + blockCount (f|_{ker P}) c`. -/
private lemma blockCount_idempotent_split {V : Type*} [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] {P f : Module.End K V}
    (hP : P * P = P) (hcomm : Commute P f) (c : ℕ) :
    blockCount f c =
      blockCount (LinearMap.restrict f (fun x hx ↦ by
        obtain ⟨y, rfl⟩ := hx
        exact ⟨f y, commute_apply hcomm y⟩ :
          ∀ x ∈ LinearMap.range P, f x ∈ LinearMap.range P)) c +
      blockCount (LinearMap.restrict f (fun x hx ↦ by
        rw [LinearMap.mem_ker] at hx ⊢
        rw [commute_apply hcomm x, hx, map_zero] :
          ∀ x ∈ LinearMap.ker P, f x ∈ LinearMap.ker P)) c := by
  have hker_mem : ∀ v : V, v - P v ∈ LinearMap.ker P := fun v ↦ by
    rw [LinearMap.mem_ker, map_sub]
    have hpp := LinearMap.congr_fun hP v
    change P v - (P * P) v = 0
    rw [hpp, sub_self]
  let e : V ≃ₗ[K] (LinearMap.range P × LinearMap.ker P) :=
    { toFun := fun v ↦ (⟨P v, ⟨v, rfl⟩⟩, ⟨v - P v, hker_mem v⟩)
      invFun := fun p ↦ p.1.1 + p.2.1
      map_add' := fun u v ↦ Prod.ext (Subtype.ext (map_add P u v))
        (Subtype.ext (by simp [map_add]; abel))
      map_smul' := fun r v ↦ Prod.ext (Subtype.ext (map_smul P r v))
        (Subtype.ext (by simp [map_smul, smul_sub]))
      left_inv := fun v ↦ by simp
      right_inv := fun ⟨⟨x, ⟨y, hy⟩⟩, ⟨z, hz⟩⟩ ↦ by
        have hPx : P x = x := by
          rw [← hy]; exact LinearMap.congr_fun hP y
        have hPz : P z = 0 := LinearMap.mem_ker.mp hz
        refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
        · change P (x + z) = x; rw [map_add, hPx, hPz, add_zero]
        · change (x + z) - P (x + z) = z; rw [map_add, hPx, hPz, add_zero]; abel }
  rw [← blockCount_prodMap]
  refine blockCount_conj' _ _ e (fun v ↦ ?_) c
  have hc := commute_apply hcomm v
  refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
  · change P (f v) = f (P v); exact hc
  · change f v - P (f v) = f (v - P v); rw [map_sub, hc]

/-- Universal equivariant isomorphism `⋀[K]^a (I → K) ≃ₗ[K] LinearMap.range (altProj a)` for
`(a! : K) ≠ 0`, simultaneously intertwining `extMap a f` and `tensorPowOp a f` for every `f`. -/
lemma extMap_equiv_range_altProj_forall {a : ℕ} {I : Type*} [Fintype I] [DecidableEq I]
    (ha : (Nat.factorial a : K) ≠ 0) :
    ∃ e : (⋀[K]^a (I → K)) ≃ₗ[K] LinearMap.range (altProj (K := K) (I := I) a),
      ∀ (f : Module.End K (I → K)) (x : ⋀[K]^a (I → K)), e (extMap a f x) =
        LinearMap.restrict (tensorPowOp a f)
          (fun y hy ↦ by
            obtain ⟨w, rfl⟩ := hy
            exact ⟨tensorPowOp a f w, commute_apply (altProj_comm_tensorPowOp a f) w⟩)
          (e x) := by
  let mult : MultilinearMap K (fun _ : Fin a ↦ (I → K)) ((Fin a → I) → K) :=
    { toFun := fun v α ↦ ∏ j : Fin a, v j (α j)
      map_update_add' := fun v j x y ↦ funext fun α ↦ by
        simp only [Pi.add_apply]
        have h1 : ∀ t : Fin a, (Function.update v j (x + y)) t (α t) =
            Function.update (fun i ↦ v i (α i)) j (x (α j) + y (α j)) t := fun t ↦ by
          by_cases ht : t = j
          · subst ht; simp
          · simp [Function.update_of_ne ht]
        have h2 : ∀ t : Fin a, (Function.update v j x) t (α t) =
            Function.update (fun i ↦ v i (α i)) j (x (α j)) t := fun t ↦ by
          by_cases ht : t = j
          · subst ht; simp
          · simp [Function.update_of_ne ht]
        have h3 : ∀ t : Fin a, (Function.update v j y) t (α t) =
            Function.update (fun i ↦ v i (α i)) j (y (α j)) t := fun t ↦ by
          by_cases ht : t = j
          · subst ht; simp
          · simp [Function.update_of_ne ht]
        simp_rw [h1, h2, h3]
        have hmul := (MultilinearMap.mkPiRing K (Fin a) (1 : K)).map_update_add
          (fun i ↦ v i (α i)) j (x (α j)) (y (α j))
        simpa only [MultilinearMap.mkPiRing_apply, smul_eq_mul, mul_one] using hmul
      map_update_smul' := fun v j c x ↦ funext fun α ↦ by
        simp only [Pi.smul_apply, smul_eq_mul]
        have h1 : ∀ t : Fin a, (Function.update v j (c • x)) t (α t) =
            Function.update (fun i ↦ v i (α i)) j (c * x (α j)) t := fun t ↦ by
          by_cases ht : t = j
          · subst ht; simp
          · simp [Function.update_of_ne ht]
        have h2 : ∀ t : Fin a, (Function.update v j x) t (α t) =
            Function.update (fun i ↦ v i (α i)) j (x (α j)) t := fun t ↦ by
          by_cases ht : t = j
          · subst ht; simp
          · simp [Function.update_of_ne ht]
        simp_rw [h1, h2]
        have hmul := (MultilinearMap.mkPiRing K (Fin a) (1 : K)).map_update_smul
          (fun i ↦ v i (α i)) j c (x (α j))
        simpa only [MultilinearMap.mkPiRing_apply, smul_eq_mul, mul_one] using hmul }
  let Φ : (⋀[K]^a (I → K)) →ₗ[K] ((Fin a → I) → K) :=
    exteriorPower.alternatingMapLinearEquiv mult.alternatization
  have hΦ_ι : ∀ (v : Fin a → (I → K)) (α : Fin a → I),
      Φ (exteriorPower.ιMulti K a v) α =
        ∑ σ : Equiv.Perm (Fin a), (Equiv.Perm.sign σ : K) * ∏ j : Fin a, v (σ j) (α j) := by
    intro v α
    dsimp only [Φ]
    rw [exteriorPower.alternatingMapLinearEquiv_apply_ιMulti, MultilinearMap.alternatization_apply,
      Finset.sum_apply]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [Pi.smul_apply, Units.smul_def, zsmul_eq_mul, MultilinearMap.domDomCongr_apply]
    rfl
  let Ψ : ((Fin a → I) → K) →ₗ[K] (⋀[K]^a (I → K)) :=
    (Pi.basisFun K (Fin a → I)).constr K fun α ↦
      (Nat.factorial a : K)⁻¹ • exteriorPower.ιMulti K a (fun j ↦ Pi.single (α j) (1 : K))
  have hΨ_apply : ∀ w : (Fin a → I) → K,
      Ψ w = (Nat.factorial a : K)⁻¹ • ∑ α : Fin a → I,
        w α • exteriorPower.ιMulti K a (fun j ↦ Pi.single (α j) (1 : K)) := fun w ↦ by
    have hw : w = ∑ α : Fin a → I, w α • Pi.basisFun K (Fin a → I) α := by
      funext β
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.basisFun_apply]
      rw [Finset.sum_eq_single β]
      · simp
      · intro α _ hne; simp [Pi.single_eq_of_ne (Ne.symm hne)]
      · intro h; exact absurd (Finset.mem_univ _) h
    conv_lhs => rw [hw]
    rw [map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    simp only [map_smul, Ψ, Basis.constr_basis]
    rw [smul_comm]
  have hι_expand : ∀ v : Fin a → (I → K),
      ∑ α : Fin a → I, (∏ j : Fin a, v j (α j)) •
        exteriorPower.ιMulti K a (fun j ↦ Pi.single (α j) (1 : K)) =
      exteriorPower.ιMulti K a v := fun v ↦ by
    have hv : ∀ j : Fin a, v j = ∑ x : I, v j x • Pi.single x (1 : K) := fun j ↦ by
      funext y
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_single y]
      · simp
      · intro x _ hne; simp [Pi.single_eq_of_ne (Ne.symm hne)]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hsum := (exteriorPower.ιMulti K a (M := I → K)).toMultilinearMap.map_sum_finset
      (fun (j : Fin a) (x : I) ↦ v j x • Pi.single (M := fun _ : I ↦ K) x (1 : K))
      (fun _ : Fin a ↦ (Finset.univ : Finset I))
    simp only [Fintype.piFinset_univ] at hsum
    conv_rhs => rw [show v = fun j ↦ ∑ x : I, v j x • Pi.single x (1 : K) from funext hv]
    change _ = (exteriorPower.ιMulti K a (M := I → K)).toMultilinearMap
      (fun j ↦ ∑ x : I, v j x • Pi.single (M := fun _ : I ↦ K) x (1 : K))
    rw [hsum]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    exact ((exteriorPower.ιMulti K a (M := I → K)).toMultilinearMap.map_smul_univ
      (fun j ↦ v j (α j)) (fun j ↦ Pi.single (M := fun _ : I ↦ K) (α j) (1 : K))).symm
  have hΨΦ : ∀ x, Ψ (Φ x) = x := by
    suffices hlin : Ψ.comp Φ = LinearMap.id from LinearMap.congr_fun hlin
    apply exteriorPower.linearMap_ext; apply AlternatingMap.ext; intro v
    change Ψ (Φ (exteriorPower.ιMulti K a v)) = exteriorPower.ιMulti K a v
    rw [hΨ_apply]
    simp_rw [hΦ_ι, Finset.sum_smul]
    rw [Finset.sum_comm]
    have hterm : ∀ σ : Equiv.Perm (Fin a),
        (∑ α : Fin a → I, ((Equiv.Perm.sign σ : K) * ∏ j : Fin a, v (σ j) (α j)) •
          exteriorPower.ιMulti K a (fun j ↦ Pi.single (α j) (1 : K))) =
        exteriorPower.ιMulti K a v := fun σ ↦ by
      have h1 : (∑ α : Fin a → I, ((Equiv.Perm.sign σ : K) * ∏ j : Fin a, v (σ j) (α j)) •
            exteriorPower.ιMulti K a (fun j ↦ Pi.single (α j) (1 : K))) =
          (Equiv.Perm.sign σ : K) • ∑ α : Fin a → I, (∏ j : Fin a, (v ∘ σ) j (α j)) •
            exteriorPower.ιMulti K a (fun j ↦ Pi.single (M := fun _ : I ↦ K) (α j) (1 : K)) := by
        rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun α _ ↦ by rw [mul_smul]; rfl
      rw [h1, hι_expand (v ∘ σ), (exteriorPower.ιMulti K a).map_perm, Units.smul_def,
        ← Int.cast_smul_eq_zsmul K, smul_smul]
      have hsq : ((Equiv.Perm.sign σ : ℤ) : K) * ((Equiv.Perm.sign σ : ℤ) : K) = 1 := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
      rw [hsq, one_smul]
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
      ← Nat.cast_smul_eq_nsmul K, smul_smul, inv_mul_cancel₀ ha, one_smul]
  have hΦΨ : ∀ w, Φ (Ψ w) = altProj a w := by
    suffices hlin : Φ.comp Ψ = altProj a from LinearMap.congr_fun hlin
    apply (Pi.basisFun K (Fin a → I)).ext; intro α
    funext β
    rw [LinearMap.comp_apply]
    dsimp only [Ψ]
    rw [Basis.constr_basis, map_smul, Pi.smul_apply, smul_eq_mul, hΦ_ι]
    simp only [altProj, LinearMap.smul_apply, LinearMap.coe_sum, Finset.sum_apply, permAct,
      LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, smul_eq_mul, Pi.basisFun_apply]
    congr 1
    rw [← Equiv.sum_comp (Equiv.inv (Equiv.Perm (Fin a)))]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    have hsgn : (Equiv.Perm.sign (Equiv.inv (Equiv.Perm (Fin a)) σ) : K) =
        (Equiv.Perm.sign σ : K) := by
      change (Equiv.Perm.sign σ⁻¹ : K) = _
      rw [map_inv, Int.units_inv_eq_self]
    rw [hsgn]
    congr 1
    simp only [Equiv.inv_apply]
    by_cases hEq : β ∘ σ = α
    · have h1 : ∀ j : Fin a, Pi.single (M := fun _ : I ↦ K) (α (σ⁻¹ j)) (1 : K) (β j) = 1 :=
        fun j ↦ by
        have : α (σ⁻¹ j) = β j := by rw [← hEq]; simp [Function.comp_apply]
        rw [this, Pi.single_eq_same]
      rw [Finset.prod_eq_one (fun j _ ↦ h1 j), hEq, Pi.single_eq_same]
    · have hne : ∃ j : Fin a, α (σ⁻¹ j) ≠ β j := by
        by_contra hall; push Not at hall; apply hEq; funext j
        have := hall (σ j); simpa using this.symm
      obtain ⟨j, hj⟩ := hne
      rw [Finset.prod_eq_zero (Finset.mem_univ j) (Pi.single_eq_of_ne hj.symm _),
        Pi.single_eq_of_ne (M := fun _ : Fin a → I ↦ K) hEq 1]
  have hΦ_mem : ∀ x, Φ x ∈ LinearMap.range (altProj (K := K) (I := I) a) := fun x ↦
    ⟨Φ x, by rw [← hΦΨ, hΨΦ]⟩
  have hΦ_map : ∀ (f : Module.End K (I → K)) (x : ⋀[K]^a (I → K)),
      Φ (extMap a f x) = tensorPowOp a f (Φ x) := by
    intro f
    suffices hlin : Φ.comp (extMap a f) = (tensorPowOp a f).comp Φ from LinearMap.congr_fun hlin
    apply exteriorPower.linearMap_ext; apply AlternatingMap.ext; intro v
    funext α
    change Φ (extMap a f (exteriorPower.ιMulti K a v)) α =
      tensorPowOp a f (Φ (exteriorPower.ιMulti K a v)) α
    rw [extMap, exteriorPower.map_apply_ιMulti, hΦ_ι]
    dsimp only [tensorPowOp, LinearMap.coe_mk, AddHom.coe_mk]
    simp_rw [hΦ_ι, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    have h1 : (∑ β : Fin a → I,
        (∏ j : Fin a, f (Pi.single (β j) 1) (α j)) *
          ((Equiv.Perm.sign σ : K) * ∏ j : Fin a, v (σ j) (β j))) =
        (Equiv.Perm.sign σ : K) * ∑ β : Fin a → I,
          ∏ j : Fin a, (v (σ j) (β j) * f (Pi.single (β j) 1) (α j)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun β _ ↦ ?_
      rw [Finset.prod_mul_distrib]; ring
    rw [h1]; congr 1
    have hfact : ∀ j : Fin a, f (v (σ j)) (α j) =
        ∑ x : I, v (σ j) x * f (Pi.single x (1 : K)) (α j) := fun j ↦ by
      have hvj : v (σ j) = ∑ x : I, v (σ j) x • Pi.single x (1 : K) := by
        funext y
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        rw [Finset.sum_eq_single y]
        · simp
        · intro x _ hne; simp [Pi.single_eq_of_ne (Ne.symm hne)]
        · intro h; exact absurd (Finset.mem_univ _) h
      conv_lhs => rw [hvj, map_sum]
      simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul]
    calc (∏ j : Fin a, (f ∘ v) (σ j) (α j))
        = ∏ j : Fin a, ∑ x : I, v (σ j) x * f (Pi.single x (1 : K)) (α j) :=
          Finset.prod_congr rfl fun j _ ↦ hfact j
      _ = ∑ β : Fin a → I, ∏ j : Fin a, v (σ j) (β j) * f (Pi.single (β j) (1 : K)) (α j) :=
          Fintype.prod_sum _
  let e : (⋀[K]^a (I → K)) ≃ₗ[K] LinearMap.range (altProj (K := K) (I := I) a) :=
    { toFun := fun x ↦ ⟨Φ x, hΦ_mem x⟩
      invFun := fun y ↦ Ψ y.1
      map_add' := fun x y ↦ Subtype.ext (map_add Φ x y)
      map_smul' := fun r x ↦ Subtype.ext (map_smul Φ r x)
      left_inv := fun x ↦ hΨΦ x
      right_inv := fun ⟨y, ⟨w, hw⟩⟩ ↦ Subtype.ext (by
        change Φ (Ψ y) = y
        rw [hΦΨ, ← hw]
        exact LinearMap.congr_fun (altProj_idem ha) w) }
  exact ⟨e, fun f x ↦ Subtype.ext (hΦ_map f x)⟩

private lemma extMap_equiv_range_altProj {a : ℕ} {I : Type*} [Fintype I] [DecidableEq I]
    (ha : (Nat.factorial a : K) ≠ 0) (f : Module.End K (I → K)) :
    ∃ e : (⋀[K]^a (I → K)) ≃ₗ[K] LinearMap.range (altProj (K := K) (I := I) a),
      ∀ x, e (extMap a f x) =
        LinearMap.restrict (tensorPowOp a f)
          (fun y hy ↦ by
            obtain ⟨w, rfl⟩ := hy
            exact ⟨tensorPowOp a f w, commute_apply (altProj_comm_tensorPowOp a f) w⟩)
          (e x) := by
  obtain ⟨e, he⟩ := extMap_equiv_range_altProj_forall (K := K) (I := I) ha
  exact ⟨e, he f⟩

/-- For `a < p`, `Λ^a(J_{p-1})` has the exact non-`p`-divisible type `J_1` (`a` even) or
`J_{p-1}` (`a` odd). -/
private lemma blockCount_extMap_jordanBlock_sub_one_lt_prime (p : ℕ) [Fact p.Prime] [CharP K p]
    {a : ℕ} (ha : a < p) (c : ℕ) (hc : ¬ p ∣ c) :
    blockCount (extMap a (jordanBlock K (p - 1))) c =
      if Even a then (if c = 1 then 1 else 0) else (if c = p - 1 then 1 else 0) := by
  have hp : p.Prime := Fact.out
  induction a generalizing c with
  | zero =>
    rw [blockCount_extMap_zero]; simp [Even.zero]
  | succ a ih =>
    have hndvd : ¬ p ∣ (a + 1) := fun h ↦ by
      have := Nat.le_of_dvd (Nat.succ_pos a) h; omega
    have hpow : (extMap (a + 1) (jordanBlock K (p - 1)) - 1) ^ p = 0 := by
      have h1 : (jordanBlock K (p - 1) - 1) ^ p = 0 := by
        rw [jordanBlock_sub_one]
        calc shift K (p - 1) ^ p = shift K (p - 1) ^ ((p - 1) + 1) := by
              congr 1; exact (Nat.sub_add_cancel hp.one_le).symm
          _ = 0 := by rw [pow_add, shift_pow_self, zero_mul]
      have hp1 : jordanBlock K (p - 1) ^ p = 1 := by
        have hsub := sub_one_pow_prime_pow (K := K) p (jordanBlock K (p - 1)) 1
        simp only [pow_one] at hsub
        rw [← sub_eq_zero, ← hsub]; exact h1
      have hsub2 := sub_one_pow_prime_pow (K := K) p (extMap (a + 1) (jordanBlock K (p - 1))) 1
      simp only [pow_one] at hsub2
      rw [hsub2, extMap_pow, hp1, extMap_one, sub_self]
    by_cases hc0 : c = 0
    · exfalso; exact hc (hc0 ▸ dvd_zero p)
    · by_cases hcp : c < p
      · have hsh := heller_shift_extMap_jordanBlock_sub_one (K := K) p 1 (a + 1)
          hndvd (j := c) (by omega) (by simpa using hcp)
        have hsh_cast : ∀ n : ℕ, n = p ^ 1 →
            blockCount (extMap (a + 1) (jordanBlock K (n - 1))) c =
              blockCount (extMap a (jordanBlock K (n - 1))) (n - c) := by
          rintro _ rfl; exact hsh
        rw [hsh_cast p (pow_one p).symm, ih (by omega) (p - c) (fun h ↦ hc (by
          have : p ∣ p - (p - c) := Nat.dvd_sub (dvd_refl p) h
          rwa [Nat.sub_sub_self (by omega)] at this))]
        by_cases hea : Even a
        · have ho : ¬ Even (a + 1) := by rw [Nat.even_add_one]; exact not_not.mpr hea
          simp only [hea, ho, ↓reduceIte]
          have hiff : p - c = 1 ↔ c = p - 1 := by omega
          by_cases h : c = p - 1 <;> simp [h, hiff]
          omega
        · have he : Even (a + 1) := by rw [Nat.even_add_one]; exact hea
          simp only [hea, he, ↓reduceIte]
          have hiff : p - c = p - 1 ↔ c = 1 := by omega
          by_cases h : c = 1 <;> simp [h, hiff]
      · have hgt : p < c := by
          have : c ≠ p := fun h ↦ hc (h ▸ dvd_refl p)
          omega
        rw [blockCount_eq_zero_of_sub_one_pow_eq_zero hpow hgt]
        have h1 : c ≠ 1 := by have := hp.two_le; omega
        have h2 : c ≠ p - 1 := by omega
        simp [h1, h2]

private lemma blockCount_tensor_jordanBlock_sub_one_prime (p : ℕ) [Fact p.Prime] [CharP K p]
    (c : ℕ) :
    blockCount (TensorProduct.map (jordanBlock K (p - 1)) (jordanBlock K (p - 1))) c =
      (if c = 1 then 1 else 0) + (if c = p then p - 2 else 0) := by
  have hp : p.Prime := Fact.out
  have h1 := blockCount_tensor_jordanBlock_sub_one (K := K) p (i := 1) (b := p - 1)
    le_rfl (by have := hp.two_le; omega) (by simp) c
  have hcast : ∀ n : ℕ, n = p ^ 1 →
      blockCount (TensorProduct.map (jordanBlock K (n - 1)) (jordanBlock K (p - 1))) c =
      (if p - 1 < p ^ 1 ∧ c = p ^ 1 - (p - 1) then 1 else 0) +
        (if c = p ^ 1 then p - 1 - 1 else 0) := by
    rintro _ rfl; exact h1
  rw [hcast p (pow_one p).symm, pow_one]
  have hlt : p - 1 < p := Nat.sub_lt hp.pos one_pos
  have hsub : p - (p - 1) = 1 := by have := hp.two_le; omega
  have hsub2 : p - 1 - 1 = p - 2 := by omega
  simp [hlt, hsub, hsub2]

private lemma blockCount_tensor_jordanBlock_one_right (n c : ℕ) :
    blockCount (TensorProduct.map (jordanBlock K n) (jordanBlock K 1)) c =
      blockCount (jordanBlock K n) c := by
  have hjb1 : jordanBlock K 1 = 1 := by
    apply LinearMap.ext; intro w; funext i; fin_cases i
    change w 0 + (if h : (0 : ℕ) + 1 < 1 then w ⟨1, h⟩ else 0) = w 0; simp
  let e1 : (Fin 1 → K) ≃ₗ[K] K :=
    { toFun := fun w ↦ w 0
      invFun := fun r _ ↦ r
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun w ↦ funext fun i ↦ by fin_cases i; rfl
      right_inv := fun _ ↦ rfl }
  let e : ((Fin n → K) ⊗[K] (Fin 1 → K)) ≃ₗ[K] (Fin n → K) :=
    (TensorProduct.congr (LinearEquiv.refl K _) e1).trans (TensorProduct.rid K _)
  refine blockCount_conj' _ _ e (fun t ↦ ?_) c
  induction t using TensorProduct.inductionOn with
  | tmul u v =>
    rw [hjb1]; simp [e, e1]
  | add x y hx hy => simp [map_add, hx, hy]

/-- For `a < p`, `(J_{p-1})^{⊗a}` has the exact same non-`p`-divisible type `J_1` (`a` even) or
`J_{p-1}` (`a` odd). -/
private lemma blockCount_tensorPowOp_jordanBlock_sub_one (p : ℕ) [Fact p.Prime] [CharP K p]
    (a : ℕ) (c : ℕ) (hc : ¬ p ∣ c) :
    blockCount (tensorPowOp a (jordanBlock K (p - 1))) c =
      if Even a then (if c = 1 then 1 else 0) else (if c = p - 1 then 1 else 0) := by
  have hp : p.Prime := Fact.out
  induction a generalizing c with
  | zero =>
    rw [tensorPowOp_zero_eq_one, blockCount_one]
    have hfin : finrank K ((Fin 0 → Fin (p - 1)) → K) = 1 := by
      rw [Module.finrank_fintype_fun_eq_card, Fintype.card_pi]; simp
    rw [hfin]; simp
  | succ a ih =>
    obtain ⟨e, he⟩ := tensorPowOp_succ_conj a (jordanBlock K (p - 1))
    rw [blockCount_conj' _ _ e he c]
    by_cases hea : Even a
    · have ho : ¬ Even (a + 1) := by rw [Nat.even_add_one]; exact not_not.mpr hea
      simp only [ho, ↓reduceIte]
      have hsame : SameModIp p (tensorPowOp a (jordanBlock K (p - 1))) (jordanBlock K 1) :=
        fun d hd ↦ by rw [ih d hd, blockCount_jordanBlock K one_pos d]; simp [hea]
      rw [sameModIp_tensor_right p (isUnipotent_jordanBlock K (p - 1))
          (isUnipotent_tensorPowOp a (isUnipotent_jordanBlock K (p - 1)))
          (isUnipotent_jordanBlock K 1) hsame c hc,
        blockCount_tensor_jordanBlock_one_right,
        blockCount_jordanBlock K (by have := hp.two_le; omega) c]
    · have he' : Even (a + 1) := by rw [Nat.even_add_one]; exact hea
      simp only [he', ↓reduceIte]
      have hsame : SameModIp p (tensorPowOp a (jordanBlock K (p - 1))) (jordanBlock K (p - 1)) :=
        fun d hd ↦ by
          rw [ih d hd, blockCount_jordanBlock K (by have := hp.two_le; omega) d]; simp [hea]
      rw [sameModIp_tensor_right p (isUnipotent_jordanBlock K (p - 1))
          (isUnipotent_tensorPowOp a (isUnipotent_jordanBlock K (p - 1)))
          (isUnipotent_jordanBlock K (p - 1)) hsame c hc,
        blockCount_tensor_jordanBlock_sub_one_prime p c]
      have hne : c ≠ p := fun h ↦ hc (h ▸ dvd_refl p)
      simp [hne]

/-- Any unipotent `f` with `blockCount f 1 ≥ 1` has `K` (acting trivially) as a direct summand. -/
private lemma exists_trivial_retract_of_n1_pos {V : Type*} [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] {f : Module.End K V} (hf : IsUnipotent f)
    (hn1 : 0 < blockCount f 1) :
    ∃ (ι : K →ₗ[K] V) (π : V →ₗ[K] K),
      π.comp ι = LinearMap.id ∧ (∀ r, f (ι r) = ι r) ∧ (∀ v, π (f v) = π v) := by
  classical
  obtain ⟨k, a, e, ha_pos, he, hcard⟩ := exists_piMap_jordanBlock hf
  rw [hcard 1 one_pos] at hn1
  obtain ⟨j₀, hj₀⟩ := Finset.card_pos.mp hn1
  have haj₀ : a j₀ = 1 := (Finset.mem_filter.mp hj₀).2
  let ι : K →ₗ[K] V :=
    { toFun := fun r ↦ e.symm (Pi.single j₀ (fun _ ↦ r))
      map_add' := fun r s ↦ by
        rw [← map_add]; congr 1; funext j; by_cases hj : j = j₀
        · subst hj; funext i; simp
        · simp [Pi.single_eq_of_ne hj]
      map_smul' := fun c r ↦ by
        rw [← map_smul]; congr 1; funext j; by_cases hj : j = j₀
        · subst hj; funext i; simp
        · simp [Pi.single_eq_of_ne hj] }
  let π : V →ₗ[K] K :=
    { toFun := fun v ↦ e v j₀ ⟨0, by omega⟩
      map_add' := fun u v ↦ by simp
      map_smul' := fun c v ↦ by simp }
  have hjb_j₀ : jordanBlock K (a j₀) = 1 := by
    have hjb1 : jordanBlock K 1 = 1 := by
      apply LinearMap.ext; intro w; funext i; fin_cases i
      change w 0 + (if h : (0 : ℕ) + 1 < 1 then w ⟨1, h⟩ else 0) = w 0; simp
    have hcast : ∀ n : ℕ, n = 1 → jordanBlock K n = 1 := by rintro _ rfl; exact hjb1
    exact hcast (a j₀) haj₀
  refine ⟨ι, π, ?_, ?_, ?_⟩
  · apply LinearMap.ext; intro r
    simp [ι, π]
  · intro r
    apply e.injective
    rw [he]; simp only [ι, LinearMap.coe_mk, AddHom.coe_mk, LinearEquiv.apply_symm_apply]
    funext j; by_cases hj : j = j₀
    · subst hj
      change jordanBlock K (a j) (Pi.single (M := fun j : Fin k ↦ Fin (a j) → K) j
        (fun _ ↦ r) j) = Pi.single (M := fun j : Fin k ↦ Fin (a j) → K) j (fun _ ↦ r) j
      rw [hjb_j₀, Module.End.one_apply]
    · change jordanBlock K (a j) (Pi.single (M := fun j : Fin k ↦ Fin (a j) → K) j₀
        (fun _ ↦ r) j) = Pi.single (M := fun j : Fin k ↦ Fin (a j) → K) j₀ (fun _ ↦ r) j
      rw [Pi.single_eq_of_ne hj, map_zero]
  · intro v
    simp only [π, LinearMap.coe_mk, AddHom.coe_mk, he]
    change jordanBlock K (a j₀) (e v j₀) ⟨0, by omega⟩ = e v j₀ ⟨0, by omega⟩
    rw [hjb_j₀, Module.End.one_apply]

private lemma factorial_cast_ne_zero (p : ℕ) [Fact p.Prime] [CharP K p] {a : ℕ} (ha : a < p) :
    (Nat.factorial a : K) ≠ 0 := by
  have hp : p.Prime := Fact.out
  have hndvd : ∀ n < p, ¬ p ∣ Nat.factorial n := by
    intro n
    induction n with
    | zero =>
      intro _ h; have := Nat.le_of_dvd one_pos h; have := hp.two_le; omega
    | succ n ih =>
      intro hn h
      rw [Nat.factorial_succ] at h
      rcases hp.dvd_mul.mp h with h1 | h2
      · have := Nat.le_of_dvd (Nat.succ_pos n) h1; omega
      · exact ih (by omega) h2
  intro h0
  exact hndvd a ha ((CharP.cast_eq_zero_iff K p _).mp h0)

/-- Helper 1 for `solve_prop64`: `Λ^a(J_d)` is a direct summand of
`Λ^a(J_{p-1} ⊗ (J_{p-1} ⊗ J_d))`. -/
private lemma solve_prop64_retract_Z (p : ℕ) [Fact p.Prime] [CharP K p] {d a : ℕ} (c : ℕ) :
    let J := jordanBlock K (p - 1)
    let Y := prodFunOp J (jordanBlock K d)
    let Z := prodFunOp J Y
    blockCount (extMap a (jordanBlock K d)) c ≤ blockCount (extMap a Z) c := by
  intro J Y Z
  have hp : p.Prime := Fact.out
  have hJJ_n1 : 0 < blockCount (TensorProduct.map J J) 1 := by
    change 0 < blockCount (TensorProduct.map (jordanBlock K (p - 1)) (jordanBlock K (p - 1))) 1
    rw [blockCount_tensor_jordanBlock_sub_one_prime p 1]
    simp
  obtain ⟨ι₀, π₀, hπι₀, hι₀_eq, hπ₀_eq⟩ := exists_trivial_retract_of_n1_pos
    (OddPBarrier.IsUnipotent.tensorMap (isUnipotent_jordanBlock K (p - 1))
      (isUnipotent_jordanBlock K (p - 1))) hJJ_n1
  let eAssoc : ((Fin (p - 1) × (Fin (p - 1) × Fin d)) → K) ≃ₗ[K]
      (((Fin (p - 1) → K) ⊗[K] (Fin (p - 1) → K)) ⊗[K] (Fin d → K)) :=
    ((prodFunEquivTensor K (Fin (p - 1)) (Fin (p - 1) × Fin d)).trans
      (TensorProduct.congr (LinearEquiv.refl K _)
        (prodFunEquivTensor K (Fin (p - 1)) (Fin d)))).trans
      (TensorProduct.assoc K _ _ _).symm
  have heAssoc : ∀ w, eAssoc (Z w) =
      TensorProduct.map (TensorProduct.map J J) (jordanBlock K d) (eAssoc w) := fun w ↦ by
    dsimp only [eAssoc, LinearEquiv.trans_apply]
    rw [prodFunEquivTensor_map]
    generalize prodFunEquivTensor K (Fin (p - 1)) (Fin (p - 1) × Fin d) w = t
    induction t using TensorProduct.inductionOn with
    | tmul u v =>
      simp only [TensorProduct.map_tmul, TensorProduct.congr_tmul, LinearEquiv.refl_apply]
      rw [prodFunEquivTensor_map]
      generalize prodFunEquivTensor K (Fin (p - 1)) (Fin d) v = s
      induction s using TensorProduct.inductionOn with
      | tmul x y => simp
      | add x y hx hy => simp [TensorProduct.tmul_add, map_add, hx, hy]
    | add x y hx hy => simp [map_add, hx, hy]
  let ιZ : (Fin d → K) →ₗ[K] ((Fin (p - 1) × (Fin (p - 1) × Fin d)) → K) :=
    eAssoc.symm.toLinearMap.comp
      ((LinearMap.rTensor (Fin d → K) ι₀).comp
        (TensorProduct.lid K (Fin d → K)).symm.toLinearMap)
  let πZ : ((Fin (p - 1) × (Fin (p - 1) × Fin d)) → K) →ₗ[K] (Fin d → K) :=
    (TensorProduct.lid K (Fin d → K)).toLinearMap.comp
      ((LinearMap.rTensor (Fin d → K) π₀).comp eAssoc.toLinearMap)
  have hπιZ : πZ.comp ιZ = LinearMap.id := by
    apply LinearMap.ext; intro v
    simp only [πZ, ιZ, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearEquiv.apply_symm_apply, TensorProduct.lid_symm_apply, LinearMap.rTensor_tmul,
      LinearMap.id_apply]
    have h1 := LinearMap.congr_fun hπι₀ (1 : K)
    simp only [LinearMap.comp_apply, LinearMap.id_apply] at h1
    rw [h1, TensorProduct.lid_tmul, one_smul]
  have hιZ_eq : ∀ v, Z (ιZ v) = ιZ (jordanBlock K d v) := fun v ↦ by
    apply eAssoc.injective
    rw [heAssoc]
    simp only [ιZ, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply,
      TensorProduct.lid_symm_apply, LinearMap.rTensor_tmul, TensorProduct.map_tmul]
    change (TensorProduct.map (jordanBlock K (p - 1)) (jordanBlock K (p - 1))) (ι₀ 1) ⊗ₜ[K]
      jordanBlock K d v = _
    rw [hι₀_eq 1]
  have hπZ_eq : ∀ w, πZ (Z w) = jordanBlock K d (πZ w) := fun w ↦ by
    simp only [πZ, LinearMap.comp_apply, LinearEquiv.coe_coe, heAssoc]
    generalize eAssoc w = t
    induction t using TensorProduct.inductionOn with
    | tmul u v =>
      simp only [TensorProduct.map_tmul, LinearMap.rTensor_tmul, TensorProduct.lid_tmul, map_smul]
      congr 1; exact hπ₀_eq u
    | add x y hx hy => simp only [map_add]; rw [hx, hy]
  exact blockCount_le_of_retract (exteriorPower.map a ιZ) (exteriorPower.map a πZ)
    (LinearMap.congr_fun (show (exteriorPower.map a πZ).comp (exteriorPower.map a ιZ) =
        LinearMap.id by
      apply exteriorPower.linearMap_ext; apply AlternatingMap.ext; intro v
      simp only [LinearMap.compAlternatingMap_apply, LinearMap.comp_apply,
        exteriorPower.map_apply_ιMulti, LinearMap.id_apply]
      congr 1; funext j; exact LinearMap.congr_fun hπιZ (v j)))
    (LinearMap.congr_fun (show (exteriorPower.map a ιZ).comp (extMap a (jordanBlock K d)) =
        (extMap a Z).comp (exteriorPower.map a ιZ) by
      apply exteriorPower.linearMap_ext; apply AlternatingMap.ext; intro v
      simp only [LinearMap.compAlternatingMap_apply, LinearMap.comp_apply, extMap,
        exteriorPower.map_apply_ιMulti]
      congr 1; funext j; exact (hιZ_eq (v j)).symm))
    (LinearMap.congr_fun (show (exteriorPower.map a πZ).comp (extMap a Z) =
        (extMap a (jordanBlock K d)).comp (exteriorPower.map a πZ) by
      apply exteriorPower.linearMap_ext; apply AlternatingMap.ext; intro v
      simp only [LinearMap.compAlternatingMap_apply, LinearMap.comp_apply, extMap,
        exteriorPower.map_apply_ιMulti]
      congr 1; funext j; exact hπZ_eq (v j))) c

/-- Universal splitting of `((Fin a → I₁ × I₂) → K)` into
`((Fin a → I₁) → K) ⊗ ((Fin a → I₂) → K)` simultaneously intertwining
`tensorPowOp a (prodFunOp f g)` for all `f, g` and `permAct σ` for all `σ`. -/
lemma tensorPowOp_prodFunOp_split_forall (a : ℕ) {I₁ I₂ : Type*}
    [Fintype I₁] [DecidableEq I₁] [Fintype I₂] [DecidableEq I₂] :
    ∃ e : ((Fin a → I₁ × I₂) → K) ≃ₗ[K] (((Fin a → I₁) → K) ⊗[K] ((Fin a → I₂) → K)),
      (∀ (f : Module.End K (I₁ → K)) (g : Module.End K (I₂ → K)) w,
        e (tensorPowOp a (prodFunOp f g) w) =
          TensorProduct.map (tensorPowOp a f) (tensorPowOp a g) (e w)) ∧
      (∀ σ : Equiv.Perm (Fin a), ∀ w, e (permAct σ w) =
        TensorProduct.map (permAct σ) (permAct σ) (e w)) := by
  let eArr : (Fin a → I₁ × I₂) ≃ (Fin a → I₁) × (Fin a → I₂) :=
    { toFun := fun α ↦ (fun j ↦ (α j).1, fun j ↦ (α j).2)
      invFun := fun p' j ↦ (p'.1 j, p'.2 j)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let eArrLin : ((Fin a → I₁ × I₂) → K) ≃ₗ[K] (((Fin a → I₁) × (Fin a → I₂)) → K) :=
    { toFun := fun v p' ↦ v (eArr.symm p')
      invFun := fun w α ↦ w (eArr α)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun v ↦ funext fun α ↦ congrArg v (eArr.left_inv α)
      right_inv := fun w ↦ funext fun p' ↦ congrArg w (eArr.right_inv p') }
  refine ⟨eArrLin.trans (prodFunEquivTensor K (Fin a → I₁) (Fin a → I₂)),
    fun f g w ↦ ?_, fun σ w ↦ ?_⟩
  · simp only [LinearEquiv.trans_apply, ← prodFunEquivTensor_map]
    congr 1; funext ⟨α₁, α₂⟩
    simp only [eArrLin, LinearEquiv.coe_mk, tensorPowOp, prodFunOp, LinearMap.coe_mk,
      AddHom.coe_mk]
    rw [← Equiv.sum_comp eArr.symm, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun β₁ _ ↦ ?_
    refine Finset.sum_congr rfl fun β₂ _ ↦ ?_
    have hprod : (∏ j : Fin a, prodFunOp f g (Pi.single (β₁ j, β₂ j) 1) (α₁ j, α₂ j)) =
        (∏ j : Fin a, f (Pi.single (β₁ j) 1) (α₁ j)) *
        (∏ j : Fin a, g (Pi.single (β₂ j) 1) (α₂ j)) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      dsimp only [prodFunOp, LinearMap.coe_mk, AddHom.coe_mk]
      rw [Finset.sum_eq_single (β₁ j)]
      · rw [Finset.sum_eq_single (β₂ j)]
        · simp
        · intro y _ hy
          have hne : (β₁ j, y) ≠ (β₁ j, β₂ j) := fun h ↦ hy (Prod.mk.inj h).2
          rw [Pi.single_eq_of_ne (M := fun _ : I₁ × I₂ ↦ K) hne 1, mul_zero]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro x _ hx
        refine Finset.sum_eq_zero fun y _ ↦ ?_
        have hne : (x, y) ≠ (β₁ j, β₂ j) := fun h ↦ hx (Prod.mk.inj h).1
        rw [Pi.single_eq_of_ne (M := fun _ : I₁ × I₂ ↦ K) hne 1, mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hs1 : (∑ γ : Fin a → I₁,
        (∏ j : Fin a, f (Pi.single (γ j) 1) (α₁ j)) *
          Pi.single (M := fun _ : Fin a → I₁ ↦ K) β₁ (1 : K) γ) =
        ∏ j : Fin a, f (Pi.single (β₁ j) 1) (α₁ j) := by
      rw [Finset.sum_eq_single β₁]
      · simp
      · intro γ _ hne; simp [Pi.single_eq_of_ne (M := fun _ : Fin a → I₁ ↦ K) hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hs2 : (∑ γ : Fin a → I₂,
        (∏ j : Fin a, g (Pi.single (γ j) 1) (α₂ j)) *
          Pi.single (M := fun _ : Fin a → I₂ ↦ K) β₂ (1 : K) γ) =
        ∏ j : Fin a, g (Pi.single (β₂ j) 1) (α₂ j) := by
      rw [Finset.sum_eq_single β₂]
      · simp
      · intro γ _ hne; simp [Pi.single_eq_of_ne (M := fun _ : Fin a → I₂ ↦ K) hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hs1, hs2, ← hprod]; rfl
  · simp only [LinearEquiv.trans_apply, ← prodFunEquivTensor_map]
    congr 1; funext ⟨α₁, α₂⟩
    simp only [eArrLin, LinearEquiv.coe_mk, prodFunOp, permAct, LinearMap.coe_mk, AddHom.coe_mk]
    symm
    rw [Finset.sum_eq_single (α₁ ∘ σ)]
    · rw [Finset.sum_eq_single (α₂ ∘ σ)]
      · simp only [Pi.single_eq_same, one_mul]; rfl
      · intro β₂ _ hne
        rw [Pi.single_eq_of_ne (M := fun _ : Fin a → I₂ ↦ K) (Ne.symm hne) 1, mul_zero, zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro β₁ _ hne
      refine Finset.sum_eq_zero fun β₂ _ ↦ ?_
      rw [Pi.single_eq_of_ne (M := fun _ : Fin a → I₁ ↦ K) (Ne.symm hne) 1, zero_mul, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h

private lemma tensorPowOp_prodFunOp_split (a : ℕ) {I₁ I₂ : Type*}
    [Fintype I₁] [DecidableEq I₁] [Fintype I₂] [DecidableEq I₂]
    (f : Module.End K (I₁ → K)) (g : Module.End K (I₂ → K)) :
    ∃ e : ((Fin a → I₁ × I₂) → K) ≃ₗ[K] (((Fin a → I₁) → K) ⊗[K] ((Fin a → I₂) → K)),
      (∀ w, e (tensorPowOp a (prodFunOp f g) w) =
        TensorProduct.map (tensorPowOp a f) (tensorPowOp a g) (e w)) ∧
      (∀ σ : Equiv.Perm (Fin a), ∀ w, e (permAct σ w) =
        TensorProduct.map (permAct σ) (permAct σ) (e w)) := by
  obtain ⟨e, he1, he2⟩ := tensorPowOp_prodFunOp_split_forall (K := K) a (I₁ := I₁) (I₂ := I₂)
  exact ⟨e, he1 f g, he2⟩

/-- Helper 3 for `solve_prop64`: splitting `ker (rTensor W P)` and `range (rTensor W P)` for an
idempotent `P` commuting with `f` on `V`. -/
private lemma blockCount_rTensor_idempotent_ker_range {V W : Type*}
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    {P f : Module.End K V} (g : Module.End K W)
    (hP : P * P = P) (hcomm : Commute P f) (c : ℕ) :
    let Q := LinearMap.rTensor W P
    let fAll := TensorProduct.map f g
    have hQc : Commute Q fAll := by
      apply TensorProduct.ext'; intro x y
      simp only [Module.End.mul_apply, Q, fAll, LinearMap.rTensor_tmul, TensorProduct.map_tmul]
      congr 1; exact commute_apply hcomm x
    blockCount (LinearMap.restrict fAll (fun x hx ↦ by
      rw [LinearMap.mem_ker] at hx ⊢; rw [commute_apply hQc x, hx, map_zero] :
        ∀ x ∈ LinearMap.ker Q, fAll x ∈ LinearMap.ker Q)) c =
      blockCount (TensorProduct.map
        (LinearMap.restrict f (fun x hx ↦ by
          rw [LinearMap.mem_ker] at hx ⊢; rw [commute_apply hcomm x, hx, map_zero] :
            ∀ x ∈ LinearMap.ker P, f x ∈ LinearMap.ker P)) g) c ∧
    blockCount (LinearMap.restrict fAll (fun x hx ↦ by
      obtain ⟨y, rfl⟩ := hx; exact ⟨fAll y, commute_apply hQc y⟩ :
        ∀ x ∈ LinearMap.range Q, fAll x ∈ LinearMap.range Q)) c =
      blockCount (TensorProduct.map
        (LinearMap.restrict f (fun x hx ↦ by
          obtain ⟨y, rfl⟩ := hx; exact ⟨f y, commute_apply hcomm y⟩ :
            ∀ x ∈ LinearMap.range P, f x ∈ LinearMap.range P)) g) c := by
  intro Q fAll hQc
  have hQ_idem : Q * Q = Q := by
    apply TensorProduct.ext'; intro x y
    simp only [Module.End.mul_apply, Q, LinearMap.rTensor_tmul]
    rw [← Module.End.mul_apply, hP]
  constructor
  · let pKer : V →ₗ[K] LinearMap.ker P :=
      { toFun := fun v ↦ ⟨v - P v, by
          rw [LinearMap.mem_ker, map_sub]
          have := LinearMap.congr_fun hP v
          change P v - (P * P) v = 0; rw [this, sub_self]⟩
        map_add' := fun u v ↦ Subtype.ext (by simp [map_add]; abel)
        map_smul' := fun r v ↦ Subtype.ext (by simp [map_smul, smul_sub]) }
    let eK : LinearMap.ker Q ≃ₗ[K] (LinearMap.ker P ⊗[K] W) :=
      { toFun := fun z ↦ LinearMap.rTensor W pKer z.1
        invFun := fun t ↦ ⟨LinearMap.rTensor W (LinearMap.ker P).subtype t, by
          rw [LinearMap.mem_ker]
          induction t using TensorProduct.inductionOn with
          | tmul x y =>
            change Q ((LinearMap.rTensor W (LinearMap.ker P).subtype) (x ⊗ₜ[K] y)) = 0
            rw [LinearMap.rTensor_tmul, Submodule.coe_subtype]
            change P x.1 ⊗ₜ[K] y = 0
            rw [LinearMap.mem_ker.mp x.2, TensorProduct.zero_tmul]
          | add u v hu hv => simp [map_add, hu, hv]⟩
        map_add' := fun _ _ ↦ map_add _ _ _
        map_smul' := fun _ _ ↦ map_smul _ _ _
        left_inv := fun ⟨z, hz⟩ ↦ Subtype.ext (by
          have hz0 : Q z = 0 := LinearMap.mem_ker.mp hz
          have hid : ∀ t, LinearMap.rTensor W (LinearMap.ker P).subtype
              (LinearMap.rTensor W pKer t) = t - Q t := fun t ↦ by
            induction t using TensorProduct.inductionOn with
            | tmul u v =>
              simp only [LinearMap.rTensor_tmul, Submodule.coe_subtype, pKer,
                LinearMap.coe_mk, AddHom.coe_mk, Q, TensorProduct.sub_tmul]
            | add a b ha hb => simp [map_add, ha, hb]; abel
          change LinearMap.rTensor W (LinearMap.ker P).subtype (LinearMap.rTensor W pKer z) = z
          rw [hid z, hz0, sub_zero])
        right_inv := fun t ↦ by
          induction t using TensorProduct.inductionOn with
          | tmul x y =>
            simp only [LinearMap.rTensor_tmul, Submodule.coe_subtype, pKer,
              LinearMap.coe_mk, AddHom.coe_mk]
            congr 1; apply Subtype.ext
            change x.1 - P x.1 = x.1; rw [LinearMap.mem_ker.mp x.2, sub_zero]
          | add a b ha hb => simp [map_add, ha, hb] }
    have heK_all : ∀ z : V ⊗[K] W,
        LinearMap.rTensor W pKer (fAll z) =
          TensorProduct.map (LinearMap.restrict f (fun x hx ↦ by
            rw [LinearMap.mem_ker] at hx ⊢
            rw [commute_apply hcomm x, hx, map_zero])) g (LinearMap.rTensor W pKer z) := fun z ↦ by
      induction z using TensorProduct.inductionOn with
      | tmul u v =>
        simp only [fAll, TensorProduct.map_tmul, LinearMap.rTensor_tmul]
        congr 1; apply Subtype.ext
        change f u - P (f u) = f (u - P u); rw [map_sub, commute_apply hcomm u]
      | add x y hx hy => simp [map_add, hx, hy]
    exact blockCount_conj' _ _ eK (fun ⟨z, _⟩ ↦ heK_all z) c
  · let pRng : V →ₗ[K] LinearMap.range P :=
      { toFun := fun v ↦ ⟨P v, ⟨v, rfl⟩⟩
        map_add' := fun u v ↦ Subtype.ext (map_add P u v)
        map_smul' := fun r v ↦ Subtype.ext (map_smul P r v) }
    let eR : LinearMap.range Q ≃ₗ[K] (LinearMap.range P ⊗[K] W) :=
      { toFun := fun z ↦ LinearMap.rTensor W pRng z.1
        invFun := fun t ↦ ⟨LinearMap.rTensor W (LinearMap.range P).subtype t, by
          induction t using TensorProduct.inductionOn with
          | tmul x y =>
            obtain ⟨w, hw⟩ := x.2
            refine ⟨w ⊗ₜ[K] y, ?_⟩
            change P w ⊗ₜ[K] y = (LinearMap.rTensor W (LinearMap.range P).subtype) (x ⊗ₜ[K] y)
            rw [LinearMap.rTensor_tmul, Submodule.coe_subtype, hw]
          | add u v hu hv =>
            obtain ⟨u', hu'⟩ := hu; obtain ⟨v', hv'⟩ := hv
            exact ⟨u' + v', by rw [map_add, map_add, hu', hv']⟩⟩
        map_add' := fun _ _ ↦ map_add _ _ _
        map_smul' := fun _ _ ↦ map_smul _ _ _
        left_inv := fun ⟨z, hz⟩ ↦ Subtype.ext (by
          obtain ⟨w, hw⟩ := hz
          have hid : ∀ t, LinearMap.rTensor W (LinearMap.range P).subtype
              (LinearMap.rTensor W pRng t) = Q t := fun t ↦ by
            induction t using TensorProduct.inductionOn with
            | tmul u v => rfl
            | add a b ha hb => simp [map_add, ha, hb]
          change LinearMap.rTensor W (LinearMap.range P).subtype (LinearMap.rTensor W pRng z) = z
          rw [hid z, ← hw]; exact LinearMap.congr_fun hQ_idem w)
        right_inv := fun t ↦ by
          induction t using TensorProduct.inductionOn with
          | tmul x y =>
            obtain ⟨w, hw⟩ := x.2
            simp only [LinearMap.rTensor_tmul, Submodule.coe_subtype, pRng,
              LinearMap.coe_mk, AddHom.coe_mk]
            congr 1; apply Subtype.ext
            change P x.1 = x.1; rw [← hw]; exact LinearMap.congr_fun hP w
          | add a b ha hb => simp [map_add, ha, hb] }
    have heR_all : ∀ z : V ⊗[K] W,
        LinearMap.rTensor W pRng (fAll z) =
          TensorProduct.map (LinearMap.restrict f (fun x hx ↦ by
            obtain ⟨y, rfl⟩ := hx; exact ⟨f y, commute_apply hcomm y⟩)) g
            (LinearMap.rTensor W pRng z) := fun z ↦ by
      induction z using TensorProduct.inductionOn with
      | tmul u v =>
        simp only [fAll, TensorProduct.map_tmul, LinearMap.rTensor_tmul]
        congr 1; apply Subtype.ext
        change P (f u) = f (P u); exact commute_apply hcomm u
      | add x y hx hy => simp [map_add, hx, hy]
    exact blockCount_conj' _ _ eR (fun ⟨z, _⟩ ↦ heR_all z) c

/-- Helper 4 for `solve_prop64`: for commuting idempotents `Q` and `PZ` both commuting with `fAll`,
`blockCount (fAll|_{range PZ}) c ≤ blockCount (fAll|_{ker Q}) c + blockCount (fAll|_{range Q}) c`.
-/
private lemma blockCount_range_le_ker_add_range {V : Type*}
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {Q PZ fAll : Module.End K V}
    (hQ : Q * Q = Q) (hPZ : PZ * PZ = PZ)
    (hQ_f : Commute Q fAll) (hPZ_f : Commute PZ fAll) (hQ_PZ : Commute Q PZ) (c : ℕ) :
    blockCount (LinearMap.restrict fAll (fun x hx ↦ by
      obtain ⟨y, rfl⟩ := hx; exact ⟨fAll y, commute_apply hPZ_f y⟩ :
        ∀ x ∈ LinearMap.range PZ, fAll x ∈ LinearMap.range PZ)) c ≤
    blockCount (LinearMap.restrict fAll (fun x hx ↦ by
      rw [LinearMap.mem_ker] at hx ⊢; rw [commute_apply hQ_f x, hx, map_zero] :
        ∀ x ∈ LinearMap.ker Q, fAll x ∈ LinearMap.ker Q)) c +
    blockCount (LinearMap.restrict fAll (fun x hx ↦ by
      obtain ⟨y, rfl⟩ := hx; exact ⟨fAll y, commute_apply hQ_f y⟩ :
        ∀ x ∈ LinearMap.range Q, fAll x ∈ LinearMap.range Q)) c := by
  let Q_res : Module.End K (LinearMap.range PZ) :=
    LinearMap.restrict Q (fun x hx ↦ by
      obtain ⟨y, rfl⟩ := hx; exact ⟨Q y, (commute_apply hQ_PZ y).symm⟩)
  let f_res : Module.End K (LinearMap.range PZ) :=
    LinearMap.restrict fAll (fun x hx ↦ by
      obtain ⟨y, rfl⟩ := hx; exact ⟨fAll y, commute_apply hPZ_f y⟩)
  have hQ_res_idem : Q_res * Q_res = Q_res := by
    apply LinearMap.ext; intro ⟨x, hx⟩; apply Subtype.ext; exact LinearMap.congr_fun hQ x
  have hQ_res_comm : Commute Q_res f_res := by
    apply LinearMap.ext; intro ⟨x, hx⟩; apply Subtype.ext; exact commute_apply hQ_f x
  rw [blockCount_idempotent_split hQ_res_idem hQ_res_comm c, add_comm]
  have hle_ker : blockCount (LinearMap.restrict f_res (fun x hx ↦ by
      rw [LinearMap.mem_ker] at hx ⊢; rw [commute_apply hQ_res_comm x, hx, map_zero] :
        ∀ x ∈ LinearMap.ker Q_res, f_res x ∈ LinearMap.ker Q_res)) c ≤
      blockCount (LinearMap.restrict fAll (fun x hx ↦ by
        rw [LinearMap.mem_ker] at hx ⊢; rw [commute_apply hQ_f x, hx, map_zero] :
          ∀ x ∈ LinearMap.ker Q, fAll x ∈ LinearMap.ker Q)) c := by
    let ιK : LinearMap.ker Q_res →ₗ[K] LinearMap.ker Q :=
      { toFun := fun x ↦ ⟨x.1.1, LinearMap.mem_ker.mpr
          (congrArg Subtype.val (LinearMap.mem_ker.mp x.2))⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    let πK : LinearMap.ker Q →ₗ[K] LinearMap.ker Q_res :=
      { toFun := fun x ↦ ⟨⟨PZ x.1, ⟨x.1, rfl⟩⟩, by
          rw [LinearMap.mem_ker]; apply Subtype.ext
          change Q (PZ x.1) = 0
          rw [commute_apply hQ_PZ x.1, LinearMap.mem_ker.mp x.2, map_zero]⟩
        map_add' := fun _ _ ↦ Subtype.ext (Subtype.ext (map_add PZ _ _))
        map_smul' := fun _ _ ↦ Subtype.ext (Subtype.ext (map_smul PZ _ _)) }
    exact blockCount_le_of_retract ιK πK
      (fun x ↦ Subtype.ext (Subtype.ext (by
        obtain ⟨w, hw⟩ := x.1.2; change PZ x.1.1 = x.1.1
        rw [← hw]; exact LinearMap.congr_fun hPZ w)))
      (fun _ ↦ rfl)
      (fun x ↦ Subtype.ext (Subtype.ext (by
        change PZ (fAll x.1) = fAll (PZ x.1); exact commute_apply hPZ_f x.1))) c
  have hle_rng : blockCount (LinearMap.restrict f_res (fun x hx ↦ by
      obtain ⟨y, rfl⟩ := hx; exact ⟨f_res y, commute_apply hQ_res_comm y⟩ :
        ∀ x ∈ LinearMap.range Q_res, f_res x ∈ LinearMap.range Q_res)) c ≤
      blockCount (LinearMap.restrict fAll (fun x hx ↦ by
        obtain ⟨y, rfl⟩ := hx; exact ⟨fAll y, commute_apply hQ_f y⟩ :
          ∀ x ∈ LinearMap.range Q, fAll x ∈ LinearMap.range Q)) c := by
    let ιR : LinearMap.range Q_res →ₗ[K] LinearMap.range Q :=
      { toFun := fun x ↦ ⟨x.1.1, by obtain ⟨y, hy⟩ := x.2; exact ⟨y.1, congrArg Subtype.val hy⟩⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    let πR : LinearMap.range Q →ₗ[K] LinearMap.range Q_res :=
      { toFun := fun x ↦ ⟨⟨PZ x.1, ⟨x.1, rfl⟩⟩, by
          obtain ⟨y, hy⟩ := x.2
          exact ⟨⟨PZ y, ⟨y, rfl⟩⟩, Subtype.ext (by
            change Q (PZ y) = PZ x.1; rw [commute_apply hQ_PZ y, hy])⟩⟩
        map_add' := fun _ _ ↦ Subtype.ext (Subtype.ext (map_add PZ _ _))
        map_smul' := fun _ _ ↦ Subtype.ext (Subtype.ext (map_smul PZ _ _)) }
    exact blockCount_le_of_retract ιR πR
      (fun x ↦ Subtype.ext (Subtype.ext (by
        obtain ⟨w, hw⟩ := x.1.2; change PZ x.1.1 = x.1.1
        rw [← hw]; exact LinearMap.congr_fun hPZ w)))
      (fun _ ↦ rfl)
      (fun x ↦ Subtype.ext (Subtype.ext (by
        change PZ (fAll x.1) = fAll (PZ x.1); exact commute_apply hPZ_f x.1))) c
  omega

/-- Helper 5 for `solve_prop64`: equivariant conjugation of `f|_{range P}` along an isomorphism
`e : V ≃ₗ[K] W` intertwining `(P, f)` with `(Q, g)`. -/
private lemma blockCount_restrict_range_conj {V W : Type*}
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    (e : V ≃ₗ[K] W) {P f : Module.End K V} {Q g : Module.End K W}
    (hPf : Commute P f) (hQg : Commute Q g)
    (heP : ∀ x, e (P x) = Q (e x)) (hef : ∀ x, e (f x) = g (e x)) (c : ℕ) :
    blockCount (LinearMap.restrict f (fun x hx ↦ by
      obtain ⟨y, rfl⟩ := hx; exact ⟨f y, commute_apply hPf y⟩ :
        ∀ x ∈ LinearMap.range P, f x ∈ LinearMap.range P)) c =
    blockCount (LinearMap.restrict g (fun x hx ↦ by
      obtain ⟨y, rfl⟩ := hx; exact ⟨g y, commute_apply hQg y⟩ :
        ∀ x ∈ LinearMap.range Q, g x ∈ LinearMap.range Q)) c := by
  let eRng : LinearMap.range P ≃ₗ[K] LinearMap.range Q :=
    { toFun := fun x ↦ ⟨e x.1, by obtain ⟨w, hw⟩ := x.2; exact ⟨e w, by rw [← heP, hw]⟩⟩
      invFun := fun x ↦ ⟨e.symm x.1, by
        obtain ⟨w, hw⟩ := x.2
        exact ⟨e.symm w, e.injective (by rw [heP, e.apply_symm_apply, e.apply_symm_apply, hw])⟩⟩
      map_add' := fun _ _ ↦ Subtype.ext (map_add e _ _)
      map_smul' := fun _ _ ↦ Subtype.ext (map_smul e _ _)
      left_inv := fun ⟨y, _⟩ ↦ Subtype.ext (e.symm_apply_apply y)
      right_inv := fun ⟨y, _⟩ ↦ Subtype.ext (e.apply_symm_apply y) }
  exact blockCount_conj' _ _ eRng (fun ⟨y, _⟩ ↦ Subtype.ext (hef y)) c

/-- **Unconditional `solve.md` Proposition 6.4 (parity below degree `p`, both even and odd `d`)**
(`results/half-spin-oddp-solve.md` §6 Prop. 6.4, `f21407e`):
for every odd prime `p`, field `K` of characteristic `p`, `d ≥ 1`, and `0 ≤ a < p`,
`HasParity p (extMap a (jordanBlock K d)) ((a * (d - 1) + 1 : ℕ) : ZMod 2)`. -/
theorem solve_prop64 (p : ℕ) [Fact p.Prime] [CharP K p] (hp_odd : Odd p)
    {d a : ℕ} (hd : 1 ≤ d) (ha : a < p) :
    HasParity p (extMap a (jordanBlock K d)) ((a * (d - 1) + 1 : ℕ) : ZMod 2) := by
  have hp : p.Prime := Fact.out
  have hp3 : 3 ≤ p := by rcases hp_odd with ⟨t, ht⟩; have := hp.two_le; omega
  have hp2 : p ≠ 2 := by omega
  have hfac_ne : (Nat.factorial a : K) ≠ 0 := factorial_cast_ne_zero p ha
  by_cases ha0 : a = 0
  · subst ha0
    intro c _ hne
    rw [blockCount_extMap_zero] at hne
    have hc1 : c = 1 := by by_contra h; simp [h] at hne
    rw [hc1]; simp
  · by_cases hpdvd : p ∣ d
    · obtain ⟨e, rfl⟩ := hpdvd
      have he : 1 ≤ e := by nlinarith
      have hndvd : ¬ p ∣ a := fun h ↦ by have := Nat.le_of_dvd (by omega) h; omega
      exact hasParity_of_inIp (extMap_jordanBlock_mul_prime_inIp p he hndvd) _
    · rcases Nat.even_or_odd d with hd_even | hd_odd
      · have hpar_target : ((a * (d - 1) + 1 : ℕ) : ZMod 2) = ((a + 1 : ℕ) : ZMod 2) := by
          obtain ⟨t, ht⟩ := hd_even
          have h1 : d - 1 = 2 * (t - 1) + 1 := by omega
          rw [h1, Nat.cast_add, Nat.cast_mul, Nat.cast_add, Nat.cast_mul,
            show ((2 : ℕ) : ZMod 2) = 0 from rfl]
          push_cast; ring
        rw [hpar_target]
        let J := jordanBlock K (p - 1)
        let IY := Fin (p - 1) × Fin d
        let Y : Module.End K (IY → K) := prodFunOp J (jordanBlock K d)
        let IZ := Fin (p - 1) × IY
        let Z : Module.End K (IZ → K) := prodFunOp J Y
        refine hasParity_of_le_nonDvd (fun c _ ↦ solve_prop64_retract_Z p c) ?_
        obtain ⟨eZ, heZ⟩ := extMap_equiv_range_altProj (K := K) (I := IZ) hfac_ne Z
        apply hasParity_of_sameModIp (fun c _ ↦ (blockCount_conj' _ _ eZ heZ c).symm)
        obtain ⟨eSplit, heSplit_Z, heSplit_perm⟩ := tensorPowOp_prodFunOp_split a J Y
        let PJ := altProj (K := K) (I := Fin (p - 1)) a
        let Q := LinearMap.rTensor ((Fin a → IY) → K) PJ
        let fAll := TensorProduct.map (tensorPowOp a J) (tensorPowOp a Y)
        let PZ_ten : Module.End K (((Fin a → Fin (p - 1)) → K) ⊗[K] ((Fin a → IY) → K)) :=
          (Nat.factorial a : K)⁻¹ • ∑ σ : Equiv.Perm (Fin a),
            (Equiv.Perm.sign σ : K) • TensorProduct.map (permAct σ) (permAct σ)
        have heSplit_alt : ∀ w, eSplit (altProj a w) = PZ_ten (eSplit w) := fun w ↦ by
          simp only [altProj, PZ_ten, map_smul, map_sum, LinearMap.smul_apply, LinearMap.coe_sum,
            Finset.sum_apply, heSplit_perm]
        have hQ_idem : Q * Q = Q := by
          apply TensorProduct.ext'; intro x y
          simp only [Module.End.mul_apply, Q, LinearMap.rTensor_tmul]
          rw [← Module.End.mul_apply, altProj_idem hfac_ne]
        have hPZ_idem : PZ_ten * PZ_ten = PZ_ten := by
          apply LinearMap.ext; intro t
          have h1 := LinearMap.congr_fun (altProj_idem (I := IZ) hfac_ne) (eSplit.symm t)
          have h2 := congrArg eSplit h1
          simp only [Module.End.mul_apply, heSplit_alt, eSplit.apply_symm_apply] at h2
          exact h2
        have hQ_f : Commute Q fAll := by
          apply TensorProduct.ext'; intro x y
          simp only [Module.End.mul_apply, Q, fAll, LinearMap.rTensor_tmul, TensorProduct.map_tmul]
          congr 1; exact commute_apply (altProj_comm_tensorPowOp a J) x
        have hPZ_f : Commute PZ_ten fAll := by
          apply LinearMap.ext; intro t
          have h1 := commute_apply (altProj_comm_tensorPowOp a Z) (eSplit.symm t)
          have h2 := congrArg eSplit h1
          change eSplit (altProj a (tensorPowOp a (prodFunOp J Y) (eSplit.symm t))) =
            eSplit (tensorPowOp a (prodFunOp J Y) (altProj a (eSplit.symm t))) at h2
          rw [heSplit_alt, heSplit_Z, heSplit_Z, heSplit_alt, eSplit.apply_symm_apply] at h2
          exact h2
        have hQ_PZ : Commute Q PZ_ten := by
          apply TensorProduct.ext'; intro x y
          simp only [Module.End.mul_apply, Q, PZ_ten, LinearMap.smul_apply, LinearMap.coe_sum,
            Finset.sum_apply, TensorProduct.map_tmul, map_smul, map_sum, LinearMap.rTensor_tmul]
          congr 1; refine Finset.sum_congr rfl fun σ _ ↦ ?_
          congr 1; congr 1
          have h1 := LinearMap.congr_fun (permAct_comp_altProj (K := K) (I := Fin (p - 1)) σ) x
          have h2 : PJ (permAct σ x) = (Equiv.Perm.sign σ : K) • PJ x := by
            have h3 : altProj (K := K) (I := Fin (p - 1)) a * permAct σ =
                (Equiv.Perm.sign σ : K) • altProj a := by
              apply LinearMap.ext; intro u; funext α
              simp only [Module.End.mul_apply, altProj, LinearMap.smul_apply, LinearMap.coe_sum,
                Finset.sum_apply, permAct, LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply,
                smul_eq_mul, Finset.mul_sum]
              rw [← Equiv.sum_comp (Equiv.mulRight σ⁻¹)]
              refine Finset.sum_congr rfl fun τ _ ↦ ?_
              have hcomp : (α ∘ (Equiv.mulRight σ⁻¹ τ)) ∘ σ = α ∘ τ := by funext j; simp
              have hsgn : (Equiv.Perm.sign (Equiv.mulRight σ⁻¹ τ) : K) =
                  (Equiv.Perm.sign σ : K) * (Equiv.Perm.sign τ : K) := by
                change (Equiv.Perm.sign (τ * σ⁻¹) : K) = _
                rw [map_mul, map_inv, Int.units_inv_eq_self, Units.val_mul, Int.cast_mul]; ring
              rw [hcomp, hsgn]; ring
            exact LinearMap.congr_fun h3 x
          rw [h2]; exact h1.symm
        apply hasParity_of_sameModIp (fun c _ ↦
          (blockCount_restrict_range_conj eSplit (altProj_comm_tensorPowOp a Z) hPZ_f
            heSplit_alt heSplit_Z c).symm)
        intro c hc hne
        have hbound := blockCount_range_le_ker_add_range hQ_idem hPZ_idem hQ_f hPZ_f hQ_PZ c
        obtain ⟨hkerQ_eq, hrngQ_eq⟩ := blockCount_rTensor_idempotent_ker_range (tensorPowOp a Y)
          (altProj_idem (I := Fin (p - 1)) hfac_ne) (altProj_comm_tensorPowOp a J) c
        have hker_inIp : InIp p (LinearMap.restrict (tensorPowOp a J)
            (fun x hx ↦ by
              rw [LinearMap.mem_ker] at hx ⊢
              rw [commute_apply (altProj_comm_tensorPowOp a J) x, hx, map_zero] :
                ∀ x ∈ LinearMap.ker PJ, tensorPowOp a J x ∈ LinearMap.ker PJ)) := by
          intro t ht
          have hsp := blockCount_idempotent_split (altProj_idem (I := Fin (p - 1)) hfac_ne)
            (altProj_comm_tensorPowOp a J) t
          obtain ⟨eJ, heJ⟩ := extMap_equiv_range_altProj (K := K) (I := Fin (p - 1)) hfac_ne J
          rw [← blockCount_conj' _ _ eJ heJ t,
            blockCount_tensorPowOp_jordanBlock_sub_one p a t ht,
            blockCount_extMap_jordanBlock_sub_one_lt_prime p ha t ht] at hsp
          omega
        have hY_unip : IsUnipotent Y :=
          prodFunOp_isUnipotent (isUnipotent_jordanBlock K (p - 1)) (isUnipotent_jordanBlock K d)
        have hker_zero : blockCount (LinearMap.restrict fAll (fun x hx ↦ by
            rw [LinearMap.mem_ker] at hx ⊢; rw [commute_apply hQ_f x, hx, map_zero] :
              ∀ x ∈ LinearMap.ker Q, fAll x ∈ LinearMap.ker Q)) c = 0 := by
          rw [hkerQ_eq]
          exact inIp_tensor_left p
            (isUnipotent_restrict (isUnipotent_tensorPowOp a (isUnipotent_jordanBlock K (p - 1))) _)
            (isUnipotent_tensorPowOp a hY_unip) hker_inIp c hc
        have hrng_ne : blockCount (TensorProduct.map
            (LinearMap.restrict (tensorPowOp a J) (fun x hx ↦ by
              obtain ⟨y, rfl⟩ := hx
              exact ⟨tensorPowOp a J y, commute_apply (altProj_comm_tensorPowOp a J) y⟩ :
                ∀ x ∈ LinearMap.range PJ, tensorPowOp a J x ∈ LinearMap.range PJ))
            (tensorPowOp a Y)) c ≠ 0 := by
          rw [hker_zero, zero_add, hrngQ_eq] at hbound; omega
        obtain ⟨eJ, heJ⟩ := extMap_equiv_range_altProj (K := K) (I := Fin (p - 1)) hfac_ne J
        have hpar_rngJ : HasParity p
            (LinearMap.restrict (tensorPowOp a J) (fun x hx ↦ by
              obtain ⟨y, rfl⟩ := hx
              exact ⟨tensorPowOp a J y, commute_apply (altProj_comm_tensorPowOp a J) y⟩ :
                ∀ x ∈ LinearMap.range PJ, tensorPowOp a J x ∈ LinearMap.range PJ))
            ((a + 1 : ℕ) : ZMod 2) := by
          intro t ht htn
          rw [← blockCount_conj' _ _ eJ heJ t,
            blockCount_extMap_jordanBlock_sub_one_lt_prime p ha t ht] at htn
          by_cases hea : Even a
          · simp only [hea, ↓reduceIte] at htn
            have ht1 : t = 1 := by by_contra h; simp [h] at htn
            obtain ⟨r, hr⟩ := hea
            rw [ht1, hr, show r + r + 1 = 2 * r + 1 by omega, Nat.cast_add, Nat.cast_mul,
              show ((2 : ℕ) : ZMod 2) = 0 from rfl, zero_mul, zero_add]
          · simp only [hea, ↓reduceIte] at htn
            have htpm1 : t = p - 1 := by by_contra h; simp [h] at htn
            obtain ⟨r, hr⟩ := Nat.not_even_iff_odd.mp hea
            obtain ⟨s, hs⟩ := hp_odd
            rw [htpm1, hr, hs, show 2 * s + 1 - 1 = 2 * s by omega,
              show 2 * r + 1 + 1 = 2 * (r + 1) by omega, Nat.cast_mul, Nat.cast_mul,
              show ((2 : ℕ) : ZMod 2) = 0 from rfl, zero_mul, zero_mul]
        have hY_par : HasParity p Y 1 := by
          have hJ_par : HasParity p J 0 := by
            have h1 := hasParity_jordanBlock (K := K) p (by omega : 1 ≤ p - 1)
            obtain ⟨s, hs⟩ := hp_odd
            have h0 : ((p - 1 : ℕ) : ZMod 2) = 0 := by
              rw [hs, show 2 * s + 1 - 1 = 2 * s by omega, Nat.cast_mul,
                show ((2 : ℕ) : ZMod 2) = 0 from rfl, zero_mul]
            rwa [h0] at h1
          have hd_par : HasParity p (jordanBlock K d) 0 := by
            have h1 := hasParity_jordanBlock (K := K) p hd
            obtain ⟨s, hs⟩ := hd_even
            have h0 : (d : ZMod 2) = 0 := by
              rw [hs, show s + s = 2 * s by omega, Nat.cast_mul,
                show ((2 : ℕ) : ZMod 2) = 0 from rfl, zero_mul]
            rwa [h0] at h1
          have hten := hasParity_tensor_unconditional p hp2
            (isUnipotent_jordanBlock K (p - 1)) (isUnipotent_jordanBlock K d) hJ_par hd_par
          have h01 : (0 : ZMod 2) + 0 + 1 = 1 := rfl
          rw [h01] at hten
          exact hasParity_of_sameModIp (fun t _ ↦
            (blockCount_conj' _ _ (prodFunEquivTensor K (Fin (p - 1)) (Fin d))
              (prodFunEquivTensor_map J (jordanBlock K d)) t).symm) hten
        have hYa_par : HasParity p (tensorPowOp a Y) 1 :=
          hasParity_tensorPowOp_one p hp_odd a hY_unip hY_par
        have hten_final := hasParity_tensor_unconditional p hp2
          (isUnipotent_restrict (isUnipotent_tensorPowOp a (isUnipotent_jordanBlock K (p - 1))) _)
          (isUnipotent_tensorPowOp a hY_unip) hpar_rngJ hYa_par
        have hpar_simp : ((a + 1 : ℕ) : ZMod 2) + 1 + 1 = ((a + 1 : ℕ) : ZMod 2) := by
          ring_nf; rw [show (2 : ZMod 2) = 0 from rfl]; ring
        rw [hpar_simp] at hten_final
        exact hten_final c hc hrng_ne
      · have hpar_target : ((a * (d - 1) + 1 : ℕ) : ZMod 2) = 1 := by
          obtain ⟨t, ht⟩ := hd_odd
          rw [ht, show 2 * t + 1 - 1 = 2 * t by omega, Nat.cast_add, Nat.cast_mul, Nat.cast_mul,
            show ((2 : ℕ) : ZMod 2) = 0 from rfl]
          push_cast; ring
        rw [hpar_target]
        have hd_par : HasParity p (jordanBlock K d) 1 := by
          have h1 := hasParity_jordanBlock (K := K) p hd
          obtain ⟨t, ht⟩ := hd_odd
          have h0 : (d : ZMod 2) = 1 := by
            rw [ht, Nat.cast_add, Nat.cast_mul, show ((2 : ℕ) : ZMod 2) = 0 from rfl,
              zero_mul, zero_add, Nat.cast_one]
          rwa [h0] at h1
        have hpow_par := hasParity_tensorPowOp_one p hp_odd a (isUnipotent_jordanBlock K d) hd_par
        obtain ⟨eD, heD⟩ := extMap_equiv_range_altProj (K := K) (I := Fin d) hfac_ne
          (jordanBlock K d)
        refine hasParity_of_le_nonDvd (fun c _ ↦ ?_) hpow_par
        rw [blockCount_conj' _ _ eD heD c,
          blockCount_idempotent_split (altProj_idem (I := Fin d) hfac_ne)
            (altProj_comm_tensorPowOp a (jordanBlock K d)) c]
        omega

/-- **Unconditional `solve.md` Corollary 6.5 (duality, parity for `d - a < p`, even & odd `d`)**
(`results/half-spin-oddp-solve.md` §6 Cor. 6.5, `f21407e`):
for every odd prime `p`, field `K` of characteristic `p`, `1 ≤ d`, `a ≤ d`, and `d - a < p`,
`HasParity p (extMap a (jordanBlock K d)) ((a * (d - 1) + 1 : ℕ) : ZMod 2)`. -/
theorem solve_cor65 (p : ℕ) [Fact p.Prime] [CharP K p] (hp_odd : Odd p)
    {d a : ℕ} (hd : 1 ≤ d) (had : a ≤ d) (hcompl : d - a < p) :
    HasParity p (extMap a (jordanBlock K d)) ((a * (d - 1) + 1 : ℕ) : ZMod 2) := by
  have h1 := solve_prop64 (K := K) p hp_odd hd hcompl
  have hsame : SameModIp p (extMap (d - a) (jordanBlock K d)) (extMap a (jordanBlock K d)) :=
    fun c _ ↦ (blockCount_extMap_compl (isUnipotent_jordanBlock K d)
      (by rw [finrank_fin_fun]; exact Nat.add_sub_of_le had) c).symm
  have hpar_eq : (((d - a) * (d - 1) + 1 : ℕ) : ZMod 2) = ((a * (d - 1) + 1 : ℕ) : ZMod 2) := by
    rcases Nat.even_or_odd d with ⟨t, ht⟩ | ⟨t, ht⟩
    · have h2 : (d - a : ℕ) % 2 = a % 2 := by omega
      have hcast : ∀ n : ℕ, (n : ZMod 2) = ((n % 2 : ℕ) : ZMod 2) := fun n ↦ by
        conv_lhs => rw [← Nat.div_add_mod n 2]
        push_cast
        have : (2 : ZMod 2) = 0 := rfl; rw [this, zero_mul, zero_add]
      rw [Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_mul,
        hcast (d - a), hcast a, h2]
    · rw [ht, show 2 * t + 1 - 1 = 2 * t by omega]
      push_cast
      rw [show (2 : ZMod 2) = 0 from rfl]; ring
  rw [← hpar_eq]
  exact hasParity_of_sameModIp hsame h1

/-- **Unconditional Theorem 3 (`oddp-parity-note.md` §§3, 6, `a392de0`)**:
for every odd prime `p`, field `K` of characteristic `p`, `k ≥ 0`, and `1 ≤ e < p` (even or odd),
`P(p^k * e)` holds in EVERY degree `r`. -/
theorem theorem3_prime_pow_mul (p : ℕ) [Fact p.Prime] [CharP K p] (hp_odd : Odd p)
    {e : ℕ} (he1 : 1 ≤ e) (hep : e < p) (k : ℕ) (r : ℕ) :
    HasParity p (extMap r (jordanBlock K (p ^ k * e)))
      ((r * (p ^ k * e - 1) + 1 : ℕ) : ZMod 2) := by
  refine theorem6_mul_prime_pow p hp_odd he1 k (fun b ↦ ?_) r
  by_cases hbe : b ≤ e
  · exact solve_prop64 p hp_odd he1 (by omega)
  · exact hasParity_of_inIp (fun c _ ↦
      blockCount_extMap_of_finrank_lt (jordanBlock K e) (by rw [finrank_fin_fun]; omega) c) _

/-- Helper: canonical equivariant isomorphism `⋀[K]^1 M ≃ₗ[K] M`. -/
private noncomputable def extOneEquiv (M : Type*) [AddCommGroup M] [Module K M] :
    (⋀[K]^1 M) ≃ₗ[K] M := by
  let alt : AlternatingMap K M M (Fin 1) :=
    { toFun := fun v ↦ v 0
      map_update_add' := fun v i x y ↦ by fin_cases i; simp
      map_update_smul' := fun v i c x ↦ by fin_cases i; simp
      map_eq_zero_of_eq' := fun v i j _ hij ↦ absurd (Subsingleton.elim i j) hij }
  let toF : (⋀[K]^1 M) →ₗ[K] M := exteriorPower.alternatingMapLinearEquiv alt
  let invF : M →ₗ[K] (⋀[K]^1 M) :=
    { toFun := fun x ↦ exteriorPower.ιMulti K 1 (fun _ ↦ x)
      map_add' := fun x y ↦ by
        have h := (exteriorPower.ιMulti K 1 (M := M)).map_update_add (fun _ ↦ x) 0 x y
        have hu1 : Function.update (fun _ : Fin 1 ↦ x) 0 (x + y) = fun _ ↦ x + y := by
          funext i; fin_cases i; simp
        have hu2 : Function.update (fun _ : Fin 1 ↦ x) 0 x = fun _ ↦ x := by
          funext i; fin_cases i; simp
        have hu3 : Function.update (fun _ : Fin 1 ↦ x) 0 y = fun _ ↦ y := by
          funext i; fin_cases i; simp
        rw [hu1, hu2, hu3] at h; exact h
      map_smul' := fun c x ↦ by
        have h := (exteriorPower.ιMulti K 1 (M := M)).map_update_smul (fun _ ↦ x) 0 c x
        have hu1 : Function.update (fun _ : Fin 1 ↦ x) 0 (c • x) = fun _ ↦ c • x := by
          funext i; fin_cases i; simp
        have hu2 : Function.update (fun _ : Fin 1 ↦ x) 0 x = fun _ ↦ x := by
          funext i; fin_cases i; simp
        rw [hu1, hu2] at h; exact h }
  refine LinearEquiv.ofLinearMap toF invF ?_ ?_
  · apply LinearMap.ext; intro x
    change toF (exteriorPower.ιMulti K 1 (fun _ ↦ x)) = x
    dsimp only [toF]
    rw [exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]; rfl
  · apply exteriorPower.linearMap_ext; apply AlternatingMap.ext; intro v
    simp only [LinearMap.compAlternatingMap_apply, LinearMap.comp_apply, LinearMap.id_apply]
    dsimp only [toF, invF, LinearMap.coe_mk, AddHom.coe_mk]
    rw [exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
    congr 1; funext i; fin_cases i; rfl

private lemma extMapBasisOp_one_conj {n : ℕ} (h : Module.End K (Fin n → K)) :
    ∃ e : (Set.powersetCard (Fin n) 1 → K) ≃ₗ[K] (Fin n → K),
      ∀ x, e (extMapBasisOp 1 h x) = h (e x) := by
  let B := (Pi.basisFun K (Fin n)).exteriorPower 1
  let e : (Set.powersetCard (Fin n) 1 → K) ≃ₗ[K] (Fin n → K) :=
    B.equivFun.symm.trans (extOneEquiv (Fin n → K))
  refine ⟨e, fun x ↦ ?_⟩
  simp only [e, B, extMapBasisOp, LinearEquiv.trans_apply, LinearMap.comp_apply,
    LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
  generalize B.equivFun.symm x = z
  have hlin : (extOneEquiv (Fin n → K)).toLinearMap.comp (extMap 1 h) =
      h.comp (extOneEquiv (Fin n → K)).toLinearMap := by
    apply exteriorPower.linearMap_ext; apply AlternatingMap.ext; intro v
    simp only [LinearMap.compAlternatingMap_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
      extMap, exteriorPower.map_apply_ιMulti, extOneEquiv, LinearEquiv.coe_ofLinearMap,
      exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
    rfl
  exact LinearMap.congr_fun hlin z

/-- **`adams-extend.md` Proposition E7(3)** (`results/half-spin-oddp-adams-extend.md` §3,
`3bb4c16`): for every odd prime `p` and `k ≥ 0`, `P(p^k)` holds unconditionally in every degree
`r`. -/
theorem adams_extend_propE7_3 (p : ℕ) [Fact p.Prime] [CharP K p] (hp_odd : Odd p)
    (k r : ℕ) :
    HasParity p (extMap r (jordanBlock K (p ^ k)))
      ((r * (p ^ k - 1) + 1 : ℕ) : ZMod 2) := by
  have hp : p.Prime := Fact.out
  have h1 := theorem3_prime_pow_mul (K := K) p hp_odd le_rfl hp.one_lt k r
  have hcast : ∀ n : ℕ, n = p ^ k * 1 →
      HasParity p (extMap r (jordanBlock K n)) ((r * (n - 1) + 1 : ℕ) : ZMod 2) := by
    rintro _ rfl; exact h1
  exact hcast (p ^ k) (mul_one (p ^ k)).symm

/-- **`adams-extend-r2.md` §3 Remark 2** (`results/half-spin-oddp-adams-extend-r2.md`, `3bb4c16`):
(1) `Ten(J_e)` has parity `e mod 2` for every `1 ≤ e < p`;
(2) `Λ^p(J_{2p}) ≡ J_{p² - p + 2} (mod I_p)`. -/
theorem adams_extend_r2_rem2 (p : ℕ) [Fact p.Prime] [CharP K p] (hp_odd : Odd p) :
    (∀ e, 1 ≤ e → e < p → HasParity p (tenOp K p (jordanBlock K e)) (e : ZMod 2)) ∧
    SameModIp p (extMap p (jordanBlock K (2 * p))) (jordanBlock K (p ^ 2 - p + 2)) := by
  refine ⟨fun e he1 _ ↦ theorem6_conjectureC_jordanBlock p hp_odd e he1, ?_⟩
  have h1 := extMap_jordanBlock_mul_prime_sameModIp (K := K) p hp_odd (e := 2) (by omega) 1
  rw [mul_one, mul_comm p 2] at h1
  obtain ⟨heqv, heqv_map⟩ := extMapBasisOp_one_conj (K := K) (jordanBlock K 2)
  intro c hc
  rw [h1 c hc, blockCount_tenOp_conj p heqv heqv_map c]
  exact tenOp_jordanBlock_two_sameModIp p hp_odd c hc

/-- **Unconditional Proposition 4 (`oddp-parity-note.md` §§3, 6, `a392de0`)**:
(1) `P(d)` holds for all even `d ≥ 2` iff (i) `P(d)` holds for all even `d` with `p ∤ d` AND
    (ii) `Ten(J_{p^i + 1})` has only even non-`p`-divisible blocks for all `i ≥ 1`;
(2) for each `i ≥ 1`, condition (ii) at `i` is equivalent to `HasParity p (Λ^p(J_{p(p^i+1)})) 0`;
(3) since condition (ii) holds unconditionally by Theorem T, `P(d)` for all even `d ≥ 2` is
    equivalent to `P(d)` for all even `d` with `p ∤ d`. -/
theorem proposition4_reduction (p : ℕ) [Fact p.Prime] [CharP K p] (hp_odd : Odd p) :
    ((∀ d, Even d → 2 ≤ d → ∀ r, HasParity p (extMap r (jordanBlock K d)) ((r + 1 : ℕ) : ZMod 2)) ↔
      ((∀ d, Even d → ¬ p ∣ d → ∀ r,
          HasParity p (extMap r (jordanBlock K d)) ((r + 1 : ℕ) : ZMod 2)) ∧
        (∀ i, 1 ≤ i → HasParity p (tenOp K p (jordanBlock K (p ^ i + 1))) 0))) ∧
    (∀ i, 1 ≤ i →
      (HasParity p (tenOp K p (jordanBlock K (p ^ i + 1))) 0 ↔
        HasParity p (extMap p (jordanBlock K (p * (p ^ i + 1)))) 0)) ∧
    ((∀ d, Even d → 2 ≤ d → ∀ r, HasParity p (extMap r (jordanBlock K d)) ((r + 1 : ℕ) : ZMod 2)) ↔
      (∀ d, Even d → ¬ p ∣ d → ∀ r,
        HasParity p (extMap r (jordanBlock K d)) ((r + 1 : ℕ) : ZMod 2))) := by
  have hp : p.Prime := Fact.out
  have hcond2 : ∀ i, 1 ≤ i → HasParity p (tenOp K p (jordanBlock K (p ^ i + 1))) 0 := fun i hi ↦ by
    have hq_odd : Odd (p ^ i) := odd_pow_nat hp_odd i
    have hpar0 : ((p ^ i + 1 : ℕ) : ZMod 2) = 0 := by
      obtain ⟨t, ht⟩ := hq_odd
      rw [ht, show 2 * t + 1 + 1 = 2 * (t + 1) by omega, Nat.cast_mul,
        show ((2 : ℕ) : ZMod 2) = 0 from rfl, zero_mul]
    rw [← hpar0]
    exact theorem6_conjectureC_jordanBlock p hp_odd (p ^ i + 1) (by omega)
  have hequiv_lp : ∀ i, 1 ≤ i →
      (HasParity p (tenOp K p (jordanBlock K (p ^ i + 1))) 0 ↔
        HasParity p (extMap p (jordanBlock K (p * (p ^ i + 1)))) 0) := fun i hi ↦ by
    have h1 := extMap_jordanBlock_mul_prime_sameModIp (K := K) p hp_odd (e := p ^ i + 1)
      (by omega) 1
    rw [mul_one] at h1
    obtain ⟨heqv, heqv_map⟩ := extMapBasisOp_one_conj (K := K) (jordanBlock K (p ^ i + 1))
    have hsame : SameModIp p (extMap p (jordanBlock K (p * (p ^ i + 1))))
        (tenOp K p (jordanBlock K (p ^ i + 1))) := fun c hc ↦ by
      rw [h1 c hc, blockCount_tenOp_conj p heqv heqv_map c]
    exact ⟨hasParity_of_sameModIp (fun c hc ↦ (hsame c hc).symm), hasParity_of_sameModIp hsame⟩
  have hmain : (∀ d, Even d → 2 ≤ d → ∀ r,
        HasParity p (extMap r (jordanBlock K d)) ((r + 1 : ℕ) : ZMod 2)) ↔
      (∀ d, Even d → ¬ p ∣ d → ∀ r,
        HasParity p (extMap r (jordanBlock K d)) ((r + 1 : ℕ) : ZMod 2)) := by
    constructor
    · intro hall d hde hndvd r
      have hd2 : 2 ≤ d := by
        rcases hde with ⟨t, ht⟩
        by_contra hlt
        have hd0 : d = 0 := by omega
        exact hndvd (hd0 ▸ dvd_zero p)
      exact hall d hde hd2 r
    · intro hprime d
      induction d using Nat.strong_induction_on with
      | h d ih =>
        intro hde hd2 r
        by_cases hpd : p ∣ d
        · obtain ⟨e, rfl⟩ := hpd
          have he_even : Even e := by
            rcases Nat.even_or_odd e with he | ho
            · exact he
            · exact absurd (hp_odd.mul ho) (Nat.not_odd_iff_even.mpr hde)
          have he2 : 2 ≤ e := by
            rcases he_even with ⟨t, ht⟩
            have he0 : e ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at hd2; omega
            omega
          have he_lt : e < p * e := by have := hp.two_le; nlinarith
          have hP_e : ∀ b, HasParity p (extMap b (jordanBlock K e))
              ((b * (e - 1) + 1 : ℕ) : ZMod 2) := fun b ↦ by
            have h1 := ih e he_lt he_even he2 b
            have hpar : ((b * (e - 1) + 1 : ℕ) : ZMod 2) = ((b + 1 : ℕ) : ZMod 2) := by
              obtain ⟨t, ht⟩ := he_even
              rw [show e - 1 = 2 * (t - 1) + 1 by omega, Nat.cast_add, Nat.cast_mul, Nat.cast_add,
                Nat.cast_mul, show ((2 : ℕ) : ZMod 2) = 0 from rfl]
              push_cast; ring
            rwa [hpar]
          have hres := solve_prop74 p hp_odd (by omega : 1 ≤ e) hP_e r
          have hpar2 : ((r * (p * e - 1) + 1 : ℕ) : ZMod 2) = ((r + 1 : ℕ) : ZMod 2) := by
            obtain ⟨t, ht⟩ := hde
            rw [show p * e - 1 = 2 * (t - 1) + 1 by omega, Nat.cast_add, Nat.cast_mul, Nat.cast_add,
              Nat.cast_mul, show ((2 : ℕ) : ZMod 2) = 0 from rfl]
            push_cast; ring
          rwa [hpar2] at hres
        · exact hprime d hde hpd r
  exact ⟨⟨fun hall ↦ ⟨hmain.mp hall, hcond2⟩, fun ⟨hprime, _⟩ ↦ hmain.mpr hprime⟩,
    hequiv_lp, hmain⟩

/-- Helper: if every block `J_{d_i}` of a direct sum `L = ⨁_{i : Fin k} J_{d_i}` (`d_i` even)
satisfies `P(d_i)`, then `Λ^r(L)` has parity `(r + 1 : ZMod 2)` for every `r`. -/
theorem hasParity_extMap_piMap_of_blocks (p : ℕ) [Fact p.Prime] [CharP K p] (hp_odd : Odd p)
    {k : ℕ} (d : Fin k → ℕ)
    (hP : ∀ i r, HasParity p (extMap r (jordanBlock K (d i))) ((r + 1 : ℕ) : ZMod 2)) (r : ℕ) :
    HasParity p (extMap r (LinearMap.piMap fun i : Fin k ↦ jordanBlock K (d i)))
      ((r + 1 : ℕ) : ZMod 2) := by
  have hp2 : p ≠ 2 := by obtain ⟨t, ht⟩ := hp_odd; omega
  induction k generalizing r with
  | zero =>
    cases r with
    | zero =>
      intro c _ hne; rw [blockCount_extMap_zero] at hne
      have : c = 1 := by by_contra h; simp [h] at hne
      rw [this]
    | succ r =>
      refine hasParity_of_inIp (fun c _ ↦ ?_) _
      exact blockCount_extMap_of_finrank_lt _ (by rw [Module.finrank_pi_fintype]; simp) c
  | succ k ih =>
    let e : (∀ i : Fin (k + 1), Fin (d i) → K) ≃ₗ[K]
        ((Fin (d 0) → K) × (∀ i : Fin k, Fin (d i.succ) → K)) :=
      { toFun := fun v ↦ (v 0, fun i ↦ v i.succ)
        invFun := fun p' i ↦ Fin.cases p'.1 p'.2 i
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        left_inv := fun v ↦ funext fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i
        right_inv := fun _ ↦ rfl }
    have he : ∀ v, e (LinearMap.piMap (fun i : Fin (k + 1) ↦ jordanBlock K (d i)) v) =
        LinearMap.prodMap (jordanBlock K (d 0))
          (LinearMap.piMap fun i : Fin k ↦ jordanBlock K (d i.succ)) (e v) := fun _ ↦ rfl
    intro c hc hne
    rw [blockCount_extMap_conj e he r c, blockCount_extMap_prodMap] at hne
    obtain ⟨j, _, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    have hpi_unip : IsUnipotent (LinearMap.piMap fun i : Fin k ↦ jordanBlock K (d i.succ)) :=
      isUnipotent_piMap _ fun i ↦ isUnipotent_jordanBlock K (d i.succ)
    have hten := hasParity_tensor_unconditional p hp2
      (isUnipotent_extMap p (isUnipotent_jordanBlock K (d 0)) j.1)
      (isUnipotent_extMap p hpi_unip (r - j.1))
      (hP 0 j.1) (ih (fun i ↦ d i.succ) (fun i ↦ hP i.succ) (r - j.1)) c hc hj
    rw [hten]
    have hsum : j.1 + (r - j.1) = r := Nat.add_sub_of_le (Nat.lt_succ_iff.mp j.2)
    have h2 : (2 : ZMod 2) = 0 := rfl
    calc ((j.1 + 1 : ℕ) : ZMod 2) + ((r - j.1 + 1 : ℕ) : ZMod 2) + 1
        = ((j.1 + (r - j.1) : ℕ) : ZMod 2) + 2 + 1 := by push_cast; ring
      _ = ((r + 1 : ℕ) : ZMod 2) := by rw [hsum, h2, add_zero]; push_cast; rfl

/-- Helper: single-block `P(d)` for any even `d < 2 * p`. -/
theorem hasParity_extMap_jordanBlock_lt_two_mul (p : ℕ) [Fact p.Prime] [CharP K p] (hp_odd : Odd p)
    {d : ℕ} (hd_even : Even d) (hd_lt : d < 2 * p) (r : ℕ) :
    HasParity p (extMap r (jordanBlock K d)) ((r + 1 : ℕ) : ZMod 2) := by
  by_cases hd0 : d = 0
  · subst hd0
    cases r with
    | zero =>
      intro c _ hne; rw [blockCount_extMap_zero] at hne
      have : c = 1 := by by_contra h; simp [h] at hne
      rw [this]
    | succ r =>
      exact hasParity_of_inIp (fun c _ ↦ blockCount_extMap_of_finrank_lt _ (by simp) c) _
  · by_cases hrd : r ≤ d
    · have h1 := hasParity_extMap_of_bCore p hp_odd (tensorParityLaw_unconditional p hp_odd)
        (isUnipotent_jordanBlock K d) (by rwa [finrank_fin_fun])
        (fun a ha _ ↦ by
          have h64 := solve_prop64 (K := K) p hp_odd (by omega : 1 ≤ d) ha
          have hpar : ((a * (d - 1) + 1 : ℕ) : ZMod 2) = ((a + 1 : ℕ) : ZMod 2) := by
            obtain ⟨t, ht⟩ := hd_even
            rw [show d - 1 = 2 * (t - 1) + 1 by omega, Nat.cast_add, Nat.cast_mul, Nat.cast_add,
              Nat.cast_mul, show ((2 : ℕ) : ZMod 2) = 0 from rfl]
            push_cast; ring
          rwa [hpar] at h64)
        (fun j hj hle ↦ by
          rw [finrank_fin_fun] at hle
          have hp1 : p ≤ p ^ j := by
            have := Nat.pow_le_pow_right (Fact.out : p.Prime).pos hj; simpa using this
          omega)
        r (by rwa [finrank_fin_fun])
      exact h1
    · exact hasParity_of_inIp (fun c _ ↦
        blockCount_extMap_of_finrank_lt (jordanBlock K d) (by rw [finrank_fin_fun]; omega) c) _

/-- **Unconditional `solve.md` Theorem 6.8 (main theorem for all blocks `d_i < 2p`)**
(`results/half-spin-oddp-solve.md` §6 Thm. 6.8, `f21407e`):
for every odd prime `p`, field `K` of characteristic `p`, and very even Lagrangian
`L = ⨁_{i : Fin k} J_{d_i}` with every `d_i` even, `d_i < 2p`, and `2 ≤ ∑ d_i`:
every non-`p`-divisible block of `Λ^r(L)` has parity `r + 1`, `n_1(Λ^odd L) = 0`,
`2 ≤ n_1(Λ^ev L)`, and `S⁺ ≇ S⁻`. -/
theorem solve_thm68 (p : ℕ) [Fact p.Prime] [CharP K p] (hp_odd : Odd p)
    {k : ℕ} (d : Fin k → ℕ) (hd_even : ∀ i, Even (d i)) (hd_lt : ∀ i, d i < 2 * p)
    (hdim2 : 2 ≤ ∑ i : Fin k, d i) :
    let u : Module.End K (∀ i : Fin k, Fin (d i) → K) :=
      LinearMap.piMap fun i ↦ jordanBlock K (d i)
    (∀ r, HasParity p (extMap r u) ((r + 1 : ℕ) : ZMod 2)) ∧
    n1 (extOdd u) = 0 ∧
    2 ≤ n1 (extEven u) ∧
    ¬ ∃ e : ExtEven K (∀ i : Fin k, Fin (d i) → K) ≃ₗ[K] ExtOdd K (∀ i : Fin k, Fin (d i) → K),
      ∀ x, e (extEven u x) = extOdd u (e x) := by
  intro u
  have hall : ∀ r, HasParity p (extMap r u) ((r + 1 : ℕ) : ZMod 2) :=
    hasParity_extMap_piMap_of_blocks p hp_odd d fun i r ↦
      hasParity_extMap_jordanBlock_lt_two_mul p hp_odd (hd_even i) (hd_lt i) r
  have hu_unip : IsUnipotent u :=
    isUnipotent_piMap _ fun i ↦ isUnipotent_jordanBlock K (d i)
  have hfin : finrank K (∀ i : Fin k, Fin (d i) → K) = ∑ i : Fin k, d i := by
    simp [Module.finrank_pi_fintype]
  have hev_tot : Even (finrank K (∀ i : Fin k, Fin (d i) → K)) := by
    rw [hfin]
    exact Finset.even_sum _ fun i _ ↦ hd_even i
  have hn1_odd : n1 (extOdd u) = 0 := by
    refine n1_extOdd_eq_zero_of_parity p u fun r hr ↦ ?_
    have hpar := hall r.1
    obtain ⟨t, ht⟩ := hr
    have h0 : ((r.1 + 1 : ℕ) : ZMod 2) = 0 := by
      rw [ht, show 2 * t + 1 + 1 = 2 * (t + 1) by omega, Nat.cast_mul,
        show ((2 : ℕ) : ZMod 2) = 0 from rfl, zero_mul]
    rwa [h0] at hpar
  have hn1_ev : 2 ≤ n1 (extEven u) := n1_extEven_ge_two hu_unip hev_tot (by omega)
  exact ⟨hall, hn1_odd, hn1_ev, half_spin_sep_of_n1_extOdd_zero hu_unip hev_tot (by omega) hn1_odd⟩

/-- **Unconditional `solve.md` Theorem 4.1 (unipotent elements of order `p`, every `d_i < p`)**
(`results/half-spin-oddp-solve.md` §4 Thm. 4.1, `f21407e`):
every block `d_i < p` even implies full parity, `n_1(Λ^odd) = 0`, `2 ≤ n_1(Λ^ev)`, `S⁺ ≇ S⁻`. -/
theorem solve_thm41 (p : ℕ) [Fact p.Prime] [CharP K p] (hp_odd : Odd p)
    {k : ℕ} (d : Fin k → ℕ) (hd_even : ∀ i, Even (d i)) (hd_lt : ∀ i, d i < p)
    (hdim2 : 2 ≤ ∑ i : Fin k, d i) :
    let u : Module.End K (∀ i : Fin k, Fin (d i) → K) :=
      LinearMap.piMap fun i ↦ jordanBlock K (d i)
    (∀ r, HasParity p (extMap r u) ((r + 1 : ℕ) : ZMod 2)) ∧
    n1 (extOdd u) = 0 ∧
    2 ≤ n1 (extEven u) ∧
    ¬ ∃ e : ExtEven K (∀ i : Fin k, Fin (d i) → K) ≃ₗ[K] ExtOdd K (∀ i : Fin k, Fin (d i) → K),
      ∀ x, e (extEven u x) = extOdd u (e x) :=
  solve_thm68 p hp_odd d hd_even (fun i ↦ by have := hd_lt i; omega) hdim2

/-- **Unconditional `solve.md` Theorem 6.9 (per-block `(B_core)` reduction for all very even `L`)**
(`results/half-spin-oddp-solve.md` §6 Thm. 6.9, `f21407e`):
assuming ONLY per-block `(B_core)` (`HasParity p (extMap (p^j) (J_{d_i})) 0` for `1 ≤ j` with
`2 * p^j ≤ d_i`), EVERY multi-block `L = ⨁ J_{d_i}` (`d_i` even, `2 ≤ ∑ d_i`) satisfies full
parity `(B)`, `n_1(Λ^odd L) = 0`, `2 ≤ n_1(Λ^ev L)`, and `S⁺ ≇ S⁻` (with ZERO `(A)` or below-`p`
hypotheses). -/
theorem solve_thm69 (p : ℕ) [Fact p.Prime] [CharP K p] (hp_odd : Odd p)
    {k : ℕ} (d : Fin k → ℕ) (hd_even : ∀ i, Even (d i)) (hdim2 : 2 ≤ ∑ i : Fin k, d i)
    (hbCore : ∀ i j, 1 ≤ j → 2 * p ^ j ≤ d i →
      HasParity p (extMap (p ^ j) (jordanBlock K (d i))) 0) :
    let u : Module.End K (∀ i : Fin k, Fin (d i) → K) :=
      LinearMap.piMap fun i ↦ jordanBlock K (d i)
    (∀ r, HasParity p (extMap r u) ((r + 1 : ℕ) : ZMod 2)) ∧
    n1 (extOdd u) = 0 ∧
    2 ≤ n1 (extEven u) ∧
    ¬ ∃ e : ExtEven K (∀ i : Fin k, Fin (d i) → K) ≃ₗ[K] ExtOdd K (∀ i : Fin k, Fin (d i) → K),
      ∀ x, e (extEven u x) = extOdd u (e x) := by
  intro u
  have hblocks : ∀ i r, HasParity p (extMap r (jordanBlock K (d i))) ((r + 1 : ℕ) : ZMod 2) := by
    intro i r
    by_cases hdi0 : d i = 0
    · rw [hdi0]
      cases r with
      | zero =>
        intro c _ hne; rw [blockCount_extMap_zero] at hne
        have : c = 1 := by by_contra h; simp [h] at hne
        rw [this]
      | succ r =>
        exact hasParity_of_inIp (fun c _ ↦ blockCount_extMap_of_finrank_lt _ (by simp) c) _
    · by_cases hr : r ≤ d i
      · exact hasParity_extMap_of_bCore p hp_odd (tensorParityLaw_unconditional p hp_odd)
          (isUnipotent_jordanBlock K (d i)) (by rw [finrank_fin_fun]; exact hd_even i)
          (fun a ha _ ↦ by
            have h64 := solve_prop64 (K := K) p hp_odd (by omega : 1 ≤ d i) ha
            have hpar : ((a * (d i - 1) + 1 : ℕ) : ZMod 2) = ((a + 1 : ℕ) : ZMod 2) := by
              obtain ⟨t, ht⟩ := hd_even i
              rw [show d i - 1 = 2 * (t - 1) + 1 by omega, Nat.cast_add, Nat.cast_mul,
                Nat.cast_add, Nat.cast_mul, show ((2 : ℕ) : ZMod 2) = 0 from rfl]
              push_cast; ring
            rwa [hpar] at h64)
          (fun j hj hle ↦ hbCore i j hj (by rwa [finrank_fin_fun] at hle))
          r (by rwa [finrank_fin_fun])
      · exact hasParity_of_inIp (fun c _ ↦
          blockCount_extMap_of_finrank_lt (jordanBlock K (d i))
            (by rw [finrank_fin_fun]; omega) c) _
  have hall := hasParity_extMap_piMap_of_blocks p hp_odd d hblocks
  have hu_unip : IsUnipotent u :=
    isUnipotent_piMap _ fun i ↦ isUnipotent_jordanBlock K (d i)
  have hfin : finrank K (∀ i : Fin k, Fin (d i) → K) = ∑ i : Fin k, d i := by
    simp [Module.finrank_pi_fintype]
  have hev_tot : Even (finrank K (∀ i : Fin k, Fin (d i) → K)) := by
    rw [hfin]; exact Finset.even_sum _ fun i _ ↦ hd_even i
  have hn1_odd : n1 (extOdd u) = 0 := by
    refine n1_extOdd_eq_zero_of_parity p u fun r hr ↦ ?_
    have hpar := hall r.1
    obtain ⟨t, ht⟩ := hr
    have h0 : ((r.1 + 1 : ℕ) : ZMod 2) = 0 := by
      rw [ht, show 2 * t + 1 + 1 = 2 * (t + 1) by omega, Nat.cast_mul,
        show ((2 : ℕ) : ZMod 2) = 0 from rfl, zero_mul]
    rwa [h0] at hpar
  exact ⟨hall, hn1_odd, n1_extEven_ge_two hu_unip hev_tot (by omega),
    half_spin_sep_of_n1_extOdd_zero hu_unip hev_tot (by omega) hn1_odd⟩

/-- **Unconditional Corollary of §3 (`papers/oddp-parity-note/oddp-parity-note.md` §3, `a392de0`)**:
for any odd prime `p`, field `K` of characteristic `p`, and multi-block very even Lagrangian
`L = ⨁_{i : Fin k} J_{d_i}` (`2 ≤ ∑ d_i`) where EVERY block has the form `d_i = p^{k_i} * e_i`
with `e_i` even and EITHER `e_i < 2p` OR `e_i = p^{j_i} - 1` OR `e_i = p^{j_i} + 1`:
every non-`p`-divisible block of `Λ^r(L)` has parity `r + 1`, `n_1(Λ^odd L) = 0`,
`2 ≤ n_1(Λ^ev L)`, and `S⁺ ≇ S⁻`. -/
theorem corollary_sec3_half_spin_sep (p : ℕ) [Fact p.Prime] [CharP K p] (hp_odd : Odd p)
    {k : ℕ} (d : Fin k → ℕ) (hdim2 : 2 ≤ ∑ i : Fin k, d i)
    (hform : ∀ i, ∃ (ki ei : ℕ), Even ei ∧ d i = p ^ ki * ei ∧
      (ei < 2 * p ∨ (∃ j, ei = p ^ j - 1) ∨ (∃ j, ei = p ^ j + 1))) :
    let u : Module.End K (∀ i : Fin k, Fin (d i) → K) :=
      LinearMap.piMap fun i ↦ jordanBlock K (d i)
    (∀ r, HasParity p (extMap r u) ((r + 1 : ℕ) : ZMod 2)) ∧
    n1 (extOdd u) = 0 ∧
    2 ≤ n1 (extEven u) ∧
    ¬ ∃ e : ExtEven K (∀ i : Fin k, Fin (d i) → K) ≃ₗ[K] ExtOdd K (∀ i : Fin k, Fin (d i) → K),
      ∀ x, e (extEven u x) = extOdd u (e x) := by
  have hd_even : ∀ i, Even (d i) := fun i ↦ by
    obtain ⟨ki, ei, hei, hdi, _⟩ := hform i
    rw [hdi]; exact hei.mul_left _
  refine solve_thm69 p hp_odd d hd_even hdim2 fun i j hj _ ↦ ?_
  obtain ⟨ki, ei, hei, hdi, hcase⟩ := hform i
  have hPar_ei : ∀ b, HasParity p (extMap b (jordanBlock K ei)) ((b + 1 : ℕ) : ZMod 2) := by
    intro b
    rcases hcase with hlt | ⟨j₀, rfl⟩ | ⟨j₀, rfl⟩
    · exact hasParity_extMap_jordanBlock_lt_two_mul p hp_odd hei hlt b
    · exact theorem1_sub_one p hp_odd j₀ b
    · exact theorem1_add_one p hp_odd j₀ b
  by_cases hei0 : ei = 0
  · rw [hdi, hei0, mul_zero]
    have hpj_pos : 0 < p ^ j := pow_pos (Fact.out : p.Prime).pos j
    exact hasParity_of_inIp (fun c _ ↦
      blockCount_extMap_of_finrank_lt (jordanBlock K 0) (by simp; omega) c) _
  · have hP_ei : ∀ b, HasParity p (extMap b (jordanBlock K ei))
        ((b * (ei - 1) + 1 : ℕ) : ZMod 2) := fun b ↦ by
      have h1 := hPar_ei b
      have hpar : ((b * (ei - 1) + 1 : ℕ) : ZMod 2) = ((b + 1 : ℕ) : ZMod 2) := by
        obtain ⟨t, ht⟩ := hei
        rw [show ei - 1 = 2 * (t - 1) + 1 by omega, Nat.cast_add, Nat.cast_mul, Nat.cast_add,
          Nat.cast_mul, show ((2 : ℕ) : ZMod 2) = 0 from rfl]
        push_cast; ring
      rwa [hpar]
    have hres := theorem6_mul_prime_pow p hp_odd (by omega : 1 ≤ ei) ki hP_ei (p ^ j)
    rw [← hdi] at hres
    have hpar0 : ((p ^ j * (d i - 1) + 1 : ℕ) : ZMod 2) = 0 := by
      have hdi_pos : 1 ≤ d i := by
        rw [hdi]; exact Nat.mul_pos (pow_pos (Fact.out : p.Prime).pos ki) (by omega)
      obtain ⟨t, ht⟩ := hd_even i
      obtain ⟨s, hs⟩ := odd_pow_nat hp_odd j
      rw [show d i - 1 = 2 * (t - 1) + 1 by omega, hs,
        show (2 * s + 1) * (2 * (t - 1) + 1) + 1 =
          2 * (2 * s * (t - 1) + s + (t - 1) + 1) by ring, Nat.cast_mul,
        show ((2 : ℕ) : ZMod 2) = 0 from rfl, zero_mul]
    rwa [hpar0] at hres

end BelowPAndTheorem3

end OddPJordan
