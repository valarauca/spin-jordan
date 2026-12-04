module

public import OddPJordan.LayerFunctors
public import OddPBarrier.Basic
public import Mathlib.Data.Nat.Choose.Lucas
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.CharP.Lemmas

set_option linter.style.header false

/-!
# Benson Quiet-Species Digit Rule and `λ`-Superdimension Equivalence `(WB_core)`

Formalizes the reviewed and independently refereed theorems from:
* `results/half-spin-oddp-quiet-referee.md` (§§1–4, `4134ee2`):
  1. `sdimNat`, `sLevel1`, `sLevel1_prime_eq_zero`, `bensonSpecies`, `map_sLevel1_mod_p` (Step S2),
     `sdimNat_sub_prime_pow` (Step S3), `bensonSpecies_eq_sum_bottomLayerMap` (Step S4 bridge to
     `LayerFunctors.bottomLayerMap`), `bensonSpecies_inflation`.
  2. `quiet_species_digit_rule` (Steps S1–S9): a level-`N` Benson species with base-`p` digit
     vector `lv : Fin N → Fin p` agrees mod `p` with `sdim` on all `J_m` (`1 ≤ m ≤ p^N`) iff
     `lv 0` is odd and every `lv i` (`i ≥ 1`) is either `0` or odd. Includes
     `quiet_referee_C2_all_ones` (C2: all-`1` digits are quiet).
  3. `card_quiet_species` (Step S10): there are exactly `((p - 1) / 2) * ((p + 1) / 2)^(N - 1)`
     quiet species at level `N`.
  4. `mirror_species_digit_rule`, `mirror_all_p_sub_one` (`σ` all-`p-1` digits are mirror), &
     `card_mirror_species` (§4): a level-`N` Benson species agrees mod `p` with `dim` on all
     `J_m` (`1 ≤ m ≤ p^N`) iff every `lv i` is even, giving `((p + 1) / 2)^N` mirror species.
* `results/half-spin-oddp-gauss-reduction.md` (§4, `57de803`):
  5. `poly_mod_p_of_roots`, `even_nNeg_of_prod_eq_one`, and `poly_mod_p_factorization` (Thm. 4.1):
     reduction of any `±1`-root polynomial to `(1 + X)^n₊ * (1 - X)^n₋` and unique factorization
     in `(ZMod p)[X]` for odd prime `p`. (Note: Bryant–Johnson 2011 Theorem 4.8, which produces the
     root hypothesis `(H)` from species evaluations, is an external published theorem recorded in
     `Statements.lean`'s Excluded list.)
  6. `lambda_sdim_iff_wb_core` (Theorem 4.3): equivalence between `(n₊ - n₋ = (-1)^(m+1) * m)`,
     `P = (1 + ε * X)^m`, `P(ε) ≠ 0`, and the prime-power coefficient check `(WB_core)`
     `P.coeff (p^j) = ε * (m / p^j % p)` for all `1 ≤ j` with `2 * p^j ≤ m`.
  7. `lambda_sdim_of_lt_two_mul` (Cor. 4.4(a)), `sdim_extMap_of_hasParity`,
     `sdim_extMap_of_hasParity_odd`, & `wb_core_of_hasParity` (Cor. 4.4(b)), and
     `sdim_extEven_sub_extOdd` & `half_spin_sep_of_sdim_ne` / `half_spin_sep_of_sdim_extMap`
     (Cor. 4.4(d)).
* `results/half-spin-oddp-kgen-phi-dossier.md` (§2(ii)–(iii), `25a6757`):
  8. `wrongParityMass`, `sdim_eq_sub_two_mul_wrongParityMass`, and `kgen_phi_dossier_sec2_ii`:
     `(Λ-sdim)` at `m` (and its odd-`m` companion) holds iff `p ∣ W_r(m)` for every `r`.
  9. `kgen_phi_dossier_sec2_iii_phi` & `kgen_phi_dossier_sec2_iii_sdim`: equivalence of `(K_gen^Φ)`
     and the H-free polynomial recursion `(K_gen^sdim)` with `(Λ-sdim)` plus its odd-`m` companion.
-/

@[expose] public section

namespace OddPJordan

open Module SpinJordan OddPBarrier Polynomial

/-! ### 1. Benson quiet species and mirror species digit rules -/

section QuietSpecies

/-- Superdimension of the Jordan block `J_m` in `ZMod p`: `(-1)^(m + 1) * m`. -/
def sdimNat (p m : ℕ) : ZMod p :=
  (-1 : ZMod p) ^ (m + 1) * (m : ZMod p)

@[simp]
lemma sdimNat_zero (p : ℕ) : sdimNat p 0 = 0 := by
  simp [sdimNat]

lemma sdimNat_one (p : ℕ) : sdimNat p 1 = 1 := by
  simp [sdimNat]

lemma sdimNat_eq_sdim_jordanBlock {K : Type*} [Field K] (p : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    sdimNat p m = sdim p (jordanBlock K m) :=
  (sdim_jordanBlock (K := K) p hm).symm

lemma sdimNat_of_dvd (p : ℕ) {m : ℕ} (hdvd : p ∣ m) : sdimNat p m = 0 := by
  simp [sdimNat, (ZMod.natCast_eq_zero_iff m p).mpr hdvd]

/-- **Step S3** (`results/half-spin-oddp-quiet-referee.md` §3, `4134ee2`):
for odd `p`, `1 ≤ N`, and `b ≤ p ^ N`, `sdimNat p (p ^ N - b) = sdimNat p b`. -/
theorem sdimNat_sub_prime_pow (p : ℕ) (hp_odd : Odd p) {N : ℕ} (hN : 1 ≤ N)
    {b : ℕ} (hb : b ≤ p ^ N) :
    sdimNat p (p ^ N - b) = sdimNat p b := by
  have hpow_odd : Odd (p ^ N) := hp_odd.pow
  have hdvd : p ∣ p ^ N := dvd_pow_self p (by omega)
  have hpow_zero : ((p ^ N : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
  have hcast : ((p ^ N - b : ℕ) : ZMod p) = -(b : ZMod p) := by
    rw [Nat.cast_sub hb, hpow_zero, zero_sub]
  have hsign : (-1 : ZMod p) ^ (p ^ N - b + 1) = -((-1 : ZMod p) ^ (b + 1)) := by
    rcases hpow_odd with ⟨q, hq⟩
    have hpar : (p ^ N - b + 1) + (b + 1) = 2 * (q + 1) + 1 := by omega
    have h1 : (-1 : ZMod p) ^ (p ^ N - b + 1) * (-1 : ZMod p) ^ (b + 1) = -1 := by
      rw [← pow_add, hpar, pow_succ, pow_mul]
      norm_num
    have h2 := congrArg (· * (-1 : ZMod p) ^ (b + 1)) h1
    rw [mul_assoc, ← pow_add, ← two_mul, pow_mul] at h2
    norm_num at h2
    simpa [mul_comm] using h2
  simp only [sdimNat, hcast, hsign, neg_mul_neg]

lemma sdimNat_add_mul_prime_pow (p : ℕ) (hp_odd : Odd p) {N : ℕ} (hN : 1 ≤ N) (a b : ℕ) :
    sdimNat p (a * p ^ N + b) = (-1 : ZMod p) ^ a * sdimNat p b := by
  have hdvd : p ∣ a * p ^ N := dvd_mul_of_dvd_right (dvd_pow_self p (by omega)) a
  have hzero : ((a * p ^ N : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
  have hcast : ((a * p ^ N + b : ℕ) : ZMod p) = (b : ZMod p) := by
    rw [Nat.cast_add, hzero, zero_add]
  have hpow_odd : Odd (p ^ N) := hp_odd.pow
  have hsign : (-1 : ZMod p) ^ (a * p ^ N) = (-1 : ZMod p) ^ a := by
    rw [mul_comm, pow_mul, hpow_odd.neg_one_pow]
  simp only [sdimNat, hcast, add_assoc, pow_add, hsign, mul_assoc]

/-- Level-1 Benson species `s_ℓ(J_k) = ∑_{j=0}^{k-1} ζ^{ℓ (k - 1 - 2j)}` in a commutative ring `R`
equipped with a unit `ζ : Rˣ` (standing for a `2p`-th root of unity with `ζ^p = -1`). -/
def sLevel1 {R : Type*} [CommRing R] (ζ : Rˣ) (ℓ k : ℕ) : R :=
  ∑ j ∈ Finset.range k, ((ζ ^ ((ℓ : ℤ) * ((k : ℤ) - 1 - 2 * (j : ℤ))) : Rˣ) : R)

@[simp]
lemma sLevel1_zero {R : Type*} [CommRing R] (ζ : Rˣ) (ℓ : ℕ) : sLevel1 ζ ℓ 0 = 0 := by
  simp [sLevel1]

@[simp]
lemma sLevel1_one {R : Type*} [CommRing R] (ζ : Rˣ) (ℓ : ℕ) : sLevel1 ζ ℓ 1 = 1 := by
  simp [sLevel1]

lemma sLevel1_zero_index {R : Type*} [CommRing R] (ζ : Rˣ) (k : ℕ) : sLevel1 ζ 0 k = (k : R) := by
  simp [sLevel1]

/-- **Step S2** (`results/half-spin-oddp-quiet-referee.md` §3, `4134ee2`):
for any ring homomorphism `π : R →+* ZMod p` with `π ζ = -1`,
`π (sLevel1 ζ ℓ k) = (-1)^((k - 1) * ℓ) * k` in `ZMod p`. -/
theorem map_sLevel1_mod_p (p : ℕ) {R : Type*} [CommRing R] (ζ : Rˣ) (π : R →+* ZMod p)
    (hπ : π (ζ : R) = -1) (ℓ k : ℕ) :
    π (sLevel1 ζ ℓ k) = (-1 : ZMod p) ^ ((k - 1) * ℓ) * (k : ZMod p) := by
  cases k with
  | zero => simp [sLevel1]
  | succ k =>
    have hunit : Units.map π.toMonoidHom ζ = (-1 : (ZMod p)ˣ) := by
      apply Units.ext
      simpa using hπ
    have hzpow : ∀ z : ℤ,
        π ((ζ ^ z : Rˣ) : R) = (((-1 : (ZMod p)ˣ) ^ z : (ZMod p)ˣ) : ZMod p) := by
      intro z
      have hval : π ((ζ ^ z : Rˣ) : R) = ((Units.map π.toMonoidHom (ζ ^ z) : (ZMod p)ˣ) : ZMod p) :=
        rfl
      rw [hval, map_zpow, hunit]
    have hterm : ∀ j : ℕ,
        (((-1 : (ZMod p)ˣ) ^ ((ℓ : ℤ) * (((k + 1 : ℕ) : ℤ) - 1 - 2 * (j : ℤ))) :
            (ZMod p)ˣ) : ZMod p) =
        (-1 : ZMod p) ^ (k * ℓ) := fun j ↦ by
      have hexp : (ℓ : ℤ) * (((k + 1 : ℕ) : ℤ) - 1 - 2 * (j : ℤ)) =
          ((k * ℓ : ℕ) : ℤ) + 2 * (-((ℓ : ℤ) * (j : ℤ))) := by
        push_cast; ring
      rw [hexp, zpow_add, zpow_mul, zpow_natCast]
      have hsq : ((-1 : (ZMod p)ˣ) ^ (2 : ℤ)) = 1 := by
        change (-1 : (ZMod p)ˣ) ^ (2 : ℕ) = 1
        apply Units.ext; norm_num
      rw [hsq, one_zpow, mul_one]
      simp
    rw [sLevel1, map_sum]
    have hsum : ∑ j ∈ Finset.range (k + 1),
          π ((ζ ^ ((ℓ : ℤ) * (((k + 1 : ℕ) : ℤ) - 1 - 2 * (j : ℤ))) : Rˣ) : R) =
        ∑ _j ∈ Finset.range (k + 1), (-1 : ZMod p) ^ (k * ℓ) :=
      Finset.sum_congr rfl fun j _ ↦ by rw [hzpow, hterm j]
    rw [hsum, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_comm, Nat.add_sub_cancel]

/-- Recursive level-`(n + 1)` Benson species `φ_{lv}(J_m)`
(`results/half-spin-oddp-quiet-referee.md` §3 Steps S4 & S6, `4134ee2`, Benson Lemma 5.5.1)
evaluated on `J_m` for digit vector `lv : Fin (n + 1) → Fin p`. -/
def bensonSpecies (p : ℕ) {R : Type*} [CommRing R] (ζ : Rˣ) :
    ∀ n : ℕ, (Fin (n + 1) → Fin p) → ℕ → R
  | 0, lv, m => sLevel1 ζ (lv 0).1 m
  | n + 1, lv, m =>
    let ℓ := (lv (Fin.last (n + 1))).1
    let lv' := Fin.init lv
    let q := p ^ (n + 1)
    if m = 0 then 0
    else if m = p * q then
      if ℓ = 0 then (p : R) * bensonSpecies p ζ n lv' q else 0
    else
      let a := m / q
      let b := m % q
      if ℓ = 0 then
        if Even a then
          (a : R) * bensonSpecies p ζ n lv' q + bensonSpecies p ζ n lv' b
        else
          ((a + 1 : ℕ) : R) * bensonSpecies p ζ n lv' q - bensonSpecies p ζ n lv' (q - b)
      else
        sLevel1 ζ ℓ (a + 1) * bensonSpecies p ζ n lv' b +
          sLevel1 ζ ℓ a * bensonSpecies p ζ n lv' (q - b)

private lemma bensonSpecies_succ (p : ℕ) {R : Type*} [CommRing R] (ζ : Rˣ) (n : ℕ)
    (lv : Fin (n + 2) → Fin p) (m : ℕ) :
    bensonSpecies p ζ (n + 1) lv m =
      if m = 0 then 0
      else if m = p * p ^ (n + 1) then
        if (lv (Fin.last (n + 1))).1 = 0 then
          (p : R) * bensonSpecies p ζ n (Fin.init lv) (p ^ (n + 1))
        else 0
      else if (lv (Fin.last (n + 1))).1 = 0 then
        if Even (m / p ^ (n + 1)) then
          ((m / p ^ (n + 1) : ℕ) : R) * bensonSpecies p ζ n (Fin.init lv) (p ^ (n + 1)) +
            bensonSpecies p ζ n (Fin.init lv) (m % p ^ (n + 1))
        else
          ((m / p ^ (n + 1) + 1 : ℕ) : R) * bensonSpecies p ζ n (Fin.init lv) (p ^ (n + 1)) -
            bensonSpecies p ζ n (Fin.init lv) (p ^ (n + 1) - m % p ^ (n + 1))
      else
        sLevel1 ζ (lv (Fin.last (n + 1))).1 (m / p ^ (n + 1) + 1) *
            bensonSpecies p ζ n (Fin.init lv) (m % p ^ (n + 1)) +
          sLevel1 ζ (lv (Fin.last (n + 1))).1 (m / p ^ (n + 1)) *
            bensonSpecies p ζ n (Fin.init lv) (p ^ (n + 1) - m % p ^ (n + 1)) := rfl

@[simp]
lemma bensonSpecies_zero (p : ℕ) {R : Type*} [CommRing R] (ζ : Rˣ) :
    ∀ (n : ℕ) (lv : Fin (n + 1) → Fin p), bensonSpecies p ζ n lv 0 = 0
  | 0, _ => by simp [bensonSpecies]
  | n + 1, _ => by simp [bensonSpecies]

/-- Exact inflation compatibility of `bensonSpecies` (`m ≤ p ^ (n + 1)`):
`bensonSpecies p ζ (n + 1) lv m = bensonSpecies p ζ n (Fin.init lv) m`. -/
theorem bensonSpecies_inflation (p : ℕ) (hp : 2 ≤ p) {R : Type*} [CommRing R] (ζ : Rˣ)
    (n : ℕ) (lv : Fin (n + 2) → Fin p) {m : ℕ} (hm : m ≤ p ^ (n + 1)) :
    bensonSpecies p ζ (n + 1) lv m = bensonSpecies p ζ n (Fin.init lv) m := by
  by_cases hm0 : m = 0
  · subst hm0; simp
  · have hq_pos : 0 < p ^ (n + 1) := pow_pos (by omega) _
    have hne_pq : m ≠ p * p ^ (n + 1) := by
      have : p ^ (n + 1) < p * p ^ (n + 1) := lt_mul_of_one_lt_left hq_pos (by omega)
      omega
    rw [bensonSpecies_succ]
    simp only [hm0, hne_pq, ↓reduceIte]
    by_cases hlt : m < p ^ (n + 1)
    · have ha : m / p ^ (n + 1) = 0 := Nat.div_eq_of_lt hlt
      have hb : m % p ^ (n + 1) = m := Nat.mod_eq_of_lt hlt
      rw [ha, hb]
      split_ifs with hℓ hEv
      · simp
      · exact absurd ⟨0, rfl⟩ hEv
      · simp
    · have heq : m = p ^ (n + 1) := by omega
      have ha : m / p ^ (n + 1) = 1 := by rw [heq, Nat.div_self hq_pos]
      have hb : m % p ^ (n + 1) = 0 := by rw [heq, Nat.mod_self]
      rw [ha, hb, Nat.sub_zero, bensonSpecies_zero, heq]
      split_ifs with hℓ hEv
      · exact absurd hEv (by decide : ¬ Even (1 : ℕ))
      · push_cast; ring
      · simp

/-- Helper: `2 ≠ 0` in `ZMod p` for any odd prime `p`. -/
private lemma two_ne_zero_zmod (p : ℕ) [Fact p.Prime] (hp_odd : Odd p) :
    (2 : ZMod p) ≠ 0 := by
  have hp : p.Prime := Fact.out
  intro h0
  have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0)
  have hle : p ≤ 2 := Nat.le_of_dvd (by decide) hdvd
  have hge2 : 2 ≤ p := hp.two_le
  rcases hp_odd with ⟨q, hq⟩
  omega

/-- Helper: `4 ≠ 0` in `ZMod p` for any odd prime `p`. -/
private lemma four_ne_zero_zmod (p : ℕ) [Fact p.Prime] (hp_odd : Odd p) :
    (4 : ZMod p) ≠ 0 := by
  have h2 := two_ne_zero_zmod p hp_odd
  rw [show (4 : ZMod p) = 2 * 2 by ring]
  exact mul_ne_zero h2 h2

/-- **Quiet Species Digit Rule** (`results/half-spin-oddp-quiet-referee.md` §3 Steps S1–S9,
`4134ee2`): for an odd prime `p`, commutative ring `R` with unit `ζ` and reduction
`π : R →+* ZMod p` satisfying `π ζ = -1`, a level-`(n + 1)` Benson species with digit vector
`lv : Fin (n + 1) → Fin p` agrees mod `p` with `sdim` on all `J_m` (`1 ≤ m ≤ p^(n + 1)`) if and
only if `lv 0` is odd and every higher digit `lv i` (`i > 0`) is either `0` or odd. -/
theorem quiet_species_digit_rule (p : ℕ) [Fact p.Prime] (hp_odd : Odd p)
    {R : Type*} [CommRing R] (ζ : Rˣ) (π : R →+* ZMod p) (hπ : π (ζ : R) = -1) :
    ∀ (n : ℕ) (lv : Fin (n + 1) → Fin p),
      (∀ m, 1 ≤ m → m ≤ p ^ (n + 1) → π (bensonSpecies p ζ n lv m) = sdimNat p m) ↔
        Odd (lv 0).1 ∧ ∀ i : Fin (n + 1), 0 < i.1 → (lv i).1 = 0 ∨ Odd (lv i).1 := by
  have hp : p.Prime := Fact.out
  have hp3 : 3 ≤ p := by
    have := hp.two_le; rcases hp_odd with ⟨q, hq⟩; omega
  have h4 : (4 : ZMod p) ≠ 0 := four_ne_zero_zmod p hp_odd
  intro n
  induction n with
  | zero =>
    intro lv
    constructor
    · intro hq
      refine ⟨?_, fun i hi ↦ absurd hi (by omega)⟩
      by_contra hnot
      have hev : Even (lv 0).1 := Nat.not_odd_iff_even.mp hnot
      have h2 := hq 2 (by omega) (by rw [pow_one]; omega)
      change π (sLevel1 ζ (lv 0).1 2) = sdimNat p 2 at h2
      rw [map_sLevel1_mod_p p ζ π hπ, sdimNat] at h2
      simp only [Nat.reduceSub, one_mul, hev.neg_one_pow, one_mul] at h2
      have h3 : (-1 : ZMod p) ^ (2 + 1) = -1 := by norm_num
      rw [h3, neg_one_mul] at h2
      apply h4
      calc (4 : ZMod p) = (2 : ZMod p) + (2 : ZMod p) := by norm_num
        _ = (2 : ZMod p) - -(2 : ZMod p) := by ring
        _ = 0 := sub_eq_zero.mpr (by simpa using h2)
    · rintro ⟨hodd, _⟩ m hm1 hmp
      change π (sLevel1 ζ (lv 0).1 m) = sdimNat p m
      rw [map_sLevel1_mod_p p ζ π hπ, sdimNat]
      congr 1
      have h1 : (-1 : ZMod p) ^ ((m - 1) * (lv 0).1) = (-1 : ZMod p) ^ (m - 1) := by
        rw [mul_comm, pow_mul, hodd.neg_one_pow]
      rw [h1]
      have h2 : m + 1 = (m - 1) + 2 := by omega
      rw [h2, pow_add]; norm_num
  | succ n ih =>
    intro lv
    set q := p ^ (n + 1) with hq_def
    have hq_pos : 0 < q := pow_pos hp.pos _
    have hq_ge3 : 3 ≤ q := le_trans hp3 (Nat.le_self_pow (Nat.succ_ne_zero n) p)
    have hq_dvd : p ∣ q := dvd_pow_self p (Nat.succ_ne_zero n)
    have hq_odd : Odd q := hp_odd.pow
    constructor
    · intro hquiet
      have hinit_q : ∀ m, 1 ≤ m → m ≤ q →
          π (bensonSpecies p ζ n (Fin.init lv) m) = sdimNat p m := fun m hm1 hmq ↦ by
        rw [← bensonSpecies_inflation p hp.two_le ζ n lv hmq]
        exact hquiet m hm1 (le_trans hmq (by
          rw [pow_succ']; exact Nat.le_mul_of_pos_left q hp.pos))
      obtain ⟨h0, hlow⟩ := (ih (Fin.init lv)).mp hinit_q
      have h0' : Odd (lv 0).1 := by
        have : Fin.init lv 0 = lv 0 := rfl
        rwa [← this]
      refine ⟨h0', fun i hi ↦ ?_⟩
      by_cases hlast : i = Fin.last (n + 1)
      · subst hlast
        by_contra hbad
        push Not at hbad
        rcases hbad with ⟨hℓ_ne0, hℓ_notodd⟩
        have hℓ_ev : Even (lv (Fin.last (n + 1))).1 := Nat.not_odd_iff_even.mp hℓ_notodd
        -- Test `m = q + 1` (Step S8): LHS ≡ 3 (mod p), RHS = sdim(J_{q+1}) ≡ -1 (mod p).
        have hm1 : 1 ≤ q + 1 := by omega
        have hmlt : q + 1 < p * q := by
          have : 3 * q ≤ p * q := Nat.mul_le_mul_right q hp3
          omega
        have hm_le : q + 1 ≤ p ^ (n + 2) := by
          have hpq : p ^ (n + 2) = p * q := by rw [pow_succ', hq_def]
          omega
        have hval := hquiet (q + 1) hm1 hm_le
        have hne0 : q + 1 ≠ 0 := by omega
        have hne_pq : q + 1 ≠ p * q := by omega
        have ha : (q + 1) / q = 1 := by
          rw [add_comm, Nat.add_div_right 1 hq_pos, Nat.div_eq_of_lt (by omega : 1 < q), zero_add]
        have hb : (q + 1) % q = 1 := by
          rw [add_comm, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : 1 < q)]
        rw [bensonSpecies_succ, ← hq_def] at hval
        simp only [hne0, hne_pq, hℓ_ne0, ↓reduceIte] at hval
        rw [ha, hb, map_add, map_mul, map_mul, map_sLevel1_mod_p p ζ π hπ,
          map_sLevel1_mod_p p ζ π hπ, hinit_q 1 le_rfl (by omega),
          hinit_q (q - 1) (by omega) (by omega), sdimNat_sub_prime_pow p hp_odd
            (Nat.succ_pos n) (by rw [← hq_def]; omega), sdimNat_one] at hval
        simp only [Nat.reduceAdd, Nat.reduceSub, one_mul, zero_mul, pow_zero, Nat.cast_ofNat,
          Nat.cast_one, mul_one, hℓ_ev.neg_one_pow] at hval
        have hsdim_q1 : sdimNat p (q + 1) = -1 := by
          have hq0 : (q : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff q p).mpr hq_dvd
          rw [sdimNat, Nat.cast_add, hq0, zero_add, Nat.cast_one, mul_one]
          have hodd2 : Odd (q + 1 + 1) := by rcases hq_odd with ⟨r, hr⟩; exact ⟨r + 1, by omega⟩
          exact hodd2.neg_one_pow
        rw [hsdim_q1] at hval
        apply h4
        calc (4 : ZMod p) = ((2 : ZMod p) + 1) - (-1 : ZMod p) := by ring
          _ = 0 := sub_eq_zero.mpr (by simpa using hval)
      · have hilt : i.1 < n + 1 := by
          have := i.2
          have hne : i.1 ≠ n + 1 := fun hEq ↦ hlast (Fin.ext hEq)
          omega
        exact hlow ⟨i.1, hilt⟩ hi
    · rintro ⟨h0, hhi⟩
      have hinit_cond : Odd ((Fin.init lv) 0).1 ∧
          ∀ i : Fin (n + 1), 0 < i.1 → (Fin.init lv i).1 = 0 ∨ Odd (Fin.init lv i).1 :=
        ⟨h0, fun i hi ↦ hhi i.castSucc hi⟩
      have hinit_q := (ih (Fin.init lv)).mpr hinit_cond
      have htop_cond : (lv (Fin.last (n + 1))).1 = 0 ∨ Odd (lv (Fin.last (n + 1))).1 :=
        hhi (Fin.last (n + 1)) (Nat.succ_pos n)
      have hφ_q : π (bensonSpecies p ζ n (Fin.init lv) q) = 0 := by
        rw [hinit_q q hq_pos le_rfl, sdimNat_of_dvd p hq_dvd]
      intro m hm1 hmle
      have hne0 : m ≠ 0 := by omega
      by_cases hmpq : m = p * q
      · rw [bensonSpecies_succ, ← hq_def]
        have hpq_ne0 : p * q ≠ 0 := by rw [← hmpq]; exact hne0
        simp only [hmpq, hpq_ne0, ↓reduceIte]
        have hs0 : sdimNat p (p * q) = 0 := sdimNat_of_dvd p (dvd_mul_right p q)
        rw [hs0]
        split_ifs
        · rw [map_mul, hφ_q, mul_zero]
        · exact map_zero π
      · rw [bensonSpecies_succ, ← hq_def]
        simp only [hne0, hmpq, ↓reduceIte]
        set a := m / q
        set b := m % q
        have hdecomp : a * q + b = m := by rw [mul_comm]; exact Nat.div_add_mod m q
        have hb_lt : b < q := Nat.mod_lt m hq_pos
        have hφ_b : π (bensonSpecies p ζ n (Fin.init lv) b) = sdimNat p b := by
          by_cases hb0 : b = 0
          · rw [hb0, bensonSpecies_zero, map_zero, sdimNat_zero]
          · exact hinit_q b (by omega) hb_lt.le
        have hφ_qb : π (bensonSpecies p ζ n (Fin.init lv) (q - b)) = sdimNat p b := by
          by_cases hb0 : b = 0
          · rw [hb0, Nat.sub_zero, hφ_q, sdimNat_zero]
          · rw [hinit_q (q - b) (by omega) (Nat.sub_le q b),
              sdimNat_sub_prime_pow p hp_odd (Nat.succ_pos n) hb_lt.le]
        rw [← hdecomp, sdimNat_add_mul_prime_pow p hp_odd (Nat.succ_pos n) a b]
        rcases htop_cond with hℓ0 | hℓ_odd
        · simp only [hℓ0, ↓reduceIte]
          split_ifs with ha_ev
          · rw [map_add, map_mul, hφ_q, mul_zero, zero_add, hφ_b, ha_ev.neg_one_pow, one_mul]
          · have ha_odd : Odd a := Nat.not_even_iff_odd.mp ha_ev
            rw [map_sub, map_mul, hφ_q, mul_zero, zero_sub, hφ_qb, ha_odd.neg_one_pow,
              neg_one_mul]
        · have hℓ_ne0 : (lv (Fin.last (n + 1))).1 ≠ 0 := by
            rcases hℓ_odd with ⟨r, hr⟩; omega
          simp only [hℓ_ne0, ↓reduceIte]
          rw [map_add, map_mul, map_mul, map_sLevel1_mod_p p ζ π hπ, map_sLevel1_mod_p p ζ π hπ,
            hφ_b, hφ_qb]
          by_cases ha0 : a = 0
          · rw [ha0]; simp
          · have h1 : (-1 : ZMod p) ^ ((a + 1 - 1) * (lv (Fin.last (n + 1))).1) =
                (-1 : ZMod p) ^ a := by
              rw [Nat.add_sub_cancel, mul_comm, pow_mul, hℓ_odd.neg_one_pow]
            have h2 : (-1 : ZMod p) ^ ((a - 1) * (lv (Fin.last (n + 1))).1) =
                -((-1 : ZMod p) ^ a) := by
              rw [mul_comm, pow_mul, hℓ_odd.neg_one_pow]
              have ha_eq : a = (a - 1) + 1 := (Nat.sub_add_cancel (Nat.pos_of_ne_zero ha0)).symm
              conv_rhs => rw [ha_eq, pow_succ]
              ring
            rw [h1, h2]
            push_cast; ring

/-- **Step S10** (`results/half-spin-oddp-quiet-referee.md` §3, `4134ee2`):
for an odd prime `p` and `n : ℕ` (level `N = n + 1`), the number of quiet species is
`((p - 1) / 2) * ((p + 1) / 2) ^ n`. -/
theorem card_quiet_species (p : ℕ) [Fact p.Prime] (hp_odd : Odd p) (n : ℕ) :
    Fintype.card {lv : Fin (n + 1) → Fin p //
      Odd (lv 0).1 ∧ ∀ i : Fin (n + 1), 0 < i.1 → (lv i).1 = 0 ∨ Odd (lv i).1} =
      ((p - 1) / 2) * ((p + 1) / 2) ^ n := by
  classical
  rcases hp_odd with ⟨q, hq⟩
  have hq1 : (p - 1) / 2 = q := by omega
  have hq2 : (p + 1) / 2 = q + 1 := by omega
  let OddDig := {x : Fin p // Odd x.1}
  let HighDig := {x : Fin p // x.1 = 0 ∨ Odd x.1}
  let eSplit : {lv : Fin (n + 1) → Fin p //
        Odd (lv 0).1 ∧ ∀ i : Fin (n + 1), 0 < i.1 → (lv i).1 = 0 ∨ Odd (lv i).1} ≃
      OddDig × (Fin n → HighDig) :=
    { toFun := fun ⟨lv, h0, hhi⟩ ↦
        (⟨lv 0, h0⟩, fun j ↦ ⟨lv j.succ, hhi j.succ (Nat.succ_pos j.1)⟩)
      invFun := fun ⟨x0, xs⟩ ↦
        ⟨Fin.cons x0.1 (fun j ↦ (xs j).1), x0.2, fun i hi ↦ by
          refine Fin.cases ?_ ?_ i hi
          · intro h0; exact (Nat.lt_irrefl 0 h0).elim
          · intro j _; exact (xs j).2⟩
      left_inv := fun ⟨lv, _, _⟩ ↦ Subtype.ext (funext fun i ↦ by
        refine Fin.cases rfl (fun j ↦ rfl) i)
      right_inv := fun ⟨x0, xs⟩ ↦ Prod.ext (Subtype.ext rfl) (funext fun j ↦ Subtype.ext rfl) }
  let eOdd : Fin q ≃ OddDig :=
    { toFun := fun k ↦ ⟨⟨2 * k.1 + 1, by omega⟩, ⟨k.1, rfl⟩⟩
      invFun := fun x ↦ ⟨x.1.1 / 2, by rcases x.2 with ⟨r, hr⟩; have := x.1.2; omega⟩
      left_inv := fun k ↦ Fin.ext (by dsimp; omega)
      right_inv := fun x ↦ Subtype.ext (Fin.ext (by rcases x.2 with ⟨r, hr⟩; dsimp; omega)) }
  let eHigh : Fin (q + 1) ≃ HighDig :=
    { toFun := fun k ↦
        if hk : k.1 = 0 then ⟨⟨0, by omega⟩, Or.inl rfl⟩
        else ⟨⟨2 * (k.1 - 1) + 1, by have := k.2; omega⟩, Or.inr ⟨k.1 - 1, rfl⟩⟩
      invFun := fun x ↦
        if hx : x.1.1 = 0 then ⟨0, by omega⟩
        else ⟨x.1.1 / 2 + 1, by
          rcases x.2 with h0 | ⟨r, hr⟩
          · exact absurd h0 hx
          · have := x.1.2; omega⟩
      left_inv := fun k ↦ Fin.ext (by
        by_cases hk : k.1 = 0
        · simp [hk]
        · simp only [hk, ↓reduceDIte]
          have hne : 2 * (k.1 - 1) + 1 ≠ 0 := by omega
          simp only [hne, ↓reduceDIte]; omega)
      right_inv := fun x ↦ Subtype.ext (Fin.ext (by
        by_cases hx : x.1.1 = 0
        · simp [hx]
        · simp only [hx, ↓reduceDIte]
          have hne : x.1.1 / 2 + 1 ≠ 0 := by omega
          simp only [hne, ↓reduceDIte]
          rcases x.2 with h0 | ⟨r, hr⟩
          · exact absurd h0 hx
          · dsimp; omega)) }
  rw [Fintype.card_congr eSplit, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
    ← Fintype.card_congr eOdd, ← Fintype.card_congr eHigh, Fintype.card_fin, Fintype.card_fin,
    hq1, hq2]

/-- **Mirror Species Digit Rule** (`results/half-spin-oddp-quiet-referee.md` §4, `4134ee2`):
for an odd prime `p`, commutative ring `R` with unit `ζ` and reduction `π : R →+* ZMod p`
satisfying `π ζ = -1`, a level-`(n + 1)` Benson species agrees mod `p` with `dim`
(`m ↦ (m : ZMod p)`) on all `J_m` (`1 ≤ m ≤ p^(n + 1)`) iff every digit `lv i` is even. -/
theorem mirror_species_digit_rule (p : ℕ) [Fact p.Prime] (hp_odd : Odd p)
    {R : Type*} [CommRing R] (ζ : Rˣ) (π : R →+* ZMod p) (hπ : π (ζ : R) = -1) :
    ∀ (n : ℕ) (lv : Fin (n + 1) → Fin p),
      (∀ m, 1 ≤ m → m ≤ p ^ (n + 1) → π (bensonSpecies p ζ n lv m) = (m : ZMod p)) ↔
        ∀ i : Fin (n + 1), Even (lv i).1 := by
  have hp : p.Prime := Fact.out
  have hp3 : 3 ≤ p := by
    have := hp.two_le; rcases hp_odd with ⟨q, hq⟩; omega
  have h4 : (4 : ZMod p) ≠ 0 := four_ne_zero_zmod p hp_odd
  intro n
  induction n with
  | zero =>
    intro lv
    constructor
    · intro hmir i
      obtain rfl : i = 0 := Fin.eq_zero i
      by_contra hnot
      have hodd : Odd (lv 0).1 := Nat.not_even_iff_odd.mp hnot
      have h2 := hmir 2 (by omega) (by rw [pow_one]; omega)
      change π (sLevel1 ζ (lv 0).1 2) = (2 : ZMod p) at h2
      rw [map_sLevel1_mod_p p ζ π hπ] at h2
      simp only [Nat.reduceSub, one_mul, hodd.neg_one_pow, neg_one_mul] at h2
      apply h4
      calc (4 : ZMod p) = (2 : ZMod p) - -(2 : ZMod p) := by ring
        _ = 0 := sub_eq_zero.mpr (by simpa using h2.symm)
    · intro hev m hm1 hmp
      change π (sLevel1 ζ (lv 0).1 m) = (m : ZMod p)
      rw [map_sLevel1_mod_p p ζ π hπ]
      have h1 : (-1 : ZMod p) ^ ((m - 1) * (lv 0).1) = 1 := by
        rw [mul_comm, pow_mul, (hev 0).neg_one_pow, one_pow]
      rw [h1, one_mul]
  | succ n ih =>
    intro lv
    set q := p ^ (n + 1) with hq_def
    have hq_pos : 0 < q := pow_pos hp.pos _
    have hq_ge3 : 3 ≤ q := le_trans hp3 (Nat.le_self_pow (Nat.succ_ne_zero n) p)
    have hq_dvd : p ∣ q := dvd_pow_self p (Nat.succ_ne_zero n)
    have hq0 : (q : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff q p).mpr hq_dvd
    constructor
    · intro hmir
      have hinit_m : ∀ m, 1 ≤ m → m ≤ q →
          π (bensonSpecies p ζ n (Fin.init lv) m) = (m : ZMod p) := fun m hm1 hmq ↦ by
        rw [← bensonSpecies_inflation p hp.two_le ζ n lv hmq]
        exact hmir m hm1 (le_trans hmq (by
          rw [pow_succ']; exact Nat.le_mul_of_pos_left q hp.pos))
      have hlow := (ih (Fin.init lv)).mp hinit_m
      intro i
      by_cases hlast : i = Fin.last (n + 1)
      · subst hlast
        by_contra hnot
        have hℓ_odd : Odd (lv (Fin.last (n + 1))).1 := Nat.not_even_iff_odd.mp hnot
        have hℓ_ne0 : (lv (Fin.last (n + 1))).1 ≠ 0 := by rcases hℓ_odd with ⟨r, hr⟩; omega
        have hm1 : 1 ≤ q + 1 := by omega
        have hmlt : q + 1 < p * q := by
          have : 3 * q ≤ p * q := Nat.mul_le_mul_right q hp3
          omega
        have hm_le : q + 1 ≤ p ^ (n + 2) := by
          have hpq : p ^ (n + 2) = p * q := by rw [pow_succ', hq_def]
          omega
        have hval := hmir (q + 1) hm1 hm_le
        have hne0 : q + 1 ≠ 0 := by omega
        have hne_pq : q + 1 ≠ p * q := by omega
        have ha : (q + 1) / q = 1 := by
          rw [add_comm, Nat.add_div_right 1 hq_pos, Nat.div_eq_of_lt (by omega : 1 < q), zero_add]
        have hb : (q + 1) % q = 1 := by
          rw [add_comm, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : 1 < q)]
        rw [bensonSpecies_succ, ← hq_def] at hval
        simp only [hne0, hne_pq, hℓ_ne0, ↓reduceIte] at hval
        rw [ha, hb, map_add, map_mul, map_mul, map_sLevel1_mod_p p ζ π hπ,
          map_sLevel1_mod_p p ζ π hπ, hinit_m 1 le_rfl (by omega),
          hinit_m (q - 1) (by omega) (by omega)] at hval
        have hqm1 : ((q - 1 : ℕ) : ZMod p) = -1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ q), hq0, Nat.cast_one, zero_sub]
        have hqp1 : ((q + 1 : ℕ) : ZMod p) = 1 := by
          rw [Nat.cast_add, hq0, Nat.cast_one, zero_add]
        rw [hqm1, hqp1] at hval
        simp only [Nat.reduceAdd, Nat.reduceSub, one_mul, zero_mul, pow_zero, Nat.cast_ofNat,
          Nat.cast_one, mul_one, hℓ_odd.neg_one_pow] at hval
        apply h4
        calc (4 : ZMod p) = (1 : ZMod p) - (-(2 : ZMod p) + -1) := by ring
          _ = 0 := sub_eq_zero.mpr (by simpa [neg_one_mul] using hval.symm)
      · have hilt : i.1 < n + 1 := by
          have := i.2
          have hne : i.1 ≠ n + 1 := fun hEq ↦ hlast (Fin.ext hEq)
          omega
        exact hlow ⟨i.1, hilt⟩
    · intro hev
      have hinit_m := (ih (Fin.init lv)).mpr fun j ↦ hev j.castSucc
      have htop_ev : Even (lv (Fin.last (n + 1))).1 := hev (Fin.last (n + 1))
      have hφ_q : π (bensonSpecies p ζ n (Fin.init lv) q) = 0 := by
        rw [hinit_m q hq_pos le_rfl, hq0]
      intro m hm1 hmle
      have hne0 : m ≠ 0 := by omega
      by_cases hmpq : m = p * q
      · rw [bensonSpecies_succ, ← hq_def]
        have hpq_ne0 : p * q ≠ 0 := by rw [← hmpq]; exact hne0
        simp only [hmpq, hpq_ne0, ↓reduceIte]
        have hm0 : ((p * q : ℕ) : ZMod p) = 0 := by rw [Nat.cast_mul, hq0, mul_zero]
        rw [hm0]
        split_ifs
        · rw [map_mul, hφ_q, mul_zero]
        · exact map_zero π
      · rw [bensonSpecies_succ, ← hq_def]
        simp only [hne0, hmpq, ↓reduceIte]
        set a := m / q
        set b := m % q
        have hdecomp : a * q + b = m := by rw [mul_comm]; exact Nat.div_add_mod m q
        have hb_lt : b < q := Nat.mod_lt m hq_pos
        have hm_eq : (m : ZMod p) = (b : ZMod p) := by
          rw [← hdecomp, Nat.cast_add, Nat.cast_mul, hq0, mul_zero, zero_add]
        have hφ_b : π (bensonSpecies p ζ n (Fin.init lv) b) = (b : ZMod p) := by
          by_cases hb0 : b = 0
          · rw [hb0, bensonSpecies_zero, map_zero, Nat.cast_zero]
          · exact hinit_m b (by omega) hb_lt.le
        have hφ_qb : π (bensonSpecies p ζ n (Fin.init lv) (q - b)) = -(b : ZMod p) := by
          by_cases hb0 : b = 0
          · rw [hb0, Nat.sub_zero, hφ_q]; simp
          · rw [hinit_m (q - b) (by omega) (Nat.sub_le q b), Nat.cast_sub hb_lt.le, hq0, zero_sub]
        rw [hm_eq]
        by_cases hℓ0 : (lv (Fin.last (n + 1))).1 = 0
        · simp only [hℓ0, ↓reduceIte]
          split_ifs
          · rw [map_add, map_mul, hφ_q, mul_zero, zero_add, hφ_b]
          · rw [map_sub, map_mul, hφ_q, mul_zero, zero_sub, hφ_qb, neg_neg]
        · simp only [hℓ0, ↓reduceIte]
          rw [map_add, map_mul, map_mul, map_sLevel1_mod_p p ζ π hπ, map_sLevel1_mod_p p ζ π hπ,
            hφ_b, hφ_qb]
          have h1 : (-1 : ZMod p) ^ ((a + 1 - 1) * (lv (Fin.last (n + 1))).1) = 1 := by
            rw [mul_comm, pow_mul, htop_ev.neg_one_pow, one_pow]
          have h2 : (-1 : ZMod p) ^ ((a - 1) * (lv (Fin.last (n + 1))).1) = 1 := by
            rw [mul_comm, pow_mul, htop_ev.neg_one_pow, one_pow]
          rw [h1, h2]
          push_cast; ring

/-- Count of mirror species at level `N = n + 1` (`results/half-spin-oddp-quiet-referee.md` §4,
`4134ee2`): `((p + 1) / 2) ^ (n + 1)`. -/
theorem card_mirror_species (p : ℕ) [Fact p.Prime] (hp_odd : Odd p) (n : ℕ) :
    Fintype.card {lv : Fin (n + 1) → Fin p // ∀ i : Fin (n + 1), Even (lv i).1} =
      ((p + 1) / 2) ^ (n + 1) := by
  classical
  rcases hp_odd with ⟨q, hq⟩
  have hq2 : (p + 1) / 2 = q + 1 := by omega
  let EvenDig := {x : Fin p // Even x.1}
  let eFun : {lv : Fin (n + 1) → Fin p // ∀ i : Fin (n + 1), Even (lv i).1} ≃
      (Fin (n + 1) → EvenDig) :=
    { toFun := fun ⟨lv, h⟩ i ↦ ⟨lv i, h i⟩
      invFun := fun f ↦ ⟨fun i ↦ (f i).1, fun i ↦ (f i).2⟩
      left_inv := fun ⟨_, _⟩ ↦ Subtype.ext rfl
      right_inv := fun _ ↦ rfl }
  let eEven : Fin (q + 1) ≃ EvenDig :=
    { toFun := fun k ↦ ⟨⟨2 * k.1, by have := k.2; omega⟩, ⟨k.1, two_mul k.1⟩⟩
      invFun := fun x ↦ ⟨x.1.1 / 2, by rcases x.2 with ⟨r, hr⟩; have := x.1.2; omega⟩
      left_inv := fun k ↦ Fin.ext (by dsimp; omega)
      right_inv := fun x ↦ Subtype.ext (Fin.ext (by rcases x.2 with ⟨r, hr⟩; dsimp; omega)) }
  rw [Fintype.card_congr eFun, Fintype.card_fun, Fintype.card_fin, ← Fintype.card_congr eEven,
    Fintype.card_fin, hq2]

/-- Vanishing of the level-1 Benson species on `J_p` (`s_ℓ(J_p) = 0`) when `(ζ : R)^p = -1` and
`(ζ : R)^(2 * ℓ) - 1` is non-zero-divisor in `R` (`quiet-referee.md` §2 Step S4, `4134ee2`). -/
theorem sLevel1_prime_eq_zero {R : Type*} [CommRing R] (ζ : Rˣ) (p ℓ : ℕ)
    (hζp : (ζ : R) ^ p = -1)
    (hreg : ∀ x : R, ((ζ : R) ^ (2 * ℓ) - 1) * x = 0 → x = 0) :
    sLevel1 ζ ℓ p = 0 := by
  apply hreg
  rw [sLevel1, Finset.mul_sum]
  have hterm : ∀ j : ℕ, ((ζ : R) ^ (2 * ℓ) - 1) *
      ((ζ ^ ((ℓ : ℤ) * ((p : ℤ) - 1 - 2 * (j : ℤ))) : Rˣ) : R) =
      ((ζ ^ ((ℓ : ℤ) * ((p : ℤ) + 1 - 2 * (j : ℤ))) : Rˣ) : R) -
      ((ζ ^ ((ℓ : ℤ) * ((p : ℤ) - 1 - 2 * (j : ℤ))) : Rˣ) : R) := fun j ↦ by
    rw [sub_mul, one_mul]
    congr 1
    rw [← Units.val_pow_eq_pow_val, ← Units.val_mul, ← zpow_natCast, ← zpow_add]
    congr 2; push_cast; ring
  have hsum : ∑ j ∈ Finset.range p, ((ζ : R) ^ (2 * ℓ) - 1) *
      ((ζ ^ ((ℓ : ℤ) * ((p : ℤ) - 1 - 2 * (j : ℤ))) : Rˣ) : R) =
      ∑ j ∈ Finset.range p,
        (((ζ ^ ((ℓ : ℤ) * ((p : ℤ) + 1 - 2 * (j : ℤ))) : Rˣ) : R) -
          ((ζ ^ ((ℓ : ℤ) * ((p : ℤ) + 1 - 2 * ((j + 1 : ℕ) : ℤ))) : Rˣ) : R)) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hterm j]
    congr 3; push_cast; ring
  rw [hsum, Finset.sum_range_sub'
    (fun j ↦ ((ζ ^ ((ℓ : ℤ) * ((p : ℤ) + 1 - 2 * (j : ℤ))) : Rˣ) : R))]
  rw [Nat.cast_zero, mul_zero, sub_zero, sub_eq_zero]
  have hmul : (ζ ^ ((ℓ : ℤ) * ((p : ℤ) + 1)) : Rˣ) =
      ζ ^ ((ℓ : ℤ) * ((p : ℤ) + 1 - 2 * (p : ℤ))) * (ζ ^ (p : ℤ)) ^ (2 * (ℓ : ℤ)) := by
    rw [← zpow_mul, ← zpow_add]; congr 1; ring
  have hζ2p : (((ζ ^ (p : ℤ)) ^ (2 * (ℓ : ℤ)) : Rˣ) : R) = 1 := by
    have h1 : ((ζ ^ (p : ℤ) : Rˣ) : R) = -1 := by rw [zpow_natCast, Units.val_pow_eq_pow_val, hζp]
    have h2 : (ζ ^ (p : ℤ) : Rˣ) = -1 := Units.ext (by simpa using h1)
    rw [h2, zpow_mul]
    have hsq : ((-1 : Rˣ) ^ (2 : ℤ)) = 1 := Units.ext (by change ((-1 : R) ^ (2 : ℕ)) = 1; norm_num)
    rw [hsq, one_zpow]
    rfl
  rw [hmul, Units.val_mul, hζ2p, mul_one]

/-- **Step S4 bridge** (`results/half-spin-oddp-quiet-referee.md` §2 Step S4, `4134ee2`):
for every prime `p`, field `K` of characteristic `p`, level `n + 1`, nonzero top digit `ℓ ≠ 0`
with `sLevel1 ζ ℓ p = 0`, and `1 ≤ m ≤ p ^ (n + 2)`, the recursive formula `bensonSpecies`
matches Benson's layer sum over the `P`-layers `F_c(J_m)` (`1 ≤ c ≤ p - 1`) formalized in
`OddPJordan.LayerFunctors`. -/
theorem bensonSpecies_eq_sum_bottomLayerMap {K : Type*} [Field K] (p : ℕ) [Fact p.Prime]
    [CharP K p] {R : Type*} [CommRing R] (ζ : Rˣ) (n : ℕ) (lv : Fin (n + 2) → Fin p)
    (hℓ : (lv (Fin.last (n + 1))).1 ≠ 0) (hs0 : sLevel1 ζ (lv (Fin.last (n + 1))).1 p = 0)
    {m : ℕ} (hm1 : 1 ≤ m) (hmle : m ≤ p ^ (n + 2)) :
    bensonSpecies p ζ (n + 1) lv m =
      ∑ c ∈ Finset.Icc 1 (p - 1), sLevel1 ζ (lv (Fin.last (n + 1))).1 c *
        ∑ β ∈ Finset.Icc 1 (p ^ (n + 1)),
          (blockCount (bottomLayerMap ((jordanBlock K m) ^ (p ^ (n + 1)) - 1)
            (jordanBlock K m) (commute_pow_sub_one _ _) c) β : R) *
            bensonSpecies p ζ n (Fin.init lv) β := by
  have hp : p.Prime := Fact.out
  set q := p ^ (n + 1) with hq_def
  have hq_pos : 0 < q := pow_pos hp.pos _
  have hinner : ∀ c : ℕ,
      (∑ β ∈ Finset.Icc 1 q,
        (blockCount (bottomLayerMap ((jordanBlock K m) ^ q - 1) (jordanBlock K m)
          (commute_pow_sub_one _ _) c) β : R) * bensonSpecies p ζ n (Fin.init lv) β) =
      bensonSpecies p ζ n (Fin.init lv) (min q (m - (c - 1) * q) - min q (m - c * q)) := by
    intro c
    set L := min q (m - (c - 1) * q) - min q (m - c * q)
    have hL_le : L ≤ q := le_trans (Nat.sub_le _ _) (min_le_left _ _)
    have hbc : ∀ β, blockCount (bottomLayerMap ((jordanBlock K m) ^ q - 1) (jordanBlock K m)
        (commute_pow_sub_one _ _) c) β = blockCount (jordanBlock K L) β := fun β ↦
      blockCount_bottomLayerMap_jordanBlock (K := K) p (n + 1) m c β _
    simp_rw [hbc]
    by_cases hL0 : L = 0
    · rw [hL0, bensonSpecies_zero]
      refine Finset.sum_eq_zero fun β _ ↦ ?_
      rw [blockCount_of_subsingleton (jordanBlock K 0) β, Nat.cast_zero, zero_mul]
    · have hL_mem : L ∈ Finset.Icc 1 q := Finset.mem_Icc.mpr ⟨by omega, hL_le⟩
      rw [Finset.sum_eq_single L]
      · rw [blockCount_jordanBlock K (by omega) L]; simp
      · intro β _ hne
        rw [blockCount_jordanBlock K (by omega) β,
          ite_eq_right_iff.mpr (fun h ↦ absurd h hne), Nat.cast_zero, zero_mul]
      · intro hnot; exact absurd hL_mem hnot
  simp_rw [hinner]
  have hm0 : m ≠ 0 := by omega
  by_cases hmpq : m = p * q
  · rw [bensonSpecies_succ, ← hq_def]
    have hpq0 : p * q ≠ 0 := by omega
    simp only [hmpq, hpq0, hℓ, ↓reduceIte]
    symm
    refine Finset.sum_eq_zero fun c hc ↦ ?_
    rw [Finset.mem_Icc] at hc
    have h1 : q ≤ p * q - (c - 1) * q := by
      have : c * q ≤ p * q := Nat.mul_le_mul_right q (by omega)
      have : (c - 1) * q + q = c * q := by
        conv_rhs => rw [← Nat.sub_add_cancel hc.1]
        rw [add_mul, one_mul]
      omega
    have h2 : q ≤ p * q - c * q := by
      have : (c + 1) * q ≤ p * q := Nat.mul_le_mul_right q (by omega)
      rw [add_mul, one_mul] at this; omega
    rw [min_eq_left h1, min_eq_left h2, Nat.sub_self, bensonSpecies_zero, mul_zero]
  · rw [bensonSpecies_succ, ← hq_def]
    simp only [hm0, hmpq, hℓ, ↓reduceIte]
    set a := m / q
    set b := m % q
    have hdecomp : a * q + b = m := by rw [mul_comm]; exact Nat.div_add_mod m q
    have hb_lt : b < q := Nat.mod_lt m hq_pos
    have ha_lt : a < p := by
      have hlt : m < p * q := by
        have hpq : p ^ (n + 2) = p * q := by rw [pow_succ', hq_def]
        omega
      exact (Nat.div_lt_iff_lt_mul hq_pos).mpr hlt
    have hL_val : ∀ c, 1 ≤ c → c ≤ p - 1 →
        min q (m - (c - 1) * q) - min q (m - c * q) =
          if c = a then q - b else if c = a + 1 then b else 0 := fun c hc1 hcp ↦ by
      by_cases hca : c = a
      · subst hca
        simp only [↓reduceIte]
        have h1 : m - (a - 1) * q = q + b := by
          have : (a - 1) * q + q = a * q := by
            conv_rhs => rw [← Nat.sub_add_cancel hc1]
            rw [add_mul, one_mul]
          omega
        have h2 : m - a * q = b := by omega
        rw [h1, h2, min_eq_left (by omega : q ≤ q + b), min_eq_right hb_lt.le]
      · simp only [hca, ↓reduceIte]
        by_cases hca1 : c = a + 1
        · subst hca1
          simp only [↓reduceIte, Nat.add_sub_cancel]
          have h1 : m - a * q = b := by omega
          have h2 : m - (a + 1) * q = 0 := by rw [add_mul, one_mul]; omega
          rw [h1, h2, min_eq_right hb_lt.le, Nat.min_zero, Nat.sub_zero]
        · simp only [hca1, ↓reduceIte]
          by_cases hlt : c < a
          · have h1 : q ≤ m - (c - 1) * q := by
              have : c * q ≤ a * q := Nat.mul_le_mul_right q hlt.le
              have : (c - 1) * q + q = c * q := by
                conv_rhs => rw [← Nat.sub_add_cancel hc1]
                rw [add_mul, one_mul]
              omega
            have h2 : q ≤ m - c * q := by
              have : (c + 1) * q ≤ a * q := Nat.mul_le_mul_right q (by omega)
              rw [add_mul, one_mul] at this; omega
            rw [min_eq_left h1, min_eq_left h2, Nat.sub_self]
          · have hge : a + 2 ≤ c := by omega
            have h1 : m - (c - 1) * q = 0 := by
              have : (a + 1) * q ≤ (c - 1) * q := Nat.mul_le_mul_right q (by omega)
              rw [add_mul, one_mul] at this; omega
            have h2 : m - c * q = 0 := by
              have : (a + 1) * q ≤ c * q := Nat.mul_le_mul_right q (by omega)
              rw [add_mul, one_mul] at this; omega
            rw [h1, h2, Nat.min_zero, Nat.sub_self]
    have hsum_eq : ∑ c ∈ Finset.Icc 1 (p - 1), sLevel1 ζ (lv (Fin.last (n + 1))).1 c *
        bensonSpecies p ζ n (Fin.init lv) (min q (m - (c - 1) * q) - min q (m - c * q)) =
        ∑ c ∈ Finset.Icc 1 (p - 1),
          ((if c = a then sLevel1 ζ (lv (Fin.last (n + 1))).1 a *
              bensonSpecies p ζ n (Fin.init lv) (q - b) else 0) +
           (if c = a + 1 then sLevel1 ζ (lv (Fin.last (n + 1))).1 (a + 1) *
              bensonSpecies p ζ n (Fin.init lv) b else 0)) := by
      refine Finset.sum_congr rfl fun c hc ↦ ?_
      rw [Finset.mem_Icc] at hc
      rw [hL_val c hc.1 hc.2]
      by_cases hca : c = a
      · simp [hca]
      · by_cases hca1 : c = a + 1
        · simp [hca1]
        · simp [hca, hca1]
    rw [hsum_eq, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
    have hp2 : 2 ≤ p := hp.two_le
    have hA : (if a ∈ Finset.Icc 1 (p - 1) then sLevel1 ζ (lv (Fin.last (n + 1))).1 a *
        bensonSpecies p ζ n (Fin.init lv) (q - b) else 0) =
        sLevel1 ζ (lv (Fin.last (n + 1))).1 a * bensonSpecies p ζ n (Fin.init lv) (q - b) := by
      by_cases ha0 : a = 0
      · have hnot : a ∉ Finset.Icc 1 (p - 1) := fun h ↦ by
          have := (Finset.mem_Icc.mp h).1; omega
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnot), ha0, sLevel1_zero, zero_mul]
      · have hmem : a ∈ Finset.Icc 1 (p - 1) :=
          Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero ha0, Nat.le_sub_one_of_lt ha_lt⟩
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd hmem h)]
    have hA1 : (if a + 1 ∈ Finset.Icc 1 (p - 1) then sLevel1 ζ (lv (Fin.last (n + 1))).1 (a + 1) *
        bensonSpecies p ζ n (Fin.init lv) b else 0) =
        sLevel1 ζ (lv (Fin.last (n + 1))).1 (a + 1) * bensonSpecies p ζ n (Fin.init lv) b := by
      by_cases ha1 : a + 1 ≤ p - 1
      · have hmem : a + 1 ∈ Finset.Icc 1 (p - 1) := Finset.mem_Icc.mpr ⟨Nat.succ_pos a, ha1⟩
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd hmem h)]
      · have hnot : a + 1 ∉ Finset.Icc 1 (p - 1) := fun h ↦ ha1 (Finset.mem_Icc.mp h).2
        have hap : a + 1 = p := by omega
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnot), hap, hs0, zero_mul]
    rw [hA, hA1, add_comm]

/-- **Consequence C2** (`results/half-spin-oddp-quiet-referee.md` §3 C2, `4134ee2`):
the all-`1` digit vector `(1, …, 1)` (representing `FPdim`) is quiet at every level `N = n + 1`. -/
theorem quiet_referee_C2_all_ones (p : ℕ) [Fact p.Prime] (hp_odd : Odd p)
    {R : Type*} [CommRing R] (ζ : Rˣ) (π : R →+* ZMod p) (hπ : π (ζ : R) = -1) (n : ℕ) :
    ∀ m, 1 ≤ m → m ≤ p ^ (n + 1) →
      π (bensonSpecies p ζ n (fun _ : Fin (n + 1) ↦ ⟨1, (Fact.out : p.Prime).one_lt⟩) m) =
        sdimNat p m :=
  (quiet_species_digit_rule p hp_odd ζ π hπ n _).mpr
    ⟨odd_one, fun _ _ ↦ Or.inr odd_one⟩

/-- **Mirror-species witness `σ = (p - 1, …, p - 1)`**
(`results/half-spin-oddp-quiet-referee.md` §3.3 & §4, `4134ee2`):
for every odd prime `p`, the all-`(p - 1)` digit vector agrees mod `p` with `dim` at every level. -/
theorem mirror_all_p_sub_one (p : ℕ) [Fact p.Prime] (hp_odd : Odd p)
    {R : Type*} [CommRing R] (ζ : Rˣ) (π : R →+* ZMod p) (hπ : π (ζ : R) = -1) (n : ℕ) :
    ∀ m, 1 ≤ m → m ≤ p ^ (n + 1) →
      π (bensonSpecies p ζ n
        (fun _ : Fin (n + 1) ↦ ⟨p - 1, Nat.sub_lt (Fact.out : p.Prime).pos zero_lt_one⟩) m) =
        (m : ZMod p) := by
  have hev : Even (p - 1) := by rcases hp_odd with ⟨q, hq⟩; exact ⟨q, by omega⟩
  exact (mirror_species_digit_rule p hp_odd ζ π hπ n _).mpr fun _ ↦ hev

end QuietSpecies

/-! ### 2. `λ`-superdimension polynomial and equivalence with `(WB_core)` -/

section LambdaSdimAndWBCore

/-- Helper: Lucas congruence `m.choose (p ^ j) ≡ m / p ^ j % p (mod p)` in `ZMod p`. -/
lemma choose_prime_pow_zmod (p : ℕ) [Fact p.Prime] (m j : ℕ) :
    ((m.choose (p ^ j) : ℕ) : ZMod p) = ((m / p ^ j % p : ℕ) : ZMod p) := by
  have hp : p.Prime := Fact.out
  induction j generalizing m with
  | zero =>
    simp only [pow_zero, Nat.choose_one_right, Nat.div_one]
    exact (ZMod.natCast_mod m p).symm
  | succ j ih =>
    have hluc :=
      Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := p) (n := m) (k := p ^ (j + 1))
    have hmod0 : p ^ (j + 1) % p = 0 := Nat.mod_eq_zero_of_dvd (dvd_pow_self p (Nat.succ_ne_zero j))
    have hdiv : p ^ (j + 1) / p = p ^ j := by rw [pow_succ, Nat.mul_div_cancel _ hp.pos]
    rw [hmod0, Nat.choose_zero_right, one_mul, hdiv] at hluc
    have hz : ((m.choose (p ^ (j + 1)) : ℕ) : ZMod p) = (((m / p).choose (p ^ j) : ℕ) : ZMod p) :=
      (ZMod.natCast_eq_natCast_iff _ _ _).mpr hluc
    rw [hz, ih (m / p), Nat.div_div_eq_div_mul, ← pow_succ']

/-- **Root-multiset factorization mod `p`** (`results/half-spin-oddp-gauss-reduction.md` §4
Thm. 4.1, `57de803`): for an odd prime `p` and any finite family of roots `z : ι → ZMod p` with
`∀ i, z i = 1 ∨ z i = -1`, the product `∏ i, (1 + C (z i) * X)` factors as
`(1 + X) ^ nPos * (1 - X) ^ nNeg` where `nPos + nNeg = Fintype.card ι`. -/
theorem poly_mod_p_of_roots (p : ℕ) [Fact p.Prime] (hp_odd : Odd p)
    {ι : Type*} [Fintype ι] (z : ι → ZMod p) (hz : ∀ i, z i = 1 ∨ z i = -1) :
    let nPos := (Finset.univ.filter (fun i ↦ z i = 1)).card
    let nNeg := (Finset.univ.filter (fun i ↦ z i = -1)).card
    nPos + nNeg = Fintype.card ι ∧
    (∏ i : ι, (1 + C (z i) * X : (ZMod p)[X])) = (1 + X) ^ nPos * (1 - X) ^ nNeg := by
  classical
  have h1ne : (1 : ZMod p) ≠ -1 := fun hEq ↦ by
    apply two_ne_zero_zmod p hp_odd
    calc (2 : ZMod p) = 1 - (-1) := by ring
      _ = 0 := sub_eq_zero.mpr hEq
  let sPos := Finset.univ.filter (fun i ↦ z i = 1)
  let sNeg := Finset.univ.filter (fun i ↦ z i = -1)
  have hdisj : Disjoint sPos sNeg := Finset.disjoint_filter.mpr fun i _ h1 h2 ↦
    h1ne (h1.symm.trans h2)
  have hunion : sPos ∪ sNeg = Finset.univ := by
    ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true,
      sPos, sNeg]
    exact hz i
  refine ⟨?_, ?_⟩
  · rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ]
  · conv_lhs => rw [← hunion]
    rw [Finset.prod_union hdisj]
    congr 1
    · calc ∏ i ∈ sPos, (1 + C (z i) * X : (ZMod p)[X])
          = ∏ _i ∈ sPos, (1 + X : (ZMod p)[X]) :=
            Finset.prod_congr rfl fun i hi ↦ by
              rw [(Finset.mem_filter.mp hi).2, map_one, one_mul]
        _ = (1 + X) ^ sPos.card := Finset.prod_const _
    · calc ∏ i ∈ sNeg, (1 + C (z i) * X : (ZMod p)[X])
          = ∏ _i ∈ sNeg, (1 - X : (ZMod p)[X]) :=
            Finset.prod_congr rfl fun i hi ↦ by
              rw [(Finset.mem_filter.mp hi).2, map_neg, map_one, neg_one_mul, ← sub_eq_add_neg]
        _ = (1 - X) ^ sNeg.card := Finset.prod_const _

/-- For an odd prime `p` and `±1` roots `z : ι → ZMod p` with `∏ i, z i = 1` (e.g. from `det = 1`),
the negative-root multiplicity `nNeg` is even. -/
theorem even_nNeg_of_prod_eq_one (p : ℕ) [Fact p.Prime] (hp_odd : Odd p)
    {ι : Type*} [Fintype ι] (z : ι → ZMod p) (hz : ∀ i, z i = 1 ∨ z i = -1)
    (hprod : ∏ i : ι, z i = 1) :
    Even (Finset.univ.filter (fun i ↦ z i = -1)).card := by
  classical
  have h1ne : (1 : ZMod p) ≠ -1 := fun hEq ↦ by
    apply two_ne_zero_zmod p hp_odd
    calc (2 : ZMod p) = 1 - (-1) := by ring
      _ = 0 := sub_eq_zero.mpr hEq
  let sPos := Finset.univ.filter (fun i ↦ z i = 1)
  let sNeg := Finset.univ.filter (fun i ↦ z i = -1)
  have hdisj : Disjoint sPos sNeg := Finset.disjoint_filter.mpr fun i _ h1 h2 ↦
    h1ne (h1.symm.trans h2)
  have hunion : sPos ∪ sNeg = Finset.univ := by
    ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true,
      sPos, sNeg]
    exact hz i
  have hpow : (-1 : ZMod p) ^ sNeg.card = 1 := by
    rw [← hunion, Finset.prod_union hdisj] at hprod
    have hP : ∏ i ∈ sPos, z i = 1 :=
      Finset.prod_eq_one fun i hi ↦ (Finset.mem_filter.mp hi).2
    have hN : ∏ i ∈ sNeg, z i = (-1 : ZMod p) ^ sNeg.card := by
      rw [← Finset.prod_const]
      exact Finset.prod_congr rfl fun i hi ↦ (Finset.mem_filter.mp hi).2
    rw [hP, one_mul, hN] at hprod
    exact hprod
  by_contra hodd
  have ho : Odd sNeg.card := Nat.not_even_iff_odd.mp hodd
  rw [ho.neg_one_pow] at hpow
  exact h1ne hpow.symm

/-- **Theorem 4.1 (Unique factorization in `(ZMod p)[X]`)**
(`results/half-spin-oddp-gauss-reduction.md` §4, `57de803`):
for an odd prime `p`, `(1 + X)^n₁ * (1 - X)^m₁ = (1 + X)^n₂ * (1 - X)^m₂` in `(ZMod p)[X]`
forces `n₁ = n₂` and `m₁ = m₂`. -/
theorem poly_mod_p_factorization (p : ℕ) [Fact p.Prime] (hp_odd : Odd p)
    {n₁ m₁ n₂ m₂ : ℕ}
    (h : (1 + X : (ZMod p)[X]) ^ n₁ * (1 - X) ^ m₁ =
      (1 + X : (ZMod p)[X]) ^ n₂ * (1 - X) ^ m₂) :
    n₁ = n₂ ∧ m₁ = m₂ := by
  have h2 : (2 : ZMod p) ≠ 0 := two_ne_zero_zmod p hp_odd
  have h1pX_ne : (1 + X : (ZMod p)[X]) ≠ 0 := fun h0 ↦ by
    have := congrArg (Polynomial.eval 0) h0; simp at this
  have h1mX_ne : (1 - X : (ZMod p)[X]) ≠ 0 := fun h0 ↦ by
    have := congrArg (Polynomial.eval 0) h0; simp at this
  have hn : ∀ a b, (1 + X : (ZMod p)[X]) ^ a * (1 - X) ^ m₁ =
      (1 + X : (ZMod p)[X]) ^ b * (1 - X) ^ m₂ → a = b := by
    intro a; induction a with
    | zero =>
      intro b hb
      cases b with
      | zero => rfl
      | succ b =>
        have hev := congrArg (Polynomial.eval (-1 : ZMod p)) hb
        simp only [pow_zero, one_mul, pow_succ, eval_mul, eval_pow, eval_add, eval_sub,
          eval_one, eval_X, add_neg_cancel, mul_zero, zero_mul] at hev
        have hsub : (1 : ZMod p) - (-1) = 2 := by ring
        rw [hsub] at hev
        exact absurd hev (pow_ne_zero m₁ h2)
    | succ a ih =>
      intro b hb
      cases b with
      | zero =>
        have hev := congrArg (Polynomial.eval (-1 : ZMod p)) hb
        simp only [pow_zero, one_mul, pow_succ, eval_mul, eval_pow, eval_add, eval_sub,
          eval_one, eval_X, add_neg_cancel, mul_zero, zero_mul] at hev
        have hsub : (1 : ZMod p) - (-1) = 2 := by ring
        rw [hsub] at hev
        exact absurd hev.symm (pow_ne_zero m₂ h2)
      | succ b =>
        rw [pow_succ', pow_succ', mul_assoc, mul_assoc] at hb
        exact congrArg Nat.succ (ih b (mul_left_cancel₀ h1pX_ne hb))
  have hn_eq : n₁ = n₂ := hn n₁ n₂ h
  subst hn_eq
  have hm_eq_poly : (1 - X : (ZMod p)[X]) ^ m₁ = (1 - X : (ZMod p)[X]) ^ m₂ :=
    mul_left_cancel₀ (pow_ne_zero n₁ h1pX_ne) h
  have hm : ∀ a b, (1 - X : (ZMod p)[X]) ^ a = (1 - X : (ZMod p)[X]) ^ b → a = b := by
    intro a; induction a with
    | zero =>
      intro b hb
      cases b with
      | zero => rfl
      | succ b =>
        have hev := congrArg (Polynomial.eval (1 : ZMod p)) hb
        simp only [pow_zero, pow_succ, eval_mul, eval_pow, eval_sub, eval_one, eval_X,
          sub_self, mul_zero] at hev
        exact absurd hev one_ne_zero
    | succ a ih =>
      intro b hb
      cases b with
      | zero =>
        have hev := congrArg (Polynomial.eval (1 : ZMod p)) hb
        simp only [pow_zero, pow_succ, eval_mul, eval_pow, eval_sub, eval_one, eval_X,
          sub_self, mul_zero] at hev
        exact absurd hev.symm one_ne_zero
      | succ b =>
        rw [pow_succ', pow_succ'] at hb
        exact congrArg Nat.succ (ih b (mul_left_cancel₀ h1mX_ne hb))
  exact ⟨rfl, hm m₁ m₂ hm_eq_poly⟩

/-- Helper: coefficients of `(1 + C c * X) ^ n` in degrees `0`, `1`, and `r`. -/
private lemma coeff_one_add_C_mul_X_pow {R : Type*} [CommRing R] (c : R) (n r : ℕ) :
    ((1 + C c * X) ^ n).coeff r = c ^ r * (n.choose r : R) := by
  induction n generalizing r with
  | zero =>
    cases r with
    | zero => simp
    | succ r => simp [coeff_one]
  | succ n ih =>
    rw [pow_succ, mul_add, mul_one, coeff_add, mul_left_comm, coeff_C_mul]
    cases r with
    | zero =>
      rw [ih 0, coeff_mul_X_zero, mul_zero, add_zero]
      simp
    | succ r =>
      rw [ih (r + 1), coeff_mul_X, ih r, Nat.choose_succ_succ, Nat.cast_add, mul_add, pow_succ']
      ring

/-- Helper: low-degree coefficients of `(1 + C a * X ^ q) ^ t` for `1 ≤ q`. -/
private lemma coeff_one_add_C_mul_X_pow_q {R : Type*} [CommRing R] (a : R) {q : ℕ}
    (hq : 1 ≤ q) (t : ℕ) :
    ((1 + C a * X ^ q) ^ t).coeff 0 = 1 ∧
    (∀ r, 0 < r → r < q → ((1 + C a * X ^ q) ^ t).coeff r = 0) ∧
    ((1 + C a * X ^ q) ^ t).coeff q = (t : R) * a := by
  induction t with
  | zero =>
    refine ⟨by simp, fun r hr _ ↦ by simp [coeff_one, Nat.ne_of_gt hr], ?_⟩
    simp [coeff_one, Nat.ne_of_gt hq]
  | succ t ih =>
    rcases ih with ⟨h0, hmid, hq_ih⟩
    rw [pow_succ, mul_add, mul_one]
    have hmul : ∀ k, ((1 + C a * X ^ q) ^ t * (C a * X ^ q)).coeff k =
        if q ≤ k then a * ((1 + C a * X ^ q) ^ t).coeff (k - q) else 0 := fun k ↦ by
      rw [← mul_assoc, mul_comm _ (C a), mul_assoc, coeff_C_mul, coeff_mul_X_pow']
      split_ifs <;> simp
    refine ⟨?_, ?_, ?_⟩
    · rw [coeff_add, h0, hmul 0]
      have hnot : ¬ (q ≤ 0) := by omega
      simp [hnot]
    · intro r hr hlt
      rw [coeff_add, hmid r hr hlt, hmul r]
      have hnot : ¬ (q ≤ r) := by omega
      simp [hnot]
    · rw [coeff_add, hq_ih, hmul q]
      simp only [le_refl, ↓reduceIte, Nat.sub_self, h0, mul_one, Nat.cast_add, Nat.cast_one]
      ring

/-- Helper: coefficient of `X ^ q` in `(1 + C a * X ^ q) ^ t * Q` when `Q.coeff 0 = 1`. -/
private lemma coeff_mul_one_add_X_pow_q {R : Type*} [CommRing R] (a : R) {q : ℕ}
    (hq : 1 ≤ q) (t : ℕ) (Q : R[X]) (hQ0 : Q.coeff 0 = 1) :
    (((1 + C a * X ^ q) ^ t) * Q).coeff q = Q.coeff q + (t : R) * a := by
  obtain ⟨h0, hmid, hqt⟩ := coeff_one_add_C_mul_X_pow_q a hq t
  rw [coeff_mul]
  have hmem0 : (0, q) ∈ Finset.antidiagonal q := Finset.mem_antidiagonal.mpr (zero_add q)
  have hmemq : (q, 0) ∈ (Finset.antidiagonal q).erase (0, q) := by
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_antidiagonal.mpr (add_zero q)⟩
    intro hEq
    have := congrArg Prod.fst hEq; dsimp at this; omega
  rw [← Finset.add_sum_erase _ _ hmem0, ← Finset.add_sum_erase _ _ hmemq]
  have hrest : ∑ x ∈ ((Finset.antidiagonal q).erase (0, q)).erase (q, 0),
      ((1 + C a * X ^ q) ^ t).coeff x.1 * Q.coeff x.2 = 0 := by
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    have hneq : x ≠ (q, 0) := (Finset.mem_erase.mp hx).1
    have hne0 : x ≠ (0, q) := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
    have hsum : x.1 + x.2 = q :=
      Finset.mem_antidiagonal.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).2
    have hx1_pos : 0 < x.1 := by
      by_contra hle; apply hne0
      have hx1 : x.1 = 0 := by omega
      exact Prod.ext hx1 (by omega)
    have hx1_lt : x.1 < q := by
      by_contra hge; apply hneq
      have hx1 : x.1 = q := by omega
      exact Prod.ext hx1 (by omega)
    rw [hmid x.1 hx1_pos hx1_lt, zero_mul]
  rw [hrest, add_zero, h0, one_mul, hqt, hQ0, mul_one]

/-- Helper: factor out the highest power of prime `p` dividing a positive natural number `ν`. -/
private lemma exists_prime_pow_mul_not_dvd (p : ℕ) (hp : p.Prime) :
    ∀ ν : ℕ, 0 < ν → ∃ k ν' : ℕ, ν = p ^ k * ν' ∧ ¬ p ∣ ν' := by
  intro ν
  induction ν using Nat.strong_induction_on with
  | _ ν ih =>
    intro hpos
    by_cases hdvd : p ∣ ν
    · rcases hdvd with ⟨m, rfl⟩
      have hm_pos : 0 < m := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hpos
      have hm_lt : m < p * m := lt_mul_of_one_lt_left hm_pos hp.one_lt
      obtain ⟨k, ν', hm_eq, hndvd⟩ := ih m hm_lt hm_pos
      refine ⟨k + 1, ν', ?_, hndvd⟩
      rw [pow_succ', mul_assoc, ← hm_eq]
    · exact ⟨0, ν, by simp, hdvd⟩

/-- **Theorem 4.3 (`λ`-Superdimension Equivalence with `(WB_core)`)**
(`results/half-spin-oddp-gauss-reduction.md` §4, `57de803`):
for an odd prime `p`, `1 ≤ m`, `nPos + nNeg = m` with `Even nNeg`, `ε = (-1)^(m + 1)` in `ZMod p`,
and `P = (1 + X)^nPos * (1 - X)^nNeg ∈ (ZMod p)[X]` satisfying the quiet-species degree-1 identity
`P.coeff 1 = ε * m`, the following four properties are equivalent:
1. `(nPos : ℤ) - (nNeg : ℤ) = (-1 : ℤ)^(m + 1) * m` (signed count matches `sdim(J_m)` in `ℤ`);
2. `P = (1 + C ε * X)^m` (pure `λ`-superdimension polynomial);
3. `P.eval ε ≠ 0` (non-vanishing at `ε`);
4. `∀ j ≥ 1, 2 * p^j ≤ m → P.coeff (p^j) = ε * (m / p^j % p)` (the `(WB_core)` condition). -/
theorem lambda_sdim_iff_wb_core (p : ℕ) [Fact p.Prime] (hp_odd : Odd p)
    {m nPos nNeg : ℕ} (hsum : nPos + nNeg = m) (heven : Even nNeg)
    (h1 : (((1 + X : (ZMod p)[X]) ^ nPos * (1 - X) ^ nNeg).coeff 1) =
      (-1 : ZMod p) ^ (m + 1) * (m : ZMod p)) :
    let ε : ZMod p := (-1 : ZMod p) ^ (m + 1)
    let P : (ZMod p)[X] := (1 + X) ^ nPos * (1 - X) ^ nNeg
    (((nPos : ℤ) - (nNeg : ℤ) = (-1 : ℤ) ^ (m + 1) * (m : ℤ)) ↔ P = (1 + C ε * X) ^ m) ∧
    (P = (1 + C ε * X) ^ m ↔ P.eval ε ≠ 0) ∧
    (P = (1 + C ε * X) ^ m ↔
      ∀ j : ℕ, 1 ≤ j → 2 * p ^ j ≤ m → P.coeff (p ^ j) = ε * ((m / p ^ j % p : ℕ) : ZMod p)) := by
  have hp : p.Prime := Fact.out
  have h2 : (2 : ZMod p) ≠ 0 := two_ne_zero_zmod p hp_odd
  dsimp only
  set ε : ZMod p := (-1 : ZMod p) ^ (m + 1)
  set P : (ZMod p)[X] := (1 + X) ^ nPos * (1 - X) ^ nNeg
  have hε_sq : ε * ε = 1 := by
    dsimp only [ε]; rw [← pow_add, ← two_mul, pow_mul]; norm_num
  have hε_ne : ε ≠ 0 := fun h0 ↦ by rw [h0, zero_mul] at hε_sq; exact zero_ne_one hε_sq
  have h12 : ((nPos : ℤ) - (nNeg : ℤ) = (-1 : ℤ) ^ (m + 1) * (m : ℤ)) →
      P = (1 + C ε * X) ^ m := by
    intro hZ
    by_cases hm_ev : Even m
    · have hsignZ : (-1 : ℤ) ^ (m + 1) = -1 := by
        rw [pow_succ, hm_ev.neg_one_pow]; norm_num
      have hsignP : ε = -1 := by
        dsimp only [ε]; rw [pow_succ, hm_ev.neg_one_pow]; norm_num
      rw [hsignZ, neg_one_mul] at hZ
      have hn0 : nPos = 0 := by omega
      have hnm : nNeg = m := by omega
      simp only [P, hn0, hnm, pow_zero, one_mul, hsignP, map_neg, map_one, neg_one_mul]
      rw [sub_eq_add_neg]
    · have hm_odd : Odd m := Nat.not_even_iff_odd.mp hm_ev
      have hsignZ : (-1 : ℤ) ^ (m + 1) = 1 := by
        rw [pow_succ, hm_odd.neg_one_pow]; norm_num
      have hsignP : ε = 1 := by
        dsimp only [ε]; rw [pow_succ, hm_odd.neg_one_pow]; norm_num
      rw [hsignZ, one_mul] at hZ
      have hn0 : nNeg = 0 := by omega
      have hnm : nPos = m := by omega
      simp only [P, hn0, hnm, pow_zero, mul_one, hsignP, map_one, one_mul]
  have h23 : P = (1 + C ε * X) ^ m → P.eval ε ≠ 0 := by
    intro hP
    rw [hP, eval_pow, eval_add, eval_one, eval_mul, eval_C, eval_X, hε_sq]
    have h11 : (1 : ZMod p) + 1 = 2 := by norm_num
    rw [h11]
    exact pow_ne_zero m h2
  have h31 : P.eval ε ≠ 0 → (nPos : ℤ) - (nNeg : ℤ) = (-1 : ℤ) ^ (m + 1) * (m : ℤ) := by
    intro hne
    by_cases hm_ev : Even m
    · have hsignP : ε = -1 := by
        dsimp only [ε]; rw [pow_succ, hm_ev.neg_one_pow]; norm_num
      have hsignZ : (-1 : ℤ) ^ (m + 1) = -1 := by
        rw [pow_succ, hm_ev.neg_one_pow]; norm_num
      have hn0 : nPos = 0 := by
        by_contra hpos
        have hval : P.eval ε = 0 := by
          simp only [P, hsignP, eval_mul, eval_pow, eval_add, eval_one, eval_X, add_neg_cancel,
            zero_pow hpos, zero_mul]
        exact hne hval
      rw [hsignZ]; omega
    · have hm_odd : Odd m := Nat.not_even_iff_odd.mp hm_ev
      have hsignP : ε = 1 := by
        dsimp only [ε]; rw [pow_succ, hm_odd.neg_one_pow]; norm_num
      have hsignZ : (-1 : ℤ) ^ (m + 1) = 1 := by
        rw [pow_succ, hm_odd.neg_one_pow]; norm_num
      have hn0 : nNeg = 0 := by
        by_contra hpos
        have hval : P.eval ε = 0 := by
          simp only [P, hsignP, eval_mul, eval_pow, eval_sub, eval_one, eval_X, sub_self,
            zero_pow hpos, mul_zero]
        exact hne hval
      rw [hsignZ]; omega
  have h24 : P = (1 + C ε * X) ^ m →
      ∀ j : ℕ, 1 ≤ j → 2 * p ^ j ≤ m → P.coeff (p ^ j) = ε * ((m / p ^ j % p : ℕ) : ZMod p) := by
    intro hP j _ _
    rw [hP, coeff_one_add_C_mul_X_pow, choose_prime_pow_zmod]
    have hpow_odd : Odd (p ^ j) := hp_odd.pow
    have hε_pow : ε ^ (p ^ j) = ε := by
      rcases hpow_odd with ⟨r, hr⟩
      rw [hr, pow_succ, pow_mul, sq, hε_sq, one_pow, one_mul]
    rw [hε_pow]
  have h41 : (∀ j : ℕ, 1 ≤ j → 2 * p ^ j ≤ m →
        P.coeff (p ^ j) = ε * ((m / p ^ j % p : ℕ) : ZMod p)) →
      (nPos : ℤ) - (nNeg : ℤ) = (-1 : ℤ) ^ (m + 1) * (m : ℤ) := by
    intro hwb
    let ν : ℕ := if Even m then nPos else nNeg
    have hν_le : ν ≤ m := by dsimp only [ν]; split_ifs <;> omega
    have hν_even : Even ν := by
      dsimp only [ν]
      split_ifs with hm_ev
      · rcases hm_ev with ⟨r, hr⟩; rcases heven with ⟨s, hs⟩
        exact ⟨r - s, by omega⟩
      · exact heven
    have hP_fact : P = (1 + C ε * X) ^ (m - ν) * (1 - C ε * X) ^ ν := by
      dsimp only [ν, P]
      by_cases hm_ev : Even m
      · have hsignP : ε = -1 := by
          dsimp only [ε]; rw [pow_succ, hm_ev.neg_one_pow]; norm_num
        simp only [hm_ev, ↓reduceIte, hsignP, map_neg, map_one, neg_one_mul]
        have hsub : m - nPos = nNeg := by omega
        rw [hsub, sub_neg_eq_add, sub_eq_add_neg, mul_comm]
      · have hm_odd : Odd m := Nat.not_even_iff_odd.mp hm_ev
        have hsignP : ε = 1 := by
          dsimp only [ε]; rw [pow_succ, hm_odd.neg_one_pow]; norm_num
        simp only [hm_ev, ↓reduceIte, hsignP, map_one, one_mul]
        have hsub : m - nNeg = nPos := by omega
        rw [hsub]
    have hν0 : ν = 0 := by
      by_contra hν_ne
      obtain ⟨k, ν', hν_eq, hndvd⟩ := exists_prime_pow_mul_not_dvd p hp ν (Nat.pos_of_ne_zero hν_ne)
      have hν'_ne : ν' ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at hν_eq; exact hν_ne hν_eq
      have hν'_even : Even ν' := by
        by_contra hnot
        have hodd_prod : Odd (p ^ k * ν') := hp_odd.pow.mul (Nat.not_even_iff_odd.mp hnot)
        rw [← hν_eq] at hodd_prod
        exact Nat.not_even_iff_odd.mpr hodd_prod hν_even
      have hν'_ge2 : 2 ≤ ν' := by rcases hν'_even with ⟨s, hs⟩; omega
      have h2pk_le : 2 * p ^ k ≤ m := by
        calc 2 * p ^ k ≤ ν' * p ^ k := Nat.mul_le_mul_right _ hν'_ge2
          _ = ν := by rw [mul_comm, ← hν_eq]
          _ ≤ m := hν_le
      have hPk : P.coeff (p ^ k) = ε * ((m / p ^ k % p : ℕ) : ZMod p) := by
        by_cases hk0 : k = 0
        · subst hk0
          simp only [pow_zero, Nat.div_one]
          rw [h1, ZMod.natCast_mod]
        · exact hwb k (by omega) h2pk_le
      -- Polynomial identity `(1 + C ε * X)^ν * P = (1 - C ε * X)^ν * (1 + C ε * X)^m`.
      have hpoly_id : (1 + C ε * X) ^ ν * P = (1 - C ε * X) ^ ν * (1 + C ε * X) ^ m := by
        rw [hP_fact, ← mul_assoc, ← pow_add, Nat.add_sub_cancel' hν_le, mul_comm]
      have hpk_pos : 1 ≤ p ^ k := Nat.one_le_pow k p hp.pos
      have hε_pow : ε ^ (p ^ k) = ε := by
        rcases hp_odd.pow (n := k) with ⟨r, hr⟩
        rw [hr, pow_succ, pow_mul, sq, hε_sq, one_pow, one_mul]
      -- Frobenius reduction of `(1 + C ε * X)^(p^k * ν')` and `(1 - C ε * X)^(p^k * ν')`.
      have hfrob_pos : (1 + C ε * X : (ZMod p)[X]) ^ ν = (1 + C ε * X ^ (p ^ k)) ^ ν' := by
        rw [hν_eq, pow_mul, add_pow_char_pow, one_pow, mul_pow, ← C_pow, hε_pow]
      have hfrob_neg : (1 - C ε * X : (ZMod p)[X]) ^ ν = (1 + C (-ε) * X ^ (p ^ k)) ^ ν' := by
        rw [hν_eq, pow_mul, sub_eq_add_neg, add_pow_char_pow, one_pow]
        have hneg : -(C ε * X) = C (-ε) * X := by simp
        rw [hneg, mul_pow, ← C_pow]
        have hnege_pow : (-ε) ^ (p ^ k) = -ε := by
          rw [neg_pow, (hp_odd.pow (n := k)).neg_one_pow, hε_pow, neg_one_mul]
        rw [hnege_pow]
      have hP0 : P.coeff 0 = 1 := by
        simp only [P, coeff_zero_eq_eval_zero, eval_mul, eval_pow, eval_add, eval_sub,
          eval_one, eval_X, add_zero, sub_zero, one_pow, mul_one]
      have hQ0 : ((1 + C ε * X) ^ m).coeff 0 = 1 := by
        simp only [coeff_zero_eq_eval_zero, eval_pow, eval_add, eval_one, eval_mul, eval_C,
          eval_X, mul_zero, add_zero, one_pow]
      have hcoeff_eq := congrArg (fun f : (ZMod p)[X] ↦ f.coeff (p ^ k)) hpoly_id
      rw [hfrob_pos, hfrob_neg, coeff_mul_one_add_X_pow_q ε hpk_pos ν' P hP0,
        coeff_mul_one_add_X_pow_q (-ε) hpk_pos ν' _ hQ0, coeff_one_add_C_mul_X_pow,
        choose_prime_pow_zmod, hε_pow, hPk] at hcoeff_eq
      have h2νε : (2 : ZMod p) * (ν' : ZMod p) * ε = 0 := by
        have hsub : (ν' : ZMod p) * ε - (ν' : ZMod p) * (-ε) = 0 := by
          have := sub_eq_zero.mpr hcoeff_eq
          linear_combination this
        linear_combination hsub
      have hν'_zmod : (ν' : ZMod p) ≠ 0 := by
        rw [Ne, ZMod.natCast_eq_zero_iff]; exact hndvd
      exact absurd h2νε (mul_ne_zero (mul_ne_zero h2 hν'_zmod) hε_ne)
    -- `ν = 0` gives the exact signed count `(1)`!
    dsimp only [ν] at hν0
    by_cases hm_ev : Even m
    · simp only [hm_ev, ↓reduceIte] at hν0
      have hsignZ : (-1 : ℤ) ^ (m + 1) = -1 := by
        rw [pow_succ, hm_ev.neg_one_pow]; norm_num
      rw [hsignZ]; omega
    · simp only [hm_ev, ↓reduceIte] at hν0
      have hm_odd : Odd m := Nat.not_even_iff_odd.mp hm_ev
      have hsignZ : (-1 : ℤ) ^ (m + 1) = 1 := by
        rw [pow_succ, hm_odd.neg_one_pow]; norm_num
      rw [hsignZ]; omega
  exact ⟨⟨h12, fun hP ↦ h31 (h23 hP)⟩, ⟨h23, fun hne ↦ h12 (h31 hne)⟩,
    ⟨h24, fun hwb ↦ h12 (h41 hwb)⟩⟩

/-- **Corollary 4.4(a)** (`results/half-spin-oddp-gauss-reduction.md` §4, `57de803`):
for `m < 2 * p`, the degree-1 quiet-species condition `P.coeff 1 = (-1)^(m + 1) * m` alone forces
`P = (1 + C ((-1)^(m + 1)) * X)^m` (vacuous `(WB_core)`). -/
theorem lambda_sdim_of_lt_two_mul (p : ℕ) [Fact p.Prime] (hp_odd : Odd p)
    {m nPos nNeg : ℕ} (hsum : nPos + nNeg = m) (heven : Even nNeg) (hlt : m < 2 * p)
    (h1 : (((1 + X : (ZMod p)[X]) ^ nPos * (1 - X) ^ nNeg).coeff 1) =
      (-1 : ZMod p) ^ (m + 1) * (m : ZMod p)) :
    ((1 + X : (ZMod p)[X]) ^ nPos * (1 - X) ^ nNeg) =
      (1 + C ((-1 : ZMod p) ^ (m + 1)) * X) ^ m := by
  have hp : p.Prime := Fact.out
  refine (lambda_sdim_iff_wb_core p hp_odd hsum heven h1).2.2.mpr fun j hj hle ↦ ?_
  have hpow : p ≤ p ^ j := le_self_pow₀ hp.one_le (by omega)
  omega

/-- Superdimension of any unipotent endomorphism with uniform non-`p`-divisible block parity `ε`:
`sdim p f = (if ε = 0 then -1 else 1) * finrank K M` in `ZMod p`. -/
theorem sdim_of_hasParity {K M : Type*} [Field K] [AddCommGroup M] [Module K M]
    [FiniteDimensional K M] (p : ℕ) [Fact p.Prime] {f : Module.End K M} (hf : IsUnipotent f)
    {ε : ZMod 2} (hpar : HasParity p f ε) :
    sdim p f = (if ε = 0 then (-1 : ZMod p) else 1) * (finrank K M : ZMod p) := by
  have hsum_dim : (∑ c ∈ Finset.Icc 1 (finrank K M), blockCount f c * c) = finrank K M := by
    conv_rhs => rw [finrank_eq_sum_blockCount_of_isUnipotent hf]
    exact Finset.sum_congr rfl fun c _ ↦ mul_comm _ _
  rw [sdim]
  conv_rhs => rw [← hsum_dim]
  rw [Nat.cast_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  by_cases hdvd : p ∣ c
  · have hc0 : (c : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff c p).mpr hdvd
    simp [hc0]
  · by_cases hbc : blockCount f c = 0
    · simp [hbc]
    · have hce : (c : ZMod 2) = ε := hpar c hdvd hbc
      have hsign : (-1 : ZMod p) ^ (c + 1) = if ε = 0 then -1 else 1 := by
        rw [← hce]
        by_cases hev : Even c
        · have hz2 : (c : ZMod 2) = 0 :=
            (ZMod.natCast_eq_zero_iff c 2).mpr (even_iff_two_dvd.mp hev)
          simp only [hz2, ↓reduceIte, pow_succ, hev.neg_one_pow]; norm_num
        · have hodd : Odd c := Nat.not_even_iff_odd.mp hev
          have hz2 : (c : ZMod 2) ≠ 0 := by
            rw [Ne, ZMod.natCast_eq_zero_iff, ← even_iff_two_dvd]; exact hev
          simp only [hz2, ↓reduceIte, pow_succ, hodd.neg_one_pow]; norm_num
      rw [hsign, Nat.cast_mul]; ring

/-- **Corollary 4.4(b) (exterior-power parity ⇒ exact `sdim` and `(WB_core)`)**
(`results/half-spin-oddp-gauss-reduction.md` §4, `57de803`):
if `HasParity p (extMap r f) ((r + 1 : ℕ) : ZMod 2)` (the even-dimension parity law), then
`sdim p (extMap r f) = (-1)^r * C(dim M, r)` in `ZMod p`, and at `r = p^j` this gives
`sdim p (extMap (p^j) f) = - (dim M / p^j % p)` in `ZMod p`. -/
theorem sdim_extMap_of_hasParity {K M : Type*} [Field K] [AddCommGroup M] [Module K M]
    [FiniteDimensional K M] (p : ℕ) [Fact p.Prime] [CharP K p]
    {f : Module.End K M} (hf : IsUnipotent f) (r : ℕ)
    (hpar : HasParity p (extMap r f) ((r + 1 : ℕ) : ZMod 2)) :
    sdim p (extMap r f) = (-1 : ZMod p) ^ r * ((finrank K M).choose r : ZMod p) := by
  have hext_unip : IsUnipotent (extMap r f) := isUnipotent_extMap (K := K) p hf r
  rw [sdim_of_hasParity p hext_unip hpar, exteriorPower.finrank_eq]
  congr 1
  by_cases hrev : Even r
  · have hodd1 : Odd (r + 1) := hrev.add_one
    have hne0 : ((r + 1 : ℕ) : ZMod 2) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff, ← even_iff_two_dvd]
      exact Nat.not_even_iff_odd.mpr hodd1
    simp only [hne0, ↓reduceIte, hrev.neg_one_pow]
  · have hrodd : Odd r := Nat.not_even_iff_odd.mp hrev
    have hev1 : Even (r + 1) := hrodd.add_one
    have h0 : ((r + 1 : ℕ) : ZMod 2) = 0 :=
      (ZMod.natCast_eq_zero_iff _ 2).mpr (even_iff_two_dvd.mp hev1)
    simp only [h0, ↓reduceIte, hrodd.neg_one_pow]

/-- Odd-dimensional companion of `sdim_extMap_of_hasParity`: if every non-`p`-divisible block of
`Λ^r(f)` is odd (`HasParity p (extMap r f) 1`), then `sdim p (extMap r f) = C(dim M, r)` in
`ZMod p`. -/
theorem sdim_extMap_of_hasParity_odd {K M : Type*} [Field K] [AddCommGroup M] [Module K M]
    [FiniteDimensional K M] (p : ℕ) [Fact p.Prime] [CharP K p]
    {f : Module.End K M} (hf : IsUnipotent f) (r : ℕ)
    (hpar : HasParity p (extMap r f) 1) :
    sdim p (extMap r f) = ((finrank K M).choose r : ZMod p) := by
  have hext_unip : IsUnipotent (extMap r f) := isUnipotent_extMap (K := K) p hf r
  rw [sdim_of_hasParity p hext_unip hpar, exteriorPower.finrank_eq]
  simp

theorem wb_core_of_hasParity {K M : Type*} [Field K] [AddCommGroup M] [Module K M]
    [FiniteDimensional K M] (p : ℕ) [Fact p.Prime] [CharP K p] (hp_odd : Odd p)
    {f : Module.End K M} (hf : IsUnipotent f) (j : ℕ)
    (hpar : HasParity p (extMap (p ^ j) f) ((p ^ j + 1 : ℕ) : ZMod 2)) :
    sdim p (extMap (p ^ j) f) = -(((finrank K M / p ^ j % p : ℕ) : ZMod p)) := by
  rw [sdim_extMap_of_hasParity p hf (p ^ j) hpar, choose_prime_pow_zmod,
    (hp_odd.pow (n := j)).neg_one_pow, neg_one_mul]

/-- Alternating exterior-power superdimension formula:
`sdim p (extEven f) - sdim p (extOdd f) = ∑_{r=0}^{dim M} (-1)^r * sdim p (extMap r f)`. -/
theorem sdim_extEven_sub_extOdd {K M : Type*} [Field K] [AddCommGroup M] [Module K M]
    [FiniteDimensional K M] (p : ℕ) [Fact p.Prime] [CharP K p] {f : Module.End K M}
    (hf : IsUnipotent f) :
    sdim p (extEven f) - sdim p (extOdd f) =
      ∑ r ∈ Finset.range (finrank K M + 1), (-1 : ZMod p) ^ r * sdim p (extMap r f) := by
  classical
  rw [extEven, extOdd,
    sdim_piMap p (fun r : {r : Fin (finrank K M + 1) // Even r.1} ↦ extMap r.1.1 f)
      (fun r ↦ isUnipotent_extMap (K := K) p hf r.1.1),
    sdim_piMap p (fun r : {r : Fin (finrank K M + 1) // Odd r.1} ↦ extMap r.1.1 f)
      (fun r ↦ isUnipotent_extMap (K := K) p hf r.1.1)]
  have hsum_ev :
      (∑ r : {r : Fin (finrank K M + 1) // Even r.1}, sdim p (extMap r.1.1 f)) =
      ∑ r ∈ (Finset.range (finrank K M + 1)).filter Even, sdim p (extMap r f) := by
    refine Finset.sum_bij (fun r _ ↦ r.1.1)
      (fun r _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_range.mpr r.1.2, r.2⟩)
      (fun r₁ _ r₂ _ h ↦ Subtype.ext (Fin.ext h))
      (fun k hk ↦ ⟨⟨⟨k, Finset.mem_range.mp (Finset.mem_filter.mp hk).1⟩,
        (Finset.mem_filter.mp hk).2⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ ↦ rfl)
  have hsum_odd :
      (∑ r : {r : Fin (finrank K M + 1) // Odd r.1}, sdim p (extMap r.1.1 f)) =
      ∑ r ∈ (Finset.range (finrank K M + 1)).filter (fun k ↦ ¬ Even k), sdim p (extMap r f) := by
    refine Finset.sum_bij (fun r _ ↦ r.1.1)
      (fun r _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_range.mpr r.1.2,
        Nat.not_even_iff_odd.mpr r.2⟩)
      (fun r₁ _ r₂ _ h ↦ Subtype.ext (Fin.ext h))
      (fun k hk ↦ ⟨⟨⟨k, Finset.mem_range.mp (Finset.mem_filter.mp hk).1⟩,
        Nat.not_even_iff_odd.mp (Finset.mem_filter.mp hk).2⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ ↦ rfl)
  rw [hsum_ev, hsum_odd, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  by_cases hev : Even r
  · simp [hev, hev.neg_one_pow]
  · have hodd : Odd r := Nat.not_even_iff_odd.mp hev
    simp [hev, hodd.neg_one_pow]

/-- **Corollary 4.4(d) (Superdimension separation criterion)**
(`results/half-spin-oddp-gauss-reduction.md` §4, `57de803`):
if `sdim p (extEven f) ≠ sdim p (extOdd f)`, then `extEven f` and `extOdd f` are not conjugate. -/
theorem half_spin_sep_of_sdim_ne {K M : Type*} [Field K] [AddCommGroup M] [Module K M]
    [FiniteDimensional K M] (p : ℕ) {f : Module.End K M}
    (hne : sdim p (extEven f) ≠ sdim p (extOdd f)) :
    ¬ ∃ e : ExtEven K M ≃ₗ[K] ExtOdd K M, ∀ x, e (extEven f x) = extOdd f (e x) := by
  rintro ⟨e, he⟩
  exact hne (OddPBarrier.sdim_conj p (extEven f) (extOdd f) e he)

/-- **Corollary 4.4(d) (Pure `λ`-superdimension ⇒ half-spin separation)**:
for an odd prime `p`, if every exterior power `Λ^r(f)` (`r ≤ dim M`) satisfies
`sdim p (extMap r f) = (-1)^r * C(dim M, r)` in `ZMod p`, then
`sdim p (extEven f) - sdim p (extOdd f) = 2 ^ (dim M) ≠ 0`, so `Λ^ev(f) ≇ Λ^odd(f)`. -/
theorem half_spin_sep_of_sdim_extMap {K M : Type*} [Field K] [AddCommGroup M] [Module K M]
    [FiniteDimensional K M] (p : ℕ) [Fact p.Prime] [CharP K p] (hp_odd : Odd p)
    {f : Module.End K M} (hf : IsUnipotent f)
    (hsdim : ∀ r ≤ finrank K M,
      sdim p (extMap r f) = (-1 : ZMod p) ^ r * ((finrank K M).choose r : ZMod p)) :
    sdim p (extEven f) - sdim p (extOdd f) = (2 : ZMod p) ^ (finrank K M) ∧
    ¬ ∃ e : ExtEven K M ≃ₗ[K] ExtOdd K M, ∀ x, e (extEven f x) = extOdd f (e x) := by
  have hdiff : sdim p (extEven f) - sdim p (extOdd f) = (2 : ZMod p) ^ (finrank K M) := by
    rw [sdim_extEven_sub_extOdd p hf]
    have hsum : ∑ r ∈ Finset.range (finrank K M + 1), (-1 : ZMod p) ^ r * sdim p (extMap r f) =
        ∑ r ∈ Finset.range (finrank K M + 1), ((finrank K M).choose r : ZMod p) := by
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      have hle : r ≤ finrank K M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      rw [hsdim r hle, ← mul_assoc, ← pow_add, ← two_mul, pow_mul]
      norm_num
    rw [hsum, ← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow, Nat.cast_ofNat]
  refine ⟨hdiff, half_spin_sep_of_sdim_ne p ?_⟩
  intro hEq
  rw [hEq, sub_self] at hdiff
  exact pow_ne_zero (finrank K M) (two_ne_zero_zmod p hp_odd) hdiff.symm

/-- Wrong-parity mass `W(u, ε) = ∑ c * [u : J_c]` summed over block sizes `c` not divisible by `p`
whose parity differs from `ε : ZMod 2` (`results/half-spin-oddp-kgen-phi-dossier.md` §1 & §2(ii),
`25a6757`). -/
noncomputable def wrongParityMass {K M : Type*} [Field K] [AddCommGroup M] [Module K M]
    [FiniteDimensional K M] (p : ℕ) (u : Module.End K M) (ε : ZMod 2) : ℕ :=
  ∑ c ∈ (Finset.Icc 1 (finrank K M)).filter (fun c ↦ ¬ p ∣ c ∧ (c : ZMod 2) ≠ ε),
    blockCount u c * c

/-- Exact identity relating `sdim p u` and `wrongParityMass p u ε` for any unipotent endomorphism
`u` (`results/half-spin-oddp-kgen-phi-dossier.md` §2(ii), `25a6757`). -/
theorem sdim_eq_sub_two_mul_wrongParityMass {K M : Type*} [Field K] [AddCommGroup M] [Module K M]
    [FiniteDimensional K M] (p : ℕ) [Fact p.Prime] {u : Module.End K M} (hu : IsUnipotent u)
    (ε : ZMod 2) :
    let s : ZMod p := if ε = 0 then -1 else 1
    sdim p u = s * ((finrank K M : ZMod p) - 2 * (wrongParityMass p u ε : ZMod p)) := by
  dsimp only
  set s : ZMod p := if ε = 0 then -1 else 1
  have hdim : (finrank K M : ZMod p) =
      ∑ c ∈ Finset.Icc 1 (finrank K M), ((blockCount u c * c : ℕ) : ZMod p) := by
    rw [← Nat.cast_sum]
    congr 1
    conv_lhs => rw [finrank_eq_sum_blockCount_of_isUnipotent hu]
    exact Finset.sum_congr rfl fun c _ ↦ mul_comm _ _
  rw [sdim, wrongParityMass, hdim, Nat.cast_sum, Finset.sum_filter, Finset.mul_sum,
    ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  by_cases hdvd : p ∣ c
  · have hc0 : (c : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff c p).mpr hdvd
    simp [hdvd, hc0]
  · by_cases hpar : (c : ZMod 2) = ε
    · have hsign : (-1 : ZMod p) ^ (c + 1) = s := by
        dsimp only [s]; rw [← hpar]
        by_cases hev : Even c
        · have hz : (c : ZMod 2) = 0 :=
            (ZMod.natCast_eq_zero_iff c 2).mpr (even_iff_two_dvd.mp hev)
          simp only [hz, ↓reduceIte, pow_succ, hev.neg_one_pow]; norm_num
        · have hodd : Odd c := Nat.not_even_iff_odd.mp hev
          have hz : (c : ZMod 2) ≠ 0 := by
            rw [Ne, ZMod.natCast_eq_zero_iff, ← even_iff_two_dvd]; exact hev
          simp only [hz, ↓reduceIte, pow_succ, hodd.neg_one_pow]; norm_num
      have hcond : ¬ (¬ p ∣ c ∧ (c : ZMod 2) ≠ ε) := fun h ↦ h.2 hpar
      simp only [hcond, ↓reduceIte, mul_zero, sub_zero, hsign, Nat.cast_mul]
      ring
    · have hsign : (-1 : ZMod p) ^ (c + 1) = -s := by
        dsimp only [s]
        by_cases hε0 : ε = 0
        · simp only [hε0, ↓reduceIte, neg_neg]
          have hodd : Odd c := by
            rw [← Nat.not_even_iff_odd, even_iff_two_dvd, ← ZMod.natCast_eq_zero_iff]; rwa [← hε0]
          rw [pow_succ, hodd.neg_one_pow]; norm_num
        · have hε1 : ε = 1 := by
            have : ∀ x : ZMod 2, x ≠ 0 → x = 1 := by decide
            exact this ε hε0
          simp only [hε0, ↓reduceIte]
          have hev : Even c := by
            rw [even_iff_two_dvd, ← ZMod.natCast_eq_zero_iff]
            have : ∀ x : ZMod 2, x ≠ 1 → x = 0 := by decide
            exact this (c : ZMod 2) (hε1 ▸ hpar)
          rw [pow_succ, hev.neg_one_pow]; norm_num
      have hcond : ¬ p ∣ c ∧ (c : ZMod 2) ≠ ε := ⟨hdvd, hpar⟩
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hcond h), hsign, Nat.cast_mul]
      ring

/-- **Dossier §2(ii) (Wrong-parity mass equivalence)**
(`results/half-spin-oddp-kgen-phi-dossier.md` §2(ii), `25a6757`):
for any odd prime `p`, field `K` of characteristic `p`, and all `m r : ℕ` (both even and odd `m`),
`sdim p (Λ^r J_m) = (-1)^(r * (m - 1)) * C(m, r)` in `ZMod p` holds if and only if
`p ∣ wrongParityMass p (Λ^r J_m) ((r * (m - 1) + 1 : ℕ) : ZMod 2)`. -/
theorem kgen_phi_dossier_sec2_ii {K : Type*} [Field K] (p : ℕ) [Fact p.Prime] [CharP K p]
    (hp_odd : Odd p) (m r : ℕ) :
    sdim p (extMap r (jordanBlock K m)) =
      (-1 : ZMod p) ^ (r * (m - 1)) * (m.choose r : ZMod p) ↔
    p ∣ wrongParityMass p (extMap r (jordanBlock K m)) ((r * (m - 1) + 1 : ℕ) : ZMod 2) := by
  have h2 : (2 : ZMod p) ≠ 0 := two_ne_zero_zmod p hp_odd
  have hunip : IsUnipotent (extMap r (jordanBlock K m)) :=
    isUnipotent_extMap p (isUnipotent_jordanBlock K m) r
  have hdim : finrank K (⋀[K]^r (Fin m → K)) = m.choose r := by
    rw [exteriorPower.finrank_eq, Module.finrank_fin_fun]
  have hid := sdim_eq_sub_two_mul_wrongParityMass p hunip ((r * (m - 1) + 1 : ℕ) : ZMod 2)
  dsimp only at hid
  rw [hdim] at hid
  have hsign : (if ((r * (m - 1) + 1 : ℕ) : ZMod 2) = 0 then (-1 : ZMod p) else 1) =
      (-1 : ZMod p) ^ (r * (m - 1)) := by
    by_cases hev : Even (r * (m - 1))
    · have hne : ((r * (m - 1) + 1 : ℕ) : ZMod 2) ≠ 0 := by
        rw [Ne, ZMod.natCast_eq_zero_iff, ← even_iff_two_dvd]
        exact Nat.not_even_iff_odd.mpr hev.add_one
      simp only [hne, ↓reduceIte, hev.neg_one_pow]
    · have hodd : Odd (r * (m - 1)) := Nat.not_even_iff_odd.mp hev
      have h0 : ((r * (m - 1) + 1 : ℕ) : ZMod 2) = 0 :=
        (ZMod.natCast_eq_zero_iff _ 2).mpr (even_iff_two_dvd.mp hodd.add_one)
      simp only [h0, ↓reduceIte, hodd.neg_one_pow]
  rw [hsign] at hid
  rw [hid]
  have hsign_ne : (-1 : ZMod p) ^ (r * (m - 1)) ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
  constructor
  · intro hEq
    have hsub : (m.choose r : ZMod p) -
        2 * (wrongParityMass p (extMap r (jordanBlock K m))
          ((r * (m - 1) + 1 : ℕ) : ZMod 2) : ZMod p) = (m.choose r : ZMod p) :=
      mul_left_cancel₀ hsign_ne hEq
    have h2w : (2 : ZMod p) * (wrongParityMass p (extMap r (jordanBlock K m))
        ((r * (m - 1) + 1 : ℕ) : ZMod 2) : ZMod p) = 0 := by
      have := congrArg (fun x ↦ (m.choose r : ZMod p) - x) hsub
      simpa using this
    exact (ZMod.natCast_eq_zero_iff _ p).mp (mul_left_cancel₀ h2 (by simpa using h2w))
  · intro hdvd
    have hw0 : (wrongParityMass p (extMap r (jordanBlock K m))
        ((r * (m - 1) + 1 : ℕ) : ZMod 2) : ZMod p) = 0 :=
      (ZMod.natCast_eq_zero_iff _ p).mpr hdvd
    rw [hw0, mul_zero, sub_zero]

/-- Helper: decompose any `m ≥ 2` as `k * p ^ i + r` with `1 ≤ k < p` and `1 ≤ r ≤ p ^ i`. -/
private lemma exists_k_i_r_decomp (p : ℕ) (hp : 2 ≤ p) {m : ℕ} (hm : 2 ≤ m) :
    ∃ i k r : ℕ, 1 ≤ k ∧ k < p ∧ 1 ≤ r ∧ r ≤ p ^ i ∧ k * p ^ i + r = m := by
  have hex : ∃ i, m ≤ p ^ (i + 1) := by
    refine ⟨m, ?_⟩
    have h1 : m < 2 ^ m := Nat.lt_two_pow_self
    have h2 : 2 ^ m ≤ p ^ m := Nat.pow_le_pow_left hp m
    have h3 : p ^ m ≤ p ^ (m + 1) := Nat.pow_le_pow_right (by omega) (Nat.le_succ m)
    omega
  classical
  set i := Nat.find hex with hi_def
  have hi_le : m ≤ p ^ (i + 1) := Nat.find_spec hex
  have hi_gt : p ^ i < m := by
    cases hi0 : i with
    | zero => rw [pow_zero]; omega
    | succ j =>
      have hmin := Nat.find_min hex (m := j) (by omega)
      omega
  have hpi_pos : 0 < p ^ i := pow_pos (by omega) i
  let k := (m - 1) / p ^ i
  let r := m - k * p ^ i
  have hk1 : 1 ≤ k := (Nat.le_div_iff_mul_le hpi_pos).mpr (by rw [one_mul]; omega)
  have hkp : k < p := by
    rw [Nat.div_lt_iff_lt_mul hpi_pos]
    rw [pow_succ'] at hi_le
    omega
  have hdiv_mod := Nat.div_add_mod (m - 1) (p ^ i)
  have hmod_lt : (m - 1) % p ^ i < p ^ i := Nat.mod_lt _ hpi_pos
  have hkr : k * p ^ i ≤ m - 1 := by
    have : p ^ i * k ≤ m - 1 := Nat.mul_div_le (m - 1) (p ^ i)
    rwa [mul_comm] at this
  have hr1 : 1 ≤ r := by dsimp [r]; omega
  have hrle : r ≤ p ^ i := by
    dsimp [r, k]
    have h1 : p ^ i * ((m - 1) / p ^ i) + (m - 1) % p ^ i = m - 1 := hdiv_mod
    rw [mul_comm] at h1
    omega
  exact ⟨i, k, r, hk1, hkp, hr1, hrle, by dsimp [r]; omega⟩

/-- **Dossier §2(iii) (`(K_gen^Φ)` equivalence)**
(`results/half-spin-oddp-kgen-phi-dossier.md` §2(iii), `25a6757`):
for an odd prime `p`, `q : ℕ`, and any `Φ : ℕ → ℤ` with `Φ 0 = 0` and `Φ 1 = 1`,
`Φ m = (-1)^(m + 1) * m` for all `1 ≤ m ≤ q` if and only if the `(K_gen^Φ)` recursion
`Φ (k * p^i + r) - Φ (k * p^i - r) = 2 * (-1)^k * Φ r` holds for all `1 ≤ k < p`, `1 ≤ r ≤ p^i`
with `k * p^i + r ≤ q`. -/
theorem kgen_phi_dossier_sec2_iii_phi (p : ℕ) [Fact p.Prime] (hp_odd : Odd p) (q : ℕ)
    (Φ : ℕ → ℤ) (hΦ0 : Φ 0 = 0) (hΦ1 : Φ 1 = 1) :
    (∀ m, 1 ≤ m → m ≤ q → Φ m = (-1 : ℤ) ^ (m + 1) * (m : ℤ)) ↔
    (∀ i k r, 1 ≤ k → k < p → 1 ≤ r → r ≤ p ^ i → k * p ^ i + r ≤ q →
      Φ (k * p ^ i + r) - Φ (k * p ^ i - r) = 2 * (-1 : ℤ) ^ k * Φ r) := by
  have hp : p.Prime := Fact.out
  have hpow_odd : ∀ i, Odd (p ^ i) := fun i ↦ hp_odd.pow
  have hsign_mul : ∀ (k i : ℕ), (-1 : ℤ) ^ (k * p ^ i) = (-1 : ℤ) ^ k := fun k i ↦ by
    rw [mul_comm, pow_mul, (hpow_odd i).neg_one_pow]
  have hsign_sub : ∀ (k i r : ℕ), r ≤ k * p ^ i →
      (-1 : ℤ) ^ (k * p ^ i - r + 1) = (-1 : ℤ) ^ (k * p ^ i + r + 1) := fun k i r hle ↦ by
    have hpar : (k * p ^ i + r + 1) = (k * p ^ i - r + 1) + 2 * r := by omega
    conv_rhs => rw [hpar, pow_add, pow_mul]
    norm_num
  constructor
  · intro hΦ i k r hk1 _ hr1 hrle hqle
    have hr_le_kpi : r ≤ k * p ^ i := le_trans hrle (Nat.le_mul_of_pos_left _ (by omega))
    have h1 := hΦ (k * p ^ i + r) (by omega) hqle
    have h3 := hΦ r hr1 (by omega)
    have h2 : Φ (k * p ^ i - r) = (-1 : ℤ) ^ (k * p ^ i - r + 1) * ((k * p ^ i - r : ℕ) : ℤ) := by
      by_cases h0 : k * p ^ i - r = 0
      · rw [h0, hΦ0]; simp
      · exact hΦ (k * p ^ i - r) (by omega) (by omega)
    rw [h1, h2, h3, hsign_sub k i r hr_le_kpi]
    have hsign_eq : (-1 : ℤ) ^ (k * p ^ i + r + 1) = (-1 : ℤ) ^ k * (-1 : ℤ) ^ (r + 1) := by
      rw [add_assoc, pow_add, hsign_mul]
    rw [hsign_eq, Nat.cast_sub hr_le_kpi]
    push_cast; ring
  · intro hrec m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro hm1 hmq
      by_cases hm1_eq : m = 1
      · subst hm1_eq; simpa using hΦ1
      · obtain ⟨i, k, r, hk1, hkp, hr1, hrle, hEq⟩ :=
          exists_k_i_r_decomp p hp.two_le (m := m) (by omega)
        have hr_le_kpi : r ≤ k * p ^ i := le_trans hrle (Nat.le_mul_of_pos_left _ (by omega))
        have hstep := hrec i k r hk1 hkp hr1 hrle (by omega)
        rw [hEq] at hstep
        have hΦr : Φ r = (-1 : ℤ) ^ (r + 1) * (r : ℤ) := ih r (by omega) hr1 (by omega)
        have hΦm' : Φ (k * p ^ i - r) =
            (-1 : ℤ) ^ (k * p ^ i - r + 1) * ((k * p ^ i - r : ℕ) : ℤ) := by
          by_cases h0 : k * p ^ i - r = 0
          · rw [h0, hΦ0]; simp
          · exact ih (k * p ^ i - r) (by omega) (by omega) (by omega)
        have hsign_eq : (-1 : ℤ) ^ (k * p ^ i + r + 1) = (-1 : ℤ) ^ k * (-1 : ℤ) ^ (r + 1) := by
          rw [add_assoc, pow_add, hsign_mul]
        have hcast_m : (m : ℤ) = (k * p ^ i : ℕ) + (r : ℕ) := by rw [← hEq]; push_cast; rfl
        rw [hΦr, hΦm', hsign_sub k i r hr_le_kpi, hsign_eq, Nat.cast_sub hr_le_kpi] at hstep
        have hval := eq_add_of_sub_eq hstep
        rw [hval, ← hEq, hsign_eq]
        push_cast; ring

/-- **Dossier §2(iii) (H-free `(K_gen^sdim)` polynomial recursion equivalence)**
(`results/half-spin-oddp-kgen-phi-dossier.md` §2(iii), `25a6757`):
for an odd prime `p`, `q : ℕ`, and any `P : ℕ → (ZMod p)[X]` with `P 0 = 1` and `P 1 = 1 + X`,
`P m = (1 + C ((-1)^(m + 1)) * X) ^ m` for all `1 ≤ m ≤ q` if and only if the H-free recursion
`P (k * p^i + r) = P (k * p^i - r) * (P r).comp (C ((-1)^k) * X) ^ 2` holds for all
`1 ≤ k < p`, `1 ≤ r ≤ p^i` with `k * p^i + r ≤ q`. -/
theorem kgen_phi_dossier_sec2_iii_sdim (p : ℕ) [Fact p.Prime] (hp_odd : Odd p) (q : ℕ)
    (P : ℕ → (ZMod p)[X]) (hP0 : P 0 = 1) (hP1 : P 1 = 1 + X) :
    (∀ m, 1 ≤ m → m ≤ q → P m = (1 + C ((-1 : ZMod p) ^ (m + 1)) * X) ^ m) ↔
    (∀ i k r, 1 ≤ k → k < p → 1 ≤ r → r ≤ p ^ i → k * p ^ i + r ≤ q →
      P (k * p ^ i + r) = P (k * p ^ i - r) * (P r).comp (C ((-1 : ZMod p) ^ k) * X) ^ 2) := by
  have hp : p.Prime := Fact.out
  have hpow_odd : ∀ i, Odd (p ^ i) := fun i ↦ hp_odd.pow
  have hsign_mul : ∀ (k i : ℕ), (-1 : ZMod p) ^ (k * p ^ i) = (-1 : ZMod p) ^ k := fun k i ↦ by
    rw [mul_comm, pow_mul, (hpow_odd i).neg_one_pow]
  have hsign_sub : ∀ (k i r : ℕ), r ≤ k * p ^ i →
      (-1 : ZMod p) ^ (k * p ^ i - r + 1) = (-1 : ZMod p) ^ (k * p ^ i + r + 1) :=
    fun k i r hle ↦ by
      have hpar : (k * p ^ i + r + 1) = (k * p ^ i - r + 1) + 2 * r := by omega
      conv_rhs => rw [hpar, pow_add, pow_mul]
      norm_num
  have hcomp_lin : ∀ (k r : ℕ),
      ((1 + C ((-1 : ZMod p) ^ (r + 1)) * X) ^ r).comp (C ((-1 : ZMod p) ^ k) * X) =
        (1 + C ((-1 : ZMod p) ^ (k + r + 1)) * X) ^ r := fun k r ↦ by
    rw [pow_comp, add_comp, one_comp, mul_comp, C_comp, X_comp, ← mul_assoc, ← C_mul, ← pow_add,
      add_comm (r + 1) k, add_assoc]
  constructor
  · intro hP i k r hk1 _ hr1 hrle hqle
    have hr_le_kpi : r ≤ k * p ^ i := le_trans hrle (Nat.le_mul_of_pos_left _ (by omega))
    have h1 := hP (k * p ^ i + r) (by omega) hqle
    have h3 := hP r hr1 (by omega)
    have h2 : P (k * p ^ i - r) =
        (1 + C ((-1 : ZMod p) ^ (k * p ^ i - r + 1)) * X) ^ (k * p ^ i - r) := by
      by_cases h0 : k * p ^ i - r = 0
      · rw [h0, hP0, pow_zero]
      · exact hP (k * p ^ i - r) (by omega) (by omega)
    rw [h1, h2, h3, hsign_sub k i r hr_le_kpi, hcomp_lin, ← pow_mul]
    have hsign_eq : (-1 : ZMod p) ^ (k * p ^ i + r + 1) = (-1 : ZMod p) ^ (k + r + 1) := by
      rw [add_assoc, pow_add, hsign_mul, ← pow_add, add_assoc]
    rw [hsign_eq, ← pow_add]
    congr 1; omega
  · intro hrec m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro hm1 hmq
      by_cases hm1_eq : m = 1
      · subst hm1_eq; rw [hP1]; norm_num
      · obtain ⟨i, k, r, hk1, hkp, hr1, hrle, hEq⟩ :=
          exists_k_i_r_decomp p hp.two_le (m := m) (by omega)
        have hr_le_kpi : r ≤ k * p ^ i := le_trans hrle (Nat.le_mul_of_pos_left _ (by omega))
        have hstep := hrec i k r hk1 hkp hr1 hrle (by omega)
        rw [hEq] at hstep
        have hPr := ih r (by omega) hr1 (by omega)
        have hPm' : P (k * p ^ i - r) =
            (1 + C ((-1 : ZMod p) ^ (k * p ^ i - r + 1)) * X) ^ (k * p ^ i - r) := by
          by_cases h0 : k * p ^ i - r = 0
          · rw [h0, hP0, pow_zero]
          · exact ih (k * p ^ i - r) (by omega) (by omega) (by omega)
        rw [hstep, hPr, hPm', hsign_sub k i r hr_le_kpi, hcomp_lin, ← pow_mul]
        have hsign_eq : (-1 : ZMod p) ^ (k * p ^ i + r + 1) = (-1 : ZMod p) ^ (k + r + 1) := by
          rw [add_assoc, pow_add, hsign_mul, ← pow_add, add_assoc]
        rw [hsign_eq, ← pow_add, ← hEq, hsign_eq]
        congr 1; omega

/-- **Consequence C4 (Quiet-species survival from `(Λ-sdim)`)**
(`results/half-spin-oddp-quiet-referee.md` §3 C4, `4134ee2`):
for an odd prime `p`, ring `R` with reduction `π : R →+* ZMod p`, and any unipotent `f` on `M`
satisfying `(Λ-sdim)` (`sdim p (extMap r f) = (-1)^r * C(dim M, r)`), if values `a r : R` reduce
mod `p` to `sdim p (extMap r f)` (as holds for every quiet species, including `FPdim`), then
`π (∑_{r=0}^{dim M} (-1)^r a r) = 2^(dim M) ≠ 0` in `ZMod p`, so `∑_{r=0}^{dim M} (-1)^r a r ≠ 0`
in `R`. -/
theorem quiet_referee_C4_quiet_survival {K M R : Type*} [Field K] [AddCommGroup M] [Module K M]
    [FiniteDimensional K M] [CommRing R] (p : ℕ) [Fact p.Prime] [CharP K p] (hp_odd : Odd p)
    (π : R →+* ZMod p) {f : Module.End K M} (hf : IsUnipotent f)
    (hsdim : ∀ r ≤ finrank K M,
      sdim p (extMap r f) = (-1 : ZMod p) ^ r * ((finrank K M).choose r : ZMod p))
    (a : ℕ → R) (hquiet : ∀ r ≤ finrank K M, π (a r) = sdim p (extMap r f)) :
    π (∑ r ∈ Finset.range (finrank K M + 1), (-1 : R) ^ r * a r) =
        (2 : ZMod p) ^ (finrank K M) ∧
      (∑ r ∈ Finset.range (finrank K M + 1), (-1 : R) ^ r * a r) ≠ 0 := by
  have hpi : π (∑ r ∈ Finset.range (finrank K M + 1), (-1 : R) ^ r * a r) =
      (2 : ZMod p) ^ (finrank K M) := by
    rw [map_sum]
    have hsum : ∑ r ∈ Finset.range (finrank K M + 1), π ((-1 : R) ^ r * a r) =
        ∑ r ∈ Finset.range (finrank K M + 1), (-1 : ZMod p) ^ r * sdim p (extMap r f) := by
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      have hle : r ≤ finrank K M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      rw [map_mul, map_pow, map_neg, map_one, hquiet r hle]
    rw [hsum, ← sdim_extEven_sub_extOdd p hf]
    exact (half_spin_sep_of_sdim_extMap p hp_odd hf hsdim).1
  refine ⟨hpi, fun h0 ↦ ?_⟩
  rw [h0, map_zero] at hpi
  exact pow_ne_zero (finrank K M) (two_ne_zero_zmod p hp_odd) hpi.symm

/-- **Level-2 Polynomial Equivalence (`oddp-parity-note.md` §7 "Level 2, and every level",
`a392de0`)**: for an odd prime `p`, `m ≤ p^2`, `ε = (-1)^(m + 1)`, and nonnegative error exponents
`e₁ ≤ m`, `e₂ ≤ p^2 - m` divisible by `p` with `e₁ + e₂ ≤ p^2 - p`, let
`λ̄_m(t) = (1 + ε t)^(m - e₁) (1 - ε t)^e₁` and
`σ̄_m(t) = (1 - ε t)^(p^2 - m - e₂) (1 + ε t)^e₂` in `(ZMod p)[X]`. Then:
1. `(σ̄_m * λ̄_m(-X)).coeff p = 2 * ε * ((e₁ + e₂) / p : ZMod p)`, and
2. `(σ̄_m * λ̄_m(-X)).coeff p = 0 ↔ e₁ = 0 ∧ e₂ = 0`. -/
theorem parity_note_sec7_level2_equiv (p : ℕ) [Fact p.Prime] (hp_odd : Odd p)
    {m e₁ e₂ : ℕ} (hm : m ≤ p ^ 2) (he₁ : e₁ ≤ m) (he₂ : e₂ ≤ p ^ 2 - m)
    (hd₁ : p ∣ e₁) (hd₂ : p ∣ e₂) (hsum : e₁ + e₂ ≤ p ^ 2 - p) :
    let ε : ZMod p := (-1 : ZMod p) ^ (m + 1)
    let lamBar : (ZMod p)[X] := (1 + C ε * X) ^ (m - e₁) * (1 - C ε * X) ^ e₁
    let sigBar : (ZMod p)[X] := (1 - C ε * X) ^ (p ^ 2 - m - e₂) * (1 + C ε * X) ^ e₂
    (sigBar * lamBar.comp (-X)).coeff p = 2 * ε * (((e₁ + e₂) / p : ℕ) : ZMod p) ∧
    ((sigBar * lamBar.comp (-X)).coeff p = 0 ↔ e₁ = 0 ∧ e₂ = 0) := by
  intro ε lamBar sigBar
  have hp : p.Prime := Fact.out
  have hp_pos : 0 < p := hp.pos
  let K : ℕ := (e₁ + e₂) / p
  have hdvd : p ∣ e₁ + e₂ := dvd_add hd₁ hd₂
  have hKmul : e₁ + e₂ = p * K := (Nat.mul_div_cancel' hdvd).symm
  have hKlt : K < p := by
    have : p * K ≤ p * (p - 1) := by
      have : p * (p - 1) = p ^ 2 - p := by rw [Nat.mul_sub_left_distrib, mul_one, sq]
      omega
    exact Nat.lt_of_le_of_lt (Nat.le_of_mul_le_mul_left this hp_pos) (Nat.sub_lt hp_pos one_pos)
  have hprod : sigBar * lamBar.comp (-X) =
      (1 - C ε * X) ^ (p ^ 2 - (e₁ + e₂)) * (1 + C ε * X) ^ (e₁ + e₂) := by
    have hcomp : lamBar.comp (-X) = (1 - C ε * X) ^ (m - e₁) * (1 + C ε * X) ^ e₁ := by
      simp only [lamBar, mul_comp, pow_comp, add_comp, sub_comp, one_comp, C_comp, X_comp]
      ring
    rw [hcomp]
    have h1 : (p ^ 2 - m - e₂) + (m - e₁) = p ^ 2 - (e₁ + e₂) := by omega
    have h2 : e₂ + e₁ = e₁ + e₂ := add_comm e₂ e₁
    calc sigBar * ((1 - C ε * X) ^ (m - e₁) * (1 + C ε * X) ^ e₁)
        = ((1 - C ε * X) ^ (p ^ 2 - m - e₂) * (1 - C ε * X) ^ (m - e₁)) *
            ((1 + C ε * X) ^ e₂ * (1 + C ε * X) ^ e₁) := by dsimp only [sigBar]; ring
      _ = (1 - C ε * X) ^ (p ^ 2 - (e₁ + e₂)) * (1 + C ε * X) ^ (e₁ + e₂) := by
            rw [← pow_add, ← pow_add, h1, h2]
  have hεp : ε ^ p = ε := by
    dsimp only [ε]
    rw [← pow_mul, mul_comm, pow_mul, hp_odd.neg_one_pow]
  have hfrob_sub : (1 - C ε * X : (ZMod p)[X]) ^ p = 1 - C ε * X ^ p := by
    rw [sub_pow_char, one_pow, mul_pow, ← C_pow, hεp]
  have hfrob_add : (1 + C ε * X : (ZMod p)[X]) ^ p = 1 + C ε * X ^ p := by
    rw [add_pow_char, one_pow, mul_pow, ← C_pow, hεp]
  have hpow_sub : p ^ 2 - (e₁ + e₂) = p * (p - K) := by
    rw [hKmul, Nat.mul_sub_left_distrib, ← sq]
  have hpoly_frob : sigBar * lamBar.comp (-X) =
      ((1 - C ε * X) ^ (p - K) * (1 + C ε * X) ^ K).comp (X ^ p) := by
    rw [hprod, hpow_sub, hKmul, pow_mul, pow_mul, hfrob_sub, hfrob_add]
    simp only [mul_comp, pow_comp, add_comp, sub_comp, one_comp, C_comp, X_comp]
  have hcoeff_comp : ∀ (q : (ZMod p)[X]), (q.comp (X ^ p)).coeff p = q.coeff 1 := fun q ↦ by
    rw [Polynomial.comp_eq_sum_left, Polynomial.sum_def, Polynomial.finsetSum_coeff]
    have hmem : 1 ∈ q.support ∨ q.coeff 1 = 0 := by
      by_cases h0 : q.coeff 1 = 0
      · exact Or.inr h0
      · exact Or.inl (Polynomial.mem_support_iff.mpr h0)
    have hterm : ∀ i : ℕ, (C (q.coeff i) * (X ^ p) ^ i).coeff p =
        if i = 1 then q.coeff 1 else 0 := fun i ↦ by
      rw [← pow_mul, Polynomial.coeff_C_mul_X_pow]
      by_cases hi : i = 1
      · subst hi; simp
      · have hne : p ≠ p * i := fun hEq ↦ hi (by nlinarith)
        simp [hi, hne]
    simp_rw [hterm]
    rcases hmem with h1 | h0
    · rw [Finset.sum_ite_eq' q.support 1 (fun _ ↦ q.coeff 1), ite_eq_left h1]
    · rw [h0]; refine Finset.sum_eq_zero fun i _ ↦ by split_ifs <;> rfl
  have hcoeff_mul_one : ∀ (f g : (ZMod p)[X]),
      (f * g).coeff 1 = f.coeff 0 * g.coeff 1 + f.coeff 1 * g.coeff 0 := fun f g ↦ by
    rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_succ]; simp
  have hcoeff1 : ((1 - C ε * X) ^ (p - K) * (1 + C ε * X) ^ K).coeff 1 =
      2 * ε * (K : ZMod p) := by
    rw [hcoeff_mul_one]
    have hc0_sub : ((1 - C ε * X) ^ (p - K)).coeff 0 = 1 := by
      rw [Polynomial.coeff_zero_eq_eval_zero]; simp
    have hc0_add : ((1 + C ε * X) ^ K).coeff 0 = 1 := by
      rw [Polynomial.coeff_zero_eq_eval_zero]; simp
    have hc1_lin : ∀ (a : ZMod p) (n : ℕ), ((1 + C a * X) ^ n).coeff 1 = (n : ZMod p) * a := by
      intro a n
      induction n with
      | zero => simp [Polynomial.coeff_one]
      | succ n ih =>
        rw [pow_succ, hcoeff_mul_one]
        have h0 : ((1 + C a * X) ^ n).coeff 0 = 1 := by
          rw [Polynomial.coeff_zero_eq_eval_zero]; simp
        have h1 : (1 + C a * X).coeff 0 = 1 := by
          rw [Polynomial.coeff_zero_eq_eval_zero]; simp
        have h2 : (1 + C a * X).coeff 1 = a := by
          rw [Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_C_mul_X]
          simp
        rw [h0, h1, h2, ih, Nat.cast_add, Nat.cast_one]; ring
    have hc1_sub : ((1 - C ε * X) ^ (p - K)).coeff 1 = ((p - K : ℕ) : ZMod p) * (-ε) := by
      have heq : (1 - C ε * X : (ZMod p)[X]) = 1 + C (-ε) * X := by
        rw [map_neg, neg_mul, sub_eq_add_neg]
      rw [heq, hc1_lin]
    rw [hc0_sub, hc0_add, hc1_sub, hc1_lin, Nat.cast_sub hKlt.le, ZMod.natCast_self]
    ring
  have hcoeffp : (sigBar * lamBar.comp (-X)).coeff p = 2 * ε * (K : ZMod p) := by
    rw [hpoly_frob, hcoeff_comp, hcoeff1]
  refine ⟨hcoeffp, ?_⟩
  rw [hcoeffp]
  have h2ne : (2 : ZMod p) ≠ 0 := two_ne_zero_zmod p hp_odd
  have hεne : ε ≠ 0 := by
    dsimp only [ε]
    refine pow_ne_zero _ fun h ↦ ?_
    have h1 : (1 : ZMod p) = 0 := by simpa using congrArg Neg.neg h
    exact one_ne_zero h1
  constructor
  · intro h0
    have hK0_z : (K : ZMod p) = 0 := by
      rcases mul_eq_zero.mp h0 with h2ε | hK0
      · exact absurd h2ε (mul_ne_zero h2ne hεne)
      · exact hK0
    have hdvdK : p ∣ K := (ZMod.natCast_eq_zero_iff K p).mp hK0_z
    have hK0 : K = 0 := Nat.eq_zero_of_dvd_of_lt hdvdK hKlt
    have hsum0 : e₁ + e₂ = 0 := by rw [hKmul, hK0, mul_zero]
    exact ⟨by omega, by omega⟩
  · rintro ⟨rfl, rfl⟩
    have hK0 : K = 0 := by dsimp only [K]; simp
    rw [hK0, Nat.cast_zero, mul_zero]

end LambdaSdimAndWBCore

end OddPJordan
