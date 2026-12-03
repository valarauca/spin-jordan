module

public import OddPBarrier.ExteriorProd

set_option linter.style.header false

/-!
# Barrier B4 (Restriction Blindness / Q10) and Proposition 6.1

Formalizes **Barrier B4 / Q10** (`results/half-spin-oddp-n1-contra.md` §7.1, `632c10a`, verified in
`results/half-spin-oddp-n1-factcheck-contra.md` row 14, `632c10a`) and its complement
**Proposition 6.1** (`results/half-spin-oddp-n1-contra.md` §6.1, `632c10a`, verified in
`results/half-spin-oddp-n1-factcheck-contra.md` row 13, `632c10a`):

In characteristic `p` (prime), restricting a `K[C_{p^N}]`-module to the index-`p` subgroup
`H = ⟨u^p⟩` replaces the unipotent generator `f` by `f ^ p`:
* **Rank & block formulas for `f ^ p`**: `rankSeq (f ^ p) j = rankSeq f (p * j)`, so
  `(J_d)^p ≅ J_{⌈d/p⌉}^{⊕ r} ⊕ J_{⌊d/p⌋}^{⊕ (p - r)}` where `r = d % p`.
* **Barrier B4 (`barrier_B4_restriction_blind`)**: If a unipotent operator `f` has at least one
  Jordan block of size prime to `p` (`¬ InIp p f`), then `f ^ p` has an odd-size Jordan block,
  forcing `(extEven f) ^ p` and `(extOdd f) ^ p` (equivalently `extEven (f ^ p)` and
  `extOdd (f ^ p)`) to have identical Jordan types (`Res_H S⁺ ≅ Res_H S⁻`). Hence restriction to
  the index-`p` subgroup sees nothing whenever some block is prime to `p`.
* **Proposition 6.1 (`prop61_res_injective_on_Ip`, `prop61_halfSpin_iff_sameModIp`)**: Restriction
  to `H` is injective on `I_p` (on unipotent operators with the same non-`p`-divisible blocks,
  `blockCount (f ^ p) = blockCount (g ^ p)` forces `blockCount f = blockCount g`). Combined with
  B4, whenever `¬ InIp p f`, `S⁺ ≅ S⁻` if and only if `SameModIp p (extEven f) (extOdd f)`.
-/

@[expose] public section

namespace OddPBarrier

open Module SpinJordan

variable {K M N : Type*} [Field K] [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]

section ExteriorConjugacyAndPow

/-- `extMap r` is a monoid homomorphism on powers: `extMap r (f ^ k) = (extMap r f) ^ k`. -/
theorem extMap_pow (r : ℕ) (f : Module.End K M) (k : ℕ) :
    extMap r (f ^ k) = (extMap r f) ^ k := by
  induction k with
  | zero =>
    rw [pow_zero, pow_zero, extMap, Module.End.one_eq_id, exteriorPower.map_id]
    rfl
  | succ k ih =>
    rw [pow_succ, pow_succ, Module.End.mul_eq_comp, extMap, exteriorPower.map_comp,
      ← extMap, ← extMap, ih, Module.End.mul_eq_comp]

/-- `extEven (f ^ k) = (extEven f) ^ k`. -/
theorem extEven_pow [FiniteDimensional K M] (f : Module.End K M) (k : ℕ) :
    extEven (f ^ k) = (extEven f) ^ k := by
  induction k with
  | zero =>
    refine LinearMap.ext fun v ↦ funext fun r ↦ ?_
    change extMap r.1.1 (1 : Module.End K M) (v r) = v r
    rw [extMap, Module.End.one_eq_id, exteriorPower.map_id]
    rfl
  | succ k ih =>
    rw [pow_succ, pow_succ, ← ih]
    refine LinearMap.ext fun v ↦ funext fun r ↦ ?_
    change extMap r.1.1 (f ^ k * f) (v r) = extMap r.1.1 (f ^ k) (extMap r.1.1 f (v r))
    rw [Module.End.mul_eq_comp, extMap, exteriorPower.map_comp, LinearMap.comp_apply]
    rfl

/-- `extOdd (f ^ k) = (extOdd f) ^ k`. -/
theorem extOdd_pow [FiniteDimensional K M] (f : Module.End K M) (k : ℕ) :
    extOdd (f ^ k) = (extOdd f) ^ k := by
  induction k with
  | zero =>
    refine LinearMap.ext fun v ↦ funext fun r ↦ ?_
    change extMap r.1.1 (1 : Module.End K M) (v r) = v r
    rw [extMap, Module.End.one_eq_id, exteriorPower.map_id]
    rfl
  | succ k ih =>
    rw [pow_succ, pow_succ, ← ih]
    refine LinearMap.ext fun v ↦ funext fun r ↦ ?_
    change extMap r.1.1 (f ^ k * f) (v r) = extMap r.1.1 (f ^ k) (extMap r.1.1 f (v r))
    rw [Module.End.mul_eq_comp, extMap, exteriorPower.map_comp, LinearMap.comp_apply]
    rfl

/-- Conjugate endomorphisms induce exterior powers with identical `blockCount`. -/
theorem blockCount_extMap_conj [FiniteDimensional K M] [FiniteDimensional K N]
    {f : Module.End K M} {g : Module.End K N} (e : M ≃ₗ[K] N)
    (he : ∀ x, e (f x) = g (e x)) (r d : ℕ) :
    blockCount (extMap r f) d = blockCount (extMap r g) d := by
  let eExt : (⋀[K]^r M) ≃ₗ[K] (⋀[K]^r N) :=
    LinearEquiv.ofLinearMap (exteriorPower.map r e.toLinearMap)
      (exteriorPower.map r e.symm.toLinearMap)
      (by rw [← exteriorPower.map_comp, LinearEquiv.comp_coe, LinearEquiv.symm_trans_self,
        LinearEquiv.refl_toLinearMap, exteriorPower.map_id])
      (by rw [← exteriorPower.map_comp, LinearEquiv.comp_coe, LinearEquiv.self_trans_symm,
        LinearEquiv.refl_toLinearMap, exteriorPower.map_id])
  refine blockCount_conj' (extMap r f) (extMap r g) eExt (fun x ↦ ?_) d
  have hlin : (exteriorPower.map r e.toLinearMap).comp (extMap r f) =
      (extMap r g).comp (exteriorPower.map r e.toLinearMap) := by
    rw [extMap, extMap, ← exteriorPower.map_comp, ← exteriorPower.map_comp]
    congr 1
    exact LinearMap.ext he
  exact LinearMap.congr_fun hlin x

/-- Conjugate endomorphisms induce `extEven` with identical `blockCount`. -/
theorem blockCount_extEven_conj [FiniteDimensional K M] [FiniteDimensional K N]
    {f : Module.End K M} {g : Module.End K N} (e : M ≃ₗ[K] N)
    (he : ∀ x, e (f x) = g (e x)) (d : ℕ) :
    blockCount (extEven f) d = blockCount (extEven g) d := by
  rw [extEven, extEven, blockCount_piMap, blockCount_piMap]
  have hdim : finrank K M = finrank K N := e.finrank_eq
  let φ : {r : Fin (finrank K M + 1) // Even r.1} ≃
      {r : Fin (finrank K N + 1) // Even r.1} :=
    { toFun := fun r ↦ ⟨⟨r.1.1, by omega⟩, r.2⟩
      invFun := fun r ↦ ⟨⟨r.1.1, by omega⟩, r.2⟩
      left_inv := fun _ ↦ Subtype.ext (Fin.ext rfl)
      right_inv := fun _ ↦ Subtype.ext (Fin.ext rfl) }
  exact Fintype.sum_equiv φ _ _ fun r ↦ blockCount_extMap_conj e he r.1.1 d

/-- Conjugate endomorphisms induce `extOdd` with identical `blockCount`. -/
theorem blockCount_extOdd_conj [FiniteDimensional K M] [FiniteDimensional K N]
    {f : Module.End K M} {g : Module.End K N} (e : M ≃ₗ[K] N)
    (he : ∀ x, e (f x) = g (e x)) (d : ℕ) :
    blockCount (extOdd f) d = blockCount (extOdd g) d := by
  rw [extOdd, extOdd, blockCount_piMap, blockCount_piMap]
  have hdim : finrank K M = finrank K N := e.finrank_eq
  let φ : {r : Fin (finrank K M + 1) // Odd r.1} ≃
      {r : Fin (finrank K N + 1) // Odd r.1} :=
    { toFun := fun r ↦ ⟨⟨r.1.1, by omega⟩, r.2⟩
      invFun := fun r ↦ ⟨⟨r.1.1, by omega⟩, r.2⟩
      left_inv := fun _ ↦ Subtype.ext (Fin.ext rfl)
      right_inv := fun _ ↦ Subtype.ext (Fin.ext rfl) }
  exact Fintype.sum_equiv φ _ _ fun r ↦ blockCount_extMap_conj e he r.1.1 d

/-- Power of a unipotent endomorphism is unipotent (in characteristic `p`, `(f^p - 1)^m = 0`). -/
theorem isUnipotent_pow_prime (p : ℕ) [Fact p.Prime] [CharP K p]
    {f : Module.End K M} (hf : IsUnipotent f) : IsUnipotent (f ^ p) := by
  obtain ⟨m, hm⟩ := hf
  refine ⟨m, ?_⟩
  have hsub : f ^ p - 1 = (f - 1) ^ p := by
    simpa [pow_one] using (sub_one_pow_prime_pow p (e := 1) f).symm
  rw [hsub, ← pow_mul, mul_comm, pow_mul, hm, zero_pow (Fact.out : p.Prime).ne_zero]

end ExteriorConjugacyAndPow

section RestrictionFormulas

/-- In characteristic `p`, `rankSeq (f ^ p) j = rankSeq f (p * j)` for every endomorphism `f`. -/
theorem rankSeq_pow_prime (p : ℕ) [Fact p.Prime] [CharP K p] [FiniteDimensional K M]
    (f : Module.End K M) (j : ℕ) :
    rankSeq (f ^ p) j = rankSeq f (p * j) := by
  have hsub : f ^ p - 1 = (f - 1) ^ p := by
    simpa [pow_one] using (sub_one_pow_prime_pow p (e := 1) f).symm
  rw [rankSeq, rankSeq, hsub, ← pow_mul]

/-- In characteristic `p`, `rankSeq ((jordanBlock K d) ^ p) j = d - p * j`. -/
theorem rankSeq_jordanBlock_pow_prime (p : ℕ) [Fact p.Prime] [CharP K p] (d j : ℕ) :
    rankSeq ((jordanBlock K d) ^ p) j = d - p * j := by
  rw [rankSeq_pow_prime p, rankSeq_jordanBlock]

/-- Exact Jordan block decomposition of `(J_d)^p` in characteristic `p`:
for `k ≥ 1`, `(J_d)^p ≅ J_{q + 1}^{⊕ r} ⊕ J_q^{⊕ (p - r)}` where `q = d / p` and `r = d % p`. -/
theorem blockCount_jordanBlock_pow_prime (p : ℕ) [Fact p.Prime] [CharP K p] (d : ℕ)
    {k : ℕ} (hk : 1 ≤ k) :
    blockCount ((jordanBlock K d) ^ p) k =
      (if k = d / p + 1 then d % p else 0) + (if k = d / p then p - d % p else 0) := by
  rcases k with _ | m
  · omega
  have hp : p.Prime := Fact.out
  have hp_pos : 0 < p := hp.pos
  have hdiv : p * (d / p) + d % p = d := Nat.div_add_mod d p
  have hmod : d % p < p := Nat.mod_lt d hp_pos
  simp only [blockCount, Nat.add_sub_cancel, rankSeq_jordanBlock_pow_prime p]
  set q := d / p
  set r := d % p
  have hcases : m + 1 < q ∨ m + 1 = q ∨ m = q ∨ q < m := by omega
  rcases hcases with h1 | h2 | rfl | h4
  · have hpm2 : p * (m + 1 + 1) ≤ d := by
      have hmul : p * (m + 1 + 1) ≤ p * q := Nat.mul_le_mul_left p (by omega)
      omega
    have hpm1 : p * (m + 1) ≤ d := by
      have hmul : p * (m + 1) ≤ p * (m + 1 + 1) := Nat.mul_le_mul_left p (by omega)
      omega
    have h1eq : d - p * m - (d - p * (m + 1)) = p := by
      have : p * m + p = p * (m + 1) := by ring
      omega
    have h2eq : d - p * (m + 1) - (d - p * (m + 1 + 1)) = p := by
      have : p * (m + 1) + p = p * (m + 1 + 1) := by ring
      omega
    have hneq1 : m + 1 ≠ q + 1 := by omega
    have hneq2 : m + 1 ≠ q := by omega
    simp only [hneq1, hneq2, ↓reduceIte, add_zero]
    rw [h1eq, h2eq, Nat.sub_self]
  · rw [h2]
    have hneq1 : q ≠ q + 1 := by omega
    simp only [hneq1, ↓reduceIte, zero_add]
    have hpm : p * m + p = p * q := by rw [← h2]; ring
    have h1eq : d - p * m = p + r := by omega
    have h2eq : d - p * q = r := by omega
    have h3eq : d - p * (q + 1) = 0 := by
      have hlt : d < p * (q + 1) := by
        have : p * (q + 1) = p * q + p := by ring
        omega
      exact Nat.sub_eq_zero_of_le (le_of_lt hlt)
    rw [h1eq, h2eq, h3eq]
    omega
  · have hneq2 : q + 1 ≠ q := by omega
    simp only [hneq2, ↓reduceIte, add_zero]
    have h1eq : d - p * q = r := by omega
    have h2eq : d - p * (q + 1) = 0 := by
      have hlt : d < p * (q + 1) := by
        have : p * (q + 1) = p * q + p := by ring
        omega
      exact Nat.sub_eq_zero_of_le (le_of_lt hlt)
    have h3eq : d - p * (q + 1 + 1) = 0 := by
      have hlt : d < p * (q + 1 + 1) := by
        have : p * (q + 1 + 1) = p * q + p + p := by ring
        omega
      exact Nat.sub_eq_zero_of_le (le_of_lt hlt)
    rw [h1eq, h2eq, h3eq]
    omega
  · have hneq1 : m + 1 ≠ q + 1 := by omega
    have hneq2 : m + 1 ≠ q := by omega
    simp only [hneq1, hneq2, ↓reduceIte, add_zero]
    have hq1 : q + 1 ≤ m := by omega
    have hlt0 : d < p * m := by
      have hmul : p * (q + 1) ≤ p * m := Nat.mul_le_mul_left p hq1
      have : p * (q + 1) = p * q + p := by ring
      omega
    have hlt1 : d < p * (m + 1) := by
      have : p * m ≤ p * (m + 1) := Nat.mul_le_mul_left p (by omega)
      omega
    have hlt2 : d < p * (m + 1 + 1) := by
      have : p * m ≤ p * (m + 1 + 1) := Nat.mul_le_mul_left p (by omega)
      omega
    rw [Nat.sub_eq_zero_of_le (le_of_lt hlt0), Nat.sub_eq_zero_of_le (le_of_lt hlt1),
      Nat.sub_eq_zero_of_le (le_of_lt hlt2)]

/-- For a `p`-divisible block `J_{p * m}` (`m ≥ 1`), `(J_{p * m})^p ≅ J_m^{⊕ p}` in char `p`. -/
theorem blockCount_jordanBlock_mul_pow_prime (p : ℕ) [Fact p.Prime] [CharP K p]
    {d k : ℕ} (hd : p ∣ d) (hk : 1 ≤ k) :
    blockCount ((jordanBlock K d) ^ p) k = if d = p * k then p else 0 := by
  have hp : p.Prime := Fact.out
  rw [blockCount_jordanBlock_pow_prime p d hk]
  have hmod : d % p = 0 := Nat.mod_eq_zero_of_dvd hd
  rw [hmod, Nat.sub_zero]
  simp only [ite_self, zero_add]
  have hiff : k = d / p ↔ d = p * k := by
    constructor
    · intro h
      rw [h, Nat.mul_div_cancel' hd]
    · intro h
      rw [h, Nat.mul_div_cancel_left k hp.pos]
  simp only [hiff]

/-- If `¬ p ∣ d` in characteristic `p`, then `(J_d)^p` contains an odd-size Jordan block. -/
theorem exists_odd_block_jordanBlock_pow_prime (p : ℕ) [Fact p.Prime] [CharP K p]
    {d : ℕ} (hd : ¬ p ∣ d) :
    ∃ k : ℕ, Odd k ∧ 0 < blockCount ((jordanBlock K d) ^ p) k := by
  have hp : p.Prime := Fact.out
  have hr_pos : 0 < d % p := Nat.pos_of_ne_zero fun h ↦ hd (Nat.dvd_of_mod_eq_zero h)
  have hr_lt : d % p < p := Nat.mod_lt d hp.pos
  by_cases hq_odd : Odd (d / p)
  · have hq_pos : 1 ≤ d / p := by
      rcases hq_odd with ⟨m, hm⟩
      omega
    refine ⟨d / p, hq_odd, ?_⟩
    rw [blockCount_jordanBlock_pow_prime p d hq_pos]
    have hneq : d / p ≠ d / p + 1 := by omega
    simp only [hneq, ↓reduceIte, zero_add]
    omega
  · have hq_even : Even (d / p) := Nat.not_odd_iff_even.mp hq_odd
    have hq1_odd : Odd (d / p + 1) := hq_even.add_one
    refine ⟨d / p + 1, hq1_odd, ?_⟩
    rw [blockCount_jordanBlock_pow_prime p d (Nat.le_add_left 1 (d / p))]
    have hneq : d / p + 1 ≠ d / p := by omega
    simp only [hneq, ↓reduceIte, add_zero]
    exact hr_pos

/-- General formula for `blockCount (f ^ p) k` (`k ≥ 1`) in terms of the Jordan blocks of `f`. -/
theorem blockCount_pow_prime_eq_sum (p : ℕ) [Fact p.Prime] [CharP K p] [FiniteDimensional K M]
    {f : Module.End K M} (hf : IsUnipotent f) {B k : ℕ} (hB : finrank K M ≤ B) :
    blockCount (f ^ p) k =
      ∑ d ∈ Finset.Icc 1 B, blockCount f d * blockCount ((jordanBlock K d) ^ p) k := by
  classical
  obtain ⟨t, a, e, ha_pos, he, hcard⟩ := exists_piMap_jordanBlock hf
  let g : Module.End K (∀ j : Fin t, Fin (a j) → K) :=
    LinearMap.piMap fun j ↦ jordanBlock K (a j)
  have he_pow : ∀ x, e ((f ^ p) x) = (g ^ p) (e x) := by
    have hgen : ∀ n x, e ((f ^ n) x) = (g ^ n) (e x) := by
      intro n
      induction n with
      | zero => intro x; simp
      | succ n ih =>
        intro x
        rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, he, ih]
    exact hgen p
  have hg_pow : g ^ p = LinearMap.piMap fun j ↦ (jordanBlock K (a j)) ^ p := by
    have hgen : ∀ n, g ^ n = LinearMap.piMap fun j ↦ (jordanBlock K (a j)) ^ n := by
      intro n
      induction n with
      | zero =>
        refine LinearMap.ext fun v ↦ funext fun j ↦ ?_
        simp
      | succ n ih =>
        rw [pow_succ, ih]
        refine LinearMap.ext fun v ↦ funext fun j ↦ ?_
        simp [g, pow_succ, Module.End.mul_apply]
    exact hgen p
  rw [blockCount_conj' (f ^ p) (g ^ p) e he_pow k, hg_pow, blockCount_piMap]
  have ha_le : ∀ j : Fin t, a j ∈ Finset.Icc 1 B := fun j ↦ by
    rw [Finset.mem_Icc]
    refine ⟨ha_pos j, ?_⟩
    have hpos : 0 < blockCount f (a j) := by
      rw [hcard (a j) (ha_pos j)]
      exact Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, rfl⟩⟩
    have hle : a j ≤ finrank K M := by
      by_contra hgt
      have := blockCount_eq_zero_of_isUnipotent hf (by omega : finrank K M < a j)
      omega
    omega
  rw [← Finset.sum_fiberwise_of_maps_to (fun j _ ↦ ha_le j)]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hd_pos : 0 < d := (Finset.mem_Icc.mp hd).1
  rw [hcard d hd_pos]
  calc ∑ j ∈ Finset.univ.filter (fun j : Fin t ↦ a j = d), blockCount ((jordanBlock K (a j)) ^ p) k
      = ∑ _j ∈ Finset.univ.filter (fun j : Fin t ↦ a j = d),
          blockCount ((jordanBlock K d) ^ p) k := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [(Finset.mem_filter.mp hj).2]
    _ = (Finset.univ.filter (fun j : Fin t ↦ a j = d)).card *
          blockCount ((jordanBlock K d) ^ p) k := by
        rw [Finset.sum_const, smul_eq_mul]

end RestrictionFormulas

section Barriers

/-- **Barrier B4 (Restriction Blindness / Q10)** (`results/half-spin-oddp-n1-contra.md` §7.1,
`632c10a`, verified in `results/half-spin-oddp-n1-factcheck-contra.md` row 14, `632c10a`):
if a unipotent operator `f` over a field of prime characteristic `p` has at least one Jordan block
of size prime to `p` (`¬ InIp p f`), then restricting to the index-`p` subgroup (`f ↦ f ^ p`)
makes `Λ^ev` and `Λ^odd` have the exact same Jordan block counts:
`blockCount ((extEven f) ^ p) c = blockCount ((extOdd f) ^ p) c` for all `c`. -/
theorem barrier_B4_restriction_blind (p : ℕ) [Fact p.Prime] [CharP K p] [FiniteDimensional K M]
    {f : Module.End K M} (hf : IsUnipotent f) (hnot : ¬ InIp p f) (c : ℕ) :
    blockCount ((extEven f) ^ p) c = blockCount ((extOdd f) ^ p) c := by
  rw [← extEven_pow, ← extOdd_pow]
  have hex_d : ∃ d : ℕ, ¬ p ∣ d ∧ 0 < blockCount f d := by
    by_contra h
    push Not at h
    exact hnot fun d hd ↦ Nat.eq_zero_of_le_zero (h d hd)
  obtain ⟨d, hndvd, hpos_d⟩ := hex_d
  obtain ⟨k, hk_odd, hpos_k⟩ := exists_odd_block_jordanBlock_pow_prime (K := K) p hndvd
  have hpos_fp : 0 < blockCount (f ^ p) k := by
    rw [blockCount_pow_prime_eq_sum p hf le_rfl]
    have hd_pos : 1 ≤ d := by
      by_contra h0
      have : d = 0 := by omega
      subst this
      exact hndvd (dvd_zero p)
    have hd_le : d ≤ finrank K M := by
      by_contra hgt
      have := blockCount_eq_zero_of_isUnipotent hf (by omega : finrank K M < d)
      omega
    have hmem : d ∈ Finset.Icc 1 (finrank K M) := Finset.mem_Icc.mpr ⟨hd_pos, hd_le⟩
    have hle : blockCount f d * blockCount ((jordanBlock K d) ^ p) k ≤
        ∑ j ∈ Finset.Icc 1 (finrank K M),
          blockCount f j * blockCount ((jordanBlock K j) ^ p) k :=
      Finset.single_le_sum
        (f := fun j ↦ blockCount f j * blockCount ((jordanBlock K j) ^ p) k)
        (fun _ _ ↦ Nat.zero_le _) hmem
    have hprod : 0 < blockCount f d * blockCount ((jordanBlock K d) ^ p) k :=
      Nat.mul_pos hpos_d hpos_k
    omega
  have hfp_unip : IsUnipotent (f ^ p) := isUnipotent_pow_prime p hf
  obtain ⟨m, g, e, hg, he⟩ := exists_prodMap_jordanBlock_of_blockCount_pos hfp_unip hpos_fp
  let e' : M ≃ₗ[K] (Fin m → K) × (Fin k → K) := e.trans (LinearEquiv.prodComm K _ _)
  have he' : ∀ x, e' ((f ^ p) x) = LinearMap.prodMap g (jordanBlock K k) (e' x) := fun x ↦ by
    simp only [e', LinearEquiv.trans_apply, he x, LinearEquiv.prodComm_apply]
    rfl
  have hJk_unip : IsUnipotent (jordanBlock K k) := by
    refine ⟨k, ?_⟩
    rw [jordanBlock_sub_one]
    refine LinearMap.ext fun v ↦ funext fun i ↦ ?_
    rw [shift_pow_apply]
    simp [not_lt.mpr (by omega : k ≤ i.1 + k)]
  rw [blockCount_extEven_conj e' he' c, blockCount_extOdd_conj e' he' c]
  exact blockCount_extEven_prodMap_eq_extOdd_of_odd_finrank p hg hJk_unip
    (by rwa [finrank_fin_fun]) c

private lemma blockCount_pow_prime_split (p : ℕ) [Fact p.Prime] [CharP K p]
    {P : Type*} [AddCommGroup P] [Module K P] [FiniteDimensional K P]
    {h : Module.End K P} (hh : IsUnipotent h) {B k : ℕ}
    (hk : 1 ≤ k) (hPB : finrank K P ≤ B) (hpkB : p * k ≤ B) :
    blockCount (h ^ p) k =
      blockCount h (p * k) * p +
      ∑ d ∈ (Finset.Icc 1 B).filter (fun d ↦ ¬ p ∣ d),
        blockCount h d * blockCount ((jordanBlock K d) ^ p) k := by
  classical
  have hp : p.Prime := Fact.out
  rw [blockCount_pow_prime_eq_sum p hh hPB,
    ← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 B) (fun d ↦ p ∣ d)]
  congr 1
  have hmem : p * k ∈ (Finset.Icc 1 B).filter (fun d ↦ p ∣ d) := by
    rw [Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨?_, hpkB⟩, dvd_mul_right p k⟩
    have := hp.pos
    nlinarith
  rw [Finset.sum_eq_single (p * k)]
  · rw [blockCount_jordanBlock_mul_pow_prime p (dvd_mul_right p k) hk]
    simp
  · intro d hd hne
    have hdvd' : p ∣ d := (Finset.mem_filter.mp hd).2
    rw [blockCount_jordanBlock_mul_pow_prime p hdvd' hk]
    simp [hne]
  · intro hnot; exact absurd hmem hnot

/-- **Proposition 6.1 (Restriction is injective on `I_p`)**
(`results/half-spin-oddp-n1-contra.md` §6.1, `632c10a`, verified in
`results/half-spin-oddp-n1-factcheck-contra.md` row 13, `632c10a`):
if two unipotent operators `f` and `g` in characteristic `p` have the same non-`p`-divisible blocks
(`SameModIp p f g`) and identical `p`-th power Jordan types
(`blockCount (f ^ p) = blockCount (g ^ p)`),
then they have identical full Jordan types (`∀ c, blockCount f c = blockCount g c`). -/
theorem prop61_res_injective_on_Ip (p : ℕ) [Fact p.Prime] [CharP K p]
    [FiniteDimensional K M] [FiniteDimensional K N]
    {f : Module.End K M} {g : Module.End K N} (hf : IsUnipotent f) (hg : IsUnipotent g)
    (hsame : SameModIp p f g) (hpow : ∀ k, blockCount (f ^ p) k = blockCount (g ^ p) k)
    (c : ℕ) :
    blockCount f c = blockCount g c := by
  classical
  have hp : p.Prime := Fact.out
  by_cases hc0 : c = 0
  · subst hc0; simp [blockCount]
  by_cases hdvd : p ∣ c
  · obtain ⟨k, rfl⟩ := hdvd
    have hk : 1 ≤ k := by
      rcases k with _ | k
      · simp at hc0
      · omega
    let B := max (max (finrank K M) (finrank K N)) (p * k)
    have hf_eq := blockCount_pow_prime_split p hf hk
      (le_trans (le_max_left (finrank K M) (finrank K N)) (le_max_left _ (p * k)))
      (le_max_right _ (p * k))
    have hg_eq := blockCount_pow_prime_split p hg hk
      (le_trans (le_max_right (finrank K M) (finrank K N)) (le_max_left _ (p * k)))
      (le_max_right _ (p * k))
    have hrem :
        ∑ d ∈ (Finset.Icc 1 B).filter (fun d ↦ ¬ p ∣ d),
          blockCount f d * blockCount ((jordanBlock K d) ^ p) k =
        ∑ d ∈ (Finset.Icc 1 B).filter (fun d ↦ ¬ p ∣ d),
          blockCount g d * blockCount ((jordanBlock K d) ^ p) k := by
      refine Finset.sum_congr rfl fun d hd ↦ ?_
      rw [hsame d (Finset.mem_filter.mp hd).2]
    have heq := hpow k
    rw [hf_eq, hg_eq, hrem] at heq
    have hmul : blockCount f (p * k) * p = blockCount g (p * k) * p :=
      Nat.add_right_cancel heq
    exact Nat.eq_of_mul_eq_mul_right hp.pos hmul
  · exact hsame c hdvd

/-- **Proposition 6.1 Corollary (Semisimplification sees everything when `¬ InIp p f`)**
(`results/half-spin-oddp-n1-contra.md` §6.1, `632c10a`):
when a unipotent operator `f` has at least one Jordan block of size prime to `p` (`¬ InIp p f`),
`Λ^ev(f)` and `Λ^odd(f)` have the same full Jordan type if and only if they have the same image
in the semisimplification (`SameModIp p (extEven f) (extOdd f)`). -/
theorem prop61_halfSpin_iff_sameModIp (p : ℕ) [Fact p.Prime] [CharP K p] [FiniteDimensional K M]
    {f : Module.End K M} (hf : IsUnipotent f) (hnot : ¬ InIp p f) :
    (∀ c, blockCount (extEven f) c = blockCount (extOdd f) c) ↔
      SameModIp p (extEven f) (extOdd f) := by
  constructor
  · intro h c _
    exact h c
  · intro hsame c
    exact prop61_res_injective_on_Ip p (isUnipotent_extEven p hf) (isUnipotent_extOdd p hf) hsame
      (barrier_B4_restriction_blind p hf hnot) c

end Barriers

end OddPBarrier
