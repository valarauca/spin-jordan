module

public import JordanCore.Defs
public import JordanCore.Exterior
import JordanCore.Basic
import JordanCore.KrullSchmidt
import JordanCore.Restriction

set_option linter.style.header false

/-!
# Barrier B4 (Restriction Blindness / Q10) and Proposition 6.1

Formalizes **Barrier B4 / Q10** (`results/half-spin-oddp-n1-contra.md` §7.1) and the corollary
of **Proposition 6.1** (`JordanCore.prop61_res_injective_on_Ip`) on top of `JordanCore.Restriction`
and `JordanCore.Exterior`:
* `exists_odd_block_jordanBlock_pow_prime`: if `¬ p ∣ d`, `(J_d)^p` contains an odd-size block.
* `barrier_B4_restriction_blind`: if `¬ InIp p f`, then
  `blockCount ((extEven f) ^ p) c = blockCount ((extOdd f) ^ p) c` for all `c`.
* `prop61_halfSpin_iff_sameModIp`: when `¬ InIp p f`, full half-spin equality is equivalent to
  `SameModIp p (extEven f) (extOdd f)`.
-/

namespace OddPBarriers

open Module JordanCore

private lemma pow_prodMap_conj {K M A B : Type*} [Field K]
    [AddCommGroup M] [Module K M] [AddCommGroup A] [Module K A] [AddCommGroup B] [Module K B]
    {f : Module.End K M} {gA : Module.End K A} {gB : Module.End K B}
    (e : M ≃ₗ[K] A × B) (he : ∀ x, e (f x) = LinearMap.prodMap gA gB (e x)) :
    ∀ n x, e ((f ^ n) x) = LinearMap.prodMap (gA ^ n) (gB ^ n) (e x)
  | 0, _ => rfl
  | n + 1, x => by
    rw [pow_succ', Module.End.mul_apply, he, pow_prodMap_conj e he n]
    ext <;> simp [pow_succ']

public section

variable {K M : Type*} [Field K] [AddCommGroup M] [Module K M]

/-- If `¬ p ∣ d` in characteristic `p`, then `(J_d)^p` contains an odd-size Jordan block. -/
theorem exists_odd_block_jordanBlock_pow_prime (p : ℕ) [Fact p.Prime] [CharP K p]
    {d : ℕ} (hd : ¬ p ∣ d) :
    ∃ k : ℕ, Odd k ∧ 0 < blockCount ((jordanBlock K d) ^ p) k := by
  have hp : p.Prime := Fact.out
  have hr_pos : 0 < d % p := Nat.pos_of_ne_zero fun h ↦ hd (Nat.dvd_of_mod_eq_zero h)
  have hr_lt : d % p < p := Nat.mod_lt d hp.pos
  by_cases hq_odd : Odd (d / p)
  · have hq_pos : 1 ≤ d / p := by rcases hq_odd with ⟨m, hm⟩; omega
    refine ⟨d / p, hq_odd, ?_⟩
    rw [blockCount_jordanBlock_pow_prime p d hq_pos, if_neg (by omega), if_pos rfl, zero_add]
    omega
  · have hq1_odd : Odd (d / p + 1) := (Nat.not_odd_iff_even.mp hq_odd).add_one
    refine ⟨d / p + 1, hq1_odd, ?_⟩
    rw [blockCount_jordanBlock_pow_prime p d (Nat.le_add_left 1 (d / p)),
      if_pos rfl, if_neg (by omega), add_zero]
    exact hr_pos

/-- **Barrier B4 (Restriction Blindness / Q10)** (`results/half-spin-oddp-n1-contra.md` §7.1):
if a unipotent operator `f` over a field of characteristic `p` has at least one Jordan block of
size prime to `p` (`¬ InIp p f`), then restricting to the index-`p` subgroup (`f ↦ f ^ p`) forces
`Λ^ev` and `Λ^odd` to have identical Jordan types. -/
theorem barrier_B4_restriction_blind (p : ℕ) [Fact p.Prime] [CharP K p] [FiniteDimensional K M]
    {f : Module.End K M} (hf : IsUnipotent f) (hnot : ¬ InIp p f) (c : ℕ) :
    blockCount ((extEven f) ^ p) c = blockCount ((extOdd f) ^ p) c := by
  rw [extEven_pow, extOdd_pow]
  have hex_d : ∃ d : ℕ, ¬ p ∣ d ∧ 0 < blockCount f d := by
    by_contra h
    push_neg at h
    exact hnot fun d hd ↦ Nat.eq_zero_of_le_zero (h d hd)
  obtain ⟨d, hndvd, hpos_d⟩ := hex_d
  obtain ⟨k, hk_odd, hpos_k⟩ := exists_odd_block_jordanBlock_pow_prime (K := K) p hndvd
  obtain ⟨R₁, _, _, _, g₁, e₁, _, he₁⟩ := exists_prodMap_jordanBlock_of_blockCount_pos hf hpos_d
  have hpos_fp : 0 < blockCount (f ^ p) k := by
    rw [blockCount_conj (f ^ p) _ e₁ (pow_prodMap_conj e₁ he₁ p) k, blockCount_prodMap]
    omega
  obtain ⟨R, _, _, _, g, e, hg, he⟩ :=
    exists_prodMap_jordanBlock_of_blockCount_pos (isUnipotent_pow_prime p hf) hpos_fp
  let e' : M ≃ₗ[K] R × (Fin k → K) := e.trans (LinearEquiv.prodComm K _ _)
  have he' : ∀ x, e' ((f ^ p) x) = LinearMap.prodMap g (jordanBlock K k) (e' x) := fun x ↦ by
    simp only [e', LinearEquiv.trans_apply, he x, LinearEquiv.prodComm_apply]; rfl
  rw [blockCount_extEven_conj e' he' c, blockCount_extOdd_conj e' he' c]
  exact blockCount_extEven_prodMap_eq_extOdd_of_odd_finrank hg (isUnipotent_jordanBlock K k)
    (by rwa [finrank_fin_fun]) c

/-- **Proposition 6.1 Corollary (Semisimplification sees everything when `¬ InIp p f`)**
(`results/half-spin-oddp-n1-contra.md` §6.1):
when a unipotent operator `f` has at least one block of size prime to `p` (`¬ InIp p f`),
`Λ^ev(f)` and `Λ^odd(f)` have the same full Jordan type iff they agree modulo `I_p`. -/
theorem prop61_halfSpin_iff_sameModIp (p : ℕ) [Fact p.Prime] [CharP K p] [FiniteDimensional K M]
    {f : Module.End K M} (hf : IsUnipotent f) (hnot : ¬ InIp p f) :
    (∀ c, blockCount (extEven f) c = blockCount (extOdd f) c) ↔
      SameModIp p (extEven f) (extOdd f) :=
  ⟨fun h c _ ↦ h c, fun hsame c ↦
    prop61_res_injective_on_Ip p (isUnipotent_extEven hf) (isUnipotent_extOdd hf) hsame
      (barrier_B4_restriction_blind p hf hnot) c⟩

end

end OddPBarriers
