/-
Copyright (c) 2026 Spin-Jordan Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ForMathlib.LinearAlgebra.End.BottomLayer
import ForMathlib.LinearAlgebra.End.NilpotentHomology

/-!
# Power-Layer and Free-Nilpotent `AdditiveInvariant` Identities

Unconditional `[Ring R]` identities connecting `BottomLayer (N ^ m) q` to `BottomLayer N`,
together with the free-nilpotent `AdditiveInvariant` formula:

* `Module.End.BottomLayer.mapPowTopEquiv`: canonical top-layer identification
  `BottomLayer (BottomLayer.map (Commute.self_pow N m).eq q) (m - 1) ≃ₗ[R] BottomLayer N ((q + 1) * m - 1)`
  for any `1 ≤ m` (no nilpotency).
* `Module.AdditiveInvariant.bottomLayer_pow`: unconditional `[Ring R]` `AdditiveInvariant` formula
  for `BottomLayer (N ^ m) q` (`1 ≤ m`, no nilpotency).
* `Module.End.finrank_bottomLayer_pow`: `Module.finrank` specialization under
  `[HasRankNullity R]` and `Module.rank R M < Cardinal.aleph0` (no nilpotency).
* `Module.AdditiveInvariant.mul_bottomLayer_eq_of_isFreeNilpotent`:
  `q • μ.eval (BottomLayer N (q - 1)) = μ.eval M` for any `1 ≤ q` and `IsFreeNilpotent N q`
  over arbitrary `[Ring R]` (no `[Nontrivial R]`, no `[HasRankNullity R]`, no finiteness).
-/

namespace Module.End

open LinearMap

universe u v w

section PowerLayer

variable {R : Type u} [Ring R] {M : Type v} [AddCommGroup M] [Module R M]

/-- Ring-level canonical identification of the top (`m - 1`)-th bottom layer of `N` acting on
`BottomLayer (N ^ m) q` with `BottomLayer N ((q + 1) * m - 1)` for any `1 ≤ m` (no nilpotency). -/
noncomputable def BottomLayer.mapPowTopEquiv (N : Module.End R M) {m : ℕ} (hm : 1 ≤ m) (q : ℕ) :
    BottomLayer (BottomLayer.map (Commute.self_pow N m).eq q) (m - 1) ≃ₗ[R]
      BottomLayer N ((q + 1) * m - 1) := by
  let U : Submodule R M := ker N ⊓ range (N ^ ((q + 1) * m - 1))
  let Nq := BottomLayer.map (Commute.self_pow N m).eq q
  have hpow : ∀ k, (N ^ m) ^ k = N ^ (k * m) := fun k => by rw [← pow_mul, mul_comm]
  have hqm1 : (q + 1) * m - 1 + 1 = (q + 1) * m :=
    Nat.sub_add_cancel (Nat.mul_pos (Nat.succ_pos q) hm)
  have hker_le : ker N ≤ ker (N ^ m) := by
    simpa [pow_one] using (iterateKer N).mono hm
  have hUA : U ≤ ker (N ^ m) ⊓ range ((N ^ m) ^ q) := inf_le_inf hker_le
    (hpow q ▸ (iterateRange N).mono (by rw [Nat.succ_mul]; omega))
  have hNq_pow : Nq ^ (m - 1 + 1) = 0 := by
    rw [Nat.sub_add_cancel hm, BottomLayer.map_pow]
    exact BottomLayer.map_self_eq_zero (N ^ m) q
  let π := ((ker (N ^ m) ⊓ range ((N ^ m) ^ (q + 1))).submoduleOf
    (ker (N ^ m) ⊓ range ((N ^ m) ^ q))).mkQ
  let f : ↥U →ₗ[R] BottomLayer (N ^ m) q := π ∘ₗ Submodule.inclusion hUA
  have hker_f : ker f = (ker N ⊓ range (N ^ ((q + 1) * m - 1 + 1))).submoduleOf U := by
    ext ⟨x, hx⟩
    simp only [f, π, mem_ker, comp_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    change x ∈ ker (N ^ m) ⊓ range ((N ^ m) ^ (q + 1)) ↔
      x ∈ ker N ⊓ range (N ^ ((q + 1) * m - 1 + 1))
    rw [hqm1]
    exact ⟨fun hxB => ⟨hx.1, hpow (q + 1) ▸ hxB.2⟩,
      fun hx' => ⟨hker_le hx'.1, hpow (q + 1) ▸ hx'.2⟩⟩
  have hcomap := BottomLayer.comap_ker_inf_range_pow_map_pow N (m := m) (q := q) (t := m - 1)
    (by omega)
  have hrange_f : range f = range (Nq ^ (m - 1)) := by
    have hinf_eq : ker Nq ⊓ range (Nq ^ (m - 1)) = range (Nq ^ (m - 1)) :=
      inf_of_le_right fun _ ⟨z, hz⟩ => by
        rw [← hz, mem_ker, ← Module.End.mul_apply, ← pow_succ', hNq_pow, zero_apply]
    rw [← hinf_eq]
    ext z
    obtain ⟨⟨x, hxA⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ z
    have hmem : Submodule.Quotient.mk ⟨x, hxA⟩ ∈ ker Nq ⊓ range (Nq ^ (m - 1)) ↔
        x ∈ U ⊔ (ker (N ^ m) ⊓ range ((N ^ m) ^ (q + 1))) := by
      change (⟨x, hxA⟩ : ↥(ker (N ^ m) ⊓ range ((N ^ m) ^ q))) ∈
        (ker Nq ⊓ range (Nq ^ (m - 1))).comap π ↔ _
      rw [hcomap]
      change x ∈ (ker N ⊓ range (N ^ (q * m + (m - 1)))) ⊔
          (ker (N ^ (m - (m - 1))) ⊓ range (N ^ ((q + 1) * m - 1))) ⊔ _ ↔ _
      rw [show q * m + (m - 1) = (q + 1) * m - 1 by rw [Nat.succ_mul]; omega,
        show m - (m - 1) = 1 by omega, pow_one, sup_idem]
    rw [hmem]
    constructor
    · rintro ⟨⟨u, hu⟩, hfu⟩
      rw [show f ⟨u, hu⟩ = Submodule.Quotient.mk ⟨u, hUA hu⟩ from rfl, Submodule.Quotient.eq] at hfu
      have hsub : u - x ∈ ker (N ^ m) ⊓ range ((N ^ m) ^ (q + 1)) := hfu
      simpa [sub_add_cancel] using Submodule.add_mem_sup hu (neg_mem hsub)
    · intro hx
      rcases Submodule.mem_sup.mp hx with ⟨u, hu, b, hb, rfl⟩
      refine ⟨⟨u, hu⟩, ?_⟩
      rw [show f ⟨u, hu⟩ = Submodule.Quotient.mk ⟨u, hUA hu⟩ from rfl, Submodule.Quotient.eq]
      change u - (u + b) ∈ ker (N ^ m) ⊓ range ((N ^ m) ^ (q + 1))
      simpa using neg_mem hb
  exact (BottomLayer.equivRangeOfPowEqZero Nq hNq_pow).trans <|
    (LinearEquiv.ofEq _ _ hrange_f.symm).trans <|
      f.quotKerEquivRange.symm.trans (Submodule.quotEquivOfEq _ _ hker_f)

section Invariant

variable {α : Type w} [AddCommMonoid α] (μ : Module.AdditiveInvariant.{u, v, w} R α)

/-- Unconditional ring-level `AdditiveInvariant` formula for `BottomLayer (N ^ m) q` (`1 ≤ m`),
combining `bottomLayer_map_pow` (`j + 1 < m`) and `BottomLayer.mapPowTopEquiv` (`j = m - 1`). -/
theorem _root_.Module.AdditiveInvariant.bottomLayer_pow
    (N : Module.End R M) {m : ℕ} (hm : 1 ≤ m) (q : ℕ) :
    μ.eval (BottomLayer (N ^ m) q) =
      m • μ.eval (BottomLayer N ((q + 1) * m - 1)) +
      ∑ j ∈ Finset.range (m - 1),
        (j + 1) • (μ.eval (BottomLayer N ((q + 2) * m - j - 2)) +
          μ.eval (BottomLayer N (q * m + j))) := by
  let Nq := BottomLayer.map (Commute.self_pow N m).eq q
  have hNq : Nq ^ m = 0 := by
    rw [BottomLayer.map_pow]
    exact BottomLayer.map_self_eq_zero (N ^ m) q
  rw [← μ.sum_mul_bottomLayer_eq Nq hNq]
  conv_lhs => arg 1; rw [← Nat.sub_add_cancel hm]
  rw [Finset.sum_range_succ, add_comm, μ.map_equiv (BottomLayer.mapPowTopEquiv N hm q)]
  refine congrArg₂ (· + ·) (congrArg (· • _) (Nat.sub_add_cancel hm))
    (Finset.sum_congr rfl fun j hj => by
      rw [μ.bottomLayer_map_pow N (by have := Finset.mem_range.mp hj; omega)])

/-- Unconditional ring-level `AdditiveInvariant` formula for any `q`-free nilpotent endomorphism
(`1 ≤ q`): `q • μ.eval (BottomLayer N (q - 1)) = μ.eval M` (no `[Nontrivial R]`, no finiteness). -/
theorem _root_.Module.AdditiveInvariant.mul_bottomLayer_eq_of_isFreeNilpotent
    {N : Module.End R M} {q : ℕ} (hq : 1 ≤ q) (hfree : IsFreeNilpotent N q) :
    q • μ.eval (BottomLayer N (q - 1)) = μ.eval M := by
  rw [← μ.sum_mul_bottomLayer_eq N hfree.pow_eq_zero, Finset.sum_eq_single (q - 1)]
  · exact congrArg (· • _) (Nat.sub_add_cancel hq).symm
  · intro k hk hne
    have hlt : k < q - 1 := by have := Finset.mem_range.mp hk; omega
    have := ((isFreeNilpotent_iff_subsingleton_bottomLayer N q).mp hfree).2 k hlt
    rw [μ.map_subsingleton, smul_zero]
  · exact fun hnot => absurd (Finset.mem_range.mpr (by omega)) hnot

end Invariant

/-- Exact `finrank` formula for `BottomLayer (N ^ m) q` (`1 ≤ m`) over any `[Ring R]` with
`HasRankNullity` and `Module.rank R M < Cardinal.aleph0` (no nilpotency hypothesis). -/
theorem finrank_bottomLayer_pow [HasRankNullity.{v, u} R] (N : Module.End R M) {m : ℕ}
    (hm : 1 ≤ m) (q : ℕ) (hfin : Module.rank R M < Cardinal.aleph0) :
    Module.finrank R (BottomLayer (N ^ m) q) =
      m * Module.finrank R (BottomLayer N ((q + 1) * m - 1)) +
      ∑ j ∈ Finset.range (m - 1),
        (j + 1) * (Module.finrank R (BottomLayer N ((q + 2) * m - j - 2)) +
          Module.finrank R (BottomLayer N (q * m + j))) := by
  have hbot_lt : ∀ (T : Module.End R M) (k : ℕ), Module.rank R (BottomLayer T k) < Cardinal.aleph0 :=
    fun T k => lt_of_le_of_lt (le_trans (le_self_add.trans_eq (HasRankNullity.rank_quotient_add_rank _))
      (Submodule.rank_le _)) hfin
  have hrank := (Module.AdditiveInvariant.rank R).bottomLayer_pow N hm q
  simp only [Module.AdditiveInvariant.rank_eval] at hrank
  have hlt : _ < Cardinal.aleph0 := hrank ▸ hbot_lt (N ^ m) q
  have hnat := congrArg Cardinal.toNat hrank
  rw [Cardinal.toNat_add (lt_of_le_of_lt le_self_add hlt) (lt_of_le_of_lt le_add_self hlt),
    Cardinal.toNat_nsmul,
    Cardinal.toNat_sum_of_lt_aleph0 (lt_of_le_of_lt le_add_self hlt)] at hnat
  refine hnat.trans (congrArg _ (Finset.sum_congr rfl fun j _ => ?_))
  rw [Cardinal.toNat_nsmul, Cardinal.toNat_add (hbot_lt N _) (hbot_lt N _)]
  rfl

end PowerLayer

end Module.End
