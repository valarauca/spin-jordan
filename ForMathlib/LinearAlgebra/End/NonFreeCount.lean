/-
Copyright (c) 2026 Spin-Jordan Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ForMathlib.LinearAlgebra.End.BottomLayer
import ForMathlib.LinearAlgebra.End.NilpotentHomology

/-!
# Non-Free Jordan Block Counts, Exact Defect Identities, and Modular Uniqueness

This file combines `Module.AdditiveInvariant` and `Module.End.ShortExact` to prove exact additive
defect and quotient identities for the non-free block count `∑ k < n - 1, μ.eval (BottomLayer N k)`
over arbitrary rings `[Ring R]`, instantiating them for `Module.length`, `Module.rank`, and
`[HasRankNullity R]` `Module.finrank`, together with `[DivisionRing K]` modular uniqueness.
-/

namespace Module.End

open LinearMap

universe u v w

/-- Any left summand of an add-left-regular element in an `AddCommMonoid` is add-left-regular. -/
theorem isAddLeftRegular_of_add {α : Type*} [AddCommMonoid α] {a b : α}
    (h : IsAddLeftRegular (a + b)) : IsAddLeftRegular a := fun _ _ hxy => by
  dsimp only at hxy
  exact h (by dsimp only; rw [add_right_comm, hxy, add_right_comm])

/-- Number of non-free Jordan blocks of size `< n` measured by `Module.finrank`. -/
noncomputable def nonFreeCount (R : Type*) [Ring R] {M : Type*} [AddCommGroup M] [Module R M]
    (N : Module.End R M) (n : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (n - 1), Module.finrank R (BottomLayer N k)

section RingNonFreeCount

variable {R : Type u} [Ring R] {M A E B : Type v}
  [AddCommGroup M] [Module R M] [AddCommGroup A] [Module R A]
  [AddCommGroup E] [Module R E] [AddCommGroup B] [Module R B]
  {N_A : Module.End R A} {N_E : Module.End R E} {N_B : Module.End R B}

/-- Canonical identification `ker N_A ≃ₗ[R] ker N_E ⊓ range S.i`. -/
noncomputable def ShortExact.kerEquivInfRange (S : ShortExact N_A N_E N_B) :
    ↥(ker N_A) ≃ₗ[R] ↥(ker N_E ⊓ range S.i) :=
  LinearEquiv.ofBijective
    (S.i.restrict (p := ker N_A) (q := ker N_E ⊓ range S.i) fun a ha =>
      ⟨mapsTo_ker_pow S.intertwine_i 1 (by simpa using ha), ⟨a, rfl⟩⟩)
    ⟨fun _ _ h => Subtype.ext (S.injective_i (Subtype.ext_iff.mp h)),
     fun ⟨_, hker, a, ha⟩ => ⟨⟨a, mem_ker.mpr (S.injective_i (by
       rw [map_zero, ← comp_apply, S.intertwine_i, comp_apply, ha, mem_ker.mp hker]))⟩,
       Subtype.ext ha⟩⟩

section Additive

variable {α : Type w} [AddCommMonoid α] (μ : Module.AdditiveInvariant.{u, v, w} R α)

/-- Range-power step: `μ (range (N ^ s)) = μ (ker N ⊓ range (N ^ s)) + μ (range (N ^ (s + 1)))`. -/
theorem _root_.Module.AdditiveInvariant.range_pow_eq_add_ker_inf_range
    (N : Module.End R M) (s : ℕ) :
    μ.eval ↥(range (N ^ s)) =
      μ.eval ↥(ker N ⊓ range (N ^ s)) + μ.eval ↥(range (N ^ (s + 1))) :=
  μ.add_of_exact (Submodule.inclusion inf_le_right)
    (N.restrict (p := range (N ^ s)) (q := range (N ^ (s + 1))) fun _ ⟨x, hx⟩ =>
      ⟨x, by rw [pow_succ', Module.End.mul_apply, hx]⟩)
    (Submodule.inclusion_injective inf_le_right)
    (fun ⟨_, x, hx⟩ => ⟨⟨(N ^ s) x, ⟨x, rfl⟩⟩, Subtype.ext (by
      simpa [pow_succ', Module.End.mul_apply] using hx)⟩)
    fun x => by
      rw [Subtype.ext_iff]
      change N x.1 = 0 ↔ _
      exact ⟨fun h => ⟨⟨x.1, mem_ker.mpr h, x.2⟩, rfl⟩,
        fun ⟨y, hy⟩ => hy ▸ mem_ker.mp y.2.1⟩

/-- Second-difference identity relating `BottomLayer N s` to three consecutive `range (N ^ ·)`. -/
theorem _root_.Module.AdditiveInvariant.bottomLayer_add_two_nsmul_range_pow
    (N : Module.End R M) (s : ℕ) :
    μ.eval (BottomLayer N s) + 2 • μ.eval ↥(range (N ^ (s + 1))) =
      μ.eval ↥(range (N ^ s)) + μ.eval ↥(range (N ^ (s + 2))) := by
  have hb := μ.sum_Ico_bottomLayer_add N (Nat.le_succ s)
  rw [Nat.Ico_succ_singleton, Finset.sum_singleton] at hb
  rw [two_nsmul, μ.range_pow_eq_add_ker_inf_range N s, ← hb,
    μ.range_pow_eq_add_ker_inf_range N (s + 1)]
  ac_rfl

/-- Bottom-layer lower-bound telescoping over `[Ring R]` and arbitrary `AdditiveInvariant`. -/
theorem _root_.Module.AdditiveInvariant.sum_sub_mul_bottomLayer_add
    (N : Module.End R M) (t : ℕ) :
    (∑ k ∈ Finset.range t, (t - (k + 1)) • μ.eval (BottomLayer N k)) + μ.eval M =
      t • μ.eval ↥(ker N) + μ.eval ↥(range (N ^ t)) := by
  rw [← μ.sum_mul_bottomLayer_add_eq N t, ← add_assoc, ← add_assoc, ← Finset.sum_add_distrib]
  have hsum : ∑ k ∈ Finset.range t,
      ((t - (k + 1)) • μ.eval (BottomLayer N k) + (k + 1) • μ.eval (BottomLayer N k)) =
      t • ∑ k ∈ Finset.range t, μ.eval (BottomLayer N k) := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [← add_nsmul, Nat.sub_add_cancel (Finset.mem_range.mp hk)]
  rw [hsum, ← smul_add, μ.sum_bottomLayer_add_ker_inf_range N t]

/-- Sum of `μ.eval (BottomLayer N k)` over all non-free layers `k < n - 1`. -/
noncomputable def _root_.Module.AdditiveInvariant.nonFreeCount
    (N : Module.End R M) (n : ℕ) : α :=
  ∑ k ∈ Finset.range (n - 1), μ.eval (BottomLayer N k)

theorem _root_.Module.AdditiveInvariant.nonFreeCount_add_range_pow_sub_one_eq_ker
    (N : Module.End R M) {n : ℕ} (hN : N ^ n = 0) :
    μ.nonFreeCount N n + μ.eval ↥(range (N ^ (n - 1))) = μ.eval ↥(ker N) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have := subsingleton_of_pow_zero_eq_zero hN
    simp [Module.AdditiveInvariant.nonFreeCount, μ.map_subsingleton]
  · have hsum := μ.sum_bottomLayer_eq_ker N hN
    have hn' : n = (n - 1) + 1 := (Nat.sub_add_cancel hn).symm
    rw [hn', Finset.sum_range_succ] at hsum
    rw [Module.AdditiveInvariant.nonFreeCount,
      ← μ.map_equiv (BottomLayer.equivRangeOfPowEqZero N (hn' ▸ hN))]
    exact hsum

/-- Range-power additivity across a short exact sequence of intertwining endomorphisms. -/
theorem ShortExact.additiveInvariant_range_pow (S : ShortExact N_A N_E N_B) (j : ℕ) :
    μ.eval ↥(range (N_E ^ j)) =
      μ.eval ↥(range (N_E ^ j) ⊓ range S.i) + μ.eval ↥(range (N_B ^ j)) :=
  μ.add_of_exact (Submodule.inclusion inf_le_left)
    (S.q.restrict (mapsTo_range_pow S.intertwine_q j))
    (Submodule.inclusion_injective inf_le_left)
    (fun ⟨_, b, hb⟩ => by
      obtain ⟨e, rfl⟩ := S.surjective_q b
      exact ⟨⟨(N_E ^ j) e, ⟨e, rfl⟩⟩, Subtype.ext
        ((LinearMap.congr_fun (comp_pow_eq_pow_comp S.intertwine_q j) e).trans hb)⟩)
    (fun x => by
      rw [Subtype.ext_iff]
      change S.q x.1 = 0 ↔ _
      rw [← mem_ker, ← S.range_i_eq_ker_q]
      exact ⟨fun hx => ⟨⟨x.1, x.2, hx⟩, rfl⟩, fun ⟨y, hy⟩ => hy ▸ y.2.2⟩)

/-- Exact additive defect equality for `nonFreeCount` on a short exact sequence over `[Ring R]`. -/
theorem ShortExact.additiveInvariant_nonFreeCount_add_defect (S : ShortExact N_A N_E N_B)
    (hreg : IsAddLeftRegular (μ.eval E)) {n : ℕ} (hE : N_E ^ n = 0) :
    μ.nonFreeCount N_E n +
        μ.eval (↥(ker N_B) ⧸ ((ker N_E).map S.q).submoduleOf (ker N_B)) +
        μ.eval (↥(range (N_E ^ (n - 1)) ⊓ range S.i) ⧸
          ((range (N_A ^ (n - 1))).map S.i).submoduleOf _) =
      μ.nonFreeCount N_A n + μ.nonFreeCount N_B n := by
  have hkerE : μ.eval ↥(ker N_E) = μ.eval ↥(ker N_A) + μ.eval ↥((ker N_E).map S.q) :=
    μ.add_of_exact
      (S.i.restrict fun _ ha => by
        simpa [pow_one] using mapsTo_ker_pow S.intertwine_i 1 (by simpa using ha))
      (S.q.restrict fun _ hx => ⟨_, hx, rfl⟩)
      (fun _ _ h => Subtype.ext (S.injective_i (Subtype.ext_iff.mp h)))
      (fun ⟨_, x, hx, hxq⟩ => ⟨⟨x, hx⟩, Subtype.ext hxq⟩)
      (fun x => by
        rw [Subtype.ext_iff]
        change S.q x.1 = 0 ↔ _
        refine ⟨fun hx => ?_, fun ⟨a, ha⟩ => by
          rw [← congrArg Subtype.val ha]; exact S.q_apply_i a.1⟩
        have hx' : x.1 ∈ range S.i := S.range_i_eq_ker_q.symm ▸ mem_ker.mpr hx
        obtain ⟨a, ha⟩ := hx'
        refine ⟨⟨a, mem_ker.mpr (S.injective_i ?_)⟩, Subtype.ext ha⟩
        rw [map_zero, ← comp_apply, S.intertwine_i, comp_apply, ha, mem_ker.mp x.2])
  have hle_ker : (ker N_E).map S.q ≤ ker N_B := fun _ ⟨_, hx, hxq⟩ =>
    hxq ▸ by simpa [pow_one] using mapsTo_ker_pow S.intertwine_q 1 (by simpa using hx)
  have hkerB := μ.add_quotient_of_le hle_ker
  have hle_ran : (range (N_A ^ (n - 1))).map S.i ≤ range (N_E ^ (n - 1)) ⊓ range S.i :=
    fun _ ⟨x, hx, hxi⟩ => hxi ▸ ⟨mapsTo_range_pow S.intertwine_i (n - 1) hx, ⟨x, rfl⟩⟩
  have hmap_ran : μ.eval ↥((range (N_A ^ (n - 1))).map S.i) = μ.eval ↥(range (N_A ^ (n - 1))) :=
    (μ.map_equiv (Submodule.equivMapOfInjective S.i S.injective_i (range (N_A ^ (n - 1))))).symm
  have hranE := S.additiveInvariant_range_pow μ (n - 1)
  rw [μ.add_quotient_of_le hle_ran, hmap_ran] at hranE
  have hA := μ.nonFreeCount_add_range_pow_sub_one_eq_ker N_A (S.pow_eq_zero_left hE)
  have hEm := μ.nonFreeCount_add_range_pow_sub_one_eq_ker N_E hE
  have hB := μ.nonFreeCount_add_range_pow_sub_one_eq_ker N_B (S.pow_eq_zero_right hE)
  have hreg_ran : IsAddLeftRegular
      (μ.eval ↥(range (N_A ^ (n - 1))) + μ.eval ↥(range (N_B ^ (n - 1)))) := by
    have hE_eq : μ.eval E = (μ.eval ↥(range (N_A ^ (n - 1))) + μ.eval ↥(range (N_B ^ (n - 1)))) +
        (μ.eval (A ⧸ range (N_A ^ (n - 1))) + μ.eval (B ⧸ range (N_B ^ (n - 1)))) := by
      rw [μ.add_of_exact S.i S.q S.injective_i S.surjective_q S.exact,
        μ.add_quotient (range (N_A ^ (n - 1))), μ.add_quotient (range (N_B ^ (n - 1)))]
      abel
    exact isAddLeftRegular_of_add (hE_eq ▸ hreg)
  apply hreg_ran
  dsimp only
  trans (μ.nonFreeCount N_E n + μ.eval ↥(range (N_E ^ (n - 1)))) +
      μ.eval (↥(ker N_B) ⧸ ((ker N_E).map S.q).submoduleOf (ker N_B))
  · rw [hranE]
    abel
  · trans μ.eval ↥(ker N_A) + μ.eval ↥(ker N_B)
    · rw [hEm, hkerE, hkerB]
      abel
    · rw [← hA, ← hB]
      abel

/-- Exact quotient identity for `nonFreeCount` over `[Ring R]` and any `AdditiveInvariant`. -/
theorem ShortExact.additiveInvariant_nonFreeCount_quot_add (S : ShortExact N_A N_E N_B)
    (hreg : IsAddLeftRegular (μ.eval E)) {n : ℕ} (hE : N_E ^ n = 0) :
    μ.nonFreeCount N_B n +
        μ.eval (↥(range N_E ⊔ range S.i) ⧸ (range N_E).submoduleOf _) =
      μ.nonFreeCount N_E n + μ.eval ↥(range (N_E ^ (n - 1)) ⊓ range S.i) := by
  have hEm := μ.nonFreeCount_add_range_pow_sub_one_eq_ker N_E hE
  have hBm := μ.nonFreeCount_add_range_pow_sub_one_eq_ker N_B (S.pow_eq_zero_right hE)
  have hE_rn : μ.eval E = μ.eval ↥(ker N_E) + μ.eval ↥(range N_E) := by
    rw [μ.add_quotient (ker N_E), μ.map_equiv (LinearMap.quotKerEquivRange N_E)]
  have hB_rn : μ.eval B = μ.eval ↥(ker N_B) + μ.eval ↥(range N_B) := by
    rw [μ.add_quotient (ker N_B), μ.map_equiv (LinearMap.quotKerEquivRange N_B)]
  have hran1 : μ.eval ↥(range N_E) = μ.eval ↥(range N_E ⊓ range S.i) + μ.eval ↥(range N_B) := by
    have h := S.additiveInvariant_range_pow μ 1
    rw [pow_one, pow_one] at h
    exact h
  have hrann := S.additiveInvariant_range_pow μ (n - 1)
  have hiso : μ.eval ↥(range S.i) = μ.eval ↥(range N_E ⊓ range S.i) +
      μ.eval (↥(range N_E ⊔ range S.i) ⧸ (range N_E).submoduleOf _) := by
    rw [μ.add_quotient_of_le (inf_le_right : range N_E ⊓ range S.i ≤ range S.i)]
    congr 1
    have e1 := Submodule.quotEquivOfEq
      ((range N_E ⊓ range S.i).submoduleOf (range S.i))
      (Submodule.comap (range S.i).subtype (range S.i) ⊓
        Submodule.comap (range S.i).subtype (range N_E))
      (by ext ⟨x, hx⟩; simp [Submodule.submoduleOf])
    have e2 := LinearMap.quotientInfEquivSupQuotient (range S.i) (range N_E)
    have e3 : (↥(range S.i ⊔ range N_E) ⧸ (range N_E).submoduleOf (range S.i ⊔ range N_E)) ≃ₗ[R]
        (↥(range N_E ⊔ range S.i) ⧸ (range N_E).submoduleOf (range N_E ⊔ range S.i)) :=
      Submodule.subquotientEquivOfEq (sup_comm _ _) (by rw [sup_comm])
    exact μ.map_equiv ((e1.trans e2).trans e3)
  have hE_ex : μ.eval E = μ.eval ↥(range S.i) + μ.eval B := by
    rw [μ.add_of_exact S.i S.q S.injective_i S.surjective_q S.exact,
      μ.map_equiv (LinearEquiv.ofInjective S.i S.injective_i)]
  have hreg_c : IsAddLeftRegular (μ.eval ↥(range (N_B ^ (n - 1))) + μ.eval ↥(range N_E)) := by
    have hE_split : μ.eval E =
        (μ.eval ↥(range (N_B ^ (n - 1))) + μ.eval ↥(range N_E)) +
        (μ.nonFreeCount N_E n + μ.eval ↥(range (N_E ^ (n - 1)) ⊓ range S.i)) := by
      rw [hE_rn, ← hEm, hrann]
      abel
    exact isAddLeftRegular_of_add (hE_split ▸ hreg)
  apply hreg_c
  generalize hqS : μ.eval (↥(range N_E ⊔ range S.i) ⧸
    (range N_E).submoduleOf (range N_E ⊔ range S.i)) = qSup at hiso ⊢
  calc
    (μ.eval ↥(range (N_B ^ (n - 1))) + μ.eval ↥(range N_E)) + (μ.nonFreeCount N_B n + qSup)
        = μ.eval ↥(ker N_B) + μ.eval ↥(range S.i) + μ.eval ↥(range N_B) := by
          rw [← hBm, hran1, hiso]
          abel
    _ = μ.eval E := by
          rw [hE_ex, hB_rn]
          abel
    _ = (μ.eval ↥(range (N_B ^ (n - 1))) + μ.eval ↥(range N_E)) +
          (μ.nonFreeCount N_E n + μ.eval ↥(range (N_E ^ (n - 1)) ⊓ range S.i)) := by
          rw [hE_rn, ← hEm, hrann]
          abel

theorem ShortExact.additiveInvariant_range_pow_sub_one_inf_add_quot (S : ShortExact N_A N_E N_B)
    {n : ℕ} (hE : N_E ^ n = 0) :
    μ.eval ↥(range (N_E ^ (n - 1)) ⊓ range S.i) +
        μ.eval (↥(ker N_E ⊓ range S.i) ⧸ (range (N_E ^ (n - 1)) ⊓ range S.i).submoduleOf _) =
      μ.eval ↥(ker N_A) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have := subsingleton_of_pow_zero_eq_zero hE
    have := subsingleton_of_pow_zero_eq_zero (S.pow_eq_zero_left hE)
    simp [μ.map_subsingleton]
  · have hle : range (N_E ^ (n - 1)) ⊓ range S.i ≤ ker N_E ⊓ range S.i :=
      inf_le_inf_right _ fun _ ⟨y, hy⟩ => by
        rw [← hy, mem_ker, ← Module.End.mul_apply, ← pow_succ', Nat.sub_add_cancel hn,
          hE, zero_apply]
    exact (μ.add_quotient_of_le hle).symm.trans (μ.map_equiv S.kerEquivInfRange).symm

end Additive

theorem length_nonFreeCount_add_range_pow_sub_one (N : Module.End R M) {n : ℕ} (hN : N ^ n = 0) :
    (Module.AdditiveInvariant.length R).nonFreeCount N n +
        Module.length R ↥(range (N ^ (n - 1))) = Module.length R ↥(ker N) :=
  (Module.AdditiveInvariant.length R).nonFreeCount_add_range_pow_sub_one_eq_ker N hN

theorem ShortExact.length_nonFreeCount_le_add (S : ShortExact N_A N_E N_B)
    (hfin : Module.length R E ≠ ⊤) {n : ℕ} (hE : N_E ^ n = 0) :
    (Module.AdditiveInvariant.length R).nonFreeCount N_E n ≤
      (Module.AdditiveInvariant.length R).nonFreeCount N_A n +
        (Module.AdditiveInvariant.length R).nonFreeCount N_B n := by
  rw [← S.additiveInvariant_nonFreeCount_add_defect (Module.AdditiveInvariant.length R)
    (ENat.isAddLeftRegular_of_ne_top hfin) hE, add_assoc]
  exact le_self_add

theorem ShortExact.length_nonFreeCount_quot_add (S : ShortExact N_A N_E N_B)
    (hfin : Module.length R E ≠ ⊤) {n : ℕ} (hE : N_E ^ n = 0) :
    (Module.AdditiveInvariant.length R).nonFreeCount N_B n +
        Module.length R (↥(range N_E ⊔ range S.i) ⧸ (range N_E).submoduleOf _) =
      (Module.AdditiveInvariant.length R).nonFreeCount N_E n +
        Module.length R ↥(range (N_E ^ (n - 1)) ⊓ range S.i) :=
  S.additiveInvariant_nonFreeCount_quot_add (Module.AdditiveInvariant.length R)
    (ENat.isAddLeftRegular_of_ne_top hfin) hE

theorem ShortExact.length_nonFreeCount_quot_le (S : ShortExact N_A N_E N_B)
    (hfin : Module.length R E ≠ ⊤) {n : ℕ} (hE : N_E ^ n = 0)
    (hker : Module.length R ↥(ker N_A) ≤ 1) (hnle : ¬ range S.i ≤ range N_E) :
    (Module.AdditiveInvariant.length R).nonFreeCount N_B n ≤
      (Module.AdditiveInvariant.length R).nonFreeCount N_E n := by
  have h1 : (1 : ℕ∞) ≤ Module.length R (↥(range N_E ⊔ range S.i) ⧸ (range N_E).submoduleOf _) :=
    Order.one_le_iff_pos.mpr (pos_iff_ne_zero.mpr fun h0 => hnle (le_sup_right.trans
      ((Submodule.subquotient_subsingleton_iff _ _).mp (Module.length_eq_zero_iff.mp h0))))
  have hc := S.additiveInvariant_range_pow_sub_one_inf_add_quot
    (Module.AdditiveInvariant.length R) hE
  have hinf : Module.length R ↥(range (N_E ^ (n - 1)) ⊓ range S.i) ≤ 1 :=
    (le_self_add.trans_eq hc).trans hker
  have hQfin : Module.length R (↥(range N_E ⊔ range S.i) ⧸ (range N_E).submoduleOf _) ≠ ⊤ := by
    intro htop
    have hE_eq := (Module.AdditiveInvariant.length R).add_quotient (range N_E ⊔ range S.i)
    rw [(Module.AdditiveInvariant.length R).add_quotient_of_le
      (le_sup_left : range N_E ≤ _)] at hE_eq
    simp only [Module.AdditiveInvariant.length_eval] at hE_eq
    rw [htop, add_top, top_add] at hE_eq
    exact hfin hE_eq
  refine (ENat.add_le_add_iff_right hQfin).mp ?_
  rw [S.length_nonFreeCount_quot_add hfin hE]
  exact add_le_add le_rfl (hinf.trans h1)

variable [HasRankNullity.{v, u} R]

theorem rank_nonFreeCount_lt_aleph0 (N : Module.End R M) (n : ℕ)
    (hfin : Module.rank R M < Cardinal.aleph0) :
    (Module.AdditiveInvariant.rank R).nonFreeCount N n < Cardinal.aleph0 :=
  lt_of_le_of_lt (le_self_add.trans_eq
    ((Module.AdditiveInvariant.rank R).sum_bottomLayer_add_ker_inf_range N (n - 1)))
    (lt_of_le_of_lt (Submodule.rank_le _) hfin)

theorem toNat_rank_nonFreeCount (N : Module.End R M) (n : ℕ)
    (hfin : Module.rank R M < Cardinal.aleph0) :
    Cardinal.toNat ((Module.AdditiveInvariant.rank R).nonFreeCount N n) = nonFreeCount R N n :=
  Cardinal.toNat_sum_of_lt_aleph0 (rank_nonFreeCount_lt_aleph0 N n hfin)

theorem ShortExact.rank_lt_aleph0_left (S : ShortExact N_A N_E N_B)
    (hfin : Module.rank R E < Cardinal.aleph0) : Module.rank R A < Cardinal.aleph0 :=
  lt_of_le_of_lt (le_self_add.trans_eq
    ((Module.AdditiveInvariant.rank R).add_of_exact
      S.i S.q S.injective_i S.surjective_q S.exact).symm) hfin

theorem ShortExact.rank_lt_aleph0_right (S : ShortExact N_A N_E N_B)
    (hfin : Module.rank R E < Cardinal.aleph0) : Module.rank R B < Cardinal.aleph0 :=
  lt_of_le_of_lt (le_add_self.trans_eq
    ((Module.AdditiveInvariant.rank R).add_of_exact
      S.i S.q S.injective_i S.surjective_q S.exact).symm) hfin

theorem rank_nonFreeCount_add_range_pow_sub_one (N : Module.End R M) {n : ℕ} (hN : N ^ n = 0) :
    (Module.AdditiveInvariant.rank R).nonFreeCount N n +
        Module.rank R ↥(range (N ^ (n - 1))) = Module.rank R ↥(ker N) :=
  (Module.AdditiveInvariant.rank R).nonFreeCount_add_range_pow_sub_one_eq_ker N hN

theorem ShortExact.rank_nonFreeCount_le_add (S : ShortExact N_A N_E N_B)
    (hfin : Module.rank R E < Cardinal.aleph0) {n : ℕ} (hE : N_E ^ n = 0) :
    (Module.AdditiveInvariant.rank R).nonFreeCount N_E n ≤
      (Module.AdditiveInvariant.rank R).nonFreeCount N_A n +
        (Module.AdditiveInvariant.rank R).nonFreeCount N_B n := by
  rw [← S.additiveInvariant_nonFreeCount_add_defect (Module.AdditiveInvariant.rank R)
    (Cardinal.isAddLeftRegular_of_lt_aleph0 hfin) hE, add_assoc]
  exact le_self_add

theorem ShortExact.rank_nonFreeCount_quot_add (S : ShortExact N_A N_E N_B)
    (hfin : Module.rank R E < Cardinal.aleph0) {n : ℕ} (hE : N_E ^ n = 0) :
    (Module.AdditiveInvariant.rank R).nonFreeCount N_B n +
        Module.rank R (↥(range N_E ⊔ range S.i) ⧸ (range N_E).submoduleOf _) =
      (Module.AdditiveInvariant.rank R).nonFreeCount N_E n +
        Module.rank R ↥(range (N_E ^ (n - 1)) ⊓ range S.i) :=
  S.additiveInvariant_nonFreeCount_quot_add (Module.AdditiveInvariant.rank R)
    (Cardinal.isAddLeftRegular_of_lt_aleph0 hfin) hE

theorem nonFreeCount_add_finrank_range_pow_sub_one (N : Module.End R M) {n : ℕ} (hN : N ^ n = 0)
    (hfin : Module.rank R M < Cardinal.aleph0) :
    nonFreeCount R N n + Module.finrank R ↥(range (N ^ (n - 1))) = Module.finrank R ↥(ker N) := by
  have hr := rank_nonFreeCount_add_range_pow_sub_one N hN
  have hlt : _ < Cardinal.aleph0 := hr.symm ▸ lt_of_le_of_lt (Submodule.rank_le _) hfin
  have hnat := congrArg Cardinal.toNat hr
  rw [Cardinal.toNat_add (lt_of_le_of_lt le_self_add hlt) (lt_of_le_of_lt le_add_self hlt),
    toNat_rank_nonFreeCount N n hfin] at hnat
  exact hnat

theorem ShortExact.nonFreeCount_le_add (S : ShortExact N_A N_E N_B)
    (hfin : Module.rank R E < Cardinal.aleph0) {n : ℕ} (hE : N_E ^ n = 0) :
    nonFreeCount R N_E n ≤ nonFreeCount R N_A n + nonFreeCount R N_B n := by
  have hltA := rank_nonFreeCount_lt_aleph0 N_A n (S.rank_lt_aleph0_left hfin)
  have hltB := rank_nonFreeCount_lt_aleph0 N_B n (S.rank_lt_aleph0_right hfin)
  have hnat := Cardinal.toNat_le_toNat (S.rank_nonFreeCount_le_add hfin hE)
    (Cardinal.add_lt_aleph0 hltA hltB)
  rw [toNat_rank_nonFreeCount N_E n hfin, Cardinal.toNat_add hltA hltB,
    toNat_rank_nonFreeCount N_A n (S.rank_lt_aleph0_left hfin),
    toNat_rank_nonFreeCount N_B n (S.rank_lt_aleph0_right hfin)] at hnat
  exact hnat

theorem ShortExact.nonFreeCount_quot_add (S : ShortExact N_A N_E N_B)
    (hfin : Module.rank R E < Cardinal.aleph0) {n : ℕ} (hE : N_E ^ n = 0) :
    nonFreeCount R N_B n +
        Module.finrank R (↥(range N_E ⊔ range S.i) ⧸ (range N_E).submoduleOf _) =
      nonFreeCount R N_E n + Module.finrank R ↥(range (N_E ^ (n - 1)) ⊓ range S.i) := by
  have hltE := rank_nonFreeCount_lt_aleph0 N_E n hfin
  have hltInf : Module.rank R ↥(range (N_E ^ (n - 1)) ⊓ range S.i) < Cardinal.aleph0 :=
    lt_of_le_of_lt (Submodule.rank_le _) hfin
  have hr := S.rank_nonFreeCount_quot_add hfin hE
  have hltL : _ < Cardinal.aleph0 := hr.symm ▸ Cardinal.add_lt_aleph0 hltE hltInf
  have hnat := congrArg Cardinal.toNat hr
  rw [Cardinal.toNat_add (lt_of_le_of_lt le_self_add hltL) (lt_of_le_of_lt le_add_self hltL),
    Cardinal.toNat_add hltE hltInf, toNat_rank_nonFreeCount N_B n (S.rank_lt_aleph0_right hfin),
    toNat_rank_nonFreeCount N_E n hfin] at hnat
  exact hnat

end RingNonFreeCount

section DivisionRingCorollaries

variable {K : Type u} {V A K_mod E : Type v} [DivisionRing K]
  [AddCommGroup V] [Module K V] [AddCommGroup A] [Module K A]
  [AddCommGroup K_mod] [Module K K_mod] [AddCommGroup E] [Module K E]

theorem ShortExact.nonFreeCount_quot_le [Module.Finite K K_mod]
    {N_A : Module.End K A} {N_K : Module.End K K_mod} {N_E : Module.End K E}
    (S : ShortExact N_A N_K N_E) {n : ℕ} (hK : N_K ^ n = 0)
    (hker : Module.finrank K ↥(ker N_A) ≤ 1) (hnle : ¬ range S.i ≤ range N_K) :
    nonFreeCount K N_E n ≤ nonFreeCount K N_K n := by
  have hfin := Module.rank_lt_aleph0 K K_mod
  have hq := S.nonFreeCount_quot_add hfin hK
  have : Nontrivial (↥(range N_K ⊔ range S.i) ⧸ (range N_K).submoduleOf _) :=
    not_subsingleton_iff_nontrivial.mp fun hsub =>
      hnle (le_sup_right.trans ((Submodule.subquotient_subsingleton_iff _ _).mp hsub))
  have h1 : 1 ≤ Module.finrank K (↥(range N_K ⊔ range S.i) ⧸ (range N_K).submoduleOf _) :=
    Module.finrank_pos
  have hc := S.additiveInvariant_range_pow_sub_one_inf_add_quot (Module.AdditiveInvariant.rank K) hK
  have hinf : Module.finrank K ↥(range (N_K ^ (n - 1)) ⊓ range S.i) ≤ 1 :=
    (Cardinal.toNat_le_toNat (le_self_add.trans_eq hc)
      (lt_of_le_of_lt (Submodule.rank_le _) (S.rank_lt_aleph0_left hfin))).trans hker
  omega

/-- Unified dichotomy when `nonFreeCount K N n ≤ 1`. -/
theorem eq_zero_or_exists_unique_bottomLayer_of_nonFreeCount_le_one [Module.Finite K V]
    (N : Module.End K V) {n : ℕ} (hN : N ^ n = 0) (hle : nonFreeCount K N n ≤ 1) :
    (IsFreeNilpotent N n ∧ Module.finrank K V % n = 0) ∨
      ∃ j < n - 1, Module.finrank K V % n = j + 1 ∧
        Module.finrank K (BottomLayer N j) = 1 ∧
        ∀ k < n - 1, k ≠ j → Subsingleton (BottomLayer N k) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have := subsingleton_of_pow_zero_eq_zero hN
    exact Or.inl ⟨IsFreeNilpotent.of_subsingleton N 0,
      by simp [Module.finrank_zero_of_subsingleton]⟩
  · have hsplit : Module.finrank K V =
        (∑ k ∈ Finset.range (n - 1), (k + 1) * Module.finrank K (BottomLayer N k)) +
          n * Module.finrank K (BottomLayer N (n - 1)) := by
      have hn' : n = (n - 1) + 1 := (Nat.sub_add_cancel hn).symm
      rw [← sum_mul_finrank_bottomLayer_eq N hN (Module.rank_lt_aleph0 K V)]
      conv_lhs =>
        arg 1
        rw [hn']
      rw [Finset.sum_range_succ]
      conv_lhs =>
        arg 2
        arg 1
        rw [Nat.sub_add_cancel hn]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with h0 | h1
    · have hzero : ∀ k < n - 1, Module.finrank K (BottomLayer N k) = 0 := fun k hk =>
        Finset.sum_eq_zero_iff.mp h0 k (Finset.mem_range.mpr hk)
      refine Or.inl ⟨(isFreeNilpotent_iff_subsingleton_bottomLayer N n).mpr
        ⟨hN, fun k hk => Module.finrank_zero_iff.mp (hzero k hk)⟩, ?_⟩
      rw [hsplit, Finset.sum_eq_zero fun k hk => by rw [hzero k (Finset.mem_range.mp hk), mul_zero],
        zero_add, Nat.mul_mod_right]
    · obtain ⟨j, hj_mem, hj_ne⟩ : ∃ j ∈ Finset.range (n - 1),
          Module.finrank K (BottomLayer N j) ≠ 0 := by
        by_contra hall
        push Not at hall
        have : nonFreeCount K N n = 0 := Finset.sum_eq_zero hall
        omega
      have hj1 : Module.finrank K (BottomLayer N j) = 1 :=
        le_antisymm ((Finset.single_le_sum (fun _ _ => Nat.zero_le _) hj_mem).trans h1.le)
          (Nat.pos_of_ne_zero hj_ne)
      have hother : ∀ k ∈ Finset.range (n - 1), k ≠ j →
          Module.finrank K (BottomLayer N k) = 0 := fun k hk hkj => by
        have hadd := Finset.add_sum_erase _ (fun i => Module.finrank K (BottomLayer N i)) hj_mem
        rw [nonFreeCount] at h1
        have herase : ∑ i ∈ (Finset.range (n - 1)).erase j,
            Module.finrank K (BottomLayer N i) = 0 := by omega
        exact Finset.sum_eq_zero_iff.mp herase k (Finset.mem_erase.mpr ⟨hkj, hk⟩)
      have hj_lt : j < n - 1 := Finset.mem_range.mp hj_mem
      refine Or.inr ⟨j, hj_lt, ?_, hj1, fun k hk hkj =>
        Module.finrank_zero_iff.mp (hother k (Finset.mem_range.mpr hk) hkj)⟩
      rw [hsplit, Finset.sum_eq_single j (fun k hk hkj => by rw [hother k hk hkj, mul_zero])
        (fun h => absurd hj_mem h), hj1, mul_one, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt (by omega)]

theorem isFreeNilpotent_of_nonFreeCount_le_one_of_mod_eq_zero [Module.Finite K V]
    (N : Module.End K V) {n : ℕ} (hN : N ^ n = 0) (hle : nonFreeCount K N n ≤ 1)
    (hmod : Module.finrank K V % n = 0) : IsFreeNilpotent N n := by
  rcases eq_zero_or_exists_unique_bottomLayer_of_nonFreeCount_le_one N hN hle with
    ⟨hf, _⟩ | ⟨j, _, hj, _, _⟩
  · exact hf
  · omega

theorem finrank_bottomLayer_of_nonFreeCount_le_one [Module.Finite K V]
    (N : Module.End K V) {n c : ℕ} (hN : N ^ n = 0) (hle : nonFreeCount K N n ≤ 1)
    (hc₁ : 1 ≤ c) (hmod : Module.finrank K V % n = c) :
    Module.finrank K (BottomLayer N (c - 1)) = 1 ∧
      ∀ k < n - 1, k ≠ c - 1 → Subsingleton (BottomLayer N k) := by
  rcases eq_zero_or_exists_unique_bottomLayer_of_nonFreeCount_le_one N hN hle with
    ⟨_, h0⟩ | ⟨j, _, hj, h1, hsub⟩
  · omega
  · obtain rfl : j = c - 1 := by omega
    exact ⟨h1, hsub⟩

end DivisionRingCorollaries

end Module.End
