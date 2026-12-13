/-
Copyright (c) 2026 Spin-Jordan Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ForMathlib.LinearAlgebra.AdditiveInvariant
import ForMathlib.LinearAlgebra.End.GradedLowering
import ForMathlib.LinearAlgebra.End.LayerSplit
import Mathlib.LinearAlgebra.Dimension.DivisionRing

/-!
# Bottom-Layer Telescoping, Exhaustion, and Additive-Invariant Identities

This file combines the algebraic layer theory from `ForMathlib.LinearAlgebra.End.Layer` with
`Module.AdditiveInvariant` from `ForMathlib.LinearAlgebra.AdditiveInvariant` to obtain
subtraction-free bottom-layer counting identities, exhaustion-and-nilpotency criteria, and
concrete specializations for `Module.length`, `Module.rank`, and `Module.finrank`.

## Main results

* `Module.End.kerQuotEquivKerInfRange`: canonical isomorphism
  `ker (N ^ (a + 1)) ⧸ ker (N ^ a) ≃ₗ[R] ker N ⊓ range (N ^ a)`.
* `Module.AdditiveInvariant.sum_Ico_bottomLayer_add`,
  `Module.AdditiveInvariant.sum_bottomLayer_add_ker_inf_range`,
  `Module.AdditiveInvariant.sum_mul_bottomLayer_add_eq_ker_pow`,
  `Module.AdditiveInvariant.sum_mul_bottomLayer_add_eq`: unconditional telescoping identities
  with explicit remainder terms.
* `Module.AdditiveInvariant.sum_bottomLayer_eq_ker`,
  `Module.AdditiveInvariant.sum_mul_bottomLayer_eq`: nilpotent specializations (`N ^ n = 0`).
* `Module.AdditiveInvariant.eq_zero_of_sum_nsmul_eq` and
  `Module.AdditiveInvariant.subsingleton_and_pow_eq_zero_of_sum_nsmul_eq`: unified exhaustion
  implying both vanishing of all remaining bottom layers and automatic nilpotency `N ^ n = 0`.
* `Module.End.sum_mul_length_bottomLayer_add`, `Module.End.sum_mul_length_bottomLayer_eq`,
  `Module.End.subsingleton_and_pow_eq_zero_of_sum_mul_length_eq`,
  `Module.End.subsingleton_of_sum_mul_length_eq`: `Module.length` instantiations.
* `Module.End.sum_mul_rank_bottomLayer_add`, `Module.End.sum_mul_rank_bottomLayer_eq`,
  `Module.End.sum_finrank_bottomLayer_add`, `Module.End.sum_mul_finrank_bottomLayer_add`,
  `Module.End.sum_finrank_bottomLayer_eq`, `Module.End.sum_mul_finrank_bottomLayer_eq`,
* `Module.End.subsingleton_and_pow_eq_zero_of_sum_mul_finrank_eq`,
  `Module.End.subsingleton_of_sum_mul_finrank_eq`: `Module.rank` and `Module.finrank`
  instantiations.
* `Module.End.GradedLowering.StrictlyLowersGrade.ker_eq_range_incl_zero`,
  `range_pow_eq_range_incl_zero`, `bottomLayerEquivZero`, `subsingleton_bottomLayer_of_ne`:
  bijective degree-`(-1)` step characterization of `BottomLayer` over `[Ring R]`.
-/

namespace Module.End

open LinearMap
open scoped DirectSum

universe u v w

/-- Canonical isomorphism `ker (N ^ (a + 1)) ⧸ ker (N ^ a) ≃ₗ[R] ker N ⊓ range (N ^ a)`. -/
noncomputable def kerQuotEquivKerInfRange {R : Type u} [Ring R] {M : Type v}
    [AddCommGroup M] [Module R M] (N : Module.End R M) (a : ℕ) :
    (↥(ker (N ^ (a + 1))) ⧸ (ker (N ^ a)).submoduleOf (ker (N ^ (a + 1)))) ≃ₗ[R]
      ↥(ker N ⊓ range (N ^ a)) :=
  LinearEquiv.ofBijective
    (Submodule.liftQ _ ((N ^ a).restrict (q := ker N ⊓ range (N ^ a)) fun x hx =>
      ⟨by simpa [pow_succ', Module.End.mul_apply] using hx, ⟨x, rfl⟩⟩)
      (fun ⟨_, _⟩ hx => Subtype.ext (mem_ker.mp hx)))
    ⟨(injective_iff_map_eq_zero _).mpr fun z => Submodule.Quotient.induction_on _ z fun ⟨_, _⟩ h =>
      (Submodule.Quotient.mk_eq_zero _).mpr (Subtype.ext_iff.mp h),
     fun ⟨_, hker, w, hw⟩ => ⟨Submodule.Quotient.mk ⟨w, by
      rw [mem_ker, pow_succ', Module.End.mul_apply, hw, mem_ker.mp hker]⟩, Subtype.ext hw⟩⟩

section AdditiveInvariants

variable {R : Type u} [Ring R] {M : Type v} [AddCommGroup M] [Module R M]
  {α : Type w} [AddCommMonoid α] (μ : Module.AdditiveInvariant.{u, v, w} R α) (N : Module.End R M)

theorem _root_.Module.AdditiveInvariant.sum_Ico_bottomLayer_add {a n : ℕ} (han : a ≤ n) :
    (∑ k ∈ Finset.Ico a n, μ.eval (BottomLayer N k)) +
        μ.eval ↥(ker N ⊓ range (N ^ n)) =
      μ.eval ↥(ker N ⊓ range (N ^ a)) :=
  μ.sum_Ico_quotient_add_of_antitone (p := fun k => ker N ⊓ range (N ^ k))
    (fun _ _ hij => inf_le_inf_left _ ((iterateRange N).mono hij)) han

section FixedIndex

variable (n : ℕ)

theorem _root_.Module.AdditiveInvariant.sum_bottomLayer_add_ker_inf_range :
    (∑ k ∈ Finset.range n, μ.eval (BottomLayer N k)) +
        μ.eval ↥(ker N ⊓ range (N ^ n)) =
      μ.eval ↥(ker N) := by
  rw [← Nat.Ico_zero_eq_range, μ.sum_Ico_bottomLayer_add N (Nat.zero_le n)]
  exact μ.map_equiv (LinearEquiv.ofEq _ _ (by simp [Module.End.one_eq_id]))

theorem _root_.Module.AdditiveInvariant.sum_mul_bottomLayer_add_eq_ker_pow :
    (∑ k ∈ Finset.range n, (k + 1) • μ.eval (BottomLayer N k)) +
        n • μ.eval ↥(ker N ⊓ range (N ^ n)) =
      μ.eval ↥(ker (N ^ n)) := by
  have htel := μ.add_sum_Ico_quotient_of_monotone (p := fun k => ker (N ^ k))
    (fun _ _ hij => (iterateKer N).mono hij) (Nat.zero_le n)
  rw [μ.map_submodule_of_eq_bot (by simp [Module.End.one_eq_id]), zero_add,
    Nat.Ico_zero_eq_range] at htel
  calc
    (∑ k ∈ Finset.range n, (k + 1) • μ.eval (BottomLayer N k)) +
        n • μ.eval ↥(ker N ⊓ range (N ^ n))
        = ∑ a ∈ Finset.range n,
            ((∑ k ∈ Finset.Ico a n, μ.eval (BottomLayer N k)) +
              μ.eval ↥(ker N ⊓ range (N ^ n))) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
            Finset.sum_range_sum_Ico]
    _ = ∑ a ∈ Finset.range n, μ.eval ↥(ker N ⊓ range (N ^ a)) :=
          Finset.sum_congr rfl fun a ha =>
            μ.sum_Ico_bottomLayer_add N (Nat.le_of_lt (Finset.mem_range.mp ha))
    _ = μ.eval ↥(ker (N ^ n)) := by
          rw [← htel]
          exact Finset.sum_congr rfl fun a _ => (μ.map_equiv (kerQuotEquivKerInfRange N a)).symm

theorem _root_.Module.AdditiveInvariant.sum_mul_bottomLayer_add_eq :
    (∑ k ∈ Finset.range n, (k + 1) • μ.eval (BottomLayer N k)) +
        n • μ.eval ↥(ker N ⊓ range (N ^ n)) + μ.eval ↥(range (N ^ n)) =
      μ.eval M := by
  rw [μ.sum_mul_bottomLayer_add_eq_ker_pow N n,
    ← μ.map_equiv (quotKerEquivRange (N ^ n)), ← μ.add_quotient]

end FixedIndex

section Nilpotent

variable {n : ℕ} (hN : N ^ n = 0)
include hN

theorem _root_.Module.AdditiveInvariant.sum_bottomLayer_eq_ker :
    ∑ k ∈ Finset.range n, μ.eval (BottomLayer N k) = μ.eval ↥(ker N) := by
  simpa [μ.map_submodule_of_eq_bot (by simp [hN] : ker N ⊓ range (N ^ n) = ⊥)] using
    μ.sum_bottomLayer_add_ker_inf_range N n

theorem _root_.Module.AdditiveInvariant.sum_mul_bottomLayer_eq :
    ∑ k ∈ Finset.range n, (k + 1) • μ.eval (BottomLayer N k) = μ.eval M := by
  simpa [μ.map_submodule_of_eq_bot (by simp [hN] : ker N ⊓ range (N ^ n) = ⊥),
    μ.map_submodule_of_eq_bot (by simp [hN] : range (N ^ n) = ⊥)] using
    μ.sum_mul_bottomLayer_add_eq N n

end Nilpotent

section Exhaustion

variable [Subsingleton (AddUnits α)] {s : Finset ℕ}
  (hreg : IsAddLeftRegular (μ.eval M))
  (heq : ∑ k ∈ s, (k + 1) • μ.eval (BottomLayer N k) = μ.eval M)
include hreg heq

theorem _root_.Module.AdditiveInvariant.eq_zero_of_sum_nsmul_eq :
    (∀ k ∉ s, μ.eval (BottomLayer N k) = 0) ∧
      (∀ n, (∀ k ∈ s, k < n) → μ.eval ↥(range (N ^ n)) = 0) := by
  have haux : ∀ n, (∀ k ∈ s, k < n) →
      μ.eval ↥(range (N ^ n)) = 0 ∧
        ∀ k < n, k ∉ s → μ.eval (BottomLayer N k) = 0 := fun n hn => by
    have hst : s ⊆ Finset.range n := fun k hk => Finset.mem_range.mpr (hn k hk)
    have hadd : (∑ k ∈ Finset.range n, (k + 1) • μ.eval (BottomLayer N k)) +
        (n • μ.eval ↥(ker N ⊓ range (N ^ n)) + μ.eval ↥(range (N ^ n))) =
        ∑ k ∈ s, (k + 1) • μ.eval (BottomLayer N k) := by
      rw [← add_assoc, μ.sum_mul_bottomLayer_add_eq N n, heq]
    obtain ⟨hrem, hbot⟩ := Finset.eq_zero_of_sum_nsmul_add_eq hst (by rwa [heq]) hadd
    exact ⟨(add_eq_zero.mp hrem).2, fun k hkn hks =>
      hbot k (Finset.mem_range.mpr hkn) hks (Nat.succ_ne_zero k)⟩
  refine ⟨fun k hks => ?_, fun n hn => (haux n hn).1⟩
  let n := max (k + 1) (s.sup (· + 1))
  exact (haux n fun j hj => lt_of_lt_of_le (Nat.lt_succ_self j)
    (le_trans (Finset.le_sup (f := (· + 1)) hj) (le_max_right _ _))).2
    k (lt_of_lt_of_le (Nat.lt_succ_self k) (le_max_left _ _)) hks

/-- Unified bottom-layer vanishing and automatic nilpotency for any faithful `AdditiveInvariant`. -/
theorem _root_.Module.AdditiveInvariant.subsingleton_and_pow_eq_zero_of_sum_nsmul_eq
    (h0 : ∀ (X : Type v) [AddCommGroup X] [Module R X], μ.eval X = 0 → Subsingleton X) :
    (∀ k ∉ s, Subsingleton (BottomLayer N k)) ∧ (∀ n, (∀ k ∈ s, k < n) → N ^ n = 0) := by
  obtain ⟨hbot, hran⟩ := μ.eq_zero_of_sum_nsmul_eq N hreg heq
  refine ⟨fun k hk => h0 _ (hbot k hk), fun n hn => LinearMap.ext fun x => ?_⟩
  have := h0 _ (hran n hn)
  exact Subtype.ext_iff.mp (Subsingleton.elim ⟨(N ^ n) x, ⟨x, rfl⟩⟩ (0 : ↥(range (N ^ n))))

end Exhaustion

/-- Ring-level power-layer identity: for any `[Ring R]`, `N : Module.End R M`, `j + 1 < m`, and
any `AdditiveInvariant` `μ`, the `j`-th bottom layer of `N` acting on `BottomLayer (N ^ m) q`
splits into `BottomLayer N ((q + 2) * m - j - 2)` and `BottomLayer N (q * m + j)`. -/
theorem _root_.Module.AdditiveInvariant.bottomLayer_map_pow {m q j : ℕ} (hj : j + 1 < m) :
    μ.eval (BottomLayer (BottomLayer.map (Commute.self_pow N m).eq q) j) =
      μ.eval (BottomLayer N ((q + 2) * m - j - 2)) + μ.eval (BottomLayer N (q * m + j)) := by
  have hpow : ∀ k, (N ^ m) ^ k = N ^ (k * m) := fun k => by rw [← pow_mul, mul_comm]
  let A : Submodule R M := ker (N ^ m) ⊓ range ((N ^ m) ^ q)
  let B : Submodule R M := ker (N ^ m) ⊓ range ((N ^ m) ^ (q + 1))
  let U₁ : ℕ → Submodule R M := fun t => ker N ⊓ range (N ^ (q * m + t))
  let U₂ : ℕ → Submodule R M := fun t => ker (N ^ (m - t)) ⊓ range (N ^ ((q + 1) * m - 1))
  let P : ℕ → Submodule R M := fun t => U₁ t ⊔ U₂ t ⊔ B
  have hker_le : ∀ {a b}, a ≤ b → ker (N ^ a) ≤ ker (N ^ b) := fun h => (iterateKer N).mono h
  have hran_le : ∀ {a b}, a ≤ b → range (N ^ b) ≤ range (N ^ a) := fun h => (iterateRange N).mono h
  have hqm1 : q * m + (j + 1) ≤ (q + 1) * m - 1 := by rw [Nat.succ_mul]; omega
  have hqm2 : (q + 1) * m - 1 + 1 = (q + 1) * m :=
    Nat.sub_add_cancel (Nat.mul_pos (Nat.succ_pos q) (by omega))
  have hPA : P j ≤ A :=
    sup_le (sup_le (inf_le_inf (by simpa [pow_one] using hker_le (show 1 ≤ m by omega))
        (hpow q ▸ hran_le (show q * m ≤ q * m + j by omega)))
      (inf_le_inf (hker_le (show m - j ≤ m by omega))
        (hpow q ▸ hran_le (show q * m ≤ (q + 1) * m - 1 by omega))))
      (inf_le_inf_left _ (by rw [hpow, hpow]; exact hran_le (by rw [Nat.succ_mul]; omega)))
  have hcomap := fun t (ht : t < m) =>
    BottomLayer.comap_ker_inf_range_pow_map_pow N (m := m) (q := q) ht
  have eComap : BottomLayer (BottomLayer.map (Commute.self_pow N m).eq q) j ≃ₗ[R]
      ↥(P j) ⧸ (P (j + 1)).submoduleOf (P j) :=
    (Submodule.comapSubquotientEquiv (B.submoduleOf A).mkQ (Submodule.mkQ_surjective _) _ _).symm
      |>.trans <| (Submodule.subquotientEquivOfEq (hcomap j (by omega))
        (by rw [hcomap j (by omega), hcomap (j + 1) hj]; rfl)).trans <|
      LinearEquiv.ofBijective (Submodule.subquotientMap A.subtype (fun _ hx => hx)
        (fun _ hx => hx.2))
        ⟨(Submodule.subquotientMap_injective_iff _ _ _).mpr fun _ hx => hx.2,
         fun z => Submodule.Quotient.induction_on _ z fun ⟨x, hx⟩ =>
           ⟨Submodule.Quotient.mk ⟨⟨x, hPA hx⟩, hx⟩, rfl⟩⟩
  let M_mid : Submodule R M := U₁ (j + 1) ⊔ U₂ j ⊔ B
  have hP1M : P (j + 1) ≤ M_mid :=
    sup_le_sup_right (sup_le_sup_left (inf_le_inf_right _ (hker_le (by omega))) _) _
  have hMP0 : M_mid ≤ P j :=
    sup_le_sup_right (sup_le_sup_right (inf_le_inf_left _ (hran_le (by omega))) _) _
  rw [μ.map_equiv eComap, μ.subquotient_add_of_le hP1M hMP0]
  congr 1
  · have hsup : M_mid = U₂ j ⊔ P (j + 1) := le_antisymm
      (sup_le (sup_le ((le_sup_left.trans le_sup_left).trans le_sup_right) le_sup_left)
        (le_sup_right.trans le_sup_right))
      (sup_le (le_sup_right.trans le_sup_left) hP1M)
    have hinf : U₂ j ⊓ P (j + 1) =
        U₂ j ⊓ (ker (N ^ (m - j - 1)) ⊔ range (N ^ ((q + 1) * m))) := by
      refine le_antisymm (inf_le_inf_left _ (sup_le (sup_le
          ((inf_le_left.trans
            (by simpa [pow_one] using hker_le (show 1 ≤ m - j - 1 by omega))).trans le_sup_left)
          (inf_le_left.trans le_sup_left))
        (inf_le_right.trans (hpow (q + 1) ▸ le_sup_right)))) ?_
      rw [inf_comm, Submodule.sup_inf_inf_of_le (hker_le (show m - j - 1 ≤ m - j by omega))
        (hran_le (show (q + 1) * m - 1 ≤ (q + 1) * m by omega))]
      exact le_inf (sup_le (inf_le_inf_right _ (hker_le (by omega)))
          (inf_le_inf_left _ (hran_le (by omega))))
        (sup_le ((le_sup_right.trans le_sup_left) : U₂ (j + 1) ≤ P (j + 1))
          ((inf_le_inf (hker_le (by omega)) (hpow (q + 1) ▸ le_rfl)).trans le_sup_right))
    rw [μ.map_equiv (Submodule.subquotientEquivOfEq hsup (by rw [hsup])),
      μ.eval_sup_quotient_eq_inf]
    have hLayer : (↥(U₂ j) ⧸ (U₂ j ⊓ P (j + 1)).submoduleOf (U₂ j)) ≃ₗ[R]
        Layer N (m - j - 1) ((q + 1) * m - 1) :=
      Submodule.subquotientEquivOfEq
        (by dsimp [U₂]; rw [show m - j - 1 + 1 = m - j by omega])
        (by
          rw [inf_eq_right.mpr inf_le_left, hinf]
          dsimp [U₂]
          rw [show m - j - 1 + 1 = m - j by omega, hqm2])
    have hidx : m - j - 1 + ((q + 1) * m - 1) = (q + 2) * m - j - 2 := by
      have : (q + 2) * m = (q + 1) * m + m := Nat.succ_mul (q + 1) m
      omega
    exact (μ.map_equiv (hLayer.trans (Layer.shiftToBottom N _ _))).trans
      (μ.map_equiv (Submodule.subquotientEquivOfEq (by rw [hidx]) (by rw [hidx])))
  · have hsup : P j = U₁ j ⊔ M_mid := le_antisymm
      (sup_le (sup_le le_sup_left ((le_sup_right.trans le_sup_left).trans le_sup_right))
        (le_sup_right.trans le_sup_right))
      (sup_le (le_sup_left.trans le_sup_left) hMP0)
    have hinf : U₁ j ⊓ M_mid = U₁ (j + 1) := le_antisymm
      (fun _ ⟨hxU, hxM⟩ => ⟨hxU.1, (sup_le (sup_le inf_le_right
          (inf_le_right.trans (hran_le hqm1)))
        (inf_le_right.trans (hpow (q + 1) ▸ hran_le (by omega)))) hxM⟩)
      (le_inf (inf_le_inf_left _ (hran_le (by omega)))
        (le_sup_left.trans le_sup_left))
    rw [μ.map_equiv (Submodule.subquotientEquivOfEq hsup (by rw [hsup])),
      μ.eval_sup_quotient_eq_inf]
    exact μ.map_equiv (Submodule.subquotientEquivOfEq rfl (by
      rw [hinf, inf_eq_right.mpr (inf_le_inf_left _ (hran_le (by omega))),
        inf_eq_right.mpr (inf_le_inf_left _ (hran_le (by omega))), add_assoc]))

end AdditiveInvariants

section ConcreteInstantiations

variable {R : Type u} [Ring R] {M : Type v} [AddCommGroup M] [Module R M] (N : Module.End R M)

theorem sum_mul_length_bottomLayer_add (n : ℕ) :
    (∑ k ∈ Finset.range n, (k + 1) • Module.length R (BottomLayer N k)) +
        n • Module.length R ↥(ker N ⊓ range (N ^ n)) + Module.length R ↥(range (N ^ n)) =
      Module.length R M :=
  (Module.AdditiveInvariant.length R).sum_mul_bottomLayer_add_eq N n

theorem sum_mul_length_bottomLayer_eq {n : ℕ} (hN : N ^ n = 0) :
    ∑ k ∈ Finset.range n, (k + 1) • Module.length R (BottomLayer N k) = Module.length R M :=
  (Module.AdditiveInvariant.length R).sum_mul_bottomLayer_eq N hN

section LengthExhaustion

variable {s : Finset ℕ} (hfin : Module.length R M ≠ ⊤)
  (heq : ∑ k ∈ s, (k + 1) • Module.length R (BottomLayer N k) = Module.length R M)
include hfin heq

theorem subsingleton_and_pow_eq_zero_of_sum_mul_length_eq :
    (∀ k ∉ s, Subsingleton (BottomLayer N k)) ∧ (∀ n, (∀ k ∈ s, k < n) → N ^ n = 0) :=
  (Module.AdditiveInvariant.length R).subsingleton_and_pow_eq_zero_of_sum_nsmul_eq
    N (ENat.isAddLeftRegular_of_ne_top hfin) heq
    fun _ _ _ h => Module.length_eq_zero_iff.mp h

theorem subsingleton_of_sum_mul_length_eq {k : ℕ} (hk : k ∉ s) :
    Subsingleton (BottomLayer N k) :=
  (subsingleton_and_pow_eq_zero_of_sum_mul_length_eq N hfin heq).1 k hk

end LengthExhaustion

section RankAndFinrank

variable [HasRankNullity.{v, u} R]

theorem sum_mul_rank_bottomLayer_add (n : ℕ) :
    (∑ k ∈ Finset.range n, (k + 1) • Module.rank R (BottomLayer N k)) +
        n • Module.rank R ↥(ker N ⊓ range (N ^ n)) + Module.rank R ↥(range (N ^ n)) =
      Module.rank R M :=
  (Module.AdditiveInvariant.rank R).sum_mul_bottomLayer_add_eq N n

theorem sum_mul_rank_bottomLayer_eq {n : ℕ} (hN : N ^ n = 0) :
    ∑ k ∈ Finset.range n, (k + 1) • Module.rank R (BottomLayer N k) = Module.rank R M :=
  (Module.AdditiveInvariant.rank R).sum_mul_bottomLayer_eq N hN

theorem sum_finrank_bottomLayer_add (n : ℕ) (hfin : Module.rank R M < Cardinal.aleph0) :
    (∑ k ∈ Finset.range n, Module.finrank R (BottomLayer N k)) +
        Module.finrank R ↥(ker N ⊓ range (N ^ n)) =
      Module.finrank R ↥(ker N) := by
  have hrank : (∑ k ∈ Finset.range n, Module.rank R (BottomLayer N k)) +
      Module.rank R ↥(ker N ⊓ range (N ^ n)) = Module.rank R ↥(ker N) :=
    (Module.AdditiveInvariant.rank R).sum_bottomLayer_add_ker_inf_range N n
  have hlt : _ < Cardinal.aleph0 := hrank.symm ▸ lt_of_le_of_lt (Submodule.rank_le _) hfin
  have hnat := congrArg Cardinal.toNat hrank
  rw [Cardinal.toNat_add (lt_of_le_of_lt le_self_add hlt) (lt_of_le_of_lt le_add_self hlt),
    Cardinal.toNat_sum_of_lt_aleph0 (lt_of_le_of_lt le_self_add hlt)] at hnat
  exact hnat

theorem sum_mul_finrank_bottomLayer_add (n : ℕ) (hfin : Module.rank R M < Cardinal.aleph0) :
    (∑ k ∈ Finset.range n, (k + 1) * Module.finrank R (BottomLayer N k)) +
        n * Module.finrank R ↥(ker N ⊓ range (N ^ n)) + Module.finrank R ↥(range (N ^ n)) =
      Module.finrank R M := by
  have hrank := sum_mul_rank_bottomLayer_add N n
  have hlt : _ < Cardinal.aleph0 := hrank.symm ▸ hfin
  have h12 : _ < Cardinal.aleph0 := lt_of_le_of_lt le_self_add hlt
  have hnat := congrArg Cardinal.toNat hrank
  rw [Cardinal.toNat_add h12 (lt_of_le_of_lt le_add_self hlt),
    Cardinal.toNat_add (lt_of_le_of_lt le_self_add h12) (lt_of_le_of_lt le_add_self h12),
    Cardinal.toNat_sum_of_lt_aleph0 (lt_of_le_of_lt le_self_add h12), Cardinal.toNat_nsmul] at hnat
  simp only [Cardinal.toNat_nsmul] at hnat
  exact hnat

theorem sum_finrank_bottomLayer_eq {n : ℕ} (hN : N ^ n = 0)
    (hfin : Module.rank R M < Cardinal.aleph0) :
    ∑ k ∈ Finset.range n, Module.finrank R (BottomLayer N k) = Module.finrank R ↥(ker N) := by
  have hrank : ∑ k ∈ Finset.range n, Module.rank R (BottomLayer N k) = Module.rank R ↥(ker N) :=
    (Module.AdditiveInvariant.rank R).sum_bottomLayer_eq_ker N hN
  have hlt : _ < Cardinal.aleph0 := hrank.symm ▸ lt_of_le_of_lt (Submodule.rank_le _) hfin
  have hnat := congrArg Cardinal.toNat hrank
  rw [Cardinal.toNat_sum_of_lt_aleph0 hlt] at hnat
  exact hnat

theorem sum_mul_finrank_bottomLayer_eq {n : ℕ} (hN : N ^ n = 0)
    (hfin : Module.rank R M < Cardinal.aleph0) :
    ∑ k ∈ Finset.range n, (k + 1) * Module.finrank R (BottomLayer N k) = Module.finrank R M := by
  have hrank := sum_mul_rank_bottomLayer_eq N hN
  have hlt : _ < Cardinal.aleph0 := hrank.symm ▸ hfin
  have hnat := congrArg Cardinal.toNat hrank
  rw [Cardinal.toNat_sum_of_lt_aleph0 hlt] at hnat
  simp only [Cardinal.toNat_nsmul] at hnat
  exact hnat

end RankAndFinrank

end ConcreteInstantiations

section DivisionRingExhaustion

variable {K : Type u} {V : Type v} [DivisionRing K] [AddCommGroup V] [Module K V]
  [Module.Finite K V] (N : Module.End K V) {s : Finset ℕ}
  (heq : ∑ k ∈ s, (k + 1) * Module.finrank K (BottomLayer N k) = Module.finrank K V)
include heq

theorem subsingleton_and_pow_eq_zero_of_sum_mul_finrank_eq :
    (∀ k ∉ s, Subsingleton (BottomLayer N k)) ∧ (∀ n, (∀ k ∈ s, k < n) → N ^ n = 0) := by
  have hfin : Module.rank K V < Cardinal.aleph0 := Module.rank_lt_aleph0 K V
  have hbot_lt : ∀ k, Module.rank K (BottomLayer N k) < Cardinal.aleph0 := fun k =>
    lt_of_le_of_lt (le_trans (le_self_add.trans_eq (HasRankNullity.rank_quotient_add_rank _))
      (Submodule.rank_le _)) hfin
  have hV_eq : (Module.finrank K V : Cardinal.{v}) = Module.rank K V :=
    Cardinal.cast_toNat_of_lt_aleph0 hfin
  have hbot_eq : ∀ k, (Module.finrank K (BottomLayer N k) : Cardinal.{v}) =
      Module.rank K (BottomLayer N k) := fun k => Cardinal.cast_toNat_of_lt_aleph0 (hbot_lt k)
  refine (Module.AdditiveInvariant.rank K).subsingleton_and_pow_eq_zero_of_sum_nsmul_eq
    N (Cardinal.isAddLeftRegular_of_lt_aleph0 hfin) ?_ fun _ _ _ h => rank_zero_iff.mp h
  simpa [Module.AdditiveInvariant.rank_eval, Nat.cast_sum, Nat.cast_mul, nsmul_eq_mul,
    hbot_eq, hV_eq] using congrArg ((↑) : ℕ → Cardinal.{v}) heq

theorem subsingleton_of_sum_mul_finrank_eq {k : ℕ} (hk : k ∉ s) :
    Subsingleton (BottomLayer N k) :=
  (subsingleton_and_pow_eq_zero_of_sum_mul_finrank_eq N heq).1 k hk

end DivisionRingExhaustion

namespace GradedLowering

section BijectiveStep

variable {R W : Type*} [Ring R] [AddCommGroup W] [Module R W]
  {n : ℕ} {F : Fin (n + 1) → Type*} [∀ k, AddCommGroup (F k)] [∀ k, Module R (F k)]
  (e : W ≃ₗ[R] ⨁ k : Fin (n + 1), F k) {N : Module.End R W}

/-- If `N` strictly lowers grade on a `Fin (n + 1)`-graded module and every degree-`(-1)` step is
injective, then `ker N = range (incl e 0)`. -/
theorem StrictlyLowersGrade.ker_eq_range_incl_zero (hN : StrictlyLowersGrade e N)
    (hinj : ∀ j : Fin n, Function.Injective (proj e j.castSucc ∘ₗ N ∘ₗ incl e j.succ)) :
    LinearMap.ker N = LinearMap.range (incl e 0) := by
  apply le_antisymm
  · intro x hx
    have hzero : ∀ d ≤ n, ∀ k : Fin (n + 1), n - d < k.1 → proj e k x = 0 := fun d => by
      induction d with
      | zero => exact fun _ k hk => (by omega)
      | succ d ih =>
        intro hd k hk
        by_cases hgt : n - d < k.1
        · exact ih (Nat.le_of_succ_le hd) k hgt
        · let j : Fin n := ⟨n - d - 1, by omega⟩
          have hstep := ((strictlyLowersGrade_iff_lowersGradeAtLeast_one e N).mp hN).proj_apply_eq
            e (j := j.castSucc) (m := j.succ) (by dsimp [j]) x fun l hl =>
              ih (Nat.le_of_succ_le hd) l (by
                have : j.succ.1 < l.1 := hl; dsimp [j] at this; omega)
          rw [LinearMap.mem_ker.mp hx, map_zero] at hstep
          exact (Fin.ext (by dsimp [j]; omega) : j.succ = k) ▸ hinj j (by rw [← hstep, map_zero])
    refine ⟨proj e 0 x, ext_of_proj e fun k => ?_⟩
    rcases eq_or_ne k 0 with rfl | hk0
    · exact proj_incl_same e 0 _
    · rw [proj_incl_ne e hk0,
        hzero n le_rfl k (by rw [Nat.sub_self]; exact Nat.pos_of_ne_zero (Fin.val_ne_of_ne hk0))]
  · rintro _ ⟨v, rfl⟩
    exact LinearMap.mem_ker.mpr <| ext_of_proj e fun j => by
      simpa [LinearMap.comp_apply] using LinearMap.congr_fun (hN 0 j (Fin.zero_le j)) v

/-- If `N` strictly lowers grade on a `Fin (n + 1)`-graded module and every degree-`(-1)` step is
surjective, then `range (N ^ n) = range (incl e 0)`. -/
theorem StrictlyLowersGrade.range_pow_eq_range_incl_zero (hN : StrictlyLowersGrade e N)
    (hsurj : ∀ j : Fin n, Function.Surjective (proj e j.castSucc ∘ₗ N ∘ₗ incl e j.succ)) :
    LinearMap.range (N ^ n) = LinearMap.range (incl e 0) := by
  have hpow_mem : ∀ x : W, (N ^ n) x = incl e 0 (proj e 0 ((N ^ n) x)) := fun x =>
    ext_of_proj e fun j => by
      rcases eq_or_ne j 0 with rfl | hj0
      · exact (proj_incl_same e 0 _).symm
      · rw [proj_incl_ne e hj0, ← sum_incl_proj e x, map_sum, map_sum]
        have hj : 0 < j.1 := Nat.pos_of_ne_zero (Fin.val_ne_of_ne hj0)
        exact Finset.sum_eq_zero fun k _ => by
          simpa [LinearMap.comp_apply] using LinearMap.congr_fun
            (hN.proj_pow_incl_eq_zero e (r := n) (k := k) (j := j) (by omega)) (proj e k x)
  apply le_antisymm
  · exact fun _ ⟨x, hx⟩ => ⟨proj e 0 ((N ^ n) x), hx ▸ (hpow_mem x).symm⟩
  · have hdiag : ∀ r : ℕ, ∀ (j : Fin (n + 1)) (_ : j.1 + r ≤ n),
        Function.Surjective (proj e j ∘ₗ (N ^ r) ∘ₗ incl e ⟨j.1 + r, by omega⟩) := fun r => by
      induction r with
      | zero => exact fun j _ => by simpa [Module.End.one_eq_id] using Function.surjective_id
      | succ r ih =>
        intro j hjr
        let m : Fin n := ⟨j.1 + r, by omega⟩
        have hkm : (⟨j.1 + (r + 1), by omega⟩ : Fin (n + 1)) = m.succ :=
          Fin.ext (Nat.add_assoc _ _ _).symm
        rw [hkm, hN.proj_pow_succ_incl e (r := r) (k := m.succ) (j := j) (m := m.castSucc)
          (by dsimp [m]) (by dsimp [m]), LinearMap.coe_comp]
        exact (ih j (by omega)).comp (hsurj m)
    rintro _ ⟨v, rfl⟩
    obtain ⟨w, hw⟩ := hdiag n 0 (by simp) v
    exact ⟨incl e ⟨0 + n, by omega⟩ w, by rw [hpow_mem]; exact congrArg (incl e 0) hw⟩

/-- `BottomLayer N n ≃ₗ[R] F 0` for strictly lowering `N` with bijective degree-`(-1)` steps. -/
noncomputable def StrictlyLowersGrade.bottomLayerEquivZero (hN : StrictlyLowersGrade e N)
    (hbij : ∀ j : Fin n, Function.Bijective (proj e j.castSucc ∘ₗ N ∘ₗ incl e j.succ)) :
    BottomLayer N n ≃ₗ[R] F 0 :=
  (BottomLayer.equivRangeOfPowEqZero N (hN.pow_succ_eq_zero e)).trans <|
    (LinearEquiv.ofEq _ _ (hN.range_pow_eq_range_incl_zero e fun j => (hbij j).2)).trans <|
      (LinearEquiv.ofInjective (incl e 0)
        (Function.LeftInverse.injective (proj_incl_same e 0))).symm

/-- `BottomLayer N k` vanishes for `k ≠ n` under bijective degree-`(-1)` steps. -/
theorem StrictlyLowersGrade.subsingleton_bottomLayer_of_ne (hN : StrictlyLowersGrade e N)
    (hbij : ∀ j : Fin n, Function.Bijective (proj e j.castSucc ∘ₗ N ∘ₗ incl e j.succ))
    {k : ℕ} (hk : k ≠ n) : Subsingleton (BottomLayer N k) := by
  rcases lt_or_gt_of_ne hk with hlt | hgt
  · rw [BottomLayer.subsingleton_iff]
    refine inf_le_left.trans ?_
    rw [hN.ker_eq_range_incl_zero e fun j => (hbij j).1,
      ← hN.range_pow_eq_range_incl_zero e fun j => (hbij j).2]
    exact (LinearMap.iterateRange N).mono (by omega)
  · simpa using (Layer.subsingleton_iff_bottomLayer N 0 k).mp
      (Layer.subsingleton_of_pow_eq_zero_of_le N (hN.pow_succ_eq_zero e) (by omega))

end BijectiveStep
end GradedLowering
end Module.End
