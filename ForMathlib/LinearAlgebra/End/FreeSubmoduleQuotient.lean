/-
Copyright (c) 2026 Spin-Jordan Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ForMathlib.LinearAlgebra.End.JordanBlock
import ForMathlib.LinearAlgebra.End.NonFreeCount
import ForMathlib.LinearAlgebra.End.SocleQuotient

/-!
# Free-Submodule Quotient Invariance, Rotated Non-Free Defect, and Uniform Socle-Quotient Shifts

Ring-level (`[Ring R]`, zero finiteness or splitting) homological layer tools:
* `ShortExact.additiveInvariant_nonFreeCount_right_add_defect` and `[HasRankNullity R]` corollary
  `ShortExact.nonFreeCount_right_le_add`, plus `nonFreeCount` functoriality (`_eq_of_equiv`,
  `_prodMap`, `ShortExact.nonFreeCount_eq_of_isFreeNilpotent`, `nonFreeCount_shift`).
* Single-module `finrank_mod_eq_sum_bottomLayer` (`[HasRankNullity R]`, all `n : ℕ`) and uniform
  `bottomLayerEquivShiftOfNonFreeCountLeOne` (`[DivisionRing K] [Module.Finite K V]`, all `r < n`).
* Free-submodule quotient invariance (`apply_i_mem_range_pow_iff_of_isFreeNilpotent_left`,
  `apply_q_mem_range_pow_iff_of_isFreeNilpotent_left`, `bottomLayerEquivOfIsFreeNilpotentLeft`,
  `ker_inf_range_le_map_sup_range_of_isFreeNilpotent_left`), pure-submodule Heller generator
  transport `ker_inf_range_le_span_sup_range_of_isFreeNilpotent`, and all-`n ≥ 2`
  `HasSocleHeight.bottomLayerQuotEquivShift`.
-/

namespace Module.End

open LinearMap

universe u v w

section RotatedDefect

variable {R : Type u} {A E B : Type v} [Ring R]
  [AddCommGroup A] [AddCommGroup E] [AddCommGroup B]
  [Module R A] [Module R E] [Module R B]
  {N_A : Module.End R A} {N_E : Module.End R E} {N_B : Module.End R B}

/-- Exact rotated defect equality for `nonFreeCount` of the quotient `B` in a short exact sequence
`0 → (A, N_A) → (E, N_E) → (B, N_B) → 0` over an arbitrary `[Ring R]`. -/
theorem ShortExact.additiveInvariant_nonFreeCount_right_add_defect
    (S : ShortExact N_A N_E N_B) {α : Type w} [AddCommMonoid α]
    (μ : Module.AdditiveInvariant.{u, v, w} R α)
    (hreg : IsAddLeftRegular (μ.eval E)) {n : ℕ} (hE : N_E ^ n = 0) :
    μ.nonFreeCount N_B n +
        μ.eval (↥(ker (N_A ^ (n - 1))) ⧸
          ((range N_E).comap S.i).submoduleOf (ker (N_A ^ (n - 1)))) +
        μ.eval (↥(ker N_E ⊓ range S.i) ⧸
          (range (N_E ^ (n - 1)) ⊓ range S.i).submoduleOf _) =
      μ.nonFreeCount N_E n + μ.nonFreeCount N_A n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have := subsingleton_of_pow_zero_eq_zero hE
    have := subsingleton_of_pow_zero_eq_zero (S.pow_eq_zero_left hE)
    have := subsingleton_of_pow_zero_eq_zero (S.pow_eq_zero_right hE)
    simp [Module.AdditiveInvariant.nonFreeCount, μ.map_subsingleton]
  · have hle_ker : (range N_E).comap S.i ≤ ker (N_A ^ (n - 1)) := by
      rintro a ⟨e, he⟩
      rw [mem_ker]
      apply S.injective_i
      rw [map_zero, ← comp_apply, comp_pow_eq_pow_comp S.intertwine_i (n - 1), comp_apply, ← he,
        ← Module.End.mul_apply, ← pow_succ, Nat.sub_add_cancel hn, hE, LinearMap.zero_apply]
    let K : Submodule R A := (range N_E).comap S.i
    let P : Submodule R A := ker (N_A ^ (n - 1))
    let ψ : A →ₗ[R] (↥(range N_E ⊔ range S.i) ⧸ (range N_E).submoduleOf _) :=
      ((range N_E).submoduleOf _).mkQ.comp
        (S.i.codRestrict (range N_E ⊔ range S.i) fun a => Submodule.mem_sup_right ⟨a, rfl⟩)
    have hsurj_ψ : Function.Surjective ψ := fun z =>
      Submodule.Quotient.induction_on _ z fun ⟨_, hx⟩ => by
        rcases Submodule.mem_sup.mp hx with ⟨u, hu, _, ⟨a, rfl⟩, rfl⟩
        refine ⟨a, (Submodule.Quotient.eq _).mpr ?_⟩
        change S.i a - (u + S.i a) ∈ range N_E
        simpa [sub_add_cancel_right] using neg_mem hu
    have hker_ψ : ker ψ = K := Submodule.ext fun a => by
      change ((range N_E).submoduleOf _).mkQ ⟨S.i a, _⟩ = 0 ↔ S.i a ∈ range N_E
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      rfl
    have hqSup : μ.eval (↥(range N_E ⊔ range S.i) ⧸ (range N_E).submoduleOf _) =
        μ.eval (↥P ⧸ K.submoduleOf P) + μ.eval ↥(range (N_A ^ (n - 1))) := by
      have e₁ : (A ⧸ K) ≃ₗ[R] (↥(range N_E ⊔ range S.i) ⧸ (range N_E).submoduleOf _) :=
        (Submodule.quotEquivOfEq K (ker ψ) hker_ψ.symm).trans (ψ.quotKerEquivOfSurjective hsurj_ψ)
      have hadd := μ.subquotient_add_of_le (Q := K) (M' := P) (P := ⊤) hle_ker le_top
      rw [← μ.map_equiv e₁, μ.map_equiv (Submodule.quotientEquivSubquotientTop K), hadd,
        ← μ.map_equiv (Submodule.quotientEquivSubquotientTop P),
        μ.map_equiv (LinearMap.quotKerEquivRange (N_A ^ (n - 1)))]
    have hkerA := (S.additiveInvariant_range_pow_sub_one_inf_add_quot μ hE).trans
      (μ.nonFreeCount_add_range_pow_sub_one_eq_ker N_A (S.pow_eq_zero_left hE)).symm
    have hreg_rA : IsAddLeftRegular (μ.eval ↥(range (N_A ^ (n - 1)))) := by
      have hE_eq : μ.eval E = μ.eval ↥(range (N_A ^ (n - 1))) + (μ.eval ↥P + μ.eval B) := by
        rw [μ.add_of_exact S.i S.q S.injective_i S.surjective_q S.exact,
          μ.add_quotient P, μ.map_equiv (LinearMap.quotKerEquivRange (N_A ^ (n - 1)))]
        abel
      exact isAddLeftRegular_of_add (hE_eq ▸ hreg)
    have hq := S.additiveInvariant_nonFreeCount_quot_add μ hreg hE
    rw [hqSup] at hq
    have h1 := congrArg (· + μ.eval (↥(ker N_E ⊓ range S.i) ⧸
      (range (N_E ^ (n - 1)) ⊓ range S.i).submoduleOf _)) hq
    rw [add_assoc (μ.nonFreeCount N_E n), hkerA] at h1
    dsimp only [P, K] at h1
    apply hreg_rA
    dsimp only
    exact (by abel : _ = _).trans (h1.trans (by abel))

/-- Quotient subadditivity `nonFreeCount R N_B n ≤ nonFreeCount R N_E n + nonFreeCount R N_A n`
over `[Ring R] [HasRankNullity R]` (no splitting required). -/
theorem ShortExact.nonFreeCount_right_le_add [HasRankNullity.{v, u} R]
    (S : ShortExact N_A N_E N_B) (hfin : Module.rank R E < Cardinal.aleph0)
    {n : ℕ} (hE : N_E ^ n = 0) :
    nonFreeCount R N_B n ≤ nonFreeCount R N_E n + nonFreeCount R N_A n := by
  have hdef := S.additiveInvariant_nonFreeCount_right_add_defect
    (Module.AdditiveInvariant.rank R) (Cardinal.isAddLeftRegular_of_lt_aleph0 hfin) hE
  have hltE := rank_nonFreeCount_lt_aleph0 N_E n hfin
  have hltA := rank_nonFreeCount_lt_aleph0 N_A n (S.rank_lt_aleph0_left hfin)
  have hle : (Module.AdditiveInvariant.rank R).nonFreeCount N_B n ≤
      (Module.AdditiveInvariant.rank R).nonFreeCount N_E n +
        (Module.AdditiveInvariant.rank R).nonFreeCount N_A n := by
    rw [← hdef, add_assoc]
    exact le_self_add
  simpa [toNat_rank_nonFreeCount N_B n (S.rank_lt_aleph0_right hfin),
    toNat_rank_nonFreeCount N_E n hfin,
    toNat_rank_nonFreeCount N_A n (S.rank_lt_aleph0_left hfin),
    Cardinal.toNat_add hltE hltA] using
    Cardinal.toNat_le_toNat hle (Cardinal.add_lt_aleph0 hltE hltA)

end RotatedDefect

section FinrankAndProd

variable {R : Type u} [Ring R] [HasRankNullity.{v, u} R]

/-- Single-module modular `finrank` identity over `[Ring R] [HasRankNullity R]` for all `n : ℕ`. -/
theorem finrank_mod_eq_sum_bottomLayer {M : Type v} [AddCommGroup M] [Module R M]
    (N : Module.End R M) {n : ℕ} (hN : N ^ n = 0)
    (hfin : Module.rank R M < Cardinal.aleph0) :
    Module.finrank R M % n =
      (∑ k ∈ Finset.range (n - 1), (k + 1) * Module.finrank R (BottomLayer N k)) % n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have := subsingleton_of_pow_zero_eq_zero hN
    simp [Module.finrank_zero_of_subsingleton]
  · have hsum := sum_mul_finrank_bottomLayer_eq N hN hfin
    rw [show Finset.range n = insert (n - 1) (Finset.range (n - 1)) from by
          rw [← Finset.range_add_one, Nat.sub_add_cancel hn],
      Finset.sum_insert Finset.notMem_range_self] at hsum
    conv at hsum => lhs; arg 1; arg 1; rw [Nat.sub_add_cancel hn]
    rw [← hsum, Nat.mul_add_mod]

/-- Additivity of `nonFreeCount` on a binary product over `[Ring R] [HasRankNullity R]`. -/
theorem nonFreeCount_prodMap {M₁ M₂ : Type v} [AddCommGroup M₁] [Module R M₁]
    [AddCommGroup M₂] [Module R M₂] (N₁ : Module.End R M₁) (N₂ : Module.End R M₂) (n : ℕ)
    (h₁ : Module.rank R M₁ < Cardinal.aleph0) (h₂ : Module.rank R M₂ < Cardinal.aleph0) :
    nonFreeCount R (N₁.prodMap N₂) n = nonFreeCount R N₁ n + nonFreeCount R N₂ n := by
  rw [nonFreeCount, nonFreeCount, nonFreeCount, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hlt : ∀ {X : Type v} [AddCommGroup X] [Module R X] (N : Module.End R X),
      Module.rank R X < Cardinal.aleph0 → Module.rank R (BottomLayer N k) < Cardinal.aleph0 :=
    fun N hX => lt_of_le_of_lt (le_trans (le_add_self.trans_eq
      ((Module.AdditiveInvariant.rank R).add_quotient _).symm) (Submodule.rank_le _)) hX
  have hrank : Module.rank R (BottomLayer (N₁.prodMap N₂) k) =
      Module.rank R (BottomLayer N₁ k) + Module.rank R (BottomLayer N₂ k) :=
    ((Module.AdditiveInvariant.rank R).map_equiv (BottomLayer.prodEquiv N₁ N₂ k)).trans
      ((Module.AdditiveInvariant.rank R).map_prod _ _)
  exact toNat_eq_add_of_cardinal_eq hrank
    (hrank ▸ Cardinal.add_lt_aleph0 (hlt N₁ h₁) (hlt N₂ h₂))

end FinrankAndProd

section NonFreeFunctoriality

variable {R : Type*} [Ring R]

theorem nonFreeCount_eq_of_equiv {M₁ M₂ : Type*} [AddCommGroup M₁] [Module R M₁]
    [AddCommGroup M₂] [Module R M₂] {N₁ : Module.End R M₁} {N₂ : Module.End R M₂}
    (e : M₁ ≃ₗ[R] M₂) (he : e.toLinearMap ∘ₗ N₁ = N₂ ∘ₗ e.toLinearMap) (n : ℕ) :
    nonFreeCount R N₁ n = nonFreeCount R N₂ n :=
  Finset.sum_congr rfl fun k _ => (BottomLayer.equiv e he k).finrank_eq

theorem nonFreeCount_shift (R : Type*) [Ring R] [StrongRankCondition R] (d n : ℕ) :
    nonFreeCount R (JordanBlock.shift R d) n = if 1 ≤ d ∧ d < n then 1 else 0 := by
  split_ifs with h
  · rw [nonFreeCount, Finset.sum_eq_single (d - 1)]
    · rw [(JordanBlock.bottomLayerEquiv R h.1).finrank_eq, Module.finrank_self]
    · intro k _ hne
      have := JordanBlock.subsingleton_bottomLayer R (Or.inr hne)
      exact Module.finrank_zero_of_subsingleton
    · intro hnot
      exact absurd (Finset.mem_range.mpr (by omega)) hnot
  · refine Finset.sum_eq_zero fun k hk => ?_
    have := Finset.mem_range.mp hk
    have := JordanBlock.subsingleton_bottomLayer R (d := d) (k := k) (by omega)
    exact Module.finrank_zero_of_subsingleton

end NonFreeFunctoriality

section DivisionRingShiftEquiv

/-- Uniform `BottomLayer` classification for `nonFreeCount K N n ≤ 1` across all `r < n`
(including `r = 0`). -/
noncomputable def bottomLayerEquivShiftOfNonFreeCountLeOne {K : Type u} {V : Type v}
    [DivisionRing K] [AddCommGroup V] [Module K V] [Module.Finite K V]
    (N : Module.End K V) {n r : ℕ} (hN : N ^ n = 0) (hle : nonFreeCount K N n ≤ 1)
    (hmod : Module.finrank K V % n = r) {k : ℕ} (hk : k < n - 1) :
    BottomLayer N k ≃ₗ[K] BottomLayer (JordanBlock.shift K r) k :=
  if hkr : 1 ≤ r ∧ k = r - 1 then
    have hbot := finrank_bottomLayer_of_nonFreeCount_le_one N hN hle hkr.1 hmod
    let e₁ : BottomLayer N k ≃ₗ[K] K :=
      ((Module.finBasisOfFinrankEq K (BottomLayer N k) (hkr.2 ▸ hbot.1)).equivFun).trans
        (LinearEquiv.funUnique (Fin 1) K K)
    e₁.trans ((JordanBlock.bottomLayerEquiv K hkr.1).symm.trans
      (Submodule.subquotientEquivOfEq (by rw [hkr.2]) (by rw [hkr.2])))
  else
    have : Subsingleton (BottomLayer N k) :=
      if hr0 : r = 0 then
        ((isFreeNilpotent_iff_subsingleton_bottomLayer N n).mp
          (isFreeNilpotent_of_nonFreeCount_le_one_of_mod_eq_zero N hN hle (hr0 ▸ hmod))).2 k hk
      else (finrank_bottomLayer_of_nonFreeCount_le_one N hN hle (Nat.pos_of_ne_zero hr0) hmod).2
        k hk fun h => hkr ⟨Nat.pos_of_ne_zero hr0, h⟩
    have : Subsingleton (BottomLayer (JordanBlock.shift K r) k) :=
      JordanBlock.subsingleton_bottomLayer K (by omega)
    LinearEquiv.ofSubsingleton _ _

end DivisionRingShiftEquiv

section FreeSubmoduleQuotient

variable {R F E Q : Type*} [Ring R]
  [AddCommGroup F] [AddCommGroup E] [AddCommGroup Q]
  [Module R F] [Module R E] [Module R Q]
  {N_F : Module.End R F} {N_E : Module.End R E} {N_Q : Module.End R Q}

theorem ShortExact.nonFreeCount_eq_of_isFreeNilpotent
    (S : ShortExact N_F N_E N_Q) {n : ℕ} (hF : IsFreeNilpotent N_E n) :
    nonFreeCount R N_Q n = nonFreeCount R N_F n :=
  Finset.sum_nbij (fun k => n - 2 - k)
    (fun k hk => Finset.mem_range.mpr (by have := Finset.mem_range.mp hk; omega))
    (fun k₁ hk₁ k₂ hk₂ h => by
      dsimp only at h
      have := Finset.mem_range.mp hk₁
      have := Finset.mem_range.mp hk₂
      omega)
    (fun j hj => ⟨n - 2 - j, Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; omega), by
      dsimp only; have := Finset.mem_range.mp hj; omega⟩)
    fun k hk => by
      have hk' := Finset.mem_range.mp hk
      have hidx : n - 2 - (n - 2 - k) = k := by omega
      exact ((Submodule.subquotientEquivOfEq (by rw [hidx]) (by rw [hidx])).symm.trans
        (S.hellerEquiv hF (k := n - 2 - k) (by omega))).finrank_eq

section FreeLeft

variable (S : ShortExact N_F N_E N_Q) {n : ℕ} (hE : N_E ^ n = 0) (hF : IsFreeNilpotent N_F n)
include S hE hF

/-- Preimage of `range (N_E ^ k)` in an `n`-free submodule `F` (`k ≤ n`) over `[Ring R]`. -/
theorem ShortExact.apply_i_mem_range_pow_iff_of_isFreeNilpotent_left
    {k : ℕ} (hk : k ≤ n) (x : F) :
    S.i x ∈ range (N_E ^ k) ↔ x ∈ range (N_F ^ k) := by
  refine ⟨fun ⟨e, he⟩ => ?_, fun h => mapsTo_range_pow S.intertwine_i k h⟩
  have hxker : x ∈ ker (N_F ^ (n - k)) := mem_ker.mpr <| S.injective_i <| by
    rw [map_zero, ← comp_apply, comp_pow_eq_pow_comp S.intertwine_i (n - k), comp_apply, ← he,
      ← Module.End.mul_apply, ← pow_add, Nat.sub_add_cancel hk, hE, LinearMap.zero_apply]
  exact (Nat.sub_sub_self hk ▸ hF (n - k) (Nat.sub_le n k)) ▸ hxker

/-- Free-submodule quotient preserves `range (N ^ k)` for all `k ≤ n` and every
`v ∈ ker (N_E ^ (n - k))` over an arbitrary `[Ring R]`. -/
theorem ShortExact.apply_q_mem_range_pow_iff_of_isFreeNilpotent_left
    {k : ℕ} (hk : k ≤ n) {v : E} (hv : v ∈ ker (N_E ^ (n - k))) :
    S.q v ∈ range (N_Q ^ k) ↔ v ∈ range (N_E ^ k) := by
  refine ⟨fun ⟨b, hb⟩ => ?_, fun h => mapsTo_range_pow S.intertwine_q k h⟩
  obtain ⟨e, rfl⟩ := S.surjective_q b
  obtain ⟨x, hx⟩ : v - (N_E ^ k) e ∈ range S.i := by
    rw [S.range_i_eq_ker_q, mem_ker, map_sub, ← comp_apply,
      comp_pow_eq_pow_comp S.intertwine_q k, comp_apply, hb, sub_self]
  have hxker : x ∈ ker (N_F ^ (n - k)) := mem_ker.mpr <| S.injective_i <| by
    rw [map_zero, ← comp_apply, comp_pow_eq_pow_comp S.intertwine_i (n - k), comp_apply, hx,
      map_sub, mem_ker.mp hv, ← Module.End.mul_apply, ← pow_add, Nat.sub_add_cancel hk, hE,
      LinearMap.zero_apply, sub_self]
  obtain ⟨y, hy⟩ : x ∈ range (N_F ^ k) :=
    (Nat.sub_sub_self hk ▸ hF (n - k) (Nat.sub_le n k)) ▸ hxker
  exact ⟨S.i y + e, by
    rw [map_add, ← comp_apply, ← comp_pow_eq_pow_comp S.intertwine_i k, comp_apply, hy, hx,
      sub_add_cancel]⟩

/-- Quotienting by an `n`-free submodule induces `BottomLayer N_E k ≃ₗ[R] BottomLayer N_Q k`
via `BottomLayer.map S.intertwine_q k` for all `k ≠ n - 1` over an arbitrary `[Ring R]`. -/
noncomputable def ShortExact.bottomLayerEquivOfIsFreeNilpotentLeft {k : ℕ} (hk : k ≠ n - 1) :
    BottomLayer N_E k ≃ₗ[R] BottomLayer N_Q k :=
  LinearEquiv.ofBijective (BottomLayer.map S.intertwine_q k) <| by
    by_cases hkn : n ≤ k
    · have : Subsingleton (BottomLayer N_E k) := by
        simpa using (Layer.subsingleton_iff_bottomLayer N_E 0 k).mp
          (Layer.subsingleton_of_pow_eq_zero_of_le N_E hE (by omega))
      have : Subsingleton (BottomLayer N_Q k) := by
        simpa using (Layer.subsingleton_iff_bottomLayer N_Q 0 k).mp
          (Layer.subsingleton_of_pow_eq_zero_of_le N_Q (S.pow_eq_zero_right hE) (by omega))
      exact ⟨fun _ _ _ => Subsingleton.elim _ _, fun y => ⟨0, Subsingleton.elim _ y⟩⟩
    · have hk1 : k + 1 < n := by omega
      refine ⟨(Submodule.subquotientMap_injective_iff _ _ _).mpr fun v ⟨⟨hvker, _⟩, hmem⟩ =>
          ⟨hvker, (S.apply_q_mem_range_pow_iff_of_isFreeNilpotent_left hE hF hk1.le
            ((iterateKer N_E).mono (show 1 ≤ n - (k + 1) by omega)
              (by simpa [pow_one] using hvker))).mp hmem.2⟩,
        fun z => Submodule.Quotient.induction_on _ z fun ⟨b, hbker, b', hb'⟩ => ?_⟩
      obtain ⟨e, rfl⟩ := S.surjective_q b'
      have hqe : S.q ((N_E ^ k) e) = b :=
        (LinearMap.congr_fun (comp_pow_eq_pow_comp S.intertwine_q k) e).trans hb'
      have hNE : N_E ((N_E ^ k) e) ∈ range S.i := by
        rw [S.range_i_eq_ker_q, mem_ker, ← comp_apply, S.intertwine_q, comp_apply, hqe,
          mem_ker.mp hbker]
      obtain ⟨x, hx⟩ := hNE
      have hxran : x ∈ range (N_F ^ (k + 1)) :=
        (S.apply_i_mem_range_pow_iff_of_isFreeNilpotent_left hE hF hk1.le x).mp
          ⟨e, by rw [pow_succ', Module.End.mul_apply, ← hx]⟩
      obtain ⟨y, hy⟩ := hxran
      have hv_ker : (N_E ^ k) e - S.i ((N_F ^ k) y) ∈ ker N_E := mem_ker.mpr <| by
        rw [map_sub, ← comp_apply (f := N_E) (g := S.i), ← S.intertwine_i, comp_apply,
          ← Module.End.mul_apply (f := N_F), ← pow_succ', hy, hx, sub_self]
      have hv_ran : (N_E ^ k) e - S.i ((N_F ^ k) y) ∈ range (N_E ^ k) :=
        ⟨e - S.i y, by
          rw [map_sub, ← comp_apply, ← comp_pow_eq_pow_comp S.intertwine_i k, comp_apply]⟩
      refine ⟨Submodule.Quotient.mk ⟨(N_E ^ k) e - S.i ((N_F ^ k) y), hv_ker, hv_ran⟩,
        congrArg Submodule.Quotient.mk (Subtype.ext ?_)⟩
      change S.q ((N_E ^ k) e - S.i ((N_F ^ k) y)) = b
      rw [map_sub, S.q_apply_i, sub_zero, hqe]

@[simp] theorem ShortExact.bottomLayerEquivOfIsFreeNilpotentLeft_toLinearMap
    {k : ℕ} (hk : k ≠ n - 1) :
    (S.bottomLayerEquivOfIsFreeNilpotentLeft hE hF hk).toLinearMap =
      BottomLayer.map S.intertwine_q k :=
  rfl

/-- Free-submodule quotient preserves socle-generation bounds for all `k ≠ n - 1`. -/
theorem ShortExact.ker_inf_range_le_map_sup_range_of_isFreeNilpotent_left
    {k : ℕ} (hk : k ≠ n - 1) {L : Submodule R E}
    (hL : ker N_E ⊓ range (N_E ^ k) ≤ L ⊔ range (N_E ^ (k + 1))) :
    ker N_Q ⊓ range (N_Q ^ k) ≤ L.map S.q ⊔ range (N_Q ^ (k + 1)) := by
  intro b hb
  obtain ⟨z, hz⟩ := (S.bottomLayerEquivOfIsFreeNilpotentLeft hE hF hk).surjective
    (Submodule.Quotient.mk ⟨b, hb⟩)
  obtain ⟨⟨v, hv⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ z
  have hdiff : S.q v - b ∈ range (N_Q ^ (k + 1)) :=
    ((Submodule.Quotient.eq ((ker N_Q ⊓ range (N_Q ^ (k + 1))).submoduleOf _)).mp hz).2
  rcases Submodule.mem_sup.mp (hL hv) with ⟨l, hl, r, hr, rfl⟩
  rw [show b = S.q l + (S.q r - (S.q (l + r) - b)) by rw [map_add]; abel]
  exact Submodule.add_mem_sup (Submodule.mem_map_of_mem hl)
    (sub_mem (mapsTo_range_pow S.intertwine_q (k + 1) hr) hdiff)

end FreeLeft

/-- Pure-submodule Heller generator transport over `[Ring R]`: in a short exact sequence with
`n`-free middle term `N_E` and `S.i a = N_E x`, if `S.q x` generates `BottomLayer N_B (n - 2 - k)`,
then `(N_A ^ k) a` generates `BottomLayer N_A k`. -/
theorem ShortExact.ker_inf_range_le_span_sup_range_of_isFreeNilpotent
    (S : ShortExact N_F N_E N_Q) {n k : ℕ} (hF : IsFreeNilpotent N_E n) (hk : k < n - 1)
    {x : E} {a : F} (hxm : x ∈ range (N_E ^ (n - 2 - k))) (hia : S.i a = N_E x)
    (hspan : ker N_Q ⊓ range (N_Q ^ (n - 2 - k)) ≤
      (R ∙ S.q x) ⊔ range (N_Q ^ (n - 2 - k + 1))) :
    ker N_F ⊓ range (N_F ^ k) ≤ (R ∙ (N_F ^ k) a) ⊔ range (N_F ^ (k + 1)) := by
  have hpow : N_E ^ (k + (n - 2 - k) + 2) = 0 := by
    rw [show k + (n - 2 - k) + 2 = n by omega]
    exact hF.pow_eq_zero
  have hker : ker (N_E ^ (k + 1)) ≤ range (N_E ^ (n - 2 - k + 1)) := by
    rw [show n - 2 - k + 1 = n - (k + 1) by omega]
    exact (hF (k + 1) (by omega)).le
  have hxQ : S.q x ∈ ker N_Q ⊓ range (N_Q ^ (n - 2 - k)) :=
    ⟨mem_ker.mpr <| by
        rw [← comp_apply, ← S.intertwine_q, comp_apply, ← hia, S.q_apply_i],
      mapsTo_range_pow S.intertwine_q (n - 2 - k) hxm⟩
  have haF : (N_F ^ k) a ∈ ker N_F ⊓ range (N_F ^ k) :=
    ⟨mem_ker.mpr <| S.injective_i <| by
        obtain ⟨y, hy⟩ := hxm
        rw [map_zero, ← comp_apply (f := S.i), S.intertwine_i, comp_apply, ← comp_apply (f := S.i),
          comp_pow_eq_pow_comp S.intertwine_i k, comp_apply, hia, ← hy,
          ← Module.End.mul_apply, ← pow_succ', ← Module.End.mul_apply, ← pow_succ,
          ← Module.End.mul_apply, ← pow_add,
          show k + 1 + 1 + (n - 2 - k) = n by omega, hF.pow_eq_zero, LinearMap.zero_apply],
      ⟨a, rfl⟩⟩
  let e := S.hellerEquivOfKerLeRange hpow hker
  have hmk := S.hellerEquivOfKerLeRange_mk hpow hker hxm hia hxQ haF
  intro u hu
  obtain ⟨z, hz⟩ := e.surjective (Submodule.Quotient.mk ⟨u, hu⟩)
  obtain ⟨⟨b, hb⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ z
  rcases Submodule.mem_sup.mp (hspan hb) with ⟨_, hrx, w, hw, rfl⟩
  obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hrx
  have hz_eq : (Submodule.Quotient.mk ⟨r • S.q x + w, hb⟩ : BottomLayer N_Q (n - 2 - k)) =
      r • Submodule.Quotient.mk ⟨S.q x, hxQ⟩ := by
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.eq]
    change (r • S.q x + w) - r • S.q x ∈ ker N_Q ⊓ range (N_Q ^ (n - 2 - k + 1))
    rw [add_sub_cancel_left]
    exact ⟨by simpa [add_sub_cancel_left] using sub_mem hb.1 (Submodule.smul_mem _ r hxQ.1), hw⟩
  have heq : (Submodule.Quotient.mk ⟨u, hu⟩ : BottomLayer N_F k) =
      Submodule.Quotient.mk ⟨r • (N_F ^ k) a, Submodule.smul_mem _ r haF⟩ := by
    rw [← hz, hz_eq, map_smul, hmk, ← Submodule.Quotient.mk_smul]
    rfl
  have hsub : u - r • (N_F ^ k) a ∈ range (N_F ^ (k + 1)) :=
    ((Submodule.Quotient.eq ((ker N_F ⊓ range (N_F ^ (k + 1))).submoduleOf _)).mp heq).2
  rw [show u = r • (N_F ^ k) a + (u - r • (N_F ^ k) a) by abel]
  exact Submodule.add_mem_sup (Submodule.mem_span_singleton.mpr ⟨r, rfl⟩) hsub

end FreeSubmoduleQuotient

section UniformSocleQuotient

/-- Uniform all-`n ≥ 2` socle-quotient shift equivalence over an arbitrary `[Ring R]`:
absorbs `n = 2` (`IsFreeNilpotent`) and `3 ≤ n` (`BottomLayer (n - 3) ≃ₗ[R] L ≃ₗ[R] R`) into one
equivalence `BottomLayer h.quotEnd k ≃ₗ[R] BottomLayer (JordanBlock.shift R (n - 2)) k`. -/
noncomputable def HasSocleHeight.bottomLayerQuotEquivShift {R : Type u} [Ring R] {M : Type v}
    [AddCommGroup M] [Module R M] {N : Module.End R M} {L : Submodule R M} {n : ℕ}
    (hn : 2 ≤ n) (hN : N ^ n = 0) (h : HasSocleHeight N L (n - 2))
    (hsub : ∀ k < n - 2, Subsingleton (BottomLayer N k))
    (hsurj : ker N ⊓ range (N ^ (n - 2)) ≤ L ⊔ range (N ^ (n - 1)))
    (eL : ↥L ≃ₗ[R] R) {k : ℕ} (hk : k < n - 1) :
    BottomLayer h.quotEnd k ≃ₗ[R] BottomLayer (JordanBlock.shift R (n - 2)) k :=
  if h3 : 3 ≤ n ∧ k = n - 3 then
    ((Submodule.subquotientEquivOfEq (by rw [h3.2]) (by rw [h3.2])).trans
      ((h.bottomLayer_quot_sub_three_equiv h3.1 hsub).trans eL)).trans
      ((JordanBlock.bottomLayerEquiv R (by omega)).symm.trans
        (Submodule.subquotientEquivOfEq (by rw [h3.2]; rfl) (by rw [h3.2]; rfl)))
  else
    have : Subsingleton (BottomLayer h.quotEnd k) :=
      if hn2 : n = 2 then by
        subst hn2
        exact ((isFreeNilpotent_iff_subsingleton_bottomLayer h.quotEnd 2).mp
          (h.isFreeNilpotent_quot_of_two hN hsurj)).2 k hk
      else h.subsingleton_bottomLayer_quot_of_ne_sub_three (by omega) hsub hsurj k hk
        fun heq => h3 ⟨by omega, heq⟩
    have : Subsingleton (BottomLayer (JordanBlock.shift R (n - 2)) k) :=
      JordanBlock.subsingleton_bottomLayer R (by omega)
    LinearEquiv.ofSubsingleton _ _

/-- Quotienting `(E, N)` (`N ^ n = 0`, vanishing layers `< n - 2`) by `(R ∙ u) ⊔ F`, where `F` is
`n`-free invariant, `u ∈ ker N` generates `BottomLayer N (n - 2)`, and
`r • u ∈ range (N ^ (n - 1)) → r = 0`, yields `BottomLayer ≃ₗ[R] BottomLayer (shift R (n - 2))`
for all `k < n - 1` over an arbitrary `[Ring R]`. -/
noncomputable def bottomLayerQuotSupEquivShiftOfIsFreeNilpotent {R : Type u} [Ring R] {E : Type v}
    [AddCommGroup E] [Module R E] {N : Module.End R E} {n : ℕ} (hn : 2 ≤ n) (hN : N ^ n = 0)
    {F : Submodule R E} (hFinv : ∀ x ∈ F, N x ∈ F) (hFfree : IsFreeNilpotent (N.restrict hFinv) n)
    {u : E} (hu : u ∈ ker N) (hsub : ∀ j < n - 2, Subsingleton (BottomLayer N j))
    (hspan : ker N ⊓ range (N ^ (n - 2)) ≤ (R ∙ u) ⊔ range (N ^ (n - 1)))
    (hdisj : ∀ r : R, r • u ∈ range (N ^ (n - 1)) → r = 0) {k : ℕ} (hk : k < n - 1) :
    BottomLayer (Submodule.mapQ ((R ∙ u) ⊔ F) ((R ∙ u) ⊔ F) N (sup_le
      (Submodule.span_le.mpr <| Set.singleton_subset_iff.mpr <| by
        change N u ∈ (R ∙ u) ⊔ F
        rw [mem_ker.mp hu]
        exact zero_mem _)
      fun x hx => Submodule.mem_sup_right (hFinv x hx))) k ≃ₗ[R]
      BottomLayer (JordanBlock.shift R (n - 2)) k := by
  let S_free := ShortExact.ofInvariantSubmodule N F hFinv
  let N_Q : Module.End R (E ⧸ F) := Submodule.mapQ F F N hFinv
  have hNQ : N_Q ^ n = 0 := S_free.pow_eq_zero_right hN
  let z : E ⧸ F := F.mkQ u
  let L : Submodule R (E ⧸ F) := R ∙ z
  have hL_zero : ∀ r : R, r • z ∈ range (N_Q ^ (n - 1)) → r = 0 := fun r hr => hdisj r <|
    (S_free.apply_q_mem_range_pow_iff_of_isFreeNilpotent_left hN hFfree (Nat.sub_le n 1) (by
      rw [show n - (n - 1) = 1 by omega, pow_one]
      exact Submodule.smul_mem _ r hu)).mp (by rw [map_smul]; exact hr)
  have hsub_Q : ∀ j < n - 2, Subsingleton (BottomLayer N_Q j) := fun j hj =>
    have := hsub j hj
    (S_free.bottomLayerEquivOfIsFreeNilpotentLeft hN hFfree (by omega)).symm.toEquiv.subsingleton
  have hSH : HasSocleHeight N_Q L (n - 2) :=
    HasSocleHeight.of_subsingleton_lt_sub_two hn hsub_Q
      (Submodule.span_le.mpr <| Set.singleton_subset_iff.mpr <| mem_ker.mpr <| by
        change F.mkQ (N u) = 0
        rw [mem_ker.mp hu, map_zero])
      (Submodule.disjoint_def.mpr fun _ hyL hyR => by
        obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hyL
        simp [hL_zero r hyR])
  have hsurj_Q : ker N_Q ⊓ range (N_Q ^ (n - 2)) ≤ L ⊔ range (N_Q ^ (n - 1)) := by
    have h := S_free.ker_inf_range_le_map_sup_range_of_isFreeNilpotent_left hN hFfree
      (k := n - 2) (by omega) (show ker N ⊓ range (N ^ (n - 2)) ≤ (R ∙ u) ⊔ range (N ^ (n - 2 + 1))
        by rwa [show n - 2 + 1 = n - 1 by omega])
    rwa [show n - 2 + 1 = n - 1 by omega, Submodule.map_span, Set.image_singleton] at h
  let eL : ↥L ≃ₗ[R] R := (LinearEquiv.ofBijective
    ((LinearMap.toSpanSingleton R (E ⧸ F) z).codRestrict L fun r =>
      Submodule.mem_span_singleton.mpr ⟨r, rfl⟩)
    ⟨fun r₁ r₂ h => sub_eq_zero.mp (hL_zero (r₁ - r₂) <| by
      rw [sub_smul, sub_eq_zero.mpr (show r₁ • z = r₂ • z from congrArg Subtype.val h)]
      exact zero_mem _),
     fun ⟨_, hy⟩ =>
       let ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hy
       ⟨r, Subtype.ext hr⟩⟩).symm
  have hL_eq : L = ((R ∙ u) ⊔ F).map F.mkQ := by
    rw [Submodule.map_sup, Submodule.map_span, Set.image_singleton,
      show F.map F.mkQ = ⊥ from le_antisymm
        (Submodule.map_le_iff_le_comap.mpr (by rw [Submodule.comap_bot, Submodule.ker_mkQ])) bot_le,
      sup_bot_eq]
  let eQ : ((E ⧸ F) ⧸ L) ≃ₗ[R] E ⧸ ((R ∙ u) ⊔ F) :=
    (Submodule.quotEquivOfEq L _ hL_eq).trans
      (Submodule.quotientQuotientEquivQuotient F _ le_sup_right)
  exact (BottomLayer.equiv eQ.symm (symm_comp_eq_comp_symm <|
      LinearMap.ext fun w => Submodule.Quotient.induction_on _ w fun q =>
        Submodule.Quotient.induction_on _ q fun _ => rfl) k).trans
    (hSH.bottomLayerQuotEquivShift hn hNQ hsub_Q hsurj_Q eL hk)

end UniformSocleQuotient

end Module.End
