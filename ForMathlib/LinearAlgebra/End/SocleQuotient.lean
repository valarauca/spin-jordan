/-
Copyright (c) 2026 Spin-Jordan Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ForMathlib.LinearAlgebra.End.BottomLayer
import ForMathlib.LinearAlgebra.End.NilpotentHomology
import Mathlib.Algebra.Module.Projective

/-!
# Algebraic Height-`r` Socle-Quotient Theorem

Given `N : Module.End R M` over an arbitrary ring `[Ring R]` and an `N`-socle submodule `L ≤ ker N`
of exact height `r` (`L ≤ range (N ^ r)` and `Disjoint L (range (N ^ (r + 1)))`), this file
determines the exact effect of passing to `M ⧸ L` on `range (N ^ j)` and `BottomLayer N k`.
-/

namespace Module.End

open LinearMap

universe u v w

/-- A submodule `L ≤ ker N` has exact socle height `r` if `L ≤ range (N ^ r)` and `L` is disjoint
from `range (N ^ (r + 1))`. -/
structure HasSocleHeight {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    (N : Module.End R M) (L : Submodule R M) (r : ℕ) : Prop where
  le_ker : L ≤ ker N
  le_range : L ≤ range (N ^ r)
  disjoint_range_succ : Disjoint L (range (N ^ (r + 1)))

theorem toNat_eq_add_of_cardinal_eq {a b c : Cardinal} (heq : a = b + c)
    (ha : a < Cardinal.aleph0) : a.toNat = b.toNat + c.toNat :=
  (congrArg Cardinal.toNat heq).trans (Cardinal.toNat_add
    (lt_of_le_of_lt le_self_add (heq ▸ ha)) (lt_of_le_of_lt le_add_self (heq ▸ ha)))

section RingTheory

variable {R : Type u} [Ring R] {M : Type v} [AddCommGroup M] [Module R M]
  {N : Module.End R M} {L : Submodule R M}

section FixedHeight

variable {r : ℕ} (h : HasSocleHeight N L r)
include h

/-- Endomorphism induced by `N` on the quotient `M ⧸ L`. -/
def HasSocleHeight.quotEnd : Module.End R (M ⧸ L) :=
  Submodule.mapQ L L N fun _ hx => by simp [mem_ker.mp (h.le_ker hx)]

theorem HasSocleHeight.intertwine_mkQ : L.mkQ ∘ₗ N = h.quotEnd ∘ₗ L.mkQ :=
  LinearMap.ext fun _ => rfl

theorem HasSocleHeight.quotEnd_pow_mkQ (j : ℕ) (x : M) :
    (h.quotEnd ^ j) (L.mkQ x) = L.mkQ ((N ^ j) x) :=
  (LinearMap.congr_fun (comp_pow_eq_pow_comp h.intertwine_mkQ j) x).symm

/-- Canonical short exact sequence `0 → L → M → M ⧸ L → 0` intertwining `0`, `N`, `h.quotEnd`. -/
def HasSocleHeight.shortExact : ShortExact (0 : Module.End R ↥L) N h.quotEnd where
  i := L.subtype
  q := L.mkQ
  injective_i := L.injective_subtype
  surjective_q := L.mkQ_surjective
  exact := LinearMap.exact_iff.mpr (by rw [Submodule.ker_mkQ, Submodule.range_subtype])
  intertwine_i := LinearMap.ext fun ⟨_, hx⟩ => (mem_ker.mp (h.le_ker hx)).symm
  intertwine_q := h.intertwine_mkQ

theorem HasSocleHeight.le_range_of_le {j : ℕ} (hj : j ≤ r) : L ≤ range (N ^ j) :=
  h.le_range.trans ((iterateRange N).mono hj)

theorem HasSocleHeight.disjoint_range_of_lt {j : ℕ} (hj : r < j) : Disjoint L (range (N ^ j)) :=
  h.disjoint_range_succ.mono_right ((iterateRange N).mono hj)

theorem HasSocleHeight.apply_eq_zero_of_mem_of_le {k : ℕ} (hk : r ≤ k) {x : M}
    (hxL : N x ∈ L) (hxR : x ∈ range (N ^ k)) : N x = 0 := by
  obtain ⟨y, rfl⟩ := hxR
  exact show N ((N ^ k) y) ∈ (⊥ : Submodule R M) from h.disjoint_range_succ.eq_bot ▸
    ⟨hxL, (iterateRange N).mono (Nat.succ_le_succ hk) ⟨y, by rw [pow_succ', Module.End.mul_apply]⟩⟩

theorem HasSocleHeight.comap_range_pow (j : ℕ) :
    (range (h.quotEnd ^ j)).comap L.mkQ = range (N ^ j) ⊔ L := by
  ext x
  simp only [Submodule.mem_comap, mem_range, Submodule.mem_sup]
  refine ⟨fun ⟨z, hz⟩ => ?_, fun ⟨_, ⟨y, hy⟩, l, hl, hadd⟩ => ⟨L.mkQ y, by
    rw [h.quotEnd_pow_mkQ, ← hadd, map_add, hy, Submodule.mkQ_apply, Submodule.mkQ_apply,
      (Submodule.Quotient.mk_eq_zero L).mpr hl, add_zero]⟩⟩
  obtain ⟨y, rfl⟩ := L.mkQ_surjective z
  exact ⟨(N ^ j) y, ⟨y, rfl⟩, x - (N ^ j) y, (Submodule.Quotient.mk_eq_zero L).mp
    (by rw [← Submodule.mkQ_apply, map_sub, ← h.quotEnd_pow_mkQ, hz, sub_self]), by abel⟩

theorem HasSocleHeight.comap_ker : (ker h.quotEnd).comap L.mkQ = L.comap N := by
  ext x
  simp [HasSocleHeight.quotEnd, Submodule.Quotient.mk_eq_zero]

theorem HasSocleHeight.comap_ker_inf_range_pow_self :
    (ker h.quotEnd ⊓ range (h.quotEnd ^ r)).comap L.mkQ = ker N ⊓ range (N ^ r) := by
  rw [Submodule.comap_inf, h.comap_ker, h.comap_range_pow, sup_eq_left.mpr h.le_range]
  exact le_antisymm
    (fun _ ⟨hxN, hxR⟩ => ⟨mem_ker.mpr (h.apply_eq_zero_of_mem_of_le le_rfl hxN hxR), hxR⟩)
    (inf_le_inf_right _ fun _ hx => by simp [mem_ker.mp hx])

theorem HasSocleHeight.comap_ker_inf_range_pow_of_lt {k : ℕ} (hk : r < k) :
    (ker h.quotEnd ⊓ range (h.quotEnd ^ k)).comap L.mkQ = (ker N ⊓ range (N ^ k)) ⊔ L := by
  rw [Submodule.comap_inf, h.comap_ker, h.comap_range_pow]
  have hker : ker N ≤ L.comap N := fun _ hx => by simp [mem_ker.mp hx]
  refine le_antisymm (fun _ ⟨hxN, hxR⟩ => ?_)
    (sup_le (inf_le_inf hker le_sup_left) (le_inf (h.le_ker.trans hker) le_sup_right))
  rcases Submodule.mem_sup.mp hxR with ⟨u, huR, l, hl, rfl⟩
  have hNuL : N u ∈ L := by
    change N (u + l) ∈ L at hxN
    rwa [map_add, mem_ker.mp (h.le_ker hl), add_zero] at hxN
  exact Submodule.add_mem_sup ⟨mem_ker.mpr (h.apply_eq_zero_of_mem_of_le hk.le hNuL huR), huR⟩ hl

theorem HasSocleHeight.disjoint_ker_inf_range_pow_of_lt {k : ℕ} (hk : r < k) :
    Disjoint (ker N ⊓ range (N ^ k)) L :=
  (h.disjoint_range_of_lt hk).symm.mono_left inf_le_right

theorem HasSocleHeight.comap_ker_inf_range_pow_of_gt {k : ℕ} (hk : k < r) :
    (ker h.quotEnd ⊓ range (h.quotEnd ^ k)).comap L.mkQ = L.comap N ⊓ range (N ^ k) := by
  rw [Submodule.comap_inf, h.comap_ker, h.comap_range_pow,
    sup_eq_left.mpr (h.le_range_of_le hk.le)]

theorem HasSocleHeight.exists_mem_range_pow_apply_eq {k : ℕ} (hk : k < r) {l : M} (hl : l ∈ L) :
    ∃ x ∈ range (N ^ k), N x = l := by
  obtain ⟨y, rfl⟩ := h.le_range hl
  refine ⟨(N ^ (r - 1)) y, (iterateRange N).mono (Nat.le_sub_one_of_lt hk) ⟨y, rfl⟩, ?_⟩
  rw [← Module.End.mul_apply, ← pow_succ', Nat.sub_add_cancel (by omega)]

/-- Restriction of `L.mkQ` from `range (N ^ j)` to `range (h.quotEnd ^ j)`. -/
def HasSocleHeight.rangePowQuotMap (j : ℕ) :
    ↥(range (N ^ j)) →ₗ[R] ↥(range (h.quotEnd ^ j)) :=
  L.mkQ.restrict (mapsTo_range_pow h.intertwine_mkQ j)

theorem HasSocleHeight.rangePowQuotMap_surjective (j : ℕ) :
    Function.Surjective (h.rangePowQuotMap j) := fun ⟨_, z, hz⟩ => by
  obtain ⟨y, rfl⟩ := L.mkQ_surjective z
  exact ⟨⟨(N ^ j) y, ⟨y, rfl⟩⟩, Subtype.ext ((h.quotEnd_pow_mkQ j y).symm.trans hz)⟩

/-- For `r < j`, `L.mkQ` induces `range (N ^ j) ≃ₗ[R] range (h.quotEnd ^ j)`. -/
noncomputable def HasSocleHeight.rangePowQuotEquiv {j : ℕ} (hj : r < j) :
    ↥(range (N ^ j)) ≃ₗ[R] ↥(range (h.quotEnd ^ j)) :=
  LinearEquiv.ofBijective (h.rangePowQuotMap j)
    ⟨(injective_iff_map_eq_zero _).mpr fun ⟨x, hx⟩ h0 => Subtype.ext (show x ∈ (⊥ : Submodule R M)
      from (h.disjoint_range_of_lt hj).eq_bot ▸
        ⟨(Submodule.Quotient.mk_eq_zero L).mp (Subtype.ext_iff.mp h0), hx⟩),
     h.rangePowQuotMap_surjective j⟩

/-- For `j ≤ r`, `0 → L → range (N ^ j) → range (h.quotEnd ^ j) → 0` is exact. -/
theorem HasSocleHeight.rangePowQuotExact {j : ℕ} (hj : j ≤ r) :
    Function.Exact (Submodule.inclusion (h.le_range_of_le hj)) (h.rangePowQuotMap j) := by
  intro ⟨x, _⟩
  rw [Subtype.ext_iff]
  change L.mkQ x = 0 ↔ _
  rw [← mem_ker, Submodule.ker_mkQ]
  exact ⟨fun hxL => ⟨⟨x, hxL⟩, rfl⟩,
    fun ⟨l, hl⟩ => (show (l : M) = x from Subtype.ext_iff.mp hl) ▸ l.2⟩

theorem HasSocleHeight.bottomLayer_map_injective_of_ne {k : ℕ} (hk : k ≠ r) :
    Function.Injective (BottomLayer.map h.intertwine_mkQ k) := by
  refine (Submodule.subquotientMap_injective_iff _ _ _).mpr fun x ⟨⟨hxk, hxr⟩, hmem⟩ => ?_
  have hP : x ∈ (ker h.quotEnd ⊓ range (h.quotEnd ^ (k + 1))).comap L.mkQ := hmem
  rcases lt_or_gt_of_ne hk with hlt | hgt
  · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hlt) with heq | hlt'
    · change k + 1 = r at heq
      rw [heq, h.comap_ker_inf_range_pow_self] at hP
      exact ⟨hxk, heq ▸ hP.2⟩
    · rw [h.comap_ker_inf_range_pow_of_gt hlt'] at hP
      exact ⟨hxk, hP.2⟩
  · rw [h.comap_ker_inf_range_pow_of_lt (lt_trans hgt (Nat.lt_succ_self k))] at hP
    rcases Submodule.mem_sup.mp hP with ⟨u, hu, l, hl, rfl⟩
    have hl0 : l = 0 := show l ∈ (⊥ : Submodule R M) from (h.disjoint_range_of_lt hgt).eq_bot ▸
      ⟨hl, by simpa using sub_mem hxr ((iterateRange N).mono k.le_succ hu.2)⟩
    simpa [hl0] using hu

theorem HasSocleHeight.bottomLayer_map_surjective_of_ne {k : ℕ} (hk : k + 1 ≠ r) :
    Function.Surjective (BottomLayer.map h.intertwine_mkQ k) := fun z =>
  Submodule.Quotient.induction_on _ z fun ⟨y, hy⟩ => by
    obtain ⟨x, rfl⟩ := L.mkQ_surjective y
    have hP : x ∈ (ker h.quotEnd ⊓ range (h.quotEnd ^ k)).comap L.mkQ := hy
    rcases le_or_gt r k with hle | hlt
    · rcases eq_or_lt_of_le hle with rfl | hgt
      · exact ⟨Submodule.Quotient.mk ⟨x, h.comap_ker_inf_range_pow_self ▸ hP⟩, rfl⟩
      · rcases Submodule.mem_sup.mp (h.comap_ker_inf_range_pow_of_lt hgt ▸ hP) with
          ⟨u, hu, l, hl, rfl⟩
        exact ⟨Submodule.Quotient.mk ⟨u, hu⟩, congrArg Submodule.Quotient.mk (Subtype.ext
          ((Submodule.Quotient.eq L).mpr (by simpa using neg_mem hl)))⟩
    · obtain ⟨hP1, hP2⟩ := h.comap_ker_inf_range_pow_of_gt hlt ▸ hP
      obtain ⟨w, hwR, hwN⟩ :=
        h.exists_mem_range_pow_apply_eq (lt_of_le_of_ne (Nat.succ_le_of_lt hlt) hk) hP1
      have hxw : x - w ∈ ker N ⊓ range (N ^ k) :=
        ⟨mem_ker.mpr (by rw [map_sub, hwN, sub_self]),
          sub_mem hP2 ((iterateRange N).mono k.le_succ hwR)⟩
      refine ⟨Submodule.Quotient.mk ⟨x - w, hxw⟩, ?_⟩
      rw [BottomLayer.map_mk, Submodule.Quotient.eq]
      change L.mkQ (x - w) - L.mkQ x ∈ ker h.quotEnd ⊓ range (h.quotEnd ^ (k + 1))
      rw [map_sub, sub_sub_cancel_left, neg_mem_iff]
      exact ⟨mem_ker.mpr ((Submodule.Quotient.mk_eq_zero L).mpr (hwN ▸ hP1)),
        mapsTo_range_pow h.intertwine_mkQ (k + 1) hwR⟩

/-- For `k ≠ r` and `k + 1 ≠ r`, `BottomLayer N k ≃ₗ[R] BottomLayer h.quotEnd k`. -/
noncomputable def HasSocleHeight.bottomLayerQuotEquivOfNe {k : ℕ} (hk1 : k ≠ r)
    (hk2 : k + 1 ≠ r) : BottomLayer N k ≃ₗ[R] BottomLayer h.quotEnd k :=
  LinearEquiv.ofBijective (BottomLayer.map h.intertwine_mkQ k)
    ⟨h.bottomLayer_map_injective_of_ne hk1, h.bottomLayer_map_surjective_of_ne hk2⟩

/-- Canonical inclusion `L →ₗ[R] BottomLayer N r`. -/
def HasSocleHeight.bottomLayerIncl : ↥L →ₗ[R] BottomLayer N r :=
  (Submodule.mkQ _).comp (Submodule.inclusion (le_inf h.le_ker h.le_range))

theorem HasSocleHeight.bottomLayerIncl_injective : Function.Injective h.bottomLayerIncl :=
  (injective_iff_map_eq_zero _).mpr fun ⟨l, hl⟩ h0 => Subtype.ext (show l ∈ (⊥ : Submodule R M)
    from h.disjoint_range_succ.eq_bot ▸ ⟨hl, ((Submodule.Quotient.mk_eq_zero _).mp h0).2⟩)

/-- Exact sequence `0 → L → BottomLayer N r → BottomLayer h.quotEnd r → 0`. -/
theorem HasSocleHeight.bottomLayerQuotExactSelf :
    Function.Exact h.bottomLayerIncl (BottomLayer.map h.intertwine_mkQ r) := fun z =>
  Submodule.Quotient.induction_on _ z fun ⟨x, _⟩ => by
    rw [BottomLayer.map_mk, Submodule.Quotient.mk_eq_zero]
    change x ∈ (ker h.quotEnd ⊓ range (h.quotEnd ^ (r + 1))).comap L.mkQ ↔ _
    rw [h.comap_ker_inf_range_pow_of_lt (Nat.lt_succ_self r)]
    refine ⟨fun hsup => ?_, fun ⟨⟨l, hl⟩, heq⟩ => ?_⟩
    · rcases Submodule.mem_sup.mp hsup with ⟨u, hu, l, hl, rfl⟩
      refine ⟨⟨l, hl⟩, (Submodule.Quotient.eq _).mpr ?_⟩
      change l - (u + l) ∈ ker N ⊓ range (N ^ (r + 1))
      simpa [sub_add_cancel_right] using neg_mem hu
    · have hdiff : l - x ∈ ker N ⊓ range (N ^ (r + 1)) :=
        (Submodule.Quotient.eq ((ker N ⊓ range (N ^ (r + 1))).submoduleOf _)).mp heq
      have hneg : x - l ∈ ker N ⊓ range (N ^ (r + 1)) := by simpa [neg_sub] using neg_mem hdiff
      simpa [sub_add_cancel] using Submodule.add_mem_sup hneg hl

/-- Exact criterion for `BottomLayer h.quotEnd r` to vanish. -/
theorem HasSocleHeight.subsingleton_bottomLayer_quot_self_iff :
    Subsingleton (BottomLayer h.quotEnd r) ↔
      ker N ⊓ range (N ^ r) ≤ L ⊔ range (N ^ (r + 1)) := by
  rw [BottomLayer.subsingleton_iff, ← h.comap_ker_inf_range_pow_self, sup_comm,
    ← h.comap_range_pow]
  exact ⟨fun hle => Submodule.comap_mono hle, fun hle y hy => by
    obtain ⟨x, rfl⟩ := L.mkQ_surjective y
    exact hle hy⟩

/-- Canonical identification of `BottomLayer h.quotEnd k` with the preimage subquotient in `M`. -/
noncomputable def HasSocleHeight.comapQuotEquiv (k : ℕ) :
    (↥((ker h.quotEnd ⊓ range (h.quotEnd ^ k)).comap L.mkQ) ⧸
        ((ker h.quotEnd ⊓ range (h.quotEnd ^ (k + 1))).comap L.mkQ).submoduleOf _) ≃ₗ[R]
      BottomLayer h.quotEnd k :=
  Submodule.comapSubquotientEquiv L.mkQ L.mkQ_surjective _ _

/-- Connecting map `BottomLayer h.quotEnd (r - 1) →ₗ[R] L` induced by `N` for `1 ≤ r`. -/
noncomputable def HasSocleHeight.bottomLayerProjPred (hr : 1 ≤ r) :
    BottomLayer h.quotEnd (r - 1) →ₗ[R] ↥L :=
  let f : ↥((ker h.quotEnd ⊓ range (h.quotEnd ^ (r - 1))).comap L.mkQ) →ₗ[R] ↥L :=
    N.restrict fun _ hx => (h.comap_ker_inf_range_pow_of_gt (Nat.sub_lt hr Nat.one_pos) ▸ hx).1
  (Submodule.liftQ _ f fun ⟨x, _⟩ hxQ => by
    have hr' : r - 1 + 1 = r := Nat.sub_add_cancel hr
    have hx' : x ∈ (ker h.quotEnd ⊓ range (h.quotEnd ^ (r - 1 + 1))).comap L.mkQ := hxQ
    rw [hr', h.comap_ker_inf_range_pow_self] at hx'
    exact Subtype.ext (mem_ker.mp hx'.1)).comp (h.comapQuotEquiv (r - 1)).symm.toLinearMap

theorem HasSocleHeight.bottomLayerProjPred_mk (hr : 1 ≤ r) {x : M}
    (hx : x ∈ (ker h.quotEnd ⊓ range (h.quotEnd ^ (r - 1))).comap L.mkQ) :
    (h.bottomLayerProjPred hr (Submodule.Quotient.mk ⟨L.mkQ x, hx⟩) : M) = N x := by
  have hsymm : (h.comapQuotEquiv (r - 1)).symm (Submodule.Quotient.mk ⟨L.mkQ x, hx⟩) =
      Submodule.Quotient.mk ⟨x, hx⟩ := (LinearEquiv.symm_apply_eq _).mpr rfl
  rw [HasSocleHeight.bottomLayerProjPred, comp_apply, LinearEquiv.coe_toLinearMap, hsymm]
  rfl

theorem HasSocleHeight.bottomLayerProjPred_surjective (hr : 1 ≤ r) :
    Function.Surjective (h.bottomLayerProjPred hr) := fun ⟨l, hl⟩ => by
  obtain ⟨x, hxR, hxN⟩ := h.exists_mem_range_pow_apply_eq (Nat.sub_lt hr Nat.one_pos) hl
  have hxP : x ∈ (ker h.quotEnd ⊓ range (h.quotEnd ^ (r - 1))).comap L.mkQ :=
    (h.comap_ker_inf_range_pow_of_gt (Nat.sub_lt hr Nat.one_pos)).symm ▸
      ⟨by change N x ∈ L; rwa [hxN], hxR⟩
  exact ⟨Submodule.Quotient.mk ⟨L.mkQ x, hxP⟩,
    Subtype.ext ((h.bottomLayerProjPred_mk hr hxP).trans hxN)⟩

/-- Exact sequence `0 → BottomLayer N (r - 1) → BottomLayer h.quotEnd (r - 1) → L → 0`. -/
theorem HasSocleHeight.bottomLayerQuotExactPred (hr : 1 ≤ r) :
    Function.Exact (BottomLayer.map h.intertwine_mkQ (r - 1)) (h.bottomLayerProjPred hr) := fun z =>
  Submodule.Quotient.induction_on _ z fun ⟨y, hy⟩ => by
    obtain ⟨x, rfl⟩ := L.mkQ_surjective y
    have hxP : x ∈ (ker h.quotEnd ⊓ range (h.quotEnd ^ (r - 1))).comap L.mkQ := hy
    rw [Subtype.ext_iff, ZeroMemClass.coe_zero, h.bottomLayerProjPred_mk hr hxP]
    refine ⟨fun hNx => ⟨Submodule.Quotient.mk ⟨x, ⟨mem_ker.mpr hNx,
        (h.comap_ker_inf_range_pow_of_gt (Nat.sub_lt hr Nat.one_pos) ▸ hxP).2⟩⟩, rfl⟩,
      fun ⟨w, hw⟩ => Submodule.Quotient.induction_on _ w (fun ⟨u, hu⟩ hw' => ?_) hw⟩
    have hdiff : x - u ∈ (ker h.quotEnd ⊓ range (h.quotEnd ^ (r - 1 + 1))).comap L.mkQ := by
      rw [Submodule.mem_comap, map_sub]
      exact (Submodule.Quotient.eq
        ((ker h.quotEnd ⊓ range (h.quotEnd ^ (r - 1 + 1))).submoduleOf _)).mp hw'.symm
    have hr' : r - 1 + 1 = r := Nat.sub_add_cancel hr
    rw [hr', h.comap_ker_inf_range_pow_self] at hdiff
    have hNu : N (x - u) = 0 := mem_ker.mp hdiff.1
    rwa [map_sub, mem_ker.mp hu.1, sub_zero] at hNu

/-- When `BottomLayer N (r - 1)` vanishes, `BottomLayer h.quotEnd (r - 1) ≃ₗ[R] L`. -/
noncomputable def HasSocleHeight.bottomLayerQuotEquivPredOfSubsingleton (hr : 1 ≤ r)
    [Subsingleton (BottomLayer N (r - 1))] : BottomLayer h.quotEnd (r - 1) ≃ₗ[R] ↥L :=
  LinearEquiv.ofBijective (h.bottomLayerProjPred hr)
    ⟨(injective_iff_map_eq_zero _).mpr fun z hz => by
      obtain ⟨w, rfl⟩ := (h.bottomLayerQuotExactPred hr z).mp hz
      rw [Subsingleton.elim w 0, map_zero],
     h.bottomLayerProjPred_surjective hr⟩

/-- Over `[Ring R]`, when `L` is projective,
`BottomLayer h.quotEnd (r - 1) ≃ₗ[R] BottomLayer N (r - 1) × L`. -/
noncomputable def HasSocleHeight.bottomLayerQuotEquivPred (hr : 1 ≤ r) [Module.Projective R ↥L] :
    BottomLayer h.quotEnd (r - 1) ≃ₗ[R] BottomLayer N (r - 1) × ↥L :=
  let hlift := Module.projective_lifting_property (h.bottomLayerProjPred hr) LinearMap.id
    (h.bottomLayerProjPred_surjective hr)
  LinearEquiv.ofSplitExact (BottomLayer.map h.intertwine_mkQ (r - 1)) (h.bottomLayerProjPred hr)
    (Classical.choose hlift) (h.bottomLayer_map_injective_of_ne (by omega))
    (LinearMap.exact_iff.mp (h.bottomLayerQuotExactPred hr)).symm (Classical.choose_spec hlift)

section Invariants

variable {α : Type w} [AddCommMonoid α] (μ : Module.AdditiveInvariant.{u, v, w} R α)

theorem HasSocleHeight.additiveInvariant_rangePow_quot_of_lt {j : ℕ} (hj : r < j) :
    μ.eval ↥(range (h.quotEnd ^ j)) = μ.eval ↥(range (N ^ j)) :=
  (μ.map_equiv (h.rangePowQuotEquiv hj)).symm

theorem HasSocleHeight.additiveInvariant_rangePow_quot_of_le {j : ℕ} (hj : j ≤ r) :
    μ.eval ↥(range (N ^ j)) = μ.eval ↥L + μ.eval ↥(range (h.quotEnd ^ j)) :=
  μ.add_of_exact (Submodule.inclusion (h.le_range_of_le hj)) (h.rangePowQuotMap j)
    (Submodule.inclusion_injective _) (h.rangePowQuotMap_surjective j) (h.rangePowQuotExact hj)

theorem HasSocleHeight.additiveInvariant_bottomLayer_quot_of_ne {k : ℕ} (hk1 : k ≠ r)
    (hk2 : k + 1 ≠ r) : μ.eval (BottomLayer h.quotEnd k) = μ.eval (BottomLayer N k) :=
  (μ.map_equiv (h.bottomLayerQuotEquivOfNe hk1 hk2)).symm

theorem HasSocleHeight.additiveInvariant_bottomLayer_quot_self :
    μ.eval (BottomLayer N r) = μ.eval ↥L + μ.eval (BottomLayer h.quotEnd r) :=
  μ.add_of_exact h.bottomLayerIncl (BottomLayer.map h.intertwine_mkQ r)
    h.bottomLayerIncl_injective (h.bottomLayer_map_surjective_of_ne (by omega))
    h.bottomLayerQuotExactSelf

theorem HasSocleHeight.additiveInvariant_bottomLayer_quot_pred (hr : 1 ≤ r) :
    μ.eval (BottomLayer h.quotEnd (r - 1)) = μ.eval (BottomLayer N (r - 1)) + μ.eval ↥L :=
  μ.add_of_exact (BottomLayer.map h.intertwine_mkQ (r - 1)) (h.bottomLayerProjPred hr)
    (h.bottomLayer_map_injective_of_ne (by omega)) (h.bottomLayerProjPred_surjective hr)
    (h.bottomLayerQuotExactPred hr)

end Invariants

section FinrankShifts

theorem HasSocleHeight.finrank_rangePow_quot_of_lt {j : ℕ} (hj : r < j) :
    Module.finrank R ↥(range (h.quotEnd ^ j)) = Module.finrank R ↥(range (N ^ j)) :=
  (h.rangePowQuotEquiv hj).finrank_eq.symm

theorem HasSocleHeight.finrank_bottomLayer_quot_of_ne {k : ℕ} (hk1 : k ≠ r) (hk2 : k + 1 ≠ r) :
    Module.finrank R (BottomLayer h.quotEnd k) = Module.finrank R (BottomLayer N k) :=
  (h.bottomLayerQuotEquivOfNe hk1 hk2).finrank_eq.symm

variable [HasRankNullity.{v, u} R]

theorem HasSocleHeight.finrank_rangePow_quot_of_le {j : ℕ} (hj : j ≤ r)
    (hfin : Module.rank R M < Cardinal.aleph0) :
    Module.finrank R ↥(range (N ^ j)) =
      Module.finrank R ↥L + Module.finrank R ↥(range (h.quotEnd ^ j)) :=
  toNat_eq_add_of_cardinal_eq
    (h.additiveInvariant_rangePow_quot_of_le (Module.AdditiveInvariant.rank R) hj)
    (lt_of_le_of_lt (Submodule.rank_le _) hfin)

theorem HasSocleHeight.finrank_bottomLayer_quot_self (hfin : Module.rank R M < Cardinal.aleph0) :
    Module.finrank R (BottomLayer N r) =
      Module.finrank R ↥L + Module.finrank R (BottomLayer h.quotEnd r) :=
  toNat_eq_add_of_cardinal_eq
    (h.additiveInvariant_bottomLayer_quot_self (Module.AdditiveInvariant.rank R))
    (lt_of_le_of_lt (le_add_self.trans_eq ((Module.AdditiveInvariant.rank R).add_quotient _).symm)
      (lt_of_le_of_lt (Submodule.rank_le _) hfin))

theorem HasSocleHeight.finrank_bottomLayer_quot_pred (hr : 1 ≤ r)
    (hfin : Module.rank R M < Cardinal.aleph0) :
    Module.finrank R (BottomLayer h.quotEnd (r - 1)) =
      Module.finrank R (BottomLayer N (r - 1)) + Module.finrank R ↥L :=
  toNat_eq_add_of_cardinal_eq
    (h.additiveInvariant_bottomLayer_quot_pred (Module.AdditiveInvariant.rank R) hr)
    (lt_of_le_of_lt (le_add_self.trans_eq ((Module.AdditiveInvariant.rank R).add_quotient _).symm)
      (lt_of_le_of_lt (Submodule.rank_le _) (lt_of_le_of_lt
        (le_add_self.trans_eq ((Module.AdditiveInvariant.rank R).add_quotient L).symm) hfin)))

end FinrankShifts

end FixedHeight

section NilpotentQuotient

theorem HasSocleHeight.of_subsingleton_lt_sub_two {n : ℕ} (hn : 2 ≤ n)
    (hsub : ∀ k < n - 2, Subsingleton (BottomLayer N k))
    (hker : L ≤ ker N) (hdisj : Disjoint L (range (N ^ (n - 1)))) :
    HasSocleHeight N L (n - 2) where
  le_ker := hker
  le_range := hker.trans (ker_le_range_pow_of_subsingleton_bottomLayer N hsub)
  disjoint_range_succ := by rwa [show n - 2 + 1 = n - 1 by omega]

theorem HasSocleHeight.subsingleton_bottomLayer_quot_sub_two {n : ℕ} (hn : 2 ≤ n)
    (h : HasSocleHeight N L (n - 2))
    (hsurj : ker N ⊓ range (N ^ (n - 2)) ≤ L ⊔ range (N ^ (n - 1))) :
    Subsingleton (BottomLayer h.quotEnd (n - 2)) :=
  h.subsingleton_bottomLayer_quot_self_iff.mpr (by rwa [show n - 2 + 1 = n - 1 by omega])

noncomputable def HasSocleHeight.bottomLayer_quot_sub_one_equiv {n : ℕ} (hn : 2 ≤ n)
    (h : HasSocleHeight N L (n - 2)) :
    BottomLayer h.quotEnd (n - 1) ≃ₗ[R] BottomLayer N (n - 1) :=
  (h.bottomLayerQuotEquivOfNe (by omega) (by omega)).symm

theorem HasSocleHeight.isFreeNilpotent_quot_of_two (h : HasSocleHeight N L 0) (hN : N ^ 2 = 0)
    (hsurj : ker N ⊓ range (N ^ 0) ≤ L ⊔ range (N ^ 1)) : IsFreeNilpotent h.quotEnd 2 :=
  (isFreeNilpotent_iff_subsingleton_bottomLayer h.quotEnd 2).mpr
    ⟨h.shortExact.pow_eq_zero_right hN, fun k hk => by
      have hk0 : k = 0 := by omega
      subst hk0
      exact h.subsingleton_bottomLayer_quot_self_iff.mpr hsurj⟩

section AtLeastThree

variable {n : ℕ} (hn : 3 ≤ n) (h : HasSocleHeight N L (n - 2))
  (hsub : ∀ k < n - 2, Subsingleton (BottomLayer N k))
include hn h hsub

noncomputable def HasSocleHeight.bottomLayer_quot_sub_three_equiv :
    BottomLayer h.quotEnd (n - 3) ≃ₗ[R] ↥L := by
  have : Subsingleton (BottomLayer N (n - 2 - 1)) := hsub (n - 2 - 1) (by omega)
  exact h.bottomLayerQuotEquivPredOfSubsingleton (by omega)

theorem HasSocleHeight.subsingleton_bottomLayer_quot_of_ne_sub_three
    (hsurj : ker N ⊓ range (N ^ (n - 2)) ≤ L ⊔ range (N ^ (n - 1))) :
    ∀ k < n - 1, k ≠ n - 3 → Subsingleton (BottomLayer h.quotEnd k) := by
  intro k hk hne
  by_cases hk2 : k = n - 2
  · subst hk2
    exact h.subsingleton_bottomLayer_quot_sub_two (by omega) hsurj
  · have : Subsingleton (BottomLayer N k) := hsub k (by omega)
    exact (h.bottomLayerQuotEquivOfNe hk2 (by omega)).symm.toEquiv.subsingleton

end AtLeastThree

end NilpotentQuotient

end RingTheory

section DivisionRingSpan

variable {K : Type u} {V : Type v} [DivisionRing K] [AddCommGroup V] [Module K V]
  {N : Module.End K V} {x : V} {r : ℕ}

theorem HasSocleHeight.ofSpanSingleton (hxk : x ∈ ker N) (hxr : x ∈ range (N ^ r))
    (hxs : x ∉ range (N ^ (r + 1))) : HasSocleHeight N (K ∙ x) r where
  le_ker := Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hxk)
  le_range := Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hxr)
  disjoint_range_succ := Submodule.disjoint_def.mpr fun _ hyS hyR => by
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hyS
    by_cases hc : c = 0
    · simp [hc]
    · exact absurd (inv_smul_smul₀ hc x ▸ Submodule.smul_mem _ c⁻¹ hyR) hxs

section NonzeroSpan

variable (h : HasSocleHeight N (K ∙ x) r) (hx : x ≠ 0)
include h hx

noncomputable def HasSocleHeight.bottomLayerQuotEquivPredSpan (hr : 1 ≤ r) :
    BottomLayer h.quotEnd (r - 1) ≃ₗ[K] BottomLayer N (r - 1) × K :=
  (h.bottomLayerQuotEquivPred hr).trans
    (LinearEquiv.prodCongr (LinearEquiv.refl K _)
      (LinearEquiv.toSpanNonzeroSingleton K V x hx).symm)

theorem HasSocleHeight.finrank_bottomLayer_quot_self_span [Module.Finite K V] :
    Module.finrank K (BottomLayer N r) = 1 + Module.finrank K (BottomLayer h.quotEnd r) := by
  rw [h.finrank_bottomLayer_quot_self (Module.rank_lt_aleph0 K V),
    ← (LinearEquiv.toSpanNonzeroSingleton K V x hx).finrank_eq, Module.finrank_self]

theorem HasSocleHeight.finrank_bottomLayer_quot_pred_span [Module.Finite K V] (hr : 1 ≤ r) :
    Module.finrank K (BottomLayer h.quotEnd (r - 1)) =
      Module.finrank K (BottomLayer N (r - 1)) + 1 := by
  rw [h.finrank_bottomLayer_quot_pred hr (Module.rank_lt_aleph0 K V),
    ← (LinearEquiv.toSpanNonzeroSingleton K V x hx).finrank_eq, Module.finrank_self]

theorem HasSocleHeight.finrank_rangePow_quot_of_le_span [Module.Finite K V] {j : ℕ} (hj : j ≤ r) :
    Module.finrank K ↥(range (N ^ j)) = 1 + Module.finrank K ↥(range (h.quotEnd ^ j)) := by
  rw [h.finrank_rangePow_quot_of_le hj (Module.rank_lt_aleph0 K V),
    ← (LinearEquiv.toSpanNonzeroSingleton K V x hx).finrank_eq, Module.finrank_self]

theorem HasSocleHeight.le_sup_range_of_finrank_bottomLayer_eq_one [Module.Finite K V]
    (h1 : Module.finrank K (BottomLayer N r) = 1) :
    ker N ⊓ range (N ^ r) ≤ (K ∙ x) ⊔ range (N ^ (r + 1)) :=
  h.subsingleton_bottomLayer_quot_self_iff.mp
    ((Module.finrank_zero_iff (R := K)).mp
      (by have := h.finrank_bottomLayer_quot_self_span hx; omega))

end NonzeroSpan

end DivisionRingSpan

end Module.End
