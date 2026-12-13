/-
Copyright (c) 2026 Spin-Jordan Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Algebra.DirectSum.Internal
import Mathlib.Algebra.DirectSum.Module
import Mathlib.LinearAlgebra.DirectSum.Finsupp

/-!
# Graded Strictly Degree-Lowering Endomorphisms

Basis-free coordinate calculus and degree-lowering endomorphism algebra over arbitrary
`[Semiring R]` and `[AddCommMonoid W]` for a grading equivalence `e : W ≃ₗ[R] ⨁ k : ι, F k`,
simultaneously subsuming external direct sums (`e = .refl`), internal direct sums
(`equivOfIsInternal`), and `[DirectSum.Decomposition]` gradings (`DirectSum.decomposeLinearEquiv`).

## Main definitions

* `Module.End.GradedLowering.proj`, `incl`, `equivOfIsInternal`, `lowerFilt`: coordinate
  projections, inclusions, the internal direct-sum equivalence, and the graded filtration submodule
  `S.map (incl e k) ⊔ ⨆ j < k, range (incl e j)` over arbitrary index types `ι`.
* `Module.End.GradedLowering.StrictlyLowersGrade`, `LowersGradeAtLeast`, `LowersGradeBy`,
  `AgreesOnStepOne`: degree-lowering predicates over `[Semiring R] [AddCommMonoid W]`.
* `Module.End.GradedLowering.topMulMap`, `topStepMap`, `botStepMap`, `midStepMap`: the four
  canonical boundary maps on a `Fin (n + 1)`-graded module for `2 ≤ n`.

## Main results

* `mem_map_incl_sup_iSup_range_incl_iff`, `strictlyLowersGrade_equivOfIsInternal_iff`: exact
  coordinate characterizations over arbitrary `[DecidableEq ι] [LinearOrder ι]` (no finiteness
  assumption needed).
* `LowersGradeAtLeast.proj_comp_incl`, `proj_pow_incl_eq_of_step_eq`, `pow_n_eq_of_step_eq`:
  diagonal multiplicativity and symmetric leading-part comparison for any two strictly lowering
  endomorphisms agreeing on degree-`(-1)` steps.
* `StrictlyLowersGrade.botStepMap_eq_midStepMap_comp_topStepMap`,
  `StrictlyLowersGrade.pow_n_eq_zero_iff`, `StrictlyLowersGrade.pow_sub_one_apply`: unconditional
  boundary factorizations for `2 ≤ n`.
-/

open scoped DirectSum

namespace Module.End.GradedLowering

open LinearMap

section SemiringBase

variable {R W : Type*} [Semiring R] [AddCommMonoid W] [Module R W]

section GeneralGrading

variable {ι : Type*} {F : ι → Type*} [∀ k, AddCommMonoid (F k)] [∀ k, Module R (F k)]
  (e : W ≃ₗ[R] ⨁ k : ι, F k)

/-- Coordinate projection `W →ₗ[R] F k` induced by a grading equivalence `e`. -/
def proj (k : ι) : W →ₗ[R] F k := (DirectSum.component R ι F k).comp e.toLinearMap

theorem proj_apply (k : ι) (x : W) : proj e k x = e x k := rfl

theorem ext_of_proj {x y : W} (h : ∀ k, proj e k x = proj e k y) : x = y :=
  e.injective (DirectSum.ext h)

section DecidableIndex

variable [DecidableEq ι]

/-- Coordinate inclusion `F k →ₗ[R] W` induced by a grading equivalence `e`. -/
def incl (k : ι) : F k →ₗ[R] W := e.symm.toLinearMap.comp (DirectSum.lof R ι F k)

@[simp] theorem proj_incl_same (k : ι) (v : F k) : proj e k (incl e k v) = v := by
  simp [proj, incl]

theorem proj_incl_ne {j k : ι} (h : j ≠ k) (v : F k) : proj e j (incl e k v) = 0 := by
  simp only [proj, incl, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearEquiv.apply_symm_apply, DirectSum.lof_eq_of, ← DirectSum.apply_eq_component]
  exact DirectSum.of_eq_of_ne k j v h

@[simp] theorem proj_comp_incl_same (k : ι) : proj e k ∘ₗ incl e k = LinearMap.id :=
  LinearMap.ext (proj_incl_same e k)

theorem proj_comp_incl_ne {j k : ι} (h : j ≠ k) : proj e j ∘ₗ incl e k = 0 :=
  LinearMap.ext (proj_incl_ne e h)

theorem sum_support_incl_proj [∀ k (v : F k), Decidable (v ≠ 0)] (x : W) :
    ∑ k ∈ (e x).support, incl e k (proj e k x) = x := by
  refine ext_of_proj e fun j => ?_
  rw [map_sum]
  by_cases hj : j ∈ (e x).support
  · rw [Finset.sum_eq_single j (fun k _ hkj => proj_incl_ne e hkj.symm _) (fun h => (h hj).elim),
      proj_incl_same]
  · rw [Finset.sum_eq_zero fun k hk => proj_incl_ne e (show j ≠ k from fun h => hj (h ▸ hk)) _]
    exact (DFinsupp.notMem_support_iff.mp hj).symm

theorem sum_incl_proj [Fintype ι] (x : W) : ∑ k : ι, incl e k (proj e k x) = x := by
  refine ext_of_proj e fun j => ?_
  rw [map_sum, Finset.sum_eq_single j (fun k _ hkj => proj_incl_ne e hkj.symm _)
    (fun h => (h (Finset.mem_univ j)).elim), proj_incl_same]

/-- Grading equivalence induced by an internal direct-sum decomposition `DirectSum.IsInternal V`. -/
noncomputable def equivOfIsInternal {V : ι → Submodule R W} (hV : DirectSum.IsInternal V) :
    W ≃ₗ[R] ⨁ k : ι, V k :=
  (LinearEquiv.ofBijective (DirectSum.coeLinearMap V) hV).symm

@[simp] theorem incl_equivOfIsInternal {V : ι → Submodule R W} (hV : DirectSum.IsInternal V)
    (k : ι) : incl (equivOfIsInternal hV) k = (V k).subtype :=
  LinearMap.ext fun v => by
    change DirectSum.coeLinearMap V (DirectSum.lof R ι (fun i => V i) k v) = v.1
    simp

/-- The graded filtration submodule `S.map (incl e k) ⊔ ⨆ j < k, range (incl e j)`. -/
def lowerFilt [LT ι] (k : ι) (S : Submodule R (F k)) : Submodule R W :=
  S.map (incl e k) ⊔ ⨆ (j : ι) (_ : j < k), LinearMap.range (incl e j)

theorem lowerFilt_eq [LT ι] (k : ι) (S : Submodule R (F k)) :
    lowerFilt e k S = S.map (incl e k) ⊔ ⨆ (j : ι) (_ : j < k), LinearMap.range (incl e j) :=
  rfl

/-- Coordinate characterization of `S.map (incl e k) ⊔ ⨆ j < k, range (incl e j)` over any
linearly ordered index type `ι` (no finiteness assumption needed). -/
theorem mem_map_incl_sup_iSup_range_incl_iff [LinearOrder ι]
    (k : ι) (S : Submodule R (F k)) (x : W) :
    x ∈ S.map (incl e k) ⊔ ⨆ (j : ι) (_ : j < k), LinearMap.range (incl e j) ↔
      (∀ j, k < j → proj e j x = 0) ∧ proj e k x ∈ S := by
  classical
  have hlt : ∀ j, k ≤ j →
      (⨆ (i : ι) (_ : i < k), LinearMap.range (incl e i)) ≤ LinearMap.ker (proj e j) :=
    fun j hkj => iSup₂_le fun i hik => by
      rintro _ ⟨v, rfl⟩; exact proj_incl_ne e (ne_of_gt (lt_of_lt_of_le hik hkj)) v
  constructor
  · intro hx
    rcases Submodule.mem_sup.mp hx with ⟨_, ⟨s, hs, rfl⟩, y, hy, rfl⟩
    exact ⟨fun j hkj => by rw [map_add, proj_incl_ne e (ne_of_gt hkj), hlt j hkj.le hy, add_zero],
      by rwa [map_add, proj_incl_same, hlt k le_rfl hy, add_zero]⟩
  · rintro ⟨hzero, hS⟩
    have hsplit : x = incl e k (proj e k x) +
        ∑ j ∈ (e x).support.filter (· < k), incl e j (proj e j x) := by
      conv_lhs => rw [← sum_support_incl_proj e x]
      by_cases hk : k ∈ (e x).support
      · rw [← Finset.sum_subset (s₁ := insert k ((e x).support.filter (· < k)))
            (Finset.insert_subset hk (Finset.filter_subset _ _)) (fun j hj hjn => by
              simp only [Finset.mem_insert, Finset.mem_filter, not_or, not_and, not_lt] at hjn
              rw [hzero j (lt_of_le_of_ne (hjn.2 hj) (Ne.symm hjn.1)), map_zero]),
          Finset.sum_insert (by simp)]
      · rw [show proj e k x = 0 from DFinsupp.notMem_support_iff.mp hk, map_zero, zero_add]
        exact (Finset.sum_subset (Finset.filter_subset _ _) fun j hj hjn => by
          simp only [Finset.mem_filter, not_and, not_lt] at hjn
          rw [hzero j (lt_of_le_of_ne (hjn hj) fun h => hk (h ▸ hj)), map_zero]).symm
    rw [hsplit]
    exact Submodule.add_mem_sup (Submodule.mem_map_of_mem hS)
      (Submodule.sum_mem _ fun j hj => Submodule.mem_iSup_of_mem j
        (Submodule.mem_iSup_of_mem (Finset.mem_filter.mp hj).2 ⟨proj e j x, rfl⟩))

theorem mem_iSup_range_incl_lt_iff [LinearOrder ι] (k : ι) (x : W) :
    x ∈ ⨆ (j : ι) (_ : j < k), LinearMap.range (incl e j) ↔ ∀ j, k ≤ j → proj e j x = 0 := by
  simpa [Submodule.map_bot, bot_sup_eq, Submodule.mem_bot] using
    (mem_map_incl_sup_iSup_range_incl_iff e k ⊥ x).trans
      ⟨fun ⟨hgt, heq⟩ j hkj => hkj.lt_or_eq.elim (hgt j) (fun h => h ▸ heq),
       fun h => ⟨fun j hkj => h j hkj.le, h k le_rfl⟩⟩

/-- `N` strictly lowers grade when `proj e j ∘ₗ N ∘ₗ incl e k = 0` for all `k ≤ j`. -/
def StrictlyLowersGrade [LE ι] (N : Module.End R W) : Prop :=
  ∀ k j, k ≤ j → proj e j ∘ₗ N ∘ₗ incl e k = 0

theorem strictlyLowersGrade_equivOfIsInternal_iff [LinearOrder ι]
    {V : ι → Submodule R W} (hV : DirectSum.IsInternal V) (N : Module.End R W) :
    StrictlyLowersGrade (equivOfIsInternal hV) N ↔
      ∀ k, (V k).map N ≤ ⨆ (j : ι) (_ : j < k), V j := by
  have hsup : ∀ k, (⨆ (j : ι) (_ : j < k), V j) =
      ⨆ (j : ι) (_ : j < k), LinearMap.range (incl (equivOfIsInternal hV) j) := fun k =>
    iSup_congr fun j => iSup_congr fun _ => by rw [incl_equivOfIsInternal, Submodule.range_subtype]
  simp only [hsup]
  constructor
  · rintro hN k _ ⟨x, hx, rfl⟩
    exact (mem_iSup_range_incl_lt_iff (equivOfIsInternal hV) k _).mpr fun j hkj => by
      simpa [LinearMap.comp_apply, incl_equivOfIsInternal] using
        LinearMap.congr_fun (hN k j hkj) ⟨x, hx⟩
  · intro h k j hkj
    refine LinearMap.ext fun v => ?_
    simpa [LinearMap.comp_apply, incl_equivOfIsInternal] using
      (mem_iSup_range_incl_lt_iff (equivOfIsInternal hV) k (N v.1)).mp
        (h k ⟨v.1, v.2, rfl⟩) j hkj

end DecidableIndex
end GeneralGrading

section FinLowering

variable {n : ℕ} {F : Fin (n + 1) → Type*} [∀ k, AddCommMonoid (F k)] [∀ k, Module R (F k)]
  (e : W ≃ₗ[R] ⨁ k : Fin (n + 1), F k)

/-- `A` lowers grade by at least `r` when `proj e j ∘ₗ A ∘ₗ incl e k = 0` for `k.1 < j.1 + r`. -/
def LowersGradeAtLeast (r : ℕ) (A : Module.End R W) : Prop :=
  ∀ k j, k.1 < j.1 + r → proj e j ∘ₗ A ∘ₗ incl e k = 0

/-- `T` is homogeneous of degree `-d` when `proj e j ∘ₗ T ∘ₗ incl e k = 0` for `j.1 + d ≠ k.1`. -/
def LowersGradeBy (d : ℕ) (T : Module.End R W) : Prop :=
  ∀ k j, j.1 + d ≠ k.1 → proj e j ∘ₗ T ∘ₗ incl e k = 0

/-- Two endomorphisms agree on every degree-`(-1)` step of the `Fin (n + 1)` grading. -/
def AgreesOnStepOne (N₁ N₂ : Module.End R W) : Prop :=
  ∀ k j : Fin (n + 1), j.1 + 1 = k.1 → proj e j ∘ₗ N₁ ∘ₗ incl e k = proj e j ∘ₗ N₂ ∘ₗ incl e k

theorem strictlyLowersGrade_iff_lowersGradeAtLeast_one (N : Module.End R W) :
    StrictlyLowersGrade e N ↔ LowersGradeAtLeast e 1 N :=
  ⟨fun h k j hkj => h k j (by change k.1 ≤ j.1; omega),
   fun h k j hkj => h k j (by have : k.1 ≤ j.1 := hkj; omega)⟩

theorem LowersGradeBy.lowersGradeAtLeast {d : ℕ} {T : Module.End R W}
    (hT : LowersGradeBy e d T) : LowersGradeAtLeast e d T := fun k j hkj => hT k j (by omega)

theorem LowersGradeBy.strictlyLowersGrade {d : ℕ} {T : Module.End R W}
    (hT : LowersGradeBy e d T) (hd : 0 < d) : StrictlyLowersGrade e T :=
  fun k j hkj => hT k j (by have : k.1 ≤ j.1 := hkj; omega)

theorem proj_comp_mul_incl (A B : Module.End R W) (k j : Fin (n + 1)) :
    proj e j ∘ₗ (A * B) ∘ₗ incl e k =
      ∑ m : Fin (n + 1), (proj e j ∘ₗ A ∘ₗ incl e m) ∘ₗ (proj e m ∘ₗ B ∘ₗ incl e k) := by
  refine LinearMap.ext fun v => ?_
  simp only [LinearMap.comp_apply, Module.End.mul_apply, LinearMap.sum_apply]
  conv_lhs => rw [← sum_incl_proj e (B (incl e k v)), map_sum, map_sum]

theorem LowersGradeAtLeast.one : LowersGradeAtLeast e 0 1 := fun k j hkj =>
  proj_comp_incl_ne e fun h => by subst h; omega

theorem LowersGradeAtLeast.eq_zero_of_lt {r : ℕ} {A : Module.End R W}
    (hA : LowersGradeAtLeast e r A) (hr : n < r) : A = 0 := by
  refine LinearMap.ext fun x => ext_of_proj e fun j => ?_
  rw [← sum_incl_proj e x, map_sum, map_sum, LinearMap.zero_apply, map_zero]
  exact Finset.sum_eq_zero fun k _ => by
    simpa [LinearMap.comp_apply] using LinearMap.congr_fun (hA k j (by omega)) (proj e k x)

theorem LowersGradeAtLeast.comp {r s : ℕ} {A B : Module.End R W}
    (hA : LowersGradeAtLeast e r A) (hB : LowersGradeAtLeast e s B) :
    LowersGradeAtLeast e (r + s) (A * B) := fun k j hkj => by
  rw [proj_comp_mul_incl]
  refine Finset.sum_eq_zero fun m _ => ?_
  by_cases hm : m.1 < j.1 + r
  · rw [hA m j hm, LinearMap.zero_comp]
  · rw [hB k m (by omega), LinearMap.comp_zero]

theorem LowersGradeAtLeast.pow {r : ℕ} {A : Module.End R W}
    (hA : LowersGradeAtLeast e r A) (m : ℕ) : LowersGradeAtLeast e (m * r) (A ^ m) := by
  induction m with
  | zero => simpa using LowersGradeAtLeast.one e
  | succ m ih => rw [pow_succ', Nat.succ_mul, add_comm]; exact hA.comp e ih

/-- Master diagonal multiplicativity for degree-lowering endomorphisms. -/
theorem LowersGradeAtLeast.proj_comp_incl {r s : ℕ} {A B : Module.End R W}
    (hA : LowersGradeAtLeast e r A) (hB : LowersGradeAtLeast e s B)
    {k j m : Fin (n + 1)} (hj : j.1 + r = m.1) (hm : m.1 + s = k.1) :
    proj e j ∘ₗ (A * B) ∘ₗ incl e k =
      (proj e j ∘ₗ A ∘ₗ incl e m) ∘ₗ (proj e m ∘ₗ B ∘ₗ incl e k) := by
  rw [proj_comp_mul_incl, Finset.sum_eq_single m _ (fun h => (h (Finset.mem_univ m)).elim)]
  intro l _ hlm
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hlm) with hlt | hgt
  · rw [hA l j (by omega), LinearMap.zero_comp]
  · rw [hB k l (by omega), LinearMap.comp_zero]

theorem LowersGradeAtLeast.proj_apply_eq {r : ℕ} {A : Module.End R W}
    (hA : LowersGradeAtLeast e r A) {j m : Fin (n + 1)} (hm : j.1 + r = m.1) (x : W)
    (hgt : ∀ k : Fin (n + 1), m < k → proj e k x = 0) :
    proj e j (A x) = (proj e j ∘ₗ A ∘ₗ incl e m) (proj e m x) := by
  conv_lhs => rw [← sum_incl_proj e x, map_sum, map_sum]
  rw [Finset.sum_eq_single m]
  · rfl
  · intro k _ hkm
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hkm) with hlt | hgt'
    · simpa [LinearMap.comp_apply] using LinearMap.congr_fun (hA k j (by omega)) (proj e k x)
    · simp [hgt k hgt']
  · intro h; exact (h (Finset.mem_univ m)).elim

theorem StrictlyLowersGrade.lowersGradeAtLeast_pow {N : Module.End R W}
    (hN : StrictlyLowersGrade e N) (r : ℕ) : LowersGradeAtLeast e r (N ^ r) := by
  simpa using ((strictlyLowersGrade_iff_lowersGradeAtLeast_one e N).mp hN).pow e r

theorem StrictlyLowersGrade.proj_pow_incl_eq_zero {N : Module.End R W}
    (hN : StrictlyLowersGrade e N) {r : ℕ} {k j : Fin (n + 1)} (hkj : k.1 < j.1 + r) :
    proj e j ∘ₗ (N ^ r) ∘ₗ incl e k = 0 :=
  hN.lowersGradeAtLeast_pow e r k j hkj

theorem StrictlyLowersGrade.pow_incl_eq_zero {N : Module.End R W}
    (hN : StrictlyLowersGrade e N) {r : ℕ} {k : Fin (n + 1)} (hkr : k.1 < r) :
    (N ^ r) ∘ₗ incl e k = 0 :=
  LinearMap.ext fun v => ext_of_proj e fun j => by
    simpa [LinearMap.comp_apply] using
      LinearMap.congr_fun (hN.proj_pow_incl_eq_zero e (j := j) (by omega)) v

theorem StrictlyLowersGrade.pow_succ_eq_zero {N : Module.End R W}
    (hN : StrictlyLowersGrade e N) : N ^ (n + 1) = 0 :=
  (hN.lowersGradeAtLeast_pow e (n + 1)).eq_zero_of_lt e (Nat.lt_succ_self n)

theorem StrictlyLowersGrade.proj_pow_succ_incl {N : Module.End R W}
    (hN : StrictlyLowersGrade e N) {r : ℕ} {k j m : Fin (n + 1)}
    (hj : j.1 + r = m.1) (hm : m.1 + 1 = k.1) :
    proj e j ∘ₗ (N ^ (r + 1)) ∘ₗ incl e k =
      (proj e j ∘ₗ (N ^ r) ∘ₗ incl e m) ∘ₗ (proj e m ∘ₗ N ∘ₗ incl e k) := by
  rw [pow_succ]
  exact (hN.lowersGradeAtLeast_pow e r).proj_comp_incl e
    ((strictlyLowersGrade_iff_lowersGradeAtLeast_one e N).mp hN) hj hm

/-- Symmetric leading-part comparison for two strictly lowering endomorphisms agreeing on all
degree-`(-1)` steps. -/
theorem proj_pow_incl_eq_of_step_eq {N₁ N₂ : Module.End R W}
    (h₁ : StrictlyLowersGrade e N₁) (h₂ : StrictlyLowersGrade e N₂)
    (hstep : AgreesOnStepOne e N₁ N₂) (r : ℕ) {k j : Fin (n + 1)} (hkj : j.1 + r = k.1) :
    proj e j ∘ₗ (N₁ ^ r) ∘ₗ incl e k = proj e j ∘ₗ (N₂ ^ r) ∘ₗ incl e k := by
  induction r generalizing k j with
  | zero => simp
  | succ r ih =>
    let m : Fin (n + 1) := ⟨j.1 + 1, by omega⟩
    rw [pow_succ', pow_succ',
      ((strictlyLowersGrade_iff_lowersGradeAtLeast_one e N₁).mp h₁).proj_comp_incl e
        (h₁.lowersGradeAtLeast_pow e r) (m := m) rfl (by dsimp [m]; omega),
      ((strictlyLowersGrade_iff_lowersGradeAtLeast_one e N₂).mp h₂).proj_comp_incl e
        (h₂.lowersGradeAtLeast_pow e r) (m := m) rfl (by dsimp [m]; omega),
      hstep m j rfl, ih (by dsimp [m]; omega)]

theorem pow_n_eq_of_step_eq {N₁ N₂ : Module.End R W}
    (h₁ : StrictlyLowersGrade e N₁) (h₂ : StrictlyLowersGrade e N₂)
    (hstep : AgreesOnStepOne e N₁ N₂) : N₁ ^ n = N₂ ^ n := by
  refine LinearMap.ext fun x => ext_of_proj e fun j => ?_
  rw [← sum_incl_proj e x, map_sum, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases hkj : j.1 + n = k.1
  · exact LinearMap.congr_fun (proj_pow_incl_eq_of_step_eq e h₁ h₂ hstep n hkj) (proj e k x)
  · have hlt : k.1 < j.1 + n := by omega
    simpa [LinearMap.comp_apply] using congrArg (· (proj e k x))
      ((h₁.proj_pow_incl_eq_zero e hlt).trans (h₂.proj_pow_incl_eq_zero e hlt).symm)

theorem mem_lowerFilt_sub_one_iff (hn : 1 ≤ n)
    (S : Submodule R (F ⟨n - 1, Nat.lt_succ_of_le (Nat.sub_le n 1)⟩)) (x : W) :
    x ∈ lowerFilt e ⟨n - 1, Nat.lt_succ_of_le (Nat.sub_le n 1)⟩ S ↔
      proj e (Fin.last n) x = 0 ∧
        proj e ⟨n - 1, Nat.lt_succ_of_le (Nat.sub_le n 1)⟩ x ∈ S := by
  rw [lowerFilt_eq, mem_map_incl_sup_iSup_range_incl_iff]
  refine ⟨fun ⟨hgt, hS⟩ => ⟨hgt (Fin.last n) (Fin.lt_def.mpr (by dsimp; omega)), hS⟩,
    fun ⟨hl, hS⟩ => ⟨fun j hj => ?_, hS⟩⟩
  have hj' : n - 1 < j.1 := Fin.lt_def.mp hj
  exact (Fin.ext (by dsimp; omega) : j = Fin.last n) ▸ hl

section BoundaryMaps

variable (N : Module.End R W) (hn : 2 ≤ n)

/-- Top-to-zero map `μ' : F (n - 1) →ₗ[R] F 0` given by `proj 0 ∘ₗ N^(n - 1) ∘ₗ incl (n - 1)`. -/
def topMulMap : F ⟨n - 1, by omega⟩ →ₗ[R] F 0 :=
  proj e 0 ∘ₗ (N ^ (n - 1)) ∘ₗ incl e ⟨n - 1, by omega⟩

/-- Top degree-`(-1)` step `δ_top : F n →ₗ[R] F (n - 1)` given by `proj (n - 1) ∘ₗ N ∘ₗ incl n`. -/
def topStepMap : F (Fin.last n) →ₗ[R] F ⟨n - 1, by omega⟩ :=
  proj e ⟨n - 1, by omega⟩ ∘ₗ N ∘ₗ incl e (Fin.last n)

/-- Bottom-side image map `δ_bot : F n →ₗ[R] F 1` given by `proj 1 ∘ₗ N^(n - 1) ∘ₗ incl n`. -/
def botStepMap : F (Fin.last n) →ₗ[R] F ⟨1, by omega⟩ :=
  proj e ⟨1, by omega⟩ ∘ₗ (N ^ (n - 1)) ∘ₗ incl e (Fin.last n)

/-- Middle transport map `α : F (n - 1) →ₗ[R] F 1` given by
`proj 1 ∘ₗ N^(n - 2) ∘ₗ incl (n - 1)`. -/
def midStepMap : F ⟨n - 1, by omega⟩ →ₗ[R] F ⟨1, by omega⟩ :=
  proj e ⟨1, by omega⟩ ∘ₗ (N ^ (n - 2)) ∘ₗ incl e ⟨n - 1, by omega⟩

theorem StrictlyLowersGrade.proj_pow_succ_last (hN : StrictlyLowersGrade e N) {r : ℕ}
    {j : Fin (n + 1)} (hj : j.1 + r = n - 1) :
    proj e j ∘ₗ (N ^ (r + 1)) ∘ₗ incl e (Fin.last n) =
      (proj e j ∘ₗ (N ^ r) ∘ₗ incl e ⟨n - 1, by omega⟩) ∘ₗ topStepMap e N hn :=
  hN.proj_pow_succ_incl e (m := ⟨n - 1, by omega⟩) hj (by dsimp; omega)

theorem StrictlyLowersGrade.botStepMap_eq_midStepMap_comp_topStepMap
    (hN : StrictlyLowersGrade e N) :
    botStepMap e N hn = midStepMap e N hn ∘ₗ topStepMap e N hn := by
  simpa [botStepMap, midStepMap, show n - 2 + 1 = n - 1 by omega] using
    hN.proj_pow_succ_last e N hn (r := n - 2) (j := ⟨1, by omega⟩) (by dsimp; omega)

theorem StrictlyLowersGrade.pow_n_eq_zero_iff (hN : StrictlyLowersGrade e N) :
    N ^ n = 0 ↔ topMulMap e N hn ∘ₗ topStepMap e N hn = 0 := by
  have hcomp : proj e 0 ∘ₗ (N ^ n) ∘ₗ incl e (Fin.last n) =
      topMulMap e N hn ∘ₗ topStepMap e N hn := by
    simpa [topMulMap, Nat.sub_add_cancel (by omega : 1 ≤ n)] using
      hN.proj_pow_succ_last e N hn (r := n - 1) (j := 0) (by dsimp; omega)
  rw [← hcomp]
  refine ⟨fun h => by simp [h], fun h => LinearMap.ext fun x => ext_of_proj e fun j => ?_⟩
  by_cases hj : j = 0
  · subst hj
    rw [(hN.lowersGradeAtLeast_pow e n).proj_apply_eq e (m := Fin.last n) (by dsimp; omega) x
        (fun k hk => (not_lt_of_ge (Fin.le_last k) hk).elim)]
    simpa using LinearMap.congr_fun h (proj e (Fin.last n) x)
  · have hj0 : j.1 ≠ 0 := fun h0 => hj (Fin.ext h0)
    rw [← sum_incl_proj e x, map_sum, map_sum, LinearMap.zero_apply, map_zero]
    exact Finset.sum_eq_zero fun k _ => by
      simpa [LinearMap.comp_apply] using
        LinearMap.congr_fun (hN.proj_pow_incl_eq_zero e (by omega)) (proj e k x)

theorem StrictlyLowersGrade.pow_sub_one_incl_sub_one (hN : StrictlyLowersGrade e N)
    (v : F ⟨n - 1, by omega⟩) :
    (N ^ (n - 1)) (incl e ⟨n - 1, by omega⟩ v) = incl e 0 (topMulMap e N hn v) := by
  refine ext_of_proj e fun j => ?_
  by_cases hj : j = 0
  · subst hj; rw [proj_incl_same]; rfl
  · have hj0 : j.1 ≠ 0 := fun h0 => hj (Fin.ext h0)
    rw [proj_incl_ne e hj]
    simpa [LinearMap.comp_apply] using LinearMap.congr_fun
      (hN.proj_pow_incl_eq_zero e (r := n - 1) (k := ⟨n - 1, by omega⟩) (j := j) (by dsimp; omega))
      v

theorem StrictlyLowersGrade.pow_sub_one_apply (hN : StrictlyLowersGrade e N) (x : W) :
    (N ^ (n - 1)) x = incl e 0 (topMulMap e N hn (proj e ⟨n - 1, by omega⟩ x)) +
      (N ^ (n - 1)) (incl e (Fin.last n) (proj e (Fin.last n) x)) := by
  have hne : (⟨n - 1, by omega⟩ : Fin (n + 1)) ≠ Fin.last n := Fin.ne_of_val_ne (by dsimp; omega)
  conv_lhs => rw [← sum_incl_proj e x, map_sum]
  rw [← Finset.sum_subset (s₁ := {⟨n - 1, by omega⟩, Fin.last n}) (Finset.subset_univ _)
      (fun k _ hk => by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
        have hlt : k.1 < n - 1 := by
          have := Fin.val_ne_of_ne hk.1; have := Fin.val_ne_of_ne hk.2; dsimp at *; omega
        simpa [LinearMap.comp_apply] using
          LinearMap.congr_fun (hN.pow_incl_eq_zero e hlt) (proj e k x)),
    Finset.sum_pair hne, hN.pow_sub_one_incl_sub_one e N hn]

end BoundaryMaps

section ConjComparison

variable (e : W ≃ₗ[R] ⨁ k : Fin (n + 1), F k)

theorem proj_conj_pow_incl (M : Module.End R (⨁ k : Fin (n + 1), F k)) (r : ℕ)
    (k j : Fin (n + 1)) :
    proj e j ∘ₗ ((e.symm.toLinearMap ∘ₗ M ∘ₗ e.toLinearMap) ^ r) ∘ₗ incl e k =
      proj (LinearEquiv.refl R _) j ∘ₗ (M ^ r) ∘ₗ incl (LinearEquiv.refl R _) k := by
  change proj e j ∘ₗ (e.symm.conjRingEquiv M ^ r) ∘ₗ incl e k = _
  rw [← map_pow]
  exact LinearMap.ext fun _ => by simp [proj, incl, LinearEquiv.conjRingEquiv]

theorem StrictlyLowersGrade.conj {M : Module.End R (⨁ k : Fin (n + 1), F k)}
    (hM : StrictlyLowersGrade (LinearEquiv.refl R _) M) :
    StrictlyLowersGrade e (e.symm.toLinearMap ∘ₗ M ∘ₗ e.toLinearMap) := fun k j hkj => by
  rw [← pow_one (e.symm.toLinearMap ∘ₗ M ∘ₗ e.toLinearMap), proj_conj_pow_incl, pow_one]
  exact hM k j hkj

theorem proj_pow_incl_eq_of_step_eq_conj {N : Module.End R W}
    {M : Module.End R (⨁ k : Fin (n + 1), F k)} (hN : StrictlyLowersGrade e N)
    (hM : StrictlyLowersGrade (LinearEquiv.refl R _) M)
    (hstep : AgreesOnStepOne e N (e.symm.toLinearMap ∘ₗ M ∘ₗ e.toLinearMap))
    {r : ℕ} {k j : Fin (n + 1)} (hjk : j.1 + r = k.1) :
    proj e j ∘ₗ (N ^ r) ∘ₗ incl e k =
      proj (LinearEquiv.refl R _) j ∘ₗ (M ^ r) ∘ₗ incl (LinearEquiv.refl R _) k :=
  (proj_pow_incl_eq_of_step_eq e hN (hM.conj e) hstep r hjk).trans (proj_conj_pow_incl e M r k j)

end ConjComparison

end FinLowering
end SemiringBase

end Module.End.GradedLowering
