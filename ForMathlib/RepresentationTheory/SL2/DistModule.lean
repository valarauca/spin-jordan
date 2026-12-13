/-
Copyright (c) 2026 Spin-Jordan Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ForMathlib.LinearAlgebra.End.GradedLowering
import ForMathlib.RingTheory.BinomialLucas
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.LinearAlgebra.Eigenspace.Basic

/-!
# Kostant Divided-Power `Dist(SL₂)`-Modules

`DistSl2Module R M` over `[Ring R]`, `unipNilp`, `DualOp`, `casimir`, and `DistSl2.Submodule`.
-/

open scoped DirectSum

namespace DistSl2

/-- A Kostant divided-power `Dist(SL₂)`-module over an arbitrary ring `R`. -/
class DistSl2Module (R : Type*) (M : Type*) [Ring R] [AddCommGroup M] [Module R M] where
  weightSpace : ℤ → _root_.Submodule R M
  weightSpace_isInternal : DirectSum.IsInternal weightSpace
  E : ℕ → Module.End R M
  F : ℕ → Module.End R M
  E_zero : E 0 = 1
  F_zero : F 0 = 1
  E_mul : ∀ a b : ℕ, E a * E b = ((a + b).choose a) • E (a + b)
  F_mul : ∀ a b : ℕ, F a * F b = ((a + b).choose a) • F (a + b)
  E_mapsTo : ∀ (r : ℕ) (μ : ℤ), ∀ v ∈ weightSpace μ, E r v ∈ weightSpace (μ + 2 * (r : ℤ))
  F_mapsTo : ∀ (r : ℕ) (μ : ℤ), ∀ v ∈ weightSpace μ, F r v ∈ weightSpace (μ - 2 * (r : ℤ))
  E_F_comm : ∀ (a b : ℕ) (μ : ℤ), ∀ v ∈ weightSpace μ,
    E a (F b v) = ∑ j ∈ Finset.range (min a b + 1),
      Ring.choose (μ + (a : ℤ) - (b : ℤ)) j • F (b - j) (E (a - j) v)

/-- Transport an internal direct sum along a linear equivalence and injective index map. -/
theorem isInternal_extendByBot {R M N : Type*} [Ring R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] {ι κ : Type*} [DecidableEq ι] [DecidableEq κ] {f : ι → κ}
    (hf : Function.Injective f) (e : M ≃ₗ[R] N) {V : ι → _root_.Submodule R M}
    (hV : DirectSum.IsInternal V) :
    DirectSum.IsInternal (fun k : κ => ⨆ (i : ι) (_ : f i = k), (V i).map e.toLinearMap) := by
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top] at hV ⊢
  refine ⟨iSupIndep_def.mpr fun k => ?_, ?_⟩
  · rcases Classical.em (∃ i, f i = k) with ⟨i, rfl⟩ | hk
    · have hdisj : Disjoint ((V i).map e.toLinearMap) ((⨆ j ≠ i, V j).map e.toLinearMap) :=
        _root_.Submodule.disjoint_def.mpr fun _ ⟨_, hx, hxe⟩ ⟨y, hy, hye⟩ => by
          rw [← e.injective (hye.trans hxe.symm)] at hx
          rw [← hye, _root_.Submodule.disjoint_def.mp (iSupIndep_def.mp hV.1 i) y hx hy, map_zero]
      exact hdisj.mono (iSup₂_le fun _ hj => by rw [hf hj]) (iSup₂_le fun _ hk' => iSup₂_le fun j
        hj => by
          simp_rw [_root_.Submodule.map_iSup]
          exact le_iSup₂_of_le j (fun h => hk' (hj ▸ h ▸ rfl)) le_rfl)
    · rw [eq_bot_iff.mpr (iSup₂_le fun i hi => (hk ⟨i, hi⟩).elim)]
      exact disjoint_bot_left
  · rw [iSup_comm]
    simp_rw [eq_comm (a := f _), iSup_iSup_eq_left, ← _root_.Submodule.map_iSup, hV.2,
      _root_.Submodule.map_top, LinearMap.range_eq_top.mpr e.surjective]

section ExplicitOps

variable (R : Type*) (M : Type*) [Ring R] [AddCommGroup M] [Module R M] [DistSl2Module R M]

/-- The `μ`-weight space of a `Dist(SL₂)`-module `M`. -/
abbrev weightSpace (μ : ℤ) : _root_.Submodule R M := DistSl2Module.weightSpace (R := R) (M := M) μ

/-- Canonical linear equivalence between `M` and the direct sum of its weight spaces. -/
noncomputable def weightEquiv : M ≃ₗ[R] ⨁ μ : ℤ, weightSpace R M μ :=
  Module.End.GradedLowering.equivOfIsInternal (DistSl2Module.weightSpace_isInternal (R := R))

/-- `M` has all nonzero weights in `[-B, B]`. -/
def HasWeightBound (B : ℕ) : Prop := ∀ μ : ℤ, (B : ℤ) < |μ| → weightSpace R M μ = ⊥

/-- Every nonzero weight of `M` has the same parity as `c`. -/
def HasWeightParity (c : ℤ) : Prop := ∀ μ : ℤ, μ % 2 ≠ c % 2 → weightSpace R M μ = ⊥

variable {M}

/-- Raising divided-power operator `E^{(r)}` on `M`. -/
abbrev E (r : ℕ) : Module.End R M := DistSl2Module.E (R := R) (M := M) r

/-- Lowering divided-power operator `F^{(r)}` on `M`. -/
abbrev F (r : ℕ) : Module.End R M := DistSl2Module.F (R := R) (M := M) r

/-- Projection onto the `μ`-weight space of `M`. -/
noncomputable def weightProj (μ : ℤ) : Module.End R M :=
  (weightSpace R M μ).subtype.comp (Module.End.GradedLowering.proj (weightEquiv R M) μ)

/-- Unipotent nilpotent lowering operator `∑_{r ≥ 1} F^{(r)}` on `M`. -/
noncomputable def unipNilp : Module.End R M := ∑ᶠ r : ℕ, F R (r + 1)

/-- Integral Casimir operator `4 F^{(1)} E^{(1)} + (H + 1)²` on `M`. -/
noncomputable def casimir : Module.End R M :=
  (DirectSum.toModule R ℤ M fun μ =>
    (((4 : ℤ) • (F R 1 ∘ₗ E R 1)) + (((μ + 1) ^ 2 : ℤ) • LinearMap.id)).comp
      (weightSpace R M μ).subtype).comp (weightEquiv R M).toLinearMap

end ExplicitOps

section BasicAPI

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M] [DistSl2Module R M]

@[simp] theorem E_zero_apply (x : M) : E R 0 x = x := by simp [E, DistSl2Module.E_zero]

@[simp] theorem F_zero_apply (x : M) : F R 0 x = x := by simp [F, DistSl2Module.F_zero]

theorem weightEquiv_apply_of_mem {μ : ℤ} {v : M} (hv : v ∈ weightSpace R M μ) :
    weightEquiv R M v = DirectSum.lof R ℤ (fun ν => ↥(weightSpace R M ν)) μ ⟨v, hv⟩ :=
  (congrArg (weightEquiv R M) (by simp [weightEquiv] :
    v = Module.End.GradedLowering.incl (weightEquiv R M) μ ⟨v, hv⟩)).trans
    (by simp [Module.End.GradedLowering.incl])

theorem weightProj_mem (μ : ℤ) (x : M) : weightProj R μ x ∈ weightSpace R M μ :=
  (Module.End.GradedLowering.proj (weightEquiv R M) μ x).2

theorem weightProj_apply_of_mem_weightSpace {μ ν : ℤ} {v : M} (hv : v ∈ weightSpace R M ν) :
    weightProj R μ v = if μ = ν then v else 0 := by
  conv_lhs => rw [show v = Module.End.GradedLowering.incl (weightEquiv R M) ν ⟨v, hv⟩ by
    simp [weightEquiv]]
  rcases eq_or_ne μ ν with rfl | h
  · simp [weightProj, Module.End.GradedLowering.proj_incl_same]
  · simp [weightProj, h, Module.End.GradedLowering.proj_incl_ne _ h]

theorem weightProj_apply_of_mem {μ : ℤ} {v : M} (hv : v ∈ weightSpace R M μ) :
    weightProj R μ v = v := by simp [weightProj_apply_of_mem_weightSpace hv]

theorem weightProj_apply_of_ne {μ ν : ℤ} (h : μ ≠ ν) {v : M} (hv : v ∈ weightSpace R M ν) :
    weightProj R μ v = 0 := by simp [weightProj_apply_of_mem_weightSpace hv, h]

theorem sum_support_weightProj [∀ μ (v : ↥(weightSpace R M μ)), Decidable (v ≠ 0)] (x : M) :
    ∑ μ ∈ (weightEquiv R M x).support, weightProj R μ x = x := by
  simpa [weightProj, Module.End.GradedLowering.incl_equivOfIsInternal, weightEquiv] using
    Module.End.GradedLowering.sum_support_incl_proj (weightEquiv R M) x

theorem linearMap_ext_of_weightSpace {N : Type*} [AddCommGroup N] [Module R N]
    {f g : M →ₗ[R] N} (h : ∀ μ, ∀ v ∈ weightSpace R M μ, f v = g v) : f = g := by
  classical
  exact LinearMap.ext fun x => (congrArg f (sum_support_weightProj (R := R) x)).symm.trans <|
    (map_sum f _ _).trans <| (Finset.sum_congr rfl fun μ _ => h μ _ (weightProj_mem μ x)).trans <|
      (map_sum g _ _).symm.trans (congrArg g (sum_support_weightProj (R := R) x))

theorem map_weightProj_of_mapsTo_weightSpace {N : Type*} [AddCommGroup N] [Module R N]
    [DistSl2Module R N] {f : M →ₗ[R] N}
    (hf : ∀ μ, ∀ v ∈ weightSpace R M μ, f v ∈ weightSpace R N μ) (μ : ℤ) :
    f ∘ₗ weightProj R μ = weightProj R μ ∘ₗ f :=
  linearMap_ext_of_weightSpace fun ν v hv => by
    simp only [LinearMap.comp_apply]
    rcases eq_or_ne μ ν with rfl | h
    · rw [weightProj_apply_of_mem hv, weightProj_apply_of_mem (hf μ v hv)]
    · rw [weightProj_apply_of_ne h hv, map_zero, weightProj_apply_of_ne h (hf ν v hv)]

theorem HasWeightBound.eq_zero_of_mem {B : ℕ} (h : HasWeightBound R M B) {μ : ℤ} {v : M}
    (hv : v ∈ weightSpace R M μ) (hμ : (B : ℤ) < |μ|) : v = 0 :=
  (_root_.Submodule.mem_bot R).mp (h μ hμ ▸ hv)

theorem HasWeightBound.F_eq_zero {B : ℕ} (hB : HasWeightBound R M B) {r : ℕ} (hr : B < r) :
    F R (M := M) r = 0 :=
  linearMap_ext_of_weightSpace fun μ v hv => by
    by_cases hμ : (B : ℤ) < |μ|
    · rw [hB.eq_zero_of_mem hv hμ, map_zero, LinearMap.zero_apply]
    · have := abs_le.mp (le_of_not_gt hμ)
      exact hB.eq_zero_of_mem (DistSl2Module.F_mapsTo r μ v hv) (lt_abs.mpr (Or.inr (by omega)))

theorem HasWeightBound.unipNilp_eq_sum {B : ℕ} (hB : HasWeightBound R M B) :
    unipNilp R (M := M) = ∑ r ∈ Finset.range B, F R r.succ :=
  finsum_eq_sum_of_support_subset _ fun r hr => Finset.mem_coe.mpr <| Finset.mem_range.mpr <|
    by_contra fun hge => hr (hB.F_eq_zero (by omega))

/-- Single-term Kostant commutation when `μ + 2(a - min a b + 1) > B` under `HasWeightBound B`. -/
theorem HasWeightBound.E_F_eq_single_term {B : ℕ} (hB : HasWeightBound R M B)
    {a b : ℕ} {μ : ℤ} {v : M} (hv : v ∈ weightSpace R M μ)
    (hwt : (B : ℤ) < μ + 2 * ((a - min a b + 1 : ℕ) : ℤ)) :
    E R a (F R b v) =
      Ring.choose (μ + (a : ℤ) - (b : ℤ)) (min a b) • F R (b - min a b) (E R (a - min a b) v) := by
  rw [DistSl2Module.E_F_comm a b μ v hv, Finset.sum_eq_single (min a b)]
  · intro j hj hjm
    have := Finset.mem_range.mp hj
    rw [hB.eq_zero_of_mem (DistSl2Module.E_mapsTo (a - j) μ v hv) (lt_abs.mpr (Or.inl (by omega))),
      map_zero, smul_zero]
  · exact fun h => (h (Finset.mem_range.mpr (Nat.lt_succ_self _))).elim

/-- Dual Kostant commutation `F a (E b v)`, derived from `E_F_comm` via Vandermonde. -/
theorem F_E_comm (a b : ℕ) (μ : ℤ) {v : M} (hv : v ∈ weightSpace R M μ) :
    F R a (E R b v) = ∑ j ∈ Finset.range (min a b + 1),
        Ring.choose (-μ + (a : ℤ) - (b : ℤ)) j • E R (b - j) (F R (a - j) v) := by
  generalize hmin : min a b = n
  induction n using Nat.strongRecOn generalizing a b with
  | ind n ih =>
    let t m := E R (b - m) (F R (a - m) v)
    let c₁ j := Ring.choose (μ + (b : ℤ) - (a : ℤ)) j
    let c₂ k := Ring.choose (-μ + (a : ℤ) - (b : ℤ)) k
    let s j := ∑ k ∈ Finset.range (n + 1 - j), (c₁ j * c₂ k) • t (j + k)
    have hEF : E R b (F R a v) = F R a (E R b v) + ∑ j ∈ Finset.Ico 1 (n + 1),
        c₁ j • F R (a - j) (E R (b - j) v) := by
      have h := DistSl2Module.E_F_comm (R := R) b a μ v hv
      rw [min_comm, hmin, Finset.sum_range_eq_add_Ico _ (Nat.succ_pos n)] at h
      simpa [c₁, Ring.choose_zero_right] using h
    have hrew {j} (hj : j ∈ Finset.Ico 1 (n + 1)) : c₁ j • F R (a - j) (E R (b - j) v) = s j := by
      have ⟨_, _⟩ := Finset.mem_Ico.mp hj
      rw [ih (n - j) (by omega) (a - j) (b - j) (by omega), Finset.smul_sum,
        show n - j + 1 = n + 1 - j by omega]
      exact Finset.sum_congr rfl fun _ _ => by
        rw [show -μ + ((a - j : ℕ) : ℤ) - ((b - j : ℕ) : ℤ) = -μ + (a : ℤ) - (b : ℤ) by omega,
          smul_smul, Nat.sub_sub, Nat.sub_sub]
    have hfull : ∑ j ∈ Finset.range (n + 1), s j =
        ∑ r ∈ Finset.range (n + 1), (∑ ij ∈ Finset.antidiagonal r, c₁ ij.1 * c₂ ij.2) • t r := by
      rw [Finset.sum_range_sub_eq_sum_antidiagonal n fun j k => (c₁ j * c₂ k) • t (j + k)]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.sum_smul]
      exact Finset.sum_congr rfl fun ij hij => by rw [Finset.mem_antidiagonal.mp hij]
    refine add_right_cancel (hEF.symm.trans (Eq.symm ?_))
    rw [Finset.sum_congr rfl fun _ hj => hrew hj, show (∑ m ∈ Finset.range (n + 1), c₂ m • t m) +
        ∑ j ∈ Finset.Ico 1 (n + 1), s j = ∑ j ∈ Finset.range (n + 1), s j by
        conv_rhs => rw [Finset.sum_range_eq_add_Ico _ (Nat.succ_pos n)]
        simp [s, c₁], hfull, Finset.sum_congr rfl fun m _ => congrArg (· • t m) (by
        simpa [c₁, c₂, show (μ + (b : ℤ) - (a : ℤ)) + (-μ + (a : ℤ) - (b : ℤ)) = 0 by ring] using
          (Ring.add_choose_eq (R := ℤ) (r := μ + (b : ℤ) - (a : ℤ))
            (s := -μ + (a : ℤ) - (b : ℤ)) m (Commute.all _ _)).symm), Finset.sum_eq_single 0]
    · simp [t]
    · exact fun m _ hm => (Nat.exists_eq_succ_of_ne_zero hm).elim fun _ hk => by simp [hk]
    · exact fun h => (h (Finset.mem_range.mpr (Nat.succ_pos n))).elim

end BasicAPI

/-- Chevalley opposite module `DualOp M` swapping `E ↔ F` and `μ ↔ -μ`. -/
def DualOp (M : Type*) : Type _ := M

namespace DualOp

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]

instance : AddCommGroup (DualOp M) := inferInstanceAs (AddCommGroup M)

instance : Module R (DualOp M) := inferInstanceAs (Module R M)

/-- Underlying linear equivalence `M ≃ₗ[R] DualOp M`. -/
def equiv (R M : Type*) [Ring R] [AddCommGroup M] [Module R M] : M ≃ₗ[R] DualOp M :=
  LinearEquiv.refl R M

instance [DistSl2Module R M] : DistSl2Module R (DualOp M) where
  weightSpace μ := (weightSpace R M (-μ)).map (equiv R M).toLinearMap
  weightSpace_isInternal := by
    convert isInternal_extendByBot neg_injective (equiv R M)
      (DistSl2Module.weightSpace_isInternal (R := R) (M := M)) using 1
    exact funext fun μ => le_antisymm (le_iSup₂_of_le (-μ) (neg_neg μ) le_rfl)
      (iSup₂_le fun ν hν => by rw [← neg_neg ν, hν])
  E r := (equiv R M).toLinearMap ∘ₗ F R r ∘ₗ (equiv R M).symm.toLinearMap
  F r := (equiv R M).toLinearMap ∘ₗ E R r ∘ₗ (equiv R M).symm.toLinearMap
  E_zero := LinearMap.ext fun _ => congrArg (equiv R M) (F_zero_apply _)
  F_zero := LinearMap.ext fun _ => congrArg (equiv R M) (E_zero_apply _)
  E_mul a b := LinearMap.ext fun x => congrArg (equiv R M)
    (LinearMap.congr_fun (DistSl2Module.F_mul (R := R) (M := M) a b) ((equiv R M).symm x))
  F_mul a b := LinearMap.ext fun x => congrArg (equiv R M)
    (LinearMap.congr_fun (DistSl2Module.E_mul (R := R) (M := M) a b) ((equiv R M).symm x))
  E_mapsTo r μ _ := fun ⟨v, hv, h⟩ => ⟨F R r v, by
    simpa [sub_eq_add_neg, neg_add, add_comm] using DistSl2Module.F_mapsTo r (-μ) v hv,
    by simp [← h]⟩
  F_mapsTo r μ _ := fun ⟨v, hv, h⟩ => ⟨E R r v, by
    simpa [neg_sub, sub_eq_add_neg, add_comm] using DistSl2Module.E_mapsTo r (-μ) v hv,
    by simp [← h]⟩
  E_F_comm a b μ _ := fun ⟨v, hv, h⟩ => h ▸
    (congrArg (equiv R M) (F_E_comm (R := R) (M := M) a b (-μ) hv)).trans
      (by simp [neg_neg, map_sum, map_zsmul])

theorem hasWeightBound [DistSl2Module R M] {B : ℕ} (hB : HasWeightBound R M B) :
    HasWeightBound R (DualOp M) B := fun μ hμ =>
  (congrArg (_root_.Submodule.map (equiv R M).toLinearMap) (hB (-μ) (by rwa [abs_neg]))).trans
    (_root_.Submodule.map_bot _)

end DualOp

section DualityAndCasimir

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M] [DistSl2Module R M]

theorem HasWeightBound.E_eq_zero {B : ℕ} (hB : HasWeightBound R M B) {r : ℕ} (hr : B < r) :
    E R (M := M) r = 0 := LinearMap.ext fun _ => (DualOp.equiv R M).injective <|
  (LinearMap.congr_fun ((DualOp.hasWeightBound hB).F_eq_zero hr) _).trans (map_zero _).symm

/-- `F B` and `E B` identify `weightSpace B ≃ₗ[R] weightSpace (-B)` under `HasWeightBound B`. -/
def HasWeightBound.weightSpaceEquivNeg {B : ℕ} (hB : HasWeightBound R M B) :
    weightSpace R M (B : ℤ) ≃ₗ[R] weightSpace R M (-(B : ℤ)) :=
  LinearEquiv.ofLinearMap
    ((F R B).restrict fun v hv => by simpa [two_mul] using DistSl2Module.F_mapsTo B (B : ℤ) v hv)
    ((E R B).restrict fun w hw => by simpa [two_mul] using DistSl2Module.E_mapsTo B (-(B : ℤ)) w hw)
    (LinearMap.ext fun w => Subtype.ext <| (DualOp.equiv R M).injective <| by
      change E R (M := DualOp M) B (F R B (DualOp.equiv R M w.1)) = DualOp.equiv R M w.1
      simpa only [min_self, add_sub_cancel_right, Ring.choose_natCast, Nat.choose_self,
        Nat.cast_one, one_zsmul, Nat.sub_self, E_zero_apply, F_zero_apply] using
        (DualOp.hasWeightBound hB).E_F_eq_single_term (a := B) (b := B)
          (v := DualOp.equiv R M w.1) ⟨w.1, w.2, rfl⟩ (by omega))
    (LinearMap.ext fun v => Subtype.ext <| by
      simpa [Ring.choose_natCast] using hB.E_F_eq_single_term (a := B) (b := B) v.2 (by omega))

theorem casimir_apply_of_mem {μ : ℤ} {v : M} (hv : v ∈ weightSpace R M μ) :
    casimir R v = (4 : ℤ) • F R 1 (E R 1 v) + ((μ + 1) ^ 2 : ℤ) • v := by
  simp only [casimir, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    weightEquiv_apply_of_mem hv, DirectSum.toModule_lof, LinearMap.add_apply,
    LinearMap.smul_apply, LinearMap.id_apply, _root_.Submodule.coe_subtype]

theorem casimir_mapsTo_weightSpace (μ : ℤ) {v : M} (hv : v ∈ weightSpace R M μ) :
    casimir R v ∈ weightSpace R M μ := (casimir_apply_of_mem hv).symm ▸
  add_mem (zsmul_mem (by
      simpa using DistSl2Module.F_mapsTo (R := R) 1 _ _
        (DistSl2Module.E_mapsTo (R := R) 1 μ v hv)) 4) (zsmul_mem hv _)

theorem casimir_comm_weightProj (μ : ℤ) :
    casimir R (M := M) ∘ₗ weightProj R μ = weightProj R μ ∘ₗ casimir R (M := M) :=
  map_weightProj_of_mapsTo_weightSpace (fun ν _ hv => casimir_mapsTo_weightSpace ν hv) μ

theorem casimir_comm_E (r : ℕ) :
    casimir R (M := M) ∘ₗ E R r = E R r ∘ₗ casimir R (M := M) :=
  linearMap_ext_of_weightSpace fun μ v hv => by
    simp only [LinearMap.comp_apply]
    rw [casimir_apply_of_mem (DistSl2Module.E_mapsTo (R := R) r μ v hv),
      casimir_apply_of_mem hv, map_add, map_zsmul, map_zsmul]
    cases r with
    | zero => simp
    | succ k =>
      have hEF := DistSl2Module.E_F_comm (R := R) (k + 1) 1 _ _ (DistSl2Module.E_mapsTo 1 μ v hv)
      have hE1 : E R (k + 1) (E R 1 v) = E R 1 (E R (k + 1) v) := by
        simpa only [Module.End.mul_apply] using LinearMap.congr_fun (show E R (M := M) (k + 1) *
          E R 1 = E R 1 * E R (k + 1) by rw [DistSl2Module.E_mul, DistSl2Module.E_mul,
            add_comm 1 (k + 1), Nat.choose_succ_self_right, Nat.choose_one_right]) v
      have hEr : E R k (E R 1 v) = (k + 1 : ℕ) • E R (k + 1) v := by
        simpa only [Module.End.mul_apply, LinearMap.smul_apply, Nat.choose_succ_self_right] using
          LinearMap.congr_fun (DistSl2Module.E_mul (R := R) k 1) v
      simp only [Nat.min_eq_right (Nat.succ_pos k), Finset.sum_range_succ, Finset.sum_range_zero,
        zero_add, Ring.choose_zero_right, Ring.choose_one_right, Nat.sub_zero, Nat.sub_self,
        Nat.add_sub_cancel, one_zsmul, F_zero_apply, hE1, hEr, ← natCast_zsmul, smul_smul] at hEF
      rw [hEF, smul_add, smul_smul]
      conv_rhs => rw [add_assoc, ← add_smul]
      congr 2
      push_cast
      ring

theorem casimir_dualOp_comp :
    casimir R (M := DualOp M) ∘ₗ (DualOp.equiv R M).toLinearMap =
      (DualOp.equiv R M).toLinearMap ∘ₗ casimir R (M := M) :=
  linearMap_ext_of_weightSpace (R := R) (M := M) fun μ v hv => by
    have hEF := DistSl2Module.E_F_comm (R := R) 1 1 μ v hv
    simp only [min_self, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.sub_zero,
      Nat.sub_self, Ring.choose_zero_right, Ring.choose_one_right, one_zsmul, F_zero_apply,
      E_zero_apply, add_sub_cancel_right] at hEF
    change casimir R (M := DualOp M) (DualOp.equiv R M v) = DualOp.equiv R M (casimir R v)
    rw [casimir_apply_of_mem (M := DualOp M) (⟨v, by rwa [neg_neg], rfl⟩ :
      DualOp.equiv R M v ∈ weightSpace R (DualOp M) (-μ)), casimir_apply_of_mem hv]
    change (4 : ℤ) • DualOp.equiv R M (E R 1 (F R 1 v)) + ((-μ + 1) ^ 2 : ℤ) • _ = _
    rw [hEF, map_add, map_zsmul, smul_add, smul_smul, add_assoc, ← add_smul, map_add, map_zsmul,
      map_zsmul]
    congr 2
    ring

theorem casimir_comm_F (r : ℕ) :
    casimir R (M := M) ∘ₗ F R r = F R r ∘ₗ casimir R (M := M) :=
  LinearMap.ext fun x => (DualOp.equiv R M).injective <|
    (LinearMap.congr_fun (casimir_dualOp_comp (R := R) (M := M)) (F R r x)).symm.trans <|
      (LinearMap.congr_fun (casimir_comm_E (R := R) (M := DualOp M) r) (DualOp.equiv R M x)).trans
        (congrArg _ (LinearMap.congr_fun (casimir_dualOp_comp (R := R) (M := M)) x))

/-- Predicate that `f : M →ₗ[R] N` intertwines all `weightProj`, `E`, and `F`. -/
structure IsHom (R : Type*) {M N : Type*} [Ring R] [AddCommGroup M] [Module R M]
    [DistSl2Module R M] [AddCommGroup N] [Module R N] [DistSl2Module R N] (f : M →ₗ[R] N) :
    Prop where
  map_weightProj : ∀ μ, f ∘ₗ weightProj R μ = weightProj R μ ∘ₗ f
  map_E : ∀ r, f ∘ₗ E R r = E R r ∘ₗ f
  map_F : ∀ r, f ∘ₗ F R r = F R r ∘ₗ f

theorem casimir_isHom : IsHom R (casimir R (M := M)) :=
  ⟨casimir_comm_weightProj, casimir_comm_E, casimir_comm_F⟩

end DualityAndCasimir

/-- Bundled `Dist(SL₂)`-invariant, weight-graded submodule of a `DistSl2Module R M`. -/
structure Submodule (R M : Type*) [Ring R] [AddCommGroup M] [Module R M]
    [DistSl2Module R M] where
  toSubmodule : _root_.Submodule R M
  weightProj_mem : ∀ μ, ∀ x ∈ toSubmodule, weightProj R μ x ∈ toSubmodule
  E_mem : ∀ r, ∀ x ∈ toSubmodule, E R r x ∈ toSubmodule
  F_mem : ∀ r, ∀ x ∈ toSubmodule, F R r x ∈ toSubmodule

namespace Submodule

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M] [DistSl2Module R M]

instance : SetLike (Submodule R M) M where
  coe S := S.toSubmodule
  coe_injective := fun ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ h => by
    cases SetLike.coe_injective h
    rfl

instance (S : Submodule R M) : AddCommGroup S := inferInstanceAs (AddCommGroup S.toSubmodule)

instance (S : Submodule R M) : Module R S := inferInstanceAs (Module R S.toSubmodule)

instance (S : Submodule R M) : DistSl2Module R S where
  weightSpace μ := (weightSpace R M μ).comap S.toSubmodule.subtype
  weightSpace_isInternal := by
    classical
    rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
    have hM := (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).mp
      (DistSl2Module.weightSpace_isInternal (R := R) (M := M))
    refine ⟨iSupIndep_def.mpr fun μ => _root_.Submodule.disjoint_def.mpr fun x hxμ hxs =>
      Subtype.ext (_root_.Submodule.disjoint_def.mp (iSupIndep_def.mp hM.1 μ) x.1 hxμ
        ((by simp_rw [_root_.Submodule.map_iSup]
             exact iSup₂_le fun ν hν => le_iSup₂_of_le ν hν (_root_.Submodule.map_comap_le _ _) :
          _root_.Submodule.map S.toSubmodule.subtype _ ≤ _) ⟨x, hxs, rfl⟩)),
      eq_top_iff.mpr fun x _ => ?_⟩
    have hx : x = ∑ μ ∈ (weightEquiv R M x.1).support,
        (⟨weightProj R μ x.1, S.weightProj_mem μ x.1 x.2⟩ : S) := Subtype.ext <| by
      change x.1 = S.toSubmodule.subtype _
      rw [map_sum]
      exact (sum_support_weightProj (R := R) x.1).symm
    exact hx ▸ _root_.Submodule.sum_mem _ fun μ _ =>
      _root_.Submodule.mem_iSup_of_mem μ (DistSl2.weightProj_mem μ x.1)
  E r := (E R r).restrict (S.E_mem r)
  F r := (F R r).restrict (S.F_mem r)
  E_zero := LinearMap.ext fun _ => Subtype.ext (E_zero_apply _)
  F_zero := LinearMap.ext fun _ => Subtype.ext (F_zero_apply _)
  E_mul a b := LinearMap.ext fun x => Subtype.ext (DFunLike.congr_fun (DistSl2Module.E_mul a b) x.1)
  F_mul a b := LinearMap.ext fun x => Subtype.ext (DFunLike.congr_fun (DistSl2Module.F_mul a b) x.1)
  E_mapsTo r μ x hx := DistSl2Module.E_mapsTo r μ x.1 hx
  F_mapsTo r μ x hx := DistSl2Module.F_mapsTo r μ x.1 hx
  E_F_comm a b μ x hx := Subtype.ext <| (DistSl2Module.E_F_comm (R := R) a b μ x.1 hx).trans <| by
    change _ = S.toSubmodule.subtype _
    rw [map_sum]
    rfl

@[simp] theorem coe_E (S : Submodule R M) (r : ℕ) (x : S) :
    (E R (M := S) r x : M) = E R r x.1 := rfl

@[simp] theorem coe_F (S : Submodule R M) (r : ℕ) (x : S) :
    (F R (M := S) r x : M) = F R r x.1 := rfl

theorem coe_weightProj (S : Submodule R M) (μ : ℤ) (x : S) :
    (weightProj R (M := S) μ x : M) = weightProj R μ x.1 :=
  LinearMap.congr_fun
    (map_weightProj_of_mapsTo_weightSpace (M := S) (f := S.toSubmodule.subtype)
      (fun _ _ hv => hv) μ) x

theorem coe_casimir (S : Submodule R M) (x : S) : (casimir R (M := S) x : M) = casimir R x.1 :=
  LinearMap.congr_fun (linearMap_ext_of_weightSpace (M := S)
    (f := S.toSubmodule.subtype.comp (casimir R)) (g := (casimir R).comp S.toSubmodule.subtype)
    fun _ v hv => (congrArg Subtype.val (casimir_apply_of_mem hv)).trans
      (casimir_apply_of_mem (v := v.1) hv).symm) x

theorem hasWeightBound (S : Submodule R M) {B : ℕ} (hB : HasWeightBound R M B) :
    HasWeightBound R S B :=
  fun _ hμ => eq_bot_iff.mpr fun _ hx => Subtype.ext (hB.eq_zero_of_mem hx hμ)

theorem hasWeightParity (S : Submodule R M) {c : ℤ} (hpar : HasWeightParity R M c) :
    HasWeightParity R S c := fun μ hμ => eq_bot_iff.mpr fun _ hx =>
  Subtype.ext ((_root_.Submodule.mem_bot R).mp (hpar μ hμ ▸ hx))

theorem unipNilp_mem (S : Submodule R M) {B : ℕ} (hB : HasWeightBound R M B)
    {x : M} (hx : x ∈ S.toSubmodule) : unipNilp R x ∈ S.toSubmodule :=
  (hB.unipNilp_eq_sum ▸ LinearMap.sum_apply _ _ _).symm ▸
    S.toSubmodule.sum_mem fun r _ => S.F_mem r.succ x hx

theorem unipNilp_eq_restrict (S : Submodule R M) {B : ℕ} (hB : HasWeightBound R M B) :
    unipNilp R (M := S) = (unipNilp R (M := M)).restrict (fun _ hx => S.unipNilp_mem hB hx) :=
  LinearMap.ext fun x => Subtype.ext <| by
    change S.toSubmodule.subtype (unipNilp R (M := S) x) = unipNilp R x.1
    rw [(S.hasWeightBound hB).unipNilp_eq_sum, hB.unipNilp_eq_sum, LinearMap.sum_apply,
      LinearMap.sum_apply, map_sum]
    rfl

variable {N : Type*} [AddCommGroup N] [Module R N] [DistSl2Module R N]

/-- Kernel `DistSl2.Submodule` of an equivariant linear map. -/
def ker {f : M →ₗ[R] N} (hf : IsHom R f) : Submodule R M :=
  ⟨LinearMap.ker f,
    fun μ x hx => by simpa [LinearMap.mem_ker.mp hx] using LinearMap.congr_fun (hf.1 μ) x,
    fun r x hx => by simpa [LinearMap.mem_ker.mp hx] using LinearMap.congr_fun (hf.2 r) x,
    fun r x hx => by simpa [LinearMap.mem_ker.mp hx] using LinearMap.congr_fun (hf.3 r) x⟩

/-- Range `DistSl2.Submodule` of an equivariant linear map. -/
def range {f : M →ₗ[R] N} (hf : IsHom R f) : Submodule R N :=
  ⟨LinearMap.range f,
    fun μ _ ⟨y, hy⟩ => ⟨weightProj R μ y, by simpa [hy] using LinearMap.congr_fun (hf.1 μ) y⟩,
    fun r _ ⟨y, hy⟩ => ⟨E R r y, by simpa [hy] using LinearMap.congr_fun (hf.2 r) y⟩,
    fun r _ ⟨y, hy⟩ => ⟨F R r y, by simpa [hy] using LinearMap.congr_fun (hf.3 r) y⟩⟩

/-- Generalized eigenspace `DistSl2.Submodule` of an equivariant endomorphism. -/
def maxGenEigenspace {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [DistSl2Module R M] {T : Module.End R M} (hT : IsHom R T) (c : R) : Submodule R M :=
  ⟨T.maxGenEigenspace c,
    fun μ _ hx => Module.End.mapsTo_maxGenEigenspace_of_comm (hT.map_weightProj μ) c hx,
    fun r _ hx => Module.End.mapsTo_maxGenEigenspace_of_comm (hT.map_E r) c hx,
    fun r _ hx => Module.End.mapsTo_maxGenEigenspace_of_comm (hT.map_F r) c hx⟩

end Submodule

end DistSl2
