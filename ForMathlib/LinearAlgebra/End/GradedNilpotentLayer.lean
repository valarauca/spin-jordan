/-
Copyright (c) 2026 Spin-Jordan Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ForMathlib.LinearAlgebra.AdditiveInvariant
import ForMathlib.LinearAlgebra.End.GradedLowering
import ForMathlib.LinearAlgebra.End.Layer
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Top Two Layers of Graded Strictly Degree-Lowering Nilpotent Endomorphisms

Builds on `ForMathlib.LinearAlgebra.End.GradedLowering` and `ForMathlib.LinearAlgebra.End.Layer`
over an arbitrary `[Ring R]` and `[AddCommGroup W]` uniformly for all `2 ≤ n` (including `n = 2`).

## Main definitions

* `Module.End.GradedLowering.IsTopLayerRegular`: regularity witness governing the top two layers
  `n - 1` and `n - 2` (with constructors `ofInjectiveBot` and `ofCompZero`).
* `Module.End.GradedLowering.SubTwoQuot`: canonical subquotient
  `ker (topMulMap e N hn) ⧸ (range (topStepMap e N hn)).submoduleOf _`.
* `Module.End.GradedLowering.rangePowSubOneEquiv`, `bottomLayerSubOneEquiv`: canonical
  identifications `range (N ^ (n - 1)) ≃ₗ[R] F 0 × F (Fin.last n)` and
  `BottomLayer N (n - 1) ≃ₗ[R] F 0 × F (Fin.last n)`.
* `Module.End.GradedLowering.topLayerSubTwoEquiv`, `bottomLayerSubTwoEquiv`: computable/canonical
  identifications of `TopLayer N (n - 2)` and `BottomLayer N (n - 2)` with `SubTwoQuot e N hn`.

## Main results

* `isTopLayerRegular_iff_of_step_eq`: invariance of `IsTopLayerRegular` under perturbations
  preserving all degree-`(-1)` steps.
* `ker_pow_sub_one_eq`, `ker_sup_range_inf_ker_eq`: exact graded submodule decompositions.
* `bottomLayerSubOneEquiv_natural`, `topLayerSubTwoEquiv_natural`,
  `bottomLayerSubTwoEquiv_natural`: semilinear naturality over arbitrary `σ : R →+* R'`.
* `additiveInvariant_bottomLayer_sub_one`, `additiveInvariant_bottomLayer_sub_two_add` and their
  instantiations for `Module.length`, `Module.rank`, and `Module.finrank`.
-/

open scoped DirectSum

namespace Module.End.GradedLowering

open LinearMap

section TopTwoLayers

variable {R W : Type*} {n : ℕ} {F : Fin (n + 1) → Type*} [Ring R]
  [AddCommGroup W] [Module R W] [∀ k, AddCommGroup (F k)] [∀ k, Module R (F k)]

/-- Regularity witness governing the top two layers `n - 1` and `n - 2` uniformly for `2 ≤ n`. -/
structure IsTopLayerRegular (e : W ≃ₗ[R] ⨁ k : Fin (n + 1), F k) (N : Module.End R W)
    (hn : 2 ≤ n) : Prop where
  strictlyLowers : StrictlyLowersGrade e N
  pow_n_eq_zero : N ^ n = 0
  surjective_topMul : Function.Surjective (topMulMap e N hn)
  injective_topStep : Function.Injective (topStepMap e N hn)
  ker_topMul_inf_ker_midStep :
    LinearMap.ker (topMulMap e N hn) ⊓ LinearMap.ker (midStepMap e N hn) = ⊥

/-- The canonical subquotient `ker (topMulMap e N hn) ⧸ (range (topStepMap e N hn)).submoduleOf _`
computing both `TopLayer N (n - 2)` and `BottomLayer N (n - 2)`. -/
abbrev SubTwoQuot (e : W ≃ₗ[R] ⨁ k : Fin (n + 1), F k) (N : Module.End R W) (hn : 2 ≤ n) :
    Type _ :=
  ↥(LinearMap.ker (topMulMap e N hn)) ⧸
    (LinearMap.range (topStepMap e N hn)).submoduleOf (LinearMap.ker (topMulMap e N hn))

section RegularAPI

variable {e : W ≃ₗ[R] ⨁ k : Fin (n + 1), F k} {N : Module.End R W} {hn : 2 ≤ n}

theorem IsTopLayerRegular.topMul_comp_topStep (hreg : IsTopLayerRegular e N hn) :
    topMulMap e N hn ∘ₗ topStepMap e N hn = 0 :=
  (hreg.strictlyLowers.pow_n_eq_zero_iff e N hn).mp hreg.pow_n_eq_zero

theorem IsTopLayerRegular.range_topStep_le_ker_topMul (hreg : IsTopLayerRegular e N hn) :
    LinearMap.range (topStepMap e N hn) ≤ LinearMap.ker (topMulMap e N hn) := by
  rintro _ ⟨w, rfl⟩
  simpa [LinearMap.mem_ker, LinearMap.comp_apply] using
    LinearMap.congr_fun hreg.topMul_comp_topStep w

theorem IsTopLayerRegular.injective_botStep (hreg : IsTopLayerRegular e N hn) :
    Function.Injective (botStepMap e N hn) := by
  refine (injective_iff_map_eq_zero _).mpr fun w hw => hreg.injective_topStep ?_
  rw [map_zero]
  have hmem : topStepMap e N hn w ∈
      LinearMap.ker (topMulMap e N hn) ⊓ LinearMap.ker (midStepMap e N hn) :=
    ⟨hreg.range_topStep_le_ker_topMul ⟨w, rfl⟩, by
      simpa [hreg.strictlyLowers.botStepMap_eq_midStepMap_comp_topStepMap e N hn] using hw⟩
  rwa [hreg.ker_topMul_inf_ker_midStep, Submodule.mem_bot] at hmem

theorem IsTopLayerRegular.ofInjectiveBot (hN : StrictlyLowersGrade e N) (hpow : N ^ n = 0)
    (hsurj : Function.Surjective (topMulMap e N hn))
    (hbot : Function.Injective (botStepMap e N hn))
    (hker : LinearMap.ker (topMulMap e N hn) ⊓ LinearMap.ker (midStepMap e N hn) = ⊥) :
    IsTopLayerRegular e N hn :=
  ⟨hN, hpow, hsurj, Function.Injective.of_comp (f := midStepMap e N hn) (by
    simpa [← LinearMap.coe_comp, ← hN.botStepMap_eq_midStepMap_comp_topStepMap e N hn] using hbot),
    hker⟩

theorem IsTopLayerRegular.ofCompZero (hN : StrictlyLowersGrade e N)
    (hcomp : topMulMap e N hn ∘ₗ topStepMap e N hn = 0)
    (hsurj : Function.Surjective (topMulMap e N hn))
    (htop : Function.Injective (topStepMap e N hn))
    (hker : LinearMap.ker (topMulMap e N hn) ⊓ LinearMap.ker (midStepMap e N hn) = ⊥) :
    IsTopLayerRegular e N hn :=
  ⟨hN, (hN.pow_n_eq_zero_iff e N hn).mpr hcomp, hsurj, htop, hker⟩

theorem isTopLayerRegular_iff_of_step_eq {N₁ N₂ : Module.End R W}
    (h₁ : StrictlyLowersGrade e N₁) (h₂ : StrictlyLowersGrade e N₂)
    (hstep : AgreesOnStepOne e N₁ N₂) :
    IsTopLayerRegular e N₁ hn ↔ IsTopLayerRegular e N₂ hn := by
  have hmul : topMulMap e N₁ hn = topMulMap e N₂ hn :=
    proj_pow_incl_eq_of_step_eq e h₁ h₂ hstep (n - 1) (k := ⟨n - 1, by omega⟩) (j := 0)
      (by dsimp; omega)
  have htop : topStepMap e N₁ hn = topStepMap e N₂ hn :=
    hstep (Fin.last n) ⟨n - 1, by omega⟩ (by dsimp; omega)
  have hmid : midStepMap e N₁ hn = midStepMap e N₂ hn :=
    proj_pow_incl_eq_of_step_eq e h₁ h₂ hstep (n - 2) (k := ⟨n - 1, by omega⟩)
      (j := ⟨1, by omega⟩) (by dsimp; omega)
  have hpow := pow_n_eq_of_step_eq e h₁ h₂ hstep
  exact ⟨fun h => ⟨h₂, hpow ▸ h.pow_n_eq_zero, hmul ▸ h.surjective_topMul,
      htop ▸ h.injective_topStep, hmul ▸ hmid ▸ h.ker_topMul_inf_ker_midStep⟩,
    fun h => ⟨h₁, hpow.symm ▸ h.pow_n_eq_zero, hmul.symm ▸ h.surjective_topMul,
      htop.symm ▸ h.injective_topStep, hmul.symm ▸ hmid.symm ▸ h.ker_topMul_inf_ker_midStep⟩⟩

theorem IsTopLayerRegular.of_step_eq_conj {M : Module.End R (⨁ k : Fin (n + 1), F k)}
    (hN : StrictlyLowersGrade e N)
    (hstep : AgreesOnStepOne e N (e.symm.toLinearMap ∘ₗ M ∘ₗ e.toLinearMap))
    (hM : IsTopLayerRegular (LinearEquiv.refl R _) M hn) : IsTopLayerRegular e N hn := by
  have hmul : topMulMap e N hn = topMulMap (LinearEquiv.refl R _) M hn :=
    proj_pow_incl_eq_of_step_eq_conj e hN hM.strictlyLowers hstep (by dsimp; omega)
  have htop : topStepMap e N hn = topStepMap (LinearEquiv.refl R _) M hn := by
    simpa [topStepMap] using proj_pow_incl_eq_of_step_eq_conj e hN hM.strictlyLowers hstep (r := 1)
      (k := Fin.last n) (j := ⟨n - 1, by omega⟩) (by dsimp; omega)
  have hmid : midStepMap e N hn = midStepMap (LinearEquiv.refl R _) M hn :=
    proj_pow_incl_eq_of_step_eq_conj e hN hM.strictlyLowers hstep (by dsimp; omega)
  exact .ofCompZero hN (hmul ▸ htop ▸ hM.topMul_comp_topStep) (hmul ▸ hM.surjective_topMul)
    (htop ▸ hM.injective_topStep) (hmul ▸ hmid ▸ hM.ker_topMul_inf_ker_midStep)

section WithReg

variable (hreg : IsTopLayerRegular e N hn)
include hreg

theorem mem_ker_pow_sub_one_iff (x : W) :
    x ∈ LinearMap.ker (N ^ (n - 1)) ↔
      proj e (Fin.last n) x = 0 ∧
        proj e ⟨n - 1, Nat.lt_succ_of_le (Nat.sub_le n 1)⟩ x ∈
          LinearMap.ker (topMulMap e N hn) := by
  rw [LinearMap.mem_ker, hreg.strictlyLowers.pow_sub_one_apply e N hn]
  refine ⟨fun h => ?_, fun ⟨hl, hm⟩ => by simp [hl, LinearMap.mem_ker.mp hm]⟩
  have h1 := congrArg (proj e ⟨1, by omega⟩) h
  rw [map_add, proj_incl_ne e (Fin.ne_of_val_ne (by dsimp; omega)), zero_add, map_zero] at h1
  have hlast : proj e (Fin.last n) x = 0 := hreg.injective_botStep (by simpa [botStepMap] using h1)
  exact ⟨hlast, by simpa [hlast, LinearMap.mem_ker] using congrArg (proj e 0) h⟩

theorem ker_pow_sub_one_eq :
    LinearMap.ker (N ^ (n - 1)) =
      lowerFilt e ⟨n - 1, by omega⟩ (LinearMap.ker (topMulMap e N hn)) :=
  SetLike.ext fun x => (mem_ker_pow_sub_one_iff hreg x).trans
    (mem_lowerFilt_sub_one_iff e (by omega) _ x).symm

/-- Canonical equivalence `range (N ^ (n - 1)) ≃ₗ[R] F 0 × F (Fin.last n)`. -/
noncomputable def rangePowSubOneEquiv :
    ↥(LinearMap.range (N ^ (n - 1))) ≃ₗ[R] F 0 × F (Fin.last n) :=
  (LinearEquiv.ofBijective
    (((incl e 0).coprod ((N ^ (n - 1)) ∘ₗ incl e (Fin.last n))).codRestrict
      (LinearMap.range (N ^ (n - 1))) fun ⟨a, b⟩ => by
        obtain ⟨v, hv⟩ := hreg.surjective_topMul a
        exact ⟨incl e ⟨n - 1, by omega⟩ v + incl e (Fin.last n) b, by
          simp [map_add, hreg.strictlyLowers.pow_sub_one_incl_sub_one e N hn, hv]⟩)
    ⟨(injective_iff_map_eq_zero _).mpr fun ⟨a, b⟩ h => by
        have hv : incl e 0 a + (N ^ (n - 1)) (incl e (Fin.last n) b) = 0 := Subtype.ext_iff.mp h
        have h1 := congrArg (proj e ⟨1, by omega⟩) hv
        rw [map_add, proj_incl_ne e (Fin.ne_of_val_ne (by dsimp; omega)), zero_add, map_zero] at h1
        have hb : b = 0 := hreg.injective_botStep (by simpa [botStepMap] using h1)
        exact Prod.ext (by simpa [hb] using congrArg (proj e 0) hv) hb,
     fun ⟨_, x, hx⟩ => ⟨(topMulMap e N hn (proj e ⟨n - 1, by omega⟩ x), proj e (Fin.last n) x),
        Subtype.ext (by
          simpa [← hx] using (hreg.strictlyLowers.pow_sub_one_apply e N hn x).symm)⟩⟩).symm

@[simp] theorem rangePowSubOneEquiv_symm_apply (p : F 0 × F (Fin.last n)) :
    ((rangePowSubOneEquiv hreg).symm p : W) =
      incl e 0 p.1 + (N ^ (n - 1)) (incl e (Fin.last n) p.2) := rfl

/-- Canonical identification `BottomLayer N (n - 1) ≃ₗ[R] F 0 × F (Fin.last n)`. -/
noncomputable def bottomLayerSubOneEquiv : BottomLayer N (n - 1) ≃ₗ[R] F 0 × F (Fin.last n) :=
  (BottomLayer.equivRangeOfPowEqZero N (k := n - 1)
    (by rw [Nat.sub_add_cancel (by omega)]; exact hreg.pow_n_eq_zero)).trans
    (rangePowSubOneEquiv hreg)

theorem mem_ker_sup_range_inf_ker_iff (x : W) :
    x ∈ LinearMap.ker (N ^ (n - 2)) ⊔ (LinearMap.range N ⊓ LinearMap.ker (N ^ (n - 2 + 1))) ↔
      proj e (Fin.last n) x = 0 ∧
        proj e ⟨n - 1, Nat.lt_succ_of_le (Nat.sub_le n 1)⟩ x ∈
          LinearMap.range (topStepMap e N hn) := by
  have hsub : n - 2 + 1 = n - 1 := by omega
  have hNker : ∀ z, N z ∈ LinearMap.range N ⊓ LinearMap.ker (N ^ (n - 2 + 1)) := fun z =>
    ⟨⟨z, rfl⟩, by rw [SetLike.mem_coe, LinearMap.mem_ker, hsub, ← Module.End.mul_apply, ← pow_succ,
      Nat.sub_add_cancel (by omega), hreg.pow_n_eq_zero, LinearMap.zero_apply]⟩
  have hlow : ∀ j : Fin (n + 1), j < ⟨n - 1, by omega⟩ → LinearMap.range (incl e j) ≤
      LinearMap.ker (N ^ (n - 2)) ⊔ (LinearMap.range N ⊓ LinearMap.ker (N ^ (n - 2 + 1))) := by
    rintro j hj _ ⟨v, rfl⟩
    by_cases hlt : j.1 < n - 2
    · exact Submodule.mem_sup_left <| by
        simpa [LinearMap.mem_ker, LinearMap.comp_apply] using
          LinearMap.congr_fun (hreg.strictlyLowers.pow_incl_eq_zero e hlt) v
    · have hj_eq : j.1 = n - 2 := by have : j.1 < n - 1 := hj; omega
      obtain ⟨u, hu⟩ := hreg.surjective_topMul (proj e 0 ((N ^ (n - 2)) (incl e j v)))
      have hker : incl e j v - N (incl e ⟨n - 1, by omega⟩ u) ∈ LinearMap.ker (N ^ (n - 2)) := by
        rw [LinearMap.mem_ker, map_sub, ← Module.End.mul_apply, ← pow_succ, hsub,
          hreg.strictlyLowers.pow_sub_one_incl_sub_one e N hn, hu]
        refine sub_eq_zero.mpr (ext_of_proj e fun i => ?_)
        by_cases hi : i = 0
        · subst hi; simp
        · have hi0 : i.1 ≠ 0 := fun h0 => hi (Fin.ext h0)
          rw [proj_incl_ne e hi]
          simpa [LinearMap.comp_apply] using LinearMap.congr_fun
            (hreg.strictlyLowers.proj_pow_incl_eq_zero e (r := n - 2) (k := j) (j := i)
              (by omega)) v
      simpa [sub_add_cancel] using
        Submodule.add_mem_sup hker (hNker (incl e ⟨n - 1, by omega⟩ u))
  constructor
  · intro hx
    rcases Submodule.mem_sup.mp hx with ⟨y, hy, _, ⟨⟨w, rfl⟩, _⟩, rfl⟩
    have hy1 : y ∈ LinearMap.ker (N ^ (n - 1)) :=
      hsub ▸ (LinearMap.iterateKer N).mono (Nat.le_succ _) hy
    have hylast : proj e (Fin.last n) y = 0 := ((mem_ker_pow_sub_one_iff hreg y).mp hy1).1
    have hNlast : proj e (Fin.last n) (N w) = 0 := by
      rw [← sum_incl_proj e w, map_sum, map_sum]
      exact Finset.sum_eq_zero fun k _ => by
        simpa [LinearMap.comp_apply] using
          LinearMap.congr_fun (hreg.strictlyLowers k (Fin.last n) (Fin.le_last k)) (proj e k w)
    have hNtop : proj e ⟨n - 1, by omega⟩ (N w) = topStepMap e N hn (proj e (Fin.last n) w) :=
      ((strictlyLowersGrade_iff_lowersGradeAtLeast_one e N).mp hreg.strictlyLowers).proj_apply_eq
        e (m := Fin.last n) (by dsimp; omega) w fun k hk => (not_lt_of_ge (Fin.le_last k) hk).elim
    have hymid : midStepMap e N hn (proj e ⟨n - 1, by omega⟩ y) = 0 := by
      rw [midStepMap, ← (hreg.strictlyLowers.lowersGradeAtLeast_pow e (n - 2)).proj_apply_eq e
        (j := ⟨1, by omega⟩) (m := ⟨n - 1, by omega⟩) (by dsimp; omega) y fun k hk =>
          (Fin.ext (by have : n - 1 < k.1 := Fin.lt_def.mp hk; dsimp; omega) : k = Fin.last n) ▸
            hylast,
        LinearMap.mem_ker.mp hy, map_zero]
    have hytop : proj e ⟨n - 1, by omega⟩ y = 0 := by
      have hmem : proj e ⟨n - 1, Nat.lt_succ_of_le (Nat.sub_le n 1)⟩ y ∈
          LinearMap.ker (topMulMap e N hn) ⊓ LinearMap.ker (midStepMap e N hn) :=
        ⟨((mem_ker_pow_sub_one_iff hreg y).mp hy1).2, hymid⟩
      rwa [hreg.ker_topMul_inf_ker_midStep, Submodule.mem_bot] at hmem
    exact ⟨by rw [map_add, hylast, hNlast, add_zero],
      by rw [map_add, hytop, zero_add, hNtop]; exact ⟨_, rfl⟩⟩
  · rintro ⟨hlast, w, hw⟩
    have hdiff : x - N (incl e (Fin.last n) w) ∈
        ⨆ (j : Fin (n + 1)) (_ : j < ⟨n - 1, by omega⟩), LinearMap.range (incl e j) := by
      refine (mem_iSup_range_incl_lt_iff e ⟨n - 1, by omega⟩ _).mpr fun j hj => ?_
      rcases (show j = ⟨n - 1, Nat.lt_succ_of_le (Nat.sub_le n 1)⟩ ∨ j = Fin.last n by
        have hj' : n - 1 ≤ j.1 := Fin.le_def.mp hj
        exact (Nat.eq_or_lt_of_le hj').imp (fun h => Fin.ext h.symm)
          fun h => Fin.ext (by dsimp; omega)) with rfl | rfl
      · rw [map_sub, ← hw]; exact sub_self _
      · rw [map_sub, hlast, zero_sub, neg_eq_zero]
        simpa [LinearMap.comp_apply] using
          LinearMap.congr_fun (hreg.strictlyLowers (Fin.last n) (Fin.last n) le_rfl) w
    simpa [sub_add_cancel] using
      Submodule.add_mem_sup (iSup₂_le hlow hdiff) (hNker (incl e (Fin.last n) w))

theorem ker_sup_range_inf_ker_eq :
    LinearMap.ker (N ^ (n - 2)) ⊔ (LinearMap.range N ⊓ LinearMap.ker (N ^ (n - 2 + 1))) =
      lowerFilt e ⟨n - 1, by omega⟩ (LinearMap.range (topStepMap e N hn)) :=
  SetLike.ext fun x => (mem_ker_sup_range_inf_ker_iff hreg x).trans
    (mem_lowerFilt_sub_one_iff e (by omega) _ x).symm

/-- Computable canonical equivalence `TopLayer N (n - 2) ≃ₗ[R] SubTwoQuot e N hn`. -/
def topLayerSubTwoEquiv : TopLayer N (n - 2) ≃ₗ[R] SubTwoQuot e N hn :=
  have hsub : n - 2 + 1 = n - 1 := by omega
  have hne : Fin.last n ≠ ⟨n - 1, by omega⟩ := Fin.ne_of_val_ne (by dsimp; omega)
  LinearEquiv.ofLinearMap
    (Submodule.subquotientMap (proj e ⟨n - 1, by omega⟩)
      (fun x hx => ((mem_ker_pow_sub_one_iff hreg x).mp (hsub ▸ hx)).2)
      (fun x hx => ((mem_ker_sup_range_inf_ker_iff hreg x).mp hx.2).2))
    (Submodule.subquotientMap (incl e ⟨n - 1, by omega⟩)
      (fun v hv => by
        rw [Submodule.mem_comap, hsub]
        exact (mem_ker_pow_sub_one_iff hreg _).mpr ⟨proj_incl_ne e hne v, by simpa using hv⟩)
      (fun v hv => (mem_ker_sup_range_inf_ker_iff hreg _).mpr
        ⟨proj_incl_ne e hne v, by simpa using hv.2⟩))
    (LinearMap.ext fun z => Submodule.Quotient.induction_on _ z fun ⟨v, _⟩ =>
      congrArg Submodule.Quotient.mk (Subtype.ext (proj_incl_same e _ v)))
    (LinearMap.ext fun z => Submodule.Quotient.induction_on _ z fun ⟨x, hx⟩ => by
      simp only [LinearMap.comp_apply, LinearMap.id_apply, Submodule.subquotientMap_mk]
      rw [Submodule.Quotient.eq]
      exact (mem_ker_sup_range_inf_ker_iff hreg _).mpr
        ⟨by simp only [Submodule.coe_subtype, map_sub, proj_incl_ne e hne,
            ((mem_ker_pow_sub_one_iff hreg x).mp (hsub ▸ hx)).1, sub_self],
         by simp only [Submodule.coe_subtype, map_sub, proj_incl_same, sub_self]; exact zero_mem _⟩)

@[simp] theorem topLayerSubTwoEquiv_mk {x : W} (hx : x ∈ LinearMap.ker (N ^ (n - 2 + 1))) :
    topLayerSubTwoEquiv hreg (Submodule.Quotient.mk ⟨x, hx⟩) =
      Submodule.Quotient.mk ⟨proj e ⟨n - 1, by omega⟩ x,
        ((mem_ker_pow_sub_one_iff hreg x).mp ((show n - 2 + 1 = n - 1 by omega) ▸ hx)).2⟩ := rfl

/-- Canonical identification `BottomLayer N (n - 2) ≃ₗ[R] SubTwoQuot e N hn`. -/
noncomputable def bottomLayerSubTwoEquiv : BottomLayer N (n - 2) ≃ₗ[R] SubTwoQuot e N hn :=
  (BottomLayer.shiftEquiv N (n - 2)).symm.trans (topLayerSubTwoEquiv hreg)

end WithReg
end RegularAPI
end TopTwoLayers

section SemilinearNaturality

variable {R R' W W' : Type*} {n : ℕ}
  {F : Fin (n + 1) → Type*} {F' : Fin (n + 1) → Type*}
  [Ring R] [Ring R'] [AddCommGroup W] [AddCommGroup W'] [Module R W] [Module R' W']
  [∀ k, AddCommGroup (F k)] [∀ k, Module R (F k)]
  [∀ k, AddCommGroup (F' k)] [∀ k, Module R' (F' k)]
  {σ : R →+* R'} {e : W ≃ₗ[R] ⨁ k : Fin (n + 1), F k} {e' : W' ≃ₗ[R'] ⨁ k : Fin (n + 1), F' k}
  {N : Module.End R W} {N' : Module.End R' W'}
  {T : W →ₛₗ[σ] W'} {Tf : ∀ k : Fin (n + 1), F k →ₛₗ[σ] F' k}
  (hgrade : ∀ k, proj e' k ∘ₛₗ T = Tf k ∘ₛₗ proj e k)

include hgrade in
theorem comp_incl_of_proj_comp (k : Fin (n + 1)) : T ∘ₛₗ incl e k = incl e' k ∘ₛₗ Tf k := by
  refine LinearMap.ext fun v => ext_of_proj e' fun j => ?_
  have hj := LinearMap.congr_fun (hgrade j) (incl e k v)
  simp only [LinearMap.comp_apply] at hj ⊢
  by_cases hjk : j = k
  · subst hjk; rw [hj, proj_incl_same, proj_incl_same]
  · rw [hj, proj_incl_ne _ hjk, proj_incl_ne _ hjk, map_zero]

section Intertwining

variable (hT : T ∘ₛₗ N = N' ∘ₛₗ T)
include hT hgrade

theorem semilinear_proj_pow_incl (r : ℕ) (k j : Fin (n + 1)) :
    Tf j ∘ₛₗ (proj e j ∘ₗ (N ^ r) ∘ₗ incl e k) =
      (proj e' j ∘ₗ (N' ^ r) ∘ₗ incl e' k) ∘ₛₗ Tf k := by
  refine LinearMap.ext fun v => ?_
  have h1 := LinearMap.congr_fun (hgrade j) ((N ^ r) (incl e k v))
  have h2 := LinearMap.congr_fun (Module.End.comp_pow_eq_pow_comp hT r) (incl e k v)
  have h3 := LinearMap.congr_fun (comp_incl_of_proj_comp hgrade k) v
  simp only [LinearMap.comp_apply] at h1 h2 h3 ⊢; rw [← h1, h2, h3]

theorem mapsTo_ker_topMul (hn : 2 ≤ n) :
    LinearMap.ker (topMulMap e N hn) ≤
      (LinearMap.ker (topMulMap e' N' hn)).comap (Tf ⟨n - 1, by omega⟩) := fun v hv => by
  have h := LinearMap.congr_fun (semilinear_proj_pow_incl hgrade hT (n - 1) ⟨n - 1, by omega⟩ 0) v
  simp only [LinearMap.comp_apply, LinearMap.mem_ker] at h hv ⊢
  change (proj e' 0) ((N' ^ (n - 1)) ((incl e' ⟨n - 1, by omega⟩) (Tf ⟨n - 1, by omega⟩ v))) = 0
  rw [← h]; simpa [topMulMap] using congrArg (Tf 0) hv

theorem mapsTo_range_topStep (hn : 2 ≤ n) :
    LinearMap.range (topStepMap e N hn) ≤
      (LinearMap.range (topStepMap e' N' hn)).comap (Tf ⟨n - 1, by omega⟩) := by
  rintro _ ⟨w, rfl⟩
  have h := LinearMap.congr_fun
    (semilinear_proj_pow_incl hgrade hT 1 (Fin.last n) ⟨n - 1, by omega⟩) w
  simp only [pow_one, LinearMap.comp_apply] at h; exact ⟨Tf (Fin.last n) w, h.symm⟩

section RegularNaturality

variable {hn : 2 ≤ n} (hreg : IsTopLayerRegular e N hn) (hreg' : IsTopLayerRegular e' N' hn)
include hreg hreg'

theorem bottomLayerSubOneEquiv_natural (x : BottomLayer N (n - 1)) :
    bottomLayerSubOneEquiv hreg' (BottomLayer.map hT (n - 1) x) =
      Prod.map (Tf 0) (Tf (Fin.last n)) (bottomLayerSubOneEquiv hreg x) := by
  set p := bottomLayerSubOneEquiv hreg x
  apply (bottomLayerSubOneEquiv hreg').symm.injective
  rw [LinearEquiv.symm_apply_apply, show x = (bottomLayerSubOneEquiv hreg).symm p from
    (LinearEquiv.symm_apply_apply _ _).symm]
  refine congrArg Submodule.Quotient.mk (Subtype.ext ?_)
  change T (incl e 0 p.1 + (N ^ (n - 1)) (incl e (Fin.last n) p.2)) =
    incl e' 0 (Tf 0 p.1) + (N' ^ (n - 1)) (incl e' (Fin.last n) (Tf (Fin.last n) p.2))
  have h0 := LinearMap.congr_fun (comp_incl_of_proj_comp hgrade 0) p.1
  have hl := LinearMap.congr_fun (comp_incl_of_proj_comp hgrade (Fin.last n)) p.2
  have hp := LinearMap.congr_fun (Module.End.comp_pow_eq_pow_comp hT (n - 1))
    (incl e (Fin.last n) p.2)
  simp only [LinearMap.comp_apply] at h0 hl hp; rw [map_add, h0, hp, hl]

theorem topLayerSubTwoEquiv_natural {hp hq} (x : TopLayer N (n - 2)) :
    topLayerSubTwoEquiv hreg' (Submodule.subquotientMap T hp hq x) =
      Submodule.subquotientMap (Tf ⟨n - 1, by omega⟩) (mapsTo_ker_topMul hgrade hT hn)
        (fun _ hx => mapsTo_range_topStep hgrade hT hn hx.2) (topLayerSubTwoEquiv hreg x) :=
  Submodule.Quotient.induction_on _ x fun ⟨v, _⟩ =>
    congrArg Submodule.Quotient.mk (Subtype.ext (LinearMap.congr_fun (hgrade _) v))

theorem bottomLayerSubTwoEquiv_natural (x : BottomLayer N (n - 2)) :
    bottomLayerSubTwoEquiv hreg' (BottomLayer.map hT (n - 2) x) =
      Submodule.subquotientMap (Tf ⟨n - 1, by omega⟩) (mapsTo_ker_topMul hgrade hT hn)
        (fun _ hx => mapsTo_range_topStep hgrade hT hn hx.2) (bottomLayerSubTwoEquiv hreg x) := by
  set y := (BottomLayer.shiftEquiv N (n - 2)).symm x
  rw [show x = BottomLayer.shiftEquiv N (n - 2) y from (LinearEquiv.apply_symm_apply _ _).symm]
  refine Submodule.Quotient.induction_on _ y fun ⟨v, hv⟩ => ?_
  have hmap : BottomLayer.map hT (n - 2)
        (BottomLayer.shiftEquiv N (n - 2) (Submodule.Quotient.mk ⟨v, hv⟩)) =
      BottomLayer.shiftEquiv N' (n - 2)
        (Submodule.Quotient.mk ⟨T v, Module.End.mapsTo_ker_pow hT (n - 2 + 1) hv⟩) :=
    congrArg Submodule.Quotient.mk
      (Subtype.ext (LinearMap.congr_fun (Module.End.comp_pow_eq_pow_comp hT (n - 2)) v))
  rw [hmap, bottomLayerSubTwoEquiv, bottomLayerSubTwoEquiv, LinearEquiv.trans_apply,
    LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply,
    topLayerSubTwoEquiv_mk, topLayerSubTwoEquiv_mk, Submodule.subquotientMap_mk]
  exact congrArg Submodule.Quotient.mk (Subtype.ext (LinearMap.congr_fun (hgrade _) v))

end RegularNaturality
end Intertwining
end SemilinearNaturality

section AdditiveInvariants

universe u v w

variable {R : Type u} [Ring R] {W : Type v} [AddCommGroup W] [Module R W]
  {n : ℕ} {F : Fin (n + 1) → Type v} [∀ k, AddCommGroup (F k)] [∀ k, Module R (F k)]
  {e : W ≃ₗ[R] ⨁ k : Fin (n + 1), F k} {N : Module.End R W} {hn : 2 ≤ n}
  (hreg : IsTopLayerRegular e N hn)
include hreg

theorem additiveInvariant_bottomLayer_sub_one {α : Type w} [AddCommMonoid α]
    (μ : Module.AdditiveInvariant.{u, v, w} R α) :
    μ.eval (BottomLayer N (n - 1)) = μ.eval (F 0) + μ.eval (F (Fin.last n)) :=
  (μ.map_equiv (bottomLayerSubOneEquiv hreg)).trans (μ.map_prod (F 0) (F (Fin.last n)))

theorem additiveInvariant_bottomLayer_sub_two_add {α : Type w} [AddCommMonoid α]
    (μ : Module.AdditiveInvariant.{u, v, w} R α) :
    μ.eval (BottomLayer N (n - 2)) + μ.eval (F 0) + μ.eval (F (Fin.last n)) =
      μ.eval (F ⟨n - 1, by omega⟩) := by
  have h1 : μ.eval (F ⟨n - 1, by omega⟩) =
      μ.eval ↥(LinearMap.ker (topMulMap e N hn)) + μ.eval (F 0) := by
    rw [μ.add_quotient (LinearMap.ker (topMulMap e N hn)),
      μ.map_equiv (LinearMap.quotKerEquivOfSurjective _ hreg.surjective_topMul)]
  have h2 : μ.eval ↥(LinearMap.ker (topMulMap e N hn)) =
      μ.eval (F (Fin.last n)) + μ.eval (BottomLayer N (n - 2)) := by
    rw [μ.add_quotient_of_le hreg.range_topStep_le_ker_topMul,
      μ.map_equiv (LinearEquiv.ofInjective _ hreg.injective_topStep).symm,
      μ.map_equiv (bottomLayerSubTwoEquiv hreg).symm]
  rw [h1, h2]; ac_rfl

theorem length_bottomLayer_sub_one : Module.length R (BottomLayer N (n - 1)) =
    Module.length R (F 0) + Module.length R (F (Fin.last n)) :=
  additiveInvariant_bottomLayer_sub_one hreg (Module.AdditiveInvariant.length R)

theorem length_bottomLayer_sub_two_add :
    Module.length R (BottomLayer N (n - 2)) + Module.length R (F 0) +
        Module.length R (F (Fin.last n)) = Module.length R (F ⟨n - 1, by omega⟩) :=
  additiveInvariant_bottomLayer_sub_two_add hreg (Module.AdditiveInvariant.length R)

section RankAndFinrank

variable [HasRankNullity.{v, u} R]

theorem rank_bottomLayer_sub_one : Module.rank R (BottomLayer N (n - 1)) =
    Module.rank R (F 0) + Module.rank R (F (Fin.last n)) :=
  additiveInvariant_bottomLayer_sub_one hreg (Module.AdditiveInvariant.rank R)

theorem rank_bottomLayer_sub_two_add :
    Module.rank R (BottomLayer N (n - 2)) + Module.rank R (F 0) +
        Module.rank R (F (Fin.last n)) = Module.rank R (F ⟨n - 1, by omega⟩) :=
  additiveInvariant_bottomLayer_sub_two_add hreg (Module.AdditiveInvariant.rank R)

theorem finrank_bottomLayer_sub_one (h0 : Module.rank R (F 0) < Cardinal.aleph0)
    (hlast : Module.rank R (F (Fin.last n)) < Cardinal.aleph0) :
    Module.finrank R (BottomLayer N (n - 1)) =
      Module.finrank R (F 0) + Module.finrank R (F (Fin.last n)) := by
  have h := congrArg Cardinal.toNat (rank_bottomLayer_sub_one hreg)
  rwa [Cardinal.toNat_add h0 hlast] at h

theorem finrank_bottomLayer_sub_two_add
    (hfin : Module.rank R (F ⟨n - 1, by omega⟩) < Cardinal.aleph0) :
    Module.finrank R (BottomLayer N (n - 2)) + Module.finrank R (F 0) +
        Module.finrank R (F (Fin.last n)) = Module.finrank R (F ⟨n - 1, by omega⟩) := by
  have hrank := rank_bottomLayer_sub_two_add hreg
  have hlt : _ < Cardinal.aleph0 := hrank.symm ▸ hfin
  have h12 : _ < Cardinal.aleph0 := lt_of_le_of_lt le_self_add hlt
  have h := congrArg Cardinal.toNat hrank
  rwa [Cardinal.toNat_add h12 (lt_of_le_of_lt le_add_self hlt),
    Cardinal.toNat_add (lt_of_le_of_lt le_self_add h12) (lt_of_le_of_lt le_add_self h12)] at h

end RankAndFinrank
end AdditiveInvariants

end Module.End.GradedLowering
