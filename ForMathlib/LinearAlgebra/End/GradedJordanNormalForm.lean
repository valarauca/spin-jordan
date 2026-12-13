/-
Copyright (c) 2026 Spin-Jordan Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ForMathlib.LinearAlgebra.End.CyclicSplit
import ForMathlib.LinearAlgebra.End.GradedCentered
import Mathlib.LinearAlgebra.DirectSum.TensorProduct

/-!
# Graded Jordan Normal Form, Binary Tensor Sum-Grading, and Centeredness Transport

1. Internal-grading inverse (`DirectSum.IsInternal.map_symm_le_of_map_le`), bundled
   `Module.End.IsGradedShift`, binary `TensorProduct.sumGrade`, and `[CommSemiring R]`
   nilpotency closure (`IsNilpotent.lieTensor`).
2. Arbitrary-monoid `JordanBlock.shiftedGrade`, ring-level `CyclicSummand.graded_split`, bundled
   `JordanBlock.GradedDecomposition`, and unconditional (`hδ`-free) graded Jordan normal form
   `JordanBlock.exists_graded_jordanDecomposition` over `[DivisionRing K]` and
   `[AddCommMonoid ι] [IsCancelAdd ι] [DecidableEq ι]`.
3. Graded centeredness transport (`isCenteredBottomLayer_iff_of_gradedEquiv`) and arbitrary-product
   splitting (`isCenteredBottomLayer_piMap_iff`).
-/

open LinearMap Module.End
open scoped DirectSum TensorProduct

/-! ### Section 1: Internal Grading Inverse, `IsGradedShift`, and `TensorProduct.sumGrade` -/

section GradedTensor

/-- A grade-preserving linear equivalence between internally graded modules preserves grades in the
inverse direction as well. -/
theorem DirectSum.IsInternal.map_symm_le_of_map_le {R M M' ι : Type*} [Semiring R]
    [AddCommMonoid M] [Module R M] [AddCommMonoid M'] [Module R M'] [DecidableEq ι]
    {G : ι → Submodule R M} {G' : ι → Submodule R M'}
    (hG : DirectSum.IsInternal G) (hG' : DirectSum.IsInternal G')
    (e : M ≃ₗ[R] M') (he : ∀ μ, (G μ).map e.toLinearMap ≤ G' μ) (μ : ι) :
    (G' μ).map e.symm.toLinearMap ≤ G μ := by
  rintro _ ⟨x', hx', rfl⟩
  let eG := LinearEquiv.ofBijective (DirectSum.coeLinearMap G) hG
  let z := eG.symm (e.symm x')
  have hz : DirectSum.coeAddMonoidHom G z = e.symm x' := eG.apply_symm_apply (e.symm x')
  let f : ∀ d : ι, ↥(G d) →+ ↥(G' d) :=
    fun d => (e.toLinearMap.restrict (q := G' d) fun u hu => he d ⟨u, hu, rfl⟩).toAddMonoidHom
  have hmap : ∀ u : ⨁ d : ι, ↥(G d),
      DirectSum.coeAddMonoidHom G' (DirectSum.map f u) = e (DirectSum.coeAddMonoidHom G u) :=
    fun u => DirectSum.induction_on u (by simp) (fun d a => by simp [f])
      (fun _ _ h₁ h₂ => by simp [map_add, h₁, h₂])
  have hw : DirectSum.map f z = DirectSum.of (fun d => ↥(G' d)) μ ⟨x', hx'⟩ :=
    hG'.1 ((hmap z).trans (by rw [hz, e.apply_symm_apply, DirectSum.coeAddMonoidHom_of]))
  have hsup : z = DirectSum.of (fun d => ↥(G d)) μ (z μ) := by
    ext d
    rcases eq_or_ne d μ with rfl | hd
    · simp [DirectSum.of_eq_same]
    · have hwd := congrArg (fun u : ⨁ i, ↥(G' i) => (u d : M')) hw
      have hz0 : z d = 0 :=
        Subtype.ext (e.injective (by simpa [f, DirectSum.of_eq_of_ne _ _ _ hd] using hwd))
      simp [DirectSum.of_eq_of_ne _ _ _ hd, hz0]
  change e.symm x' ∈ G μ
  rw [← hz, hsup, DirectSum.coeAddMonoidHom_of]
  exact (z μ).2

/-- Bundled witness that `G` is an internal `ι`-grading on `M` and `D` shifts `G` by `δ`. -/
structure Module.End.IsGradedShift {R M ι : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    [AddCommMonoid ι] [DecidableEq ι] (G : ι → Submodule R M) (D : Module.End R M) (δ : ι) :
    Prop where
  isInternal : DirectSum.IsInternal G
  map_le : ∀ μ, (G μ).map D ≤ G (μ + δ)

theorem Module.End.IsGradedShift.map_pow_le {R M ι : Type*} [Semiring R] [AddCommMonoid M]
    [Module R M] [AddCommMonoid ι] [DecidableEq ι] {G : ι → Submodule R M}
    {D : Module.End R M} {δ : ι} (h : IsGradedShift G D δ) (r : ℕ) (μ : ι) :
    (G μ).map (D ^ r) ≤ G (μ + r • δ) := by
  have hiter : (· + δ)^[r] μ = μ + r • δ := Nat.rec (by simp)
    (fun m hm => by
      rw [Function.iterate_succ_apply', hm, add_assoc, ← succ_nsmul]) r
  simpa [hiter] using Module.End.map_pow_grade_le (σ := (· + δ)) h.map_le r μ

section BinarySumGrade

variable {R M₁ M₂ ι : Type*} [CommSemiring R]
  [AddCommMonoid M₁] [Module R M₁] [AddCommMonoid M₂] [Module R M₂] [AddCommMonoid ι]

/-- Binary sum-of-degrees grading on `M₁ ⊗[R] M₂`. -/
def TensorProduct.sumGrade (G₁ : ι → Submodule R M₁) (G₂ : ι → Submodule R M₂) (d : ι) :
    Submodule R (M₁ ⊗[R] M₂) :=
  ⨆ (p : ι × ι) (_ : p.1 + p.2 = d),
    LinearMap.range (TensorProduct.map (G₁ p.1).subtype (G₂ p.2).subtype)

theorem TensorProduct.tmul_mem_sumGrade (G₁ : ι → Submodule R M₁) (G₂ : ι → Submodule R M₂)
    {d₁ d₂ : ι} {x₁ : M₁} {x₂ : M₂} (h₁ : x₁ ∈ G₁ d₁) (h₂ : x₂ ∈ G₂ d₂) :
    x₁ ⊗ₜ[R] x₂ ∈ TensorProduct.sumGrade G₁ G₂ (d₁ + d₂) :=
  Submodule.mem_iSup_of_mem (d₁, d₂) <| Submodule.mem_iSup_of_mem rfl
    ⟨⟨x₁, h₁⟩ ⊗ₜ[R] ⟨x₂, h₂⟩, rfl⟩

theorem TensorProduct.map_sumGrade_le_iff {Q : Type*} [AddCommMonoid Q] [Module R Q]
    (G₁ : ι → Submodule R M₁) (G₂ : ι → Submodule R M₂) (d : ι)
    (f : (M₁ ⊗[R] M₂) →ₗ[R] Q) (S : Submodule R Q) :
    (TensorProduct.sumGrade G₁ G₂ d).map f ≤ S ↔
      ∀ d₁ d₂, d₁ + d₂ = d → ∀ x₁ ∈ G₁ d₁, ∀ x₂ ∈ G₂ d₂, f (x₁ ⊗ₜ[R] x₂) ∈ S := by
  refine ⟨fun h d₁ d₂ hd x₁ h₁ x₂ h₂ =>
    h ⟨_, hd ▸ TensorProduct.tmul_mem_sumGrade G₁ G₂ h₁ h₂, rfl⟩, fun h => ?_⟩
  simp only [TensorProduct.sumGrade, Submodule.map_iSup]
  refine iSup₂_le fun p hp => ?_
  rintro _ ⟨_, ⟨z, rfl⟩, rfl⟩
  refine TensorProduct.inductionOn z
    (fun x₁ x₂ => h p.1 p.2 hp x₁.1 x₁.2 x₂.1 x₂.2)
    (fun _ _ ha hb => by simpa [map_add] using add_mem ha hb)

theorem TensorProduct.isInternal_sumGrade [DecidableEq ι]
    {G₁ : ι → Submodule R M₁} {G₂ : ι → Submodule R M₂}
    (hG₁ : DirectSum.IsInternal G₁) (hG₂ : DirectSum.IsInternal G₂) :
    DirectSum.IsInternal (TensorProduct.sumGrade G₁ G₂) := by
  let D := TensorProduct.directSum R R (fun i => ↥(G₁ i)) (fun j => ↥(G₂ j))
  let E : (⨁ p : ι × ι, ↥(G₁ p.1) ⊗[R] ↥(G₂ p.2)) ≃ₗ[R] (M₁ ⊗[R] M₂) :=
    D.symm.trans (TensorProduct.congr (LinearEquiv.ofBijective (DirectSum.coeLinearMap G₁) hG₁)
      (LinearEquiv.ofBijective (DirectSum.coeLinearMap G₂) hG₂))
  let φ : ∀ p : ι × ι, (↥(G₁ p.1) ⊗[R] ↥(G₂ p.2)) →ₗ[R] (M₁ ⊗[R] M₂) :=
    fun p => TensorProduct.map (G₁ p.1).subtype (G₂ p.2).subtype
  have hEφ : ∀ p z, E (DirectSum.lof R (ι × ι) _ p z) = φ p z := fun ⟨i, j⟩ z =>
    TensorProduct.inductionOn z (fun x₁ x₂ => by
      simp only [E, D, φ, LinearEquiv.trans_apply, TensorProduct.directSum_symm_lof_tmul,
        TensorProduct.congr_tmul, TensorProduct.map_tmul]
      exact congrArg₂ (· ⊗ₜ[R] ·) (DirectSum.coeLinearMap_of G₁ i x₁)
        (DirectSum.coeLinearMap_of G₂ j x₂))
      (fun _ _ ha hb => by simp [map_add, ha, hb])
  have hφ_inj : ∀ p, Function.Injective (φ p) := fun p z₁ z₂ h =>
    DirectSum.of_injective (β := fun q : ι × ι => ↥(G₁ q.1) ⊗[R] ↥(G₂ q.2)) p
      (E.injective (by rw [← DirectSum.lof_eq_of R, ← DirectSum.lof_eq_of R, hEφ, hEφ, h]))
  exact (TauCeti.DirectSum.isInternal_of_lof
    (fun p => LinearEquiv.ofInjective (φ p) (hφ_inj p)) E hEφ).iSup_fiber fun p => p.1 + p.2

theorem TensorProduct.map_lieTensor_sumGrade_le {G₁ : ι → Submodule R M₁} {G₂ : ι → Submodule R M₂}
    {N₁ : Module.End R M₁} {N₂ : Module.End R M₂} {δ : ι}
    (hN₁ : ∀ d, (G₁ d).map N₁ ≤ G₁ (d + δ)) (hN₂ : ∀ d, (G₂ d).map N₂ ≤ G₂ (d + δ)) (d : ι) :
    (TensorProduct.sumGrade G₁ G₂ d).map (lieTensor N₁ N₂) ≤
      TensorProduct.sumGrade G₁ G₂ (d + δ) :=
  (TensorProduct.map_sumGrade_le_iff G₁ G₂ d _ _).mpr fun d₁ d₂ hd x₁ h₁ x₂ h₂ => by
    rw [lieTensor, LinearMap.add_apply, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul]
    refine add_mem ?_ ?_
    · rw [← hd, add_right_comm]
      exact TensorProduct.tmul_mem_sumGrade G₁ G₂ (hN₁ d₁ ⟨x₁, h₁, rfl⟩) h₂
    · rw [← hd, add_assoc]
      exact TensorProduct.tmul_mem_sumGrade G₁ G₂ h₁ (hN₂ d₂ ⟨x₂, h₂, rfl⟩)

theorem Module.End.IsGradedShift.lieTensor [DecidableEq ι]
    {G₁ : ι → Submodule R M₁} {G₂ : ι → Submodule R M₂}
    {D₁ : Module.End R M₁} {D₂ : Module.End R M₂} {δ : ι}
    (h₁ : IsGradedShift G₁ D₁ δ) (h₂ : IsGradedShift G₂ D₂ δ) :
    IsGradedShift (TensorProduct.sumGrade G₁ G₂) (lieTensor D₁ D₂) δ :=
  ⟨TensorProduct.isInternal_sumGrade h₁.isInternal h₂.isInternal,
    TensorProduct.map_lieTensor_sumGrade_le h₁.map_le h₂.map_le⟩

theorem IsNilpotent.lieTensor {D₁ : Module.End R M₁} {D₂ : Module.End R M₂}
    (h₁ : IsNilpotent D₁) (h₂ : IsNilpotent D₂) : IsNilpotent (lieTensor D₁ D₂) := by
  obtain ⟨m, hm⟩ := h₁
  obtain ⟨n, hn⟩ := h₂
  have hcomm : Commute (D₁.rTensor M₂) (D₂.lTensor M₁) := TensorProduct.ext' fun _ _ => rfl
  refine hcomm.isNilpotent_add ⟨m, ?_⟩ ⟨n, ?_⟩
  · rw [LinearMap.rTensor, tensorMap_pow, hm]
    exact TensorProduct.ext' fun _ _ => by simp
  · rw [LinearMap.lTensor, tensorMap_pow, hn]
    exact TensorProduct.ext' fun _ _ => by simp

end BinarySumGrade

end GradedTensor

/-! ### Section 2: `JordanBlock.shiftedGrade` and Unconditional (`hδ`-Free) Graded JNF -/

namespace JordanBlock

section ShiftedGrade

/-- Shifted `ι`-grading on `Fin d → R`: coordinate `i` sits in weight `base + i.1 • δ`. -/
def shiftedGrade (R : Type*) [Semiring R] {ι : Type*} [AddCommMonoid ι]
    (d : ℕ) (base δ : ι) (μ : ι) : Submodule R (Fin d → R) where
  carrier := { v | ∀ i : Fin d, base + i.1 • δ ≠ μ → v i = 0 }
  add_mem' ha hb i hi := by simp [ha i hi, hb i hi]
  zero_mem' _ _ := rfl
  smul_mem' _ _ hx i hi := by simp [hx i hi]

theorem isInternal_shiftedGrade (R : Type*) [Semiring R] {ι : Type*} [AddCommMonoid ι]
    [DecidableEq ι] (d : ℕ) (base δ : ι) :
    DirectSum.IsInternal (shiftedGrade R d base δ) := by
  have hcomp : ∀ (z : ⨁ μ : ι, ↥(shiftedGrade R d base δ μ)) (i : Fin d),
      DirectSum.coeAddMonoidHom (shiftedGrade R d base δ) z i = (z (base + i.1 • δ)).1 i :=
    fun z i => DirectSum.induction_on z (by simp) (fun μ x => by
      simp only [DirectSum.coeAddMonoidHom_of]
      by_cases h : base + i.1 • δ = μ
      · subst h
        simp [DirectSum.of_eq_same]
      · simp [DirectSum.of_eq_of_ne _ _ _ h, x.2 i h])
      (fun _ _ h₁ h₂ => by simp [map_add, h₁, h₂])
  refine ⟨fun z₁ z₂ h => ?_, fun v => ?_⟩
  · ext μ i
    by_cases hi : base + i.1 • δ = μ
    · subst hi
      rw [← hcomp z₁ i, ← hcomp z₂ i, h]
    · rw [(z₁ μ).2 i hi, (z₂ μ).2 i hi]
  · refine ⟨∑ i : Fin d, DirectSum.of (fun μ => ↥(shiftedGrade R d base δ μ)) (base + i.1 • δ)
      ⟨Pi.single i (v i), fun j hj => Pi.single_eq_of_ne (fun h => hj (by rw [h])) _⟩, ?_⟩
    simp only [map_sum, DirectSum.coeAddMonoidHom_of]
    ext j
    simp [Finset.sum_apply, Pi.single_apply]

theorem shift_mapsTo_shiftedGrade (R : Type*) [Semiring R] {ι : Type*} [AddCommMonoid ι]
    (d : ℕ) (base δ μ : ι) :
    (shiftedGrade R d base δ μ).map (shift R d) ≤ shiftedGrade R d base δ (μ + δ) := by
  rintro _ ⟨v, hv, rfl⟩ i hi
  rw [shift_apply]
  split_ifs with h0
  · refine hv ⟨i.1 - 1, by omega⟩ fun heq => hi ?_
    calc base + i.1 • δ = base + ((i.1 - 1) + 1) • δ := by rw [Nat.sub_add_cancel h0]
      _ = base + (i.1 - 1) • δ + δ := by rw [add_nsmul, one_nsmul, add_assoc]
      _ = μ + δ := by rw [heq]
  · rfl

theorem isGradedShift_shift (R : Type*) [Semiring R] {ι : Type*} [AddCommMonoid ι] [DecidableEq ι]
    (d : ℕ) (base δ : ι) :
    Module.End.IsGradedShift (shiftedGrade R d base δ) (shift R d) δ :=
  ⟨isInternal_shiftedGrade R d base δ, shift_mapsTo_shiftedGrade R d base δ⟩

theorem isCenteredBottomLayer_shiftedGrade {R ι : Type*} [Ring R] [AddCommMonoid ι]
    {d : ℕ} {base δ c : ι} (h : 1 ≤ d → 2 • base + (d - 1) • δ = c) (k : ℕ) :
    Module.End.IsCenteredBottomLayer (shiftedGrade R d base δ) (shift R d) δ c k := fun μ hμ => by
  rw [eq_bot_iff]
  rintro _ ⟨⟨v, hv⟩, hvG, rfl⟩
  rw [Submodule.mem_bot]
  by_cases hkd : k + 1 = d
  · rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    have hzero : v = 0 := funext fun i => if hi : i.1 < d - 1 then
      (mem_range_shift_pow R v).mp hv.2 i (by omega) else
      hvG i fun heq => hμ <| by
        rw [← heq, show i.1 = d - 1 by omega, smul_add, ← h (by omega), show k = d - 1 by omega,
          two_nsmul, two_nsmul]
        abel
    subst hzero
    exact zero_mem _
  · have := subsingleton_bottomLayer R (d := d) (k := k) (by omega)
    exact Subsingleton.elim _ _

theorem isCenteredBottomLayer_shiftedGrade_iff {R ι : Type*} [Ring R] [Nontrivial R]
    [AddCommMonoid ι] [IsCancelAdd ι] {d : ℕ} (hd : 1 ≤ d) {base δ c : ι} :
    Module.End.IsCenteredBottomLayer (shiftedGrade R d base δ) (shift R d) δ c (d - 1) ↔
      2 • base + (d - 1) • δ = c := by
  refine ⟨fun hc => ?_, fun heq => isCenteredBottomLayer_shiftedGrade (fun _ => heq) (d - 1)⟩
  by_contra hne
  have h2ne : 2 • (base + (d - 1) • δ) ≠ c + (d - 1) • δ := fun h => hne <|
    add_right_cancel (b := (d - 1) • δ) (by rw [add_assoc, ← two_nsmul, ← smul_add]; exact h)
  let i₀ : Fin d := ⟨d - 1, Nat.sub_lt hd Nat.one_pos⟩
  have hv_mem : Pi.single i₀ (1 : R) ∈
      LinearMap.ker (shift R d) ⊓ LinearMap.range (shift R d ^ (d - 1)) :=
    ⟨LinearMap.mem_ker.mpr (by rw [shift_single, dite_eq_right (by dsimp [i₀]; omega)]),
      ⟨Pi.single ⟨0, hd⟩ 1, shift_pow_single_zero R hd i₀ 1⟩⟩
  have hbot : Submodule.Quotient.mk ⟨Pi.single i₀ (1 : R), hv_mem⟩ ∈
      Module.End.bottomLayerGrade (shiftedGrade R d base δ) (shift R d) (d - 1)
        (base + (d - 1) • δ) :=
    ⟨⟨_, hv_mem⟩, fun i hi => Pi.single_eq_of_ne (fun h => hi (by rw [h])) _, rfl⟩
  rw [hc _ h2ne, Submodule.mem_bot, Submodule.Quotient.mk_eq_zero] at hbot
  have hpow : shift R d ^ (d - 1 + 1) = 0 := by
    rw [Nat.sub_add_cancel hd]
    exact shift_pow_self R d
  obtain ⟨u, hu⟩ := hbot.2
  have hv0 : (Pi.single i₀ (1 : R) : Fin d → R) = 0 := by simpa [hpow] using hu.symm
  exact one_ne_zero (α := R) (by simpa using congrFun hv0 i₀)

end ShiftedGrade

/-- Ring-level graded cyclic splitting: if a `CyclicSummand D q` has homogeneous generator in
`G μ₀` and homogeneous dual vanishing outside `G (μ₀ + (q - 1) • δ)`, then `incl` and `retract`
preserve grades and `ker retract` is homogeneous (no `hδ` or field hypothesis). -/
theorem CyclicSummand.graded_split {R M ι : Type*} [Ring R] [AddCommGroup M] [Module R M]
    [AddCommMonoid ι] [IsCancelAdd ι] [DecidableEq ι]
    {G : ι → Submodule R M} {D : Module.End R M} {δ : ι} (hGD : Module.End.IsGradedShift G D δ)
    {q : ℕ} (C : CyclicSummand D q) {μ₀ : ι} (hgen : C.gen ∈ G μ₀)
    (hdual : ∀ ν ≠ μ₀ + (q - 1) • δ, ∀ x ∈ G ν, C.dual x = 0) :
    (∀ μ, (shiftedGrade R q μ₀ δ μ).map C.incl ≤ G μ) ∧
      (∀ μ, (G μ).map C.retract ≤ shiftedGrade R q μ₀ δ μ) ∧
      ⨆ μ, LinearMap.ker C.retract ⊓ G μ = LinearMap.ker C.retract := by
  let SG := shiftedGrade R q μ₀ δ
  have hincl : ∀ μ, (SG μ).map C.incl ≤ G μ := fun μ _ ⟨v, hv, hvx⟩ => by
    rw [← hvx]
    change ∑ j : Fin q, v j • (D ^ j.1) C.gen ∈ G μ
    refine Submodule.sum_mem _ fun j _ => ?_
    by_cases hj : μ₀ + j.1 • δ = μ
    · exact hj ▸ Submodule.smul_mem _ _ (hGD.map_pow_le j.1 μ₀ ⟨C.gen, hgen, rfl⟩)
    · rw [hv j hj, zero_smul]
      exact zero_mem _
  have hto : ∀ μ, (G μ).map (toOfCompPow C.dual C.dual_comp_pow) ≤ SG μ :=
    fun μ _ ⟨x, hx, hxv⟩ j hj => by
      rw [← hxv]
      exact hdual _ (fun heq => hj <| add_right_cancel (b := (q - 1 - j.1) • δ) <| by
        rw [add_assoc, ← add_nsmul, Nat.add_sub_cancel' (Nat.le_sub_one_of_lt j.2), heq.symm])
        _ (hGD.map_pow_le (q - 1 - j.1) μ ⟨x, hx, rfl⟩)
  let uT := C.isUnit_toOfCompPow_comp_incl.unit
  let eT : (Fin q → R) ≃ₗ[R] (Fin q → R) :=
    LinearEquiv.ofLinearMap (uT : Module.End R _)
      ((uT⁻¹ : (Module.End R (Fin q → R))ˣ) : Module.End R _) uT.mul_inv uT.inv_mul
  have hret : ∀ μ, (G μ).map C.retract ≤ SG μ := fun μ => by
    rw [CyclicSummand.retract, Submodule.map_comp]
    exact (Submodule.map_mono (hto μ)).trans <|
      (isInternal_shiftedGrade R q μ₀ δ).map_symm_le_of_map_le
        (isInternal_shiftedGrade R q μ₀ δ) eT (fun ν => by
          change (SG ν).map (toOfCompPow C.dual C.dual_comp_pow ∘ₗ C.incl) ≤ SG ν
          rw [Submodule.map_comp]
          exact (Submodule.map_mono (hincl ν)).trans (hto ν)) μ
  have hker_eq : LinearMap.ker C.retract = LinearMap.ker (C.incl ∘ₗ C.retract) :=
    (LinearMap.ker_comp_of_ker_eq_bot C.retract (LinearMap.ker_eq_bot.mpr
      (Function.LeftInverse.injective (g := C.retract)
        fun v => LinearMap.congr_fun C.retract_comp_incl v))).symm
  refine ⟨hincl, hret, hker_eq ▸ (LinearMap.ker_eq_iSup_inf_of_map_le (C.incl ∘ₗ C.retract)
    hGD.isInternal.submodule_iSup_eq_top hGD.isInternal.submodule_iSupIndep fun μ => by
      rw [Submodule.map_comp]
      exact (Submodule.map_mono (hret μ)).trans (hincl μ)).symm⟩

/-- Bundled witness of a graded Jordan decomposition into shifted Jordan blocks. -/
structure GradedDecomposition {R V ι : Type*} [Semiring R] [AddCommMonoid V] [Module R V]
    [AddCommMonoid ι] (G : ι → Submodule R V) (D : Module.End R V) (δ : ι) (n : ℕ) where
  numBlocks : ℕ
  size : Fin numBlocks → ℕ
  base : Fin numBlocks → ι
  size_bounds : ∀ i, 1 ≤ size i ∧ size i ≤ n
  equiv : V ≃ₗ[R] (∀ i : Fin numBlocks, Fin (size i) → R)
  intertwine : equiv.toLinearMap ∘ₗ D =
    LinearMap.piMap (fun i => shift R (size i)) ∘ₗ equiv.toLinearMap
  map_grade : ∀ μ, (G μ).map equiv.toLinearMap =
    Submodule.pi Set.univ fun i => shiftedGrade R (size i) (base i) δ μ

/-- Unconditional (`hδ`-free) graded Jordan normal form over `[DivisionRing K]` and any
cancellation grading monoid `[AddCommMonoid ι] [IsCancelAdd ι] [DecidableEq ι]`. -/
theorem exists_graded_jordanDecomposition {K V ι : Type*} [DivisionRing K]
    [AddCommGroup V] [Module K V] [Module.Finite K V]
    [AddCommMonoid ι] [IsCancelAdd ι] [DecidableEq ι]
    {G : ι → Submodule K V} {D : Module.End K V} {δ : ι}
    (hGD : Module.End.IsGradedShift G D δ) {n : ℕ} (hD : D ^ n = 0) :
    Nonempty (GradedDecomposition G D δ n) := by
  generalize hN : Module.finrank K V = N
  induction N using Nat.strong_induction_on generalizing V with
  | h N ih =>
    rcases Nat.eq_zero_or_pos N with rfl | hNpos
    · have : Subsingleton V := Module.finrank_zero_iff.mp hN
      exact ⟨⟨0, Fin.elim0, Fin.elim0, fun i => i.elim0, LinearEquiv.ofSubsingleton V _,
        LinearMap.ext fun _ => Subsingleton.elim _ _,
        fun μ => Submodule.ext fun x => by simp [Subsingleton.elim x 0]⟩⟩
    · classical
      have hne0 : (D ^ 0 : Module.End K V) ≠ 0 := fun h0 => by
        have := Module.End.subsingleton_of_pow_zero_eq_zero h0
        have := Module.finrank_zero_of_subsingleton (R := K) (M := V)
        omega
      let S := (Finset.range n).filter fun k => D ^ k ≠ 0
      have hSne : S.Nonempty := ⟨0, Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (Nat.pos_of_ne_zero fun hn0 => hne0 (hn0 ▸ hD)), hne0⟩⟩
      let k := S.max' hSne
      have hkS := Finset.mem_filter.mp (Finset.max'_mem S hSne)
      have hkn : k < n := Finset.mem_range.mp hkS.1
      have hDk1 : D ^ (k + 1) = 0 := by
        by_cases hlt : k + 1 < n
        · by_contra hne
          have := Finset.le_max' S (k + 1) (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, hne⟩)
          omega
        · rw [show k + 1 = n by omega, hD]
      obtain ⟨μ₀, y, hyG, hyne⟩ : ∃ (μ₀ : ι) (y : V), y ∈ G μ₀ ∧ (D ^ k) y ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hkS.2 (LinearMap.ext fun w =>
          Submodule.iSup_induction G (motive := fun x => (D ^ k) x = 0)
            (by rw [hGD.isInternal.submodule_iSup_eq_top]; trivial)
            hall (map_zero _) (fun _ _ h₁ h₂ => by rw [map_add, h₁, h₂, add_zero]))
      have hykG : (D ^ k) y ∈ G (μ₀ + k • δ) := hGD.map_pow_le k μ₀ ⟨y, hyG, rfl⟩
      obtain ⟨ψ, hψy, _⟩ := Submodule.exists_le_ker_of_notMem
        (p := (⊥ : Submodule K ↥(G (μ₀ + k • δ))))
        (v := ⟨(D ^ k) y, hykG⟩) (by simpa [Submodule.mem_bot, Subtype.ext_iff] using hyne)
      let eG := LinearEquiv.ofBijective (DirectSum.coeLinearMap G) hGD.isInternal
      let φ : V →ₗ[K] K :=
        ψ ∘ₗ DirectSum.component K ι (fun μ => ↥(G μ)) (μ₀ + k • δ) ∘ₗ eG.symm.toLinearMap
      have hsymmG : ∀ ν (x : V) (hx : x ∈ G ν), eG.symm x = DirectSum.lof K ι _ ν ⟨x, hx⟩ :=
        fun ν x hx => eG.injective (by
          rw [eG.apply_symm_apply]
          exact (DirectSum.coeLinearMap_of G ν ⟨x, hx⟩).symm)
      let C : CyclicSummand D (k + 1) :=
        ⟨Nat.succ_pos k, y, by rw [hDk1]; rfl, φ, by rw [hDk1, LinearMap.comp_zero],
          IsUnit.mk0 _ (by
            simpa [φ, hsymmG _ _ hykG, DirectSum.lof_eq_of,
              ← DirectSum.apply_eq_component] using hψy)⟩
      obtain ⟨hinclG, hretG, hker_hom⟩ := C.graded_split hGD hyG fun ν hν x hx => by
        rw [Nat.add_sub_cancel] at hν
        simp [C, φ, hsymmG ν x hx, DirectSum.lof_eq_of, ← DirectSum.apply_eq_component,
          DirectSum.of_eq_of_ne _ _ _ hν.symm]
      let Gker : ι → Submodule K ↥(LinearMap.ker C.retract) := fun μ => (G μ).submoduleOf _
      have hEker_pow : C.complEnd ^ n = 0 := LinearMap.ext fun x => Subtype.ext <| by
        have hsub : (LinearMap.ker C.retract).subtype ∘ₗ C.complEnd =
            D ∘ₗ (LinearMap.ker C.retract).subtype := LinearMap.ext fun _ => rfl
        simpa [hD] using LinearMap.congr_fun (Module.End.comp_pow_eq_pow_comp hsub n) x
      have hfin_lt : Module.finrank K ↥(LinearMap.ker C.retract) < N := by
        have := C.splitEquiv.finrank_eq
        rw [hN, Module.finrank_prod, Module.finrank_fin_fun] at this
        omega
      obtain ⟨J'⟩ := ih _ hfin_lt
        ⟨hGD.isInternal.submoduleOf_of_iSup_inf_eq hker_hom, fun μ => by
          rintro _ ⟨x, hx, rfl⟩
          exact hGD.map_le μ ⟨x.1, hx, rfl⟩⟩ hEker_pow rfl
      let d : Fin (J'.numBlocks + 1) → ℕ := Fin.cons (k + 1) J'.size
      let base : Fin (J'.numBlocks + 1) → ι := Fin.cons μ₀ J'.base
      let eCons : ((Fin (k + 1) → K) × (∀ i : Fin J'.numBlocks, Fin (J'.size i) → K)) ≃ₗ[K]
          (∀ i : Fin (J'.numBlocks + 1), Fin (d i) → K) :=
        { toFun := fun p => Fin.cons p.1 p.2
          invFun := fun f => (f 0, fun i => f i.succ)
          left_inv := fun ⟨_, _⟩ => rfl
          right_inv := fun _ => funext (Fin.cases rfl fun _ => rfl)
          map_add' := fun _ _ => funext (Fin.cases rfl fun _ => rfl)
          map_smul' := fun _ _ => funext (Fin.cases rfl fun _ => rfl) }
      refine ⟨⟨J'.numBlocks + 1, d, base,
        Fin.cases ⟨Nat.succ_pos k, by simpa [d] using Nat.succ_le_of_lt hkn⟩ J'.size_bounds,
        C.splitEquiv.trans (((LinearEquiv.refl K _).prodCongr J'.equiv).trans eCons),
        LinearMap.ext fun w => ?_, fun μ => ?_⟩⟩
      · have hnat := LinearMap.congr_fun C.splitEquiv_intertwine w
        simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.trans_apply,
          LinearEquiv.prodCongr_apply, LinearEquiv.refl_apply, prodMap_apply] at hnat ⊢
        rw [hnat]
        exact funext (Fin.cases rfl fun j =>
          congrFun (LinearMap.congr_fun J'.intertwine (C.splitEquiv w).2) j)
      · ext f
        simp only [Submodule.mem_map, Submodule.mem_pi, Set.mem_univ, true_implies,
          LinearEquiv.coe_toLinearMap, LinearEquiv.trans_apply, LinearEquiv.prodCongr_apply,
          LinearEquiv.refl_apply]
        refine ⟨fun ⟨w, hw, hwf⟩ => ?_, fun hf => ?_⟩
        · obtain ⟨hsp1, hsp2⟩ := C.splitEquiv_apply w
          have h1 : (C.splitEquiv w).1 ∈ shiftedGrade K (k + 1) μ₀ δ μ :=
            hsp1.symm ▸ hretG μ ⟨w, hw, rfl⟩
          have h2 : J'.equiv (C.splitEquiv w).2 ∈
              Submodule.pi Set.univ fun i => shiftedGrade K (J'.size i) (J'.base i) δ μ :=
            J'.map_grade μ ▸ ⟨(C.splitEquiv w).2, by
              change (C.splitEquiv w).2.1 ∈ G μ
              rw [hsp2]
              exact sub_mem hw (hinclG μ ⟨_, hretG μ ⟨w, hw, rfl⟩, rfl⟩), rfl⟩
          rw [← hwf]
          exact Fin.cases h1 fun j => h2 j trivial
        · let f₀ : Fin (k + 1) → K := (eCons.symm f).1
          let f' : ∀ i : Fin J'.numBlocks, Fin (J'.size i) → K := (eCons.symm f).2
          obtain ⟨u, hu, heu⟩ : f' ∈ (Gker μ).map J'.equiv.toLinearMap :=
            (J'.map_grade μ).symm ▸ fun j _ => hf j.succ
          refine ⟨C.incl f₀ + u.1, add_mem (hinclG μ ⟨f₀, hf 0, rfl⟩) hu, ?_⟩
          rw [map_add, C.splitEquiv_incl, C.splitEquiv_ker u]
          simp only [Prod.mk_add_mk, add_zero, zero_add]
          rw [show J'.equiv u = f' from heu]
          exact eCons.apply_symm_apply f

end JordanBlock

/-! ### Section 3: Graded Centeredness Transport and Arbitrary-Product Splitting -/

section CenteredTransport

variable {R ι : Type*} [Ring R] [AddCommMonoid ι]

theorem Module.End.isCenteredBottomLayer_iff_of_gradedEquiv {M M' : Type*}
    [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R M']
    {G : ι → Submodule R M} {G' : ι → Submodule R M'}
    {N : Module.End R M} {N' : Module.End R M'}
    (e : M ≃ₗ[R] M') (he : e.toLinearMap ∘ₗ N = N' ∘ₗ e.toLinearMap)
    (hG : ∀ μ, (G μ).map e.toLinearMap = G' μ) {δ c : ι} {k : ℕ} :
    IsCenteredBottomLayer G N δ c k ↔ IsCenteredBottomLayer G' N' δ c k :=
  ⟨fun hc => hc.of_retract
      ⟨e.symm.toLinearMap, e.toLinearMap, symm_comp_eq_comp_symm he, he, by ext; simp⟩
      fun d x hx => by
        obtain ⟨u, hu, rfl⟩ := (hG d).symm ▸ hx
        simpa using hu,
    fun hc => hc.of_retract
      ⟨e.toLinearMap, e.symm.toLinearMap, he, symm_comp_eq_comp_symm he, by ext; simp⟩
      fun d x hx => by
        change e x ∈ G' d
        rw [← hG d]
        exact ⟨x, hx, rfl⟩⟩

theorem Module.End.isCenteredBottomLayer_piMap_iff {κ : Type*} {F : κ → Type*}
    [∀ i, AddCommGroup (F i)] [∀ i, Module R (F i)]
    (G : ∀ i, ι → Submodule R (F i)) (N : ∀ i, Module.End R (F i)) (δ c : ι) (k : ℕ) :
    IsCenteredBottomLayer (fun μ => Submodule.pi Set.univ fun i => G i μ)
        (LinearMap.piMap N) δ c k ↔
      ∀ i, IsCenteredBottomLayer (G i) (N i) δ c k := by
  classical
  refine ⟨fun hc i => hc.of_retract
      (G := fun μ => Submodule.pi Set.univ fun j => G j μ) (G' := G i)
      ⟨LinearMap.single R F i, LinearMap.proj i, LinearMap.ext fun v => funext fun j => by
        rcases eq_or_ne j i with rfl | hji <;> simp [Pi.single_eq_of_ne, *], rfl, by ext; simp⟩
      (fun μ x hx j _ => by
        rcases eq_or_ne j i with rfl | hji
        · simpa using hx
        · simp [Pi.single_eq_of_ne hji]),
    fun hc d hd => eq_bot_iff.mpr fun z hz =>
        (BottomLayer.piEquiv N k).injective <| funext fun i => by
      rcases hz with ⟨⟨v, hv⟩, hvG, rfl⟩
      rw [map_zero, Pi.zero_apply, BottomLayer.piEquiv_apply]
      have hmem : BottomLayer.map (rfl : LinearMap.proj i ∘ₗ LinearMap.piMap N = N i ∘ₗ _) k
          (Submodule.Quotient.mk ⟨v, hv⟩) ∈ bottomLayerGrade (G i) (N i) k d :=
        ⟨⟨v i, LinearMap.mem_ker.mpr (congrFun (LinearMap.mem_ker.mp hv.1) i),
          mapsTo_range_pow (rfl : LinearMap.proj i ∘ₗ _ = _) k hv.2⟩, hvG i trivial, rfl⟩
      rwa [hc i d hd, Submodule.mem_bot] at hmem⟩

end CenteredTransport
