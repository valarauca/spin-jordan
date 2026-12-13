/-
Copyright (c) 2026 Spin-Jordan Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Core.JordanTensorMultFree
import ForMathlib.LinearAlgebra.TensorPower.GradedDeriv
import ForMathlib.RepresentationTheory.PiTensorDistrib
import ForMathlib.RingTheory.BinomialLucas

/-!
# Graded Centeredness of Tensor, Exterior, and Symmetric Powers of Jordan Modules

Thin client assembling `Core.JordanTensorMultFree`, `JordanBlock.exists_graded_jordanDecomposition`,
`JordanBlock.bilinForm`, `PiTensorProduct.optionEquiv`, and `TensorPower.PermSplitting` over an
arbitrary cancellation grading monoid `[AddCommMonoid ι] [IsCancelAdd ι] [DecidableEq ι]`,
arbitrary shift `δ : ι`, and arbitrary centers `c : ι` (covering both `δ = -2` and `δ = +2` on `ℤ`
in one unified theory):
1. Bundled `IsCenteredGradedNilpotent p G D δ c` closed under binary `lieTensor` (center `c₁ + c₂`),
   arbitrary finite heterogeneous `PiTensorProduct.deriv` (center `∑ i, c i`), and arbitrary
   unit-factor `TensorPower.PermSplitting` (center `Fintype.card ι₀ • c`).
2. Thin instantiations to Theorem 1(3) (`isCenteredBottomLayer_piTensorProduct_shiftedGrade`),
   Theorem 1(4a) (`isCenteredBottomLayer_exteriorPower`, `a < p`), and Theorem 1(4b)
   (`isCenteredBottomLayer_symmetricPower`, `Fintype.card ι₀ < p`) for every prime `p ≥ 2`.
-/

open LinearMap Module.End
open scoped DirectSum TensorProduct

namespace Theory.WittBorel

/-- Bundled witness that `(V, G, D)` is a finite-dimensional internally `ι`-graded nilpotent
`K`-module whose `δ`-shifting endomorphism `D` has centered `BottomLayer` at center `c` for all
non-`p`-divisible block sizes `k + 1`. -/
structure IsCenteredGradedNilpotent (p : ℕ) {K V ι : Type*} [Field K]
    [AddCommGroup V] [Module K V] [Module.Finite K V]
    [AddCommMonoid ι] [DecidableEq ι]
    (G : ι → Submodule K V) (D : Module.End K V) (δ c : ι) : Prop where
  gradedShift : Module.End.IsGradedShift G D δ
  nilpotent : IsNilpotent D
  centered : ∀ k, ¬ p ∣ (k + 1) → Module.End.IsCenteredBottomLayer G D δ c k

section Basic

variable {K ι : Type*} [Field K] {p : ℕ} [AddCommMonoid ι] [DecidableEq ι]

/-- Any shifted Jordan block satisfying `1 ≤ d → 2 • base + (d - 1) • δ = c` is centered. -/
theorem IsCenteredGradedNilpotent.shiftedGrade {d : ℕ} {base δ c : ι}
    (hc : 1 ≤ d → 2 • base + (d - 1) • δ = c) :
    IsCenteredGradedNilpotent p (JordanBlock.shiftedGrade K d base δ)
      (JordanBlock.shift K d) δ c :=
  ⟨JordanBlock.isGradedShift_shift K d base δ, ⟨d, JordanBlock.shift_pow_self K d⟩,
    fun k _ => JordanBlock.isCenteredBottomLayer_shiftedGrade hc k⟩

/-- Transport `IsCenteredGradedNilpotent` along a grade-preserving intertwining equivalence. -/
theorem IsCenteredGradedNilpotent.of_gradedEquiv {V V' : Type*}
    [AddCommGroup V] [Module K V] [Module.Finite K V]
    [AddCommGroup V'] [Module K V'] [Module.Finite K V']
    {G : ι → Submodule K V} {G' : ι → Submodule K V'}
    {D : Module.End K V} {D' : Module.End K V'} {δ c : ι}
    (e : V ≃ₗ[K] V') (he : e.toLinearMap ∘ₗ D = D' ∘ₗ e.toLinearMap)
    (hG : ∀ μ, (G μ).map e.toLinearMap = G' μ)
    (h : IsCenteredGradedNilpotent p G D δ c) :
    IsCenteredGradedNilpotent p G' D' δ c := by
  have hint : DirectSum.IsInternal G' := by
    have hmap := h.gradedShift.isInternal.map_of_quasiRetract
      (show e.toLinearMap ∘ₗ e.symm.toLinearMap = (1 : K) • LinearMap.id by ext; simp)
      isUnit_one (fun d => by simp)
    simpa [hG] using hmap
  have hshift : ∀ μ, (G' μ).map D' ≤ G' (μ + δ) := fun μ => by
    rw [← hG μ, ← hG (μ + δ), ← Submodule.map_comp, ← he, Submodule.map_comp]
    exact Submodule.map_mono (h.gradedShift.map_le μ)
  obtain ⟨n, hn⟩ := h.nilpotent
  exact ⟨⟨hint, hshift⟩, ⟨n, pow_eq_zero_of_equiv e he hn⟩,
    fun k hk => (isCenteredBottomLayer_iff_of_gradedEquiv e he hG).mp (h.centered k hk)⟩

end Basic

section Closure

variable {K ι : Type*} [Field K] {p : ℕ} [Fact p.Prime] [CharP K p]
  [AddCommMonoid ι] [IsCancelAdd ι]

/-- Binary tensor product of two shifted Jordan blocks is centered at
`(2 • base₁ + (a - 1) • δ) + (2 • base₂ + (b - 1) • δ)` on every non-`p`-divisible bottom layer. -/
theorem isCenteredBottomLayer_lieTensor_shiftedGrade (a b : ℕ) (base₁ base₂ δ : ι)
    {k : ℕ} (hk : ¬ p ∣ (k + 1)) :
    Module.End.IsCenteredBottomLayer
      (TensorProduct.sumGrade (JordanBlock.shiftedGrade K a base₁ δ)
        (JordanBlock.shiftedGrade K b base₂ δ))
      (Module.End.lieTensor (JordanBlock.shift K a) (JordanBlock.shift K b)) δ
      ((2 • base₁ + (a - 1) • δ) + (2 • base₂ + (b - 1) • δ)) k := by
  have hmult : Module.finrank K (BottomLayer
      (Module.End.lieTensor (JordanBlock.shift K a) (JordanBlock.shift K b)) k) ≤ 1 := by
    simpa [blockCount] using Core.blockCount_lieTensor_shift_le_one (K := K) (p := p) a b hk
  classical
  have hInt : DirectSum.IsInternal (TensorProduct.sumGrade
      (JordanBlock.shiftedGrade K a base₁ δ) (JordanBlock.shiftedGrade K b base₂ δ)) :=
    TensorProduct.isInternal_sumGrade (JordanBlock.isInternal_shiftedGrade K a base₁ δ)
      (JordanBlock.isInternal_shiftedGrade K b base₂ δ)
  have hND : ((JordanBlock.bilinForm K a).tmulBilin (JordanBlock.bilinForm K b)).Nondegenerate :=
    (JordanBlock.bilinForm_nondegenerate K a).tmul (JordanBlock.bilinForm_nondegenerate K b)
  have hOrth : ∀ d₁ d₂, d₁ + d₂ ≠ (2 • base₁ + (a - 1) • δ) + (2 • base₂ + (b - 1) • δ) →
      ∀ x ∈ TensorProduct.sumGrade (JordanBlock.shiftedGrade K a base₁ δ)
        (JordanBlock.shiftedGrade K b base₂ δ) d₁,
      ∀ y ∈ TensorProduct.sumGrade (JordanBlock.shiftedGrade K a base₁ δ)
        (JordanBlock.shiftedGrade K b base₂ δ) d₂,
      (JordanBlock.bilinForm K a).tmulBilin (JordanBlock.bilinForm K b) x y = 0 :=
    fun _ _ hne _ hx _ hy => LinearMap.tmul_grade_orth
      (c₁ := 2 • base₁ + (a - 1) • δ) (c₂ := 2 • base₂ + (b - 1) • δ)
      (fun _ _ h _ hu _ hv => JordanBlock.bilinForm_shiftedGrade_orth K a (base := base₁)
        (δ := δ) h hu hv)
      (fun _ _ h _ hu _ hv => JordanBlock.bilinForm_shiftedGrade_orth K b (base := base₂)
        (δ := δ) h hu hv) hne hx hy
  have hAdj : ((JordanBlock.bilinForm K a).tmulBilin (JordanBlock.bilinForm K b)).IsSelfAdjoint
      (Module.End.lieTensor (JordanBlock.shift K a) (JordanBlock.shift K b)) :=
    (JordanBlock.bilinForm_isSelfAdjoint_shift K a).lieTensor
      (JordanBlock.bilinForm_isSelfAdjoint_shift K b)
  have hMap := TensorProduct.map_lieTensor_sumGrade_le
    (JordanBlock.shift_mapsTo_shiftedGrade K a base₁ δ)
    (JordanBlock.shift_mapsTo_shiftedGrade K b base₂ δ)
  exact LinearMap.BilinForm.isCenteredBottomLayer_of_finrank_le_one hInt hND hOrth hAdj hMap hmult

variable [DecidableEq ι]

/-- Closure of `IsCenteredGradedNilpotent` under binary `lieTensor` over arbitrary
`([AddCommMonoid ι] [IsCancelAdd ι] [DecidableEq ι], δ, c₁, c₂)`. -/
theorem IsCenteredGradedNilpotent.lieTensor {V₁ V₂ : Type*}
    [AddCommGroup V₁] [Module K V₁] [Module.Finite K V₁]
    [AddCommGroup V₂] [Module K V₂] [Module.Finite K V₂]
    {G₁ : ι → Submodule K V₁} {G₂ : ι → Submodule K V₂}
    {D₁ : Module.End K V₁} {D₂ : Module.End K V₂} {δ c₁ c₂ : ι}
    (h₁ : IsCenteredGradedNilpotent p G₁ D₁ δ c₁)
    (h₂ : IsCenteredGradedNilpotent p G₂ D₂ δ c₂) :
    IsCenteredGradedNilpotent p (TensorProduct.sumGrade G₁ G₂)
      (Module.End.lieTensor D₁ D₂) δ (c₁ + c₂) := by
  refine ⟨h₁.gradedShift.lieTensor h₂.gradedShift, h₁.nilpotent.lieTensor h₂.nilpotent,
    fun k hk => ?_⟩
  obtain ⟨n₁, hn₁⟩ := h₁.nilpotent
  obtain ⟨n₂, hn₂⟩ := h₂.nilpotent
  obtain ⟨J₁⟩ := JordanBlock.exists_graded_jordanDecomposition h₁.gradedShift hn₁
  obtain ⟨J₂⟩ := JordanBlock.exists_graded_jordanDecomposition h₂.gradedShift hn₂
  let e := (TensorProduct.congr J₁.equiv J₂.equiv).trans
    (tensorPiLeftEquiv.trans (LinearEquiv.piCongrRight fun _ => tensorPiRightEquiv))
  have he : e.toLinearMap ∘ₗ Module.End.lieTensor D₁ D₂ =
      LinearMap.piMap (fun i => LinearMap.piMap fun j =>
        Module.End.lieTensor (JordanBlock.shift K (J₁.size i))
          (JordanBlock.shift K (J₂.size j))) ∘ₗ e.toLinearMap :=
    trans_intertwine (tensorMap_comp_lieTensor J₁.intertwine J₂.intertwine) <|
      trans_intertwine (tensorPiLeftEquiv_comp_lieTensor _ _) <|
        LinearMap.ext fun f => funext fun i =>
          LinearMap.congr_fun (tensorPiRightEquiv_comp_lieTensor _ _) (f i)
  have hG : ∀ μ, (TensorProduct.sumGrade G₁ G₂ μ).map e.toLinearMap =
      Submodule.pi Set.univ fun i => Submodule.pi Set.univ fun j =>
        TensorProduct.sumGrade (JordanBlock.shiftedGrade K (J₁.size i) (J₁.base i) δ)
          (JordanBlock.shiftedGrade K (J₂.size j) (J₂.base j) δ) μ := fun μ => by
    have hcomp : e.toLinearMap =
        (LinearEquiv.piCongrRight fun _ => tensorPiRightEquiv).toLinearMap ∘ₗ
          (tensorPiLeftEquiv.toLinearMap ∘ₗ
            (TensorProduct.congr J₁.equiv J₂.equiv).toLinearMap) := rfl
    rw [hcomp, Submodule.map_comp, Submodule.map_comp,
      TensorProduct.congr_map_sumGrade J₁.equiv J₂.equiv J₁.map_grade J₂.map_grade μ,
      tensorPiLeftEquiv_map_sumGrade]
    refine le_antisymm (by
      rintro _ ⟨f, hf, rfl⟩ i _
      dsimp only
      change tensorPiRightEquiv (f i) ∈ _
      rw [← tensorPiRightEquiv_map_sumGrade]
      exact ⟨f i, hf i trivial, rfl⟩) fun g hg => ?_
    refine ⟨fun i => tensorPiRightEquiv.symm (g i), fun i _ => ?_, funext fun i => by simp⟩
    dsimp only
    have hgi := hg i trivial
    dsimp only at hgi
    rw [← tensorPiRightEquiv_map_sumGrade] at hgi
    rcases hgi with ⟨x, hx, hxe⟩
    simpa [← hxe] using hx
  refine (isCenteredBottomLayer_iff_of_gradedEquiv e he hG).mpr ?_
  rw [isCenteredBottomLayer_piMap_iff]
  intro i
  rw [isCenteredBottomLayer_piMap_iff]
  intro j
  by_cases hdvd : p ∣ J₁.size i ∨ p ∣ J₂.size j
  · have h0 : Module.finrank K (BottomLayer
        (Module.End.lieTensor (JordanBlock.shift K (J₁.size i))
          (JordanBlock.shift K (J₂.size j))) k) = 0 := by
      simpa [blockCount] using blockCount_lieTensor_shift_eq_zero_of_dvd (K := K) (p := p) hdvd hk
    have : Subsingleton _ := Module.finrank_zero_iff.mp h0
    exact fun d _ => (Submodule.eq_bot_iff _).mpr fun x _ => Subsingleton.elim x 0
  · push Not at hdvd
    have h1 : 2 • J₁.base i + (J₁.size i - 1) • δ = c₁ := by
      have hi1 := (J₁.size_bounds i).1
      have hc1 := (isCenteredBottomLayer_piMap_iff _ _ δ c₁ (J₁.size i - 1)).mp
        ((isCenteredBottomLayer_iff_of_gradedEquiv J₁.equiv J₁.intertwine J₁.map_grade).mp
          (h₁.centered (J₁.size i - 1) (by rw [Nat.sub_add_cancel hi1]; exact hdvd.1))) i
      exact (JordanBlock.isCenteredBottomLayer_shiftedGrade_iff hi1).mp hc1
    have h2 : 2 • J₂.base j + (J₂.size j - 1) • δ = c₂ := by
      have hj1 := (J₂.size_bounds j).1
      have hc2 := (isCenteredBottomLayer_piMap_iff _ _ δ c₂ (J₂.size j - 1)).mp
        ((isCenteredBottomLayer_iff_of_gradedEquiv J₂.equiv J₂.intertwine J₂.map_grade).mp
          (h₂.centered (J₂.size j - 1) (by rw [Nat.sub_add_cancel hj1]; exact hdvd.2))) j
      exact (JordanBlock.isCenteredBottomLayer_shiftedGrade_iff hj1).mp hc2
    rw [← h1, ← h2]
    exact isCenteredBottomLayer_lieTensor_shiftedGrade (J₁.size i) (J₂.size j)
      (J₁.base i) (J₂.base j) δ hk

/-- Closure of `IsCenteredGradedNilpotent` under arbitrary finite heterogeneous tensor products
`PiTensorProduct.deriv` (center `∑ i, c i`). -/
theorem IsCenteredGradedNilpotent.piTensorProduct {ι₀ : Type*} [Fintype ι₀] [DecidableEq ι₀]
    {V : ι₀ → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)] [∀ i, Module.Finite K (V i)]
    {G : ∀ i, ι → Submodule K (V i)} {D : ∀ i, Module.End K (V i)} {δ : ι} {c : ι₀ → ι}
    (h : ∀ i, IsCenteredGradedNilpotent p (G i) (D i) δ (c i)) :
    IsCenteredGradedNilpotent p (PiTensorProduct.sumGrade G) (PiTensorProduct.deriv D) δ
      (∑ i, c i) := by
  obtain ⟨n, hn⟩ : ∃ n, Fintype.card ι₀ = n := ⟨_, rfl⟩
  induction n generalizing ι₀ with
  | zero =>
    have : IsEmpty ι₀ := Fintype.card_eq_zero_iff.mp hn
    let e0 : (Fin 1 → K) ≃ₗ[K] (⨂[K] i : ι₀, V i) :=
      (LinearEquiv.funUnique (Fin 1) K K).trans (PiTensorProduct.isEmptyEquiv ι₀).symm
    have he0 : e0.toLinearMap ∘ₗ JordanBlock.shift K 1 =
        PiTensorProduct.deriv D ∘ₗ e0.toLinearMap := by
      ext v
      have hD0 : PiTensorProduct.deriv D = 0 :=
        PiTensorProduct.ext <| MultilinearMap.ext fun x => by simp
      have hsh0 : JordanBlock.shift K 1 = 0 := LinearMap.ext fun w => funext fun i => by
        simp [JordanBlock.shift_apply]
      simp [hD0, hsh0]
    have hG0 : ∀ μ, (JordanBlock.shiftedGrade K 1 0 δ μ).map e0.toLinearMap =
        PiTensorProduct.sumGrade G μ := fun μ => by
      have hsh : JordanBlock.shiftedGrade K 1 0 δ μ = if 0 = μ then ⊤ else ⊥ := by
        ext v
        split_ifs with h0
        · simp [JordanBlock.shiftedGrade, h0]
        · simp only [JordanBlock.shiftedGrade, Submodule.mem_mk, AddSubmonoid.mem_mk,
            AddSubsemigroup.mem_mk, Set.mem_ofPred_eq, Submodule.mem_bot]
          exact ⟨fun hv => funext fun i => hv i (by simp [Fin.eq_zero i, h0]), fun hv => by
            subst hv
            simp⟩
      have hpi : PiTensorProduct.sumGrade G μ = if 0 = μ then ⊤ else ⊥ := by
        split_ifs with h0
        · subst h0
          rw [eq_top_iff]
          intro z _
          obtain ⟨r, rfl⟩ := (PiTensorProduct.isEmptyEquiv ι₀).symm.surjective z
          rw [show (PiTensorProduct.isEmptyEquiv ι₀).symm r =
              r • PiTensorProduct.tprod K (fun i : ι₀ => isEmptyElim i) by
            apply (PiTensorProduct.isEmptyEquiv ι₀).injective
            simp]
          exact Submodule.smul_mem _ _ (by
            simpa using PiTensorProduct.tprod_mem_sumGrade G (fun i : ι₀ => isEmptyElim i)
              (fun i : ι₀ => isEmptyElim i) fun i => isEmptyElim i)
        · rw [eq_bot_iff, ← Submodule.map_id (PiTensorProduct.sumGrade G μ)]
          refine (PiTensorProduct.map_sumGrade_le_iff G μ LinearMap.id ⊥).mpr fun p hp _ _ => ?_
          exact absurd (by simpa using hp) h0
      rw [hsh, hpi]
      split_ifs
      · rw [Submodule.map_top, LinearMap.range_eq_top.mpr e0.surjective]
      · exact Submodule.map_bot _
    have h1 : IsCenteredGradedNilpotent p (JordanBlock.shiftedGrade K 1 0 δ)
        (JordanBlock.shift K 1) δ (0 : ι) :=
      IsCenteredGradedNilpotent.shiftedGrade fun _ => by simp
    simpa using h1.of_gradedEquiv e0 he0 hG0
  | succ n ih =>
    obtain ⟨i₀⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card ι₀)
    let α := { i : ι₀ // i ≠ i₀ }
    let e : Option α ≃ ι₀ := PiTensorProduct.optionSubtypeEquiv i₀
    have hcard : Fintype.card α = n := by
      have hc := Fintype.card_congr e
      rw [Fintype.card_option, hn] at hc
      omega
    have hα := ih (V := fun a : α => V (e (some a))) (G := fun a : α => G (e (some a)))
      (D := fun a : α => D (e (some a))) (c := fun a : α => c (e (some a)))
      (fun a => h (e (some a))) hcard
    have hopt := hα.lieTensor (h (e none))
    let e₁ := (PiTensorProduct.optionEquiv K fun o : Option α => V (e o)).symm
    have he₁ : e₁.toLinearMap ∘ₗ
          Module.End.lieTensor (PiTensorProduct.deriv fun a : α => D (e (some a))) (D (e none)) =
        PiTensorProduct.deriv (fun o : Option α => D (e o)) ∘ₗ e₁.toLinearMap :=
      symm_comp_eq_comp_symm (PiTensorProduct.optionEquiv_comp_deriv K _ _)
    have hG₁ : ∀ μ, (TensorProduct.sumGrade (PiTensorProduct.sumGrade fun a : α => G (e (some a)))
          (G (e none)) μ).map e₁.toLinearMap =
        PiTensorProduct.sumGrade (fun o : Option α => G (e o)) μ := fun μ => by
      rw [← PiTensorProduct.optionEquiv_map_sumGrade K (fun o => V (e o)) (fun o => G (e o)) μ,
        ← Submodule.map_comp]
      simp [e₁]
    have hopt₁ := hopt.of_gradedEquiv e₁ he₁ hG₁
    let e₂ := (PiTensorProduct.reindex K V e.symm).symm
    have hG₂ : ∀ μ, (PiTensorProduct.sumGrade (fun o : Option α => G (e o)) μ).map e₂.toLinearMap =
        PiTensorProduct.sumGrade G μ := fun μ => by
      have hint₂ := PiTensorProduct.isInternal_sumGrade (fun i => (h i).gradedShift.isInternal)
      have hle : ∀ ν, (PiTensorProduct.sumGrade G ν).map
          (PiTensorProduct.reindex K V e.symm).toLinearMap ≤
            PiTensorProduct.sumGrade (fun o : Option α => G (e o)) ν :=
        fun ν => PiTensorProduct.map_reindex_sumGrade_le G e.symm ν
      exact le_antisymm (hint₂.map_symm_le_of_map_le hopt₁.gradedShift.isInternal _ hle μ)
        fun z hz => ⟨PiTensorProduct.reindex K V e.symm z, hle μ ⟨z, hz, rfl⟩,
          (PiTensorProduct.reindex K V e.symm).symm_apply_apply z⟩
    have he₂ : e₂.toLinearMap ∘ₗ PiTensorProduct.deriv (fun o : Option α => D (e o)) =
        PiTensorProduct.deriv D ∘ₗ e₂.toLinearMap :=
      symm_comp_eq_comp_symm (PiTensorProduct.reindex_comp_deriv D e.symm)
    have hsum : (∑ a : α, c (e (some a))) + c (e none) = ∑ i : ι₀, c i := by
      rw [← Equiv.sum_comp e c, Fintype.sum_option, add_comm]
    exact hsum ▸ hopt₁.of_gradedEquiv e₂ he₂ hG₂

/-- Closure of `IsCenteredGradedNilpotent` under any unit-factor permutation-weighted
quasi-splitting `S : TensorPower.PermSplitting K ι₀ V Q` (center `Fintype.card ι₀ • c`). -/
theorem IsCenteredGradedNilpotent.permSplitting {ι₀ Q : Type*} [Fintype ι₀] [DecidableEq ι₀]
    {V : Type*} [AddCommGroup V] [Module K V] [Module.Finite K V]
    [AddCommGroup Q] [Module K Q] [Module.Finite K Q]
    {G : ι → Submodule K V} {D : Module.End K V} {D_Q : Module.End K Q} {δ c : ι}
    (S : TensorPower.PermSplitting K ι₀ V Q) (hfac : IsUnit S.factor)
    (h : IsCenteredGradedNilpotent p G D δ c)
    (hD : S.proj ∘ₗ PiTensorProduct.deriv (fun _ : ι₀ => D) = D_Q ∘ₗ S.proj) :
    IsCenteredGradedNilpotent p (S.grade G) D_Q δ (Fintype.card ι₀ • c) := by
  have hpow := IsCenteredGradedNilpotent.piTensorProduct (c := fun _ : ι₀ => c) fun _ => h
  have hnil : IsNilpotent D_Q := by
    obtain ⟨m, hm⟩ := hpow.nilpotent
    refine ⟨m, LinearMap.ext fun q => ?_⟩
    have hsurj : S.proj (S.incl (S.factor⁻¹ • q)) = q := by
      have hpi := LinearMap.congr_fun S.proj_comp_incl (S.factor⁻¹ • q)
      simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply, smul_smul,
        mul_inv_cancel₀ hfac.ne_zero, one_smul] at hpi
      exact hpi
    have hmp := LinearMap.congr_fun (Module.End.comp_pow_eq_pow_comp hD m)
      (S.incl (S.factor⁻¹ • q))
    simp only [LinearMap.comp_apply, hm, LinearMap.zero_apply, map_zero, hsurj] at hmp
    exact hmp.symm
  refine ⟨⟨S.isInternal_grade h.gradedShift.isInternal hfac,
      S.map_grade_le h.gradedShift.map_le hD⟩, hnil, fun k hk => ?_⟩
  exact S.isCenteredBottomLayer hfac hD (by
    simpa [Finset.sum_const, Finset.card_univ] using hpow.centered k hk)

end Closure

section MainInstantiations

universe u v

variable {K : Type u} {ι : Type*} [Field K] {p : ℕ} [Fact p.Prime] [CharP K p]
  [AddCommMonoid ι] [IsCancelAdd ι]

/-- **Theorem 1(3) (Graded Centeredness of All Tensor Powers of Shifted Jordan Blocks):**
for all primes `p ≥ 2`, any finite index type `ι₀`, any sizes `a : ι₀ → ℕ`, any cancellation
grading monoid `ι`, and any `base, δ, c` with `1 ≤ a i → 2 • base i + (a i - 1) • δ = c i`
(simultaneously covering `δ = -2` and `δ = +2` on `ℤ`). -/
theorem isCenteredBottomLayer_piTensorProduct_shiftedGrade {ι₀ : Type*} [Fintype ι₀]
    [DecidableEq ι₀] (a : ι₀ → ℕ) (base : ι₀ → ι) (δ : ι) (c : ι₀ → ι)
    (hc : ∀ i, 1 ≤ a i → 2 • base i + (a i - 1) • δ = c i) {k : ℕ} (hk : ¬ p ∣ (k + 1)) :
    Module.End.IsCenteredBottomLayer
      (PiTensorProduct.sumGrade fun i => JordanBlock.shiftedGrade K (a i) (base i) δ)
      (PiTensorProduct.deriv fun i => JordanBlock.shift K (a i)) δ (∑ i, c i) k := by
  classical
  exact (IsCenteredGradedNilpotent.piTensorProduct (p := p)
    fun i => IsCenteredGradedNilpotent.shiftedGrade (hc i)).centered k hk

section PowerInstantiations

variable [DecidableEq ι] {V : Type v} [AddCommGroup V] [Module K V] [Module.Finite K V]
  {G : ι → Submodule K V} {D : Module.End K V} {δ c : ι}

/-- **Theorem 1(4a) (Exterior Power Centeredness Below `p`):** for any centered finite-dimensional
graded nilpotent module `(V, G, D)` over arbitrary `(ι, δ, c)`, `a < p`, and `¬ p ∣ (k + 1)`. -/
theorem isCenteredBottomLayer_exteriorPower (h : IsCenteredGradedNilpotent p G D δ c)
    {a : ℕ} (hap : a < p) {k : ℕ} (hk : ¬ p ∣ (k + 1)) :
    Module.End.IsCenteredBottomLayer
      ((TensorPower.PermSplitting.exteriorPower K V a).grade G)
      (exteriorPower.deriv a D) δ (a • c) k := by
  simpa using (h.permSplitting (TensorPower.PermSplitting.exteriorPower K V a)
    (Ring.isUnit_factorial_of_lt hap) (exteriorPower.fromTensorPower_comp_deriv a D)).centered k hk

/-- **Theorem 1(4b) (Symmetric Power Centeredness Below `p`):** for any centered finite-dimensional
graded nilpotent module `(V, G, D)` over arbitrary `(ι, δ, c)`, `Fintype.card ι₀ < p`, and
`¬ p ∣ (k + 1)`. -/
theorem isCenteredBottomLayer_symmetricPower {ι₀ : Type u} [Fintype ι₀] [DecidableEq ι₀]
    (h : IsCenteredGradedNilpotent p G D δ c)
    (hcard : Fintype.card ι₀ < p) {k : ℕ} (hk : ¬ p ∣ (k + 1)) :
    Module.End.IsCenteredBottomLayer
      ((TensorPower.PermSplitting.symmetricPower K ι₀ V).grade G)
      (SymmetricPower.deriv D) δ (Fintype.card ι₀ • c) k :=
  (h.permSplitting (TensorPower.PermSplitting.symmetricPower K ι₀ V)
    (Ring.isUnit_factorial_of_lt hcard) (SymmetricPower.mk_comp_deriv D)).centered k hk

end PowerInstantiations

end MainInstantiations

end Theory.WittBorel
