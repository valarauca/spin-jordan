/-
Copyright (c) 2026 Spin-Jordan Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ForMathlib.LinearAlgebra.End.GradedJordanNormalForm
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.DirectSum.Finsupp
import Mathlib.LinearAlgebra.TensorProduct.Pi

/-!
# Jordan Block Self-Adjoint Bilinear Form and Jordan Normal Form

1. Canonical symmetric nondegenerate shift-self-adjoint bilinear form (`JordanBlock.bilinForm`,
   `bilinForm_isSymm`, `bilinForm_nondegenerate`, `bilinForm_isSelfAdjoint_shift`,
   `bilinForm_shiftedGrade_orth` over arbitrary `[AddCommMonoid ι]`).
2. Nilpotent Jordan normal form `JordanBlock.exists_jordanDecomposition` over an arbitrary
   `[DivisionRing K]` (specialized from `exists_graded_jordanDecomposition`), and isotypic Jordan
   decomposition `Module.End.exists_isotypic_jordanDecomposition` over an arbitrary `[Field K]`.
-/

open LinearMap Module.End
open scoped DirectSum TensorProduct

namespace JordanBlock

section BilinForm

variable (R : Type*) [CommRing R]

/-- Canonical symmetric nondegenerate shift-self-adjoint bilinear form on `Fin d → R`. -/
def bilinForm (d : ℕ) : LinearMap.BilinForm R (Fin d → R) :=
  LinearMap.mk₂ R (fun u v => ∑ i : Fin d, u i * v i.rev)
    (fun _ _ _ => by simp [add_mul, Finset.sum_add_distrib])
    (fun _ _ _ => by simp [Finset.mul_sum, mul_assoc])
    (fun _ _ _ => by simp [mul_add, Finset.sum_add_distrib])
    (fun _ _ _ => by simp [Finset.mul_sum, mul_left_comm])

@[simp]
theorem bilinForm_apply {d : ℕ} (u v : Fin d → R) :
    bilinForm R d u v = ∑ i : Fin d, u i * v i.rev := rfl

theorem bilinForm_isSymm (d : ℕ) : (bilinForm R d).IsSymm :=
  ⟨fun _ _ => Fintype.sum_equiv Fin.revPerm _ _ fun _ => by simp [Fin.revPerm_apply, mul_comm]⟩

theorem bilinForm_bijective (d : ℕ) : Function.Bijective (bilinForm R d) := by
  refine ⟨fun u v h => funext fun i => ?_, fun φ => ⟨fun i => φ (Pi.single i.rev 1), ?_⟩⟩
  · simpa [bilinForm_apply, Pi.single_apply, Fin.rev_eq_iff] using
      LinearMap.congr_fun h (Pi.single i.rev 1)
  · exact LinearMap.ext fun v => by
      have hv : v = ∑ i : Fin d, v i • Pi.single i 1 := by
        ext j
        simp [Pi.single_apply]
      conv_rhs => rw [hv]
      rw [map_sum]
      refine (Fintype.sum_equiv Fin.revPerm _ _ fun i => ?_).symm
      simp [Fin.revPerm_apply, map_smul, smul_eq_mul, mul_comm]

theorem bilinForm_nondegenerate (d : ℕ) : (bilinForm R d).Nondegenerate :=
  have hsep : (bilinForm R d).SeparatingLeft :=
    LinearMap.separatingLeft_iff_ker_eq_bot.mpr
      (LinearMap.ker_eq_bot.mpr (bilinForm_bijective R d).1)
  ⟨hsep, fun y hy => hsep y fun x => by rw [(bilinForm_isSymm R d).eq]; exact hy x⟩

theorem bilinForm_isSelfAdjoint_shift (d : ℕ) :
    (bilinForm R d).IsSelfAdjoint (shift R d) := by
  have heq : (bilinForm R d).compl₁₂ (shift R d) LinearMap.id =
      (bilinForm R d).compl₁₂ LinearMap.id (shift R d) :=
    (Pi.basisFun R (Fin d)).ext fun a => (Pi.basisFun R (Fin d)).ext fun b => by
      simp only [LinearMap.compl₁₂_apply, LinearMap.id_apply, Pi.basisFun_apply, shift_single]
      have hs : ∀ x y : Fin d, bilinForm R d (Pi.single x 1) (Pi.single y 1) =
          if x.1 + y.1 + 1 = d then 1 else 0 := fun x y => by
        have hx := x.isLt
        have hy := y.isLt
        rw [bilinForm_apply, Finset.sum_eq_single x]
        · rw [Pi.single_eq_same, one_mul, Pi.single_apply]
          refine if_congr ?_ rfl rfl
          rw [Fin.ext_iff, Fin.val_rev]
          omega
        · intro i _ hne
          simp [Pi.single_eq_of_ne hne]
        · exact fun h => absurd (Finset.mem_univ _) h
      have ha := a.isLt
      have hb := b.isLt
      split_ifs with h1 h2
      · rw [hs, hs]
        exact if_congr (by dsimp; omega) rfl rfl
      · simp only [map_zero, hs]
        exact ite_eq_right_iff.mpr fun h => absurd h (by omega)
      · simp only [map_zero, LinearMap.zero_apply, hs]
        exact (ite_eq_right_iff.mpr fun h => absurd h (by omega)).symm
      · simp
  exact fun u v => LinearMap.congr_fun (LinearMap.congr_fun heq u) v

theorem bilinForm_shiftedGrade_orth {ι : Type*} [AddCommMonoid ι] (d : ℕ) {base δ μ₁ μ₂ : ι}
    (hne : μ₁ + μ₂ ≠ 2 • base + (d - 1) • δ) {u v : Fin d → R}
    (hu : u ∈ shiftedGrade R d base δ μ₁) (hv : v ∈ shiftedGrade R d base δ μ₂) :
    bilinForm R d u v = 0 := by
  rw [bilinForm_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  have hi := i.isLt
  by_cases h1 : base + i.1 • δ = μ₁
  · rw [hv i.rev fun h2 => hne <| by
      rw [← h1, ← h2, Fin.val_rev, add_add_add_comm, ← two_nsmul, ← add_nsmul,
        show i.1 + (d - (i.1 + 1)) = d - 1 by omega], mul_zero]
  · rw [hu i h1, zero_mul]

end BilinForm

end JordanBlock

section BilinTensor

variable {R M₁ M₂ N₁ N₂ : Type*} [CommSemiring R]
  [AddCommMonoid M₁] [Module R M₁] [AddCommMonoid M₂] [Module R M₂]
  [AddCommMonoid N₁] [Module R N₁] [AddCommMonoid N₂] [Module R N₂]

/-- Tensor product of two rectangular bilinear pairings `M₁ × N₁ → R` and `M₂ × N₂ → R`. -/
noncomputable def LinearMap.tmulBilin (B₁ : M₁ →ₗ[R] N₁ →ₗ[R] R) (B₂ : M₂ →ₗ[R] N₂ →ₗ[R] R) :
    (M₁ ⊗[R] M₂) →ₗ[R] (N₁ ⊗[R] N₂) →ₗ[R] R :=
  TensorProduct.curry (σ₁₂ := RingHom.id R) <| LinearMap.mul' R R ∘ₗ
    TensorProduct.map (TensorProduct.uncurry (RingHom.id R) M₁ N₁ R B₁)
      (TensorProduct.uncurry (RingHom.id R) M₂ N₂ R B₂) ∘ₗ
      (TensorProduct.tensorTensorTensorComm R M₁ M₂ N₁ N₂).toLinearMap

@[simp]
theorem LinearMap.tmulBilin_tmul (B₁ : M₁ →ₗ[R] N₁ →ₗ[R] R) (B₂ : M₂ →ₗ[R] N₂ →ₗ[R] R)
    (m₁ : M₁) (m₂ : M₂) (n₁ : N₁) (n₂ : N₂) :
    B₁.tmulBilin B₂ (m₁ ⊗ₜ[R] m₂) (n₁ ⊗ₜ[R] n₂) = B₁ m₁ n₁ * B₂ m₂ n₂ := by
  simp [tmulBilin]

theorem LinearMap.tmulBilin_flip (B₁ : M₁ →ₗ[R] N₁ →ₗ[R] R) (B₂ : M₂ →ₗ[R] N₂ →ₗ[R] R) :
    (B₁.tmulBilin B₂).flip = B₁.flip.tmulBilin B₂.flip :=
  TensorProduct.ext' fun _ _ => TensorProduct.ext' fun _ _ => by simp

theorem LinearMap.SeparatingLeft.tmul [Module.Free R M₂]
    {B₁ : M₁ →ₗ[R] N₁ →ₗ[R] R} {B₂ : M₂ →ₗ[R] N₂ →ₗ[R] R}
    (hB₁ : B₁.SeparatingLeft) (hB₂ : B₂.SeparatingLeft) :
    (B₁.tmulBilin B₂).SeparatingLeft := by
  classical
  let b := Module.Free.chooseBasis R M₂
  let e := (TensorProduct.congr (LinearEquiv.refl R M₁) b.repr).trans
    (TensorProduct.finsuppScalarRight R R M₁ _)
  have he_symm : ∀ f : Module.Free.ChooseBasisIndex R M₂ →₀ M₁,
      e.symm f = ∑ i ∈ f.support, f i ⊗ₜ[R] b i := fun f => by
    conv_lhs => rw [← f.sum_single]
    rw [Finsupp.sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => e.injective ?_
    rw [e.apply_symm_apply]
    simp [e, TensorProduct.finsuppScalarRight_apply_tmul]
  intro z hz
  have hz_sum : z = ∑ i ∈ (e z).support, (e z i) ⊗ₜ[R] b i :=
    (e.symm_apply_apply z).symm.trans (he_symm (e z))
  apply e.injective
  rw [map_zero]
  ext i
  rw [Finsupp.zero_apply]
  refine hB₁ (e z i) fun n₁ => ?_
  have hlin : ∑ j ∈ (e z).support, B₁ (e z j) n₁ • b j = 0 := hB₂ _ fun n₂ => by
    have h0 := hz (n₁ ⊗ₜ[R] n₂)
    rw [hz_sum, map_sum, LinearMap.sum_apply] at h0
    simpa [map_sum, map_smul, smul_eq_mul] using h0
  have hrepr := congrArg (fun x => b.repr x i) hlin
  rw [map_zero, Finsupp.zero_apply, map_sum, Finsupp.coe_finsetSum, Finset.sum_apply] at hrepr
  simp only [map_smul, Module.Basis.repr_self, Finsupp.smul_apply, smul_eq_mul,
    Finsupp.single_apply, mul_ite, mul_one, mul_zero] at hrepr
  by_cases hi : i ∈ (e z).support
  · simpa [Finset.sum_ite_eq', hi] using hrepr
  · simp [Finsupp.notMem_support_iff.mp hi]

theorem LinearMap.Nondegenerate.tmul [Module.Free R M₂] [Module.Free R N₂]
    {B₁ : M₁ →ₗ[R] N₁ →ₗ[R] R} {B₂ : M₂ →ₗ[R] N₂ →ₗ[R] R}
    (hB₁ : B₁.Nondegenerate) (hB₂ : B₂.Nondegenerate) :
    (B₁.tmulBilin B₂).Nondegenerate :=
  ⟨hB₁.1.tmul hB₂.1, LinearMap.flip_separatingLeft.mp <| (tmulBilin_flip B₁ B₂).symm ▸
    (LinearMap.flip_separatingLeft.mpr hB₁.2).tmul (LinearMap.flip_separatingLeft.mpr hB₂.2)⟩

theorem LinearMap.IsAdjointPair.lieTensor
    {B₁ : LinearMap.BilinForm R M₁} {B₂ : LinearMap.BilinForm R M₂}
    {f₁ f₁' : Module.End R M₁} {f₂ f₂' : Module.End R M₂}
    (h₁ : B₁.IsAdjointPair B₁ f₁ f₁') (h₂ : B₂.IsAdjointPair B₂ f₂ f₂') :
    (B₁.tmulBilin B₂).IsAdjointPair (B₁.tmulBilin B₂)
      (lieTensor f₁ f₂) (lieTensor f₁' f₂') := fun u v => by
  refine TensorProduct.inductionOn u (fun m₁ m₂ => ?_)
    (fun _ _ ha hb => by simp [map_add, ha, hb])
  refine TensorProduct.inductionOn v (fun n₁ n₂ => ?_)
    (fun _ _ ha hb => by simp [map_add, ha, hb])
  simp only [Module.End.lieTensor, LinearMap.add_apply, LinearMap.rTensor_tmul,
    LinearMap.lTensor_tmul, map_add, LinearMap.tmulBilin_tmul, h₁ m₁ n₁, h₂ m₂ n₂]

theorem LinearMap.tmul_grade_orth {ι : Type*} [AddCommMonoid ι]
    {G₁ : ι → Submodule R M₁} {G₁' : ι → Submodule R N₁}
    {G₂ : ι → Submodule R M₂} {G₂' : ι → Submodule R N₂}
    {B₁ : M₁ →ₗ[R] N₁ →ₗ[R] R} {B₂ : M₂ →ₗ[R] N₂ →ₗ[R] R} {c₁ c₂ : ι}
    (h₁ : ∀ d₁ d₁', d₁ + d₁' ≠ c₁ → ∀ x ∈ G₁ d₁, ∀ y ∈ G₁' d₁', B₁ x y = 0)
    (h₂ : ∀ d₂ d₂', d₂ + d₂' ≠ c₂ → ∀ x ∈ G₂ d₂, ∀ y ∈ G₂' d₂', B₂ x y = 0)
    {d d' : ι} (hne : d + d' ≠ c₁ + c₂) {u : M₁ ⊗[R] M₂} {v : N₁ ⊗[R] N₂}
    (hu : u ∈ TensorProduct.sumGrade G₁ G₂ d) (hv : v ∈ TensorProduct.sumGrade G₁' G₂' d') :
    B₁.tmulBilin B₂ u v = 0 := by
  have hstep : (TensorProduct.sumGrade G₁ G₂ d).map ((B₁.tmulBilin B₂).flip v) ≤ ⊥ :=
    (TensorProduct.map_sumGrade_le_iff G₁ G₂ d _ _).mpr fun a₁ a₂ ha x₁ hx₁ x₂ hx₂ =>
      ((TensorProduct.map_sumGrade_le_iff G₁' G₂' d' (B₁.tmulBilin B₂ (x₁ ⊗ₜ[R] x₂)) ⊥).mpr
        fun b₁ b₂ hb y₁ hy₁ y₂ hy₂ => by
          rw [Submodule.mem_bot, LinearMap.tmulBilin_tmul]
          by_cases h1 : a₁ + b₁ = c₁
          · rw [h₂ a₂ b₂ (fun h2 => hne <| by
              calc d + d' = (a₁ + a₂) + (b₁ + b₂) := by rw [ha, hb]
                _ = (a₁ + b₁) + (a₂ + b₂) := add_add_add_comm a₁ a₂ b₁ b₂
                _ = c₁ + c₂ := by rw [h1, h2]) x₂ hx₂ y₂ hy₂, mul_zero]
          · rw [h₁ a₁ b₁ h1 x₁ hx₁ y₁ hy₁, zero_mul]) ⟨v, hv, rfl⟩
  simpa using hstep ⟨u, hu, rfl⟩

end BilinTensor

namespace JordanBlock

/-- Nilpotent Jordan normal form over an arbitrary `[DivisionRing K]`: every finite-dimensional
module with `D ^ n = 0` decomposes into `JordanBlock.shift K (d i)` blocks (`1 ≤ d i ≤ n`),
obtained by specializing `exists_graded_jordanDecomposition` to the trivial `ZMod 1`-grading. -/
theorem exists_jordanDecomposition {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]
    [Module.Finite K V] {D : Module.End K V} {n : ℕ} (hD : D ^ n = 0) :
    ∃ (m : ℕ) (d : Fin m → ℕ), (∀ i, 1 ≤ d i ∧ d i ≤ n) ∧
      ∃ e : V ≃ₗ[K] (∀ i : Fin m, Fin (d i) → K),
        e.toLinearMap ∘ₗ D = LinearMap.piMap (fun i => shift K (d i)) ∘ₗ e.toLinearMap := by
  have hG : DirectSum.IsInternal (fun _ : ZMod 1 => (⊤ : Submodule K V)) :=
    DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
      (fun a => by
        rw [disjoint_iff, top_inf_eq, iSup_eq_bot]
        intro j
        simp [Subsingleton.elim j a]) (by simp)
  obtain ⟨J⟩ :=
    exists_graded_jordanDecomposition (ι := ZMod 1) (δ := 0) ⟨hG, fun _ => le_top⟩ hD
  exact ⟨J.numBlocks, J.size, J.size_bounds, J.equiv, J.intertwine⟩

end JordanBlock

namespace Module.End

section IsotypicDecomposition

universe u
variable {K : Type u} [Field K]

/-- Isotypic Jordan decomposition `V ≃ₗ[K] ∀ c : Fin n, W c ⊗[K] (Fin (c.1 + 1) → K)` grouping
blocks of equal size `c.1 + 1` together. -/
theorem exists_isotypic_jordanDecomposition {V : Type*} [AddCommGroup V] [Module K V]
    [Module.Finite K V] {D : Module.End K V} {n : ℕ} (hD : D ^ n = 0) :
    ∃ (W : Fin n → Type u) (_ : ∀ c, AddCommGroup (W c)) (_ : ∀ c, Module K (W c))
      (_ : ∀ c, Module.Finite K (W c))
      (e : V ≃ₗ[K] ∀ c : Fin n, W c ⊗[K] (Fin (c.1 + 1) → K)),
      e.toLinearMap ∘ₗ D =
        LinearMap.piMap (fun c => (JordanBlock.shift K (c.1 + 1)).lTensor (W c)) ∘ₗ
          e.toLinearMap := by
  classical
  obtain ⟨m, d, hd, e₀, he₀⟩ := JordanBlock.exists_jordanDecomposition hD
  let W : Fin n → Type u := fun c => { i : Fin m // d i = c.1 + 1 } → K
  let eGroup : (∀ i : Fin m, Fin (d i) → K) ≃ₗ[K]
      ∀ c : Fin n, { i : Fin m // d i = c.1 + 1 } → (Fin (c.1 + 1) → K) :=
    { toFun := fun f c i j => f i.1 ⟨j.1, by omega⟩
      invFun := fun g i j => g ⟨d i - 1, by
          have := (hd i).1
          have := (hd i).2
          omega⟩
        ⟨i, by
          dsimp only
          have := (hd i).1
          omega⟩
        ⟨j.1, by
          dsimp only
          have := (hd i).1
          omega⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => funext fun _ => funext fun _ => rfl
      right_inv := fun g => funext fun c => funext fun i => funext fun j => by
        have hcong : ∀ (c₁ c₂ : Fin n), c₁ = c₂ →
            ∀ (x₁ : { i // d i = c₁.1 + 1 }) (x₂ : { i // d i = c₂.1 + 1 }), x₁.1 = x₂.1 →
            ∀ (j₁ : Fin (c₁.1 + 1)) (j₂ : Fin (c₂.1 + 1)), j₁.1 = j₂.1 →
            g c₁ x₁ j₁ = g c₂ x₂ j₂ := by
          rintro c₁ _ rfl ⟨a, _⟩ ⟨_, _⟩ rfl ⟨b, _⟩ ⟨_, _⟩ rfl
          rfl
        dsimp only
        exact hcong ⟨d i.1 - 1, by
            have := (hd i.1).1
            have := (hd i.1).2
            omega⟩ c (Fin.ext (show d i.1 - 1 = c.1 by
          have := i.2
          omega)) _ _ rfl _ _ rfl }
  let eBlock (c : Fin n) : (W c ⊗[K] (Fin (c.1 + 1) → K)) ≃ₗ[K]
      ({ i : Fin m // d i = c.1 + 1 } → (Fin (c.1 + 1) → K)) :=
    (TensorProduct.comm K (W c) _).trans
      (TensorProduct.piScalarRight K K (Fin (c.1 + 1) → K) { i : Fin m // d i = c.1 + 1 })
  let e := (e₀.trans eGroup).trans (LinearEquiv.piCongrRight fun c => (eBlock c).symm)
  have h1 : eGroup.toLinearMap ∘ₗ LinearMap.piMap (fun i => JordanBlock.shift K (d i)) =
      LinearMap.piMap (fun c => LinearMap.piMap fun _ => JordanBlock.shift K (c.1 + 1)) ∘ₗ
        eGroup.toLinearMap :=
    LinearMap.ext fun _ => funext fun _ => funext fun _ => funext fun _ => by
      simp [eGroup, JordanBlock.shift_apply]
  have h2 : ∀ c, (eBlock c).toLinearMap ∘ₗ (JordanBlock.shift K (c.1 + 1)).lTensor (W c) =
      LinearMap.piMap (fun _ => JordanBlock.shift K (c.1 + 1)) ∘ₗ (eBlock c).toLinearMap :=
    fun c => TensorProduct.ext' fun _ _ => funext fun _ => by
      simp [eBlock, W, TensorProduct.piScalarRight_apply]
  have h3 : (LinearEquiv.piCongrRight fun c => (eBlock c).symm).toLinearMap ∘ₗ
      LinearMap.piMap (fun c => LinearMap.piMap fun _ => JordanBlock.shift K (c.1 + 1)) =
      LinearMap.piMap (fun c => (JordanBlock.shift K (c.1 + 1)).lTensor (W c)) ∘ₗ
        (LinearEquiv.piCongrRight fun c => (eBlock c).symm).toLinearMap :=
    LinearMap.ext fun f => funext fun c =>
      LinearMap.congr_fun (symm_comp_eq_comp_symm (h2 c)) (f c)
  refine ⟨W, inferInstance, inferInstance, inferInstance, e, ?_⟩
  calc e.toLinearMap ∘ₗ D
      = (LinearEquiv.piCongrRight fun c => (eBlock c).symm).toLinearMap ∘ₗ
          (eGroup.toLinearMap ∘ₗ (e₀.toLinearMap ∘ₗ D)) := rfl
    _ = (LinearEquiv.piCongrRight fun c => (eBlock c).symm).toLinearMap ∘ₗ
          (eGroup.toLinearMap ∘ₗ LinearMap.piMap (fun i => JordanBlock.shift K (d i))) ∘ₗ
            e₀.toLinearMap := by rw [he₀, comp_assoc]
    _ = ((LinearEquiv.piCongrRight fun c => (eBlock c).symm).toLinearMap ∘ₗ
          LinearMap.piMap (fun c => LinearMap.piMap fun _ => JordanBlock.shift K (c.1 + 1))) ∘ₗ
          (eGroup.toLinearMap ∘ₗ e₀.toLinearMap) := by rw [h1, comp_assoc, comp_assoc]
    _ = _ := by
      rw [h3, comp_assoc]
      rfl

end IsotypicDecomposition

section PiTensorDist

variable {R ι₁ ι₂ : Type*} [CommRing R] [Finite ι₁] [Finite ι₂]
  {W₁ M₁ : ι₁ → Type*} {W₂ M₂ : ι₂ → Type*}
  [∀ i, AddCommGroup (W₁ i)] [∀ i, Module R (W₁ i)]
  [∀ i, AddCommGroup (M₁ i)] [∀ i, Module R (M₁ i)]
  [∀ j, AddCommGroup (W₂ j)] [∀ j, Module R (W₂ j)]
  [∀ j, AddCommGroup (M₂ j)] [∀ j, Module R (M₂ j)]

/-- Distributivity equivalence
`(∀ i, W₁ i ⊗ M₁ i) ⊗ (∀ j, W₂ j ⊗ M₂ j) ≃ₗ ∀ r, (W₁ r.1 ⊗ W₂ r.2) ⊗ (M₁ r.1 ⊗ M₂ r.2)`. -/
noncomputable def piTensorTensorEquiv :
    ((∀ i, W₁ i ⊗[R] M₁ i) ⊗[R] (∀ j, W₂ j ⊗[R] M₂ j)) ≃ₗ[R]
      ∀ r : ι₁ × ι₂, (W₁ r.1 ⊗[R] W₂ r.2) ⊗[R] (M₁ r.1 ⊗[R] M₂ r.2) := by
  classical
  letI := Fintype.ofFinite ι₁
  letI := Fintype.ofFinite ι₂
  let fwd := LinearMap.pi fun r : ι₁ × ι₂ =>
    (TensorProduct.tensorTensorTensorComm R (W₁ r.1) (M₁ r.1) (W₂ r.2) (M₂ r.2)).toLinearMap ∘ₗ
      TensorProduct.map (LinearMap.proj (R := R) (φ := fun i => W₁ i ⊗[R] M₁ i) r.1)
        (LinearMap.proj (R := R) (φ := fun j => W₂ j ⊗[R] M₂ j) r.2)
  let inv := ∑ r : ι₁ × ι₂,
    TensorProduct.map (LinearMap.single R (fun i => W₁ i ⊗[R] M₁ i) r.1)
        (LinearMap.single R (fun j => W₂ j ⊗[R] M₂ j) r.2) ∘ₗ
      (TensorProduct.tensorTensorTensorComm R (W₁ r.1) (M₁ r.1) (W₂ r.2)
        (M₂ r.2)).symm.toLinearMap ∘ₗ LinearMap.proj r
  refine LinearEquiv.ofLinearMap fwd inv ?_ ?_
  · refine LinearMap.pi_ext' fun r => ?_
    ext w₁ w₂ m₁ m₂ s
    let G (q : ι₁ × ι₂) := (W₁ q.1 ⊗[R] W₂ q.2) ⊗[R] (M₁ q.1 ⊗[R] M₂ q.2)
    change fwd (inv (LinearMap.single R G r ((w₁ ⊗ₜ[R] w₂) ⊗ₜ[R] (m₁ ⊗ₜ[R] m₂)))) s =
      LinearMap.single R G r ((w₁ ⊗ₜ[R] w₂) ⊗ₜ[R] (m₁ ⊗ₜ[R] m₂)) s
    simp only [fwd, inv, comp_apply, LinearMap.pi_apply, LinearMap.coe_sum, Finset.sum_apply,
      LinearMap.proj_apply, map_sum, LinearMap.single_apply, LinearEquiv.coe_toLinearMap]
    rw [Fintype.sum_eq_single r fun q hqr => by simp [Pi.single_eq_of_ne hqr]]
    rcases eq_or_ne s r with rfl | hsr
    · simp [Pi.single_eq_same]
    · rcases ne_or_eq s.1 r.1 with h1 | h1
      · simp [Pi.single_eq_of_ne h1, Pi.single_eq_of_ne hsr]
      · have h2 : s.2 ≠ r.2 := fun h2 => hsr (Prod.ext h1 h2)
        simp [Pi.single_eq_of_ne h2, Pi.single_eq_of_ne hsr]
  · refine TensorProduct.ext' fun f₁ f₂ => ?_
    simp only [fwd, inv, comp_apply, id_apply, LinearMap.coe_sum, Finset.sum_apply,
      LinearMap.proj_apply, LinearMap.pi_apply, LinearEquiv.coe_toLinearMap, TensorProduct.map_tmul,
      LinearEquiv.symm_apply_apply, LinearMap.single_apply, Fintype.sum_prod_type]
    simp_rw [← TensorProduct.tmul_sum, ← TensorProduct.sum_tmul, Finset.univ_sum_single]

@[simp]
theorem piTensorTensorEquiv_tmul (f₁ : ∀ i, W₁ i ⊗[R] M₁ i) (f₂ : ∀ j, W₂ j ⊗[R] M₂ j)
    (r : ι₁ × ι₂) :
    piTensorTensorEquiv (R := R) (f₁ ⊗ₜ[R] f₂) r =
      TensorProduct.tensorTensorTensorComm R (W₁ r.1) (M₁ r.1) (W₂ r.2) (M₂ r.2)
        (f₁ r.1 ⊗ₜ[R] f₂ r.2) := by
  simp [piTensorTensorEquiv]

theorem piTensorTensorEquiv_natural
    {W₁' M₁' : ι₁ → Type*} {W₂' M₂' : ι₂ → Type*}
    [∀ i, AddCommGroup (W₁' i)] [∀ i, Module R (W₁' i)]
    [∀ i, AddCommGroup (M₁' i)] [∀ i, Module R (M₁' i)]
    [∀ j, AddCommGroup (W₂' j)] [∀ j, Module R (W₂' j)]
    [∀ j, AddCommGroup (M₂' j)] [∀ j, Module R (M₂' j)]
    (f₁ : ∀ i, W₁ i →ₗ[R] W₁' i) (g₁ : ∀ i, M₁ i →ₗ[R] M₁' i)
    (f₂ : ∀ j, W₂ j →ₗ[R] W₂' j) (g₂ : ∀ j, M₂ j →ₗ[R] M₂' j) :
    (piTensorTensorEquiv (R := R) (W₁ := W₁') (M₁ := M₁') (W₂ := W₂') (M₂ := M₂')).toLinearMap ∘ₗ
        TensorProduct.map (LinearMap.piMap fun i => TensorProduct.map (f₁ i) (g₁ i))
          (LinearMap.piMap fun j => TensorProduct.map (f₂ j) (g₂ j)) =
      LinearMap.piMap (fun r : ι₁ × ι₂ =>
          TensorProduct.map (TensorProduct.map (f₁ r.1) (f₂ r.2))
            (TensorProduct.map (g₁ r.1) (g₂ r.2))) ∘ₗ
        (piTensorTensorEquiv (R := R)).toLinearMap :=
  TensorProduct.ext' fun a b => funext fun r => by
    simp only [comp_apply, LinearEquiv.coe_toLinearMap, TensorProduct.map_tmul,
      LinearMap.piMap, LinearMap.pi_apply, LinearMap.proj_apply, piTensorTensorEquiv_tmul]
    exact LinearMap.congr_fun (by ext w₁ m₁ w₂ m₂; simp :
      (TensorProduct.tensorTensorTensorComm R _ _ _ _).toLinearMap ∘ₗ
          TensorProduct.map (TensorProduct.map (f₁ r.1) (g₁ r.1))
            (TensorProduct.map (f₂ r.2) (g₂ r.2)) =
        TensorProduct.map (TensorProduct.map (f₁ r.1) (f₂ r.2))
            (TensorProduct.map (g₁ r.1) (g₂ r.2)) ∘ₗ
          (TensorProduct.tensorTensorTensorComm R _ _ _ _).toLinearMap) (a r.1 ⊗ₜ[R] b r.2)

theorem piTensorTensorEquiv_comp_groupTensor
    (D₁ : ∀ i, Module.End R (M₁ i)) (D₂ : ∀ j, Module.End R (M₂ j)) :
    (piTensorTensorEquiv (R := R) (W₁ := W₁) (W₂ := W₂)).toLinearMap ∘ₗ
        groupTensor (LinearMap.piMap fun i => (D₁ i).lTensor (W₁ i))
          (LinearMap.piMap fun j => (D₂ j).lTensor (W₂ j)) =
      LinearMap.piMap (fun r : ι₁ × ι₂ =>
          (groupTensor (D₁ r.1) (D₂ r.2)).lTensor (W₁ r.1 ⊗[R] W₂ r.2)) ∘ₗ
        (piTensorTensorEquiv (R := R)).toLinearMap :=
  TensorProduct.ext' fun a b => funext fun r => by
    have hcomm : (TensorProduct.tensorTensorTensorComm R _ _ _ _).toLinearMap ∘ₗ
        groupTensor ((D₁ r.1).lTensor (W₁ r.1)) ((D₂ r.2).lTensor (W₂ r.2)) =
        (groupTensor (D₁ r.1) (D₂ r.2)).lTensor (W₁ r.1 ⊗[R] W₂ r.2) ∘ₗ
          (TensorProduct.tensorTensorTensorComm R _ _ _ _).toLinearMap := by
      ext w₁ m₁ w₂ m₂
      simp [groupTensor, lieTensor]
    simpa [groupTensor, lieTensor, LinearMap.piMap, piTensorTensorEquiv_tmul] using
      LinearMap.congr_fun hcomm (a r.1 ⊗ₜ[R] b r.2)

end PiTensorDist

section IsotypicBottomLayer

variable {R : Type*} [CommRing R] {n : ℕ} {W : Fin n → Type*}
  [∀ c, AddCommGroup (W c)] [∀ c, Module R (W c)] [∀ c, Module.Free R (W c)]

theorem subsingleton_bottomLayer_lTensor_shift {M : Type*} [AddCommGroup M] [Module R M]
    [Module.Free R M] {d k : ℕ} (h : d = 0 ∨ k ≠ d - 1) :
    Subsingleton (BottomLayer ((JordanBlock.shift R d).lTensor M) k) :=
  have := JordanBlock.subsingleton_bottomLayer R h
  (BottomLayer.lTensorEquiv M (JordanBlock.shift R d) k).symm.subsingleton

/-- Canonical identification of the `c`-th bottom layer of an isotypic Jordan module with `W c`. -/
noncomputable def isotypicBottomLayerEquiv (c : Fin n) :
    W c ≃ₗ[R] BottomLayer
      (LinearMap.piMap fun k : Fin n => (JordanBlock.shift R (k.1 + 1)).lTensor (W k)) c.1 :=
  let D (k : Fin n) := (JordanBlock.shift R (k.1 + 1)).lTensor (W k)
  let F (k : Fin n) := BottomLayer (D k) c.1
  (((TensorProduct.rid R (W c)).symm.trans
      (TensorProduct.congr (LinearEquiv.refl R (W c))
        (JordanBlock.bottomLayerEquiv R (Nat.succ_pos c.1)).symm)).trans
      (BottomLayer.lTensorEquiv (W c) (JordanBlock.shift R (c.1 + 1)) c.1)).trans
    (((LinearEquiv.ofLinearMap (LinearMap.single R F c) (LinearMap.proj (R := R) (φ := F) c)
        (LinearMap.ext fun _ => funext fun k => by
          rcases eq_or_ne k c with rfl | hkc
          · simp
          · exact @Subsingleton.elim _
              (subsingleton_bottomLayer_lTensor_shift (Or.inr (by omega))) _ _)
        (LinearMap.ext fun _ => by simp)) : F c ≃ₗ[R] ∀ k, F k).trans
      (BottomLayer.piEquiv D c.1).symm)

theorem isotypicBottomLayerEquiv_natural (y : ∀ k : Fin n, Module.End R (W k)) (c : Fin n)
    (hcomm : ∀ k : Fin n, (y k).rTensor (Fin (k.1 + 1) → R) ∘ₗ
      (JordanBlock.shift R (k.1 + 1)).lTensor (W k) = _ :=
      fun _ => TensorProduct.ext' fun _ _ => by simp) :
    BottomLayer.map ((piMap_intertwine_iff _ _ _).mpr hcomm) c.1 ∘ₗ
        (isotypicBottomLayerEquiv (R := R) (W := W) c).toLinearMap =
      (isotypicBottomLayerEquiv (R := R) (W := W) c).toLinearMap ∘ₗ y c := by
  refine LinearMap.ext fun w => (BottomLayer.piEquiv _ c.1).injective <| funext fun k => ?_
  rcases eq_or_ne k c with rfl | hkc
  · have hnat := LinearMap.congr_fun (BottomLayer.lTensorEquiv_natural (y k)
        ((LinearMap.id_comp _).trans (LinearMap.comp_id _).symm :
          LinearMap.id ∘ₗ JordanBlock.shift R (k.1 + 1) = _) k.1)
      (w ⊗ₜ[R] (JordanBlock.bottomLayerEquiv R (Nat.succ_pos k.1)).symm 1)
    have hstep := congrFun (LinearMap.congr_fun (BottomLayer.piEquiv_natural hcomm k.1)
      (isotypicBottomLayerEquiv (R := R) k w)) k
    have hψ (u : W k) : BottomLayer.piEquiv _ k.1 (isotypicBottomLayerEquiv (R := R) k u) k =
        BottomLayer.lTensorEquiv (W k) (JordanBlock.shift R (k.1 + 1)) k.1
          (u ⊗ₜ[R] (JordanBlock.bottomLayerEquiv R (Nat.succ_pos k.1)).symm 1) := by
      simp only [isotypicBottomLayerEquiv, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply,
        TensorProduct.rid_symm_apply, TensorProduct.congr_tmul, LinearEquiv.refl_apply]
      exact Pi.single_eq_same k _
    simp only [comp_apply, LinearEquiv.coe_toLinearMap, TensorProduct.map_tmul,
      BottomLayer.map_id, LinearMap.id_apply, LinearMap.coe_piMap, Pi.map_apply] at hnat hstep ⊢
    exact hstep.trans (by rw [hψ]; exact hnat.trans (hψ _).symm)
  · exact @Subsingleton.elim _ (subsingleton_bottomLayer_lTensor_shift (Or.inr (by omega))) _ _

end IsotypicBottomLayer

end Module.End
