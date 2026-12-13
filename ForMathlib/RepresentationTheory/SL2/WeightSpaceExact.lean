/-
Copyright (c) 2026 Spin-Jordan Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ForMathlib.RepresentationTheory.SL2.PowerBidegree

/-!
# Exactness of Weight Spaces on `Dist(SL₂)` Homology and Right-Graded Tensor Splitting

1. `DistSl2.weightSpaceCongr` and `DistSl2.IsHom.restrictWeight`.
2. `DistSl2.Submodule.weightSpace_homology_equiv` (+ `_natural`) over `[Ring R]`: exactness of
   `weightSpace R (-) ν` on any `Dist(SL₂)` homology `ker μ ⧸ range δ`, with immediate
   specialization `weightSpace_homology_equiv_of_bot` (+ `_natural`).
3. `DistSl2.TensorProduct.weightProj_tmul_of_mem_right` and
   `DistSl2.TensorProduct.weightSpaceEquivPiOfRightEquiv` (+ `_natural`) over `[CommRing R]`:
   finite right-graded tensor weight-space splitting, instantiated as
   `DistSl2.weightSpaceTensorTrivialStdOneEquiv` (+ `_natural`).
-/

open scoped DirectSum TensorProduct

namespace DistSl2

/-- Canonical linear equivalence `weightSpace R M μ ≃ₗ[R] weightSpace R M ν` from `μ = ν`. -/
def weightSpaceCongr {R M : Type*} [Ring R] [AddCommGroup M] [Module R M] [DistSl2Module R M]
    {μ ν : ℤ} (h : μ = ν) : ↥(weightSpace R M μ) ≃ₗ[R] ↥(weightSpace R M ν) :=
  LinearEquiv.ofEq _ _ (congrArg (weightSpace R M) h)

section RestrictWeight

variable {R M N : Type*} [Ring R] [AddCommGroup M] [AddCommGroup N]
  [Module R M] [Module R N] [DistSl2Module R M] [DistSl2Module R N]

/-- Restriction of a `Dist(SL₂)`-homomorphism to the `ν`-weight spaces. -/
def IsHom.restrictWeight {f : M →ₗ[R] N} (hf : IsHom R f) (ν : ℤ) :
    ↥(weightSpace R M ν) →ₗ[R] ↥(weightSpace R N ν) :=
  f.restrict fun _ hv => hf.mapsTo_weightSpace hv

@[simp] theorem IsHom.restrictWeight_apply {f : M →ₗ[R] N} (hf : IsHom R f) (ν : ℤ)
    (x : ↥(weightSpace R M ν)) : (hf.restrictWeight ν x : N) = f x.1 := rfl

end RestrictWeight

/-! ### Section 1: Exactness of `weightSpace` on `Dist(SL₂)` Homology -/

section HomologyWeight

variable {R A B C : Type*} [Ring R] [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
  [Module R A] [Module R B] [Module R C]
  [DistSl2Module R A] [DistSl2Module R B] [DistSl2Module R C]

/-- Exactness of `weightSpace R (-) ν` on the homology `ker μ ⧸ range δ` of `IsHom` maps over any
`[Ring R]`. -/
noncomputable def Submodule.weightSpace_homology_equiv {δ : A →ₗ[R] B} {μ : B →ₗ[R] C}
    (hδ : IsHom R δ) (hμ : IsHom R μ) (ν : ℤ) :
    letI := Submodule.homologyDistSl2Module hδ hμ
    ↥(weightSpace R (↥(LinearMap.ker μ) ⧸ (LinearMap.range δ).submoduleOf (LinearMap.ker μ)) ν)
      ≃ₗ[R]
      ↥(LinearMap.ker (hμ.restrictWeight ν)) ⧸
        (LinearMap.range (hδ.restrictWeight ν)).submoduleOf
          (LinearMap.ker (hμ.restrictWeight ν)) := by
  letI := Submodule.homologyDistSl2Module hδ hμ
  let toW : ↥(LinearMap.ker (hμ.restrictWeight ν)) →ₗ[R]
      ↥(weightSpace R (↥(LinearMap.ker μ) ⧸ (LinearMap.range δ).submoduleOf _) ν) :=
    { toFun := fun b =>
        let hb : b.1.1 ∈ LinearMap.ker μ :=
          LinearMap.mem_ker.mpr (congrArg Subtype.val (LinearMap.mem_ker.mp b.2))
        ⟨_root_.Submodule.Quotient.mk ⟨b.1.1, hb⟩, ⟨⟨b.1.1, hb⟩, b.1.2, rfl⟩⟩
      map_add' := fun _ _ => Subtype.ext rfl
      map_smul' := fun _ _ => Subtype.ext rfl }
  let inv := _root_.Submodule.liftQ
    ((LinearMap.range (hδ.restrictWeight ν)).submoduleOf (LinearMap.ker (hμ.restrictWeight ν)))
    toW fun _ ⟨a, ha⟩ => LinearMap.mem_ker.mpr (Subtype.ext <|
      (_root_.Submodule.Quotient.mk_eq_zero _).mpr ⟨a.1, congrArg Subtype.val ha⟩)
  refine (LinearEquiv.ofBijective inv ⟨(injective_iff_map_eq_zero inv).mpr fun q hq => ?_,
    fun z => ?_⟩).symm
  · refine _root_.Submodule.Quotient.induction_on _ q (fun b hq => ?_) hq
    rcases (_root_.Submodule.Quotient.mk_eq_zero _).mp (congrArg Subtype.val hq) with ⟨a, ha⟩
    refine (_root_.Submodule.Quotient.mk_eq_zero _).mpr
      ⟨⟨weightProj R ν a, DistSl2.weightProj_mem ν a⟩, Subtype.ext ?_⟩
    have hp := LinearMap.congr_fun (hδ.map_weightProj ν) a
    simp only [LinearMap.comp_apply, ha, _root_.Submodule.coe_subtype,
      weightProj_apply_of_mem b.1.2] at hp
    exact hp
  · rcases z.2 with ⟨x, hx, hxq⟩
    exact ⟨_root_.Submodule.Quotient.mk ⟨⟨x.1, hx⟩, LinearMap.mem_ker.mpr
      (Subtype.ext (LinearMap.mem_ker.mp x.2))⟩, Subtype.ext hxq⟩

/-- Specialization of `weightSpace_homology_equiv` when weight `ν` vanishes in `A` and `C`. -/
noncomputable def Submodule.weightSpace_homology_equiv_of_bot
    {δ : A →ₗ[R] B} {μ : B →ₗ[R] C} (hδ : IsHom R δ) (hμ : IsHom R μ)
    {ν : ℤ} (hA : weightSpace R A ν = ⊥) (hC : weightSpace R C ν = ⊥) :
    letI := Submodule.homologyDistSl2Module hδ hμ
    ↥(weightSpace R (↥(LinearMap.ker μ) ⧸ (LinearMap.range δ).submoduleOf _) ν) ≃ₗ[R]
      ↥(weightSpace R B ν) :=
  (weightSpace_homology_equiv hδ hμ ν).trans
    ((_root_.Submodule.quotEquivOfEqBot
        ((LinearMap.range (hδ.restrictWeight ν)).submoduleOf (LinearMap.ker (hμ.restrictWeight ν)))
        (eq_bot_iff.mpr fun _ ⟨a, ha⟩ => Subtype.ext <| Subtype.ext <| by
          have ha0 : a.1 = 0 := (_root_.Submodule.mem_bot R).mp (hA ▸ a.2)
          simpa [ha0] using (congrArg Subtype.val ha).symm)).trans
      (LinearEquiv.ofTop (LinearMap.ker (hμ.restrictWeight ν)) (eq_top_iff.mpr fun b _ =>
        LinearMap.mem_ker.mpr <| Subtype.ext <|
          (_root_.Submodule.mem_bot R).mp (hC ▸ hμ.mapsTo_weightSpace b.2))))

section Naturality

variable {A₂ B₂ C₂ : Type*} [AddCommGroup A₂] [AddCommGroup B₂] [AddCommGroup C₂]
  [Module R A₂] [Module R B₂] [Module R C₂]
  [DistSl2Module R A₂] [DistSl2Module R B₂] [DistSl2Module R C₂]
  {δ₁ : A →ₗ[R] B} {μ₁ : B →ₗ[R] C} {δ₂ : A₂ →ₗ[R] B₂} {μ₂ : B₂ →ₗ[R] C₂}
  {hδ₁ : IsHom R δ₁} {hμ₁ : IsHom R μ₁} {hδ₂ : IsHom R δ₂} {hμ₂ : IsHom R μ₂} {ν : ℤ}
  {fA : A →ₗ[R] A₂} {fB : B →ₗ[R] B₂} {fC : C →ₗ[R] C₂}

/-- Weight-`ν` restriction of `Submodule.subquotientMapOfKerRange` for `hfB : IsHom R fB`. -/
def Submodule.homologyWeightMap (hfB : IsHom R fB) (hδf : fB ∘ₗ δ₁ = δ₂ ∘ₗ fA)
    (hμf : μ₂ ∘ₗ fB = fC ∘ₗ μ₁) :
    letI := Submodule.homologyDistSl2Module hδ₁ hμ₁
    letI := Submodule.homologyDistSl2Module hδ₂ hμ₂
    ↥(weightSpace R (↥(LinearMap.ker μ₁) ⧸ (LinearMap.range δ₁).submoduleOf _) ν) →ₗ[R]
      ↥(weightSpace R (↥(LinearMap.ker μ₂) ⧸ (LinearMap.range δ₂).submoduleOf _) ν) :=
  letI := Submodule.homologyDistSl2Module hδ₁ hμ₁
  letI := Submodule.homologyDistSl2Module hδ₂ hμ₂
  (_root_.Submodule.subquotientMapOfKerRange fB hμf hδf).restrict (p := weightSpace R _ ν)
    (q := weightSpace R _ ν) fun _ ⟨x, hx, hq⟩ => hq ▸ ⟨⟨fB x.1, LinearMap.mem_ker.mpr <| by
      rw [← LinearMap.comp_apply, hμf, LinearMap.comp_apply, LinearMap.mem_ker.mp x.2, map_zero]⟩,
      hfB.mapsTo_weightSpace hx, rfl⟩

theorem Submodule.weightSpace_homology_equiv_natural (hfB : IsHom R fB)
    (hδf : fB ∘ₗ δ₁ = δ₂ ∘ₗ fA) (hμf : μ₂ ∘ₗ fB = fC ∘ₗ μ₁) :
    (weightSpace_homology_equiv hδ₂ hμ₂ ν).toLinearMap ∘ₗ homologyWeightMap hfB hδf hμf =
      _root_.Submodule.subquotientMap (hfB.restrictWeight ν)
          (p := LinearMap.ker (hμ₁.restrictWeight ν))
          (q := LinearMap.range (hδ₁.restrictWeight ν))
          (p' := LinearMap.ker (hμ₂.restrictWeight ν))
          (q' := LinearMap.range (hδ₂.restrictWeight ν))
          (fun b hb => LinearMap.mem_ker.mpr <| Subtype.ext <| by
            have hb' : μ₁ b.1 = 0 := congrArg Subtype.val (LinearMap.mem_ker.mp hb)
            change μ₂ (fB b.1) = 0
            rw [← LinearMap.comp_apply, hμf, LinearMap.comp_apply, hb', map_zero])
          (fun b ⟨_, a, ha⟩ => ⟨⟨weightProj R ν (fA a.1), DistSl2.weightProj_mem ν _⟩,
            Subtype.ext <| by
            have ha' : δ₁ a.1 = b.1 := congrArg Subtype.val ha
            change δ₂ (weightProj R ν (fA a.1)) = fB b.1
            have h2 : δ₂ (fA a.1) = fB b.1 := by
              rw [← LinearMap.comp_apply, ← hδf, LinearMap.comp_apply, ha']
            simpa only [LinearMap.comp_apply, h2,
              weightProj_apply_of_mem (hfB.mapsTo_weightSpace b.2)] using
              LinearMap.congr_fun (hδ₂.map_weightProj ν) (fA a.1)⟩) ∘ₗ
        (weightSpace_homology_equiv hδ₁ hμ₁ ν).toLinearMap := by
  refine LinearMap.ext fun z => ?_
  obtain ⟨q, rfl⟩ := (weightSpace_homology_equiv hδ₁ hμ₁ ν).symm.surjective z
  refine _root_.Submodule.Quotient.induction_on _ q fun _ =>
    (weightSpace_homology_equiv hδ₂ hμ₂ ν).symm.injective <| by
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply,
        LinearEquiv.apply_symm_apply]
      exact Subtype.ext rfl

theorem Submodule.weightSpace_homology_equiv_of_bot_natural
    {hA₁ : weightSpace R A ν = ⊥} {hC₁ : weightSpace R C ν = ⊥}
    {hA₂ : weightSpace R A₂ ν = ⊥} {hC₂ : weightSpace R C₂ ν = ⊥}
    (hfB : IsHom R fB) (hδf : fB ∘ₗ δ₁ = δ₂ ∘ₗ fA) (hμf : μ₂ ∘ₗ fB = fC ∘ₗ μ₁) :
    (weightSpace_homology_equiv_of_bot hδ₂ hμ₂ hA₂ hC₂).toLinearMap ∘ₗ
        homologyWeightMap hfB hδf hμf =
      hfB.restrictWeight ν ∘ₗ (weightSpace_homology_equiv_of_bot hδ₁ hμ₁ hA₁ hC₁).toLinearMap :=
  LinearMap.ext fun z => by
    have hz := LinearMap.congr_fun (weightSpace_homology_equiv_natural (hδ₁ := hδ₁) (hμ₁ := hμ₁)
      (hδ₂ := hδ₂) (hμ₂ := hμ₂) (ν := ν) hfB hδf hμf) z
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at hz ⊢
    simp only [weightSpace_homology_equiv_of_bot, LinearEquiv.trans_apply, hz]
    exact _root_.Submodule.Quotient.induction_on _ (weightSpace_homology_equiv hδ₁ hμ₁ ν z) fun _ =>
      rfl

end Naturality
end HomologyWeight

/-! ### Section 2: Right-Graded Tensor Weight-Space Splitting -/

section RightGradedTensor

variable {R M₁ M₂ : Type*} [CommRing R] [AddCommGroup M₁] [AddCommGroup M₂]
  [Module R M₁] [Module R M₂] [DistSl2Module R M₁] [DistSl2Module R M₂]

/-- Weight projection on a pure tensor whose right factor is weight-homogeneous. -/
theorem TensorProduct.weightProj_tmul_of_mem_right {μ ν : ℤ} (x : M₁) {y : M₂}
    (hy : y ∈ weightSpace R M₂ ν) :
    weightProj R μ (x ⊗ₜ[R] y) = weightProj R (μ - ν) x ⊗ₜ[R] y := by
  classical
  conv_lhs => rw [← sum_support_weightProj (R := R) x]
  conv_rhs => rw [← sum_support_weightProj (R := R) x]
  rw [TensorProduct.sum_tmul, map_sum, map_sum, TensorProduct.sum_tmul]
  refine Finset.sum_congr rfl fun μ' _ => ?_
  have hw := TensorProduct.tmul_mem_weightSpace (weightProj_mem (R := R) μ' x) hy
  rcases eq_or_ne μ' (μ - ν) with rfl | hne
  · rw [weightProj_apply_of_mem (weightProj_mem _ x),
      weightProj_apply_of_mem (by simpa [sub_add_cancel] using hw)]
  · rw [weightProj_apply_of_ne (Ne.symm hne) (weightProj_mem _ x), TensorProduct.zero_tmul,
      weightProj_apply_of_ne (by omega) hw]

section PiRight

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {G : ι → Type*}
  [∀ i, AddCommGroup (G i)] [∀ i, Module R (G i)]
  (e₂ : M₂ ≃ₗ[R] ∀ i : ι, G i) (wt : ι → ℤ)
  (hwt : ∀ i g, e₂.symm (Pi.single i g) ∈ weightSpace R M₂ (wt i))

/-- General `[CommRing R]` weight-space splitting of `M₁ ⊗[R] M₂` whenever `M₂` decomposes into a
finite product of weight-homogeneous pieces `e₂ : M₂ ≃ₗ[R] ∀ i : ι, G i`. -/
noncomputable def TensorProduct.weightSpaceEquivPiOfRightEquiv (μ : ℤ) :
    ↥(weightSpace R (M₁ ⊗[R] M₂) μ) ≃ₗ[R]
      ∀ i : ι, ↥(weightSpace R M₁ (μ - wt i)) ⊗[R] G i := by
  let fwd := LinearMap.pi fun i =>
    TensorProduct.map ((weightProj R (μ - wt i)).codRestrict _ (weightProj_mem _))
      ((LinearMap.proj i).comp e₂.toLinearMap) ∘ₗ (weightSpace R (M₁ ⊗[R] M₂) μ).subtype
  let emb (i : ι) := TensorProduct.map (weightSpace R M₁ (μ - wt i)).subtype
    (e₂.symm.toLinearMap.comp (LinearMap.single R G i))
  have hemb : ∀ i z, emb i z ∈ weightSpace R (M₁ ⊗[R] M₂) μ := fun i z =>
    TensorProduct.inductionOn z
      (fun x g => by
        simpa [emb, sub_add_cancel] using TensorProduct.tmul_mem_weightSpace x.2 (hwt i g))
      (fun _ _ h₁ h₂ => by rw [map_add]; exact add_mem h₁ h₂)
  let inv := ∑ i : ι, ((emb i).codRestrict _ (hemb i)) ∘ₗ LinearMap.proj i
  refine LinearEquiv.ofLinearMap fwd inv (LinearMap.ext fun f => funext fun j => ?_)
    (LinearMap.ext fun z => Subtype.ext ?_)
  · simp only [LinearMap.comp_apply, LinearMap.id_apply, fwd, inv, LinearMap.pi_apply,
      LinearMap.sum_apply, map_sum, _root_.Submodule.coe_subtype,
      LinearMap.codRestrict_apply, LinearMap.proj_apply]
    rw [Finset.sum_eq_single j]
    · exact TensorProduct.inductionOn (f j)
        (fun x _ => by
          simp only [emb, TensorProduct.map_tmul, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
            LinearMap.single_apply, LinearEquiv.apply_symm_apply, LinearMap.proj_apply,
            Pi.single_eq_same, _root_.Submodule.coe_subtype]
          exact congrArg (· ⊗ₜ[R] _) (Subtype.ext (weightProj_apply_of_mem x.2)))
        (fun _ _ h₁ h₂ => by simp only [map_add, h₁, h₂])
    · exact fun i _ hij => TensorProduct.inductionOn (f i)
        (fun _ _ => by simp [emb, Pi.single_eq_of_ne hij.symm])
        (fun _ _ h₁ h₂ => by simp only [map_add, h₁, h₂, add_zero])
    · exact fun hnot => absurd (Finset.mem_univ j) hnot
  · have hproj : (∑ i : ι, emb i ∘ₗ TensorProduct.map
        ((weightProj R (μ - wt i)).codRestrict _ (weightProj_mem _))
        ((LinearMap.proj i).comp e₂.toLinearMap)) = weightProj R (M := M₁ ⊗[R] M₂) μ :=
      TensorProduct.ext' fun x y => by
        simp only [LinearMap.sum_apply, LinearMap.comp_apply, TensorProduct.map_tmul, emb,
          LinearMap.codRestrict_apply, _root_.Submodule.coe_subtype, LinearMap.proj_apply,
          LinearEquiv.coe_toLinearMap, LinearMap.single_apply]
        conv_rhs =>
          rw [← e₂.symm_apply_apply y, ← Finset.univ_sum_single (e₂ y), map_sum,
            TensorProduct.tmul_sum, map_sum]
        exact Finset.sum_congr rfl fun i _ =>
          (TensorProduct.weightProj_tmul_of_mem_right x (hwt i (e₂ y i))).symm
    simpa only [LinearMap.comp_apply, LinearMap.id_apply, fwd, inv, LinearMap.sum_apply,
      LinearMap.pi_apply, _root_.Submodule.coe_sum, LinearMap.codRestrict_apply,
      LinearMap.proj_apply, _root_.Submodule.coe_subtype, weightProj_apply_of_mem z.2] using
      LinearMap.congr_fun hproj z.1

@[simp] theorem TensorProduct.weightSpaceEquivPiOfRightEquiv_symm_coe (μ : ℤ)
    (u : ∀ i : ι, ↥(weightSpace R M₁ (μ - wt i)) ⊗[R] G i) :
    ((weightSpaceEquivPiOfRightEquiv e₂ wt hwt μ).symm u : M₁ ⊗[R] M₂) =
      ∑ i : ι, TensorProduct.map (weightSpace R M₁ (μ - wt i)).subtype
        (e₂.symm.toLinearMap.comp (LinearMap.single R G i)) (u i) := by
  simp [weightSpaceEquivPiOfRightEquiv, LinearMap.sum_apply]

end PiRight

theorem TensorProduct.weightSpaceEquivPiOfRightEquiv_natural
    {N₁ N₂ ι : Type*} [Fintype ι] [DecidableEq ι]
    [AddCommGroup N₁] [AddCommGroup N₂] [Module R N₁] [Module R N₂]
    [DistSl2Module R N₁] [DistSl2Module R N₂]
    {G G' : ι → Type*} [∀ i, AddCommGroup (G i)] [∀ i, Module R (G i)]
    [∀ i, AddCommGroup (G' i)] [∀ i, Module R (G' i)]
    {e₂ : M₂ ≃ₗ[R] ∀ i : ι, G i} {e₂' : N₂ ≃ₗ[R] ∀ i : ι, G' i} {wt : ι → ℤ}
    {hwt : ∀ i g, e₂.symm (Pi.single i g) ∈ weightSpace R M₂ (wt i)}
    {hwt' : ∀ i g, e₂'.symm (Pi.single i g) ∈ weightSpace R N₂ (wt i)} {μ : ℤ}
    {f₁ : M₁ →ₗ[R] N₁} {f₂ : M₂ →ₗ[R] N₂} (hf₁ : IsHom R f₁) (hf₂ : IsHom R f₂)
    (hG : ∀ i, G i →ₗ[R] G' i)
    (he : ∀ i g, f₂ (e₂.symm (Pi.single i g)) = e₂'.symm (Pi.single i (hG i g))) :
    (weightSpaceEquivPiOfRightEquiv e₂' wt hwt' μ).toLinearMap ∘ₗ
        (TensorProduct.map_isHom hf₁ hf₂).restrictWeight μ =
      LinearMap.piMap (fun i => TensorProduct.map (hf₁.restrictWeight (μ - wt i)) (hG i)) ∘ₗ
        (weightSpaceEquivPiOfRightEquiv e₂ wt hwt μ).toLinearMap := by
  refine LinearMap.ext fun z => ?_
  obtain ⟨u, rfl⟩ := (weightSpaceEquivPiOfRightEquiv e₂ wt hwt μ).symm.surjective z
  apply (weightSpaceEquivPiOfRightEquiv e₂' wt hwt' μ).symm.injective
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply,
    LinearEquiv.apply_symm_apply]
  refine Subtype.ext ?_
  simp only [IsHom.restrictWeight_apply, weightSpaceEquivPiOfRightEquiv_symm_coe, map_sum,
    LinearMap.piMap, LinearMap.pi_apply, LinearMap.comp_apply, LinearMap.proj_apply]
  refine Finset.sum_congr rfl fun i _ =>
    TensorProduct.inductionOn (u i) (fun _ _ => by simp [he])
      (fun _ _ h₁ h₂ => by simp only [map_add, h₁, h₂])

/-- Weight-graded `Fin 2 → V` presentation of `Trivial V ⊗[R] L(1)`. -/
noncomputable def trivialTensorStdOneFinEquiv (R V : Type*) [CommRing R] [AddCommGroup V]
    [Module R V] : (Trivial V ⊗[R] StandardModule R 1) ≃ₗ[R] Fin 2 → V :=
  (trivialTensorStdOneEquiv R V).trans (LinearEquiv.piFinTwo R (fun _ : Fin 2 => V)).symm

theorem trivialTensorStdOneFinEquiv_symm_single_mem {V : Type*} [AddCommGroup V] [Module R V]
    (k : Fin 2) (v : V) :
    (trivialTensorStdOneFinEquiv R V).symm (Pi.single k v) ∈
      weightSpace R (Trivial V ⊗[R] StandardModule R 1) (1 - 2 * (k.1 : ℤ)) := by
  have h := trivialTensorStdOneEquiv_symm_mem_weightSpace (R := R) v k
  fin_cases k <;> simpa [trivialTensorStdOneFinEquiv, LinearEquiv.piFinTwo] using h

/-- Weight-`μ` splitting of `M₁ ⊗[R] (Trivial V ⊗[R] L(1))` into
`(M₁)_{μ - 1} ⊗[R] V × (M₁)_{μ + 1} ⊗[R] V`. -/
noncomputable def weightSpaceTensorTrivialStdOneEquiv {V : Type*} [AddCommGroup V] [Module R V]
    (μ : ℤ) :
    ↥(weightSpace R (M₁ ⊗[R] (Trivial V ⊗[R] StandardModule R 1)) μ) ≃ₗ[R]
      (↥(weightSpace R M₁ (μ - 1)) ⊗[R] V) × (↥(weightSpace R M₁ (μ + 1)) ⊗[R] V) :=
  ((TensorProduct.weightSpaceEquivPiOfRightEquiv (trivialTensorStdOneFinEquiv R V)
      (fun k : Fin 2 => 1 - 2 * (k.1 : ℤ)) (trivialTensorStdOneFinEquiv_symm_single_mem (R := R))
      μ).trans (LinearEquiv.piFinTwo R _)).trans
    (LinearEquiv.prodCongr (.refl R _)
      (TensorProduct.congr (weightSpaceCongr (by simp only [Fin.val_one]; ring)) (.refl R V)))

theorem weightSpaceTensorTrivialStdOneEquiv_natural {V W N₁ : Type*}
    [AddCommGroup V] [AddCommGroup W] [AddCommGroup N₁] [Module R V] [Module R W] [Module R N₁]
    [DistSl2Module R N₁] {f : M₁ →ₗ[R] N₁} (hf : IsHom R f) (g : V →ₗ[R] W) (μ : ℤ) :
    (weightSpaceTensorTrivialStdOneEquiv (R := R) (M₁ := N₁) (V := W) μ).toLinearMap ∘ₗ
        (TensorProduct.map_isHom hf (TensorProduct.map_isHom (Trivial.map_isHom g)
          (IsHom.id (M := StandardModule R 1)))).restrictWeight μ =
      LinearMap.prodMap
          (TensorProduct.map (hf.restrictWeight (μ - 1)) g)
          (TensorProduct.map (hf.restrictWeight (μ + 1)) g) ∘ₗ
        (weightSpaceTensorTrivialStdOneEquiv (R := R) (M₁ := M₁) (V := V) μ).toLinearMap := by
  have hnat := TensorProduct.weightSpaceEquivPiOfRightEquiv_natural (R := R) (M₁ := M₁) (N₁ := N₁)
    (e₂ := trivialTensorStdOneFinEquiv R V) (e₂' := trivialTensorStdOneFinEquiv R W)
    (wt := fun k : Fin 2 => 1 - 2 * (k.1 : ℤ))
    (hwt := trivialTensorStdOneFinEquiv_symm_single_mem (R := R))
    (hwt' := trivialTensorStdOneFinEquiv_symm_single_mem (R := R)) (μ := μ)
    (f₂ := TensorProduct.map (Trivial.map R g) LinearMap.id)
    hf (TensorProduct.map_isHom (Trivial.map_isHom g) IsHom.id) (fun _ => g)
    fun k v => (trivialTensorStdOneEquiv R W).injective <| by
      have hr := LinearMap.congr_fun (trivialTensorStdOneEquiv_rTensor g)
        ((trivialTensorStdOneEquiv R V).symm
          ((LinearEquiv.piFinTwo R (fun _ => V)) (Pi.single k v)))
      fin_cases k <;> simpa [trivialTensorStdOneFinEquiv, LinearEquiv.piFinTwo, LinearMap.rTensor]
        using hr
  refine LinearMap.ext fun z => ?_
  have hz := LinearMap.congr_fun hnat z
  have hz0 := congrFun hz 0
  have hz1 := congrFun hz 1
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at hz0 hz1 ⊢
  simp only [weightSpaceTensorTrivialStdOneEquiv, LinearEquiv.trans_apply,
    LinearEquiv.piFinTwo_apply, LinearEquiv.prodCongr_apply, LinearMap.prodMap_apply,
    LinearEquiv.refl_apply]
  refine Prod.ext hz0 ?_
  dsimp only
  rw [hz1]
  have h1 : (TensorProduct.congr (weightSpaceCongr (by simp only [Fin.val_one]; ring))
        (LinearEquiv.refl R W)).toLinearMap ∘ₗ
      TensorProduct.map (hf.restrictWeight (μ - (1 - 2 * ((1 : Fin 2).1 : ℤ)))) g =
    TensorProduct.map (hf.restrictWeight (μ + 1)) g ∘ₗ
      (TensorProduct.congr (weightSpaceCongr (by simp only [Fin.val_one]; ring))
        (LinearEquiv.refl R V)).toLinearMap :=
    TensorProduct.ext' fun _ _ => rfl
  exact LinearMap.congr_fun h1 _

end RightGradedTensor

section StdOneEmbeddings

variable (R V : Type*) [CommRing R] [AddCommGroup V] [Module R V]

/-- Positive-weight (`+1`) embedding `V →ₗ[R] Trivial V ⊗ L(1)`, `v ↦ (v, 0)`. -/
noncomputable def stdOneInl : V →ₗ[R] Trivial V ⊗[R] StandardModule R 1 :=
  (trivialTensorStdOneEquiv R V).symm.toLinearMap ∘ₗ LinearMap.inl R V V

/-- Negative-weight (`-1`) embedding `V →ₗ[R] Trivial V ⊗ L(1)`, `v ↦ (0, v)`. -/
noncomputable def stdOneInr : V →ₗ[R] Trivial V ⊗[R] StandardModule R 1 :=
  (trivialTensorStdOneEquiv R V).symm.toLinearMap ∘ₗ LinearMap.inr R V V

variable {R V}

theorem stdOneInl_eq_tmul (v : V) :
    stdOneInl R V v = Trivial.equiv R V v ⊗ₜ[R] StandardModule.single R 1 0 1 :=
  (trivialTensorStdOneEquiv R V).injective <| by
    rw [stdOneInl, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearMap.inl_apply,
      LinearEquiv.apply_symm_apply]
    simp [trivialTensorStdOneEquiv, Module.End.tensorFinTwoEquivProd, StandardModule.equiv_single]

theorem stdOneInr_eq_tmul (v : V) :
    stdOneInr R V v = Trivial.equiv R V v ⊗ₜ[R] StandardModule.single R 1 1 1 :=
  (trivialTensorStdOneEquiv R V).injective <| by
    rw [stdOneInr, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearMap.inr_apply,
      LinearEquiv.apply_symm_apply]
    simp [trivialTensorStdOneEquiv, Module.End.tensorFinTwoEquivProd, StandardModule.equiv_single]

@[simp] theorem E_one_stdOneInl (v : V) : E R 1 (stdOneInl R V v) = 0 := by
  rw [stdOneInl_eq_tmul, TensorProduct.E_tmul, Finset.Nat.sum_antidiagonal_succ]
  simp [Trivial.hasWeightBound.E_eq_zero Nat.one_pos, StandardModule.E_single]

@[simp] theorem E_one_stdOneInr (v : V) : E R 1 (stdOneInr R V v) = stdOneInl R V v := by
  rw [stdOneInr_eq_tmul, stdOneInl_eq_tmul, TensorProduct.E_tmul, Finset.Nat.sum_antidiagonal_succ]
  simp [Trivial.hasWeightBound.E_eq_zero Nat.one_pos, StandardModule.E_single]

@[simp] theorem F_one_stdOneInl (v : V) : F R 1 (stdOneInl R V v) = stdOneInr R V v := by
  rw [stdOneInl_eq_tmul, stdOneInr_eq_tmul, TensorProduct.F_tmul, Finset.Nat.sum_antidiagonal_succ]
  simp [Trivial.hasWeightBound.F_eq_zero Nat.one_pos, StandardModule.F_single]

@[simp] theorem F_one_stdOneInr (v : V) : F R 1 (stdOneInr R V v) = 0 := by
  rw [stdOneInr_eq_tmul, TensorProduct.F_tmul, Finset.Nat.sum_antidiagonal_succ]
  simp [Trivial.hasWeightBound.F_eq_zero Nat.one_pos, StandardModule.F_single]

/-- Explicit underlying element of `(weightSpaceTensorTrivialStdOneEquiv μ).symm (x, y)`. -/
@[simp] theorem weightSpaceTensorTrivialStdOneEquiv_symm_coe {M₁ : Type*} [AddCommGroup M₁]
    [Module R M₁] [DistSl2Module R M₁] (μ : ℤ)
    (x : ↥(weightSpace R M₁ (μ - 1)) ⊗[R] V) (y : ↥(weightSpace R M₁ (μ + 1)) ⊗[R] V) :
    ((weightSpaceTensorTrivialStdOneEquiv (R := R) (M₁ := M₁) (V := V) μ).symm (x, y) :
        M₁ ⊗[R] (Trivial V ⊗[R] StandardModule R 1)) =
      TensorProduct.map (weightSpace R M₁ (μ - 1)).subtype (stdOneInl R V) x +
        TensorProduct.map (weightSpace R M₁ (μ + 1)).subtype (stdOneInr R V) y := by
  have h0 : (trivialTensorStdOneFinEquiv R V).symm.toLinearMap ∘ₗ
      LinearMap.single R (fun _ : Fin 2 => V) 0 = stdOneInl R V :=
    LinearMap.ext fun v => by simp [trivialTensorStdOneFinEquiv, stdOneInl, LinearEquiv.piFinTwo]
  have h1 : (trivialTensorStdOneFinEquiv R V).symm.toLinearMap ∘ₗ
      LinearMap.single R (fun _ : Fin 2 => V) 1 = stdOneInr R V :=
    LinearMap.ext fun v => by simp [trivialTensorStdOneFinEquiv, stdOneInr, LinearEquiv.piFinTwo]
  have h2 : (weightSpace R M₁ (μ - (1 - 2 * ((1 : Fin 2).1 : ℤ)))).subtype ∘ₗ
      (weightSpaceCongr (M := M₁) (by simp only [Fin.val_one]; ring)).symm.toLinearMap =
      (weightSpace R M₁ (μ + 1)).subtype := LinearMap.ext fun _ => rfl
  simp only [weightSpaceTensorTrivialStdOneEquiv, LinearEquiv.symm_trans_apply,
    LinearEquiv.prodCongr_symm, LinearEquiv.prodCongr_apply, LinearEquiv.refl_symm,
    LinearEquiv.piFinTwo_symm_apply, TensorProduct.weightSpaceEquivPiOfRightEquiv_symm_coe,
    Fin.sum_univ_two, Fin.cons_zero, Fin.cons_one, h0, h1, TensorProduct.congr_symm]
  congr 1
  change (TensorProduct.map (weightSpace R M₁ (μ - (1 - 2 * ((1 : Fin 2).1 : ℤ)))).subtype
      (stdOneInr R V) ∘ₗ TensorProduct.map
        (weightSpaceCongr (M := M₁) (by simp only [Fin.val_one]; ring)).symm.toLinearMap
        LinearMap.id) y = _
  rw [← TensorProduct.map_comp, LinearMap.comp_id, h2]

/-- General `[CommRing R]` raising formula for `E R 1` on `⋀[R]^(m + 1) (Trivial V ⊗ L(1))`
(no `Module.Free`, `Module.Finite`, or volume form required). -/
theorem exteriorPower.E_one_wedgeRight_stdOneInl_stdOneInr (m : ℕ) (v : V) :
    E R 1 ∘ₗ _root_.ExteriorAlgebra.wedgeRight R _ (m + 1) ∘ₗ
        (TensorProduct.mk R _ _).flip (stdOneInr R V v) ∘ₗ
        _root_.exteriorPower.map m (stdOneInl R V) =
      _root_.exteriorPower.map (m + 1) (stdOneInl R V) ∘ₗ
        _root_.ExteriorAlgebra.wedgeRight R V (m + 1) ∘ₗ (TensorProduct.mk R _ V).flip v := by
  refine _root_.exteriorPower.linearMap_ext (AlternatingMap.ext fun x => ?_)
  simp only [LinearMap.compAlternatingMap_apply, LinearMap.comp_apply, LinearMap.flip_apply,
    TensorProduct.mk_apply, _root_.exteriorPower.map_apply_ιMulti,
    _root_.ExteriorAlgebra.wedgeRight_ιMulti]
  rw [← _root_.exteriorPower.fromTensorPower_tprod, ← LinearMap.comp_apply,
    ← (exteriorPower.fromTensorPower_isHom (m + 1)).map_E 1, LinearMap.comp_apply,
    PiTensorProduct.E_one_eq_deriv, PiTensorProduct.deriv_tprod, map_sum,
    Finset.sum_eq_single (Fin.last m)]
  · simp only [_root_.exteriorPower.fromTensorPower_tprod, Fin.snoc_last, E_one_stdOneInr]
    change _ = _root_.exteriorPower.map (m + 1) (stdOneInl R V)
      (_root_.ExteriorAlgebra.wedgeRight R V (m + 1) (_root_.exteriorPower.ιMulti R m x ⊗ₜ[R] v))
    rw [_root_.ExteriorAlgebra.wedgeRight_ιMulti R m, _root_.exteriorPower.map_apply_ιMulti]
    exact congrArg (_root_.exteriorPower.ιMulti R (m + 1)) <| funext <|
      Fin.lastCases (by simp) fun j => by simp [Fin.castSucc_ne_last]
  · intro i _ hi
    obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.mpr hi
    simp only [Fin.snoc_castSucc, Function.comp_apply, E_one_stdOneInl,
      _root_.exteriorPower.fromTensorPower_tprod]
    exact AlternatingMap.map_coord_zero _ j.castSucc (Function.update_self _ _ _)
  · exact fun h => absurd (Finset.mem_univ _) h

/-- General `[CommRing R]` lowering formula for `F R 1` on `⋀[R]^(m + 1) (Trivial V ⊗ L(1))`
(no `Module.Free`, `Module.Finite`, or volume form required). -/
theorem exteriorPower.F_one_map_stdOneInl (m : ℕ) :
    F R 1 ∘ₗ _root_.exteriorPower.map (m + 1) (stdOneInl R V) =
      _root_.ExteriorAlgebra.wedgeRight R _ (m + 1) ∘ₗ
        TensorProduct.map (_root_.exteriorPower.map m (stdOneInl R V)) (stdOneInr R V) ∘ₗ
        _root_.ExteriorAlgebra.codiff R V (m + 1) := by
  refine _root_.exteriorPower.linearMap_ext (AlternatingMap.ext fun x => ?_)
  simp only [LinearMap.compAlternatingMap_apply, LinearMap.comp_apply,
    _root_.exteriorPower.map_apply_ιMulti]
  rw [_root_.ExteriorAlgebra.codiff_ιMulti R m x]
  simp only [map_sum, map_smul, TensorProduct.map_tmul, _root_.exteriorPower.map_apply_ιMulti,
    _root_.ExteriorAlgebra.wedgeRight_ιMulti]
  rw [← _root_.exteriorPower.fromTensorPower_tprod, ← LinearMap.comp_apply,
    ← (exteriorPower.fromTensorPower_isHom (m + 1)).map_F 1, LinearMap.comp_apply,
    PiTensorProduct.F_one_eq_deriv, PiTensorProduct.deriv_tprod, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  let f : Fin (m + 1) → Trivial V ⊗[R] StandardModule R 1 :=
    Function.update (stdOneInl R V ∘ x) i (stdOneInr R V (x i))
  have hcomp : Fin.snoc (stdOneInl R V ∘ x ∘ i.succAbove) (stdOneInr R V (x i)) =
      f ∘ _root_.exteriorPower.insertLastPerm i :=
    funext <| Fin.lastCases (by simp [f]) fun j => by simp [f]
  rw [_root_.exteriorPower.fromTensorPower_tprod, hcomp, AlternatingMap.map_perm,
    Units.smul_def, ← Int.cast_smul_eq_zsmul R, _root_.exteriorPower.coe_sign_insertLastPerm R i,
    smul_smul, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_smul]
  simp [f]

end StdOneEmbeddings

end DistSl2
