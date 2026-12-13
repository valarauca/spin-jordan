/-
Copyright (c) 2026 Spin-Jordan Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ForMathlib.RepresentationTheory.SL2.GradedPower
import ForMathlib.RepresentationTheory.Symmetric.ExteriorCoinvariants

/-!
# `Dist(SL₂)`-Module Structures on `tensorDistrib` and Tensor-Product Coinvariants

1. `DistSl2.PiTensorProduct.tensorDistrib_isHom`: `PiTensorProduct.tensorDistrib` is a `Dist(SL₂)`-
   module isomorphism over an arbitrary `[CommRing R]`.
2. `DistSl2.rTensorDistSl2Module`, `DistSl2.distSl2ModuleCoinvariantsTprod`,
   `DistSl2.instDistSl2ModuleCoinvariantsReindexTprod`, and `DistSl2.coinvariantsTprod_map_isHom`:
   canonical `Dist(SL₂)`-module structure on `Representation.Coinvariants (ρM.tprod ρU)` for an
   arbitrary `G`-representation `ρU`, functorial in `IsHom` maps on `M` and arbitrary intertwiners
   on `U`.
3. `DistSl2.coinvariantsTprodCharTwistEquiv_isHom`: `Dist(SL₂)`-equivariance of
   `Representation.Coinvariants.tprodCharTwistEquiv`.
-/

open LinearMap Module Module.End
open scoped DirectSum TensorProduct

namespace DistSl2

section TensorDistribHom

variable {R ι : Type*} [CommRing R] [Fintype ι] {M₁ M₂ : ι → Type*}
  [∀ i, AddCommGroup (M₁ i)] [∀ i, Module R (M₁ i)] [∀ i, DistSl2Module R (M₁ i)]
  [∀ i, AddCommGroup (M₂ i)] [∀ i, Module R (M₂ i)] [∀ i, DistSl2Module R (M₂ i)]

theorem PiTensorProduct.tensorDistrib_isHom :
    IsHom R (PiTensorProduct.tensorDistrib R M₁ M₂).toLinearMap := by
  classical
  have hOp {T₁ : ∀ i, ℕ → Module.End R (M₁ i)} {T₂ : ∀ i, ℕ → Module.End R (M₂ i)}
      {T₁₂ : ∀ i, ℕ → Module.End R (M₁ i ⊗[R] M₂ i)}
      {TT : ℕ → Module.End R ((⨂[R] i, M₁ i) ⊗[R] (⨂[R] i, M₂ i))}
      (h12 : ∀ i k u v, T₁₂ i k (u ⊗ₜ[R] v) =
        ∑ pq ∈ Finset.antidiagonal k, T₁ i pq.1 u ⊗ₜ[R] T₂ i pq.2 v)
      (hTT : ∀ r u v, TT r (u ⊗ₜ[R] v) =
        ∑ pq ∈ Finset.antidiagonal r, piOp T₁ pq.1 u ⊗ₜ[R] piOp T₂ pq.2 v)
      (r : ℕ) :
      (PiTensorProduct.tensorDistrib R M₁ M₂).toLinearMap ∘ₗ piOp T₁₂ r =
        TT r ∘ₗ (PiTensorProduct.tensorDistrib R M₁ M₂).toLinearMap :=
    PiTensorProduct.tensorDistrib_ext R fun x y => by
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
        PiTensorProduct.tensorDistrib_tprod, hTT, piOp, LinearMap.sum_apply,
        PiTensorProduct.map_tprod, map_sum]
      simp_rw [TensorProduct.sum_tmul, TensorProduct.tmul_sum, h12,
        (PiTensorProduct.tprod R).map_sum_finset, map_sum, PiTensorProduct.tensorDistrib_tprod]
      rw [Finset.sum_sigma', Finset.sum_sigma', Finset.sum_sigma']
      refine Finset.sum_nbij'
        (fun s => ⟨⟨(∑ i, (s.2 i).1, ∑ i, (s.2 i).2),
            Finsupp.equivFunOnFinite.symm fun i => (s.2 i).1⟩,
          Finsupp.equivFunOnFinite.symm fun i => (s.2 i).2⟩)
        (fun t => ⟨t.1.2 + t.2, fun i => (t.1.2 i, t.2 i)⟩)
        (fun s hs => by
          rcases Finset.mem_sigma.mp hs with ⟨ha, hf⟩
          have hpair : ∀ i, (s.2 i).1 + (s.2 i).2 = s.1 i := fun i =>
            Finset.mem_antidiagonal.mp (Fintype.mem_piFinset.mp hf i)
          simp only [Finset.mem_sigma, Finset.mem_antidiagonal, Finset.mem_finsuppAntidiag,
            Finset.subset_univ, and_true, Finsupp.equivFunOnFinite_symm_apply_apply]
          rw [← Finset.sum_add_distrib, Finset.sum_congr rfl fun i _ => hpair i]
          exact (Finset.mem_finsuppAntidiag.mp ha).1)
        (fun t ht => by
          rcases Finset.mem_sigma.mp ht with ⟨ht1, hc⟩
          rcases Finset.mem_sigma.mp ht1 with ⟨hpq, hb⟩
          simp only [Finset.mem_sigma, Finset.mem_finsuppAntidiag, Finset.subset_univ, and_true]
            at hpq hb hc ⊢
          refine ⟨?_, Fintype.mem_piFinset.mpr fun i => Finset.mem_antidiagonal.mpr rfl⟩
          simp_rw [Finsupp.coe_add, Pi.add_apply]
          rw [Finset.sum_add_distrib, hb, hc]
          exact Finset.mem_antidiagonal.mp hpq)
        (fun s hs => by
          rcases s with ⟨a, f⟩
          have hpair : ∀ i, (f i).1 + (f i).2 = a i := fun i =>
            Finset.mem_antidiagonal.mp (Fintype.mem_piFinset.mp (Finset.mem_sigma.mp hs).2 i)
          exact Sigma.ext (Finsupp.ext fun i => by simpa using hpair i)
            (heq_of_eq (funext fun i => by simp)))
        (fun t ht => by
          rcases t with ⟨⟨⟨r₁, r₂⟩, b⟩, c⟩
          rcases Finset.mem_sigma.mp ht with ⟨ht1, hc⟩
          rcases Finset.mem_sigma.mp ht1 with ⟨_, hb⟩
          have hb' : ∑ i, b i = r₁ := (Finset.mem_finsuppAntidiag.mp hb).1
          have hc' : ∑ i, c i = r₂ := (Finset.mem_finsuppAntidiag.mp hc).1
          exact Sigma.ext (Sigma.ext (Prod.ext hb' hc') (heq_of_eq (Finsupp.ext fun i => by simp)))
            (heq_of_eq (Finsupp.ext fun i => by simp)))
        (fun s _ => by simp)
  refine ⟨fun μ => PiTensorProduct.tensorDistrib_ext R fun x y => ?_,
    hOp (fun _ => TensorProduct.E_tmul) TensorProduct.E_tmul,
    hOp (fun _ => TensorProduct.F_tmul) TensorProduct.F_tmul⟩
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, PiTensorProduct.tensorDistrib_tprod]
  have hxy : (fun i => x i ⊗ₜ[R] y i) = fun i =>
      ∑ pq ∈ (weightEquiv R (M₁ i) (x i)).support ×ˢ (weightEquiv R (M₂ i) (y i)).support,
        weightProj R pq.1 (x i) ⊗ₜ[R] weightProj R pq.2 (y i) := funext fun i => by
    conv_lhs =>
      rw [← sum_support_weightProj (R := R) (x i), ← sum_support_weightProj (R := R) (y i)]
    rw [TensorProduct.sum_tmul]
    simp_rw [TensorProduct.tmul_sum]
    exact (Finset.sum_product' _ _ _).symm
  conv_lhs => rw [hxy]
  conv_rhs => rw [← PiTensorProduct.tensorDistrib_tprod R x y, hxy]
  rw [(PiTensorProduct.tprod R).map_sum_finset, map_sum, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun f _ => ?_
  have hL : PiTensorProduct.tprod R (fun i => weightProj R (f i).1 (x i) ⊗ₜ[R]
        weightProj R (f i).2 (y i)) ∈
      weightSpace R (⨂[R] i, M₁ i ⊗[R] M₂ i) (∑ i, ((f i).1 + (f i).2)) :=
    PiTensorProduct.tprod_mem_weightSpace _ _ fun i =>
      TensorProduct.tmul_mem_weightSpace (weightProj_mem _ _) (weightProj_mem _ _)
  have hR : PiTensorProduct.tprod R (fun i => weightProj R (f i).1 (x i)) ⊗ₜ[R]
        PiTensorProduct.tprod R (fun i => weightProj R (f i).2 (y i)) ∈
      weightSpace R ((⨂[R] i, M₁ i) ⊗[R] (⨂[R] i, M₂ i)) (∑ i, ((f i).1 + (f i).2)) := by
    rw [Finset.sum_add_distrib]
    exact TensorProduct.tmul_mem_weightSpace
      (PiTensorProduct.tprod_mem_weightSpace _ _ fun i => weightProj_mem _ _)
      (PiTensorProduct.tprod_mem_weightSpace _ _ fun i => weightProj_mem _ _)
  rw [PiTensorProduct.tensorDistrib_tprod]
  rcases eq_or_ne μ (∑ i, ((f i).1 + (f i).2)) with rfl | hne
  · rw [weightProj_apply_of_mem hL, weightProj_apply_of_mem hR, PiTensorProduct.tensorDistrib_tprod]
  · rw [weightProj_apply_of_ne hne hL, weightProj_apply_of_ne hne hR, map_zero]

end TensorDistribHom

section CoinvariantsTprod

variable {R : Type*} [CommRing R]

section RTensor

variable {M U : Type*} [AddCommGroup M] [Module R M] [DistSl2Module R M]
  [AddCommGroup U] [Module R U]

/-- `Dist(SL₂)`-module structure on `M ⊗[R] U` acting on the left factor `M` and trivially on `U`.
Not registered as a global instance to avoid colliding with `TensorProduct.instDistSl2Module`. -/
@[instance_reducible]
noncomputable def rTensorDistSl2Module (M U : Type*) [AddCommGroup M] [Module R M]
    [DistSl2Module R M] [AddCommGroup U] [Module R U] : DistSl2Module R (M ⊗[R] U) where
  weightSpace μ := LinearMap.range ((weightSpace R M μ).subtype.rTensor U)
  weightSpace_isInternal := by
    classical
    rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
    refine ⟨iSupIndep_def.mpr fun μ => _root_.Submodule.disjoint_def.mpr fun x hx₁ hx₂ => ?_,
      eq_top_iff.mpr fun z _ => TensorProduct.inductionOn z (fun m u => ?_)
        (fun _ _ h₁ h₂ => add_mem h₁ h₂)⟩
    · have hfix : ((weightProj R μ).rTensor U) x = x := by
        rcases hx₁ with ⟨z, rfl⟩
        refine TensorProduct.inductionOn z (fun ⟨m, hm⟩ u => ?_) fun _ _ h₁ h₂ => by
          simp only [map_add] at h₁ h₂ ⊢
          exact congrArg₂ (· + ·) h₁ h₂
        simp [weightProj_apply_of_mem hm]
      have hker : ⨆ ν ≠ μ, LinearMap.range ((weightSpace R M ν).subtype.rTensor U) ≤
          LinearMap.ker ((weightProj R μ).rTensor U) :=
        iSup₂_le fun ν hν _ ⟨z, hz⟩ => by
          subst hz
          refine TensorProduct.inductionOn z (fun ⟨m, hm⟩ u => ?_) fun _ _ h₁ h₂ => by
            simp only [LinearMap.mem_ker, map_add] at h₁ h₂ ⊢
            rw [h₁, h₂, add_zero]
          simp [weightProj_apply_of_ne (Ne.symm hν) hm]
      exact hfix.symm.trans (LinearMap.mem_ker.mp (hker hx₂))
    · rw [← sum_support_weightProj (R := R) m, TensorProduct.sum_tmul]
      exact sum_mem fun μ _ => _root_.Submodule.mem_iSup_of_mem μ
        ⟨⟨weightProj R μ m, weightProj_mem μ m⟩ ⊗ₜ[R] u, rfl⟩
  E r := (E R r).rTensor U
  F r := (F R r).rTensor U
  E_zero := by simp [E, DistSl2Module.E_zero, Module.End.one_eq_id]
  F_zero := by simp [F, DistSl2Module.F_zero, Module.End.one_eq_id]
  E_mul a b := TensorProduct.ext' fun m u => by
    have h := LinearMap.congr_fun (DistSl2Module.E_mul (R := R) a b) m
    simpa [Module.End.mul_eq_comp, TensorProduct.smul_tmul'] using congrArg (· ⊗ₜ[R] u) h
  F_mul a b := TensorProduct.ext' fun m u => by
    have h := LinearMap.congr_fun (DistSl2Module.F_mul (R := R) a b) m
    simpa [Module.End.mul_eq_comp, TensorProduct.smul_tmul'] using congrArg (· ⊗ₜ[R] u) h
  E_mapsTo r μ _ := fun ⟨z, hz⟩ =>
    ⟨((E R r).restrict (DistSl2Module.E_mapsTo r μ)).rTensor U z,
      by rw [← hz, ← LinearMap.comp_apply, ← LinearMap.comp_apply, ← LinearMap.rTensor_comp,
        ← LinearMap.rTensor_comp]; rfl⟩
  F_mapsTo r μ _ := fun ⟨z, hz⟩ =>
    ⟨((F R r).restrict (DistSl2Module.F_mapsTo r μ)).rTensor U z,
      by rw [← hz, ← LinearMap.comp_apply, ← LinearMap.comp_apply, ← LinearMap.rTensor_comp,
        ← LinearMap.rTensor_comp]; rfl⟩
  E_F_comm a b μ _ := by
    rintro ⟨z, rfl⟩
    refine TensorProduct.inductionOn z (fun ⟨m, hm⟩ u => ?_) fun _ _ h₁ h₂ => by
      simp only [map_add, smul_add, Finset.sum_add_distrib] at h₁ h₂ ⊢
      exact congrArg₂ (· + ·) h₁ h₂
    simp only [LinearMap.rTensor_tmul, _root_.Submodule.coe_subtype,
      DistSl2Module.E_F_comm a b μ m hm, TensorProduct.sum_tmul, TensorProduct.smul_tmul']

/-- For any fixed `u : U`, the slice `m ↦ m ⊗ₜ[R] u` is a `Dist(SL₂)`-homomorphism into
`rTensorDistSl2Module M U`, yielding `weightProj`, `E`, `F`, and `casimir` compatibility at once. -/
theorem rTensorDistSl2Module_tmul_isHom (u : U) :
    letI := rTensorDistSl2Module (R := R) M U
    IsHom R ((TensorProduct.mk R M U).flip u) := by
  classical
  let _ := rTensorDistSl2Module (R := R) M U
  refine ⟨fun μ => LinearMap.ext fun m => ?_, fun _ => LinearMap.ext fun _ => rfl,
    fun _ => LinearMap.ext fun _ => rfl⟩
  simp only [LinearMap.comp_apply, LinearMap.flip_apply, TensorProduct.mk_apply]
  conv_lhs => rw [← sum_support_weightProj (R := R) m, map_sum, TensorProduct.sum_tmul]
  conv_rhs => rw [← sum_support_weightProj (R := R) m, TensorProduct.sum_tmul, map_sum]
  refine Finset.sum_congr rfl fun ν _ => ?_
  have hmem : weightProj R ν m ⊗ₜ[R] u ∈ weightSpace R (M ⊗[R] U) ν :=
    ⟨⟨weightProj R ν m, weightProj_mem ν m⟩ ⊗ₜ[R] u, rfl⟩
  rcases eq_or_ne μ ν with rfl | hne
  · rw [weightProj_apply_of_mem hmem, weightProj_apply_of_mem (weightProj_mem μ m)]
  · rw [weightProj_apply_of_ne hne hmem, weightProj_apply_of_ne hne (weightProj_mem ν m),
      TensorProduct.zero_tmul]

/-- Universal property of `rTensorDistSl2Module`: a linear map `f : M ⊗[R] U →ₗ[R] N` is a
`Dist(SL₂)`-homomorphism iff each slice `m ↦ f (m ⊗ₜ u)` is. -/
theorem rTensorDistSl2Module_isHom_of_tmul {N : Type*} [AddCommGroup N] [Module R N]
    [DistSl2Module R N] {f : M ⊗[R] U →ₗ[R] N}
    (hf : ∀ u : U, IsHom R (f ∘ₗ (TensorProduct.mk R M U).flip u)) :
    letI := rTensorDistSl2Module (R := R) M U
    IsHom R f := by
  let _ := rTensorDistSl2Module (R := R) M U
  refine ⟨fun μ => TensorProduct.ext' fun m u => ?_,
    fun r => TensorProduct.ext' fun m u => LinearMap.congr_fun ((hf u).map_E r) m,
    fun r => TensorProduct.ext' fun m u => LinearMap.congr_fun ((hf u).map_F r) m⟩
  have h1 := LinearMap.congr_fun ((rTensorDistSl2Module_tmul_isHom (R := R) u).map_weightProj μ) m
  have h2 := LinearMap.congr_fun ((hf u).map_weightProj μ) m
  simp only [LinearMap.comp_apply, LinearMap.flip_apply, TensorProduct.mk_apply] at h1 h2 ⊢
  rw [← h1, h2]

theorem rTensorDistSl2Module_map_isHom {M' U' : Type*} [AddCommGroup M'] [Module R M']
    [DistSl2Module R M'] [AddCommGroup U'] [Module R U'] {f : M →ₗ[R] M'} (hf : IsHom R f)
    (φ : U →ₗ[R] U') :
    letI := rTensorDistSl2Module (R := R) M U
    letI := rTensorDistSl2Module (R := R) M' U'
    IsHom R (TensorProduct.map f φ) :=
  letI := rTensorDistSl2Module (R := R) M' U'
  rTensorDistSl2Module_isHom_of_tmul fun u =>
    (rTensorDistSl2Module_tmul_isHom (R := R) (φ u)).comp hf

section GroupAction

variable {G : Type*} [Group G] (ρM : Representation R G M) (hρM : ∀ g, IsHom R (ρM g))
  (ρU : Representation R G U)

/-- Canonical `DistSl2Module` on `Representation.Coinvariants (ρM.tprod ρU)` for any `G`-rep `ρU`.
-/
@[instance_reducible]
noncomputable def distSl2ModuleCoinvariantsTprod :
    DistSl2Module R (Representation.Coinvariants (ρM.tprod ρU)) :=
  letI := rTensorDistSl2Module (R := R) M U
  distSl2ModuleCoinvariants (ρM.tprod ρU) fun g => rTensorDistSl2Module_map_isHom (hρM g) (ρU g)

theorem coinvariantsTprod_mk_isHom :
    letI := rTensorDistSl2Module (R := R) M U
    letI := distSl2ModuleCoinvariantsTprod ρM hρM ρU
    IsHom R (Representation.Coinvariants.mk (ρM.tprod ρU)) :=
  letI := rTensorDistSl2Module (R := R) M U
  coinvariants_mk_isHom (ρM.tprod ρU) _

end GroupAction

noncomputable instance instDistSl2ModuleCoinvariantsReindexTprod {ι : Type*} [Fintype ι]
    (ρU : Representation R (Equiv.Perm ι) U) :
    DistSl2Module R (Representation.Coinvariants
      ((PiTensorProduct.reindexRepresentation R M ι).tprod ρU)) :=
  distSl2ModuleCoinvariantsTprod _ (fun σ => PiTensorProduct.reindex_isHom σ) ρU

theorem coinvariantsTprod_map_isHom {G M' U' : Type*} [Group G]
    [AddCommGroup M'] [Module R M'] [DistSl2Module R M'] [AddCommGroup U'] [Module R U']
    {ρM : Representation R G M} {ρM' : Representation R G M'}
    {ρU : Representation R G U} {ρU' : Representation R G U'}
    (hρM : ∀ g, IsHom R (ρM g)) (hρM' : ∀ g, IsHom R (ρM' g))
    {f : M →ₗ[R] M'} (hf : IsHom R f) {φ : U →ₗ[R] U'}
    (T : Representation.IntertwiningMap (ρM.tprod ρU) (ρM'.tprod ρU'))
    (hT : T.toLinearMap = TensorProduct.map f φ) :
    letI := distSl2ModuleCoinvariantsTprod ρM hρM ρU
    letI := distSl2ModuleCoinvariantsTprod ρM' hρM' ρU'
    IsHom R (Representation.Coinvariants.map _ _ T) := by
  let _ := rTensorDistSl2Module (R := R) M U
  let _ := rTensorDistSl2Module (R := R) M' U'
  let _ := distSl2ModuleCoinvariantsTprod ρM hρM ρU
  let _ := distSl2ModuleCoinvariantsTprod ρM' hρM' ρU'
  exact IsHom.of_surjective_comp
    (q := Representation.Coinvariants.mk (ρM.tprod ρU))
    (q' := Representation.Coinvariants.mk (ρM'.tprod ρU'))
    (Representation.Coinvariants.mk_surjective _) (coinvariantsTprod_mk_isHom ρM hρM ρU)
    (coinvariantsTprod_mk_isHom ρM' hρM' ρU') (rTensorDistSl2Module_map_isHom hf φ)
    (TensorProduct.ext' fun m u => by
      simp only [LinearMap.comp_apply, Representation.Coinvariants.map_mk]
      exact congrArg (Representation.Coinvariants.mk _) (LinearMap.congr_fun hT (m ⊗ₜ[R] u)))

/-- Any `S_ι`-intertwining map `φ : ρU → ρU'` induces a `DistSl2`-homomorphism on
`Coinvariants ((reindexRepresentation R M ι).tprod ρU)`. -/
theorem coinvariantsReindexTprod_lTensor_isHom {ι U' : Type*} [Fintype ι]
    [AddCommGroup U'] [Module R U']
    {ρU : Representation R (Equiv.Perm ι) U} {ρU' : Representation R (Equiv.Perm ι) U'}
    (φ : Representation.IntertwiningMap ρU ρU') :
    IsHom R (Representation.Coinvariants.map _ _
      (φ.lTensor (PiTensorProduct.reindexRepresentation R M ι))) :=
  coinvariantsTprod_map_isHom (fun σ => PiTensorProduct.reindex_isHom σ)
    (fun σ => PiTensorProduct.reindex_isHom σ) IsHom.id _ (TensorProduct.ext' fun _ _ => rfl)

end RTensor

theorem coinvariantsTprodCharTwistEquiv_isHom {G M : Type*} [Group G]
    [AddCommGroup M] [Module R M] [DistSl2Module R M]
    (ρM : Representation R G M) (hρM : ∀ g, IsHom R (ρM g)) (χ : G →* Rˣ) :
    letI := distSl2ModuleCoinvariantsTprod ρM hρM ((Representation.trivial R G R).charTwist χ)
    letI := distSl2ModuleCoinvariants (ρM.charTwist χ) fun g => (hρM g).smul _
    IsHom R (Representation.Coinvariants.tprodCharTwistEquiv ρM χ).toLinearMap := by
  let _ := rTensorDistSl2Module (R := R) M R
  let _ := distSl2ModuleCoinvariantsTprod ρM hρM ((Representation.trivial R G R).charTwist χ)
  let _ := distSl2ModuleCoinvariants (ρM.charTwist χ) fun g => (hρM g).smul _
  exact IsHom.of_surjective_comp
    (q := Representation.Coinvariants.mk _) (q' := Representation.Coinvariants.mk (ρM.charTwist χ))
    (Representation.Coinvariants.mk_surjective _) (coinvariantsTprod_mk_isHom ρM hρM _)
    (coinvariants_mk_isHom _ _)
    (rTensorDistSl2Module_isHom_of_tmul (f := (TensorProduct.rid R M).toLinearMap) fun r => by
      simpa only [show (TensorProduct.rid R M).toLinearMap ∘ₗ (TensorProduct.mk R M R).flip r =
          r • LinearMap.id from LinearMap.ext fun _ => rfl] using IsHom.id.smul r)
    (TensorProduct.ext' fun _ _ => by
      simp [Representation.Coinvariants.tprodCharTwistEquiv, Representation.Coinvariants.congr])

/-- Composing an intertwining map on the right with the identity returns the same map. -/
theorem _root_.Representation.IntertwiningMap.comp_id_right {R G M N : Type*} [CommSemiring R]
    [Monoid G] [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]
    {ρM : Representation R G M} {ρN : Representation R G N}
    (f : Representation.IntertwiningMap ρM ρN) :
    f.comp (Representation.IntertwiningMap.id ρM) = f :=
  Representation.IntertwiningMap.ext (LinearMap.comp_id _)

/-- Any `R`-basis `b : Module.Basis β R U` induces a `G`-equivariant retract of the trivial
representation on `U` into the trivial representation on `R[β]`. -/
noncomputable def _root_.Representation.Retract.trivialOfBasis {R G U β : Type*} [CommSemiring R]
    [Group G] [AddCommMonoid U] [Module R U] (b : Module.Basis β R U) :
    Representation.Retract (Representation.trivial R G U)
      (Representation.trivial R G (MonoidAlgebra R β)) :=
  Representation.Retract.ofEquiv <|
    Representation.Equiv.mk (b.repr.trans (MonoidAlgebra.coeffLinearEquiv R).symm) fun _ => rfl

/-- Extensionality for linear maps out of nested tensor-product coinvariants
`Coinvariants (ρ₁ ⊗ (ρ₂ ⊗ ρ₃))` on pure tensors `x ⊗ₜ (y ⊗ₜ z)`. -/
theorem _root_.Representation.Coinvariants.tprod_tprod_hom_ext {R G M₁ M₂ M₃ X : Type*}
    [CommRing R] [Monoid G] [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂]
    [AddCommGroup M₃] [Module R M₃] [AddCommGroup X] [Module R X]
    {ρ₁ : Representation R G M₁} {ρ₂ : Representation R G M₂} {ρ₃ : Representation R G M₃}
    {f g : Representation.Coinvariants (ρ₁.tprod (ρ₂.tprod ρ₃)) →ₗ[R] X}
    (h : ∀ x y z, f (Representation.Coinvariants.mk _ (x ⊗ₜ[R] (y ⊗ₜ[R] z))) =
      g (Representation.Coinvariants.mk _ (x ⊗ₜ[R] (y ⊗ₜ[R] z)))) : f = g :=
  Representation.Coinvariants.hom_ext <| TensorProduct.ext' fun x yz =>
    TensorProduct.inductionOn yz (h x) fun _ _ h₁ h₂ => by
      simp only [LinearMap.comp_apply, TensorProduct.tmul_add, map_add] at h₁ h₂ ⊢
      exact congrArg₂ (· + ·) h₁ h₂

end CoinvariantsTprod

end DistSl2
