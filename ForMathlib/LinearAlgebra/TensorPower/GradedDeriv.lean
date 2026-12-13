/-
Copyright (c) 2026 Spin-Jordan Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ForMathlib.LinearAlgebra.End.GradedCentered
import Mathlib.LinearAlgebra.PiTensorProduct.DirectSum
import TauCeti.LinearAlgebra.ExteriorPower.Basic
import TauCeti.LinearAlgebra.SymmetricPower.Basic
import TauCeti.LinearAlgebra.SymmetricPower.Lift

/-!
# Heterogeneous Multilinear Derivations, Graded Tensor Products, and Permutation Quasi-Splittings

This file provides a unified derivation and sum-grading calculus for multilinear maps,
heterogeneous tensor products, symmetric powers, and exterior powers:

1. **Multilinear and alternating derivations:** `MultilinearMap.deriv` (heterogeneous, cast-free
   over `[Semiring R]`), `MultilinearMap.deriv_domDomCongr`, and `AlternatingMap.deriv` (over
   `[Semiring R] [AddCommMonoid M] [AddCommGroup Q]` for arbitrary `[Fintype ι] [DecidableEq ι]`).
2. **Heterogeneous `PiTensorProduct` sum grading and derivations:** `PiTensorProduct.sumGrade`,
   `PiTensorProduct.tprod_mem_sumGrade`, `PiTensorProduct.map_sumGrade_le_iff`,
   `PiTensorProduct.isInternal_sumGrade`, `PiTensorProduct.deriv`,
   `PiTensorProduct.lift_comp_deriv`, `PiTensorProduct.map_deriv_sumGrade_le`, together with
   heterogeneous reindexing `PiTensorProduct.map_reindex_sumGrade_le` and
   `PiTensorProduct.reindex_comp_deriv`.
3. **Permutation-weighted quasi-splittings:** `TensorPower.PermSplitting` over
   `[CommSemiring R] [AddCommMonoid M] [AddCommMonoid Q]`, delegating internal grading,
   `SemilinearRetract`, and `IsCenteredBottomLayer` descent to `GradedCentered`.
4. **Symmetric and exterior power instantiations:** unconditional `SymmetricPower.deriv` and
   `exteriorPower.deriv`, intertwining via `PiTensorProduct.lift_comp_deriv`, and factorial-unit
   centeredness descent.
-/

open scoped DirectSum TensorProduct

universe u v

/-! ### Section 1: Multilinear and Alternating Derivations -/

section MultilinearDeriv

variable {R ι : Type*} [Semiring R] [Fintype ι] [DecidableEq ι]

section HeteroMultilinear

variable {M : ι → Type*} {Q : Type*} [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)]
  [AddCommMonoid Q] [Module R Q]

/-- Derivation of a heterogeneous multilinear map `f` along a family of endomorphisms `N`. -/
def MultilinearMap.deriv (f : MultilinearMap R M Q) (N : ∀ i, Module.End R (M i)) :
    MultilinearMap R M Q :=
  ∑ i : ι, f.compLinearMap fun j => if j = i then N j else LinearMap.id

@[simp]
theorem MultilinearMap.deriv_apply (f : MultilinearMap R M Q) (N : ∀ i, Module.End R (M i))
    (x : ∀ i, M i) :
    f.deriv N x = ∑ i : ι, f (Function.update x i (N i (x i))) := by
  simp only [deriv, sum_apply, MultilinearMap.compLinearMap_apply]
  refine Finset.sum_congr rfl fun i _ => congrArg f (funext fun j => ?_)
  by_cases hji : j = i
  · subst hji
    simp
  · simp [hji]

end HeteroMultilinear

/-- Homogeneous multilinear derivations commute with reindexing of arguments. -/
theorem MultilinearMap.deriv_domDomCongr {ι' M Q : Type*} [Fintype ι'] [DecidableEq ι']
    [AddCommMonoid M] [Module R M] [AddCommMonoid Q] [Module R Q]
    (f : MultilinearMap R (fun _ : ι => M) Q) (e : ι ≃ ι') (N : Module.End R M) :
    (f.domDomCongr e).deriv (fun _ => N) = (f.deriv (fun _ => N)).domDomCongr e := by
  ext x
  simp only [deriv_apply, domDomCongr_apply]
  refine Fintype.sum_equiv e.symm _ _ fun i => congrArg f (funext fun j => ?_)
  by_cases h : e j = i
  · subst h
    simp only [Function.update_self, Equiv.symm_apply_apply]
    rw [Equiv.symm_apply_apply]
  · have hj : j ≠ e.symm i := fun hj => h (by rw [hj, Equiv.apply_symm_apply])
    simp [h, hj]

section AlternatingDeriv

variable {M Q : Type*} [AddCommMonoid M] [Module R M] [AddCommGroup Q] [Module R Q]

/-- Derivation of an alternating map `f` along an endomorphism `N`, over arbitrary `[Semiring R]`,
`[AddCommMonoid M]`, `[AddCommGroup Q]`, and `[Fintype ι] [DecidableEq ι]`. -/
def AlternatingMap.deriv (f : M [⋀^ι]→ₗ[R] Q) (N : Module.End R M) : M [⋀^ι]→ₗ[R] Q where
  toMultilinearMap := f.toMultilinearMap.deriv fun _ => N
  map_eq_zero_of_eq' v i j hv hij := by
    change f.toMultilinearMap.deriv (fun _ => N) v = 0
    rw [MultilinearMap.deriv_apply]
    change ∑ k : ι, f (Function.update v k (N (v k))) = 0
    have hsub : ∑ k : ι, f (Function.update v k (N (v k))) =
        ∑ k ∈ ({i, j} : Finset ι), f (Function.update v k (N (v k))) := by
      refine (Finset.sum_subset (Finset.subset_univ _) fun k _ hk => ?_).symm
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      exact f.map_eq_zero_of_eq _ (by simp [Ne.symm hk.1, Ne.symm hk.2, hv]) hij
    rw [hsub, Finset.sum_pair hij]
    have hswap : Function.update v j (N (v j)) =
        (Function.update v i (N (v i))) ∘ Equiv.swap i j := by
      ext k
      by_cases hki : k = i
      · subst hki
        simp [hij, hij.symm, hv]
      · by_cases hkj : k = j
        · subst hkj
          simp [hv]
        · simp [hki, hkj, Equiv.swap_apply_of_ne_of_ne]
    rw [hswap, f.map_swap _ hij, add_neg_cancel]

@[simp]
theorem AlternatingMap.deriv_apply (f : M [⋀^ι]→ₗ[R] Q) (N : Module.End R M) (x : ι → M) :
    f.deriv N x = ∑ i : ι, f (Function.update x i (N (x i))) :=
  MultilinearMap.deriv_apply f.toMultilinearMap (fun _ => N) x

end AlternatingDeriv

end MultilinearDeriv

/-! ### Section 2: Heterogeneous `PiTensorProduct` Sum Grading and Derivations -/

section PiTensorProductGraded

variable {R ι κ : Type*} {M : ι → Type*} [CommSemiring R] [Fintype ι]
  [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)]

/-- Sum-of-degrees grading on a heterogeneous finite tensor product `⨂[R] i : ι, M i`. -/
def PiTensorProduct.sumGrade [AddCommMonoid κ] (G : ∀ i, κ → Submodule R (M i)) (d : κ) :
    Submodule R (⨂[R] i : ι, M i) :=
  ⨆ (p : ι → κ) (_ : ∑ i : ι, p i = d),
    LinearMap.range (PiTensorProduct.map fun i : ι => (G i (p i)).subtype)

/-- A pure tensor `tprod R x` with `x i ∈ G i (p i)` lies in `sumGrade G (∑ i, p i)`. -/
theorem PiTensorProduct.tprod_mem_sumGrade [AddCommMonoid κ] (G : ∀ i, κ → Submodule R (M i))
    (p : ι → κ) (x : ∀ i, M i) (hx : ∀ i, x i ∈ G i (p i)) :
    PiTensorProduct.tprod R x ∈ PiTensorProduct.sumGrade G (∑ i : ι, p i) :=
  Submodule.mem_iSup_of_mem p <| Submodule.mem_iSup_of_mem rfl
    ⟨PiTensorProduct.tprod R fun i => ⟨x i, hx i⟩, by simp [PiTensorProduct.map_tprod]⟩

/-- Testing `(sumGrade G d).map f ≤ S` reduces to homogeneous pure tensors of total degree `d`. -/
theorem PiTensorProduct.map_sumGrade_le_iff [AddCommMonoid κ] {Q : Type*} [AddCommMonoid Q]
    [Module R Q] (G : ∀ i, κ → Submodule R (M i)) (d : κ) (f : (⨂[R] i : ι, M i) →ₗ[R] Q)
    (S : Submodule R Q) :
    (PiTensorProduct.sumGrade G d).map f ≤ S ↔
      ∀ (p : ι → κ), ∑ i : ι, p i = d →
        ∀ (x : ∀ i, M i), (∀ i, x i ∈ G i (p i)) → f (PiTensorProduct.tprod R x) ∈ S := by
  constructor
  · intro h p hp x hx
    exact h ⟨_, hp ▸ PiTensorProduct.tprod_mem_sumGrade G p x hx, rfl⟩
  · intro h
    simp only [PiTensorProduct.sumGrade, Submodule.map_iSup]
    refine iSup₂_le fun p hp => ?_
    rintro _ ⟨_, ⟨z, rfl⟩, rfl⟩
    refine PiTensorProduct.induction_on z (fun r x => ?_)
      (fun _ _ ha hb => by simpa [map_add] using add_mem ha hb)
    rw [map_smul, map_smul, PiTensorProduct.map_tprod]
    exact Submodule.smul_mem _ r (h p hp (fun i => (x i : M i)) fun i => (x i).2)

/-- The sum-of-degrees grading on `⨂[R] i : ι, M i` is internal whenever each `G i` is internal. -/
theorem PiTensorProduct.isInternal_sumGrade [AddCommMonoid κ] [DecidableEq κ]
    {G : ∀ i, κ → Submodule R (M i)} (hG : ∀ i, DirectSum.IsInternal (G i)) :
    DirectSum.IsInternal (PiTensorProduct.sumGrade G) := by
  classical
  let eG : ∀ i, (⨁ j : κ, ↥(G i j)) ≃ₗ[R] M i :=
    fun i => LinearEquiv.ofBijective (DirectSum.coeLinearMap (G i)) (hG i)
  let E : (⨁ p : ι → κ, ⨂[R] i : ι, ↥(G i (p i))) ≃ₗ[R] (⨂[R] i : ι, M i) :=
    PiTensorProduct.ofDirectSumEquiv.symm.trans (PiTensorProduct.congr eG)
  let φ : ∀ p : ι → κ, (⨂[R] i : ι, ↥(G i (p i))) →ₗ[R] (⨂[R] i : ι, M i) :=
    fun p => PiTensorProduct.map fun i => (G i (p i)).subtype
  have hEφ : ∀ p z, E (DirectSum.lof R (ι → κ) _ p z) = φ p z := fun p z => by
    refine PiTensorProduct.induction_on z (fun r x => ?_)
      (fun _ _ ha hb => by simp [map_add, ha, hb])
    simp only [map_smul, E, φ, LinearEquiv.trans_apply,
      PiTensorProduct.ofDirectSumEquiv_symm_lof_tprod, PiTensorProduct.congr_tprod,
      PiTensorProduct.map_tprod]
    congr 2
    ext i
    exact DirectSum.coeLinearMap_of (G i) (p i) (x i)
  have hφ_inj : ∀ p, Function.Injective (φ p) := fun p z₁ z₂ h =>
    DirectSum.of_injective (β := fun q : ι → κ => ⨂[R] i : ι, ↥(G i (q i))) p
      (E.injective (by rw [← DirectSum.lof_eq_of R, ← DirectSum.lof_eq_of R, hEφ, hEφ, h]))
  have hcell : DirectSum.IsInternal (fun p : ι → κ => LinearMap.range (φ p)) :=
    TauCeti.DirectSum.isInternal_of_lof
      (fun p => LinearEquiv.ofInjective (φ p) (hφ_inj p)) E hEφ
  exact hcell.iSup_fiber (fun p : ι → κ => ∑ i : ι, p i)

/-- Heterogeneous derivation endomorphism on `⨂[R] i : ι, M i` induced by a family `N`. -/
noncomputable def PiTensorProduct.deriv [DecidableEq ι] (N : ∀ i, Module.End R (M i)) :
    Module.End R (⨂[R] i : ι, M i) :=
  PiTensorProduct.lift ((PiTensorProduct.tprod R).deriv N)

@[simp]
theorem PiTensorProduct.deriv_tprod [DecidableEq ι] (N : ∀ i, Module.End R (M i)) (x : ∀ i, M i) :
    PiTensorProduct.deriv N (PiTensorProduct.tprod R x) =
      ∑ i : ι, PiTensorProduct.tprod R (Function.update x i (N i (x i))) := by
  simp [PiTensorProduct.deriv]

/-- Universal intertwining between `PiTensorProduct.lift` and `PiTensorProduct.deriv`. -/
theorem PiTensorProduct.lift_comp_deriv [DecidableEq ι] {Q : Type*} [AddCommMonoid Q] [Module R Q]
    (f : MultilinearMap R M Q) (N : ∀ i, Module.End R (M i)) :
    PiTensorProduct.lift f ∘ₗ PiTensorProduct.deriv N = PiTensorProduct.lift (f.deriv N) :=
  PiTensorProduct.ext <| MultilinearMap.ext fun x => by simp

/-- If each `N i` shifts `G i` by `δ`, then `PiTensorProduct.deriv N` shifts `sumGrade G` by `δ`. -/
theorem PiTensorProduct.map_deriv_sumGrade_le [DecidableEq ι] [AddCommMonoid κ]
    {G : ∀ i, κ → Submodule R (M i)} {N : ∀ i, Module.End R (M i)} {δ : κ}
    (hN : ∀ i d, (G i d).map (N i) ≤ G i (d + δ)) (d : κ) :
    (PiTensorProduct.sumGrade G d).map (PiTensorProduct.deriv N) ≤
      PiTensorProduct.sumGrade G (d + δ) :=
  (PiTensorProduct.map_sumGrade_le_iff G d _ _).mpr fun p hp x hx => by
    rw [PiTensorProduct.deriv_tprod]
    refine Submodule.sum_mem _ fun i _ => ?_
    let p' : ι → κ := Function.update p i (p i + δ)
    have hp' : ∑ j : ι, p' j = d + δ := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
        show p' i = p i + δ from Function.update_self i _ p]
      have herase : ∑ j ∈ Finset.univ.erase i, p' j = ∑ j ∈ Finset.univ.erase i, p j :=
        Finset.sum_congr rfl fun j hj => Function.update_of_ne (Finset.ne_of_mem_erase hj) _ p
      rw [herase, add_right_comm, Finset.add_sum_erase _ _ (Finset.mem_univ i), hp]
    rw [← hp']
    refine PiTensorProduct.tprod_mem_sumGrade G p' _ fun j => ?_
    by_cases hji : j = i
    · subst hji
      simpa [p'] using hN j (p j) ⟨x j, hx j, rfl⟩
    · simpa [p', hji] using hx j

/-- Reindexing coordinates maps each homogeneous piece of `sumGrade` to the reindexed piece. -/
theorem PiTensorProduct.map_reindex_sumGrade_le {ι' : Type*} [Fintype ι'] [AddCommMonoid κ]
    (G : ∀ i, κ → Submodule R (M i)) (e : ι ≃ ι') (d : κ) :
    (PiTensorProduct.sumGrade G d).map (PiTensorProduct.reindex R M e).toLinearMap ≤
      PiTensorProduct.sumGrade (fun j => G (e.symm j)) d :=
  (PiTensorProduct.map_sumGrade_le_iff G d _ _).mpr fun p hp x hx => by
    rw [LinearEquiv.coe_coe, PiTensorProduct.reindex_tprod]
    have hp' : ∑ j : ι', p (e.symm j) = d := (Equiv.sum_comp e.symm p).trans hp
    exact hp' ▸ PiTensorProduct.tprod_mem_sumGrade (fun j => G (e.symm j)) (p ∘ e.symm) _
      fun j => hx (e.symm j)

/-- Heterogeneous tensor-product derivations commute with coordinate reindexing. -/
theorem PiTensorProduct.reindex_comp_deriv {ι' : Type*} [Fintype ι'] [DecidableEq ι]
    [DecidableEq ι'] (N : ∀ i, Module.End R (M i)) (e : ι ≃ ι') :
    (PiTensorProduct.reindex R M e).toLinearMap ∘ₗ PiTensorProduct.deriv N =
      PiTensorProduct.deriv (fun j => N (e.symm j)) ∘ₗ
        (PiTensorProduct.reindex R M e).toLinearMap := by
  refine PiTensorProduct.ext <| MultilinearMap.ext fun x => ?_
  simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
    PiTensorProduct.deriv_tprod, map_sum, PiTensorProduct.reindex_tprod]
  refine Fintype.sum_equiv e _ _ fun i => congrArg (PiTensorProduct.tprod R) (funext fun j => ?_)
  by_cases h : j = e i
  · subst h
    simp only [Function.update_self]
    exact (by rintro a _ rfl; simp : ∀ a b : ι, a = b →
      Function.update x b (N b (x b)) a = N a (x a)) (e.symm (e i)) i (e.symm_apply_apply i)
  · have hi : e.symm j ≠ i := fun hi => h (by rw [← hi, Equiv.apply_symm_apply])
    simp [h, hi]

end PiTensorProductGraded

/-! ### Section 3: Permutation-Weighted Quasi-Splittings on Tensor Powers -/

namespace TensorPower

/-- A permutation-weighted quasi-splitting `proj ∘ₗ incl = factor • id`,
`incl ∘ₗ proj = ∑ σ, weight σ • reindex σ` on `⨂[R] (_ : ι), M`. -/
structure PermSplitting (R ι M Q : Type*) [CommSemiring R] [Fintype ι] [DecidableEq ι]
    [AddCommMonoid M] [Module R M] [AddCommMonoid Q] [Module R Q] where
  proj : (⨂[R] (_ : ι), M) →ₗ[R] Q
  incl : Q →ₗ[R] (⨂[R] (_ : ι), M)
  factor : R
  weight : Equiv.Perm ι → R
  proj_comp_incl : proj ∘ₗ incl = factor • LinearMap.id
  incl_comp_proj :
    incl ∘ₗ proj =
      ∑ σ : Equiv.Perm ι, weight σ • (PiTensorProduct.reindex R (fun _ => M) σ).toLinearMap

namespace PermSplitting

section Semiring

variable {R ι M Q κ : Type*} [CommSemiring R] [Fintype ι] [DecidableEq ι]
  [AddCommMonoid M] [Module R M] [AddCommMonoid Q] [Module R Q]
  (S : PermSplitting R ι M Q)

/-- The image of the sum-of-degrees grading on `Q` under `S.proj`. -/
abbrev grade [AddCommMonoid κ] (G : κ → Submodule R M) (d : κ) : Submodule R Q :=
  (PiTensorProduct.sumGrade (fun _ : ι => G) d).map S.proj

/-- The quasi-idempotent `S.incl ∘ₗ S.proj` preserves each homogeneous grade. -/
theorem map_incl_comp_proj_sumGrade_le [AddCommMonoid κ] (G : κ → Submodule R M) (d : κ) :
    (PiTensorProduct.sumGrade (fun _ : ι => G) d).map (S.incl ∘ₗ S.proj) ≤
      PiTensorProduct.sumGrade (fun _ : ι => G) d := by
  rintro _ ⟨x, hx, rfl⟩
  rw [S.incl_comp_proj, LinearMap.sum_apply]
  refine Submodule.sum_mem _ fun σ _ => ?_
  rw [LinearMap.smul_apply]
  exact Submodule.smul_mem _ _
    (PiTensorProduct.map_reindex_sumGrade_le (fun _ : ι => G) σ d ⟨x, hx, rfl⟩)

/-- The quasi-idempotent `S.incl ∘ₗ S.proj` commutes with homogeneous tensor-power derivations. -/
theorem incl_comp_proj_comm_deriv (N : Module.End R M) :
    (S.incl ∘ₗ S.proj) ∘ₗ PiTensorProduct.deriv (fun _ : ι => N) =
      PiTensorProduct.deriv (fun _ : ι => N) ∘ₗ (S.incl ∘ₗ S.proj) := by
  rw [S.incl_comp_proj]
  refine LinearMap.ext fun z => ?_
  simp only [LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul]
  exact Finset.sum_congr rfl fun σ _ =>
    congrArg (S.weight σ • ·)
      (LinearMap.congr_fun (PiTensorProduct.reindex_comp_deriv (fun _ : ι => N) σ) z)

/-- Intertwining of `S.proj` lifts to intertwining of `S.incl` whenever `S.proj` is surjective. -/
theorem incl_comp_eq_of_proj_comp {N : Module.End R M} {D : Module.End R Q}
    (hD : S.proj ∘ₗ PiTensorProduct.deriv (fun _ : ι => N) = D ∘ₗ S.proj)
    (hsurj : Function.Surjective S.proj) :
    S.incl ∘ₗ D = PiTensorProduct.deriv (fun _ : ι => N) ∘ₗ S.incl :=
  LinearMap.ext fun q => by
    obtain ⟨z, rfl⟩ := hsurj q
    have h1 := LinearMap.congr_fun hD z
    have h2 := LinearMap.congr_fun (S.incl_comp_proj_comm_deriv N) z
    simp only [LinearMap.comp_apply] at h1 h2 ⊢
    rw [← h1, h2]

/-- Any induced derivation `D` intertwining `S.proj` shifts `S.grade G` by `δ`. -/
theorem map_grade_le [AddCommMonoid κ] {G : κ → Submodule R M} {N : Module.End R M}
    {D : Module.End R Q} {δ : κ} (hN : ∀ d, (G d).map N ≤ G (d + δ))
    (hD : S.proj ∘ₗ PiTensorProduct.deriv (fun _ : ι => N) = D ∘ₗ S.proj) (d : κ) :
    (S.grade G d).map D ≤ S.grade G (d + δ) := by
  rw [grade, grade, ← Submodule.map_comp, ← hD, Submodule.map_comp]
  exact Submodule.map_mono (PiTensorProduct.map_deriv_sumGrade_le (fun _ => hN) d)

end Semiring

section Ring

variable {R ι M Q κ : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
  [AddCommGroup M] [Module R M] [AddCommGroup Q] [Module R Q]
  (S : PermSplitting R ι M Q)

/-- When `S.factor` is a unit, `S.grade G` is an internal grading on `Q`. -/
theorem isInternal_grade [AddCommMonoid κ] [DecidableEq κ] {G : κ → Submodule R M}
    (hG : DirectSum.IsInternal G) (hfac : IsUnit S.factor) :
    DirectSum.IsInternal (S.grade G) :=
  (PiTensorProduct.isInternal_sumGrade (fun _ : ι => hG)).map_of_quasiRetract
    S.proj_comp_incl hfac (S.map_incl_comp_proj_sumGrade_le G)

/-- When `S.factor` is a unit, any intertwined derivation `D` on `Q` retracts into
`PiTensorProduct.deriv`. -/
noncomputable def semilinearRetract {N : Module.End R M} {D : Module.End R Q}
    (hfac : IsUnit S.factor)
    (hD : S.proj ∘ₗ PiTensorProduct.deriv (fun _ : ι => N) = D ∘ₗ S.proj) :
    Module.End.SemilinearRetract (σ := RingHom.id R) (σ' := RingHom.id R)
      D (PiTensorProduct.deriv (fun _ : ι => N)) :=
  Module.End.SemilinearRetract.ofQuasiRetract S.proj_comp_incl hfac hD
    (S.incl_comp_proj_comm_deriv N)

/-- Centeredness of `BottomLayer` descends from tensor powers to `Q` whenever `S.factor` is a
unit. -/
theorem isCenteredBottomLayer [AddCommMonoid κ] {G : κ → Submodule R M}
    {N : Module.End R M} {D : Module.End R Q} {δ c : κ} {k : ℕ} (hfac : IsUnit S.factor)
    (hD : S.proj ∘ₗ PiTensorProduct.deriv (fun _ : ι => N) = D ∘ₗ S.proj)
    (hc : Module.End.IsCenteredBottomLayer (PiTensorProduct.sumGrade (fun _ : ι => G))
      (PiTensorProduct.deriv (fun _ : ι => N)) δ c k) :
    Module.End.IsCenteredBottomLayer (S.grade G) D δ c k :=
  hc.of_quasiRetract S.proj_comp_incl hfac (S.map_incl_comp_proj_sumGrade_le G) hD
    (S.incl_comp_proj_comm_deriv N)

end Ring

end PermSplitting

end TensorPower

/-! ### Section 4: `SymmetricPower` and `exteriorPower` Instantiations -/

section SymmetricPowerDeriv

variable {R ι : Type u} {M : Type v} [CommSemiring R] [AddCommMonoid M] [Module R M]
  [Fintype ι] [DecidableEq ι]

/-- Unconditional derivation endomorphism on `SymmetricPower R ι M` (no `IsUnit |ι|!`). -/
noncomputable def SymmetricPower.deriv (N : Module.End R M) :
    Module.End R (SymmetricPower R ι M) :=
  SymmetricPower.lift ((SymmetricPower.tprod R).deriv fun _ => N) fun σ => by
    rw [← MultilinearMap.deriv_domDomCongr, SymmetricPower.domDomCongr_tprod]

@[simp]
theorem SymmetricPower.deriv_tprod (N : Module.End R M) (x : ι → M) :
    SymmetricPower.deriv N (⨂ₛ[R] i, x i) =
      ∑ i : ι, ⨂ₛ[R] j, Function.update x i (N (x i)) j := by
  simp [SymmetricPower.deriv, SymmetricPower.lift_tprod]

/-- `SymmetricPower.mk` intertwines `PiTensorProduct.deriv` with `SymmetricPower.deriv`. -/
theorem SymmetricPower.mk_comp_deriv (N : Module.End R M) :
    SymmetricPower.mk R ι M ∘ₗ PiTensorProduct.deriv (fun _ : ι => N) =
      SymmetricPower.deriv N ∘ₗ SymmetricPower.mk R ι M := by
  have hmk : SymmetricPower.mk R ι M = PiTensorProduct.lift (SymmetricPower.tprod R) :=
    PiTensorProduct.ext <| MultilinearMap.ext fun x => by simp [SymmetricPower.tprod]
  conv_lhs => rw [hmk, PiTensorProduct.lift_comp_deriv]
  exact LinearMap.ext fun z => by simp [SymmetricPower.deriv, SymmetricPower.lift_mk]

/-- Canonical permutation-weighted quasi-splitting for `SymmetricPower R ι M` over any
`[CommSemiring R] [AddCommMonoid M]`. -/
noncomputable def TensorPower.PermSplitting.symmetricPower (R ι : Type u) (M : Type v)
    [CommSemiring R] [Fintype ι] [DecidableEq ι] [AddCommMonoid M] [Module R M] :
    TensorPower.PermSplitting R ι M (SymmetricPower R ι M) where
  proj := SymmetricPower.mk R ι M
  incl := SymmetricPower.toTensorPower R ι M
  factor := ((Fintype.card ι).factorial : R)
  weight := fun _ => 1
  proj_comp_incl := by
    simp [Nat.cast_smul_eq_nsmul, SymmetricPower.mk_comp_toTensorPower]
  incl_comp_proj := LinearMap.ext fun x => by
    simp [LinearMap.sum_apply, SymmetricPower.toTensorPower_mk]

/-- Centeredness descends from tensor powers to `SymmetricPower R ι M` when `(|ι|! : R)` is a
unit. -/
theorem SymmetricPower.isCenteredBottomLayer {R ι : Type u} {M : Type v} {κ : Type*}
    [CommRing R] [Fintype ι] [DecidableEq ι] [AddCommGroup M] [Module R M] [AddCommMonoid κ]
    {G : κ → Submodule R M} {N : Module.End R M} {δ c : κ} {k : ℕ}
    (hfact : IsUnit ((Fintype.card ι).factorial : R))
    (hc : Module.End.IsCenteredBottomLayer (PiTensorProduct.sumGrade (fun _ : ι => G))
      (PiTensorProduct.deriv (fun _ : ι => N)) δ c k) :
    Module.End.IsCenteredBottomLayer
      ((TensorPower.PermSplitting.symmetricPower R ι M).grade G)
      (SymmetricPower.deriv N) δ c k :=
  (TensorPower.PermSplitting.symmetricPower R ι M).isCenteredBottomLayer hfact
    (SymmetricPower.mk_comp_deriv N) hc

end SymmetricPowerDeriv

section ExteriorPowerDeriv

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- Unconditional derivation endomorphism on `⋀[R]^a M` (no `IsUnit a!`). -/
noncomputable def exteriorPower.deriv (a : ℕ) (N : Module.End R M) :
    Module.End R ↥(⋀[R]^a M) :=
  exteriorPower.alternatingMapLinearEquiv ((exteriorPower.ιMulti R a).deriv N)

@[simp]
theorem exteriorPower.deriv_ιMulti (a : ℕ) (N : Module.End R M) (x : Fin a → M) :
    exteriorPower.deriv a N (exteriorPower.ιMulti R a x) =
      ∑ i : Fin a, exteriorPower.ιMulti R a (Function.update x i (N (x i))) := by
  simp [exteriorPower.deriv]

/-- `exteriorPower.fromTensorPower` intertwines `PiTensorProduct.deriv` with
`exteriorPower.deriv`. -/
theorem exteriorPower.fromTensorPower_comp_deriv (a : ℕ) (N : Module.End R M) :
    exteriorPower.fromTensorPower R M a ∘ₗ PiTensorProduct.deriv (fun _ : Fin a => N) =
      exteriorPower.deriv a N ∘ₗ exteriorPower.fromTensorPower R M a := by
  have hfrom : exteriorPower.fromTensorPower R M a =
      PiTensorProduct.lift (exteriorPower.ιMulti R a).toMultilinearMap :=
    PiTensorProduct.ext <| MultilinearMap.ext fun x => by
      simp [exteriorPower.fromTensorPower_tprod]
  rw [hfrom, PiTensorProduct.lift_comp_deriv]
  exact PiTensorProduct.ext <| MultilinearMap.ext fun x => by
    simp [exteriorPower.deriv, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]

/-- Canonical permutation-weighted quasi-splitting for `⋀[R]^a M`. -/
noncomputable def TensorPower.PermSplitting.exteriorPower (R M : Type*) [CommRing R]
    [AddCommGroup M] [Module R M] (a : ℕ) :
    TensorPower.PermSplitting R (Fin a) M ↥(⋀[R]^a M) where
  proj := exteriorPower.fromTensorPower R M a
  incl := exteriorPower.toTensorPower R M a
  factor := (a.factorial : R)
  weight := fun σ => (Equiv.Perm.sign σ : ℤ)
  proj_comp_incl := by
    simp [Nat.cast_smul_eq_nsmul, exteriorPower.fromTensorPower_comp_toTensorPower]
  incl_comp_proj := by
    simpa [Int.cast_smul_eq_zsmul] using
      exteriorPower.toTensorPower_comp_fromTensorPower (R := R) (M := M) a

/-- Centeredness descends from tensor powers to `⋀[R]^a M` when `(a! : R)` is a unit. -/
theorem exteriorPower.isCenteredBottomLayer {κ : Type*} [AddCommMonoid κ] (a : ℕ)
    {G : κ → Submodule R M} {N : Module.End R M} {δ c : κ} {k : ℕ}
    (hfact : IsUnit (a.factorial : R))
    (hc : Module.End.IsCenteredBottomLayer (PiTensorProduct.sumGrade (fun _ : Fin a => G))
      (PiTensorProduct.deriv (fun _ : Fin a => N)) δ c k) :
    Module.End.IsCenteredBottomLayer
      ((TensorPower.PermSplitting.exteriorPower R M a).grade G)
      (exteriorPower.deriv a N) δ c k :=
  (TensorPower.PermSplitting.exteriorPower R M a).isCenteredBottomLayer hfact
    (exteriorPower.fromTensorPower_comp_deriv a N) hc

end ExteriorPowerDeriv
