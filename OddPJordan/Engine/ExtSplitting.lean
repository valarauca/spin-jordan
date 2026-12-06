module

public import OddPJordan.Engine.GradedExpAlg
public import JordanCore.Exterior

import JordanCore.Basic
import JordanCore.KrullSchmidt
import JordanCore.Orbit
import JordanCore.TensorJordan
import JordanCore.Layers
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.LinearAlgebra.PiTensorProduct.Finite
import Mathlib.LinearAlgebra.TensorProduct.Tower
import TauCeti.LinearAlgebra.ExteriorPower.Basic
import TauCeti.LinearAlgebra.ExteriorPower.Basis
import TauCeti.LinearAlgebra.ExteriorPower.WedgePairing

set_option linter.style.header false

/-! # OddPJordan.Engine.ExtSplitting
Exterior-power specialization of `GradedExpAlg`: antisymmetrizer & single-block radical
negligibility (`extExpAlgData`, `extExpAlgData_singleBlockSubOne`, `extExpAlgData_singleBlockMap`),
Theorem A & Corollary B aliases (`kgen_phi_theoremA`, `kgen_phi_corollaryB`), `sdimLambdaPoly`,
`commutingCCPoly`, `qPoly`, Lemma 4.1 & Corollary C (`kgen_phi_lemma41`, `kgen_phi_corollaryC*`),
module-level `c = p` exterior `P`-layers (`blockCount_bottomLayer_extMap_jordanBlock_prime`),
and exterior layer-parity primitives (`hasLayerParity_extMap_tensor_c_*`,
`hasParity_extMap_jordanBlock_of_layerSplit`). -/

namespace OddPJordan

universe u

open Module JordanCore Polynomial
open scoped TensorProduct
section PrivateHelpers
variable {K M N : Type*} [Field K] [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
private abbrev TenPow (K M : Type*) [Field K] [AddCommGroup M] [Module K M] (k : ℕ) : Type _ :=
  PiTensorProduct K (fun _ : Fin k ↦ M)
private lemma update_succ_eq {k : ℕ} (f : Fin (k + 1) → M) (i : Fin k) (x : M) : (fun j : Fin k ↦ Function.update f i.succ x j.succ) = Function.update (fun j : Fin k ↦ f j.succ) i x :=
  funext fun j ↦ by by_cases h : j = i; · subst h; simp; · simp [h, show j.succ ≠ i.succ from fun he ↦ h (Fin.succ_injective _ he)]
private lemma cons_update_succ {k : ℕ} (m : M) (g : Fin k → M) (i : Fin k) (x : M) : Fin.cons (α := fun _ ↦ M) m (Function.update g i x) = Function.update (Fin.cons (α := fun _ ↦ M) m g) i.succ x :=
  funext fun j ↦ Fin.cases (by simp [Function.update_of_ne (Fin.succ_ne_zero i).symm]) (fun t ↦ by
    by_cases h : t = i; · subst h; simp; · simp [h, show t.succ ≠ i.succ from fun he ↦ h (Fin.succ_injective _ he)]) j
private lemma cons_eq_update_zero {k : ℕ} (m m' : M) (g : Fin k → M) : Fin.cons (α := fun _ ↦ M) m' g = Function.update (Fin.cons (α := fun _ ↦ M) m g) 0 m' :=
  funext fun j ↦ Fin.cases (by simp) (fun _ ↦ by simp) j
private noncomputable def tenPowSuccEquiv (K M : Type*) [Field K] [AddCommGroup M] [Module K M] (k : ℕ) : TenPow K M (k + 1) ≃ₗ[K] M ⊗[K] TenPow K M k :=
  let toF : TenPow K M (k + 1) →ₗ[K] M ⊗[K] TenPow K M k := PiTensorProduct.lift
    { toFun := fun f ↦ f 0 ⊗ₜ[K] PiTensorProduct.tprod K (fun i : Fin k ↦ f i.succ)
      map_update_add' := fun f j x y ↦ Fin.cases
        (by simp [TensorProduct.add_tmul, show ∀ z, (fun i : Fin k ↦ Function.update f 0 z i.succ) = fun i ↦ f i.succ from fun _ ↦ funext fun _ ↦ by simp])
        (fun i ↦ by simp only [Function.update_of_ne (Fin.succ_ne_zero i).symm, update_succ_eq, MultilinearMap.map_update_add, TensorProduct.tmul_add]) j
      map_update_smul' := fun f j c x ↦ Fin.cases
        (by simp [TensorProduct.smul_tmul', show ∀ z, (fun i : Fin k ↦ Function.update f 0 z i.succ) = fun i ↦ f i.succ from fun _ ↦ funext fun _ ↦ by simp])
        (fun i ↦ by simp only [Function.update_of_ne (Fin.succ_ne_zero i).symm, update_succ_eq, MultilinearMap.map_update_smul, TensorProduct.tmul_smul]) j }
  let invF : M ⊗[K] TenPow K M k →ₗ[K] TenPow K M (k + 1) := TensorProduct.lift
    { toFun := fun m ↦ PiTensorProduct.lift
        { toFun := fun g ↦ PiTensorProduct.tprod K (Fin.cons (α := fun _ ↦ M) m g)
          map_update_add' := fun g i x y ↦ by rw [cons_update_succ, cons_update_succ, cons_update_succ, MultilinearMap.map_update_add]
          map_update_smul' := fun g i c x ↦ by rw [cons_update_succ, cons_update_succ, MultilinearMap.map_update_smul] }
      map_add' := fun m₁ m₂ ↦ PiTensorProduct.ext <| MultilinearMap.ext fun g ↦ by
        simp only [LinearMap.compMultilinearMap_apply, LinearMap.add_apply, PiTensorProduct.lift.tprod, MultilinearMap.coe_mk]
        rw [cons_eq_update_zero m₁ (m₁ + m₂) g, MultilinearMap.map_update_add, ← cons_eq_update_zero m₁ m₁ g, ← cons_eq_update_zero m₁ m₂ g]
      map_smul' := fun c m ↦ PiTensorProduct.ext <| MultilinearMap.ext fun g ↦ by
        simp only [LinearMap.compMultilinearMap_apply, LinearMap.smul_apply, RingHom.id_apply, PiTensorProduct.lift.tprod, MultilinearMap.coe_mk]
        rw [cons_eq_update_zero m (c • m) g, MultilinearMap.map_update_smul, ← cons_eq_update_zero m m g] }
  LinearEquiv.ofLinearMap toF invF
    (TensorProduct.ext' fun m z ↦ by
      induction z using PiTensorProduct.induction_on with
      | smul_tprod c g => simp [invF, toF, TensorProduct.tmul_smul]
      | add _ _ hx hy => simp [TensorProduct.tmul_add, map_add, hx, hy])
    (PiTensorProduct.ext <| MultilinearMap.ext fun f ↦ by
      simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, LinearMap.id_apply, toF, invF, PiTensorProduct.lift.tprod, MultilinearMap.coe_mk, TensorProduct.lift.tmul, LinearMap.coe_mk, AddHom.coe_mk]
      exact congrArg (PiTensorProduct.tprod K) (funext fun j ↦ Fin.cases rfl (fun _ ↦ rfl) j))
private noncomputable def tenPowDiff (D : Module.End K M) (k : ℕ) : Module.End K (TenPow K M k) :=
  PiTensorProduct.map (fun _ : Fin k ↦ (1 + D : Module.End K M)) - 1
private lemma tenPowSuccEquiv_tenPowDiff (D : Module.End K M) (k : ℕ) (z : TenPow K M (k + 1)) : tenPowSuccEquiv K M k (tenPowDiff D (k + 1) z) = tensorDiff D (tenPowDiff D k) (tenPowSuccEquiv K M k z) := by
  induction z using PiTensorProduct.induction_on with
  | smul_tprod c f => simp [tenPowSuccEquiv, tenPowDiff, tensorDiff, map_sub]
  | add _ _ hx hy => simp [map_add, hx, hy]
private lemma tenPowDiff_pow_prime (p : ℕ) [Fact p.Prime] [CharP K p] {D : Module.End K M} (hD : D ^ p = 0) (k : ℕ) : tenPowDiff D k ^ p = 0 := by
  induction k with
  | zero =>
    rw [show tenPowDiff D 0 = 0 from PiTensorProduct.ext <| MultilinearMap.ext fun _ ↦ by
      simp only [LinearMap.compMultilinearMap_apply, tenPowDiff, LinearMap.sub_apply, Module.End.one_apply, LinearMap.zero_apply, PiTensorProduct.map_tprod, sub_eq_zero]
      exact congrArg (PiTensorProduct.tprod K) (funext Fin.elim0), zero_pow (Fact.out : p.Prime).ne_zero]
  | succ k ih =>
    have hconj : ∀ t z, tenPowSuccEquiv K M k ((tenPowDiff D (k + 1) ^ t) z) = (tensorDiff D (tenPowDiff D k) ^ t) (tenPowSuccEquiv K M k z) := fun t ↦ by
      induction t with | zero => intro _; simp | succ t iht => intro z; rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, tenPowSuccEquiv_tenPowDiff, iht]
    exact LinearMap.ext fun z ↦ (tenPowSuccEquiv K M k).injective (by rw [hconj p z, tensorDiff_pow_prime p hD ih]; simp)
private lemma isNegligible_tenPow_map (p : ℕ) [Fact p.Prime] [CharP K p] [FiniteDimensional K M] [FiniteDimensional K N]
    {DM : Module.End K M} {DN : Module.End K N} (hDM : DM ^ p = 0) {f : M →ₗ[K] N} (hf : IsNegligible DM DN f) {k : ℕ} (hk : 1 ≤ k) :
    IsNegligible (tenPowDiff DM k) (tenPowDiff DN k) (PiTensorProduct.map (fun _ : Fin k ↦ f)) := by
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0) with ⟨k', rfl⟩
  have hme : ∀ z : TenPow K M (k' + 1), tenPowSuccEquiv K N k' (PiTensorProduct.map (fun _ : Fin (k' + 1) ↦ f) z) =
      TensorProduct.map f (PiTensorProduct.map (fun _ : Fin k' ↦ f)) (tenPowSuccEquiv K M k' z) := fun z ↦ by
    induction z using PiTensorProduct.induction_on with | smul_tprod _ _ => simp [tenPowSuccEquiv] | add _ _ hx hy => simp [map_add, hx, hy]
  have hfk : ∀ z, PiTensorProduct.map (fun _ : Fin k' ↦ f) (tenPowDiff DM k' z) = tenPowDiff DN k' (PiTensorProduct.map (fun _ : Fin k' ↦ f) z) := fun z ↦ by
    induction z using PiTensorProduct.induction_on with
    | smul_tprod _ _ => simp only [map_smul, tenPowDiff, LinearMap.sub_apply, Module.End.one_apply, map_sub, PiTensorProduct.map_tprod]; congr 2; exact congrArg _ (funext fun _ ↦ by simp [hf.1])
    | add _ _ ha hb => simp [map_add, ha, hb]
  have hnt : IsNegligible (tensorDiff DM (tenPowDiff DM k')) (tensorDiff DN (tenPowDiff DN k')) (TensorProduct.map f (PiTensorProduct.map (fun _ : Fin k' ↦ f))) := by
    rw [show TensorProduct.map f (PiTensorProduct.map (fun _ : Fin k' ↦ f)) = (LinearMap.lTensor N (PiTensorProduct.map (fun _ : Fin k' ↦ f))).comp (LinearMap.rTensor (TenPow K M k') f) from TensorProduct.ext' fun _ _ ↦ by simp]
    exact isNegligible_comp_left (isNegligible_tensor_right p (tenPowDiff_pow_prime p hDM k') hf) fun x ↦ by
      induction x using TensorProduct.inductionOn with | tmul _ _ => simp [tensorDiff, hfk] | add _ _ ha hb => simp [map_add, ha, hb]
  rw [show PiTensorProduct.map (fun _ : Fin (k' + 1) ↦ f) = (tenPowSuccEquiv K N k').symm.toLinearMap.comp ((TensorProduct.map f (PiTensorProduct.map (fun _ : Fin k' ↦ f))).comp (tenPowSuccEquiv K M k').toLinearMap) from
    LinearMap.ext fun z ↦ (tenPowSuccEquiv K N k').injective (by simp [hme])]
  exact isNegligible_comp_left (isNegligible_comp_right hnt (tenPowSuccEquiv_tenPowDiff DM k')) fun z ↦ (tenPowSuccEquiv K N k').injective (by
    simp only [LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]; have h := tenPowSuccEquiv_tenPowDiff DN k' ((tenPowSuccEquiv K N k').symm z); rw [LinearEquiv.apply_symm_apply] at h; exact h.symm)
private lemma isNegligible_tenPow_one_add_sub_one (p : ℕ) [Fact p.Prime] [CharP K p] [FiniteDimensional K M]
    {DM : Module.End K M} (hDM : DM ^ p = 0) {ρ : Module.End K M} (hρ : IsNegligible DM DM ρ) (k : ℕ) :
    IsNegligible (tenPowDiff DM k) (tenPowDiff DM k) (PiTensorProduct.map (fun _ : Fin k ↦ (1 + ρ : Module.End K M)) - 1) := by
  induction k with
  | zero =>
    rw [show PiTensorProduct.map (fun _ : Fin 0 ↦ (1 + ρ : Module.End K M)) - 1 = 0 from PiTensorProduct.ext <| MultilinearMap.ext fun _ ↦ by
      simp only [LinearMap.compMultilinearMap_apply, LinearMap.sub_apply, Module.End.one_apply, LinearMap.zero_apply, PiTensorProduct.map_tprod, sub_eq_zero]
      exact congrArg (PiTensorProduct.tprod K) (funext Fin.elim0)]; exact isNegligible_zero _ _
  | succ k ih =>
    let Fk : Module.End K (TenPow K M k) := PiTensorProduct.map (fun _ : Fin k ↦ (1 + ρ : Module.End K M))
    have hme : ∀ z, tenPowSuccEquiv K M k ((PiTensorProduct.map (fun _ : Fin (k + 1) ↦ (1 + ρ : Module.End K M)) - 1) z) = (TensorProduct.map (1 + ρ) Fk - 1) (tenPowSuccEquiv K M k z) := fun z ↦ by
      induction z using PiTensorProduct.induction_on with | smul_tprod _ _ => simp [tenPowSuccEquiv, Fk, map_sub] | add _ _ hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
    have hFkd : ∀ z, Fk (tenPowDiff DM k z) = tenPowDiff DM k (Fk z) := fun z ↦ by
      induction z using PiTensorProduct.induction_on with
      | smul_tprod _ _ => simp only [Fk, map_smul, tenPowDiff, LinearMap.sub_apply, Module.End.one_apply, map_sub, PiTensorProduct.map_tprod]; congr 2; exact congrArg _ (funext fun _ ↦ by simp only [LinearMap.add_apply, Module.End.one_apply, map_add, hρ.1]; abel)
      | add _ _ ha hb => simp [map_add, ha, hb]
    have hnt : IsNegligible (tensorDiff DM (tenPowDiff DM k)) (tensorDiff DM (tenPowDiff DM k)) (TensorProduct.map (1 + ρ) Fk - 1) := by
      rw [show (TensorProduct.map (1 + ρ) Fk - 1 : Module.End K (M ⊗[K] TenPow K M k)) = (LinearMap.rTensor (TenPow K M k) ρ).comp (LinearMap.lTensor M Fk) + LinearMap.lTensor M (Fk - 1) from
        TensorProduct.ext' fun _ _ ↦ by simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply, Module.End.one_apply, TensorProduct.map_tmul, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, TensorProduct.add_tmul, TensorProduct.tmul_sub]; abel]
      exact isNegligible_add (isNegligible_comp_right (isNegligible_tensor_right p (tenPowDiff_pow_prime p hDM k) hρ) fun x ↦ by
        induction x using TensorProduct.inductionOn with | tmul _ _ => simp [tensorDiff, hFkd] | add _ _ ha hb => simp [map_add, ha, hb]) (isNegligible_tensor_left p hDM ih)
    rw [show PiTensorProduct.map (fun _ : Fin (k + 1) ↦ (1 + ρ : Module.End K M)) - 1 = (tenPowSuccEquiv K M k).symm.conj (TensorProduct.map (1 + ρ) Fk - 1) from
      LinearMap.ext fun z ↦ (tenPowSuccEquiv K M k).injective (by simp [LinearEquiv.conj_apply, hme])]
    exact isNegligible_conj (tenPowSuccEquiv K M k).symm (fun z ↦ (tenPowSuccEquiv K M k).injective (by rw [LinearEquiv.apply_symm_apply, tenPowSuccEquiv_tenPowDiff, LinearEquiv.apply_symm_apply])) hnt
private noncomputable def extToTensorPow (K M : Type*) [Field K] [AddCommGroup M] [Module K M] (k : ℕ) : (⋀[K]^k M) →ₗ[K] TenPow K M k :=
  exteriorPower.alternatingMapLinearEquiv
    { toFun := fun f ↦ ∑ σ : Equiv.Perm (Fin k), (Equiv.Perm.sign σ : ℤ) • PiTensorProduct.tprod K (f ∘ σ)
      map_update_add' := fun f i x y ↦ by
        have hu : ∀ (σ : Equiv.Perm (Fin k)) z, Function.update f i z ∘ σ = Function.update (f ∘ σ) (σ.symm i) z := fun σ z ↦
          funext fun j ↦ by by_cases h : j = σ.symm i; · subst h; simp; · simp [h, show σ j ≠ i from fun he ↦ h (by rw [← he, Equiv.symm_apply_apply])]
        rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun σ _ ↦ by rw [hu, hu, hu, MultilinearMap.map_update_add, zsmul_add]
      map_update_smul' := fun f i c x ↦ by
        have hu : ∀ (σ : Equiv.Perm (Fin k)) z, Function.update f i z ∘ σ = Function.update (f ∘ σ) (σ.symm i) z := fun σ z ↦
          funext fun j ↦ by by_cases h : j = σ.symm i; · subst h; simp; · simp [h, show σ j ≠ i from fun he ↦ h (by rw [← he, Equiv.symm_apply_apply])]
        rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun σ _ ↦ by rw [hu, hu, MultilinearMap.map_update_smul, smul_comm]
      map_eq_zero_of_eq' := fun f i j hEq hne ↦ by
        let τ : Equiv.Perm (Fin k) := Equiv.swap i j
        have hτf : ∀ σ : Equiv.Perm (Fin k), f ∘ (τ * σ) = f ∘ σ := fun σ ↦ funext fun t ↦ by
          change f (Equiv.swap i j (σ t)) = f (σ t); by_cases h1 : σ t = i; · rw [h1, Equiv.swap_apply_left, hEq]
          · by_cases h2 : σ t = j; · rw [h2, Equiv.swap_apply_right, hEq]; · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
        have hτs : Equiv.Perm.sign τ = -1 := Equiv.Perm.sign_swap hne
        let sE := Finset.univ.filter fun σ : Equiv.Perm (Fin k) ↦ Equiv.Perm.sign σ = 1
        let sO := Finset.univ.filter fun σ : Equiv.Perm (Fin k) ↦ Equiv.Perm.sign σ = -1
        have hdisj : Disjoint sE sO := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ absurd (h1.symm.trans h2) (by decide)
        have hun : sE ∪ sO = Finset.univ := by ext σ; simp [sE, sO, Int.units_eq_one_or]
        rw [← hun, Finset.sum_union hdisj, show ∑ σ ∈ sO, (Equiv.Perm.sign σ : ℤ) • PiTensorProduct.tprod K (f ∘ σ) =
            -(∑ σ ∈ sE, (Equiv.Perm.sign σ : ℤ) • PiTensorProduct.tprod K (f ∘ σ)) from by
          rw [← Finset.sum_neg_distrib]; refine Finset.sum_bij (fun σ _ ↦ τ * σ)
            (fun σ hσ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [map_mul, hτs, (Finset.mem_filter.mp hσ).2]; decide⟩)
            (fun _ _ _ _ h ↦ mul_left_cancel h)
            (fun σ hσ ↦ ⟨τ * σ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [map_mul, hτs, (Finset.mem_filter.mp hσ).2]; decide⟩, by rw [← mul_assoc, Equiv.swap_mul_self, one_mul]⟩)
            (fun σ hσ ↦ by rw [hτf σ, map_mul, hτs, (Finset.mem_filter.mp hσ).2]; simp), add_neg_cancel] }
private noncomputable def tensorPowToExt (K M : Type*) [Field K] [AddCommGroup M] [Module K M] (k : ℕ) : TenPow K M k →ₗ[K] (⋀[K]^k M) :=
  PiTensorProduct.lift (exteriorPower.ιMulti K k).toMultilinearMap
private lemma tensorPowToExt_comp_extToTensorPow (k : ℕ) : (tensorPowToExt K M k).comp (extToTensorPow K M k) = ((k.factorial : K) • LinearMap.id : Module.End K (⋀[K]^k M)) := by
  apply exteriorPower.linearMap_ext; ext f
  simp only [LinearMap.compAlternatingMap_apply, LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply, extToTensorPow, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti, AlternatingMap.coe_mk, MultilinearMap.coe_mk, map_sum, map_zsmul, tensorPowToExt, PiTensorProduct.lift.tprod, AlternatingMap.coe_toMultilinearMap]
  have ht : ∀ σ : Equiv.Perm (Fin k), (Equiv.Perm.sign σ : ℤ) • exteriorPower.ιMulti K k (f ∘ σ) = exteriorPower.ιMulti K k f := fun σ ↦ by
    rw [(exteriorPower.ιMulti K k).map_perm, Units.smul_def, smul_smul, show (Equiv.Perm.sign σ : ℤ) * (Equiv.Perm.sign σ : ℤ) = 1 from by rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h], one_smul]
  simp_rw [ht, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]; rw [Nat.cast_smul_eq_nsmul K]
private lemma extToTensorPow_naturality (k : ℕ) (f : M →ₗ[K] N) : (PiTensorProduct.map (fun _ : Fin k ↦ f)).comp (extToTensorPow K M k) = (extToTensorPow K N k).comp (exteriorPower.map k f) :=
  exteriorPower.linearMap_ext <| AlternatingMap.ext fun _ ↦ by simp [extToTensorPow, exteriorPower.map_apply_ιMulti]; rfl
private lemma tensorPowToExt_naturality (k : ℕ) (f : M →ₗ[K] N) : (exteriorPower.map k f).comp (tensorPowToExt K M k) = (tensorPowToExt K N k).comp (PiTensorProduct.map (fun _ : Fin k ↦ f)) :=
  PiTensorProduct.ext <| MultilinearMap.ext fun _ ↦ by simp [tensorPowToExt, exteriorPower.map_apply_ιMulti]; rfl
private lemma isNegligible_extMap_of_lt_prime (p : ℕ) [Fact p.Prime] [CharP K p] [FiniteDimensional K M] [FiniteDimensional K N]
    {DM : Module.End K M} {DN : Module.End K N} (hDM : DM ^ p = 0) {f : M →ₗ[K] N} (hf : IsNegligible DM DN f) {k : ℕ} (hk1 : 1 ≤ k) (hkp : k < p) :
    IsNegligible (extMap k (1 + DM) - 1) (extMap k (1 + DN) - 1) (exteriorPower.map k f) := by
  have hfac := natCast_factorial_ne_zero (K := K) p hkp
  rw [show exteriorPower.map k f = ((k.factorial : K)⁻¹ • (tensorPowToExt K N k)).comp ((PiTensorProduct.map (fun _ : Fin k ↦ f)).comp (extToTensorPow K M k)) from
    exteriorPower.linearMap_ext <| AlternatingMap.ext fun u ↦ by
      have h1 := LinearMap.congr_fun (extToTensorPow_naturality k f) (exteriorPower.ιMulti K k u)
      have h2 := LinearMap.congr_fun (tensorPowToExt_comp_extToTensorPow (K := K) (M := N) k) (exteriorPower.map k f (exteriorPower.ιMulti K k u))
      simp only [LinearMap.compAlternatingMap_apply, LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply] at h1 h2 ⊢; rw [h1, h2, inv_smul_smul₀ hfac]]
  exact isNegligible_comp_left (isNegligible_comp_right (isNegligible_tenPow_map p hDM hf hk1)
    fun x ↦ by have h := LinearMap.congr_fun (extToTensorPow_naturality k (1 + DM)) x; simp only [LinearMap.comp_apply] at h; simp only [tenPowDiff, LinearMap.sub_apply, Module.End.one_apply, map_sub, extMap, h])
    fun z ↦ by have h := LinearMap.congr_fun (tensorPowToExt_naturality k (1 + DN)) z; simp only [LinearMap.comp_apply] at h; simp only [LinearMap.smul_apply, map_smul, tenPowDiff, LinearMap.sub_apply, Module.End.one_apply, map_sub, extMap, h]
private lemma isNegligible_extMap_one_add_sub_one_of_lt_prime (p : ℕ) [Fact p.Prime] [CharP K p] [FiniteDimensional K M]
    {DM : Module.End K M} (hDM : DM ^ p = 0) {ρ : Module.End K M} (hρ : IsNegligible DM DM ρ) {k : ℕ} (hkp : k < p) :
    IsNegligible (extMap k (1 + DM) - 1) (extMap k (1 + DM) - 1) (extMap k (1 + ρ) - 1) := by
  have hfac := natCast_factorial_ne_zero (K := K) p hkp
  rw [show extMap k (1 + ρ) - 1 = ((k.factorial : K)⁻¹ • (tensorPowToExt K M k)).comp ((PiTensorProduct.map (fun _ : Fin k ↦ (1 + ρ : Module.End K M)) - 1).comp (extToTensorPow K M k)) from
    exteriorPower.linearMap_ext <| AlternatingMap.ext fun u ↦ by
      have h1 := LinearMap.congr_fun (extToTensorPow_naturality k (1 + ρ)) (exteriorPower.ιMulti K k u)
      have h2 := LinearMap.congr_fun (tensorPowToExt_comp_extToTensorPow (K := K) (M := M) k) ((extMap k (1 + ρ) - 1) (exteriorPower.ιMulti K k u))
      simp only [LinearMap.compAlternatingMap_apply, LinearMap.comp_apply, LinearMap.sub_apply, Module.End.one_apply, LinearMap.smul_apply, LinearMap.id_apply, map_sub] at h1 h2 ⊢
      rw [h1, ← smul_sub, ← map_sub, ← map_sub, h2, inv_smul_smul₀ hfac]]
  exact isNegligible_comp_left (isNegligible_comp_right (isNegligible_tenPow_one_add_sub_one p hDM hρ k)
    fun x ↦ by have h := LinearMap.congr_fun (extToTensorPow_naturality k (1 + DM)) x; simp only [LinearMap.comp_apply] at h; simp only [tenPowDiff, LinearMap.sub_apply, Module.End.one_apply, map_sub, extMap, h])
    fun z ↦ by have h := LinearMap.congr_fun (tensorPowToExt_naturality k (1 + DM)) z; simp only [LinearMap.comp_apply] at h; simp only [LinearMap.smul_apply, map_smul, tenPowDiff, LinearMap.sub_apply, Module.End.one_apply, map_sub, extMap, h]
private lemma extTop_mem_span_stdBasis {a : ℕ} (f : Fin a → (Fin a → K)) : exteriorPower.ιMulti K a f ∈ Submodule.span K {exteriorPower.ιMulti K a (fun j : Fin a ↦ Pi.single (M := fun _ : Fin a ↦ K) j 1)} := by
  let e : Fin a → (Fin a → K) := fun j ↦ Pi.single (M := fun _ : Fin a ↦ K) j 1
  rw [show f = fun j ↦ ∑ i : Fin a, (f j i) • e i from funext fun j ↦ funext fun i ↦ by rw [Finset.sum_apply, Finset.sum_eq_single i]; · simp [e]; · intro t _ hti; simp [e, Pi.single_eq_of_ne hti.symm]; · intro h; exact absurd (Finset.mem_univ _) h]
  change (exteriorPower.ιMulti K a).toMultilinearMap _ ∈ _; rw [MultilinearMap.map_sum_finset]
  refine Submodule.sum_mem _ fun σ _ ↦ ?_; change (exteriorPower.ιMulti K a).toMultilinearMap _ ∈ _; rw [MultilinearMap.map_smul_univ]; refine Submodule.smul_mem _ _ ?_
  by_cases hinj : Function.Injective σ
  · let π : Equiv.Perm (Fin a) := Equiv.ofBijective σ (Finite.injective_iff_bijective.mp hinj)
    change exteriorPower.ιMulti K a (e ∘ π) ∈ _; rw [(exteriorPower.ιMulti K a).map_perm, Units.smul_def]
    exact Submodule.smul_of_tower_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
  · rw [Function.Injective] at hinj; push Not at hinj; obtain ⟨j₁, j₂, hσeq, hjne⟩ := hinj
    change exteriorPower.ιMulti K a (fun j ↦ e (σ j)) ∈ _; rw [(exteriorPower.ιMulti K a).map_eq_zero_of_eq _ (i := j₁) (j := j₂) (by simp [hσeq]) hjne]; exact Submodule.zero_mem _
private lemma extMap_top_one_add_eq_one_of_strictUpper {a : ℕ} {ρ : Module.End K (Fin a → K)} (hup : ∀ (j i : Fin a), j.1 ≤ i.1 → ρ (Pi.single (M := fun _ : Fin a ↦ K) j 1) i = 0) : extMap a (1 + ρ) = 1 := by
  let e : Fin a → (Fin a → K) := fun j ↦ Pi.single (M := fun _ : Fin a ↦ K) j 1
  have hρ_span : ∀ j : Fin a, ρ (e j) = ∑ i ∈ Finset.univ.filter (fun i : Fin a ↦ i.1 < j.1), (ρ (e j) i) • e i := fun j ↦ funext fun i ↦ by
    rw [Finset.sum_apply]; by_cases hij : i.1 < j.1
    · rw [Finset.sum_eq_single i]; · simp [e]; · intro t _ hti; simp [e, Pi.single_eq_of_ne hti.symm]; · intro h; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩) h
    · rw [hup j i (by omega)]; exact (Finset.sum_eq_zero fun t ht ↦ by simp [e, Pi.single_eq_of_ne (show i ≠ t from fun h ↦ by have := (Finset.mem_filter.mp ht).2; subst h; omega)]).symm
  have hstep : ∀ k ≤ a, exteriorPower.ιMulti K a (fun j : Fin a ↦ if j.1 < k then (1 + ρ) (e j) else e j) = exteriorPower.ιMulti K a e := fun k ↦ by
    induction k with | zero => intro _; simp | succ k ih =>
      intro hka; let j₀ : Fin a := ⟨k, by omega⟩
      have hkill : ∀ (m : ℕ) (hm : m < a), m < k → exteriorPower.ιMulti K a (Function.update (fun j : Fin a ↦ if j.1 < k then (1 + ρ) (e j) else e j) j₀ (e ⟨m, hm⟩)) = 0 := by
        intro m; induction m using Nat.strong_induction_on with | _ m ihm =>
          intro hm hmk; let t : Fin a := ⟨m, hm⟩
          rw [show e t = (1 + ρ) (e t) - ρ (e t) by simp, (exteriorPower.ιMulti K a).map_update_sub,
            (exteriorPower.ιMulti K a).map_eq_zero_of_eq _ (i := t) (j := j₀)
              (by simp [show t ≠ j₀ from fun h ↦ by have := congrArg Fin.val h; dsimp [t, j₀] at this; omega, t, hmk])
              (fun h ↦ by have := congrArg Fin.val h; dsimp [t, j₀] at this; omega),
            zero_sub, neg_eq_zero, hρ_span t, (exteriorPower.ιMulti K a).map_update_sum]
          exact Finset.sum_eq_zero fun s hs ↦ by rw [(exteriorPower.ιMulti K a).map_update_smul, ihm s.1 (Finset.mem_filter.mp hs).2 s.2 (by omega), smul_zero]
      rw [show (fun j : Fin a ↦ if j.1 < k + 1 then (1 + ρ) (e j) else e j) = Function.update (fun j : Fin a ↦ if j.1 < k then (1 + ρ) (e j) else e j) j₀ (e j₀ + ρ (e j₀)) from
          funext fun j ↦ by by_cases hj : j = j₀; · subst hj; simp [j₀]; · simp [hj, show (j.1 < k + 1) ↔ (j.1 < k) from by have : j.1 ≠ k := fun h ↦ hj (Fin.ext h); omega],
        (exteriorPower.ιMulti K a).map_update_add,
        show Function.update (fun j : Fin a ↦ if j.1 < k then (1 + ρ) (e j) else e j) j₀ (e j₀) = fun j ↦ if j.1 < k then (1 + ρ) (e j) else e j from funext fun j ↦ by by_cases hj : j = j₀; · subst hj; simp [j₀]; · simp [hj],
        show exteriorPower.ιMulti K a (Function.update _ j₀ (ρ (e j₀))) = 0 by rw [hρ_span j₀, (exteriorPower.ιMulti K a).map_update_sum]; exact Finset.sum_eq_zero fun s hs ↦ by rw [(exteriorPower.ιMulti K a).map_update_smul, hkill s.1 s.2 (Finset.mem_filter.mp hs).2, smul_zero],
        add_zero, ih (by omega)]
  have hgen : extMap a (1 + ρ) (exteriorPower.ιMulti K a e) = exteriorPower.ιMulti K a e := by
    have h := hstep a le_rfl; rw [show (fun j : Fin a ↦ if j.1 < a then (1 + ρ) (e j) else e j) = (1 + ρ) ∘ e from funext fun j ↦ by simp [j.2]] at h
    simpa [extMap, exteriorPower.map_apply_ιMulti] using h
  refine exteriorPower.linearMap_ext <| AlternatingMap.ext fun f ↦ ?_
  rcases Submodule.mem_span_singleton.mp (extTop_mem_span_stdBasis f) with ⟨c, hc⟩
  simp only [LinearMap.compAlternatingMap_apply, Module.End.one_apply, ← hc, map_smul, hgen]
private lemma extMap_prime_eq_zero_of_rad (p : ℕ) [Fact p.Prime] [CharP K p] [FiniteDimensional K N] {a : ℕ} (ha1 : 1 ≤ a) (hap : a ≤ p)
    {DN : Module.End K N} (hDN : DN ^ p = 0) {T : (Fin a → K) →ₗ[K] N} (hT : IsInRad p (shift K a) DN T) : exteriorPower.map p T = 0 := by
  by_cases hlt : a < p
  · haveI : Subsingleton (⋀[K]^p (Fin a → K)) := Module.finrank_zero_iff.mp (by rw [exteriorPower.finrank_eq, finrank_fin_fun, Nat.choose_eq_zero_of_lt hlt])
    exact LinearMap.ext fun x ↦ by rw [Subsingleton.elim x 0, map_zero, LinearMap.zero_apply]
  · obtain rfl : a = p := by omega
    rcases hT with ⟨_, h0⟩
    have hmem : Pi.single (M := fun _ : Fin a ↦ K) ⟨0, ha1⟩ (1 : K) ∈ layerNum (shift K a) a := by
      refine ⟨LinearMap.mem_ker.mpr (funext fun i ↦ by rw [shift_apply_val]; split_ifs with h; · exact Pi.single_eq_of_ne (fun heq ↦ by have := congrArg Fin.val heq; dsimp at this; omega); · rfl),
        ⟨Pi.single (M := fun _ : Fin a ↦ K) ⟨a - 1, by omega⟩ 1, funext fun i ↦ by
          rw [shift_pow_apply]; split_ifs with h
          · have hi0 : i = ⟨0, ha1⟩ := Fin.ext (by omega); subst hi0; rw [show (⟨0 + (a - 1), h⟩ : Fin a) = ⟨a - 1, by omega⟩ from Fin.ext (by dsimp; omega), Pi.single_eq_same, Pi.single_eq_same]
          · exact (Pi.single_eq_of_ne (fun hi0 ↦ h (by rw [hi0]; dsimp; omega))).symm⟩⟩
    have hFa := LinearMap.congr_fun (h0 a ha1 le_rfl) (Submodule.Quotient.mk ⟨_, hmem⟩)
    simp only [bottomLayerHom_mkQ, LinearMap.zero_apply, Submodule.Quotient.mk_eq_zero] at hFa
    have hr : T (Pi.single (M := fun _ : Fin a ↦ K) ⟨0, ha1⟩ 1) ∈ LinearMap.range (DN ^ a) := hFa.2
    rw [hDN, LinearMap.range_zero, Submodule.mem_bot] at hr
    have hgen : exteriorPower.map a T (exteriorPower.ιMulti K a (fun j : Fin a ↦ Pi.single (M := fun _ : Fin a ↦ K) j 1)) = 0 := by
      rw [exteriorPower.map_apply_ιMulti]; exact (exteriorPower.ιMulti K a).map_coord_zero ⟨0, ha1⟩ hr
    refine exteriorPower.linearMap_ext <| AlternatingMap.ext fun f ↦ ?_
    rcases Submodule.mem_span_singleton.mp (extTop_mem_span_stdBasis f) with ⟨c, hc⟩
    simp only [LinearMap.compAlternatingMap_apply, LinearMap.zero_apply, ← hc, map_smul, hgen, smul_zero]
private lemma singleBlock_rad_extMap_sub_one_isNegligible (p : ℕ) [Fact p.Prime] [CharP K p] {a : ℕ} (ha1 : 1 ≤ a) (hap : a ≤ p)
    {ρ : Module.End K (Fin a → K)} (hρ : IsInRad p (shift K a) (shift K a) ρ) (n : ℕ) :
    IsNegligible (extMap n (1 + shift K a) - 1) (extMap n (1 + shift K a) - 1) (extMap n (1 + ρ) - 1) := by
  have hD : shift K a ^ p = 0 := shift_pow_eq_zero_of_le K hap
  by_cases hnp : n < p
  · exact isNegligible_extMap_one_add_sub_one_of_lt_prime p hD (isInRad_isNegligible p hD hD hρ) hnp
  · by_cases hna : n = a
    · subst hna; rw [extMap_top_one_add_eq_one_of_strictUpper (rad_jordanBlock_strictUpper p ha1 hap hρ).1, sub_self]; exact isNegligible_zero _ _
    · haveI : Subsingleton (⋀[K]^n (Fin a → K)) := Module.finrank_zero_iff.mp (by rw [exteriorPower.finrank_eq, finrank_fin_fun, Nat.choose_eq_zero_of_lt (by omega)])
      rw [show extMap n (1 + ρ) - 1 = 0 from LinearMap.ext fun _ ↦ Subsingleton.elim _ _]; exact isNegligible_zero _ _
private lemma singleBlock_rad_extMap_isNegligible (p : ℕ) [Fact p.Prime] [CharP K p] [FiniteDimensional K N] {a : ℕ} (ha1 : 1 ≤ a) (hap : a ≤ p)
    {DN : Module.End K N} (hDN : DN ^ p = 0) {T : (Fin a → K) →ₗ[K] N} (hT : IsInRad p (shift K a) DN T) {k : ℕ} (hk : 1 ≤ k) :
    IsNegligible (extMap k (1 + shift K a) - 1) (extMap k (1 + DN) - 1) (exteriorPower.map k T) := by
  have hD : shift K a ^ p = 0 := shift_pow_eq_zero_of_le K hap
  by_cases hkp : k < p
  · exact isNegligible_extMap_of_lt_prime p hD (isInRad_isNegligible p hD hDN hT) hk hkp
  · by_cases hkeq : k = p
    · rw [hkeq, extMap_prime_eq_zero_of_rad p ha1 hap hDN hT]; exact isNegligible_zero _ _
    · haveI : Subsingleton (⋀[K]^k (Fin a → K)) := Module.finrank_zero_iff.mp (by rw [exteriorPower.finrank_eq, finrank_fin_fun, Nat.choose_eq_zero_of_lt (by omega)])
      rw [show exteriorPower.map k T = 0 from LinearMap.ext fun x ↦ by rw [Subsingleton.elim x 0, map_zero, LinearMap.zero_apply]]; exact isNegligible_zero _ _
private noncomputable def extAlgProdSummand (K M N : Type*) [Field K] [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N] (r : ℕ) (i : Fin (r + 1)) : (⋀[K]^i.1 M) ⊗[K] (⋀[K]^(r - i.1) N) →ₗ[K] ⋀[K]^r (M × N) :=
  TensorProduct.lift <| ((exteriorPower.wedge K (M × N) i.1 (r - i.1)).compl₁₂
    (exteriorPower.map i.1 (LinearMap.inl K M N)) (exteriorPower.map (r - i.1) (LinearMap.inr K M N))).compr₂
      (LinearEquiv.ofEq _ _ (congrArg (fun d ↦ ⋀[K]^d (M × N)) (by have := i.2; omega))).toLinearMap
private noncomputable def extAlgProdEquiv (K M N : Type*) [Field K] [AddCommGroup M] [Module K M] [FiniteDimensional K M] [AddCommGroup N] [Module K N] [FiniteDimensional K N] (r : ℕ) : (∀ i : Fin (r + 1), (⋀[K]^i.1 M) ⊗[K] (⋀[K]^(r - i.1) N)) ≃ₗ[K] ⋀[K]^r (M × N) :=
  let toF := ∑ i : Fin (r + 1), (extAlgProdSummand K M N r i).comp (LinearMap.proj i)
  have hsurj : Function.Surjective toF := by
    classical
    rw [← LinearMap.range_eq_top, eq_top_iff, ← exteriorPower.ιMulti_span K r (M × N), Submodule.span_le]; rintro _ ⟨v, rfl⟩
    rw [show v = (fun k ↦ LinearMap.inl K M N (v k).1) + (fun k ↦ LinearMap.inr K M N (v k).2) from funext fun k ↦ by ext <;> simp]
    change (exteriorPower.ιMulti K r (M := M × N)).toMultilinearMap _ ∈ _
    rw [(exteriorPower.ιMulti K r (M := M × N)).toMultilinearMap.map_add_univ]; refine Submodule.sum_mem _ fun s _ ↦ ?_
    set i := s.card; have hi : i ≤ r := (Finset.card_le_univ s).trans (by simp)
    have hsc : sᶜ.card = r - i := by simpa [Fintype.card_fin] using Finset.card_compl s
    have hsum : i + (r - i) = r := Nat.add_sub_of_le hi
    let e₁ : Fin i ≃ {k : Fin r // k ∈ s} := s.equivFin.symm
    let e₂ : Fin (r - i) ≃ {k : Fin r // k ∉ s} := ((finCongr hsc.symm).trans (sᶜ).equivFin.symm).trans (Equiv.subtypeEquivRight fun _ ↦ Finset.mem_compl)
    let σ : Equiv.Perm (Fin r) := ((finCongr hsum.symm).trans finSumFinEquiv.symm).trans ((Equiv.sumCongr e₁ e₂).trans (Equiv.sumCompl (· ∈ s)))
    let u : Fin i → M := fun j ↦ (v (e₁ j).1).1; let w : Fin (r - i) → N := fun j ↦ (v (e₂ j).1).2
    have hfun : (s.piecewise (fun k ↦ LinearMap.inl K M N (v k).1) (fun k ↦ LinearMap.inr K M N (v k).2)) ∘ σ =
        Fin.append (LinearMap.inl K M N ∘ u) (LinearMap.inr K M N ∘ w) ∘ Fin.cast hsum.symm := funext fun k ↦ by
      simp only [Function.comp_apply, σ, Equiv.trans_apply, finCongr_apply]; generalize Fin.cast hsum.symm k = k'
      refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) k'
      · rw [Fin.append_left, show finSumFinEquiv.symm (Fin.castAdd (r - i) j) = Sum.inl j from finSumFinEquiv.injective (by simp)]; simpa using Finset.piecewise_eq_of_mem _ _ _ (e₁ j).2
      · rw [Fin.append_right, show finSumFinEquiv.symm (Fin.natAdd i j) = Sum.inr j from finSumFinEquiv.injective (by simp)]; simpa using Finset.piecewise_eq_of_notMem _ _ _ (e₂ j).2
    have hmem : extAlgProdSummand K M N r ⟨i, by omega⟩ (exteriorPower.ιMulti K i u ⊗ₜ exteriorPower.ιMulti K (r - i) w) ∈ LinearMap.range toF :=
      ⟨Pi.single ⟨i, by omega⟩ _, by simp only [toF, LinearMap.coe_sum, Finset.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply]; rw [Finset.sum_eq_single (⟨i, by omega⟩ : Fin (r + 1)) (fun _ _ hj ↦ by simp [Pi.single_eq_of_ne hj]) (fun h ↦ absurd (Finset.mem_univ _) h)]; simp⟩
    have hperm := (exteriorPower.ιMulti K r (M := M × N)).map_perm (s.piecewise (fun k ↦ LinearMap.inl K M N (v k).1) (fun k ↦ LinearMap.inr K M N (v k).2)) σ
    rw [hfun, (fun {a b : ℕ} (h : a = b) (f : Fin a → M × N) ↦ by subst h; rfl : ∀ {a b} (h : a = b) f, exteriorPower.ιMulti K b (f ∘ Fin.cast h.symm) = LinearEquiv.ofEq _ _ (congrArg (fun d ↦ ⋀[K]^d (M × N)) h) (exteriorPower.ιMulti K a f)) hsum] at hperm
    have h1 : (Equiv.Perm.sign σ) • exteriorPower.ιMulti K r _ = extAlgProdSummand K M N r ⟨i, by omega⟩ (exteriorPower.ιMulti K i u ⊗ₜ exteriorPower.ιMulti K (r - i) w) := by rw [← hperm]; simp [extAlgProdSummand, exteriorPower.wedge_ιMulti]
    change exteriorPower.ιMulti K r _ ∈ _
    rw [show exteriorPower.ιMulti K r _ = (Equiv.Perm.sign σ) • extAlgProdSummand K M N r ⟨i, by omega⟩ (exteriorPower.ιMulti K i u ⊗ₜ exteriorPower.ιMulti K (r - i) w) by rw [← h1, ← mul_smul, Int.units_mul_self, one_smul], Units.smul_def]
    exact Submodule.smul_of_tower_mem _ _ hmem
  LinearEquiv.ofBijective toF ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank (extProdEquiv K M N r).finrank_eq).mpr hsurj, hsurj⟩
private def mapSubsetEquiv {X : Type*} [DecidableEq X] (r : ℕ) (σ : Equiv.Perm X) : Equiv.Perm (Set.powersetCard X r) where
  toFun s := ⟨s.1.map σ.toEmbedding, by change (s.1.map σ.toEmbedding).card = r; rw [Finset.card_map]; exact s.2⟩
  invFun s := ⟨s.1.map σ.symm.toEmbedding, by change (s.1.map σ.symm.toEmbedding).card = r; rw [Finset.card_map]; exact s.2⟩
  left_inv s := Subtype.ext (by ext x; simp)
  right_inv s := Subtype.ext (by ext x; simp)
private lemma mapSubsetEquiv_pow {X : Type*} [DecidableEq X] (r : ℕ) (σ : Equiv.Perm X) (n : ℕ) (s : Set.powersetCard X r) : ((mapSubsetEquiv r σ ^ n) s : Finset X) = s.1.map (σ ^ n).toEmbedding := by
  induction n with
  | zero => ext x; simp
  | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply]; ext x; change x ∈ ((mapSubsetEquiv r σ ^ n) s).1.map σ.toEmbedding ↔ _; rw [ih]; simp [pow_succ']
private lemma extMap_permOp_basis {X : Type*} [Fintype X] [LinearOrder X] (r : ℕ) (σ : Equiv.Perm X) (S : Set.powersetCard X r) : ∃ π : Equiv.Perm (Fin r), (∀ i, σ (Set.powersetCard.ofFinEmbEquiv.symm S i) = Set.powersetCard.ofFinEmbEquiv.symm (mapSubsetEquiv r σ S) (π i)) ∧
      extMap r (permOp K σ) ((Pi.basisFun K X).exteriorPower r S) = (Equiv.Perm.sign π : K) • (Pi.basisFun K X).exteriorPower r (mapSubsetEquiv r σ S) := by
  let S' := mapSubsetEquiv r σ S
  have hmem : ∀ i : Fin r, σ (Set.powersetCard.ofFinEmbEquiv.symm S i) ∈ S'.1 := fun i ↦ Finset.mem_map.mpr
    ⟨_, by rw [show Set.powersetCard.ofFinEmbEquiv.symm S i = S.1.orderEmbOfFin S.2 i from congrArg (fun f : Fin r ↪o X ↦ f i) (Set.powersetCard.ofFinEmbEquiv_symm_apply S)]; exact Finset.orderEmbOfFin_mem S.1 S.2 i, rfl⟩
  let fπ : Fin r → Fin r := fun i ↦ (S'.1.orderIsoOfFin S'.2).symm ⟨σ (Set.powersetCard.ofFinEmbEquiv.symm S i), hmem i⟩
  have hfπ : Function.Injective fπ := fun i j h ↦ (Set.powersetCard.ofFinEmbEquiv.symm S).injective (σ.injective (by
    have h1 := congrArg (fun a ↦ ((S'.1.orderIsoOfFin S'.2) a : X)) h; simp only [fπ, OrderIso.apply_symm_apply] at h1; exact h1))
  let π : Equiv.Perm (Fin r) := Equiv.ofBijective fπ ⟨hfπ, Finite.injective_iff_surjective.mp hfπ⟩
  have hπ_eq : ∀ i, σ (Set.powersetCard.ofFinEmbEquiv.symm S i) = Set.powersetCard.ofFinEmbEquiv.symm S' (π i) := fun i ↦ by
    rw [show Set.powersetCard.ofFinEmbEquiv.symm S' (π i) = (S'.1.orderIsoOfFin S'.2) (π i) from congrArg (fun f : Fin r ↪o X ↦ f (π i)) (Set.powersetCard.ofFinEmbEquiv_symm_apply S')]
    change _ = ((S'.1.orderIsoOfFin S'.2) (fπ i) : X); simp [fπ]
  refine ⟨π, hπ_eq, ?_⟩
  rw [exteriorPower.basis_apply, exteriorPower.basis_apply, exteriorPower.ιMulti_family, exteriorPower.ιMulti_family, extMap, exteriorPower.map_apply_ιMulti,
    show permOp K σ ∘ (Pi.basisFun K X ∘ Set.powersetCard.ofFinEmbEquiv.symm S) = (Pi.basisFun K X ∘ Set.powersetCard.ofFinEmbEquiv.symm S') ∘ π from
      funext fun i ↦ by simp only [Function.comp_apply, Pi.basisFun_apply, permOp_single, hπ_eq],
    (exteriorPower.ιMulti K r).map_perm, Units.smul_def, ← Int.cast_smul_eq_zsmul K]
private lemma blockCount_extMap_permOp_prime (p : ℕ) [Fact p.Prime] [CharP K p] (hp_odd : Odd p) (m' r : ℕ) : let X := Fin m' × ZMod p
    let σ : Equiv.Perm X := ⟨fun x ↦ (x.1, x.2 + 1), fun x ↦ (x.1, x.2 - 1), fun ⟨_, _⟩ ↦ by simp, fun ⟨_, _⟩ ↦ by simp⟩
    (∀ d, d ≠ 1 → d < p → blockCount (extMap r (permOp K σ)) d = 0) ∧
    blockCount (extMap r (permOp K σ)) 1 = if p ∣ r then Nat.choose m' (r / p) else 0 := by
  classical
  have hp : p.Prime := Fact.out; haveI : NeZero p := ⟨hp.ne_zero⟩
  intro X σ
  have hσ_pow : ∀ t (x : X), (σ ^ t) x = (x.1, x.2 + t) := fun t x ↦ by
    induction t with | zero => simp | succ t ih => rw [pow_succ', Equiv.Perm.mul_apply, ih]; simp [σ, Nat.cast_succ, add_assoc]
  have hσp : σ ^ p = 1 := by ext ⟨_, _⟩ <;> simp [hσ_pow]
  letI : LinearOrder X := LinearOrder.lift' (Fintype.equivFin X) (Fintype.equivFin X).injective
  let I := Set.powersetCard X r; let τ : Equiv.Perm I := mapSubsetEquiv r σ
  have hτp : τ ^ (p ^ 1) = 1 := by rw [pow_one]; ext s x; change x ∈ ((mapSubsetEquiv r σ ^ p) s : Finset X) ↔ _; rw [mapSubsetEquiv_pow, hσp]; simp
  let b := (Pi.basisFun K X).exteriorPower r
  let M : Module.End K (I → K) := b.equivFun.conj (extMap r (permOp K σ))
  have hM_pow : M ^ (p ^ 1) = 1 := by
    have hconj : ∀ t, M ^ t = b.equivFun.conj (extMap r (permOp K σ) ^ t) := fun t ↦ by
      induction t with | zero => exact LinearMap.ext fun _ ↦ by simp [LinearEquiv.conj_apply] | succ t ih => exact LinearMap.ext fun _ ↦ by rw [pow_succ', pow_succ', Module.End.mul_apply, ih]; simp [M, LinearEquiv.conj_apply]
    rw [hconj, pow_one, extMap_pow, ← permOp_pow, hσp, permOp_one, extMap_one]; exact LinearMap.ext fun _ ↦ by simp [LinearEquiv.conj_apply]
  have hstep : ∀ u : I, ∃ π : Equiv.Perm (Fin r), M (Pi.single u 1) = (Equiv.Perm.sign π : K) • Pi.single (τ u) 1 := fun u ↦ by
    obtain ⟨π, _, hπ⟩ := extMap_permOp_basis (K := K) r σ u
    refine ⟨π, ?_⟩
    simp only [M, LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_coe]
    rw [show b.equivFun.symm (Pi.single u 1) = b u from b.equivFun.injective (by simp [Basis.equivFun_self, Pi.single_apply, eq_comm]),
      hπ, map_smul]; congr 1; funext v; simp [Basis.equivFun_self, Pi.single_apply, eq_comm]
  choose πs hM_single using hstep
  have hbc : ∀ d, d * blockCount (extMap r (permOp K σ)) d = (Finset.univ.filter fun u : I ↦ 0 < d ∧ (τ ^ d) u = u ∧ ∀ t : Fin d, 0 < t.1 → (τ ^ t.1) u ≠ u).card := fun d ↦ by
    rw [blockCount_conj _ _ b.equivFun (fun _ ↦ by simp [M, LinearEquiv.conj_apply]) d]
    exact blockCount_monomial_perm p 1 τ hτp M hM_pow (fun u ↦ (Equiv.Perm.sign (πs u) : K))
      (fun u ↦ by rcases Int.units_eq_one_or (Equiv.Perm.sign (πs u)) with h | h <;> rw [h] <;> simp) hM_single d
  refine ⟨fun d hd1 hdp ↦ ?_, ?_⟩
  · by_cases hd0 : d = 0
    · subst hd0; exact blockCount_zero _
    · have h0 : d * blockCount (extMap r (permOp K σ)) d = 0 := by
        rw [hbc d, Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro u _ ⟨_, hfix, hmin⟩
        exact hmin ⟨1, by omega⟩ Nat.one_pos (by rw [pow_one]; exact perm_fix_of_pow_prime_fix hp (by simpa using hτp) (by omega) hdp hfix)
      exact (mul_eq_zero.mp h0).resolve_left hd0
  · have h1 := hbc 1; rw [one_mul] at h1; rw [h1]
    have hfilt : (Finset.univ.filter fun u : I ↦ 0 < 1 ∧ (τ ^ 1) u = u ∧ ∀ t : Fin 1, 0 < t.1 → (τ ^ t.1) u ≠ u) = Finset.univ.filter fun u : I ↦ τ u = u := by
      ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Nat.one_pos, pow_one, iff_self_and]; intro _ t ht; omega
    rw [hfilt]
    have hfix_iff : ∀ u : I, τ u = u ↔ ∀ i a b, (i, a) ∈ (u : Finset X) → (i, b) ∈ (u : Finset X) := fun u ↦ ⟨fun hu i a b ha ↦ by
      have hiter : ∀ n : ℕ, (i, a + (n : ZMod p)) ∈ (u : Finset X) := fun n ↦ by
        have hmap : (u : Finset X).map (σ ^ n).toEmbedding = u.1 := by
          rw [← mapSubsetEquiv_pow]; exact congrArg Subtype.val (show (τ ^ n) u = u by induction n with | zero => simp | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, hu])
        rw [← hmap]; exact Finset.mem_map.mpr ⟨(i, a), ha, hσ_pow n (i, a)⟩
      simpa [ZMod.natCast_zmod_val] using hiter (b - a).val,
      fun hall ↦ Subtype.ext (by ext ⟨i, a⟩; simp only [τ, mapSubsetEquiv, Equiv.coe_fn_mk, Finset.mem_map, Equiv.toEmbedding_apply]; exact ⟨fun ⟨⟨j, b⟩, hjb, hEq⟩ ↦ (congrArg Prod.fst hEq) ▸ hall j b a hjb, fun hia ↦ ⟨(i, a - 1), hall i a (a - 1) hia, by simp [σ]⟩⟩)⟩
    have hu_prod : ∀ u : I, τ u = u → (u : Finset X) = u.1.image Prod.fst ×ˢ (Finset.univ : Finset (ZMod p)) := fun u hu ↦ by
      ext ⟨i, a⟩; simp only [Finset.mem_product, Finset.mem_image, Finset.mem_univ, and_true]
      exact ⟨fun hia ↦ ⟨(i, a), hia, rfl⟩, fun ⟨⟨j, b⟩, hjb, hji⟩ ↦ hji ▸ (hfix_iff u).mp hu j b a hjb⟩
    by_cases hpr : p ∣ r
    · simp only [hpr, ↓reduceIte]; obtain ⟨k, hk⟩ := hpr; rw [hk, Nat.mul_div_cancel_left k hp.pos]
      conv_rhs => rw [← Fintype.card_fin m', ← Finset.card_univ, ← Finset.card_powersetCard k (Finset.univ : Finset (Fin m'))]
      exact (Finset.card_bij (fun A hA ↦ ⟨A ×ˢ (Finset.univ : Finset (ZMod p)), by change (A ×ˢ _).card = p * k; rw [Finset.card_product, (Finset.mem_powersetCard.mp hA).2, Finset.card_univ, ZMod.card p, mul_comm]⟩)
        (fun A _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hfix_iff _).mpr fun i _ b ha ↦ Finset.mem_product.mpr ⟨(Finset.mem_product.mp ha).1, Finset.mem_univ b⟩⟩)
        (fun A₁ _ A₂ _ hEq ↦ by ext i; have hiff := iff_of_eq (congrArg (fun u : I ↦ (i, (0 : ZMod p)) ∈ (u : Finset X)) hEq); simpa [Finset.mem_product] using hiff)
        (fun u hu ↦ by
          have hue := hu_prod u (Finset.mem_filter.mp hu).2
          have hAc : (u.1.image Prod.fst).card = k := Nat.eq_of_mul_eq_mul_left hp.pos (by have hc := u.2; rw [hue, Finset.card_product, Finset.card_univ, ZMod.card p] at hc; linarith)
          exact ⟨u.1.image Prod.fst, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hAc⟩, Subtype.ext hue.symm⟩)).symm
    · simp only [hpr, ↓reduceIte]; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro u _ hu; have hc := u.2; rw [hu_prod u hu, Finset.card_product, Finset.card_univ, ZMod.card p] at hc; exact hpr ⟨_, by linarith⟩
private def subquotEquivBottomLayerOne (D : Module.End K M) : Subquot (LinearMap.ker D) (LinearMap.range D) ≃ₗ[K] BottomLayer D 1 :=
  LinearEquiv.ofLinear
    (Submodule.liftQ _ ((layerDen D 1).mkQ.comp ⟨⟨fun v ↦ ⟨v.1, v.2, ⟨v.1, by simp⟩⟩, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩)
      (fun v hv ↦ by rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]; exact ⟨v.2, by simpa [pow_one] using hv⟩))
    (Submodule.liftQ _ (((LinearMap.range D).comap (LinearMap.ker D).subtype).mkQ.comp ⟨⟨fun v ↦ ⟨v.1, v.2.1⟩, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩)
      (fun v hv ↦ by rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]; simpa [pow_one] using hv.2))
    (LinearMap.ext fun z ↦ by rcases Submodule.Quotient.mk_surjective _ z with ⟨_, rfl⟩; rfl)
    (LinearMap.ext fun z ↦ by rcases Submodule.Quotient.mk_surjective _ z with ⟨_, rfl⟩; rfl)
private lemma normWedgeLift_comp_sec_injective (p : ℕ) [Fact p.Prime] (hp_odd : Odd p) (d n : ℕ) (σ : Equiv.Perm (Fin d × ZMod p)) (hσ : ∀ x : Fin d × ZMod p, σ x = (x.1, x.2 + 1)) (hσ_pow : ∀ (t : ℕ) (x : Fin d × ZMod p), (σ ^ t) x = (x.1, x.2 + t)) (hσ_p : σ ^ p = 1) (hy_p : (permOp (ZMod p) σ) ^ p = 1) (sec : (Fin d → ZMod p) →ₗ[ZMod p] ((Fin d × ZMod p) → ZMod p)) (hsec_single : ∀ i : Fin d, sec (Pi.single i 1) = Pi.single (i, (0 : ZMod p)) 1) : Function.Injective ((normWedgeLift p hp_odd (permOp (ZMod p) σ) hy_p n).comp (exteriorPower.map n sec)) := by
  classical
  have hp : p.Prime := Fact.out; haveI : NeZero p := ⟨hp.ne_zero⟩
  let X := Fin d × ZMod p; let N := X → ZMod p; let y : Module.End (ZMod p) N := permOp (ZMod p) σ; let Dnp := extMap (n * p) y - 1
  letI : LinearOrder X := LinearOrder.lift' (Fintype.equivFin X) (Fintype.equivFin X).injective
  let bd := (Pi.basisFun (ZMod p) (Fin d)).exteriorPower n; let bX := (Pi.basisFun (ZMod p) X).exteriorPower (n * p)
  let preimg (A : Set.powersetCard (Fin d) n) : Set.powersetCard X (n * p) :=
    ⟨A.1 ×ˢ (Finset.univ : Finset (ZMod p)), by change (A.1 ×ˢ _).card = n * p; rw [Finset.card_product, A.2, Finset.card_univ, ZMod.card]⟩
  have hpm : ∀ A (x : X), x ∈ (preimg A).1 ↔ x.1 ∈ A.1 := fun A ⟨i, a⟩ ↦ by simp [preimg, Finset.mem_product]
  have hpi : Function.Injective preimg := fun A₁ A₂ hEq ↦ Subtype.ext (by ext i; have h := iff_of_eq (congrArg (fun S : Set.powersetCard X (n * p) ↦ (i, (0 : ZMod p)) ∈ S.1) hEq); rwa [hpm, hpm] at h)
  have hpst : ∀ A, mapSubsetEquiv (n * p) σ (preimg A) = preimg A := fun A ↦ Subtype.ext (by
    ext ⟨i, a⟩; simp only [mapSubsetEquiv, Equiv.coe_fn_mk, Finset.mem_map, Equiv.toEmbedding_apply, hpm]
    exact ⟨fun ⟨⟨j, b⟩, hj, hEq⟩ ↦ (by rw [hσ] at hEq; exact congrArg Prod.fst hEq : j = i) ▸ hj, fun hi ↦ ⟨(i, a - 1), hi, by rw [hσ]; exact Prod.ext rfl (by ring)⟩⟩)
  have hφ_kill : ∀ S : Set.powersetCard X (n * p), mapSubsetEquiv (n * p) σ S = S → ∀ z, bX.repr (Dnp z) S = 0 := fun S hS z ↦ by
    refine LinearMap.congr_fun (bX.ext fun T ↦ ?_) z (f := ((Finsupp.lapply S).comp bX.repr.toLinearMap).comp Dnp) (g := 0)
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, Finsupp.lapply_apply, LinearMap.zero_apply, Dnp, LinearMap.sub_apply, Module.End.one_apply, map_sub]
    obtain ⟨π, hπ_eq, hπ⟩ := extMap_permOp_basis (K := ZMod p) (n * p) σ T
    rw [show extMap (n * p) y (bX T) = (Equiv.Perm.sign π : ZMod p) • bX (mapSubsetEquiv (n * p) σ T) from hπ, map_smul, Finsupp.smul_apply, smul_eq_mul, bX.repr_self, bX.repr_self, Finsupp.single_apply, Finsupp.single_apply]
    by_cases hTS : T = S
    · subst hTS; rw [hS]
      have hπp : π ^ p = 1 := Equiv.ext fun t ↦ (Set.powersetCard.ofFinEmbEquiv.symm T).injective (by
        have hit : ∀ k t, (σ ^ k) (Set.powersetCard.ofFinEmbEquiv.symm T t) = Set.powersetCard.ofFinEmbEquiv.symm T ((π ^ k) t) := fun k ↦ by
          induction k with | zero => intro _; simp | succ k ih => intro t; rw [pow_succ', Equiv.Perm.mul_apply, ih, hπ_eq, hS, ← Equiv.Perm.mul_apply, ← pow_succ']
        rw [← hit p t, hσ_p]; simp)
      simp [perm_sign_eq_one_of_pow_prime hp_odd hπp]
    · simp [hTS, show mapSubsetEquiv (n * p) σ T ≠ S from fun h ↦ hTS ((mapSubsetEquiv (n * p) σ).injective (h.trans hS.symm))]
  let φBar (A : Set.powersetCard (Fin d) n) : Subquot (LinearMap.ker Dnp) (LinearMap.range Dnp) →ₗ[ZMod p] ZMod p :=
    Submodule.liftQ _ (((Finsupp.lapply (preimg A)).comp bX.repr.toLinearMap).comp (LinearMap.ker Dnp).subtype)
      (fun u ⟨w₀, hw₀⟩ ↦ by change bX.repr u.1 (preimg A) = 0; rw [← hw₀]; exact hφ_kill (preimg A) (hpst A) w₀)
  have hΘb : ∀ B : Set.powersetCard (Fin d) n, ∃ π : Equiv.Perm (Fin (n * p)),
      normWedge p y n (sec ∘ (Pi.basisFun (ZMod p) (Fin d) ∘ Set.powersetCard.ofFinEmbEquiv.symm B)) = (Equiv.Perm.sign π : ZMod p) • bX (preimg B) := fun B ↦ by
    let fB := Set.powersetCard.ofFinEmbEquiv.symm B; let S := preimg B
    let g_raw : Fin (n * p) → X := fun t ↦ (fB ⟨t.1 / p, (Nat.div_lt_iff_lt_mul hp.pos).mpr t.2⟩, ((t.1 % p : ℕ) : ZMod p))
    have hgi : Function.Injective g_raw := fun t₁ t₂ hEq ↦ Fin.ext (by
      have h1 : t₁.1 / p = t₂.1 / p := congrArg Fin.val (fB.injective (congrArg Prod.fst hEq))
      have h2 : t₁.1 % p = t₂.1 % p := by have hz := congrArg ZMod.val (congrArg Prod.snd hEq); dsimp [g_raw] at hz; rwa [ZMod.val_natCast_of_lt (Nat.mod_lt _ hp.pos), ZMod.val_natCast_of_lt (Nat.mod_lt _ hp.pos)] at hz
      rw [← Nat.div_add_mod t₁.1 p, ← Nat.div_add_mod t₂.1 p, h1, h2])
    have hgm : ∀ t, g_raw t ∈ S.1 := fun t ↦ (hpm B _).mpr (by
      rw [show fB _ = B.1.orderEmbOfFin B.2 _ from congrArg (fun f : Fin n ↪o Fin d ↦ f _) (Set.powersetCard.ofFinEmbEquiv_symm_apply B)]; exact Finset.orderEmbOfFin_mem B.1 B.2 _)
    let fπ : Fin (n * p) → Fin (n * p) := fun t ↦ (S.1.orderIsoOfFin S.2).symm ⟨g_raw t, hgm t⟩
    have hfπ : Function.Injective fπ := fun _ _ h ↦ hgi (by have h1 := congrArg (fun a ↦ ((S.1.orderIsoOfFin S.2) a : X)) h; simp only [fπ, OrderIso.apply_symm_apply] at h1; exact h1)
    let π : Equiv.Perm (Fin (n * p)) := Equiv.ofBijective fπ ⟨hfπ, Finite.injective_iff_surjective.mp hfπ⟩
    refine ⟨π, ?_⟩
    rw [normWedge, show (fun t : Fin (n * p) ↦ (y ^ (t.1 % p)) ((sec ∘ (Pi.basisFun (ZMod p) (Fin d) ∘ fB)) ⟨t.1 / p, (Nat.div_lt_iff_lt_mul hp.pos).mpr t.2⟩)) =
        (fun t : Fin (n * p) ↦ Pi.basisFun (ZMod p) X (Set.powersetCard.ofFinEmbEquiv.symm S t)) ∘ π from funext fun t ↦ by
      simp only [Function.comp_apply, Pi.basisFun_apply, hsec_single, y, ← permOp_pow, permOp_single, hσ_pow, zero_add]
      congr 1; rw [show Set.powersetCard.ofFinEmbEquiv.symm S (π t) = (S.1.orderIsoOfFin S.2) (π t) from congrArg (fun f : Fin (n * p) ↪o X ↦ f (π t)) (Set.powersetCard.ofFinEmbEquiv_symm_apply S)]
      change g_raw t = ((S.1.orderIsoOfFin S.2) (fπ t) : X); simp [fπ],
      (exteriorPower.ιMulti (ZMod p) (n * p)).map_perm, Units.smul_def, ← Int.cast_smul_eq_zsmul (ZMod p)]
    congr 1; rw [exteriorPower.basis_apply, exteriorPower.ιMulti_family]; rfl
  rw [injective_iff_map_eq_zero]; intro z hz; rw [← bd.sum_repr z]
  refine Finset.sum_eq_zero fun A _ ↦ ?_
  have h0 : φBar A (((normWedgeLift p hp_odd y hy_p n).comp (exteriorPower.map n sec)) z) = 0 := by rw [hz, map_zero]
  rw [← bd.sum_repr z, map_sum, map_sum] at h0
  have hev : ∀ B, φBar A (((normWedgeLift p hp_odd y hy_p n).comp (exteriorPower.map n sec)) (bd B)) =
      if B = A then (Equiv.Perm.sign (hΘb A).choose : ZMod p) else 0 := fun B ↦ by
    obtain ⟨π, hπ⟩ := hΘb B; have hbd : bd B = exteriorPower.ιMulti (ZMod p) n (Pi.basisFun (ZMod p) (Fin d) ∘ Set.powersetCard.ofFinEmbEquiv.symm B) := by rw [exteriorPower.basis_apply, exteriorPower.ιMulti_family]
    change φBar A (normWedgeLift p hp_odd y hy_p n (exteriorPower.map n sec (bd B))) = _
    rw [hbd, exteriorPower.map_apply_ιMulti, normWedgeLift_ιMulti]
    change bX.repr (normWedge p y n (sec ∘ (Pi.basisFun (ZMod p) (Fin d) ∘ Set.powersetCard.ofFinEmbEquiv.symm B))) (preimg A) = _
    split_ifs with hBA
    · subst hBA; rw [(hΘb B).choose_spec, map_smul, Finsupp.smul_apply, smul_eq_mul, bX.repr_self, Finsupp.single_eq_same, mul_one]
    · rw [hπ, map_smul, Finsupp.smul_apply, smul_eq_mul, bX.repr_self, Finsupp.single_eq_of_ne (fun h ↦ hBA (hpi h)), mul_zero]
  simp_rw [map_smul, smul_eq_mul, hev, mul_ite, mul_zero, Finset.sum_ite_eq' Finset.univ A, Finset.mem_univ, ↓reduceIte] at h0
  rcases mul_eq_zero.mp h0 with h | hs
  · rw [h, zero_smul]
  · exfalso; rcases Int.units_eq_one_or (Equiv.Perm.sign (hΘb A).choose) with h1 | h1 <;> simp [h1] at hs
private lemma extMap_baseChange_equiv {K : Type*} [Field K] (p : ℕ) [Fact p.Prime] [CharP K p]
    {X : Type*} [Fintype X] [LinearOrder X] (r : ℕ) :
    letI : Algebra (ZMod p) K := (ZMod.castHom (dvd_refl p) K).toAlgebra
    ∃ e : (K ⊗[ZMod p] ⋀[ZMod p]^r (X → ZMod p)) ≃ₗ[K] ⋀[K]^r (X → K),
      ∀ (f₀ : Module.End (ZMod p) (X → ZMod p)) (fK : Module.End K (X → K)),
        (∀ x y, algebraMap (ZMod p) K (f₀ (Pi.single x 1) y) = fK (Pi.single x 1) y) →
        ∀ z, e ((extMap r f₀).baseChange K z) = extMap r fK (e z) := by
  letI : Algebra (ZMod p) K := (ZMod.castHom (dvd_refl p) K).toAlgebra
  let b₀ := (Pi.basisFun (ZMod p) X).exteriorPower r; let bK := (Pi.basisFun K X).exteriorPower r
  let e : (K ⊗[ZMod p] ⋀[ZMod p]^r (X → ZMod p)) ≃ₗ[K] ⋀[K]^r (X → K) := (b₀.baseChange K).equiv bK (Equiv.refl _)
  have he_ι : ∀ h : Fin r → X, e (1 ⊗ₜ[ZMod p] exteriorPower.ιMulti (ZMod p) r (Pi.basisFun (ZMod p) X ∘ h)) =
      exteriorPower.ιMulti K r (Pi.basisFun K X ∘ h) := fun h ↦ by
    by_cases hinj : Function.Injective h
    · let S : Set.powersetCard X r := ⟨Finset.univ.image h, by change (Finset.univ.image h).card = r; rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]⟩
      let fπ : Fin r → Fin r := fun t ↦ (S.1.orderIsoOfFin S.2).symm ⟨h t, Finset.mem_image_of_mem h (Finset.mem_univ t)⟩
      have hfπ : Function.Injective fπ := fun _ _ heq ↦ hinj (by have h1 := congrArg (fun a ↦ ((S.1.orderIsoOfFin S.2) a : X)) heq; simp only [fπ, OrderIso.apply_symm_apply] at h1; exact h1)
      let π : Equiv.Perm (Fin r) := Equiv.ofBijective fπ ⟨hfπ, Finite.injective_iff_surjective.mp hfπ⟩
      have hh : h = Set.powersetCard.ofFinEmbEquiv.symm S ∘ π := funext fun t ↦ by
        simp only [Function.comp_apply]; rw [show Set.powersetCard.ofFinEmbEquiv.symm S (π t) = (S.1.orderIsoOfFin S.2) (π t) from congrArg (fun f : Fin r ↪o X ↦ f (π t)) (Set.powersetCard.ofFinEmbEquiv_symm_apply S)]
        change h t = ((S.1.orderIsoOfFin S.2) (fπ t) : X); simp [fπ]
      rw [hh, Function.comp_assoc, (exteriorPower.ιMulti (ZMod p) r).map_perm, (exteriorPower.ιMulti K r).map_perm, Units.smul_def, Units.smul_def,
        show (1 : K) ⊗ₜ[ZMod p] ((Equiv.Perm.sign π : ℤ) • exteriorPower.ιMulti (ZMod p) r (Pi.basisFun (ZMod p) X ∘ Set.powersetCard.ofFinEmbEquiv.symm S)) =
          (Equiv.Perm.sign π : ℤ) • (1 ⊗ₜ[ZMod p] exteriorPower.ιMulti (ZMod p) r (Pi.basisFun (ZMod p) X ∘ Set.powersetCard.ofFinEmbEquiv.symm S)) from
          map_zsmul (TensorProduct.mk (ZMod p) K _ 1) _ _, map_zsmul]
      congr 1; change e ((b₀.baseChange K) S) = bK S; simp [e]
    · rw [Function.Injective] at hinj; push Not at hinj; obtain ⟨i, j, hij, hne⟩ := hinj
      rw [(exteriorPower.ιMulti (ZMod p) r).map_eq_zero_of_eq _ (by simp [hij]) hne, (exteriorPower.ιMulti K r).map_eq_zero_of_eq _ (by simp [hij]) hne, TensorProduct.tmul_zero, map_zero]
  refine ⟨e, fun f₀ fK hf z ↦ LinearMap.congr_fun ((b₀.baseChange K).ext fun S ↦ ?_) z⟩
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, Basis.baseChange_apply, LinearMap.baseChange_tmul, show e (1 ⊗ₜ[ZMod p] b₀ S) = bK S by change e ((b₀.baseChange K) S) = bK S; simp [e]]
  let g := Set.powersetCard.ofFinEmbEquiv.symm S
  have hexp : ∀ {R : Type*} [Field R] (f : Module.End R (X → R)),
      extMap r f ((Pi.basisFun R X).exteriorPower r S) = ∑ h : Fin r → X, (∏ j : Fin r, f (Pi.single (g j) 1) (h j)) • exteriorPower.ιMulti R r (Pi.basisFun R X ∘ h) := fun f ↦ by
    rw [exteriorPower.basis_apply, exteriorPower.ιMulti_family, extMap, exteriorPower.map_apply_ιMulti,
      show f ∘ (Pi.basisFun _ X ∘ g) = fun j ↦ ∑ y : X, f (Pi.single (g j) 1) y • Pi.basisFun _ X y from funext fun j ↦ funext fun y ↦ by simp [Pi.basisFun_apply, Finset.sum_apply, Pi.single_apply, eq_comm]]
    change (exteriorPower.ιMulti _ r).toMultilinearMap _ = _
    rw [MultilinearMap.map_sum_finset]; exact Finset.sum_congr rfl fun _ _ ↦ MultilinearMap.map_smul_univ _ _ _
  rw [hexp f₀, hexp fK, show (1 : K) ⊗ₜ[ZMod p] (∑ h : Fin r → X, (∏ j : Fin r, f₀ (Pi.single (g j) 1) (h j)) • exteriorPower.ιMulti (ZMod p) r (Pi.basisFun (ZMod p) X ∘ h)) =
      ∑ h : Fin r → X, (1 : K) ⊗ₜ[ZMod p] ((∏ j : Fin r, f₀ (Pi.single (g j) 1) (h j)) • exteriorPower.ιMulti (ZMod p) r (Pi.basisFun (ZMod p) X ∘ h)) from
      map_sum (TensorProduct.mk (ZMod p) K _ 1) _ _, map_sum]
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  rw [TensorProduct.tmul_smul, ← algebraMap_smul K, map_smul, map_prod, he_ι]; congr 1; exact Finset.prod_congr rfl fun j _ ↦ hf (g j) (h j)
private lemma commute_prodFunOp_jb {R : Type*} [Field R] (p w : ℕ) : Commute (prodFunOp (1 : Module.End R (Fin w → R)) (jordanBlock R p) - 1) (prodFunOp (jordanBlock R w) (1 : Module.End R (Fin p → R))) := by
  rw [Commute, SemiconjBy]; apply LinearMap.ext; intro v; apply (prodFunEquivTensor R (Fin w) (Fin p)).injective
  simp only [Module.End.mul_apply, LinearMap.sub_apply, Module.End.one_apply, map_sub, prodFunEquivTensor_map]
  induction prodFunEquivTensor R (Fin w) (Fin p) v using TensorProduct.inductionOn with | tmul _ _ => simp | add _ _ hu hv => simp [map_add, hu, hv]
private lemma blockCount_bottomLayer_extMap_tensor_prodFunOp {R : Type*} [Field R] (p w r c' d : ℕ) (hcomm : Commute (LinearMap.lTensor (Fin w → R) (shift R p)) (LinearMap.rTensor (Fin p → R) (jordanBlock R w))) : blockCount (bottomLayerMap (extMap r (1 + LinearMap.lTensor (Fin w → R) (shift R p)) - 1) (extMap r (LinearMap.rTensor (Fin p → R) (jordanBlock R w))) (commute_exteriorPower_map_diff hcomm r) c') d =
      blockCount (bottomLayerMap (extMap r (1 + (prodFunOp 1 (jordanBlock R p) - 1)) - 1) (extMap r (prodFunOp (jordanBlock R w) 1)) (commute_exteriorPower_map_diff (commute_prodFunOp_jb (R := R) p w) r) c') d := by
  let eR := (prodFunEquivTensor R (Fin w) (Fin p)).symm
  have heD : ∀ z, eR (LinearMap.lTensor (Fin w → R) (shift R p) z) = (prodFunOp 1 (jordanBlock R p) - 1) (eR z) := fun z ↦ (prodFunEquivTensor R (Fin w) (Fin p)).injective (by
    simp only [eR, LinearMap.sub_apply, Module.End.one_apply, map_sub, prodFunEquivTensor_map, LinearEquiv.apply_symm_apply]
    induction z using TensorProduct.inductionOn with | tmul a b => simp [jordanBlock, TensorProduct.tmul_add] | add _ _ hu hv => rw [map_add, map_add, map_add, map_add, hu, hv]; abel)
  have hex : ∀ z, eR (LinearMap.rTensor (Fin p → R) (jordanBlock R w) z) = prodFunOp (jordanBlock R w) 1 (eR z) := fun z ↦ (prodFunEquivTensor R (Fin w) (Fin p)).injective (by
    simp only [eR, prodFunEquivTensor_map, LinearEquiv.apply_symm_apply]
    induction z using TensorProduct.inductionOn with | tmul _ _ => simp | add _ _ hu hv => simp [map_add, hu, hv])
  exact blockCount_bottomLayerMap_conj (commute_exteriorPower_map_diff hcomm r) (commute_exteriorPower_map_diff (commute_prodFunOp_jb (R := R) p w) r) (extMapLinearEquiv r eR)
    (fun w ↦ by simp only [LinearMap.sub_apply, Module.End.one_apply, map_sub]; congr 1; exact extMapLinearEquiv_naturality r eR (fun _ ↦ by simp [heD]) w)
    (fun w ↦ extMapLinearEquiv_naturality r eR hex w) c' d
end PrivateHelpers

public section

/-! ### 1. Exterior `ExpAlgData`, Theorem A, and Corollary B -/
section ExtExpAlgSection
variable {K M N : Type*} [Field K] [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
theorem exteriorPower_map_coe (f : M →ₗ[K] N) (n : ℕ) (x : ⋀[K]^n M) : (exteriorPower.map n f x : ExteriorAlgebra K N) = ExteriorAlgebra.map f x.1 :=
  LinearMap.congr_fun (exteriorPower.linearMap_ext <| AlternatingMap.ext fun u ↦ by
    simp only [LinearMap.compAlternatingMap_apply, LinearMap.comp_apply, Submodule.coe_subtype, exteriorPower.map_apply_ιMulti, exteriorPower.ιMulti_apply_coe, AlgHom.toLinearMap_apply, ExteriorAlgebra.map_apply_ιMulti]) x
theorem exteriorAlgebra_map_mem (f : M →ₗ[K] N) (n : ℕ) (x : ⋀[K]^n M) : ExteriorAlgebra.map f x.1 ∈ ⋀[K]^n N := by
  rw [← exteriorPower_map_coe]; exact (exteriorPower.map n f x).2
theorem exteriorPower_wedge_coe {a b : ℕ} (x : ⋀[K]^a M) (y : ⋀[K]^b M) : (exteriorPower.wedge K M a b x y : ExteriorAlgebra K M) = x.1 * y.1 := by
  let L₁ := (exteriorPower.wedge K M a b).compr₂ (⋀[K]^(a + b) M).subtype
  let L₂ := LinearMap.mk₂ K (fun u v : _ ↦ u.1 * v.1) (fun _ _ _ ↦ by rw [Submodule.coe_add, add_mul]) (fun _ _ _ ↦ by rw [SetLike.val_smul, smul_mul_assoc]) (fun _ _ _ ↦ by rw [Submodule.coe_add, mul_add]) (fun _ _ _ ↦ by rw [SetLike.val_smul, mul_smul_comm])
  have heq : L₁ = L₂ := exteriorPower.linearMap_ext <| AlternatingMap.ext fun u ↦ exteriorPower.linearMap_ext <| AlternatingMap.ext fun v ↦ by
    change (exteriorPower.wedge K M a b (exteriorPower.ιMulti K a u) (exteriorPower.ιMulti K b v) : ExteriorAlgebra K M) = _
    rw [exteriorPower.wedge_ιMulti, exteriorPower.ιMulti_apply_coe, exteriorPower.ιMulti_apply_coe, exteriorPower.ιMulti_apply_coe, ExteriorAlgebra.ιMulti_mul_ιMulti]
  exact LinearMap.congr_fun (LinearMap.congr_fun heq x) y
theorem extMap_one_add_sub_one_pow_prime (p : ℕ) [Fact p.Prime] [CharP K p] {D : Module.End K M} (hD : D ^ p = 0) (n : ℕ) : (extMap n (1 + D) - 1) ^ p = 0 := by
  have h1D : (1 + D) ^ p = 1 := sub_eq_zero.mp ((by simpa [pow_one] using (sub_one_pow_prime_pow (K := K) p (1 + D) 1).symm).trans hD)
  rw [← pow_one p, sub_one_pow_prime_pow p _ 1, pow_one, extMap_pow, h1D, extMap_one, sub_self]
theorem commute_extMap_diff {D x : Module.End K M} (hDx : Commute D x) (n : ℕ) : Commute (extMap n (1 + D) - 1) (extMap n x) :=
  commute_exteriorPower_map_diff hDx n
/-- Graded exponential algebra structure `ExpAlgData` on exterior algebras `ExteriorAlgebra K M`. -/
noncomputable def extExpAlgData (K : Type u) [Field K] : ExpAlgData K (fun M _ _ ↦ ExteriorAlgebra K M) where
  algMap f := ExteriorAlgebra.map f
  algMap_id _ _ _ := ExteriorAlgebra.map_id
  algMap_comp g f := (ExteriorAlgebra.map_comp_map f g).symm
  deg M _ _ n := ⋀[K]^n M
  finiteDimensional_deg _ _ _ _ _ := inferInstance
  one_mem_deg_zero M _ _ := by rw [show (1 : ExteriorAlgebra K M) = (exteriorPower.ιMulti K 0 Fin.elim0).1 by rw [exteriorPower.ιMulti_apply_coe, ExteriorAlgebra.ιMulti_zero_apply]]; exact (exteriorPower.ιMulti K 0 Fin.elim0).2
  mul_mem_deg hx hy := by rw [← exteriorPower_wedge_coe ⟨_, hx⟩ ⟨_, hy⟩]; exact (exteriorPower.wedge K _ _ _ ⟨_, hx⟩ ⟨_, hy⟩).2
  algMap_mem_deg := fun {_ _ _ _ _ _} f {n _} hx ↦ exteriorAlgebra_map_mem f n ⟨_, hx⟩
  algMap_zero_of_pos := fun {M _ _ d z} hz hd ↦ LinearMap.congr_fun (exteriorPower.linearMap_ext <| AlternatingMap.ext fun u ↦ by
    change ExteriorAlgebra.map (0 : M →ₗ[K] M) (exteriorPower.ιMulti K d u).1 = 0
    rw [exteriorPower.ιMulti_apply_coe, ExteriorAlgebra.map_apply_ιMulti]; exact (ExteriorAlgebra.ιMulti K d).map_coord_zero ⟨0, by omega⟩ rfl) ⟨z, hz⟩
  degZeroEquiv M _ _ _ := exteriorPower.zeroEquiv K M
  degZeroEquiv_symm_apply M _ _ _ c := (exteriorPower.zeroEquiv K M).injective (by
    rw [LinearEquiv.apply_symm_apply, map_smul, show (⟨1, _⟩ : ⋀[K]^0 M) = exteriorPower.ιMulti K 0 Fin.elim0 from
      Subtype.ext (by rw [exteriorPower.ιMulti_apply_coe, ExteriorAlgebra.ιMulti_zero_apply]), exteriorPower.zeroEquiv_ιMulti, smul_eq_mul, mul_one])
  prodEquiv M N _ _ _ _ _ _ n := extAlgProdEquiv K M N n
  prodEquiv_single n i u v := by
    have hsing : extAlgProdEquiv K _ _ n (LinearMap.single K _ i (u ⊗ₜ[K] v)) = extAlgProdSummand K _ _ n i (u ⊗ₜ[K] v) := by
      change (∑ j : Fin (n + 1), (extAlgProdSummand K _ _ n j).comp (LinearMap.proj j)) (LinearMap.single K _ i (u ⊗ₜ[K] v)) = _
      simp only [LinearMap.coe_sum, Finset.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply]
      rw [Finset.sum_eq_single i (fun _ _ hj ↦ by simp [Pi.single_eq_of_ne hj]) (fun h ↦ absurd (Finset.mem_univ _) h)]; simp
    rw [hsing]; change (LinearEquiv.ofEq _ _ _ (exteriorPower.wedge K _ i.1 (n - i.1) (exteriorPower.map i.1 (LinearMap.inl K _ _) u) (exteriorPower.map (n - i.1) (LinearMap.inr K _ _) v)) : ExteriorAlgebra K _) = _
    rw [(fun {a b : ℕ} (h : a = b) (z : ⋀[K]^a _) ↦ by subst h; rfl : ∀ {a b} (h : a = b) (z : ⋀[K]^a _), (LinearEquiv.ofEq _ _ (congrArg (fun d ↦ ⋀[K]^d _) h) z : ExteriorAlgebra K _) = z.1) (by have := i.2; omega),
      exteriorPower_wedge_coe, exteriorPower_map_coe, exteriorPower_map_coe]
theorem extExpAlgData_hom {K : Type u} [Field K] {M N : Type u} [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N] (n : ℕ) (f : M →ₗ[K] N) : (extExpAlgData K).hom n f = exteriorPower.map n f := LinearMap.ext fun x ↦ Subtype.ext (exteriorPower_map_coe f n x).symm
theorem extExpAlgData_singleBlockSubOne {K : Type u} [Field K] (p : ℕ) [Fact p.Prime] [CharP K p] : (extExpAlgData K).SingleBlockSubOne p :=
  fun _ ha1 hap _ hρ n ↦ by simp only [extExpAlgData_hom]; exact singleBlock_rad_extMap_sub_one_isNegligible p ha1 hap hρ n
theorem extExpAlgData_singleBlockMap {K : Type u} [Field K] (p : ℕ) [Fact p.Prime] [CharP K p] : (extExpAlgData K).SingleBlockMap p :=
  fun {_ _ _ _ _} ha1 hap {_} hDN {_} hT {_} hm ↦ by simp only [extExpAlgData_hom]; exact singleBlock_rad_extMap_isNegligible p ha1 hap hDN hT hm
theorem kgen_phi_theoremA (p : ℕ) [Fact p.Prime] [CharP K p] [FiniteDimensional K M] {D ρ : Module.End K M} (hD : D ^ p = 0) (hρ : IsInRad p D D ρ) (n : ℕ) : let Dn := extMap n (1 + D) - 1
    IsNegligible Dn Dn (extMap n (1 + ρ) - 1) ∧ ∀ (hcomm : Commute Dn (extMap n (1 + ρ))) (c : ℕ), 1 ≤ c → c ≤ p - 1 → bottomLayerMap Dn (extMap n (1 + ρ)) hcomm c = 1 :=
  theoremA_of_expAlg (extExpAlgData K) p (extExpAlgData_singleBlockSubOne p) (extExpAlgData_singleBlockMap p) (extMap n) hD hρ n
    (extMap_one_add_sub_one_pow_prime p hD n) fun _ _ e ↦ ⟨extMapLinearEquiv n e, fun f w ↦ by rw [extExpAlgData_hom]; exact extMapLinearEquiv_naturality n (g := e.conj f) e (fun _ ↦ by simp [LinearEquiv.conj_apply]) w⟩
theorem kgen_phi_corollaryB (p : ℕ) [Fact p.Prime] [CharP K p] [FiniteDimensional K M] {D x : Module.End K M} (hD : D ^ p = 0) (hDx : Commute D x) (hx : IsUnit x) (n : ℕ) {c' : ℕ} (hc1 : 1 ≤ c') (hcp : c' ≤ p - 1) : ∃ e : BottomLayer (extMap n (1 + D) - 1) c' ≃ₗ[K] BottomLayer (extMap n (1 + pSplitDiff p D) - 1) c',
      ∀ v, e (bottomLayerMap (extMap n (1 + D) - 1) (extMap n x) (commute_extMap_diff hDx n) c' v) =
        bottomLayerMap (extMap n (1 + pSplitDiff p D) - 1) (extMap n (pSplitOp p D x hDx)) (commute_extMap_diff (commute_pSplitDiff_pSplitOp p D x hDx) n) c' (e v) :=
  corollaryB_of_theoremA p hD hDx hx (extMap n) (extMap n) (fun f g ↦ extMap_mul n f g) (commute_extMap_diff hDx n) (fun hy ↦ commute_extMap_diff hy n)
    (fun hρ ↦ (kgen_phi_theoremA p (pSplitDiff_pow_prime p D) hρ n).2) (fun φ ↦ ⟨extMapLinearEquiv n φ, fun f w ↦ extMapLinearEquiv_naturality n (g := φ.conj f) φ (fun _ ↦ by simp [LinearEquiv.conj_apply]) w⟩) hc1 hcp
theorem blockCount_bottomLayerMap_extMap_pSplit (p : ℕ) [Fact p.Prime] [CharP K p] [FiniteDimensional K M]
    {D x : Module.End K M} (hD : D ^ p = 0) (hDx : Commute D x) (hx : IsUnit x) (n : ℕ) {c' : ℕ} (hc1 : 1 ≤ c') (hcp : c' ≤ p - 1) (d : ℕ) :
    blockCount (bottomLayerMap (extMap n (1 + D) - 1) (extMap n x) (commute_extMap_diff hDx n) c') d =
      blockCount (bottomLayerMap (extMap n (1 + pSplitDiff p D) - 1) (extMap n (pSplitOp p D x hDx)) (commute_extMap_diff (commute_pSplitDiff_pSplitOp p D x hDx) n) c') d :=
  let ⟨e, he⟩ := kgen_phi_corollaryB p hD hDx hx n hc1 hcp; blockCount_conj _ _ e he d
end ExtExpAlgSection

/-! ### 2. `sdimLambdaPoly`, Lemma 4.1, and Corollary C -/
section SdimLambdaAndCorollaryC
variable {K M N : Type*} [Field K] [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
noncomputable def sdimLambdaPoly [FiniteDimensional K M] (p : ℕ) (f : Module.End K M) : (ZMod p)[X] :=
  ∑ r ∈ Finset.range (finrank K M + 1), C (sdim p (extMap r f)) * X ^ r
def HasLambdaSdim [FiniteDimensional K M] (p : ℕ) (f : Module.End K M) : Prop :=
  sdimLambdaPoly p f = (1 + C ((-1 : ZMod p) ^ (finrank K M + 1)) * X) ^ finrank K M
theorem coeff_sdimLambdaPoly [FiniteDimensional K M] (p : ℕ) (f : Module.End K M) (r : ℕ) : (sdimLambdaPoly p f).coeff r = sdim p (extMap r f) := by
  dsimp only [sdimLambdaPoly]; rw [finsetSum_coeff]
  by_cases hr : r ≤ finrank K M
  · rw [Finset.sum_eq_single r]; · simp; · intro k _ hk; simp [Ne.symm hk]; · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
  · rw [Finset.sum_eq_zero (fun k hk ↦ by simp [show r ≠ k by have := Finset.mem_range.mp hk; omega])]
    exact (sdim_eq_zero_of_inIp p fun d _ ↦ blockCount_extMap_of_finrank_lt f (by omega) d).symm
theorem sdimSPPoly_conj [FiniteDimensional K M] [FiniteDimensional K N] (p : ℕ)
    {DM xM : Module.End K M} {DN xN : Module.End K N} (hM : Commute DM xM) (hN : Commute DN xN)
    (e : M ≃ₗ[K] N) (heD : ∀ v, e (DM v) = DN (e v)) (hex : ∀ v, e (xM v) = xN (e v)) :
    sdimSPPoly p DM xM hM = sdimSPPoly p DN xN hN := by
  ext n; rw [coeff_sdimSPPoly_eq_sdimSP, coeff_sdimSPPoly_eq_sdimSP]
  exact sdimSP_conj p _ _ (extMapLinearEquiv n e) (fun w ↦ by simp only [LinearMap.sub_apply, Module.End.one_apply, map_sub]; congr 1; exact extMapLinearEquiv_naturality n e (fun _ ↦ by simp [heD]) w) (fun w ↦ extMapLinearEquiv_naturality n e hex w)
theorem sdimSPPoly_zero_diff [FiniteDimensional K M] (p : ℕ) [Fact p.Prime] [CharP K p] (hp_odd : Odd p) {x : Module.End K M} (hx : IsUnipotent x) : sdimSPPoly p (0 : Module.End K M) x (Commute.zero_left x) = sdimLambdaPoly p x := by
  ext n; rw [coeff_sdimSPPoly_eq_sdimSP, coeff_sdimLambdaPoly]
  have h1 := sdimSP_outerTensor (K := K) (M := ⋀[K]^n M) (N := Fin 1 → K) p hp_odd (isUnipotent_extMap hx n) (D := 0) (zero_pow (Fact.out : p.Prime).ne_zero)
  rw [add_zero, sdim_one, finrank_fin_fun, Nat.cast_one, mul_one] at h1
  let e1 : (⋀[K]^n M) ≃ₗ[K] (⋀[K]^n M) ⊗[K] (Fin 1 → K) := (TensorProduct.rid K _).symm.trans (TensorProduct.congr (LinearEquiv.refl K _) (LinearEquiv.funUnique (Fin 1) K K).symm)
  rw [sdimSP_conj p (DN := LinearMap.lTensor (⋀[K]^n M) (0 : Module.End K (Fin 1 → K))) (xN := LinearMap.rTensor (Fin 1 → K) (extMap n x))
    (commute_extMap_diff (Commute.zero_left x) n) (by rw [Commute, SemiconjBy]; exact TensorProduct.ext' fun _ _ ↦ by simp) e1
    (fun _ ↦ by rw [add_zero, extMap_one, sub_self, LinearMap.zero_apply, map_zero, LinearMap.lTensor_zero, LinearMap.zero_apply])
    (fun _ ↦ by simp [e1]), h1]
theorem sdimSPPoly_outer_one [FiniteDimensional K M] (p : ℕ) [Fact p.Prime] [CharP K p] (hp_odd : Odd p) {x : Module.End K M} (hx : IsUnipotent x) : sdimSPPoly p (LinearMap.lTensor M (shift K 1)) (LinearMap.rTensor (Fin 1 → K) x) (by rw [Commute, SemiconjBy]; exact TensorProduct.ext' fun _ _ ↦ by simp) = sdimLambdaPoly p x := by
  let e1 : M ⊗[K] (Fin 1 → K) ≃ₗ[K] M := (TensorProduct.congr (LinearEquiv.refl K M) (LinearEquiv.funUnique (Fin 1) K K)).trans (TensorProduct.rid K M)
  have hs1 : shift K 1 = 0 := LinearMap.ext fun _ ↦ funext fun i ↦ by fin_cases i; rfl
  rw [sdimSPPoly_conj p _ (Commute.zero_left x) e1 (fun _ ↦ by rw [hs1, LinearMap.lTensor_zero, LinearMap.zero_apply, map_zero, LinearMap.zero_apply])
    (fun z ↦ by induction z using TensorProduct.inductionOn with | tmul _ _ => simp [e1, map_smul] | add _ _ ha hb => simp [map_add, ha, hb])]
  exact sdimSPPoly_zero_diff p hp_odd hx
noncomputable def commutingCCPoly [FiniteDimensional K M] (p : ℕ) (x : Module.End K M) (c : ℕ) : (ZMod p)[X] :=
  sdimSPPoly p (LinearMap.lTensor M (shift K c)) (LinearMap.rTensor (Fin c → K) x) (by rw [Commute, SemiconjBy]; exact TensorProduct.ext' fun _ _ ↦ by simp)
noncomputable def qPoly (K : Type*) [Field K] (p r : ℕ) : (ZMod p)[X] := commutingCCPoly p (jordanBlock K r) 2
theorem kgen_phi_lemma41 [FiniteDimensional K M] [FiniteDimensional K N] (p : ℕ) [Fact p.Prime] [CharP K p] (hp_odd : Odd p)
    {DM xM : Module.End K M} {DN xN : Module.End K N} (hDM : DM ^ p = 0) (hDN : DN ^ p = 0) (hM : Commute DM xM) (hN : Commute DN xN) (hxM : IsUnipotent xM) (hxN : IsUnipotent xN) :
    sdimSP p (tensorDiff DM DN) (TensorProduct.map xM xN) (commute_tensorDiff_tensorMap hM hN) = sdimSP p DM xM hM * sdimSP p DN xN hN :=
  sdimSP_tensor p hp_odd hDM hDN hM hN hxM hxN
theorem kgen_phi_corollaryC_general [FiniteDimensional K M] (p : ℕ) [Fact p.Prime] [CharP K p] (hp_odd : Odd p)
    {i : ℕ} (hi : 1 ≤ i) {u : Module.End K M} (hu : (u - 1) ^ (p * p ^ i) = 0) :
    sdimLambdaPoly p u = sdimSPPoly p (pSplitDiff p (u ^ p ^ i - 1)) (pSplitOp p (u ^ p ^ i - 1) u (commute_pow_sub_one u (p ^ i)))
      (commute_pSplitDiff_pSplitOp p (u ^ p ^ i - 1) u (commute_pow_sub_one u (p ^ i))) := by
  have hp2 : p ≠ 2 := by obtain ⟨t, ht⟩ := hp_odd; omega
  have hD_p : (u ^ p ^ i - 1) ^ p = 0 := by rw [← sub_one_pow_prime_pow p u i, ← pow_mul, mul_comm]; exact hu
  ext n; rw [coeff_sdimLambdaPoly, coeff_sdimSPPoly_eq_sdimSP]
  have hext_pow : (extMap n u - 1) ^ (p * p ^ i) = 0 := by
    have hu1 : u ^ p ^ (i + 1) = 1 := sub_eq_zero.mp (by rw [← sub_one_pow_prime_pow p u (i + 1), pow_succ', hu])
    rw [← pow_succ', sub_one_pow_prime_pow p _ (i + 1), extMap_pow, hu1, extMap_one, sub_self]
  rw [show sdim p (extMap n u) = sdimSP p (extMap n u ^ p ^ i - 1) (extMap n u) (commute_pow_sub_one (extMap n u) (p ^ i)) from sdim_eq_sum_bottomLayer p hp2 hi hext_pow,
    sdimSP_conj p _ (commute_extMap_diff (commute_pow_sub_one u (p ^ i)) n) (LinearEquiv.refl K _) (fun _ ↦ by rw [add_sub_cancel, extMap_pow]; rfl) (fun _ ↦ rfl), sdimSP, sdimSP]
  exact Finset.sum_congr rfl fun c hc ↦ congrArg _ <| (kgen_phi_corollaryB p hD_p (commute_pow_sub_one u (p ^ i)) (isUnit_of_isUnipotent ⟨p * p ^ i, hu⟩) n (Finset.mem_Icc.mp hc).1 (Finset.mem_Icc.mp hc).2).elim fun e he ↦ sdim_conj p _ _ e he
theorem kgen_phi_corollaryC (p : ℕ) [Fact p.Prime] [CharP K p] (hp_odd : Odd p) {i : ℕ} (hi : 1 ≤ i) {k r : ℕ} (hk1 : 1 ≤ k) (hkp : k ≤ p - 1) (_hr1 : 1 ≤ r) (hrs : r ≤ p ^ i) : let s := p ^ i
    sdimLambdaPoly p (jordanBlock K (k * s + r)) = commutingCCPoly p (jordanBlock K (s - r)) k * commutingCCPoly p (jordanBlock K r) (k + 1) := by
  dsimp only; set s := p ^ i; set m := k * s + r
  have hm_le : m ≤ p * s := by have := Nat.mul_le_mul_right s (show k + 1 ≤ p by omega); rw [add_mul, one_mul] at this; omega
  rw [kgen_phi_corollaryC_general p hp_odd hi (jordanBlock_sub_one_pow_eq_zero K hm_le)]
  obtain ⟨eAll, heD, hex⟩ := pSplit_jordanBlock_equiv (K := K) p hk1 hkp hrs
  rw [sdimSPPoly_conj p _ (commute_prodMap (commute_tensor_jordanBlock (s - r) k) (commute_tensor_jordanBlock r (k + 1))) eAll heD hex,
    sdimSPPoly_prodMap p hp_odd (lTensor_shift_pow_prime p (s - r) k (by omega)) (lTensor_shift_pow_prime p r (k + 1) (by omega))
      (commute_tensor_jordanBlock (s - r) k) (commute_tensor_jordanBlock r (k + 1))
      (isUnipotent_tensorMap (isUnipotent_jordanBlock K (s - r)) isUnipotent_one) (isUnipotent_tensorMap (isUnipotent_jordanBlock K r) isUnipotent_one)]; rfl
theorem kgen_phi_corollaryC_Q3a (p : ℕ) [Fact p.Prime] [CharP K p] (hp_odd : Odd p) {i : ℕ} (hi : 1 ≤ i) {r : ℕ} (hr1 : 1 ≤ r) (hrs : r ≤ p ^ i) : let s := p ^ i
    sdimLambdaPoly p (jordanBlock K (s + r)) = sdimLambdaPoly p (jordanBlock K (s - r)) * qPoly K p r ∧
    (sdimLambdaPoly p (jordanBlock K (s + r)) = sdimLambdaPoly p (jordanBlock K (s - r)) * (sdimLambdaPoly p (jordanBlock K r)).comp (-X) ^ 2 ↔
      qPoly K p r = (sdimLambdaPoly p (jordanBlock K r)).comp (-X) ^ 2) := by
  dsimp only; have hp3 : 3 ≤ p := by obtain ⟨t, ht⟩ := hp_odd; have := (Fact.out : p.Prime).two_le; omega
  have hC := kgen_phi_corollaryC (K := K) p hp_odd hi (k := 1) le_rfl (by omega) hr1 hrs
  dsimp only at hC; rw [one_mul, sdimSPPoly_outer_one p hp_odd (isUnipotent_jordanBlock K (p ^ i - r))] at hC
  have hne : sdimLambdaPoly p (jordanBlock K (p ^ i - r)) ≠ 0 := fun h0 ↦ by
    have hc0 := congrArg (fun f : (ZMod p)[X] ↦ f.coeff 0) h0
    rw [coeff_sdimLambdaPoly, extMap_zero, sdim_one, exteriorPower.finrank_eq, Nat.choose_zero_right, Nat.cast_one, coeff_zero] at hc0; exact one_ne_zero hc0
  exact ⟨hC, by rw [hC]; exact ⟨fun h ↦ mul_left_cancel₀ hne h, fun h ↦ congrArg _ h⟩⟩
end SdimLambdaAndCorollaryC

/-! ### 3. Module-Level `c = p` Exterior `P`-Layers & Exterior Layer-Parity Primitives -/
section PrimeLayerAndParity
variable {K : Type*} [Field K]
/-- **Module-level `c = p` exterior-power `P`-layers** over any char-`p` field `K` (odd prime `p`). -/
theorem blockCount_bottomLayer_extMap_jordanBlock_prime (p : ℕ) [Fact p.Prime] [CharP K p] (hp_odd : Odd p) (w r : ℕ) (hcomm : Commute (LinearMap.lTensor (Fin w → K) (shift K p)) (LinearMap.rTensor (Fin p → K) (jordanBlock K w)))
    {c' : ℕ} (hc1 : 1 ≤ c') (hcp : c' ≤ p - 1) (d : ℕ) :
    blockCount (bottomLayerMap (extMap r (1 + LinearMap.lTensor (Fin w → K) (shift K p)) - 1)
      (extMap r (LinearMap.rTensor (Fin p → K) (jordanBlock K w))) (commute_extMap_diff hcomm r) c') d =
      if c' = 1 ∧ p ∣ r then blockCount (extMap (r / p) (jordanBlock K w)) d else 0 := by
  classical
  have hp : p.Prime := Fact.out; haveI : NeZero p := ⟨hp.ne_zero⟩
  have hzmod : ∀ hcomm0 : Commute (LinearMap.lTensor (Fin w → ZMod p) (shift (ZMod p) p)) (LinearMap.rTensor (Fin p → ZMod p) (jordanBlock (ZMod p) w)),
      blockCount (bottomLayerMap (extMap r (1 + LinearMap.lTensor (Fin w → ZMod p) (shift (ZMod p) p)) - 1)
        (extMap r (LinearMap.rTensor (Fin p → ZMod p) (jordanBlock (ZMod p) w))) (commute_extMap_diff hcomm0 r) c') d =
        if c' = 1 ∧ p ∣ r then blockCount (extMap (r / p) (jordanBlock (ZMod p) w)) d else 0 := fun hcomm0 ↦ by
    let X := Fin w × ZMod p; let N := X → ZMod p
    let σ : Equiv.Perm X := ⟨fun x ↦ (x.1, x.2 + 1), fun x ↦ (x.1, x.2 - 1), fun ⟨_, _⟩ ↦ by simp, fun ⟨_, _⟩ ↦ by simp⟩
    let y : Module.End (ZMod p) N := permOp (ZMod p) σ; let xN : Module.End (ZMod p) N := prodFunOp (jordanBlock (ZMod p) w) 1
    have hσ_pow : ∀ t (x : X), (σ ^ t) x = (x.1, x.2 + t) := fun t x ↦ by induction t with | zero => simp | succ t ih => rw [pow_succ', Equiv.Perm.mul_apply, ih]; simp [σ, Nat.cast_succ, add_assoc]
    have hσ_p : σ ^ p = 1 := by ext ⟨_, _⟩ <;> simp [hσ_pow]
    have hy_p : y ^ p = 1 := by rw [show y ^ p = permOp (ZMod p) (σ ^ p) from (permOp_pow σ p).symm, hσ_p, permOp_one]
    have hy_prod : y = prodFunOp (1 : Module.End (ZMod p) (Fin w → ZMod p)) (cycOp (ZMod p) p) := LinearMap.ext fun _ ↦ funext fun ⟨i, a⟩ ↦ by
      simp only [y, permOp_apply, prodFunOp_apply, Module.End.one_apply, cycOp_apply]
      rw [Finset.sum_eq_single i (fun _ _ hj ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [Pi.single_eq_of_ne hj.symm]) (fun h ↦ absurd (Finset.mem_univ _) h),
        Finset.sum_eq_single (a - 1) (fun _ _ hb ↦ by simp [Pi.single_eq_of_ne hb.symm]) (fun h ↦ absurd (Finset.mem_univ _) h)]; simp [σ]
    have hxy : ∀ v : N, xN (y v) = y (xN v) := fun v ↦ (prodFunEquivTensor (ZMod p) (Fin w) (ZMod p)).injective (by
      rw [hy_prod, prodFunEquivTensor_map, prodFunEquivTensor_map, prodFunEquivTensor_map, prodFunEquivTensor_map]
      induction prodFunEquivTensor (ZMod p) (Fin w) (ZMod p) v using TensorProduct.inductionOn with | tmul _ _ => simp | add _ _ hu hv => simp [map_add, hu, hv])
    have hcomm_yx : Commute (y - 1) xN := LinearMap.ext fun v ↦ by simp [hxy]
    let eFinP := LinearEquiv.funCongrLeft (ZMod p) (ZMod p) (finCongr (pow_one p))
    let eZModP := LinearEquiv.funCongrLeft (ZMod p) (ZMod p) (ZMod.ringEquivCongr (pow_one p).symm).toEquiv
    let eP : (Fin p → ZMod p) ≃ₗ[ZMod p] (ZMod p → ZMod p) := eFinP.trans ((cycOpEquiv (ZMod p) p 1).trans eZModP)
    have heP : ∀ v, eP (jordanBlock (ZMod p) p v) = cycOp (ZMod p) p (eP v) := fun v ↦ by
      have h1 : eFinP (jordanBlock (ZMod p) p v) = jordanBlock (ZMod p) (p ^ 1) (eFinP v) := funext fun i ↦ by
        simp only [eFinP, LinearEquiv.funCongrLeft_apply, LinearMap.funLeft_apply, jordanBlock, LinearMap.add_apply, Module.End.one_apply, Pi.add_apply, shift_apply_val]
        congr 1; split_ifs with h1 h2 h2; · rfl; · exfalso; exact h2 (by simpa [pow_one] using h1); · exfalso; exact h1 (by simpa [pow_one] using h2); · rfl
      have h2 : ∀ u, eZModP (cycOp (ZMod p) (p ^ 1) u) = cycOp (ZMod p) p (eZModP u) := fun u ↦ funext fun a ↦ by
        simp only [eZModP, LinearEquiv.funCongrLeft_apply, LinearMap.funLeft_apply, cycOp_apply]; congr 1; exact (map_sub (ZMod.ringEquivCongr (pow_one p).symm) a 1).symm
      simp only [eP, LinearEquiv.trans_apply, h1, cycOpEquiv_map p 1, h2]
    let eModel : ((Fin w → ZMod p) ⊗[ZMod p] (Fin p → ZMod p)) ≃ₗ[ZMod p] N := (TensorProduct.congr (LinearEquiv.refl _ _) eP).trans (prodFunEquivTensor (ZMod p) (Fin w) (ZMod p)).symm
    have heMD : ∀ z, eModel (LinearMap.lTensor (Fin w → ZMod p) (shift (ZMod p) p) z) = (y - 1) (eModel z) := fun z ↦ (prodFunEquivTensor (ZMod p) (Fin w) (ZMod p)).injective (by
      rw [LinearMap.sub_apply, Module.End.one_apply, map_sub, hy_prod, prodFunEquivTensor_map]; simp only [eModel, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
      induction z using TensorProduct.inductionOn with
      | tmul a b => simp only [LinearMap.lTensor_tmul, TensorProduct.congr_tmul, LinearEquiv.refl_apply, TensorProduct.map_tmul, Module.End.one_apply, ← TensorProduct.tmul_sub]; congr 1; rw [show shift (ZMod p) p b = jordanBlock (ZMod p) p b - b by simp [jordanBlock], map_sub, heP]
      | add _ _ hu hv => rw [map_add, map_add, map_add, map_add, hu, hv]; abel)
    have heMx : ∀ z, eModel (LinearMap.rTensor (Fin p → ZMod p) (jordanBlock (ZMod p) w) z) = xN (eModel z) := fun z ↦ (prodFunEquivTensor (ZMod p) (Fin w) (ZMod p)).injective (by
      rw [show xN = prodFunOp (jordanBlock (ZMod p) w) 1 from rfl, prodFunEquivTensor_map]; simp only [eModel, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
      induction z using TensorProduct.inductionOn with | tmul _ _ => simp | add _ _ hu hv => simp [map_add, hu, hv])
    rw [blockCount_bottomLayerMap_conj (commute_extMap_diff hcomm0 r) (commute_extMap_diff hcomm_yx r) (extMapLinearEquiv r eModel)
      (fun z ↦ by simp only [LinearMap.sub_apply, Module.End.one_apply, map_sub]; congr 1; exact extMapLinearEquiv_naturality r eModel (fun _ ↦ by simp [heMD]) z)
      (fun z ↦ extMapLinearEquiv_naturality r eModel heMx z) c' d]
    have h1y : 1 + (y - 1) = y := by abel
    have hbc_y := blockCount_extMap_permOp_prime (K := ZMod p) p hp_odd w r; dsimp only at hbc_y
    by_cases hc1' : c' = 1
    · subst hc1'; by_cases hdvd : p ∣ r
      · obtain ⟨n, hn⟩ := hdvd; have hr_eq : r = n * p := by rw [hn, mul_comm]
        rw [if_pos ⟨rfl, ⟨n, hn⟩⟩, hr_eq, Nat.mul_div_cancel n hp.pos]; subst hr_eq
        let sec : (Fin w → ZMod p) →ₗ[ZMod p] N := ⟨⟨fun v x ↦ if x.2 = 0 then v x.1 else 0, fun _ _ ↦ funext fun x ↦ by by_cases hx : x.2 = 0 <;> simp [hx]⟩, fun _ _ ↦ funext fun x ↦ by by_cases hx : x.2 = 0 <;> simp [hx]⟩
        have hsec_s : ∀ i : Fin w, sec (Pi.single i 1) = Pi.single (i, (0 : ZMod p)) 1 := fun i ↦ funext fun ⟨j, a⟩ ↦ by simp only [sec, LinearMap.coe_mk, AddHom.coe_mk, Pi.single_apply]; by_cases ha : a = 0; · subst ha; simp; · simp [ha]
        have hsec_c : ∀ u : Fin w → ZMod p, sec (jordanBlock (ZMod p) w u) = xN (sec u) := fun u ↦ funext fun ⟨j, a⟩ ↦ by
          simp only [sec, xN, prodFunOp_apply, LinearMap.coe_mk, AddHom.coe_mk, Module.End.one_apply]
          by_cases ha : a = 0
          · subst ha; simp only [↓reduceIte]; conv_lhs => rw [show u = ∑ i : Fin w, u i • Pi.single i (1 : ZMod p) from funext fun t ↦ by simp [Finset.sum_apply, Pi.single_apply], map_sum]
            simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul]
            exact Finset.sum_congr rfl fun i _ ↦ by rw [Finset.sum_eq_single (0 : ZMod p) (fun _ _ hb ↦ by simp [hb]) (fun h ↦ absurd (Finset.mem_univ _) h)]; simp [mul_comm]
          · simp only [ha, ↓reduceIte]; exact (Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun b _ ↦ by by_cases hb : b = 0; · subst hb; simp [Pi.single_eq_of_ne ha]; · simp [hb]).symm
        let Dnp := extMap (n * p) y - 1
        have hcomm_np : Commute Dnp (extMap (n * p) xN) := by have h := commute_extMap_diff hcomm_yx (n * p); rwa [h1y] at h
        let Θ := (subquotEquivBottomLayerOne Dnp).toLinearMap.comp ((normWedgeLift p hp_odd y hy_p n).comp (exteriorPower.map n sec))
        have hΘi : Function.Injective Θ := (subquotEquivBottomLayerOne Dnp).injective.comp (normWedgeLift_comp_sec_injective p hp_odd w n σ (fun _ ↦ rfl) hσ_pow hσ_p hy_p sec hsec_s)
        have hfin : finrank (ZMod p) (⋀[ZMod p]^n (Fin w → ZMod p)) = finrank (ZMod p) (BottomLayer Dnp 1) := by
          rw [exteriorPower.finrank_eq, finrank_fin_fun, finrank_bottomLayer_eq_blockCount (K := ZMod p) (u := extMap (n * p) y) le_rfl, hbc_y.2, if_pos (dvd_mul_left p n), Nat.mul_div_cancel n hp.pos]
        let eΘ := LinearEquiv.ofBijective Θ ⟨hΘi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mp hΘi⟩
        have heΘ : ∀ z, eΘ (extMap n (jordanBlock (ZMod p) w) z) = bottomLayerMap Dnp (extMap (n * p) xN) hcomm_np 1 (eΘ z) := fun z ↦ by
          have hker : ∀ v ∈ LinearMap.ker Dnp, extMap (n * p) xN v ∈ LinearMap.ker Dnp := fun v hv ↦ by rw [LinearMap.mem_ker, ← Module.End.mul_apply, hcomm_np.eq, Module.End.mul_apply, LinearMap.mem_ker.mp hv, map_zero]
          have hrng : ∀ v ∈ LinearMap.range Dnp, extMap (n * p) xN v ∈ LinearMap.range Dnp := fun _ ⟨v, hv⟩ ↦ ⟨extMap (n * p) xN v, by rw [← hv, ← Module.End.mul_apply, hcomm_np.eq, Module.End.mul_apply]⟩
          change subquotEquivBottomLayerOne Dnp (normWedgeLift p hp_odd y hy_p n (exteriorPower.map n sec (extMap n (jordanBlock (ZMod p) w) z))) = _
          rw [normWedgeLift_comp_equivariant p hp_odd y xN hy_p hxy (jordanBlock (ZMod p) w) sec (fun u ↦ by rw [hsec_c u, sub_self]; simp) n hker hrng z]
          rcases Submodule.Quotient.mk_surjective _ (normWedgeLift p hp_odd y hy_p n (exteriorPower.map n sec z)) with ⟨v, hv⟩; rw [← hv]; rfl
        have hcongr : blockCount (bottomLayerMap (extMap (n * p) (1 + (y - 1)) - 1) (extMap (n * p) xN) (commute_extMap_diff hcomm_yx (n * p)) 1) d = blockCount (bottomLayerMap Dnp (extMap (n * p) xN) hcomm_np 1) d := by
          have : extMap (n * p) (1 + (y - 1)) - 1 = Dnp := by rw [h1y]
          exact blockCount_bottomLayerMap_conj _ hcomm_np (LinearEquiv.refl _ _) (fun _ ↦ by rw [this]; rfl) (fun _ ↦ rfl) 1 d
        rw [hcongr, ← blockCount_conj _ _ eΘ heΘ d]
      · rw [if_neg (fun h ↦ hdvd h.2)]
        haveI : Subsingleton (BottomLayer (extMap r (1 + (y - 1)) - 1) 1) := Module.finrank_zero_iff.mp (by rw [h1y, finrank_bottomLayer_eq_blockCount (K := ZMod p) (u := extMap r y) le_rfl, hbc_y.2, if_neg hdvd])
        exact blockCount_of_subsingleton _ d
    · rw [if_neg (fun h ↦ hc1' h.1)]
      haveI : Subsingleton (BottomLayer (extMap r (1 + (y - 1)) - 1) c') := Module.finrank_zero_iff.mp (by rw [h1y, finrank_bottomLayer_eq_blockCount (K := ZMod p) (u := extMap r y) hc1]; exact hbc_y.1 c' hc1' (by omega))
      exact blockCount_of_subsingleton _ d
  letI : Algebra (ZMod p) K := (ZMod.castHom (dvd_refl p) K).toAlgebra
  have hjb_bc : ∀ n (i j : Fin n), algebraMap (ZMod p) K (jordanBlock (ZMod p) n (Pi.single i 1) j) = jordanBlock K n (Pi.single i 1) j := fun n i j ↦ by
    simp only [jordanBlock, LinearMap.add_apply, Module.End.one_apply, Pi.add_apply, shift_apply_val, map_add]; congr 1
    · simp [Pi.single_apply, apply_ite (algebraMap (ZMod p) K)]
    · split_ifs <;> simp [Pi.single_apply, apply_ite (algebraMap (ZMod p) K)]
  have hpf_bc : ∀ (f₀ : Module.End (ZMod p) (Fin w → ZMod p)) (fK : Module.End K (Fin w → K)) (g₀ : Module.End (ZMod p) (Fin p → ZMod p)) (gK : Module.End K (Fin p → K)),
      (∀ i j, algebraMap (ZMod p) K (f₀ (Pi.single i 1) j) = fK (Pi.single i 1) j) → (∀ i j, algebraMap (ZMod p) K (g₀ (Pi.single i 1) j) = gK (Pi.single i 1) j) →
      ∀ ab cd, algebraMap (ZMod p) K (prodFunOp f₀ g₀ (Pi.single ab 1) cd) = prodFunOp fK gK (Pi.single ab 1) cd := fun f₀ fK g₀ gK hf hg ab cd ↦ by
    simp only [prodFunOp_apply, map_sum, map_mul]; refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    rw [hf, hg, Pi.single_apply, Pi.single_apply, apply_ite (algebraMap (ZMod p) K), map_one, map_zero]
  letI : LinearOrder (Fin w × Fin p) := LinearOrder.lift' finProdFinEquiv finProdFinEquiv.injective
  obtain ⟨eExt, heExt⟩ := extMap_baseChange_equiv (K := K) (X := Fin w × Fin p) p r
  have hcomm0 := commute_tensor_jordanBlock (K := ZMod p) w p
  rw [blockCount_bottomLayer_extMap_tensor_prodFunOp p w r c' d hcomm]
  let D₀ : Module.End (ZMod p) ((Fin w × Fin p) → ZMod p) := prodFunOp 1 (jordanBlock (ZMod p) p) - 1
  let x₀ : Module.End (ZMod p) ((Fin w × Fin p) → ZMod p) := prodFunOp (jordanBlock (ZMod p) w) 1
  let DK : Module.End K ((Fin w × Fin p) → K) := prodFunOp 1 (jordanBlock K p) - 1
  let xK : Module.End K ((Fin w × Fin p) → K) := prodFunOp (jordanBlock K w) 1
  have hD_bc : ∀ z, eExt ((extMap r (1 + D₀) - 1).baseChange K z) = (extMap r (1 + DK) - 1) (eExt z) := fun z ↦ by
    rw [add_sub_cancel, add_sub_cancel, LinearMap.baseChange_sub, LinearMap.baseChange_one, LinearMap.sub_apply, Module.End.one_apply, map_sub, LinearMap.sub_apply, Module.End.one_apply]
    congr 1; exact heExt _ _ (hpf_bc 1 1 (jordanBlock (ZMod p) p) (jordanBlock K p) (fun _ _ ↦ by simp [Pi.single_apply, apply_ite (algebraMap (ZMod p) K)]) (hjb_bc p)) z
  have hx_bc : ∀ z, eExt ((extMap r x₀).baseChange K z) = extMap r xK (eExt z) :=
    heExt _ _ (hpf_bc (jordanBlock (ZMod p) w) (jordanBlock K w) 1 1 (hjb_bc w) (fun _ _ ↦ by simp [Pi.single_apply, apply_ite (algebraMap (ZMod p) K)]))
  have hcpf0 := commute_prodFunOp_jb (R := ZMod p) p w
  have hcpfK : Commute (extMap r (1 + DK) - 1) (extMap r xK) := commute_exteriorPower_map_diff (commute_prodFunOp_jb (R := K) p w) r
  have hbc_comm : Commute ((extMap r (1 + D₀) - 1).baseChange K) ((extMap r x₀).baseChange K) := by
    rw [Commute, SemiconjBy, ← LinearMap.baseChange_comp, ← LinearMap.baseChange_comp]; exact congrArg (LinearMap.baseChange K) (commute_exteriorPower_map_diff hcpf0 r).eq
  rw [← blockCount_bottomLayerMap_conj hbc_comm hcpfK eExt hD_bc hx_bc c' d,
    blockCount_bottomLayerMap_baseChange (commute_exteriorPower_map_diff hcpf0 r) hbc_comm hc1 d,
    ← blockCount_bottomLayer_extMap_tensor_prodFunOp p w r c' d hcomm0, hzmod hcomm0]
  split_ifs with hcond
  · obtain ⟨eW, heW⟩ := extMap_baseChange_equiv (K := K) (X := Fin w) p (r / p)
    have h0K : Commute (0 : Module.End K (⋀[K]^(r / p) (Fin w → K))) (extMap (r / p) (jordanBlock K w)) := Commute.zero_left _
    have h0₀ : Commute (0 : Module.End (ZMod p) (⋀[ZMod p]^(r / p) (Fin w → ZMod p))) (extMap (r / p) (jordanBlock (ZMod p) w)) := Commute.zero_left _
    have h0bc : Commute ((0 : Module.End (ZMod p) (⋀[ZMod p]^(r / p) (Fin w → ZMod p))).baseChange K) ((extMap (r / p) (jordanBlock (ZMod p) w)).baseChange K) := by rw [LinearMap.baseChange_zero]; exact Commute.zero_left _
    rw [← blockCount_conj _ _ bottomLayerZeroOneEquiv (bottomLayerZeroOneEquiv_map _ h0K) d,
      ← blockCount_conj _ _ bottomLayerZeroOneEquiv (bottomLayerZeroOneEquiv_map _ h0₀) d,
      ← blockCount_bottomLayerMap_baseChange h0₀ h0bc le_rfl d]
    exact (blockCount_bottomLayerMap_conj h0bc h0K eW (fun _ ↦ by simp) (heW _ _ (hjb_bc w)) 1 d).symm
  · rfl
theorem hasLayerParity_extMap_tensor_c_one (p : ℕ) [Fact p.Prime] [CharP K p] (w r : ℕ) (hJw : HasParity p (extMap r (jordanBlock K w)) ((r : ZMod 2) * ((w + 1 : ℕ) : ZMod 2) + 1)) : HasLayerParity p (extMap r (1 + LinearMap.lTensor (Fin w → K) (shift K 1)) - 1)
      (extMap r (LinearMap.rTensor (Fin 1 → K) (jordanBlock K w))) (commute_extMap_diff (commute_tensor_jordanBlock w 1) r)
      ((r : ZMod 2) * ((w + 1 : ℕ) : ZMod 2) + 1) := by
  have hs1 : shift K 1 = 0 := LinearMap.ext fun _ ↦ funext fun i ↦ by fin_cases i; rfl
  let e1 : ((Fin w → K) ⊗[K] (Fin 1 → K)) ≃ₗ[K] (Fin w → K) :=
    (TensorProduct.congr (LinearEquiv.refl K _) (LinearEquiv.funUnique (Fin 1) K K)).trans (TensorProduct.rid K _)
  exact hasLayerParity_of_zero_equiv (commute_extMap_diff (commute_tensor_jordanBlock w 1) r) (extMapLinearEquiv r e1)
    (fun _ ↦ by rw [hs1, LinearMap.lTensor_zero, add_zero, extMap_one, sub_self, LinearMap.zero_apply, map_zero])
    (fun z ↦ extMapLinearEquiv_naturality r e1 (fun u ↦ by induction u using TensorProduct.inductionOn with | tmul _ _ => simp [e1, map_smul] | add _ _ ha hb => simp [map_add, ha, hb]) z) hJw
theorem hasLayerParity_extMap_tensor_c_prime_of_hasParity (p : ℕ) [Fact p.Prime] [CharP K p] (hp_odd : Odd p) (w a : ℕ) (hP : p ∣ a → HasParity p (extMap (a / p) (jordanBlock K w)) (((a / p) * (w - 1) + 1 : ℕ) : ZMod 2)) : HasLayerParity p (extMap a (1 + LinearMap.lTensor (Fin w → K) (shift K p)) - 1)
      (extMap a (LinearMap.rTensor (Fin p → K) (jordanBlock K w))) (commute_extMap_diff (commute_tensor_jordanBlock w p) a)
      ((a : ZMod 2) * ((w + p : ℕ) : ZMod 2) + 1) := by
  have hp : p.Prime := Fact.out; have hp_zmod : (p : ZMod 2) = 1 := zmod2_cast_odd hp_odd
  intro c' hc1 hcp d hd hne
  rw [blockCount_bottomLayer_extMap_jordanBlock_prime p hp_odd w a (commute_tensor_jordanBlock w p) hc1 hcp d] at hne
  by_cases hcond : c' = 1 ∧ p ∣ a
  · rcases hcond with ⟨rfl, hpa⟩; rw [if_pos ⟨rfl, hpa⟩] at hne; rw [hP hpa d hd hne]
    rcases hpa with ⟨b, rfl⟩; rw [Nat.mul_div_cancel_left b hp.pos] at hne ⊢
    by_cases hw0 : w = 0
    · subst hw0; by_cases hb0 : b = 0; · subst hb0; simp [zmod2_add_self]
      · exact absurd (blockCount_extMap_of_finrank_lt (jordanBlock K 0) (by rw [finrank_fin_fun]; omega) d) hne
    · rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ w), Nat.cast_one, Nat.cast_mul, hp_zmod, one_mul, Nat.cast_add, hp_zmod]
      have hneg : ∀ z : ZMod 2, -z = z := fun z ↦ by fin_cases z <;> rfl; simp only [sub_eq_add_neg, hneg]
      calc (b : ZMod 2) * ((w : ZMod 2) + 1) + 1 = (b : ZMod 2) * ((w : ZMod 2) + 1) + 1 + (1 + 1) := by rw [zmod2_add_self, add_zero]
        _ = (b : ZMod 2) * ((w : ZMod 2) + 1) + 1 + 1 + 1 := by ring
  · rw [if_neg hcond] at hne; exact absurd rfl hne
theorem hasLayerParity_extMap_tensor_c_prime (p : ℕ) [Fact p.Prime] [CharP K p] (hp_odd : Odd p) (w : ℕ) : HasLayerParity p (extMap p (1 + LinearMap.lTensor (Fin w → K) (shift K p)) - 1)
      (extMap p (LinearMap.rTensor (Fin p → K) (jordanBlock K w))) (commute_extMap_diff (commute_tensor_jordanBlock w p) p)
      ((p : ZMod 2) * ((w + p : ℕ) : ZMod 2) + 1) :=
  hasLayerParity_extMap_tensor_c_prime_of_hasParity p hp_odd w p fun _ d _ hne ↦ by
    rw [Nat.div_self (Fact.out : p.Prime).pos, blockCount_extMap_one] at hne
    by_cases hw0 : w = 0
    · subst hw0; exact absurd (blockCount_of_subsingleton _ d) hne
    · rw [blockCount_jordanBlock K (by omega : 0 < w) d] at hne
      have hdw : d = w := by split_ifs at hne with h <;> [exact h; exact absurd rfl hne]
      rw [hdw, Nat.div_self (Fact.out : p.Prime).pos, one_mul, Nat.sub_add_cancel (by omega : 1 ≤ w)]
theorem hasParity_extMap_jordanBlock_of_layerSplit (p : ℕ) [Fact p.Prime] [CharP K p] (hp_odd : Odd p)
    {i k r n : ℕ} (hi : 1 ≤ i) (hk1 : 1 ≤ k) (hkp : k ≤ p - 1) (hrs : r ≤ p ^ i)
    (hLeft : ∀ a ≤ n, HasLayerParity p (extMap a (1 + LinearMap.lTensor (Fin (p ^ i - r) → K) (shift K k)) - 1)
      (extMap a (LinearMap.rTensor (Fin k → K) (jordanBlock K (p ^ i - r)))) (commute_extMap_diff (commute_tensor_jordanBlock (p ^ i - r) k) a) ((a : ZMod 2) * (((p ^ i - r) + k : ℕ) : ZMod 2) + 1))
    (hRight : ∀ b ≤ n, HasLayerParity p (extMap b (1 + LinearMap.lTensor (Fin r → K) (shift K (k + 1))) - 1)
      (extMap b (LinearMap.rTensor (Fin (k + 1) → K) (jordanBlock K r))) (commute_extMap_diff (commute_tensor_jordanBlock r (k + 1)) b) ((b : ZMod 2) * ((r + (k + 1) : ℕ) : ZMod 2) + 1)) :
    HasParity p (extMap n (jordanBlock K (k * p ^ i + r))) ((n * (k * p ^ i + r - 1) + 1 : ℕ) : ZMod 2) := by
  have h := (extExpAlgData K).hasParity_jordanBlock_of_layerSplit_of_singleBlock p hp_odd (extExpAlgData_singleBlockSubOne p) (extExpAlgData_singleBlockMap p) hi hk1 hkp hrs
    (fun a ha ↦ hasLayerParity_congr_ops (by rw [extExpAlgData_hom]; rfl) (by rw [extExpAlgData_hom]; rfl) _ _ (hLeft a ha))
    (fun b hb ↦ hasLayerParity_congr_ops (by rw [extExpAlgData_hom]; rfl) (by rw [extExpAlgData_hom]; rfl) _ _ (hRight b hb))
  intro d hd hne; exact h d hd (by rwa [extExpAlgData_hom])
end PrimeLayerAndParity
end

end OddPJordan
