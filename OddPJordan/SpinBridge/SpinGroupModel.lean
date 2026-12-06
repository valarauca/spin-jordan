module

public import JordanCore.Exterior
public import Mathlib.LinearAlgebra.Determinant
public import TauCeti.LinearAlgebra.CliffordAlgebra.Spin.Action
public import TauCeti.RepresentationTheory.Spin.HalfSpin.Basic
public import TauCeti.RepresentationTheory.Spin.Polarization.Split.Even
import OddPJordan.SpinBridge.CayleyNormalForm
import Mathlib.Algebra.Central.End
import Mathlib.Data.Fintype.Sigma
import Mathlib.LinearAlgebra.CliffordAlgebra.Conjugation
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.GeneralLinearGroup.AlgEquiv
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.CliffordAlgebra.Spin.Transvection
import TauCeti.LinearAlgebra.CliffordAlgebra.Vectors
import TauCeti.LinearAlgebra.ExteriorPower.Basis
import TauCeti.RepresentationTheory.Spin.Structure

set_option linter.style.header false

/-!
# Spin Group and Half-Spin Lagrangian Model (`solve.md` Proposition 2.2)

Connects `CliffordAlgebra.spinGroup Q` and `TauCeti.spinPlus`/`spinMinus` to `JordanCore.ExtEven`
and `JordanCore.ExtOdd` of `⨁ J_{d_i}`:

1. `spinRep_eq_smul_exteriorAlgebra_map`: `spinRep Q P u = c • ExteriorAlgebra.map (g|_{P.W})`
   with `c ^ 2 * det (g|_{P.W}) = 1` on any `u`-adapted polarization `P` (`P.line = ⊥`).
2. `spinHalfSpin_equiv_of_polarizations`: polarization independence of `{spinPlus, spinMinus}`.
3. `solve_prop22_spinGroup_halfSpin_model`, `spinGroup_halfSpin_blockCount_of_unipotent`,
   `spinGroup_sep_of_ext_sep`, `spinGroup_sep_of_hasParity_extMap`, `spinGroup_sep_of_sdim_ne`,
   `spinGroup_sep_of_n1_extOdd_zero`: general half-spin model and separation transfer theorems.
4. `exists_unipotent_spinGroup_of_partition`: explicit unipotent lift via
   `CliffordAlgebra.spinTransvection`.
-/

namespace OddPJordan

open Module JordanCore CliffordAlgebra TauCeti
open scoped TensorProduct

section PrivateHelpers

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

private lemma det_eq_one_of_isUnipotent [FiniteDimensional K V] {f : Module.End K V}
    (hf : IsUnipotent f) : LinearMap.det f = 1 := by
  have h1 : exteriorPower.map (finrank K V) f = LinearMap.id := extMap_finrank_eq_one hf
  have h2 := LinearMap.map_exteriorPower_finrank_eq_det_smul f
  haveI : Nontrivial (⋀[K]^(finrank K V) V) :=
    Module.nontrivial_of_finrank_pos (by rw [exteriorPower.finrank_eq, Nat.choose_self]; exact one_pos)
  obtain ⟨v, hv⟩ := exists_ne (0 : ⋀[K]^(finrank K V) V)
  exact smul_left_injective K hv (by simpa only [LinearMap.smul_apply, LinearMap.id_apply, one_smul]
    using LinearMap.congr_fun (h2.symm.trans h1) v : LinearMap.det f • v = (1 : K) • v)

private lemma isUnipotent_inv {e : V ≃ₗ[K] V} (he : IsUnipotent e.toLinearMap) :
    IsUnipotent e.symm.toLinearMap := by
  obtain ⟨m, hm⟩ := he
  have h1 : e.toLinearMap * e.symm.toLinearMap = 1 := LinearMap.ext fun x ↦ e.apply_symm_apply x
  have h2 : e.symm.toLinearMap * e.toLinearMap = 1 := LinearMap.ext fun x ↦ e.symm_apply_apply x
  have hsub : e.symm.toLinearMap - 1 = (-e.symm.toLinearMap) * (e.toLinearMap - 1) := by
    rw [mul_sub, neg_mul, h2, mul_one]; abel
  have hcomm : Commute (-e.symm.toLinearMap) (e.toLinearMap - 1) := by
    rw [Commute, SemiconjBy, mul_sub, sub_mul, neg_mul, mul_neg, h1, h2, mul_one, one_mul]
  exact ⟨m, by rw [hsub, hcomm.mul_pow, hm, mul_zero]⟩

private lemma topCoord_contractLeft_eq_zero {W : Type*} [AddCommGroup W] [Module K W]
    [FiniteDimensional K W] (φ : Module.Dual K W) (z : ExteriorAlgebra K W) :
    (Module.finBasis K W).ExteriorAlgebra.coord Finset.univ (CliffordAlgebra.contractLeft φ z) = 0 := by
  let b := Module.finBasis K W; let n := finrank K W
  have hmem_pow : ∀ r (v : Fin r → W),
      CliffordAlgebra.contractLeft φ (ExteriorAlgebra.ιMulti K r v) ∈
        (⋀[K]^(r - 1) W : Submodule K (ExteriorAlgebra K W)) := fun r ↦ by
    induction r with
    | zero => intro _; rw [ExteriorAlgebra.ιMulti_apply]; simp [CliffordAlgebra.contractLeft_one]
    | succ r ih =>
      intro v; rw [ExteriorAlgebra.ιMulti_succ_apply, CliffordAlgebra.contractLeft_ι_mul]
      refine Submodule.sub_mem _ (Submodule.smul_mem _ _ (ExteriorAlgebra.ιMulti_range K r ⟨_, rfl⟩)) ?_
      cases r with
      | zero => rw [ExteriorAlgebra.ιMulti_apply]; simp [CliffordAlgebra.contractLeft_one]
      | succ r =>
        have hp := ih (v ∘ Fin.succ); rw [← exteriorPower.ιMulti_span_fixedDegree K r] at hp
        refine Submodule.span_induction (p := fun a _ ↦ ExteriorAlgebra.ι K (v 0) * a ∈
          (⋀[K]^(r + 1) W : Submodule K (ExteriorAlgebra K W))) ?_ (by simp)
          (fun _ _ _ _ h1 h2 ↦ by rw [mul_add]; exact Submodule.add_mem _ h1 h2)
          (fun c _ _ h1 ↦ by rw [mul_smul_comm]; exact Submodule.smul_mem _ c h1) hp
        rintro _ ⟨w, rfl⟩
        rw [show ExteriorAlgebra.ι K (v 0) * ExteriorAlgebra.ιMulti K r w =
          ExteriorAlgebra.ιMulti K (r + 1) (Fin.cons (v 0) w) by rw [ExteriorAlgebra.ιMulti_succ_apply, Fin.cons_zero]; rfl]
        exact ExteriorAlgebra.ιMulti_range K (r + 1) ⟨_, rfl⟩
  have htop_lt : ∀ r < n, ∀ w ∈ (⋀[K]^r W : Submodule K (ExteriorAlgebra K W)),
      b.ExteriorAlgebra.coord Finset.univ w = 0 := fun r hr w hw ↦
    Submodule.span_induction (p := fun (a : ⋀[K]^r W) _ ↦ b.ExteriorAlgebra.coord Finset.univ a.1 = 0)
      (fun _ ⟨t, rfl⟩ ↦ by
        rw [← ExteriorAlgebra.basis_eq_coe_basis, Module.Basis.coord_apply, Module.Basis.repr_self]
        exact Finsupp.single_eq_of_ne fun heq ↦ by have := t.2; rw [← heq, Finset.card_univ, Fintype.card_fin] at this; omega)
      (by simp) (fun _ _ _ _ h1 h2 ↦ by simp [h1, h2]) (fun _ _ _ h1 ↦ by simp [h1])
      (by rw [(b.exteriorPower r).span_eq]; trivial : (⟨w, hw⟩ : ⋀[K]^r W) ∈ _)
  exact Submodule.span_induction (p := fun a _ ↦ b.ExteriorAlgebra.coord Finset.univ (CliffordAlgebra.contractLeft φ a) = 0)
    (fun _ ⟨S, rfl⟩ ↦ by
      by_cases hS0 : S.card = 0
      · subst (Finset.card_eq_zero.mp hS0); rw [ExteriorAlgebra.basis_apply_ofCard b (n := 0) rfl]
        simp [ExteriorAlgebra.ιMulti_family, ExteriorAlgebra.ιMulti_apply, CliffordAlgebra.contractLeft_one]
      · have hle : S.card ≤ n := by simpa [Fintype.card_fin] using Finset.card_le_univ S
        rw [ExteriorAlgebra.basis_apply_ofCard b (n := S.card) rfl]
        exact htop_lt (S.card - 1) (by omega) _ (hmem_pow S.card _))
    (by simp) (fun _ _ _ _ h1 h2 ↦ by simp [h1, h2]) (fun _ _ _ h1 ↦ by simp [h1])
    (by rw [b.ExteriorAlgebra.span_eq]; trivial)

private lemma chevalley_form_contractLeft {W : Type*} [AddCommGroup W] [Module K W]
    [FiniteDimensional K W] (φ : Module.Dual K W) (s t : ExteriorAlgebra K W) :
    let top := (Module.finBasis K W).ExteriorAlgebra.coord Finset.univ
    top (CliffordAlgebra.reverse (CliffordAlgebra.contractLeft φ s) * t) =
      top (CliffordAlgebra.reverse s * CliffordAlgebra.contractLeft φ t) := by
  dsimp only; set top := (Module.finBasis K W).ExteriorAlgebra.coord Finset.univ
  have hw : ∀ (x : W) (a b : ExteriorAlgebra K W), top (CliffordAlgebra.reverse (ExteriorAlgebra.ι K x * a) * b) =
      top (CliffordAlgebra.reverse a * (ExteriorAlgebra.ι K x * b)) := fun _ _ _ ↦ by
    rw [CliffordAlgebra.reverse.map_mul, CliffordAlgebra.reverse_ι, mul_assoc]
  induction s using CliffordAlgebra.left_induction generalizing t with
  | algebraMap _ =>
    rw [CliffordAlgebra.contractLeft_algebraMap, map_zero, zero_mul, map_zero,
      CliffordAlgebra.reverse.commutes, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
      map_smul, topCoord_contractLeft_eq_zero, smul_zero]
  | add _ _ iha ihb => simp only [map_add, add_mul, iha, ihb]
  | ι_mul _ x ih =>
    rw [CliffordAlgebra.contractLeft_ι_mul, map_sub, map_smul, sub_mul, smul_mul_assoc, map_sub,
      map_smul, hw, ih (ExteriorAlgebra.ι K x * t), CliffordAlgebra.contractLeft_ι_mul,
      mul_sub, mul_smul_comm, map_sub, map_smul, sub_sub_cancel, hw]

private lemma chevalley_form_spinAction {Q : QuadraticForm K V} (P : SpinPolarizationData Q)
    [FiniteDimensional K V] (hline : P.line = ⊥) (a : CliffordAlgebra Q)
    (s t : ExteriorAlgebra K P.W) :
    let top := (Module.finBasis K P.W).ExteriorAlgebra.coord Finset.univ
    top (CliffordAlgebra.reverse (spinAction Q P a s) * t) =
      top (CliffordAlgebra.reverse s * spinAction Q P (CliffordAlgebra.reverse a) t) := by
  dsimp only; set top := (Module.finBasis K P.W).ExteriorAlgebra.coord Finset.univ
  have hvec : ∀ (v : V) (s t : ExteriorAlgebra K P.W),
      top (CliffordAlgebra.reverse (P.cliffordOperator v s) * t) =
        top (CliffordAlgebra.reverse s * P.cliffordOperator v t) := fun v s t ↦ by
    obtain ⟨⟨⟨x, y⟩, z⟩, rfl⟩ := P.decompositionEquiv.surjective v
    rw [P.decompositionEquiv_apply, (Submodule.mem_bot K).mp (hline ▸ z.2), add_zero, map_add,
      LinearMap.add_apply, LinearMap.add_apply, P.cliffordOperator_coe_W, P.cliffordOperator_coe_W',
      P.wedge_apply, P.wedge_apply, P.contract_apply, P.contract_apply, map_add, add_mul, mul_add, map_add, map_add]
    exact congrArg₂ (· + ·) (by rw [CliffordAlgebra.reverse.map_mul, CliffordAlgebra.reverse_ι, mul_assoc])
      (chevalley_form_contractLeft (P.pairingEquiv y) s t)
  induction a using CliffordAlgebra.left_induction generalizing s t with
  | algebraMap _ => simp only [CliffordAlgebra.reverse.commutes, AlgHom.commutes, Module.algebraMap_end_apply,
      map_smul, smul_mul_assoc, mul_smul_comm]
  | add _ _ ihx ihy => simp only [map_add, LinearMap.add_apply, add_mul, mul_add, ihx, ihy]
  | ι_mul _ _ ih =>
    rw [map_mul (spinAction Q P), Module.End.mul_apply, spinAction_ι, CliffordAlgebra.reverse.map_mul,
      CliffordAlgebra.reverse_ι, map_mul (spinAction Q P), Module.End.mul_apply, spinAction_ι, hvec, ih]

private def prodSwapAlgEquiv (A B : Type*) [Semiring A] [Algebra K A] [Semiring B] [Algebra K B] :
    (A × B) ≃ₐ[K] (B × A) where
  toFun p := (p.2, p.1); invFun p := (p.2, p.1)
  left_inv _ := rfl; right_inv _ := rfl; map_mul' _ _ := rfl; map_add' _ _ := rfl; commutes' _ := rfl

private lemma prod_end_algEquiv_fst {A₁ B₁ A₂ B₂ : Type*}
    [AddCommGroup A₁] [Module K A₁] [FiniteDimensional K A₁] [AddCommGroup B₁] [Module K B₁]
    [AddCommGroup A₂] [Module K A₂] [FiniteDimensional K A₂] [AddCommGroup B₂] [Module K B₂]
    (Ψ : (Module.End K A₁ × Module.End K B₁) ≃ₐ[K] (Module.End K A₂ × Module.End K B₂))
    (h10 : Ψ (1, 0) = (1, 0)) :
    ∃ eA : A₁ ≃ₗ[K] A₂, ∀ (f : Module.End K A₁) (g : Module.End K B₁) (a : A₁),
      eA (f a) = (Ψ (f, g)).1 (eA a) := by
  have hmul : ∀ f g, Ψ (f, 0) = ((Ψ (f, g)).1, 0) := fun f g ↦ by
    have h := congrArg Ψ (show (f, g) * ((1 : Module.End K A₁), 0) = (f, 0) by ext <;> simp)
    rw [map_mul, h10] at h; exact h.symm.trans (by ext <;> simp)
  have hsymm_f0 : ∀ f', Ψ.symm (f', 0) = ((Ψ.symm (f', 0)).1, 0) := fun f' ↦ by
    have h := congrArg Ψ.symm (show (f', (0 : Module.End K B₂)) * (1, 0) = (f', 0) by ext <;> simp)
    rw [map_mul, Ψ.symm_apply_eq.mpr h10.symm] at h; exact h.symm.trans (by ext <;> simp)
  let φA : Module.End K A₁ ≃ₐ[K] Module.End K A₂ :=
    { toFun := fun f ↦ (Ψ (f, 0)).1, invFun := fun f' ↦ (Ψ.symm (f', 0)).1
      left_inv := fun f ↦ by simpa using (congrArg (fun p ↦ (Ψ.symm p).1) (hmul f 0)).symm
      right_inv := fun f' ↦ by simpa using (congrArg (fun p ↦ (Ψ p).1) (hsymm_f0 f')).symm
      map_mul' := fun f₁ f₂ ↦ by simpa using congrArg Prod.fst (map_mul Ψ (f₁, (0 : Module.End K B₁)) (f₂, 0))
      map_add' := fun f₁ f₂ ↦ by simpa using congrArg Prod.fst (map_add Ψ (f₁, (0 : Module.End K B₁)) (f₂, 0))
      commutes' := fun r ↦ by
        simpa [h10] using congrArg Prod.fst (show Ψ (algebraMap K (Module.End K A₁) r, 0) =
          algebraMap K (Module.End K A₂ × Module.End K B₂) r * Ψ (1, 0) by
          rw [← AlgHomClass.commutes Ψ r, ← map_mul]; congr 1; ext <;> simp) }
  obtain ⟨eA, heA⟩ := φA.eq_linearEquivConjAlgEquiv
  refine ⟨eA, fun f g a ↦ ?_⟩
  have h1 := congrArg (fun T : Module.End K A₂ ↦ T (eA a)) (AlgEquiv.ext_iff.mp heA f)
  simp only [φA, AlgEquiv.coe_mk, Equiv.coe_fn_mk, LinearEquiv.conjAlgEquiv_apply,
    LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply] at h1
  rw [← congrArg Prod.fst (hmul f g)]; exact h1.symm

private lemma prod_end_algEquiv_of_idempotent {A₁ B₁ A₂ B₂ : Type*}
    [AddCommGroup A₁] [Module K A₁] [FiniteDimensional K A₁] [AddCommGroup B₁] [Module K B₁] [FiniteDimensional K B₁]
    [AddCommGroup A₂] [Module K A₂] [FiniteDimensional K A₂] [AddCommGroup B₂] [Module K B₂] [FiniteDimensional K B₂]
    (Ψ : (Module.End K A₁ × Module.End K B₁) ≃ₐ[K] (Module.End K A₂ × Module.End K B₂))
    (h10 : Ψ (1, 0) = (1, 0)) :
    ∃ (eA : A₁ ≃ₗ[K] A₂) (eB : B₁ ≃ₗ[K] B₂), ∀ f g,
      (∀ a, eA (f a) = (Ψ (f, g)).1 (eA a)) ∧ (∀ b, eB (g b) = (Ψ (f, g)).2 (eB b)) := by
  obtain ⟨eA, heA⟩ := prod_end_algEquiv_fst Ψ h10
  have h01 : Ψ (0, 1) = (0, 1) := by
    have h := congrArg Ψ (show ((1 : Module.End K A₁), (0 : Module.End K B₁)) + (0, 1) = 1 by ext <;> simp)
    rw [map_add, map_one, h10] at h
    exact Prod.ext (by simpa using congrArg Prod.fst h) (by simpa using congrArg Prod.snd h)
  let Ψ' := (prodSwapAlgEquiv (K := K) (Module.End K B₁) (Module.End K A₁)).trans
    (Ψ.trans (prodSwapAlgEquiv (K := K) (Module.End K A₂) (Module.End K B₂)))
  obtain ⟨eB, heB⟩ := prod_end_algEquiv_fst Ψ' (by simp [Ψ', prodSwapAlgEquiv, h01])
  exact ⟨eA, eB, fun f g ↦ ⟨heA f g, fun b ↦ heB g f b⟩⟩

private lemma prod_end_algEquiv_cases {A₁ B₁ A₂ B₂ : Type*}
    [AddCommGroup A₁] [Module K A₁] [FiniteDimensional K A₁] [Nontrivial A₁]
    [AddCommGroup B₁] [Module K B₁] [FiniteDimensional K B₁] [Nontrivial B₁]
    [AddCommGroup A₂] [Module K A₂] [FiniteDimensional K A₂] [Nontrivial A₂]
    [AddCommGroup B₂] [Module K B₂] [FiniteDimensional K B₂] [Nontrivial B₂]
    (Ψ : (Module.End K A₁ × Module.End K B₁) ≃ₐ[K] (Module.End K A₂ × Module.End K B₂)) :
    (∃ (eA : A₁ ≃ₗ[K] A₂) (eB : B₁ ≃ₗ[K] B₂), ∀ f g,
      (∀ a, eA (f a) = (Ψ (f, g)).1 (eA a)) ∧ (∀ b, eB (g b) = (Ψ (f, g)).2 (eB b))) ∨
    (∃ (eA : A₁ ≃ₗ[K] B₂) (eB : B₁ ≃ₗ[K] A₂), ∀ f g,
      (∀ a, eA (f a) = (Ψ (f, g)).2 (eA a)) ∧ (∀ b, eB (g b) = (Ψ (f, g)).1 (eB b))) := by
  have h10_c : Ψ (1, 0) ∈ Subalgebra.center K (Module.End K A₂ × Module.End K B₂) :=
    Subalgebra.mem_center_iff.mpr fun y ↦ by obtain ⟨x, rfl⟩ := Ψ.surjective y; rw [← map_mul, ← map_mul]; congr 1; ext <;> simp
  have h1c : (Ψ (1, 0)).1 ∈ Subalgebra.center K (Module.End K A₂) :=
    Subalgebra.mem_center_iff.mpr fun r ↦ congrArg Prod.fst ((Subalgebra.mem_center_iff.mp h10_c) (r, 0))
  have h2c : (Ψ (1, 0)).2 ∈ Subalgebra.center K (Module.End K B₂) :=
    Subalgebra.mem_center_iff.mpr fun r ↦ congrArg Prod.snd ((Subalgebra.mem_center_iff.mp h10_c) (0, r))
  rw [Algebra.IsCentral.center_eq_bot] at h1c h2c
  obtain ⟨c₁, hc₁⟩ := Algebra.mem_bot.mp h1c; obtain ⟨c₂, hc₂⟩ := Algebra.mem_bot.mp h2c
  have hidem : Ψ (1, 0) * Ψ (1, 0) = Ψ (1, 0) := by rw [← map_mul]; congr 1
  have h01_of : ∀ {W : Type*} [AddCommGroup W] [Module K W] [Nontrivial W] {c : K} {T : Module.End K W},
      algebraMap K (Module.End K W) c = T → T * T = T → c = 0 ∨ c = 1 := fun {W} _ _ _ {c T} hc ht ↦ by
    obtain ⟨w, hw⟩ := exists_ne (0 : W)
    have hsq : c * c = c := smul_left_injective K hw <| by
      simpa [Module.algebraMap_end_apply] using LinearMap.congr_fun (by rw [← hc, ← map_mul] at ht; exact ht) w
    exact (mul_eq_zero.mp (show c * (c - 1) = 0 by linear_combination hsq)).imp id sub_eq_zero.mp
  rcases h01_of hc₁ (congrArg Prod.fst hidem) with rfl | rfl <;>
    rcases h01_of hc₂ (congrArg Prod.snd hidem) with rfl | rfl
  · exfalso
    have h0 : Ψ (1, 0) = Ψ (0, 0) := by
      rw [show ((0 : Module.End K A₁), (0 : Module.End K B₁)) = 0 from rfl, map_zero]
      exact Prod.ext (by rw [← hc₁, map_zero]; rfl) (by rw [← hc₂, map_zero]; rfl)
    obtain ⟨a, ha⟩ := exists_ne (0 : A₁)
    exact ha (by simpa using LinearMap.congr_fun (congrArg Prod.fst (Ψ.injective h0)) a)
  · right
    let Ψs := Ψ.trans (prodSwapAlgEquiv (K := K) (Module.End K A₂) (Module.End K B₂))
    exact prod_end_algEquiv_of_idempotent Ψs
      (Prod.ext (by simp [Ψs, prodSwapAlgEquiv, ← hc₂]) (by simp [Ψs, prodSwapAlgEquiv, ← hc₁]))
  · left
    exact prod_end_algEquiv_of_idempotent Ψ (Prod.ext (by rw [← hc₁, map_one]) (by rw [← hc₂, map_zero]))
  · exfalso
    have h1 : Ψ (1, 0) = Ψ (1, 1) := by
      rw [show ((1 : Module.End K A₁), (1 : Module.End K B₁)) = 1 from rfl, map_one]
      exact Prod.ext (by rw [← hc₁, map_one]; rfl) (by rw [← hc₂, map_one]; rfl)
    obtain ⟨b, hb⟩ := exists_ne (0 : B₁)
    exact hb (by simpa using (LinearMap.congr_fun (congrArg Prod.snd (Ψ.injective h1)) b).symm)

private lemma spinHalfSpin_equiv_of_polarizations_aux [Invertible (2 : K)] [FiniteDimensional K V]
    {Q : QuadraticForm K V} (hV2 : 2 ≤ finrank K V)
    (P₁ P₂ : SpinPolarizationData Q) (hline₁ : P₁.line = ⊥) (hline₂ : P₂.line = ⊥) :
    (∃ (eP : spinPlus Q P₁ ≃ₗ[K] spinPlus Q P₂) (eM : spinMinus Q P₁ ≃ₗ[K] spinMinus Q P₂),
      ∀ x : CliffordAlgebra.even Q,
        (∀ s, eP (spinPlusAction Q P₁ hline₁ x s) = spinPlusAction Q P₂ hline₂ x (eP s)) ∧
        (∀ s, eM (spinMinusAction Q P₁ hline₁ x s) = spinMinusAction Q P₂ hline₂ x (eM s))) ∨
    (∃ (eP : spinPlus Q P₁ ≃ₗ[K] spinMinus Q P₂) (eM : spinMinus Q P₁ ≃ₗ[K] spinPlus Q P₂),
      ∀ x : CliffordAlgebra.even Q,
        (∀ s, eP (spinPlusAction Q P₁ hline₁ x s) = spinMinusAction Q P₂ hline₂ x (eP s)) ∧
        (∀ s, eM (spinMinusAction Q P₁ hline₁ x s) = spinPlusAction Q P₂ hline₂ x (eM s))) := by
  have hW : ∀ (P : SpinPolarizationData Q), P.line = ⊥ → P.W ≠ ⊥ := fun P hl hb ↦ by
    have := P.finrank_eq_two_mul_finrank_W_add_finrank_line; rw [hb, hl, finrank_bot] at this; omega
  haveI : Nontrivial (spinPlus Q P₁) := nontrivial_spinPlus P₁
  haveI : Nontrivial (spinMinus Q P₁) := nontrivial_spinMinus P₁ (hW P₁ hline₁)
  haveI : Nontrivial (spinPlus Q P₂) := nontrivial_spinPlus P₂
  haveI : Nontrivial (spinMinus Q P₂) := nontrivial_spinMinus P₂ (hW P₂ hline₂)
  let Ψ := (P₁.evenCliffordEquivProdEnd hline₁).symm.trans (P₂.evenCliffordEquivProdEnd hline₂)
  have hΨx : ∀ x : CliffordAlgebra.even Q,
      Ψ (spinPlusAction Q P₁ hline₁ x, spinMinusAction Q P₁ hline₁ x) =
        (spinPlusAction Q P₂ hline₂ x, spinMinusAction Q P₂ hline₂ x) := fun x ↦ by
    simp only [Ψ, AlgEquiv.trans_apply, ← evenSpinActionProd_apply,
      ← P₁.evenCliffordEquivProdEnd_apply hline₁, AlgEquiv.symm_apply_apply, P₂.evenCliffordEquivProdEnd_apply hline₂]
  rcases prod_end_algEquiv_cases Ψ with ⟨eP, eM, h⟩ | ⟨eP, eM, h⟩
  · left; exact ⟨eP, eM, fun x ↦ by simpa [hΨx x] using h (spinPlusAction Q P₁ hline₁ x) (spinMinusAction Q P₁ hline₁ x)⟩
  · right; exact ⟨eP, eM, fun x ↦ by simpa [hΨx x] using h (spinPlusAction Q P₁ hline₁ x) (spinMinusAction Q P₁ hline₁ x)⟩

private lemma scalar_eq_one_of_unipotent_eigenvec {W : Type*} [AddCommGroup W] [Module K W]
    {T : Module.End K W} (hT : IsUnipotent T) {v : W} (hv : v ≠ 0) {c : K} (hTv : T v = c • v) : c = 1 := by
  obtain ⟨m, hm⟩ := hT
  have hpow : ∀ k, ((T - 1) ^ k) v = ((c - 1) ^ k) • v := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', Module.End.mul_apply, ih, map_smul, LinearMap.sub_apply, Module.End.one_apply,
        hTv, show c • v - v = (c - 1) • v by rw [sub_smul, one_smul], smul_smul, pow_succ]
  exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero ((smul_eq_zero.mp (by rw [← hpow m, hm]; rfl)).resolve_right hv))

private lemma spinRep_scalar_eq_one_of_isUnipotent [Invertible (2 : K)] [FiniteDimensional K V]
    {Q : QuadraticForm K V} (hV2 : 2 ≤ finrank K V)
    (P P₀ : SpinPolarizationData Q) (hline : P.line = ⊥) (hline₀ : P₀.line = ⊥)
    (u : spinGroup Q) (hW₀ : P₀.W.map (spinVectorAction Q u).toLinearMap ≤ P₀.W) (c : K)
    (hT₀ : (TauCeti.spinRep Q P₀ u : Module.End K (ExteriorAlgebra K P₀.W)) =
      c • (ExteriorAlgebra.map ((spinVectorAction Q u).toLinearMap.restrict fun x hx ↦ hW₀ ⟨x, hx, rfl⟩)).toLinearMap)
    (hgW₀_unip : IsUnipotent ((spinVectorAction Q u).toLinearMap.restrict fun x hx ↦ hW₀ ⟨x, hx, rfl⟩))
    (hPunip : IsUnipotent (TauCeti.spinRep Q P u : Module.End K (ExteriorAlgebra K P.W))) : c = 1 := by
  set gW₀ : Module.End K P₀.W := (spinVectorAction Q u).toLinearMap.restrict fun x hx ↦ hW₀ ⟨x, hx, rfl⟩
  have hplus_unip : IsUnipotent (spinPlusAction Q P hline (spinGroupToEven Q u)) := by
    obtain ⟨m, hm⟩ := hPunip; refine ⟨m, LinearMap.ext fun s ↦ Subtype.ext ?_⟩
    have hpow : ∀ (t : ℕ) (a : spinPlus Q P),
        (((spinPlusAction Q P hline (spinGroupToEven Q u) - 1) ^ t) a : ExteriorAlgebra K P.W) =
          ((((TauCeti.spinRep Q P u : Module.End K (ExteriorAlgebra K P.W)) - 1) ^ t) a) := fun t ↦ by
      induction t with
      | zero => intro _; rfl
      | succ t iht => intro a; rw [pow_succ', Module.End.mul_apply, pow_succ', Module.End.mul_apply, ← iht]
                      simp only [LinearMap.sub_apply, Module.End.one_apply, Submodule.coe_sub,
                        coe_spinPlusAction_apply, coe_spinGroupToEven_apply, TauCeti.spinRep_apply]
    rw [hpow, hm]; rfl
  rcases spinHalfSpin_equiv_of_polarizations_aux hV2 P P₀ hline hline₀ with ⟨eP, _, hPM⟩ | ⟨eP, _, hPM⟩
  · exact scalar_eq_one_of_unipotent_eigenvec (isUnipotent_conj eP (hPM (spinGroupToEven Q u)).1 hplus_unip)
      (v := ⟨1, by rw [mem_spinPlus]; exact SetLike.one_mem_graded _⟩)
      (fun h ↦ one_ne_zero (congrArg Subtype.val h : (1 : ExteriorAlgebra K P₀.W) = 0))
      (Subtype.ext <| by rw [coe_spinPlusAction_apply, coe_spinGroupToEven_apply, ← TauCeti.spinRep_apply, hT₀]; simp)
  · have hW₀_ne : P₀.W ≠ ⊥ := fun hb ↦ by
      have := P₀.finrank_eq_two_mul_finrank_W_add_finrank_line; rw [hb, hline₀, finrank_bot] at this; omega
    haveI : Nontrivial P₀.W := Submodule.nontrivial_iff_ne_bot.mpr hW₀_ne
    obtain ⟨w, hw0, hgw⟩ : ∃ w : P₀.W, w ≠ 0 ∧ gW₀ w = w := by
      classical
      let r0 := Nat.find hgW₀_unip; have hr0 : (gW₀ - 1) ^ r0 = 0 := Nat.find_spec hgW₀_unip
      have hr1 : 1 ≤ r0 := by
        by_contra h1; rw [show r0 = 0 by omega, pow_zero] at hr0
        obtain ⟨w, hw⟩ := exists_ne (0 : P₀.W); exact hw (by simpa using LinearMap.congr_fun hr0 w)
      have hrp : (gW₀ - 1) ^ (r0 - 1) ≠ 0 := Nat.find_min hgW₀_unip (by omega)
      obtain ⟨v, hv⟩ : ∃ v : P₀.W, ((gW₀ - 1) ^ (r0 - 1)) v ≠ 0 := by by_contra h; push Not at h; exact hrp (LinearMap.ext h)
      exact ⟨((gW₀ - 1) ^ (r0 - 1)) v, hv, sub_eq_zero.mp (by rw [← Module.End.mul_apply, ← pow_succ', Nat.sub_add_cancel hr1, hr0]; rfl)⟩
    exact scalar_eq_one_of_unipotent_eigenvec (isUnipotent_conj eP (hPM (spinGroupToEven Q u)).1 hplus_unip)
      (v := ⟨ExteriorAlgebra.ι K w, by rw [mem_spinMinus]; exact CliffordAlgebra.ι_mem_evenOdd_one _ w⟩)
      (fun h ↦ hw0 (CliffordAlgebra.ι_injective (0 : QuadraticForm K P₀.W) (by simpa using congrArg Subtype.val h)))
      (Subtype.ext <| by rw [coe_spinMinusAction_apply, coe_spinGroupToEven_apply, ← TauCeti.spinRep_apply, hT₀]; simp [ExteriorAlgebra.map_apply_ι, hgw])

/-! #### Explicit Siegel Transvections in `Spin(splitEvenForm K n)` via TauCeti -/

private noncomputable def siegelElem [Invertible (2 : K)] (n : ℕ) (i j : Fin n) (hij : i ≠ j) :
    spinGroup (TauCeti.splitEvenForm K n) :=
  CliffordAlgebra.spinTransvection (TauCeti.nondegenerate_splitEvenForm K n)
    ((TauCeti.splitEvenPolarization K n).isotropic_W'
      ((TauCeti.splitEvenPolarization K n).dualBasis (TauCeti.splitEvenBasis K n) j))
    (by rw [QuadraticMap.polar_comm, SpinPolarizationData.dualBasis_apply, SpinPolarizationData.polar_dualVector]; simp [hij])

private lemma siegelElem_props [Invertible (2 : K)] (n : ℕ) (i j : Fin n) (hij : i ≠ j) :
    let Q := TauCeti.splitEvenForm K n; let P := TauCeti.splitEvenPolarization K n
    let bW := TauCeti.splitEvenBasis K n; let u := siegelElem (K := K) n i j hij
    P.W.map (spinVectorAction Q u).toLinearMap ≤ P.W ∧
    P.W'.map (spinVectorAction Q u).toLinearMap ≤ P.W' ∧
    TauCeti.spinRep Q P u (1 : ExteriorAlgebra K P.W) = 1 ∧
    ∀ t : Fin n, spinVectorAction Q u (bW t : SplitEvenSpace K n) =
      (bW t : SplitEvenSpace K n) + if t = j then (bW i : SplitEvenSpace K n) else 0 := by
  dsimp only; set Q := TauCeti.splitEvenForm K n; set P := TauCeti.splitEvenPolarization K n
  let bW := TauCeti.splitEvenBasis K n; let bW' := P.dualBasis bW
  have hvec : ∀ v : SplitEvenSpace K n, spinVectorAction Q (siegelElem (K := K) n i j hij) v =
      v + QuadraticMap.polar Q (bW' j : SplitEvenSpace K n) v • (bW i : SplitEvenSpace K n) -
        QuadraticMap.polar Q (bW i : SplitEvenSpace K n) v • (bW' j : SplitEvenSpace K n) := fun v ↦ by
    have h := congrArg (fun (e : SplitEvenSpace K n ≃ₗ[K] SplitEvenSpace K n) ↦ e v)
      (CliffordAlgebra.coe_spinToSpecialOrthogonal_spinTransvection
        (TauCeti.nondegenerate_splitEvenForm K n) (P.isotropic_W' (bW' j))
        (by rw [QuadraticMap.polar_comm, P.dualBasis_apply, P.polar_dualVector]; simp [hij]))
    rw [CliffordAlgebra.coe_spinToSpecialOrthogonal_apply, QuadraticMap.transvection_apply,
      P.isotropic_W (bW i), zero_mul, zero_smul, sub_zero,
      QuadraticMap.polar_comm Q v (bW' j), QuadraticMap.polar_comm Q v (bW i)] at h; exact h
  refine ⟨?_, ?_, ?_, fun t ↦ ?_⟩
  · rintro _ ⟨v, hv, rfl⟩
    change spinVectorAction Q (siegelElem (K := K) n i j hij) v ∈ P.W
    rw [hvec v, P.polar_W_eq_zero (bW i) ⟨v, hv⟩, zero_smul, sub_zero]
    exact P.W.add_mem hv (P.W.smul_mem _ (bW i).2)
  · rintro _ ⟨v, hv, rfl⟩
    change spinVectorAction Q (siegelElem (K := K) n i j hij) v ∈ P.W'
    rw [hvec v, P.polar_W'_eq_zero (bW' j) ⟨v, hv⟩, zero_smul, add_zero]
    exact P.W'.sub_mem hv (P.W'.smul_mem _ (bW' j).2)
  · rw [TauCeti.spinRep_apply, siegelElem, CliffordAlgebra.coe_spinTransvection,
      map_add (spinAction Q P), map_one (spinAction Q P), map_mul (spinAction Q P),
      LinearMap.add_apply, Module.End.one_apply, Module.End.mul_apply,
      TauCeti.spinAction_ι_contract, CliffordAlgebra.contractLeft_one, map_zero, add_zero]
  · rw [hvec, P.polar_W_eq_zero (bW i) (bW t), zero_smul, sub_zero,
      QuadraticMap.polar_comm, P.dualBasis_apply, P.polar_dualVector]; split_ifs <;> simp

private noncomputable def partitionIdx {k : ℕ} (d : Fin k → ℕ) :
    (Σ i : Fin k, Fin (d i)) ≃ Fin (∑ i : Fin k, d i) :=
  Fintype.equivFinOfCardEq (by rw [Fintype.card_sigma]; simp)

private lemma partitionIdx_ne_adj {k : ℕ} (d : Fin k → ℕ) (i : Fin k) (r : ℕ)
    (h1 : r < d i) (h2 : r + 1 < d i) : partitionIdx d ⟨i, ⟨r, h1⟩⟩ ≠ partitionIdx d ⟨i, ⟨r + 1, h2⟩⟩ :=
  fun hEq ↦ by have := congrArg Fin.val (eq_of_heq (Sigma.mk.inj_iff.mp ((partitionIdx d).injective hEq)).2); omega

private noncomputable def blockSpinElem [Invertible (2 : K)] {k : ℕ} (d : Fin k → ℕ)
    (i : Fin k) : ∀ (r : ℕ), r < d i → spinGroup (TauCeti.splitEvenForm K (∑ j, d j))
  | 0, _ => 1
  | r + 1, hr => siegelElem (K := K) (∑ j, d j) (partitionIdx d ⟨i, ⟨r, by omega⟩⟩)
      (partitionIdx d ⟨i, ⟨r + 1, hr⟩⟩) (partitionIdx_ne_adj d i r (by omega) hr) * blockSpinElem d i r (by omega)

private noncomputable def prefixSpinElem [Invertible (2 : K)] {k : ℕ} (d : Fin k → ℕ)
    (hd : ∀ i, 0 < d i) : ∀ (r : ℕ), r ≤ k → spinGroup (TauCeti.splitEvenForm K (∑ j, d j))
  | 0, _ => 1
  | r + 1, hr => blockSpinElem d ⟨r, hr⟩ (d ⟨r, hr⟩ - 1) (by have := hd ⟨r, hr⟩; omega) *
      prefixSpinElem d hd r (by omega)

private lemma mul_spinProps [Invertible (2 : K)] {n : ℕ} {a b : spinGroup (TauCeti.splitEvenForm K n)}
    (ha : (TauCeti.splitEvenPolarization K n).W.map (spinVectorAction _ a).toLinearMap ≤ _ ∧
          (TauCeti.splitEvenPolarization K n).W'.map (spinVectorAction _ a).toLinearMap ≤ _ ∧
          TauCeti.spinRep (TauCeti.splitEvenForm K n) (TauCeti.splitEvenPolarization K n) a (1 : ExteriorAlgebra K _) = 1)
    (hb : (TauCeti.splitEvenPolarization K n).W.map (spinVectorAction _ b).toLinearMap ≤ _ ∧
          (TauCeti.splitEvenPolarization K n).W'.map (spinVectorAction _ b).toLinearMap ≤ _ ∧
          TauCeti.spinRep (TauCeti.splitEvenForm K n) (TauCeti.splitEvenPolarization K n) b (1 : ExteriorAlgebra K _) = 1) :
    (TauCeti.splitEvenPolarization K n).W.map (spinVectorAction _ (a * b)).toLinearMap ≤ _ ∧
    (TauCeti.splitEvenPolarization K n).W'.map (spinVectorAction _ (a * b)).toLinearMap ≤ _ ∧
    TauCeti.spinRep (TauCeti.splitEvenForm K n) (TauCeti.splitEvenPolarization K n) (a * b) (1 : ExteriorAlgebra K _) = 1 :=
  ⟨by rw [spinVectorAction_mul]; rintro _ ⟨v, hv, rfl⟩; exact ha.1 ⟨_, hb.1 ⟨v, hv, rfl⟩, rfl⟩,
   by rw [spinVectorAction_mul]; rintro _ ⟨v, hv, rfl⟩; exact ha.2.1 ⟨_, hb.2.1 ⟨v, hv, rfl⟩, rfl⟩,
   by rw [map_mul, Module.End.mul_apply, hb.2.2, ha.2.2]⟩

private lemma blockSpinElem_props [Invertible (2 : K)] {k : ℕ} (d : Fin k → ℕ)
    (i : Fin k) : ∀ (r : ℕ) (hr : r < d i),
    let Q := TauCeti.splitEvenForm K (∑ j, d j); let P := TauCeti.splitEvenPolarization K (∑ j, d j)
    let bW := TauCeti.splitEvenBasis K (∑ j, d j); let u := blockSpinElem (K := K) d i r hr
    (P.W.map (spinVectorAction Q u).toLinearMap ≤ P.W ∧
     P.W'.map (spinVectorAction Q u).toLinearMap ≤ P.W' ∧
     TauCeti.spinRep Q P u (1 : ExteriorAlgebra K P.W) = 1) ∧
    ∀ (i' : Fin k) (s : Fin (d i')),
      spinVectorAction Q u (bW (partitionIdx d ⟨i', s⟩) : SplitEvenSpace K (∑ j, d j)) =
        (bW (partitionIdx d ⟨i', s⟩) : SplitEvenSpace K (∑ j, d j)) +
        if h : i' = i ∧ 0 < s.1 ∧ s.1 ≤ r then
          (bW (partitionIdx d ⟨i', ⟨s.1 - 1, by omega⟩⟩) : SplitEvenSpace K (∑ j, d j)) else 0
  | 0, _ => ⟨⟨by simp, by simp, by simp⟩, fun _ s ↦ by have : ¬ (0 < s.1 ∧ s.1 ≤ 0) := by omega; simp [this]⟩
  | r + 1, hr => by
    have ⟨hinv, hact⟩ := blockSpinElem_props d i r (by omega)
    have hsp := siegelElem_props (K := K) (∑ j, d j) (partitionIdx d ⟨i, ⟨r, by omega⟩⟩)
      (partitionIdx d ⟨i, ⟨r + 1, hr⟩⟩) (partitionIdx_ne_adj d i r (by omega) hr)
    refine ⟨mul_spinProps ⟨hsp.1, hsp.2.1, hsp.2.2.1⟩ hinv, fun i' s ↦ ?_⟩
    rw [blockSpinElem, spinVectorAction_mul, LinearEquiv.mul_apply, hact i' s]
    by_cases hc : i' = i ∧ 0 < s.1 ∧ s.1 ≤ r
    · rw [dite_eq_left_of_eq_true (eq_true hc), map_add, hsp.2.2.2, hsp.2.2.2]
      have hne : ∀ (a : Fin (d i')), a.1 ≤ r →
          partitionIdx d ⟨i', a⟩ ≠ partitionIdx d ⟨i, ⟨r + 1, hr⟩⟩ := fun a ha hEq ↦ by
        rcases hc with ⟨rfl, _, _⟩
        have := congrArg Fin.val (eq_of_heq (Sigma.mk.inj_iff.mp ((partitionIdx d).injective hEq)).2); omega
      simp only [hne s hc.2.2, hne ⟨s.1 - 1, by omega⟩ (by omega), ↓reduceIte, add_zero]
      rw [dite_eq_left_of_eq_true (eq_true (show i' = i ∧ 0 < s.1 ∧ s.1 ≤ r + 1 by omega))]
    · rw [dite_eq_right_of_eq_false (eq_false hc), add_zero, hsp.2.2.2]
      by_cases hEq : partitionIdx d ⟨i', s⟩ = partitionIdx d ⟨i, ⟨r + 1, hr⟩⟩
      · have hsig := (partitionIdx d).injective hEq
        have hii : i' = i := congrArg Sigma.fst hsig; subst hii
        have hsval : s.1 = r + 1 := congrArg Fin.val (eq_of_heq (Sigma.mk.inj_iff.mp hsig).2)
        rw [if_pos hEq, dite_eq_left_of_eq_true (eq_true ⟨rfl, by omega, by omega⟩),
          congrArg (partitionIdx d) (Sigma.ext rfl (heq_of_eq (Fin.ext (by dsimp; omega))))]
      · have hc' : ¬ (i' = i ∧ 0 < s.1 ∧ s.1 ≤ r + 1) := fun ⟨hii, hp, hl⟩ ↦ by
          subst hii; by_cases hl' : s.1 ≤ r
          · exact hc ⟨rfl, hp, hl'⟩
          · exact hEq (congrArg (partitionIdx d) (Sigma.ext rfl (heq_of_eq (Fin.ext (by dsimp; omega)))))
        rw [if_neg hEq, dite_eq_right_of_eq_false (eq_false hc')]

private lemma prefixSpinElem_props [Invertible (2 : K)] {k : ℕ} (d : Fin k → ℕ) (hd : ∀ i, 0 < d i) :
    ∀ (r : ℕ) (hr : r ≤ k),
    let Q := TauCeti.splitEvenForm K (∑ j, d j); let P := TauCeti.splitEvenPolarization K (∑ j, d j)
    let bW := TauCeti.splitEvenBasis K (∑ j, d j); let u := prefixSpinElem (K := K) d hd r hr
    (P.W.map (spinVectorAction Q u).toLinearMap ≤ P.W ∧
     P.W'.map (spinVectorAction Q u).toLinearMap ≤ P.W' ∧
     TauCeti.spinRep Q P u (1 : ExteriorAlgebra K P.W) = 1) ∧
    ∀ (i' : Fin k) (s : Fin (d i')),
      spinVectorAction Q u (bW (partitionIdx d ⟨i', s⟩) : SplitEvenSpace K (∑ j, d j)) =
        (bW (partitionIdx d ⟨i', s⟩) : SplitEvenSpace K (∑ j, d j)) +
        if h : i'.1 < r ∧ 0 < s.1 then
          (bW (partitionIdx d ⟨i', ⟨s.1 - 1, by omega⟩⟩) : SplitEvenSpace K (∑ j, d j)) else 0
  | 0, _ => ⟨⟨by simp, by simp, by simp⟩, fun _ _ ↦ by simp⟩
  | r + 1, hr => by
    have ⟨hinv, hact⟩ := prefixSpinElem_props d hd r (by omega)
    have ⟨hbinv, hbact⟩ := blockSpinElem_props (K := K) d ⟨r, hr⟩ (d ⟨r, hr⟩ - 1) (by have := hd ⟨r, hr⟩; omega)
    refine ⟨mul_spinProps hbinv hinv, fun i' s ↦ ?_⟩
    rw [prefixSpinElem, spinVectorAction_mul, LinearEquiv.mul_apply, hact i' s]
    by_cases hc : i'.1 < r ∧ 0 < s.1
    · have hne : i' ≠ ⟨r, hr⟩ := fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega
      rw [dite_eq_left_of_eq_true (eq_true hc), dite_eq_left_of_eq_true (eq_true ⟨by omega, hc.2⟩),
        map_add, hbact, hbact, dite_eq_right_of_eq_false (eq_false fun h ↦ hne h.1),
        dite_eq_right_of_eq_false (eq_false fun h ↦ hne h.1), add_zero, add_zero]
    · rw [dite_eq_right_of_eq_false (eq_false hc), add_zero, hbact]
      by_cases hi : i' = ⟨r, hr⟩ ∧ 0 < s.1
      · rcases hi with ⟨rfl, hp⟩
        rw [dite_eq_left_of_eq_true (eq_true ⟨rfl, hp, by omega⟩),
          dite_eq_left_of_eq_true (eq_true ⟨Nat.lt_succ_self r, hp⟩)]
      · have h1 : ¬ (i' = ⟨r, hr⟩ ∧ 0 < s.1 ∧ s.1 ≤ d ⟨r, hr⟩ - 1) := fun h ↦ hi ⟨h.1, h.2.1⟩
        have h2 : ¬ (i'.1 < r + 1 ∧ 0 < s.1) := fun ⟨hl, hp⟩ ↦ by
          by_cases hlt : i'.1 < r
          · exact hc ⟨hlt, hp⟩
          · exact hi ⟨Fin.ext (by dsimp; omega), hp⟩
        rw [dite_eq_right_of_eq_false (eq_false h1), dite_eq_right_of_eq_false (eq_false h2)]

end PrivateHelpers

public section

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-! ### 1. Adapted-Polarization Spin Action & Polarization Independence -/

/-- **Proposition 2.2 (Action on a `u`-Adapted Polarization)**:
on any `u`-adapted polarization `P` (`P.line = ⊥`), `TauCeti.spinRep Q P u = c • ExteriorAlgebra.map gW`
with `c ^ 2 * det gW = 1`, and for unipotent `gW`, `c = ±1` and `IsUnipotent (spinRep Q P u) ↔ c = 1`. -/
theorem spinRep_eq_smul_exteriorAlgebra_map [Invertible (2 : K)] [FiniteDimensional K V]
    {Q : QuadraticForm K V} (P : SpinPolarizationData Q) (hline : P.line = ⊥) (u : spinGroup Q)
    (hW : P.W.map (spinVectorAction Q u).toLinearMap ≤ P.W)
    (hW' : P.W'.map (spinVectorAction Q u).toLinearMap ≤ P.W') :
    let gW : Module.End K P.W := (spinVectorAction Q u).toLinearMap.restrict fun x hx ↦ hW ⟨x, hx, rfl⟩
    ∃ c : K,
      (TauCeti.spinRep Q P u : Module.End K (ExteriorAlgebra K P.W)) =
        c • (ExteriorAlgebra.map gW).toLinearMap ∧
      c ^ 2 * LinearMap.det gW = 1 ∧
      (IsUnipotent gW → (c = 1 ∨ c = -1) ∧
        (IsUnipotent (TauCeti.spinRep Q P u : Module.End K (ExteriorAlgebra K P.W)) ↔ c = 1)) := by
  dsimp only; set g := spinVectorAction Q u
  set gW : Module.End K P.W := g.toLinearMap.restrict fun x hx ↦ hW ⟨x, hx, rfl⟩
  have hgW_inj : Function.Injective gW := fun _ _ hxy ↦ Subtype.ext (g.injective (congrArg Subtype.val hxy))
  let gWEquiv := LinearEquiv.ofBijective gW
    ⟨hgW_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hgW_inj⟩
  let Φ : ExteriorAlgebra K P.W ≃ₐ[K] ExteriorAlgebra K P.W :=
    AlgEquiv.ofAlgHom (ExteriorAlgebra.map gWEquiv.toLinearMap) (ExteriorAlgebra.map gWEquiv.symm.toLinearMap)
      (by rw [ExteriorAlgebra.map_comp_map]; simp) (by rw [ExteriorAlgebra.map_comp_map]; simp)
  have hΦ_cliff : ∀ (v : V) (s : ExteriorAlgebra K P.W), Φ (P.cliffordOperator v s) = P.cliffordOperator (g v) (Φ s) := fun v s ↦ by
    obtain ⟨⟨⟨x, y⟩, z⟩, rfl⟩ := P.decompositionEquiv.surjective v
    simp only [P.decompositionEquiv_apply, (Submodule.mem_bot K).mp (hline ▸ z.2), add_zero, map_add, LinearMap.add_apply]
    congr 1
    · change Φ (P.cliffordOperator (x : V) s) = P.cliffordOperator ((gW x : P.W) : V) (Φ s)
      rw [P.cliffordOperator_coe_W, P.cliffordOperator_coe_W, P.wedge_apply, P.wedge_apply, map_mul]
      change ExteriorAlgebra.map gW (ExteriorAlgebra.ι K x) * Φ s = _; rw [ExteriorAlgebra.map_apply_ι]
    · let gy : P.W' := ⟨g y, hW' ⟨y, y.2, rfl⟩⟩
      change Φ (P.cliffordOperator (y : V) s) = P.cliffordOperator (gy : V) (Φ s)
      rw [P.cliffordOperator_coe_W', P.cliffordOperator_coe_W', P.contract_apply, P.contract_apply]
      have hpair : P.pairingEquiv y = (P.pairingEquiv gy).comp gW := by
        ext a; simp only [LinearMap.comp_apply, P.pairingEquiv_apply]
        exact (show QuadraticMap.polar Q (g a) (g y) = QuadraticMap.polar Q a y by
          simp only [g, QuadraticMap.polar, ← map_add, spinVectorAction_map_app]).symm
      rw [hpair]; exact JordanCore.exteriorMap_contractLeft gW (P.pairingEquiv gy) s
  set T : Module.End K (ExteriorAlgebra K P.W) := TauCeti.spinRep Q P u
  have hT_cliff : ∀ (v : V) (s : ExteriorAlgebra K P.W), T (P.cliffordOperator v s) = P.cliffordOperator (g v) (T s) := fun v s ↦ by
    have h1 : CliffordAlgebra.ι Q (g v) * (u : CliffordAlgebra Q) = (u : CliffordAlgebra Q) * CliffordAlgebra.ι Q v := by
      rw [CliffordAlgebra.ι_spinVectorAction_apply, mul_assoc, spinGroup.star_mul_self_of_mem u.2, mul_one]
    simpa [T, Module.End.mul_apply] using (congrArg (fun a ↦ spinAction Q P a s) h1).symm
  let Z : Module.End K (ExteriorAlgebra K P.W) := Φ.symm.toLinearMap.comp T
  have hZ_comm : ∀ v : V, Z * P.cliffordOperator v = P.cliffordOperator v * Z := fun v ↦
    LinearMap.ext fun s ↦ Φ.injective <| by
      simp only [Z, Module.End.mul_apply, LinearMap.comp_apply, AlgEquiv.toLinearMap_apply]
      rw [AlgEquiv.apply_symm_apply, hT_cliff, hΦ_cliff, AlgEquiv.apply_symm_apply]
  have hZ_cent : Z ∈ Subalgebra.center K (Module.End K (ExteriorAlgebra K P.W)) :=
    Subalgebra.mem_center_iff.mpr fun A ↦ by
      obtain ⟨a, rfl⟩ := TauCeti.spinAction_surjective P A
      induction a using CliffordAlgebra.left_induction with
      | algebraMap _ => rw [AlgHom.commutes, Algebra.commutes]
      | add _ _ ihx ihy => rw [map_add, mul_add, add_mul, ihx, ihy]
      | ι_mul _ v ih => rw [map_mul, spinAction_ι, mul_assoc, ih, ← mul_assoc, (hZ_comm v).symm, mul_assoc]
  rw [Algebra.IsCentral.center_eq_bot] at hZ_cent; obtain ⟨c, hc⟩ := Algebra.mem_bot.mp hZ_cent
  have hT_eq : T = c • (ExteriorAlgebra.map gW).toLinearMap := LinearMap.ext fun s ↦ by
    have h2 := congrArg Φ (LinearMap.congr_fun hc s)
    simp only [Z, LinearMap.comp_apply, AlgEquiv.toLinearMap_apply, Module.algebraMap_end_apply,
      AlgEquiv.apply_symm_apply, map_smul] at h2; exact h2.symm
  have htop_sq : c ^ 2 * LinearMap.det gW = 1 := by
    let b := Module.finBasis K P.W; let top := b.ExteriorAlgebra.coord Finset.univ
    let ω : ExteriorAlgebra K P.W := b.ExteriorAlgebra Finset.univ
    have hrev_u : CliffordAlgebra.reverse (u : CliffordAlgebra Q) * (u : CliffordAlgebra Q) = 1 := by
      have h := spinGroup.star_mul_self_of_mem u.2; rwa [CliffordAlgebra.star_def, spinGroup.involute_eq u.2] at h
    have hpres : top (CliffordAlgebra.reverse (T 1) * T ω) = top ω := by
      have h1 := chevalley_form_spinAction P hline (u : CliffordAlgebra Q) 1 (T ω); dsimp only at h1
      have hTu : ∀ x, spinAction Q P (u : CliffordAlgebra Q) x = T x :=
        fun x ↦ (LinearMap.congr_fun (TauCeti.spinRep_apply Q P u) x).symm
      rw [hTu 1, ← hTu ω, show spinAction Q P (CliffordAlgebra.reverse (u : CliffordAlgebra Q))
        (spinAction Q P (u : CliffordAlgebra Q) ω) = ω by
        rw [← Module.End.mul_apply, ← map_mul, hrev_u, map_one, Module.End.one_apply],
        CliffordAlgebra.reverse.map_one, one_mul, hTu ω] at h1; exact h1
    have hTω : T ω = (c * LinearMap.det gW) • ω := by
      rw [hT_eq, LinearMap.smul_apply, AlgHom.toLinearMap_apply]
      have hm : ExteriorAlgebra.map gW ω = LinearMap.det gW • ω := by
        rw [ExteriorAlgebra.basis_eq_coe_basis b ⟨Finset.univ, by simp⟩, ← exteriorPower.coe_map gW _,
          LinearMap.map_exteriorPower_finrank_eq_det_smul gW]; rfl
      rw [hm, smul_smul]
    rw [show T 1 = c • (1 : ExteriorAlgebra K P.W) by rw [hT_eq]; simp, hTω, map_smul,
      CliffordAlgebra.reverse.map_one, smul_mul_assoc, mul_smul_comm, one_mul, map_smul, map_smul,
      show top ω = 1 by simp [top, ω, Module.Basis.coord_apply], smul_eq_mul, smul_eq_mul, mul_one] at hpres
    linear_combination hpres
  refine ⟨c, hT_eq, htop_sq, fun hunip ↦ ?_⟩
  rw [det_eq_one_of_isUnipotent hunip, mul_one] at htop_sq
  exact ⟨sq_eq_one_iff.mp htop_sq,
    ⟨fun hTunip ↦ scalar_eq_one_of_unipotent_eigenvec hTunip one_ne_zero (by rw [hT_eq]; simp),
     fun hc1 ↦ by rw [hT_eq, hc1, one_smul]; exact isUnipotent_exteriorAlgebra_map hunip⟩⟩

/-- **Polarization Independence of Half-Spin Representations**. -/
theorem spinHalfSpin_equiv_of_polarizations [Invertible (2 : K)] [FiniteDimensional K V]
    {Q : QuadraticForm K V} (hV2 : 2 ≤ finrank K V)
    (P₁ P₂ : SpinPolarizationData Q) (hline₁ : P₁.line = ⊥) (hline₂ : P₂.line = ⊥) :
    (∃ (eP : spinPlus Q P₁ ≃ₗ[K] spinPlus Q P₂) (eM : spinMinus Q P₁ ≃ₗ[K] spinMinus Q P₂),
      ∀ x : CliffordAlgebra.even Q,
        (∀ s, eP (spinPlusAction Q P₁ hline₁ x s) = spinPlusAction Q P₂ hline₂ x (eP s)) ∧
        (∀ s, eM (spinMinusAction Q P₁ hline₁ x s) = spinMinusAction Q P₂ hline₂ x (eM s))) ∨
    (∃ (eP : spinPlus Q P₁ ≃ₗ[K] spinMinus Q P₂) (eM : spinMinus Q P₁ ≃ₗ[K] spinPlus Q P₂),
      ∀ x : CliffordAlgebra.even Q,
        (∀ s, eP (spinPlusAction Q P₁ hline₁ x s) = spinMinusAction Q P₂ hline₂ x (eP s)) ∧
        (∀ s, eM (spinMinusAction Q P₁ hline₁ x s) = spinPlusAction Q P₂ hline₂ x (eM s))) :=
  spinHalfSpin_equiv_of_polarizations_aux hV2 P₁ P₂ hline₁ hline₂

/-! ### 2. Full Half-Spin Model and General Separation Transfer Theorems -/

/-- **Proposition 2.2 (Full Lagrangian Model for Arbitrary Polarizations)**:
for ANY polarization `P` (`P.line = ⊥`, `2 ≤ finrank K V`) and ANY `u : spinGroup Q` with
unipotent very-even vector action, `{spinPlusAction u, spinMinusAction u}` is conjugate to
`{c • extEven (⨁ J_{d_i}), c • extOdd (⨁ J_{d_i})}` with `c = ±1` (`c = 1` when unipotent). -/
theorem solve_prop22_spinGroup_halfSpin_model [Invertible (2 : K)] [FiniteDimensional K V]
    {Q : QuadraticForm K V} (hV2 : 2 ≤ finrank K V) (P : SpinPolarizationData Q) (hline : P.line = ⊥)
    (u : spinGroup Q) (hu_unip : IsUnipotent (spinVectorAction Q u).toLinearMap)
    (hu_even : ∀ m, Odd m → blockCount (spinVectorAction Q u).toLinearMap m = 0) :
    ∃ (k : ℕ) (d : Fin k → ℕ) (c : K),
      (∀ i, Even (d i) ∧ 0 < d i) ∧ 2 * (∑ i : Fin k, d i) = finrank K V ∧
      (∀ m, blockCount (spinVectorAction Q u).toLinearMap m = 2 * ∑ i : Fin k, if m = d i then 1 else 0) ∧
      (c = 1 ∨ c = -1) ∧
      (IsUnipotent (TauCeti.spinRep Q P u : Module.End K (ExteriorAlgebra K P.W)) → c = 1) ∧
      let f : Module.End K (∀ i : Fin k, Fin (d i) → K) := LinearMap.piMap fun i ↦ jordanBlock K (d i)
      ((∃ (eP : spinPlus Q P ≃ₗ[K] ExtEven K (∀ i : Fin k, Fin (d i) → K))
          (eM : spinMinus Q P ≃ₗ[K] ExtOdd K (∀ i : Fin k, Fin (d i) → K)),
          (∀ s, eP (spinPlusAction Q P hline (spinGroupToEven Q u) s) = c • extEven f (eP s)) ∧
          (∀ s, eM (spinMinusAction Q P hline (spinGroupToEven Q u) s) = c • extOdd f (eM s))) ∨
       (∃ (eP : spinPlus Q P ≃ₗ[K] ExtOdd K (∀ i : Fin k, Fin (d i) → K))
          (eM : spinMinus Q P ≃ₗ[K] ExtEven K (∀ i : Fin k, Fin (d i) → K)),
          (∀ s, eP (spinPlusAction Q P hline (spinGroupToEven Q u) s) = c • extOdd f (eP s)) ∧
          (∀ s, eM (spinMinusAction Q P hline (spinGroupToEven Q u) s) = c • extEven f (eM s)))) := by
  obtain ⟨P₀, hW₀, hW₀', k, d, hline₀, hd_ev, hfinV, hbc, eL, heL⟩ :=
    solve_prop21_lagrangian_normalForm Q (P.nondegenerate_of_line_eq_bot hline)
      (spinVectorAction Q u) (spinVectorAction_map_app Q u) hu_unip hu_even
  obtain ⟨c, hT₀, _, hc_unip⟩ := spinRep_eq_smul_exteriorAlgebra_map P₀ hline₀ u hW₀ hW₀'
  set gW₀ : Module.End K P₀.W := (spinVectorAction Q u).toLinearMap.restrict fun x hx ↦ hW₀ ⟨x, hx, rfl⟩
  set f : Module.End K (∀ i : Fin k, Fin (d i) → K) := LinearMap.piMap fun i ↦ jordanBlock K (d i)
  have hgW₀_unip : IsUnipotent gW₀ :=
    isUnipotent_conj eL.symm (fun _ ↦ eL.injective (by rw [eL.apply_symm_apply, heL, eL.apply_symm_apply]))
      (isUnipotent_piMap fun i ↦ isUnipotent_jordanBlock K (d i))
  let eP₀ := (LinearEquiv.ofEq _ _ (spinPlus_def P₀)).trans ((evenOddZeroEquivExtEven K P₀.W).trans (extEvenCongr eL))
  let eM₀ := (LinearEquiv.ofEq _ _ (spinMinus_def P₀)).trans ((evenOddZeroEquivExtOdd K P₀.W).trans (extOddCongr eL))
  have heP₀ : ∀ s : spinPlus Q P₀, eP₀ (spinPlusAction Q P₀ hline₀ (spinGroupToEven Q u) s) = c • extEven f (eP₀ s) := fun s ↦ by
    let s' := LinearEquiv.ofEq _ _ (spinPlus_def P₀) s
    have hs : LinearEquiv.ofEq _ _ (spinPlus_def P₀) (spinPlusAction Q P₀ hline₀ (spinGroupToEven Q u) s) =
        c • ⟨ExteriorAlgebra.map gW₀ s', exteriorAlgebra_map_mem_evenOdd gW₀ s'.2⟩ := Subtype.ext <| by
      rw [LinearEquiv.coe_ofEq_apply, coe_spinPlusAction_apply, coe_spinGroupToEven_apply,
        ← TauCeti.spinRep_apply]; exact LinearMap.congr_fun hT₀ s
    simp only [eP₀, LinearEquiv.trans_apply, hs, map_smul, evenOddZeroEquivExtEven_map, extEvenCongr_map eL heL]; rfl
  have heM₀ : ∀ s : spinMinus Q P₀, eM₀ (spinMinusAction Q P₀ hline₀ (spinGroupToEven Q u) s) = c • extOdd f (eM₀ s) := fun s ↦ by
    let s' := LinearEquiv.ofEq _ _ (spinMinus_def P₀) s
    have hs : LinearEquiv.ofEq _ _ (spinMinus_def P₀) (spinMinusAction Q P₀ hline₀ (spinGroupToEven Q u) s) =
        c • ⟨ExteriorAlgebra.map gW₀ s', exteriorAlgebra_map_mem_evenOdd gW₀ s'.2⟩ := Subtype.ext <| by
      rw [LinearEquiv.coe_ofEq_apply, coe_spinMinusAction_apply, coe_spinGroupToEven_apply,
        ← TauCeti.spinRep_apply]; exact LinearMap.congr_fun hT₀ s
    simp only [eM₀, LinearEquiv.trans_apply, hs, map_smul, evenOddZeroEquivExtOdd_map, extOddCongr_map eL heL]; rfl
  refine ⟨k, d, c, hd_ev, hfinV, hbc, (hc_unip hgW₀_unip).1,
    spinRep_scalar_eq_one_of_isUnipotent hV2 P P₀ hline hline₀ u hW₀ c hT₀ hgW₀_unip, ?_⟩
  rcases spinHalfSpin_equiv_of_polarizations hV2 P P₀ hline hline₀ with ⟨eP, eM, hPM⟩ | ⟨eP, eM, hPM⟩
  · left; exact ⟨eP.trans eP₀, eM.trans eM₀,
      fun s ↦ by simp only [LinearEquiv.trans_apply, (hPM (spinGroupToEven Q u)).1 s, heP₀]; rfl,
      fun s ↦ by simp only [LinearEquiv.trans_apply, (hPM (spinGroupToEven Q u)).2 s, heM₀]; rfl⟩
  · right; exact ⟨eP.trans eM₀, eM.trans eP₀,
      fun s ↦ by simp only [LinearEquiv.trans_apply, (hPM (spinGroupToEven Q u)).1 s, heM₀]; rfl,
      fun s ↦ by simp only [LinearEquiv.trans_apply, (hPM (spinGroupToEven Q u)).2 s, heP₀]; rfl⟩

/-- **Unipotent Half-Spin Jordan Block Matching**: matches `{blockCount spinPlusAction, blockCount spinMinusAction}`
with `{blockCount (extEven (⨁ J_{d_i})), blockCount (extOdd (⨁ J_{d_i}))}`. -/
theorem spinGroup_halfSpin_blockCount_of_unipotent [Invertible (2 : K)] [FiniteDimensional K V]
    {Q : QuadraticForm K V} (hV2 : 2 ≤ finrank K V) (P : SpinPolarizationData Q) (hline : P.line = ⊥)
    (u : spinGroup Q) (hu_unip : IsUnipotent (spinVectorAction Q u).toLinearMap)
    (hu_even : ∀ m, Odd m → blockCount (spinVectorAction Q u).toLinearMap m = 0)
    (hspin_unip : IsUnipotent (TauCeti.spinRep Q P u : Module.End K (ExteriorAlgebra K P.W))) :
    ∃ (k : ℕ) (d : Fin k → ℕ),
      (∀ i, Even (d i) ∧ 0 < d i) ∧ 2 * (∑ i : Fin k, d i) = finrank K V ∧
      (∀ m, blockCount (spinVectorAction Q u).toLinearMap m = 2 * ∑ i : Fin k, if m = d i then 1 else 0) ∧
      let f : Module.End K (∀ i : Fin k, Fin (d i) → K) := LinearMap.piMap fun i ↦ jordanBlock K (d i)
      ((∀ m, blockCount (spinPlusAction Q P hline (spinGroupToEven Q u)) m = blockCount (extEven f) m ∧
             blockCount (spinMinusAction Q P hline (spinGroupToEven Q u)) m = blockCount (extOdd f) m) ∨
       (∀ m, blockCount (spinPlusAction Q P hline (spinGroupToEven Q u)) m = blockCount (extOdd f) m ∧
             blockCount (spinMinusAction Q P hline (spinGroupToEven Q u)) m = blockCount (extEven f) m)) := by
  obtain ⟨k, d, c, hd_ev, hfinV, hbc, _, hc1, hmodel⟩ :=
    solve_prop22_spinGroup_halfSpin_model hV2 P hline u hu_unip hu_even
  have hc : c = 1 := hc1 hspin_unip; subst hc; refine ⟨k, d, hd_ev, hfinV, hbc, ?_⟩
  rcases hmodel with ⟨eP, eM, heP, heM⟩ | ⟨eP, eM, heP, heM⟩
  · left; exact fun m ↦ ⟨blockCount_conj _ _ eP (fun s ↦ by simpa using heP s) m,
      blockCount_conj _ _ eM (fun s ↦ by simpa using heM s) m⟩
  · right; exact fun m ↦ ⟨blockCount_conj _ _ eP (fun s ↦ by simpa using heP s) m,
      blockCount_conj _ _ eM (fun s ↦ by simpa using heM s) m⟩

/-- **General Half-Spin Separation Transfer**: any separation `ExtEven (⨁ J_{d_i}) ≇ ExtOdd (⨁ J_{d_i})`
on matching positive even partitions transfers directly to `spinPlus Q P ≇ spinMinus Q P`. -/
theorem spinGroup_sep_of_ext_sep [Invertible (2 : K)] [FiniteDimensional K V]
    {Q : QuadraticForm K V} (hV2 : 2 ≤ finrank K V) (P : SpinPolarizationData Q) (hline : P.line = ⊥)
    (u : spinGroup Q) (hu_unip : IsUnipotent (spinVectorAction Q u).toLinearMap)
    (hu_even : ∀ m, Odd m → blockCount (spinVectorAction Q u).toLinearMap m = 0)
    (hsep : ∀ (k : ℕ) (d : Fin k → ℕ), (∀ i, Even (d i) ∧ 0 < d i) → 2 * (∑ i : Fin k, d i) = finrank K V →
      (∀ m, blockCount (spinVectorAction Q u).toLinearMap m = 2 * ∑ i : Fin k, if m = d i then 1 else 0) →
      let f : Module.End K (∀ i : Fin k, Fin (d i) → K) := LinearMap.piMap fun i ↦ jordanBlock K (d i)
      ¬ ∃ e : ExtEven K (∀ i : Fin k, Fin (d i) → K) ≃ₗ[K] ExtOdd K (∀ i : Fin k, Fin (d i) → K),
        ∀ x, e (extEven f x) = extOdd f (e x)) :
    ¬ ∃ e : spinPlus Q P ≃ₗ[K] spinMinus Q P,
      ∀ s, e (spinPlusAction Q P hline (spinGroupToEven Q u) s) =
        spinMinusAction Q P hline (spinGroupToEven Q u) (e s) := by
  obtain ⟨k, d, c, hd_ev, hfinV, hbc, hc_pm, _, hmodel⟩ :=
    solve_prop22_spinGroup_halfSpin_model hV2 P hline u hu_unip hu_even
  have hc_ne : c ≠ 0 := by rcases hc_pm with rfl | rfl <;> simp
  set f : Module.End K (∀ i : Fin k, Fin (d i) → K) := LinearMap.piMap fun i ↦ jordanBlock K (d i)
  have hnot : ¬ ∃ e : ExtEven K (∀ i : Fin k, Fin (d i) → K) ≃ₗ[K] ExtOdd K (∀ i : Fin k, Fin (d i) → K),
      ∀ x, e ((c • extEven f) x) = (c • extOdd f) (e x) := fun ⟨e, he⟩ ↦ hsep k d hd_ev hfinV hbc
    ⟨e, fun x ↦ smul_right_injective _ hc_ne (by simpa [LinearMap.smul_apply, map_smul] using he x)⟩
  rintro ⟨e, he⟩
  rcases hmodel with ⟨eP, eM, heP, heM⟩ | ⟨eP, eM, heP, heM⟩
  · exact hnot ⟨eP.symm.trans (e.trans eM), fun x ↦ by
      have h1 : spinPlusAction Q P hline (spinGroupToEven Q u) (eP.symm x) = eP.symm ((c • extEven f) x) :=
        eP.injective (by rw [heP, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]; rfl)
      simp only [LinearEquiv.trans_apply]; rw [← h1, he, heM]; rfl⟩
  · exact hnot ⟨eM.symm.trans (e.symm.trans eP), fun x ↦ by
      have h1 : spinMinusAction Q P hline (spinGroupToEven Q u) (eM.symm x) = eM.symm ((c • extEven f) x) :=
        eM.injective (by rw [heM, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]; rfl)
      have he' : ∀ t, e.symm (spinMinusAction Q P hline (spinGroupToEven Q u) t) =
          spinPlusAction Q P hline (spinGroupToEven Q u) (e.symm t) := fun t ↦
        e.injective (by rw [LinearEquiv.apply_symm_apply, he, LinearEquiv.apply_symm_apply])
      simp only [LinearEquiv.trans_apply]; rw [← h1, he', heP]; rfl⟩

/-- **Half-Spin Separation from Exterior Parity (`HasParity`)**. -/
theorem spinGroup_sep_of_hasParity_extMap (p : ℕ) [Fact p.Prime] [Invertible (2 : K)]
    [FiniteDimensional K V] {Q : QuadraticForm K V} (hV2 : 2 ≤ finrank K V)
    (P : SpinPolarizationData Q) (hline : P.line = ⊥) (u : spinGroup Q)
    (hu_unip : IsUnipotent (spinVectorAction Q u).toLinearMap)
    (hu_even : ∀ m, Odd m → blockCount (spinVectorAction Q u).toLinearMap m = 0)
    (hpar : ∀ (k : ℕ) (d : Fin k → ℕ), (∀ i, Even (d i) ∧ 0 < d i) → 2 * (∑ i : Fin k, d i) = finrank K V →
      (∀ m, blockCount (spinVectorAction Q u).toLinearMap m = 2 * ∑ i : Fin k, if m = d i then 1 else 0) →
      ∀ r, HasParity p (extMap r (LinearMap.piMap fun i ↦ jordanBlock K (d i))) ((r + 1 : ℕ) : ZMod 2)) :
    ¬ ∃ e : spinPlus Q P ≃ₗ[K] spinMinus Q P,
      ∀ s, e (spinPlusAction Q P hline (spinGroupToEven Q u) s) =
        spinMinusAction Q P hline (spinGroupToEven Q u) (e s) :=
  spinGroup_sep_of_ext_sep hV2 P hline u hu_unip hu_even fun k d hd hfin hbc ⟨e, he⟩ ↦
    (half_spin_sep_of_hasParity_extMap p _ (hpar k d hd hfin hbc)).2.2 fun c _ ↦ blockCount_conj _ _ e he c

/-- **Half-Spin Separation from Superdimension (`sdim`)**. -/
theorem spinGroup_sep_of_sdim_ne (p : ℕ) [Invertible (2 : K)] [FiniteDimensional K V]
    {Q : QuadraticForm K V} (hV2 : 2 ≤ finrank K V) (P : SpinPolarizationData Q) (hline : P.line = ⊥)
    (u : spinGroup Q) (hu_unip : IsUnipotent (spinVectorAction Q u).toLinearMap)
    (hu_even : ∀ m, Odd m → blockCount (spinVectorAction Q u).toLinearMap m = 0)
    (hsdim : ∀ (k : ℕ) (d : Fin k → ℕ), (∀ i, Even (d i) ∧ 0 < d i) → 2 * (∑ i : Fin k, d i) = finrank K V →
      (∀ m, blockCount (spinVectorAction Q u).toLinearMap m = 2 * ∑ i : Fin k, if m = d i then 1 else 0) →
      sdim p (extEven (LinearMap.piMap fun i ↦ jordanBlock K (d i))) ≠
        sdim p (extOdd (LinearMap.piMap fun i ↦ jordanBlock K (d i)))) :
    ¬ ∃ e : spinPlus Q P ≃ₗ[K] spinMinus Q P,
      ∀ s, e (spinPlusAction Q P hline (spinGroupToEven Q u) s) =
        spinMinusAction Q P hline (spinGroupToEven Q u) (e s) :=
  spinGroup_sep_of_ext_sep hV2 P hline u hu_unip hu_even fun k d hd hfin hbc ↦
    half_spin_sep_of_sdim_ne p (hsdim k d hd hfin hbc)

/-- **Half-Spin Separation from `n1 (extOdd f) = 0`**. -/
theorem spinGroup_sep_of_n1_extOdd_zero [Invertible (2 : K)] [FiniteDimensional K V]
    {Q : QuadraticForm K V} (hV2 : 2 ≤ finrank K V) (P : SpinPolarizationData Q) (hline : P.line = ⊥)
    (u : spinGroup Q) (hu_unip : IsUnipotent (spinVectorAction Q u).toLinearMap)
    (hu_even : ∀ m, Odd m → blockCount (spinVectorAction Q u).toLinearMap m = 0)
    (hn1 : ∀ (k : ℕ) (d : Fin k → ℕ), (∀ i, Even (d i) ∧ 0 < d i) → 2 * (∑ i : Fin k, d i) = finrank K V →
      (∀ m, blockCount (spinVectorAction Q u).toLinearMap m = 2 * ∑ i : Fin k, if m = d i then 1 else 0) →
      n1 (extOdd (LinearMap.piMap fun i ↦ jordanBlock K (d i))) = 0) :
    ¬ ∃ e : spinPlus Q P ≃ₗ[K] spinMinus Q P,
      ∀ s, e (spinPlusAction Q P hline (spinGroupToEven Q u) s) =
        spinMinusAction Q P hline (spinGroupToEven Q u) (e s) :=
  spinGroup_sep_of_ext_sep hV2 P hline u hu_unip hu_even fun k d hd hfin hbc ↦ by
    have hdim : finrank K (∀ i : Fin k, Fin (d i) → K) = ∑ i : Fin k, d i := by
      rw [Module.finrank_pi_fintype]; exact Finset.sum_congr rfl fun _ _ ↦ Module.finrank_fin_fun K
    have hev : Even (finrank K (∀ i : Fin k, Fin (d i) → K)) := by
      rw [hdim]; exact Finset.even_sum _ fun i _ ↦ (hd i).1
    have hge2 : 2 ≤ finrank K (∀ i : Fin k, Fin (d i) → K) := by obtain ⟨t, _⟩ := hev; omega
    exact half_spin_sep_of_n1_extOdd_zero (isUnipotent_piMap fun i ↦ isUnipotent_jordanBlock K (d i))
      hev hge2 (hn1 k d hd hfin hbc)

/-! ### 3. Explicit Unipotent Realization in `CliffordAlgebra.spinGroup` -/

/-- **Explicit Unipotent Lift in `CliffordAlgebra.spinGroup`**:
for any positive partition `d : Fin k → ℕ`, realizes `2 · d` as a unipotent element of
`spinGroup (splitEvenForm K (∑ i, d i))` via `CliffordAlgebra.spinTransvection`. -/
theorem exists_unipotent_spinGroup_of_partition [Invertible (2 : K)] {k : ℕ} (d : Fin k → ℕ)
    (hd_pos : ∀ i, 0 < d i) :
    ∃ u : spinGroup (TauCeti.splitEvenForm K (∑ i : Fin k, d i)),
      IsUnipotent (spinVectorAction (TauCeti.splitEvenForm K (∑ i : Fin k, d i)) u).toLinearMap ∧
      IsUnipotent (TauCeti.spinRep (TauCeti.splitEvenForm K (∑ i : Fin k, d i))
        (TauCeti.splitEvenPolarization K (∑ i : Fin k, d i)) u :
        Module.End K (ExteriorAlgebra K (TauCeti.splitEvenPolarization K (∑ i : Fin k, d i)).W)) ∧
      (∀ m, blockCount (spinVectorAction (TauCeti.splitEvenForm K (∑ i : Fin k, d i)) u).toLinearMap m =
        2 * ∑ i : Fin k, if m = d i then 1 else 0) := by
  classical
  set n := ∑ i : Fin k, d i; set Q := TauCeti.splitEvenForm K n
  set P := TauCeti.splitEvenPolarization K n; set bW := TauCeti.splitEvenBasis K n
  set idx := partitionIdx d; set u : spinGroup Q := prefixSpinElem (K := K) d hd_pos k le_rfl
  obtain ⟨⟨hu_W, hu_W', hu_spin1⟩, hu_act⟩ := prefixSpinElem_props (K := K) d hd_pos k le_rfl
  let gW : Module.End K P.W := (spinVectorAction Q u).toLinearMap.restrict fun x hx ↦ hu_W ⟨x, hx, rfl⟩
  let gW' : Module.End K P.W' := (spinVectorAction Q u).toLinearMap.restrict fun y hy ↦ hu_W' ⟨y, hy, rfl⟩
  let eW : P.W ≃ₗ[K] (∀ i : Fin k, Fin (d i) → K) := bW.equivFun.trans
    { toFun := fun f i s ↦ f (idx ⟨i, s⟩), invFun := fun f j ↦ f (idx.symm j).1 (idx.symm j).2
      left_inv := fun _ ↦ funext fun _ ↦ by simp
      right_inv := fun _ ↦ funext fun _ _ ↦ by dsimp; rw [Equiv.symm_apply_apply]
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have heW_bW : ∀ (a : Fin k) (t : Fin (d a)), eW (bW (idx ⟨a, t⟩)) = Pi.single a (Pi.single t (1 : K)) := fun a t ↦ by
    funext i x; simp only [eW, LinearEquiv.trans_apply, LinearEquiv.coe_mk, LinearMap.coe_mk,
      AddHom.coe_mk, Module.Basis.equivFun_self]
    by_cases hi : i = a
    · subst hi; simp only [Pi.single_eq_same, Pi.single_apply]
      by_cases hx : x = t
      · subst hx; simp
      · rw [if_neg (fun h ↦ hx (eq_of_heq (Sigma.mk.inj_iff.mp (idx.injective h)).2).symm), if_neg hx]
    · rw [if_neg (fun h ↦ hi (congrArg Sigma.fst (idx.injective h)).symm), Pi.single_eq_of_ne hi, Pi.zero_apply]
  have heW : ∀ w : P.W, eW (gW w) = (LinearMap.piMap fun i ↦ jordanBlock K (d i)) (eW w) := fun w ↦
    LinearMap.congr_fun (bW.ext fun j ↦ by
      obtain ⟨⟨i', s⟩, rfl⟩ := idx.surjective j
      have hgw : gW (bW (idx ⟨i', s⟩)) = bW (idx ⟨i', s⟩) +
          if h : 0 < s.1 then bW (idx ⟨i', ⟨s.1 - 1, by omega⟩⟩) else 0 := Subtype.ext <| by
        change spinVectorAction Q u (bW (idx ⟨i', s⟩) : SplitEvenSpace K n) = _
        rw [hu_act i' s]; by_cases h : 0 < s.1 <;> simp [h, i'.2]
      change eW (gW (bW (idx ⟨i', s⟩))) = (LinearMap.piMap fun i ↦ jordanBlock K (d i)) (eW (bW (idx ⟨i', s⟩)))
      rw [hgw, map_add, heW_bW]; funext i x
      simp only [LinearMap.piMap_apply, Pi.add_apply, jordanBlock, LinearMap.add_apply, Module.End.one_apply]
      congr 1
      by_cases hi : i = i'
      · subst hi
        have hL : (eW (if h : 0 < s.1 then bW (idx ⟨i, ⟨s.1 - 1, by omega⟩⟩) else 0)) i x =
            if h : 0 < s.1 then Pi.single (⟨s.1 - 1, by omega⟩ : Fin (d i)) (1 : K) x else 0 := by
          split_ifs with hp <;> simp [heW_bW]
        rw [hL, Pi.single_eq_same, shift_apply_val]
        by_cases h1 : 0 < s.1 <;> by_cases h2 : x.1 + 1 < d i <;>
          (simp only [h1, h2, ↓reduceDIte, Pi.single_apply, Pi.zero_apply, Fin.ext_iff, Fin.val_mk]
           split_ifs <;> first | rfl | omega)
      · rw [Pi.single_eq_of_ne hi, map_zero, Pi.zero_apply]
        split_ifs with hp <;> simp [heW_bW, Pi.single_eq_of_ne hi]) w
  have hgW_unip : IsUnipotent gW :=
    isUnipotent_conj eW.symm (fun _ ↦ eW.injective (by rw [eW.apply_symm_apply, heW, eW.apply_symm_apply]))
      (isUnipotent_piMap fun i ↦ isUnipotent_jordanBlock K (d i))
  have hgW_inj : Function.Injective gW := fun _ _ h ↦ Subtype.ext ((spinVectorAction Q u).injective (congrArg Subtype.val h))
  let gE := LinearEquiv.ofBijective gW ⟨hgW_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hgW_inj⟩
  have hgW'_dual : ∀ y : P.W', P.pairingEquiv (gW' y) = gE.symm.toLinearMap.dualMap (P.pairingEquiv y) := fun y ↦ by
    ext x; simp only [LinearMap.dualMap_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, P.pairingEquiv_apply]
    have hpol : QuadraticMap.polar Q (spinVectorAction Q u (gE.symm x : SplitEvenSpace K n))
        (spinVectorAction Q u y) = QuadraticMap.polar Q (gE.symm x : SplitEvenSpace K n) y := by
      simp only [QuadraticMap.polar, ← map_add, spinVectorAction_map_app]
    rwa [show spinVectorAction Q u (gE.symm x : SplitEvenSpace K n) = (x : SplitEvenSpace K n) from
      congrArg Subtype.val (gE.apply_symm_apply x)] at hpol
  have hcompl_P : IsCompl P.W P.W' :=
    ⟨Submodule.disjoint_def.mpr fun v hvW hvW' ↦ congrArg (fun z ↦ (z.1.1 : SplitEvenSpace K n))
      ((P.decompositionEquiv_symm_coe_W ⟨v, hvW⟩).symm.trans (P.decompositionEquiv_symm_coe_W' ⟨v, hvW'⟩)),
     codisjoint_iff.mpr (eq_top_iff.mpr fun v _ ↦ by
      obtain ⟨⟨⟨x, y⟩, z⟩, rfl⟩ := P.decompositionEquiv.surjective v
      rw [P.decompositionEquiv_apply, (Submodule.mem_bot K).mp (splitEvenPolarization_line K n ▸ z.2), add_zero]
      exact Submodule.add_mem_sup x.2 y.2)⟩
  have hgW'_unip : IsUnipotent gW' := by
    have hdu : IsUnipotent gE.symm.toLinearMap.dualMap := by
      obtain ⟨r, hr⟩ := isUnipotent_inv hgW_unip; refine ⟨r, ?_⟩
      have hpow : ∀ t, (gE.symm.toLinearMap.dualMap - 1) ^ t = ((gE.symm.toLinearMap - 1) ^ t).dualMap := fun t ↦ by
        induction t with
        | zero => ext _ _; simp
        | succ t ih =>
          rw [pow_succ', ih, pow_succ, show gE.symm.toLinearMap.dualMap - 1 = (gE.symm.toLinearMap - 1).dualMap by
            ext _ _; simp, Module.Dual.transpose_comp]; rfl
      rw [hpow, hr]; ext _ _; simp
    exact isUnipotent_conj P.pairingEquiv.symm
      (fun _ ↦ P.pairingEquiv.injective (by rw [P.pairingEquiv.apply_symm_apply, hgW'_dual, P.pairingEquiv.apply_symm_apply])) hdu
  obtain ⟨c, hT_eq, _, hc_unip⟩ := spinRep_eq_smul_exteriorAlgebra_map P (splitEvenPolarization_line K n) u hu_W hu_W'
  have hc1 : c = 1 := by
    have h1 := LinearMap.congr_fun hT_eq (1 : ExteriorAlgebra K P.W)
    rw [hu_spin1, LinearMap.smul_apply, AlgHom.toLinearMap_apply, map_one] at h1
    exact sub_eq_zero.mp ((smul_eq_zero.mp (by rw [sub_smul, one_smul, ← h1, sub_self] :
      (c - 1) • (1 : ExteriorAlgebra K P.W) = 0)).resolve_right one_ne_zero)
  refine ⟨u, isUnipotent_of_isCompl hcompl_P hu_W hu_W' hgW_unip hgW'_unip, (hc_unip hgW_unip).2.mpr hc1, fun m ↦ ?_⟩
  rw [blockCount_add_of_isCompl hcompl_P hu_W hu_W' m]
  have hbcW : blockCount gW m = ∑ i : Fin k, if m = d i then 1 else 0 := by
    rw [blockCount_conj gW _ eW heW m, blockCount_piMap]
    exact Finset.sum_congr rfl fun i _ ↦ blockCount_jordanBlock K (hd_pos i) m
  have hbcW' : blockCount gW' m = blockCount gW m :=
    (blockCount_conj gW' _ P.pairingEquiv hgW'_dual m).trans
      (blockCount_dual_inv_eq (LinearMap.ext fun x ↦ gE.apply_symm_apply x)
        (LinearMap.ext fun x ↦ gE.symm_apply_apply x) m)
  change blockCount gW m + blockCount gW' m = _; rw [hbcW', hbcW, two_mul]

end

end OddPJordan
