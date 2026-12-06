module

public import JordanCore.Exterior
public import JordanCore.Orbit
public import OddPJordan.Ten.TenHeller
public import Mathlib.LinearAlgebra.ExteriorPower.Basis
import JordanCore.TensorJordan
import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.ExteriorAlgebra.Grading
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option linter.style.header false

/-!
# Lucas Base-`p` Closure, `Ten` Ring Homomorphism Mod `I_p`, and Graded Tensor Induction

Formalizes the exterior direct-summand retract, Lucas base-`p` closure, `tenOp` ring
homomorphism properties modulo `I_p`, and graded tensor induction `Λ^a(Ind(h))`:

1. **Exterior retract & Lucas base-`p` closure**:
   * `wedge_retract_of_choose_ne_zero_forall`, `wedge_retract_of_choose_ne_zero`,
     `wedge_summand_of_choose_ne_zero`: equivariant coproduct–wedge retraction for
     `(a.choose b : K) ≠ 0`.
   * `lucas_parity_closure`, `lucas_parity_closure_lt_two_mul`, `TensorParityLaw`,
     `hasParity_tensor_of_tensorParityLaw`, `hasParity_extMap_of_bCore`,
     `half_spin_sep_of_bCore`.
2. **`Ten` ring homomorphism mod `I_p`**:
   * `isUnipotent_tenOp`, `sumFunOp`, `tenOp_prodMap_sameModIp`, `tenOpProdEquiv`,
     `tenOp_prodFunOp_conj`, `blockCount_tenOp_prodFunOp`, `curryIndOp`,
     `tenOp_cyclicIndOp_inIp`.
3. **Graded tensor induction**:
   * `extMapBasisOp`, `blockCount_extMapBasisOp`, `extMap_cyclicIndOp_inIp_of_not_dvd`,
     `extMap_cyclicIndOp_sameModIp_tenOp`, `exists_equiv_cyclicIndOp_jordanBlock`,
     `extMap_jordanBlock_mul_prime_inIp`, `extMap_jordanBlock_mul_prime_sameModIp`.
-/

namespace OddPJordan

open Module JordanCore
open scoped TensorProduct

section PrivateHelpers

variable {K : Type*} [Field K]

/-! #### Exterior coproduct and Lucas helpers -/

private noncomputable def extParity (K M : Type*) [Field K] [AddCommGroup M] [Module K M] :
    ExteriorAlgebra K M →ₐ[K] ExteriorAlgebra K M :=
  ExteriorAlgebra.map (-LinearMap.id : Module.End K M)

private lemma extParity_ι {M : Type*} [AddCommGroup M] [Module K M] (m : M) :
    extParity K M (ExteriorAlgebra.ι K m) = -ExteriorAlgebra.ι K m := by
  have h := LinearMap.congr_fun (ExteriorAlgebra.map_comp_ι (-LinearMap.id : Module.End K M)) m
  simpa [extParity] using h

private lemma extParity_invol {M : Type*} [AddCommGroup M] [Module K M] (x : ExteriorAlgebra K M) :
    extParity K M (extParity K M x) = x :=
  AlgHom.congr_fun
    (ExteriorAlgebra.hom_ext (LinearMap.ext fun m ↦ by
      change extParity K M (extParity K M (ExteriorAlgebra.ι K m)) = ExteriorAlgebra.ι K m
      rw [extParity_ι, map_neg, extParity_ι, neg_neg])) x

private lemma extParity_comm_ι {M : Type*} [AddCommGroup M] [Module K M]
    (x : ExteriorAlgebra K M) (m : M) :
    x * ExteriorAlgebra.ι K m = ExteriorAlgebra.ι K m * extParity K M x := by
  induction x using ExteriorAlgebra.induction with
  | algebraMap r => rw [AlgHom.commutes, Algebra.commutes]
  | ι n =>
    rw [extParity_ι, mul_neg]
    exact eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap n m)
  | mul a b iha ihb => rw [map_mul, mul_assoc, ihb, ← mul_assoc, iha, mul_assoc]
  | add a b iha ihb => rw [map_add, add_mul, mul_add, iha, ihb]

private noncomputable def extProj (K M : Type*) [Field K] [AddCommGroup M] [Module K M] (k : ℕ) :
    ExteriorAlgebra K M →ₗ[K] ⋀[K]^k M :=
  (DirectSum.component K ℕ (fun i : ℕ ↦ ⋀[K]^i M) k).comp
    (DirectSum.decomposeLinearEquiv (fun i : ℕ ↦ ⋀[K]^i M)).toLinearMap

private noncomputable def extProjE (K M : Type*) [Field K] [AddCommGroup M] [Module K M] (k : ℕ) :
    ExteriorAlgebra K M →ₗ[K] ExteriorAlgebra K M :=
  (⋀[K]^k M).subtype.comp (extProj K M k)

private lemma extProj_of_mem_same {M : Type*} [AddCommGroup M] [Module K M] {k : ℕ}
    (x : ⋀[K]^k M) : extProj K M k (x : ExteriorAlgebra K M) = x := by
  simp only [extProj, LinearMap.comp_apply, LinearEquiv.coe_coe,
    DirectSum.decomposeLinearEquiv_apply_coe, DirectSum.component.lof_self]

private lemma extProj_of_mem_ne {M : Type*} [AddCommGroup M] [Module K M] {i k : ℕ}
    (hik : i ≠ k) (x : ⋀[K]^i M) : extProj K M k (x : ExteriorAlgebra K M) = 0 := by
  simp only [extProj, LinearMap.comp_apply, LinearEquiv.coe_coe,
    DirectSum.decomposeLinearEquiv_apply_coe, DirectSum.component.of, dif_neg hik]

private lemma extProjE_of_mem {M : Type*} [AddCommGroup M] [Module K M] {i k : ℕ}
    {x : ExteriorAlgebra K M} (hx : x ∈ ⋀[K]^i M) :
    extProjE K M k x = if i = k then x else 0 := by
  change ((extProj K M k (⟨x, hx⟩ : ⋀[K]^i M) : ⋀[K]^k M) : ExteriorAlgebra K M) = _
  by_cases h : i = k
  · subst h; rw [if_pos rfl, extProj_of_mem_same]
  · rw [if_neg h, extProj_of_mem_ne h, ZeroMemClass.coe_zero]

private lemma extProj_map {M : Type*} [AddCommGroup M] [Module K M]
    (f : Module.End K M) (k : ℕ) (x : ExteriorAlgebra K M) :
    extProj K M k (ExteriorAlgebra.map f x) = extMap k f (extProj K M k x) := by
  refine LinearMap.congr_fun
    (DirectSum.decompose_lhom_ext (fun i : ℕ ↦ ⋀[K]^i M) fun i ↦ LinearMap.ext fun y ↦ ?_) x
  change extProj K M k (ExteriorAlgebra.map f y.1) = extMap k f (extProj K M k y.1)
  rw [← exteriorPower.coe_map f y]
  by_cases h : i = k
  · subst h; rw [extProj_of_mem_same, extProj_of_mem_same]; rfl
  · rw [extProj_of_mem_ne h, extProj_of_mem_ne h, map_zero]

private lemma extProjE_mul_ι {M : Type*} [AddCommGroup M] [Module K M]
    (m : M) (k : ℕ) (x : ExteriorAlgebra K M) :
    extProjE K M k (ExteriorAlgebra.ι K m * x) =
      if k = 0 then 0 else ExteriorAlgebra.ι K m * extProjE K M (k - 1) x := by
  let L₁ : ExteriorAlgebra K M →ₗ[K] ExteriorAlgebra K M :=
    (extProjE K M k).comp (LinearMap.mulLeft K (ExteriorAlgebra.ι K m))
  let L₂ : ExteriorAlgebra K M →ₗ[K] ExteriorAlgebra K M :=
    if k = 0 then 0 else (LinearMap.mulLeft K (ExteriorAlgebra.ι K m)).comp (extProjE K M (k - 1))
  have hL : L₁ = L₂ := DirectSum.decompose_lhom_ext (fun i : ℕ ↦ ⋀[K]^i M) fun i ↦
    LinearMap.ext fun y ↦ by
      have hm1 : ExteriorAlgebra.ι K m ∈ ⋀[K]^1 M := by
        simpa only [pow_one] using LinearMap.mem_range_self _ m
      have hmem : ExteriorAlgebra.ι K m * (y : ExteriorAlgebra K M) ∈ ⋀[K]^(1 + i) M :=
        (exteriorPower.wedge K M 1 i ⟨ExteriorAlgebra.ι K m, hm1⟩ y).2
      change extProjE K M k (ExteriorAlgebra.ι K m * y.1) = L₂ y.1
      rw [extProjE_of_mem hmem]
      cases k with
      | zero => simp [L₂]
      | succ k' =>
        simp only [L₂, Nat.succ_ne_zero, ↓reduceIte, LinearMap.comp_apply, LinearMap.mulLeft_apply,
          Nat.add_sub_cancel, extProjE_of_mem y.2]
        by_cases h : i = k'
        · subst h; simp [add_comm]
        · simp [h, show 1 + i ≠ k' + 1 by omega]
  have hx := LinearMap.congr_fun hL x
  cases k with
  | zero => simpa [L₁, L₂] using hx
  | succ k' => simpa [L₁, L₂] using hx

private noncomputable def extCoprodAlg (K M : Type*) [Field K] [AddCommGroup M] [Module K M] :
    ExteriorAlgebra K M →ₐ[K] Module.End K (ExteriorAlgebra K M ⊗[K] ExteriorAlgebra K M) :=
  let E := ExteriorAlgebra K M
  let L : M →ₗ[K] Module.End K (E ⊗[K] E) :=
    { toFun := fun m ↦
        TensorProduct.map (LinearMap.mulLeft K (ExteriorAlgebra.ι K m)) 1 +
          TensorProduct.map (extParity K M).toLinearMap (LinearMap.mulLeft K (ExteriorAlgebra.ι K m))
      map_add' := fun _ _ ↦ TensorProduct.ext' fun _ _ ↦ by
        simp [map_add, add_mul, TensorProduct.add_tmul, TensorProduct.tmul_add]; abel
      map_smul' := fun _ _ ↦ TensorProduct.ext' fun _ _ ↦ by
        simp [map_smul, smul_mul_assoc, TensorProduct.smul_tmul', TensorProduct.tmul_smul] }
  ExteriorAlgebra.lift K ⟨L, fun m ↦ TensorProduct.ext' fun x y ↦ by
    simp only [L, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, Module.End.mul_apply,
      LinearMap.zero_apply, TensorProduct.map_tmul, Module.End.one_apply, LinearMap.mulLeft_apply,
      AlgHom.toLinearMap_apply, map_add, map_mul, extParity_ι, extParity_invol, ← mul_assoc,
      ExteriorAlgebra.ι_sq_zero, zero_mul, TensorProduct.zero_tmul, TensorProduct.tmul_zero,
      zero_add, add_zero, neg_mul, TensorProduct.neg_tmul, neg_add_cancel]⟩

private noncomputable def extCoprodTotal (K M : Type*) [Field K] [AddCommGroup M] [Module K M] :
    ExteriorAlgebra K M →ₗ[K] ExteriorAlgebra K M ⊗[K] ExteriorAlgebra K M where
  toFun x := extCoprodAlg K M x (1 ⊗ₜ[K] 1)
  map_add' x y := by simp [map_add]
  map_smul' c x := by simp [map_smul]

private lemma extCoprodTotal_nat {M : Type*} [AddCommGroup M] [Module K M]
    (f : Module.End K M) (x : ExteriorAlgebra K M) :
    TensorProduct.map (ExteriorAlgebra.map f) (ExteriorAlgebra.map f) (extCoprodTotal K M x) =
      extCoprodTotal K M (ExteriorAlgebra.map f x) := by
  let T := TensorProduct.map (ExteriorAlgebra.map f).toLinearMap (ExteriorAlgebra.map f).toLinearMap
  have hεf : ∀ u, ExteriorAlgebra.map f (extParity K M u) = extParity K M (ExteriorAlgebra.map f u) :=
    fun u ↦ AlgHom.congr_fun
      (ExteriorAlgebra.hom_ext (LinearMap.ext fun m ↦ by
        change ExteriorAlgebra.map f (extParity K M (ExteriorAlgebra.ι K m)) =
          extParity K M (ExteriorAlgebra.map f (ExteriorAlgebra.ι K m))
        have hf : ExteriorAlgebra.map f (ExteriorAlgebra.ι K m) = ExteriorAlgebra.ι K (f m) :=
          LinearMap.congr_fun (ExteriorAlgebra.map_comp_ι f) m
        rw [extParity_ι, map_neg, hf, extParity_ι])) u
  have hall : ∀ a z, T (extCoprodAlg K M a z) = extCoprodAlg K M (ExteriorAlgebra.map f a) (T z) := by
    intro a
    induction a using ExteriorAlgebra.induction with
    | algebraMap r =>
      intro z; rw [AlgHom.commutes, AlgHom.commutes]
      simp [Algebra.algebraMap_eq_smul_one, map_smul]
    | ι m =>
      intro z
      have hf : ExteriorAlgebra.map f (ExteriorAlgebra.ι K m) = ExteriorAlgebra.ι K (f m) :=
        LinearMap.congr_fun (ExteriorAlgebra.map_comp_ι f) m
      rw [hf]
      induction z using TensorProduct.inductionOn with
      | tmul u v =>
        simp [T, extCoprodAlg, ExteriorAlgebra.lift_ι_apply, map_add, map_mul, hf, hεf]
      | add _ _ h1 h2 => simp [map_add, h1, h2]
    | mul a b iha ihb => intro z; simp [map_mul, Module.End.mul_apply, iha, ihb]
    | add a b iha ihb => intro z; simp [map_add, iha, ihb]
  simpa [extCoprodTotal, T] using hall x (1 ⊗ₜ[K] 1)

private lemma extCoprodTotal_mul_proj {M : Type*} [AddCommGroup M] [Module K M] :
    ∀ (a : ℕ) (v : Fin a → M) (b c : ℕ), b + c = a →
      TensorProduct.lift (LinearMap.mul K (ExteriorAlgebra K M))
        (TensorProduct.map (extProjE K M b) (extProjE K M c)
          (extCoprodTotal K M (ExteriorAlgebra.ιMulti K a v))) =
      (a.choose b : K) • ExteriorAlgebra.ιMulti K a v := by
  let M_mul := TensorProduct.lift (LinearMap.mul K (ExteriorAlgebra K M))
  have hstep : ∀ (m : M) (b c : ℕ) (z : ExteriorAlgebra K M ⊗[K] ExteriorAlgebra K M),
      M_mul (TensorProduct.map (extProjE K M b) (extProjE K M c)
        (extCoprodAlg K M (ExteriorAlgebra.ι K m) z)) =
      (if b = 0 then 0 else ExteriorAlgebra.ι K m *
        M_mul (TensorProduct.map (extProjE K M (b - 1)) (extProjE K M c) z)) +
      (if c = 0 then 0 else ExteriorAlgebra.ι K m *
        M_mul (TensorProduct.map (extProjE K M b) (extProjE K M (c - 1)) z)) := by
    intro m b c z
    have hεp : ∀ k u, extProjE K M k (extParity K M u) = extParity K M (extProjE K M k u) := fun k u ↦ by
      change ((extProj K M k (ExteriorAlgebra.map (-LinearMap.id) u) : ⋀[K]^k M) : ExteriorAlgebra K M) = _
      rw [extProj_map, extMap, exteriorPower.coe_map]; rfl
    induction z using TensorProduct.inductionOn with
    | tmul u w =>
      simp only [extCoprodAlg, ExteriorAlgebra.lift_ι_apply, LinearMap.coe_mk, AddHom.coe_mk,
        LinearMap.add_apply, map_add, TensorProduct.map_tmul, Module.End.one_apply,
        LinearMap.mulLeft_apply, AlgHom.toLinearMap_apply, M_mul, TensorProduct.lift.tmul,
        LinearMap.mul_apply', extProjE_mul_ι, hεp]
      congr 1
      · split_ifs <;> simp [mul_assoc]
      · split_ifs with hc
        · simp
        · rw [← mul_assoc, extParity_comm_ι, extParity_invol, mul_assoc]
    | add _ _ h1 h2 =>
      simp only [map_add, h1, h2]
      split_ifs <;> simp [mul_add] <;> abel
  intro a
  induction a with
  | zero =>
    intro v b c hbc
    have hb : b = 0 := by omega
    have hc : c = 0 := by omega
    subst hb; subst hc
    have h1 : (1 : ExteriorAlgebra K M) ∈ ⋀[K]^0 M := by simp
    simp [ExteriorAlgebra.ιMulti_zero_apply, extCoprodTotal, extProjE_of_mem h1]
  | succ a ih =>
    intro v b c hbc
    rw [ExteriorAlgebra.ιMulti_succ_apply]
    change M_mul (TensorProduct.map (extProjE K M b) (extProjE K M c)
      (extCoprodAlg K M (ExteriorAlgebra.ι K (v 0))
        (extCoprodTotal K M (ExteriorAlgebra.ιMulti K a (Matrix.vecTail v))))) = _
    rw [hstep]
    cases b with
    | zero =>
      cases c with
      | zero => omega
      | succ c' =>
        simp only [↓reduceIte, Nat.succ_ne_zero, zero_add, Nat.add_sub_cancel]
        rw [ih (Matrix.vecTail v) 0 c' (by omega), mul_smul_comm, Nat.choose_zero_right,
          Nat.choose_zero_right]
    | succ b' =>
      cases c with
      | zero =>
        simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, add_zero]
        rw [ih (Matrix.vecTail v) b' 0 (by omega), mul_smul_comm]
        have hb' : b' = a := by omega
        subst hb'; rw [Nat.choose_self, Nat.choose_self]
      | succ c' =>
        simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
        rw [ih (Matrix.vecTail v) b' (c' + 1) (by omega),
          ih (Matrix.vecTail v) (b' + 1) c' (by omega),
          mul_smul_comm, mul_smul_comm, ← add_smul, ← Nat.cast_add, Nat.choose_succ_succ]

private lemma choose_mul_prime_pow_modEq {p : ℕ} [Fact p.Prime] (m k j : ℕ) :
    (m * p ^ j).choose (k * p ^ j) ≡ m.choose k [MOD p] := by
  induction j with
  | zero => simp [Nat.ModEq.refl]
  | succ j ih =>
    rw [show m * p ^ (j + 1) = p * (m * p ^ j) by ring,
      show k * p ^ (j + 1) = p * (k * p ^ j) by ring]
    exact (Choose.choose_mul_mul_modEq_choose_nat (p := p)).trans ih

/-! #### Cyclic-orbit, `tenOp`, and non-constant tuple helpers -/

private lemma isUnipotent_cyclicIndOp (p : ℕ) [Fact p.Prime] [CharP K p] {W : Type*}
    [AddCommGroup W] [Module K W] {h : Module.End K W} (hh : IsUnipotent h) :
    IsUnipotent (cyclicIndOp K p h) := by
  obtain ⟨N, hN⟩ := hh
  exact ⟨p * N, LinearMap.ext fun w ↦ funext fun i ↦ by
    rw [cyclicIndOp_sub_one_pow_mul p, hN]; rfl⟩

private lemma isUnipotent_prodMap_right {M N : Type*} [AddCommGroup M] [Module K M]
    [AddCommGroup N] [Module K N] {f : Module.End K M} {g : Module.End K N}
    (h : IsUnipotent (LinearMap.prodMap f g)) : IsUnipotent g := by
  obtain ⟨k, hk⟩ := h
  refine ⟨k, LinearMap.ext fun y ↦ ?_⟩
  have hpow : ∀ n (x : M × N), ((LinearMap.prodMap f g - 1) ^ n) x =
      (((f - 1) ^ n) x.1, ((g - 1) ^ n) x.2) := fun n ↦ by
    induction n with
    | zero => intro _; rfl
    | succ n ih => intro x; rw [pow_succ', Module.End.mul_apply, ih]; simp [pow_succ']
  have h0 := congrArg Prod.snd (LinearMap.congr_fun hk (0, y))
  rw [hpow] at h0; exact h0

private lemma isUnipotent_piMap_factor {ι : Type*} {P : ι → Type*}
    [∀ i, AddCommGroup (P i)] [∀ i, Module K (P i)] {f : ∀ i, Module.End K (P i)}
    (hf : IsUnipotent (LinearMap.piMap f)) (i : ι) : IsUnipotent (f i) := by
  classical
  obtain ⟨k, hk⟩ := hf
  refine ⟨k, LinearMap.ext fun x ↦ ?_⟩
  have hpow : ∀ n (v : ∀ j, P j) (j : ι), ((LinearMap.piMap f - 1) ^ n) v j = ((f j - 1) ^ n) (v j) := by
    intro n; induction n with
    | zero => intro _ _; rfl
    | succ n ih => intro v j; rw [pow_succ', Module.End.mul_apply, ih]; simp [pow_succ']
  have h0 := congrFun (LinearMap.congr_fun hk (Pi.single i x)) i
  rw [hpow, Pi.single_eq_same] at h0; exact h0

private lemma tenOp_apply_eq (p : ℕ) [Fact p.Prime] {I : Type*} [Fintype I] [DecidableEq I]
    (h : Module.End K (I → K)) (v : (Fin p → I) → K) (β : Fin p → I) :
    tenOp K p h v β =
      ∑ x : I, h (Pi.single x 1) (β ⟨0, (Fact.out : p.Prime).pos⟩) *
        v (Function.update β ⟨0, (Fact.out : p.Prime).pos⟩ x ∘
          cycPerm p (Fact.out : p.Prime).pos) := by
  simp only [tenOp, Module.End.mul_apply, coordAct_apply]; rfl

private lemma tenOp_single (p : ℕ) [Fact p.Prime] {I : Type*} [Fintype I] [DecidableEq I]
    (h : Module.End K (I → K)) (γ β : Fin p → I) :
    tenOp K p h (Pi.single γ (1 : K)) β =
      if ∀ i : Fin p, i ≠ ⟨0, (Fact.out : p.Prime).pos⟩ →
          β i = γ ((cycPerm p (Fact.out : p.Prime).pos).symm i)
      then h (Pi.single (γ ((cycPerm p (Fact.out : p.Prime).pos).symm
          ⟨0, (Fact.out : p.Prime).pos⟩)) 1) (β ⟨0, (Fact.out : p.Prime).pos⟩)
      else 0 := by
  have hp : p.Prime := Fact.out
  let σ := cycPerm p hp.pos
  rw [tenOp_apply_eq]
  split_ifs with hcond
  · rw [Finset.sum_eq_single (γ (σ.symm ⟨0, hp.pos⟩))]
    · have hupd : Function.update β ⟨0, hp.pos⟩ (γ (σ.symm ⟨0, hp.pos⟩)) ∘ σ = γ := funext fun j ↦ by
        dsimp only [Function.comp_apply]
        by_cases hj : σ j = ⟨0, hp.pos⟩
        · rw [hj, Function.update_self, ← hj, Equiv.symm_apply_apply]
        · rw [Function.update_of_ne hj, hcond (σ j) hj, Equiv.symm_apply_apply]
      rw [hupd, Pi.single_eq_same, mul_one]
    · intro x _ hne
      have hupd : Function.update β ⟨0, hp.pos⟩ x ∘ σ ≠ γ := fun hEq ↦ hne <| by
        have := congrFun hEq (σ.symm ⟨0, hp.pos⟩)
        simpa [Function.comp_apply] using this
      rw [Pi.single_eq_of_ne hupd, mul_zero]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  · refine Finset.sum_eq_zero fun x _ ↦ ?_
    have hupd : Function.update β ⟨0, hp.pos⟩ x ∘ σ ≠ γ := fun hEq ↦ hcond fun i hi ↦ by
      have := congrFun hEq (σ.symm i)
      simp only [Function.comp_apply, Equiv.apply_symm_apply] at this
      rwa [Function.update_of_ne hi] at this
    rw [Pi.single_eq_of_ne hupd, mul_zero]

private lemma sum_tenOp_single (p : ℕ) [Fact p.Prime] {I : Type*} [Fintype I] [DecidableEq I]
    (h : Module.End K (I → K)) (β : Fin p → I) (F : (Fin p → I) → K) :
    ∑ γ : Fin p → I, tenOp K p h (Pi.single γ 1) β * F γ =
      ∑ x : I, h (Pi.single x 1) (β ⟨0, (Fact.out : p.Prime).pos⟩) *
        F (Function.update β ⟨0, (Fact.out : p.Prime).pos⟩ x ∘
          cycPerm p (Fact.out : p.Prime).pos) := by
  have hp : p.Prime := Fact.out
  let σ := cycPerm p hp.pos
  let φ : I → (Fin p → I) := fun x ↦ Function.update β ⟨0, hp.pos⟩ x ∘ σ
  have hφ_inj : Function.Injective φ := fun x₁ x₂ hEq ↦ by
    have := congrFun hEq (σ.symm ⟨0, hp.pos⟩)
    simpa [φ, Function.comp_apply] using this
  have hsub : ∑ γ ∈ Finset.univ.image φ, tenOp K p h (Pi.single γ 1) β * F γ =
      ∑ γ : Fin p → I, tenOp K p h (Pi.single γ 1) β * F γ := by
    refine Finset.sum_subset (Finset.subset_univ _) fun γ _ hnot ↦ ?_
    rw [tenOp_single]
    split_ifs with hc
    · exfalso; apply hnot
      refine Finset.mem_image.mpr ⟨γ (σ.symm ⟨0, hp.pos⟩), Finset.mem_univ _, funext fun j ↦ ?_⟩
      dsimp only [φ, Function.comp_apply]
      by_cases hj : σ j = ⟨0, hp.pos⟩
      · rw [hj, Function.update_self, ← hj, Equiv.symm_apply_apply]
      · rw [Function.update_of_ne hj, hc (σ j) hj, Equiv.symm_apply_apply]
    · rw [zero_mul]
  rw [← hsub, Finset.sum_image (fun _ _ _ _ h' ↦ hφ_inj h')]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [tenOp_single]
  have hcond : ∀ i : Fin p, i ≠ ⟨0, hp.pos⟩ → β i = φ x (σ.symm i) := fun i hi ↦ by
    simp [φ, Function.update_of_ne hi]
  split_ifs with hc
  · simp [φ]
  · exact absurd hcond hc

private lemma sum_subtype_eq_sum_filter {α β : Type*} [Fintype α] [AddCommMonoid β]
    (P : α → Prop) [DecidablePred P] [Fintype {x : α // P x}] (f : α → β) :
    (∑ x : {x : α // P x}, f x.1) = ∑ x ∈ Finset.univ.filter P, f x :=
  Finset.sum_bij (fun x _ ↦ x.1) (fun x _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩)
    (fun _ _ _ _ h ↦ Subtype.ext h) (fun y hy ↦ ⟨⟨y, (Finset.mem_filter.mp hy).2⟩, Finset.mem_univ _, rfl⟩)
    (fun _ _ ↦ rfl)

/-- Cyclic shift permutation on non-constant `p`-tuples in `α`. -/
private def nonConstPerm (p : ℕ) [Fact p.Prime] (α : Type*) :
    Equiv.Perm {t : Fin p → α // ¬ ∀ j : Fin p, t j = t ⟨0, (Fact.out : p.Prime).pos⟩} :=
  let hp : p.Prime := Fact.out
  let σ := cycPerm p hp.pos
  { toFun := fun t ↦ ⟨t.1 ∘ σ.symm, fun h ↦ t.2 fun j ↦ by
      have h1 := h (σ j); have h2 := h (σ ⟨0, hp.pos⟩)
      simp only [Function.comp_apply, Equiv.symm_apply_apply] at h1 h2; exact h1.trans h2.symm⟩
    invFun := fun t ↦ ⟨t.1 ∘ σ, fun h ↦ t.2 fun j ↦ by
      have h1 := h (σ.symm j); have h2 := h (σ.symm ⟨0, hp.pos⟩)
      simp only [Function.comp_apply, Equiv.apply_symm_apply] at h1 h2; exact h1.trans h2.symm⟩
    left_inv := fun t ↦ Subtype.ext (funext fun j ↦ by simp)
    right_inv := fun t ↦ Subtype.ext (funext fun j ↦ by simp) }

private lemma nonConstPerm_pow_self (p : ℕ) [Fact p.Prime] (α : Type*) :
    nonConstPerm p α ^ p = 1 := by
  have hp : p.Prime := Fact.out
  let σ := cycPerm p hp.pos
  have hpow : ∀ k (t : {t : Fin p → α // ¬ ∀ j, t j = t ⟨0, hp.pos⟩}) (j : Fin p),
      ((nonConstPerm p α ^ k) t).1 j = t.1 ((σ.symm ^ k) j) := fun k ↦ by
    induction k with
    | zero => intro _ _; simp
    | succ k ih =>
      intro t j; rw [pow_succ', Equiv.Perm.mul_apply]
      change ((nonConstPerm p α ^ k) t).1 (σ.symm j) = _
      rw [ih, pow_succ, Equiv.Perm.mul_apply]
  refine Equiv.ext fun t ↦ Subtype.ext (funext fun j ↦ ?_)
  rw [hpow]; change t.1 ((σ⁻¹ ^ p) j) = t.1 j
  rw [inv_pow, cycPerm_pow_self p hp.pos, inv_one]; rfl

private lemma nonConstPerm_free (p : ℕ) [Fact p.Prime] (α : Type*)
    (t : {t : Fin p → α // ¬ ∀ j : Fin p, t j = t ⟨0, (Fact.out : p.Prime).pos⟩}) :
    nonConstPerm p α t ≠ t := fun hEq ↦ by
  have hp : p.Prime := Fact.out
  let σ := cycPerm p hp.pos
  have hstep : ∀ j : Fin p, t.1 (σ.symm j) = t.1 j := fun j ↦ congrFun (congrArg Subtype.val hEq) j
  have hconst : ∀ k (hk : k < p), t.1 ⟨k, hk⟩ = t.1 ⟨0, hp.pos⟩ := fun k ↦ by
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro hk
      have hprev : σ.symm ⟨k + 1, hk⟩ = ⟨k, by omega⟩ := σ.injective <| by
        rw [Equiv.apply_symm_apply]; exact Fin.ext (Nat.mod_eq_of_lt hk).symm
      exact (hprev ▸ hstep ⟨k + 1, hk⟩).symm.trans (ih (by omega))
  exact t.2 fun j ↦ hconst j.1 j.2

/-- Unified orbit criterion for `I_p`: if unipotent `u` on `I → K` shifts a tag along a
fixed-point-free order-`p` permutation `ρ` lifted by `shift : Perm I`, then `InIp p u`. -/
private lemma inIp_of_free_cyc_action (p : ℕ) [Fact p.Prime] [CharP K p] {I T : Type*}
    [Finite I] [DecidableEq I] [Finite T] {u : Module.End K (I → K)} (hu : IsUnipotent u)
    (tag : I → T) (ρ : Equiv.Perm T) (hρ_pow : ρ ^ p = 1) (hρ_free : ∀ t, ρ t ≠ t)
    (shift : Equiv.Perm I) (hshift : ∀ x, tag (shift x) = ρ (tag x))
    (hu_tag : ∀ x y : I, u (Pi.single x 1) y ≠ 0 → tag y = ρ (tag x)) : InIp p u := by
  classical
  haveI : Fintype I := Fintype.ofFinite I
  haveI : Fintype T := Fintype.ofFinite T
  have hp : p.Prime := Fact.out
  let σ := cycPerm p hp.pos
  have hρ_mod : ∀ n : ℕ, ρ ^ n = ρ ^ (n % p) := fun n ↦ by
    conv_lhs => rw [← Nat.div_add_mod n p, pow_add, pow_mul, hρ_pow, one_pow, one_mul]
  have hshift_pow : ∀ (k : ℕ) (x : I), tag ((shift ^ k) x) = (ρ ^ k) (tag x) := fun k ↦ by
    induction k with
    | zero => intro _; simp
    | succ k ih => intro x; rw [pow_succ', Equiv.Perm.mul_apply, hshift, ih, pow_succ', Equiv.Perm.mul_apply]
  have hρ_inj : ∀ (t : T) (k₁ k₂ : Fin p), (ρ ^ k₁.1) t = (ρ ^ k₂.1) t → k₁ = k₂ := fun t k₁ k₂ hEq ↦ by
    by_contra hne
    have hdiff : ∀ (a b : Fin p), a.1 < b.1 → (ρ ^ a.1) t = (ρ ^ b.1) t → False := fun a b hlt h ↦
      hρ_free t (perm_fix_of_pow_prime_fix hp hρ_pow (by omega : 0 < b.1 - a.1) (by omega)
        ((ρ ^ a.1).injective <| by rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' hlt.le, h]))
    rcases lt_or_gt_of_ne (fun h ↦ hne (Fin.ext h)) with h | h
    · exact hdiff k₁ k₂ h hEq
    · exact hdiff k₂ k₁ h hEq.symm
  let rel : Setoid T :=
    { r := fun t₁ t₂ ↦ ∃ k : Fin p, (ρ ^ k.1) t₁ = t₂
      iseqv :=
        { refl := fun _ ↦ ⟨⟨0, hp.pos⟩, by simp⟩
          symm := by
            rintro t₁ _ ⟨k, rfl⟩
            exact ⟨⟨(p - k.1) % p, Nat.mod_lt _ hp.pos⟩, by
              rw [← Equiv.Perm.mul_apply, ← hρ_mod, ← pow_add, Nat.sub_add_cancel k.2.le, hρ_pow]; rfl⟩
          trans := by
            rintro t₁ _ _ ⟨k₁, rfl⟩ ⟨k₂, rfl⟩
            exact ⟨⟨(k₂.1 + k₁.1) % p, Nat.mod_lt _ hp.pos⟩, by
              rw [← hρ_mod, pow_add, Equiv.Perm.mul_apply]⟩ } }
  let Q := Quotient rel
  let Iq (q : Q) := {x : I // Quotient.mk rel (tag x) = q}
  let uq (q : Q) : Module.End K (Iq q → K) :=
    { toFun := fun v y ↦ ∑ x : Iq q, u (Pi.single x.1 1) y.1 * v x
      map_add' := fun _ _ ↦ funext fun _ ↦ by simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ funext fun _ ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring }
  let eSplit : (I → K) ≃ₗ[K] (∀ q : Q, Iq q → K) :=
    { toFun := fun v _ x ↦ v x.1, invFun := fun w x ↦ w (Quotient.mk rel (tag x)) ⟨x, rfl⟩
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ funext fun q ↦ funext fun ⟨x, hx⟩ ↦ by subst hx; rfl }
  have hconj : ∀ v, eSplit (u v) = LinearMap.piMap uq (eSplit v) := fun v ↦ funext fun q ↦ funext fun y ↦ by
    have hv : v = ∑ x : I, v x • Pi.single x (1 : K) := funext fun z ↦ by simp [Finset.sum_apply, Pi.single_apply]
    change u v y.1 = ∑ x : Iq q, u (Pi.single x.1 1) y.1 * v x.1
    conv_lhs => rw [hv, map_sum]
    simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul]
    rw [sum_subtype_eq_sum_filter (fun x : I ↦ Quotient.mk rel (tag x) = q) (fun x ↦ u (Pi.single x 1) y.1 * v x),
      Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    split_ifs with hx
    · exact mul_comm _ _
    · by_cases hnz : u (Pi.single x 1) y.1 = 0
      · simp [hnz]
      · exfalso; apply hx
        have hstep : Quotient.mk rel (tag x) = Quotient.mk rel (tag y.1) :=
          Quotient.sound ⟨⟨1, hp.one_lt⟩, by rw [pow_one, hu_tag x y.1 hnz]⟩
        exact hstep.trans y.2
  have huq_unip : ∀ q : Q, IsUnipotent (uq q) := fun q ↦
    isUnipotent_piMap_factor (isUnipotent_conj eSplit hconj hu) q
  have huq_inIp : ∀ q : Q, InIp p (uq q) := fun q ↦ by
    obtain ⟨t₀, ht₀⟩ := Quotient.exists_rep q
    let F₀ := {x : I // tag x = t₀}
    let toF : Fin p × F₀ → Iq q := fun p' ↦
      ⟨(shift ^ p'.1.1) p'.2.1, by
        rw [hshift_pow, p'.2.2, ← ht₀]; exact (Quotient.sound ⟨p'.1, rfl⟩).symm⟩
    let eOrb : (Fin p × F₀) ≃ Iq q := Equiv.ofBijective toF
      ⟨fun ⟨k₁, x₁⟩ ⟨k₂, x₂⟩ hEq ↦ by
        have hval : (shift ^ k₁.1) x₁.1 = (shift ^ k₂.1) x₂.1 := congrArg Subtype.val hEq
        have htag := congrArg tag hval; rw [hshift_pow, hshift_pow, x₁.2, x₂.2] at htag
        have hk := hρ_inj t₀ k₁ k₂ htag; subst hk
        exact Prod.ext rfl (Subtype.ext ((shift ^ k₁.1).injective hval)),
       fun ⟨y, hy⟩ ↦ by
        obtain ⟨k, hk⟩ := Quotient.exact (ht₀.trans hy.symm)
        exact ⟨(k, ⟨(shift ^ k.1).symm y, (ρ ^ k.1).injective (by rw [← hshift_pow, Equiv.apply_symm_apply, hk])⟩),
          Subtype.ext (Equiv.apply_symm_apply (shift ^ k.1) y)⟩⟩
    let eQ : (Iq q → K) ≃ₗ[K] (Fin p → F₀ → K) :=
      { toFun := fun v k x ↦ v (eOrb (k, x)), invFun := fun w y ↦ w (eOrb.symm y).1 (eOrb.symm y).2
        map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
        left_inv := fun _ ↦ funext fun _ ↦ by simp, right_inv := fun _ ↦ funext fun _ ↦ funext fun _ ↦ by simp }
    let Aq : Fin p → Module.End K (F₀ → K) := fun k ↦
      { toFun := fun w x₀ ↦ ∑ x₁ : F₀, u (Pi.single (eOrb (σ.symm k, x₁)).1 1) (eOrb (k, x₀)).1 * w x₁
        map_add' := fun _ _ ↦ funext fun _ ↦ by simp [mul_add, Finset.sum_add_distrib]
        map_smul' := fun _ _ ↦ funext fun _ ↦ by
          simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring }
    refine inIp_of_twistedCyclicOp p (huq_unip q) Aq eQ fun v ↦ funext fun k ↦ funext fun x₀ ↦ ?_
    change ∑ x : Iq q, u (Pi.single x.1 1) (eOrb (k, x₀)).1 * v x = Aq k (fun x₁ ↦ v (eOrb (σ.symm k, x₁))) x₀
    rw [← Equiv.sum_comp eOrb, Fintype.sum_prod_type, Finset.sum_eq_single (σ.symm k)]
    · rfl
    · intro k' _ hne
      refine Finset.sum_eq_zero fun x₁ _ ↦ ?_
      by_cases hnz : u (Pi.single (eOrb (k', x₁)).1 1) (eOrb (k, x₀)).1 = 0
      · simp [hnz]
      · exfalso; apply hne
        have htag := hu_tag _ _ hnz
        have h1 : tag (eOrb (k, x₀)).1 = (ρ ^ k.1) t₀ := by change tag ((shift ^ k.1) x₀.1) = _; rw [hshift_pow, x₀.2]
        have h2 : tag (eOrb (k', x₁)).1 = (ρ ^ k'.1) t₀ := by change tag ((shift ^ k'.1) x₁.1) = _; rw [hshift_pow, x₁.2]
        rw [h1, h2, ← Equiv.Perm.mul_apply, ← pow_succ', hρ_mod] at htag
        have hk : k = σ k' := hρ_inj t₀ k (σ k') htag
        rw [hk, Equiv.symm_apply_apply]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  intro c hc
  rw [blockCount_conj u (LinearMap.piMap uq) eSplit hconj c, blockCount_piMap]
  exact Finset.sum_eq_zero fun q _ ↦ huq_inIp q c hc

/-! #### Exterior basis and graded cyclic-induction helpers (`PDIndex`) -/

private noncomputable def extBasisOp {d : ℕ} (b : ℕ) (h : Module.End K (Fin d → K)) :
    Module.End K (Set.powersetCard (Fin d) b → K) :=
  let B := (Pi.basisFun K (Fin d)).exteriorPower b
  B.equivFun.toLinearMap.comp ((extMap b h).comp B.equivFun.symm.toLinearMap)

private lemma wedge_comm_eq {M : Type*} [AddCommGroup M] [Module K M] (r s : ℕ)
    (a : ⋀[K]^r M) (b : ⋀[K]^s M) :
    exteriorPower.wedge K M s r b a =
      ((-1 : K) ^ (r * s)) •
        (LinearEquiv.ofEq (⋀[K]^(r + s) M) (⋀[K]^(s + r) M) (congrArg (fun d ↦ ⋀[K]^d M) (add_comm r s)))
          (exteriorPower.wedge K M r s a b) := by
  let castW := LinearEquiv.ofEq (⋀[K]^(r + s) M) (⋀[K]^(s + r) M) (congrArg (fun d ↦ ⋀[K]^d M) (add_comm r s))
  have hcast : ∀ {m n : ℕ} (h : m = n) (z : ⋀[K]^m M),
      ((LinearEquiv.ofEq (⋀[K]^m M) (⋀[K]^n M) (congrArg (fun d ↦ ⋀[K]^d M) h) z : ⋀[K]^n M) :
        ExteriorAlgebra K M) = (z : ExteriorAlgebra K M) := by
    rintro m _ rfl z; rfl
  have hL : (exteriorPower.wedge K M s r).flip =
      ((-1 : K) ^ (r * s)) • ((exteriorPower.wedge K M r s).compr₂ castW.toLinearMap) := by
    apply exteriorPower.linearMap_ext; apply AlternatingMap.ext; intro v
    apply exteriorPower.linearMap_ext; apply AlternatingMap.ext; intro w
    apply Subtype.ext
    change (exteriorPower.wedge K M s r (exteriorPower.ιMulti K s w) (exteriorPower.ιMulti K r v) : ExteriorAlgebra K M) =
      ((((-1 : K) ^ (r * s)) • castW
        (exteriorPower.wedge K M r s (exteriorPower.ιMulti K r v) (exteriorPower.ιMulti K s w)) : ⋀[K]^(s + r) M) : ExteriorAlgebra K M)
    rw [SetLike.val_smul, hcast]
    simp only [exteriorPower.wedge, DirectSum.gMulLHom_apply_apply, SetLike.coe_gMul, exteriorPower.ιMulti_apply_coe]
    rw [ExteriorAlgebra.ιMulti_mul_ιMulti_anticomm (R := K) w v, Units.smul_def, Units.val_pow_eq_pow_val,
      Units.val_neg, Units.val_one, ← Int.cast_smul_eq_zsmul K, Int.cast_pow, Int.cast_neg, Int.cast_one]
  exact LinearMap.congr_fun (LinearMap.congr_fun hL a) b

private lemma extMap_ofEq {M : Type*} [AddCommGroup M] [Module K M] {m n : ℕ} (h : m = n)
    (f : Module.End K M) (x : ⋀[K]^m M) :
    extMap n f (LinearEquiv.ofEq (⋀[K]^m M) (⋀[K]^n M) (congrArg (fun k ↦ ⋀[K]^k M) h) x) =
      LinearEquiv.ofEq (⋀[K]^m M) (⋀[K]^n M) (congrArg (fun k ↦ ⋀[K]^k M) h) (extMap m f x) := by
  subst h; rfl

private lemma basis_exteriorPower_wedge_union {n : ℕ} (A B : Finset (Fin n))
    (hAB : ∀ x ∈ A, ∀ y ∈ B, x < y) :
    let b := Pi.basisFun K (Fin n)
    have hdisj : Disjoint A B := Finset.disjoint_left.mpr fun x hxA hxB ↦ lt_irrefl x (hAB x hxA x hxB)
    exteriorPower.wedge K (Fin n → K) A.card B.card
        (b.exteriorPower A.card ⟨A, rfl⟩) (b.exteriorPower B.card ⟨B, rfl⟩) =
      b.exteriorPower (A.card + B.card) ⟨A ∪ B, Finset.card_union_of_disjoint hdisj⟩ := by
  intro b hdisj
  rw [exteriorPower.basis_apply, exteriorPower.basis_apply, exteriorPower.basis_apply,
    exteriorPower.ιMulti_family, exteriorPower.ιMulti_family, exteriorPower.ιMulti_family,
    exteriorPower.wedge_ιMulti]
  have happ : Fin.append (b ∘ Set.powersetCard.ofFinEmbEquiv.symm ⟨A, rfl⟩)
      (b ∘ Set.powersetCard.ofFinEmbEquiv.symm ⟨B, rfl⟩) =
      b ∘ Fin.append (A.orderEmbOfFin rfl) (B.orderEmbOfFin rfl) := funext fun k ↦
    Fin.addCases (fun _ ↦ by simp [Set.powersetCard.ofFinEmbEquiv_symm_apply])
      (fun _ ↦ by simp [Set.powersetCard.ofFinEmbEquiv_symm_apply]) k
  rw [happ]; congr 2
  have hmem : ∀ k : Fin (A.card + B.card), Fin.append (A.orderEmbOfFin rfl) (B.orderEmbOfFin rfl) k ∈ A ∪ B :=
    Fin.addCases (fun j ↦ by rw [Fin.append_left]; exact Finset.mem_union_left B (Finset.orderEmbOfFin_mem A rfl j))
      (fun j ↦ by rw [Fin.append_right]; exact Finset.mem_union_right A (Finset.orderEmbOfFin_mem B rfl j))
  have hmono : StrictMono (Fin.append (A.orderEmbOfFin rfl) (B.orderEmbOfFin rfl)) := fun i j ↦
    Fin.addCases (motive := fun i ↦ i < j → Fin.append _ _ i < Fin.append _ _ j)
      (fun i₁ ↦ Fin.addCases (motive := fun j ↦ Fin.castAdd B.card i₁ < j → Fin.append _ _ _ < Fin.append _ _ j)
        (fun j₁ hj ↦ by rw [Fin.append_left, Fin.append_left]; exact (A.orderEmbOfFin rfl).strictMono (Fin.lt_def.mpr (Fin.lt_def.mp hj)))
        (fun j₂ _ ↦ by rw [Fin.append_left, Fin.append_right]; exact hAB _ (Finset.orderEmbOfFin_mem A rfl i₁) _ (Finset.orderEmbOfFin_mem B rfl j₂)) j)
      (fun i₂ ↦ Fin.addCases (motive := fun j ↦ Fin.natAdd A.card i₂ < j → Fin.append _ _ _ < Fin.append _ _ j)
        (fun _ hj ↦ absurd (Fin.lt_def.mp hj) (by dsimp; omega))
        (fun j₂ hj ↦ by rw [Fin.append_right, Fin.append_right]; exact (B.orderEmbOfFin rfl).strictMono (Fin.lt_def.mpr (by have := Fin.lt_def.mp hj; dsimp at this; omega))) j) i
  have heq := Finset.orderEmbOfFin_unique (Finset.card_union_of_disjoint hdisj) hmem hmono
  funext k; rw [Set.powersetCard.ofFinEmbEquiv_symm_apply]; exact congrFun heq k

private lemma cast_basis_exteriorPower {n n₁ n₂ : ℕ} (h : n₁ = n₂) (S : Finset (Fin n)) (h₁ : S.card = n₁) :
    let b := Pi.basisFun K (Fin n)
    LinearEquiv.ofEq (⋀[K]^n₁ (Fin n → K)) (⋀[K]^n₂ (Fin n → K))
      (congrArg (fun k ↦ ⋀[K]^k (Fin n → K)) h) (b.exteriorPower n₁ ⟨S, h₁⟩) =
      b.exteriorPower n₂ ⟨S, h₁.trans h⟩ := by
  subst h; rfl

section PDIndex

variable {p d : ℕ}

private def pdRow (z : Fin (p * d)) : Fin p := ⟨z.1 / d, Nat.div_lt_of_lt_mul (mul_comm p d ▸ z.2)⟩
private def pdCol (hd : 0 < d) (z : Fin (p * d)) : Fin d := ⟨z.1 % d, Nat.mod_lt _ hd⟩
private def pdMkIdx (j : Fin p) (x : Fin d) : Fin (p * d) :=
  ⟨j.1 * d + x.1, by have h1 : (j.1 + 1) * d ≤ p * d := Nat.mul_le_mul_right d j.2; rw [Nat.add_mul, one_mul] at h1; omega⟩

private lemma pdRow_mkIdx (hd : 0 < d) (j : Fin p) (x : Fin d) : pdRow (pdMkIdx j x) = j := Fin.ext <| by
  change (j.1 * d + x.1) / d = j.1; rw [mul_comm, Nat.mul_add_div hd, Nat.div_eq_of_lt x.2, add_zero]
private lemma pdCol_mkIdx (hd : 0 < d) (j : Fin p) (x : Fin d) : pdCol hd (pdMkIdx j x) = x := Fin.ext <| by
  change (j.1 * d + x.1) % d = x.1; rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt x.2]
private lemma pdMkIdx_row_col (hd : 0 < d) (z : Fin (p * d)) : pdMkIdx (pdRow z) (pdCol hd z) = z := Fin.ext <| by
  change (z.1 / d) * d + z.1 % d = z.1; rw [mul_comm]; exact Nat.div_add_mod z.1 d

private def pdEmbed0 (hp : 0 < p) (x : Fin d) : Fin (p * d) := pdMkIdx ⟨0, hp⟩ x
private def pdShiftZ (hp : 0 < p) (hd : 0 < d) (z : Fin (p * d)) : Fin (p * d) :=
  pdMkIdx (cycPerm p hp (pdRow z)) (pdCol hd z)

private lemma pdShiftZ_bijective (hp : 0 < p) (hd : 0 < d) :
    Function.Bijective (pdShiftZ (p := p) (d := d) hp hd) :=
  ⟨fun z₁ z₂ hEq ↦ by
    have hr := (cycPerm p hp).injective (by simpa [pdShiftZ, pdRow_mkIdx hd] using congrArg pdRow hEq)
    have hc : pdCol hd z₁ = pdCol hd z₂ := by simpa [pdShiftZ, pdCol_mkIdx hd] using congrArg (pdCol hd) hEq
    rw [← pdMkIdx_row_col hd z₁, ← pdMkIdx_row_col hd z₂, hr, hc],
   fun w ↦ ⟨pdMkIdx ((cycPerm p hp).symm (pdRow w)) (pdCol hd w), by
    simp [pdShiftZ, pdRow_mkIdx hd, pdCol_mkIdx hd, pdMkIdx_row_col hd]⟩⟩

private lemma pdShiftZ_lo (hp : 0 < p) (hd : 0 < d) (z : Fin (p * d)) (hlo : z.1 < (p - 1) * d) :
    pdShiftZ hp hd z = ⟨z.1 + d, by
      have : (p - 1) * d + d = p * d := by rw [← Nat.add_one_mul, Nat.sub_add_cancel hp]
      omega⟩ := by
  have hrow_lt : (pdRow z).1 < p - 1 := Nat.div_lt_of_lt_mul (mul_comm (p - 1) d ▸ hlo)
  apply Fin.ext; change ((pdRow z).1 + 1) % p * d + (pdCol hd z).1 = z.1 + d
  rw [Nat.mod_eq_of_lt (by omega), Nat.add_mul, one_mul]
  have hrc : (pdRow z).1 * d + (pdCol hd z).1 = z.1 := congrArg Fin.val (pdMkIdx_row_col hd z); omega

private def pdSlice (hd : 0 < d) (s : Finset (Fin (p * d))) (j : Fin p) : Finset (Fin d) :=
  (s.filter fun z ↦ pdRow z = j).image (pdCol hd)

private lemma pdSlice_card (hd : 0 < d) (s : Finset (Fin (p * d))) (j : Fin p) :
    (pdSlice hd s j).card = (s.filter fun z ↦ pdRow z = j).card :=
  Finset.card_image_of_injOn fun z₁ hz₁ z₂ hz₂ hc ↦ by
    rw [← pdMkIdx_row_col hd z₁, ← pdMkIdx_row_col hd z₂,
      (Finset.mem_filter.mp hz₁).2, (Finset.mem_filter.mp hz₂).2, hc]

private lemma pdSlice_card_sum (hd : 0 < d) (s : Finset (Fin (p * d))) :
    ∑ j : Fin p, (pdSlice hd s j).card = s.card := by
  rw [Finset.sum_congr rfl fun j _ ↦ pdSlice_card hd s j]
  exact (Finset.card_eq_sum_card_fiberwise fun z _ ↦ Finset.mem_univ (pdRow z)).symm

private lemma pdRow_eq_last_iff (hp : 0 < p) (hd : 0 < d) (z : Fin (p * d)) :
    pdRow z = ⟨p - 1, Nat.sub_lt hp Nat.one_pos⟩ ↔ ¬ (z.1 < (p - 1) * d) :=
  ⟨fun hr hlt ↦ lt_irrefl _ (hr ▸ Nat.div_lt_of_lt_mul (mul_comm (p - 1) d ▸ hlt)),
   fun hnot ↦ Fin.ext <| by
     have hge : p - 1 ≤ z.1 / d := (Nat.le_div_iff_mul_le hd).mpr (by omega)
     have hlt : z.1 / d < p := (pdRow z).2; change z.1 / d = p - 1; omega⟩

private def pdEquiv (K : Type*) [Field K] (p d : ℕ) (hd : 0 < d) :
    (Fin p → Fin d → K) ≃ₗ[K] (Fin (p * d) → K) where
  toFun v z := v (pdRow z) (pdCol hd z)
  invFun w j x := w (pdMkIdx j x)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := funext fun _ ↦ funext fun _ ↦ by simp [pdRow_mkIdx hd, pdCol_mkIdx hd]
  right_inv _ := funext fun _ ↦ by simp [pdMkIdx_row_col hd]

private def pdOp (K : Type*) [Field K] (p : ℕ) [Fact p.Prime] {d : ℕ} (hd : 0 < d)
    (h : Module.End K (Fin d → K)) : Module.End K (Fin (p * d) → K) :=
  (pdEquiv K p d hd).toLinearMap.comp ((cyclicIndOp K p h).comp (pdEquiv K p d hd).symm.toLinearMap)

private def pdIota0 (K : Type*) [Field K] (p d : ℕ) (hd : 0 < d) :
    (Fin d → K) →ₗ[K] (Fin (p * d) → K) where
  toFun v z := if (pdRow z).1 = 0 then v (pdCol hd z) else 0
  map_add' _ _ := funext fun z ↦ by by_cases h0 : (pdRow z).1 = 0 <;> simp [h0]
  map_smul' _ _ := funext fun z ↦ by by_cases h0 : (pdRow z).1 = 0 <;> simp [h0]

private lemma pdIota0_single (p d : ℕ) (hp : 0 < p) (hd : 0 < d) (x : Fin d) :
    pdIota0 K p d hd (Pi.basisFun K (Fin d) x) = Pi.basisFun K (Fin (p * d)) (pdEmbed0 hp x) := by
  funext z; simp only [Pi.basisFun_apply]
  change (if (pdRow z).1 = 0 then Pi.single (M := fun _ ↦ K) x (1 : K) (pdCol hd z) else 0) =
    Pi.single (M := fun _ ↦ K) (pdMkIdx ⟨0, hp⟩ x) (1 : K) z
  by_cases h0 : (pdRow z).1 = 0
  · simp only [h0, ↓reduceIte, Pi.single_apply]
    have hiff : pdCol hd z = x ↔ z = pdMkIdx ⟨0, hp⟩ x :=
      ⟨fun hx ↦ by rw [← pdMkIdx_row_col hd z, hx]; congr 1; exact Fin.ext h0, fun h ↦ h ▸ pdCol_mkIdx hd _ _⟩
    simp [hiff]
  · simp only [h0, ↓reduceIte]
    rw [Pi.single_eq_of_ne (fun hEq ↦ h0 (by rw [hEq, pdRow_mkIdx hd]))]

private lemma pdOp_basis_lo (p : ℕ) [Fact p.Prime] {d : ℕ} (hd : 0 < d)
    (h : Module.End K (Fin d → K)) (z : Fin (p * d)) (hlo : z.1 < (p - 1) * d) :
    pdOp K p hd h (Pi.basisFun K (Fin (p * d)) z) =
      Pi.basisFun K (Fin (p * d)) (pdShiftZ (Fact.out : p.Prime).pos hd z) := by
  have hp : p.Prime := Fact.out
  rw [pdShiftZ_lo hp.pos hd z hlo]
  funext w
  simp only [Pi.basisFun_apply, pdOp, pdEquiv, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.coe_mk, LinearEquiv.coe_symm_mk, cyclicIndOp_apply]
  by_cases h0 : (pdRow w).1 = 0
  · simp only [h0, ↓reduceDIte]
    have hzero : (fun y : Fin d ↦ Pi.single (M := fun _ ↦ K) z (1 : K)
        (pdMkIdx ⟨p - 1, Nat.sub_lt hp.pos Nat.one_pos⟩ y)) = 0 := funext fun y ↦
      Pi.single_eq_of_ne (M := fun _ ↦ K) (fun hEq ↦ by have := congrArg Fin.val hEq; dsimp [pdMkIdx] at this; omega) 1
    rw [hzero, map_zero, Pi.zero_apply]
    refine (Pi.single_eq_of_ne (M := fun _ ↦ K) (fun hEq ↦ ?_) 1).symm
    have hw1 : w.1 = z.1 + d := congrArg Fin.val hEq
    have : 1 ≤ w.1 / d := by rw [hw1]; exact (Nat.le_div_iff_mul_le hd).mpr (by omega)
    exact absurd h0 (by change w.1 / d ≠ 0; omega)
  · simp only [h0, ↓reduceDIte, Pi.single_apply]
    have hiff : pdMkIdx ⟨(pdRow w).1 - 1, by omega⟩ (pdCol hd w) = z ↔
        w = ⟨z.1 + d, by have : (p - 1) * d + d = p * d := by rw [← Nat.add_one_mul, Nat.sub_add_cancel hp.one_le]; omega⟩ :=
      ⟨fun hEq ↦ by
        have hval : ((pdRow w).1 - 1) * d + (pdCol hd w).1 = z.1 := congrArg Fin.val hEq
        have hrw : (pdRow w).1 * d + (pdCol hd w).1 = w.1 := congrArg Fin.val (pdMkIdx_row_col hd w)
        have hsub : ((pdRow w).1 - 1) * d + d = (pdRow w).1 * d := by rw [← Nat.add_one_mul, Nat.sub_add_cancel (by omega)]
        exact Fin.ext (by dsimp; omega),
       fun hEq ↦ by
        have hval : w.1 = z.1 + d := congrArg Fin.val hEq
        have hdiv : (pdRow w).1 = (pdRow z).1 + 1 := by change w.1 / d = z.1 / d + 1; rw [hval, Nat.add_div_right _ hd]
        have hmod : (pdCol hd w).1 = (pdCol hd z).1 := by change w.1 % d = z.1 % d; rw [hval, Nat.add_mod_right]
        apply Fin.ext; change ((pdRow w).1 - 1) * d + (pdCol hd w).1 = z.1
        rw [hdiv, Nat.add_sub_cancel, hmod]; exact congrArg Fin.val (pdMkIdx_row_col hd z)⟩
    simp [hiff]

private lemma pdOp_basis_hi (p : ℕ) [Fact p.Prime] {d : ℕ} (hd : 0 < d)
    (h : Module.End K (Fin d → K)) (x : Fin d) :
    pdOp K p hd h (Pi.basisFun K (Fin (p * d))
        (pdMkIdx ⟨p - 1, Nat.sub_lt (Fact.out : p.Prime).pos Nat.one_pos⟩ x)) =
      pdIota0 K p d hd (h (Pi.basisFun K (Fin d) x)) := by
  have hp : p.Prime := Fact.out
  funext w
  simp only [Pi.basisFun_apply, pdOp, pdEquiv, pdIota0, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.coe_mk, LinearEquiv.coe_symm_mk, LinearMap.coe_mk, AddHom.coe_mk, cyclicIndOp_apply]
  by_cases h0 : (pdRow w).1 = 0
  · simp only [h0, ↓reduceDIte, ↓reduceIte]
    refine congrFun (congrArg h (funext fun y ↦ ?_)) (pdCol hd w)
    simp only [Pi.single_apply]
    have hiff : pdMkIdx ⟨p - 1, Nat.sub_lt hp.pos Nat.one_pos⟩ y =
        pdMkIdx ⟨p - 1, Nat.sub_lt hp.pos Nat.one_pos⟩ x ↔ y = x :=
      ⟨fun hEq ↦ by have := congrArg (pdCol hd) hEq; rwa [pdCol_mkIdx, pdCol_mkIdx] at this, fun h ↦ h ▸ rfl⟩
    simp [hiff]
  · simp only [h0, ↓reduceDIte, ↓reduceIte]
    refine Pi.single_eq_of_ne (M := fun _ ↦ K) (fun hEq ↦ ?_) 1
    have hr := congrArg Fin.val (congrArg pdRow hEq)
    rw [pdRow_mkIdx hd, pdRow_mkIdx hd] at hr; dsimp at hr; have := (pdRow w).2; omega

private lemma pdJoin_card (hp : 0 < p) (hd : 0 < d) {a : ℕ}
    (s : Set.powersetCard (Fin (p * d)) a)
    (r : Set.powersetCard (Fin d) (pdSlice hd s.1 ⟨p - 1, Nat.sub_lt hp Nat.one_pos⟩).card) :
    (r.1.image (pdEmbed0 hp) ∪ (s.1.filter fun z ↦ z.1 < (p - 1) * d).image (pdShiftZ hp hd)).card = a := by
  have hdisj : Disjoint (r.1.image (pdEmbed0 hp))
      ((s.1.filter fun z ↦ z.1 < (p - 1) * d).image (pdShiftZ hp hd)) := Finset.disjoint_left.mpr fun w hw1 hw2 ↦ by
    rcases Finset.mem_image.mp hw1 with ⟨x, _, rfl⟩
    rcases Finset.mem_image.mp hw2 with ⟨z, hz, hEq⟩
    rw [pdShiftZ_lo hp hd z (Finset.mem_filter.mp hz).2] at hEq
    have := congrArg Fin.val hEq; change z.1 + d = 0 * d + x.1 at this; omega
  rw [Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ (fun x₁ x₂ hEq ↦ by have := congrArg (pdCol hd) hEq; rwa [pdEmbed0, pdEmbed0, pdCol_mkIdx, pdCol_mkIdx] at this),
    Finset.card_image_of_injective _ (pdShiftZ_bijective hp hd).1, r.2, pdSlice_card]
  have hhi : (s.1.filter fun z ↦ pdRow z = ⟨p - 1, Nat.sub_lt hp Nat.one_pos⟩) =
      s.1.filter fun z ↦ ¬ (z.1 < (p - 1) * d) := by
    ext z; simp only [Finset.mem_filter, and_congr_right_iff]; intro _; exact pdRow_eq_last_iff hp hd z
  rw [hhi, add_comm, Finset.card_filter_add_card_filter_not, s.2]

private lemma extMap_pdOp_basis_lo_act (p : ℕ) [Fact p.Prime] {d : ℕ} (hd : 0 < d)
    (h : Module.End K (Fin d → K)) (sLo : Finset (Fin (p * d)))
    (hsLo : ∀ z ∈ sLo, z.1 < (p - 1) * d) :
    let hp : 0 < p := (Fact.out : p.Prime).pos
    let bPD := Pi.basisFun K (Fin (p * d))
    extMap sLo.card (pdOp K p hd h) (bPD.exteriorPower sLo.card ⟨sLo, rfl⟩) =
      bPD.exteriorPower sLo.card ⟨sLo.image (pdShiftZ hp hd),
        Finset.card_image_of_injective sLo (pdShiftZ_bijective hp hd).1⟩ := by
  have hp : p.Prime := Fact.out
  dsimp only; let bPD := Pi.basisFun K (Fin (p * d))
  rw [exteriorPower.basis_apply, exteriorPower.basis_apply, exteriorPower.ιMulti_family,
    exteriorPower.ιMulti_family, extMap, exteriorPower.map_apply_ιMulti]
  have hcomp : pdOp K p hd h ∘ (bPD ∘ Set.powersetCard.ofFinEmbEquiv.symm ⟨sLo, rfl⟩) =
      bPD ∘ (pdShiftZ hp.pos hd ∘ sLo.orderEmbOfFin rfl) := funext fun i ↦ by
    simp only [Function.comp_apply, Set.powersetCard.ofFinEmbEquiv_symm_apply]
    exact pdOp_basis_lo p hd h _ (hsLo _ (Finset.orderEmbOfFin_mem sLo rfl i))
  rw [hcomp]
  have hmono : StrictMono (pdShiftZ hp.pos hd ∘ sLo.orderEmbOfFin rfl) := fun i j hij ↦ by
    have hlt := (sLo.orderEmbOfFin rfl).strictMono hij
    change pdShiftZ hp.pos hd _ < pdShiftZ hp.pos hd _
    rw [pdShiftZ_lo hp.pos hd _ (hsLo _ (Finset.orderEmbOfFin_mem sLo rfl i)),
      pdShiftZ_lo hp.pos hd _ (hsLo _ (Finset.orderEmbOfFin_mem sLo rfl j))]
    exact Fin.lt_def.mpr (by dsimp; have := Fin.lt_def.mp hlt; omega)
  have heq := Finset.orderEmbOfFin_unique (Finset.card_image_of_injective sLo (pdShiftZ_bijective hp.pos hd).1)
    (fun i ↦ Finset.mem_image_of_mem _ (Finset.orderEmbOfFin_mem sLo rfl i)) hmono
  congr 1; funext i; rw [Set.powersetCard.ofFinEmbEquiv_symm_apply]; exact congrArg bPD (congrFun heq i)

private lemma extMap_pdOp_basis_hi_act (p : ℕ) [Fact p.Prime] {d : ℕ} (hd : 0 < d)
    (h : Module.End K (Fin d → K)) (s : Finset (Fin (p * d))) :
    let hp : 0 < p := (Fact.out : p.Prime).pos
    let bPD := Pi.basisFun K (Fin (p * d))
    let sHi := s.filter fun z ↦ ¬ (z.1 < (p - 1) * d)
    let sLast := pdSlice hd s ⟨p - 1, Nat.sub_lt hp Nat.one_pos⟩
    have hcard : sLast.card = sHi.card := by
      rw [pdSlice_card]; congr 1; ext z; simp only [sHi, Finset.mem_filter, and_congr_right_iff]
      intro _; exact pdRow_eq_last_iff hp hd z
    extMap sHi.card (pdOp K p hd h) (bPD.exteriorPower sHi.card ⟨sHi, rfl⟩) =
      LinearEquiv.ofEq (⋀[K]^sLast.card (Fin (p * d) → K)) (⋀[K]^sHi.card (Fin (p * d) → K))
        (congrArg (fun k ↦ ⋀[K]^k _) hcard)
        (∑ r : Set.powersetCard (Fin d) sLast.card,
          extBasisOp sLast.card h (Pi.single ⟨sLast, rfl⟩ 1) r •
            bPD.exteriorPower sLast.card ⟨r.1.image (pdEmbed0 hp), by
              rw [Finset.card_image_of_injective _ (fun x₁ x₂ hEq ↦ by
                have := congrArg (pdCol hd) hEq; rwa [pdEmbed0, pdEmbed0, pdCol_mkIdx, pdCol_mkIdx] at this), r.2]⟩) := by
  have hp : p.Prime := Fact.out
  intro _ bPD sHi sLast hcard
  let bD := Pi.basisFun K (Fin d)
  have hsHi_eq : sHi = s.filter fun z ↦ pdRow z = ⟨p - 1, Nat.sub_lt hp.pos Nat.one_pos⟩ := by
    ext z; simp only [sHi, Finset.mem_filter, and_congr_right_iff]; intro _; exact (pdRow_eq_last_iff hp.pos hd z).symm
  have hcard_emb : ∀ r : Set.powersetCard (Fin d) sLast.card, (r.1.image (pdEmbed0 hp.pos)).card = sLast.card := fun r ↦ by
    rw [Finset.card_image_of_injective _ (fun x₁ x₂ hEq ↦ by
      have := congrArg (pdCol hd) hEq; rwa [pdEmbed0, pdEmbed0, pdCol_mkIdx, pdCol_mkIdx] at this), r.2]
  have hι₀_basis : ∀ r : Set.powersetCard (Fin d) sLast.card,
      exteriorPower.map sLast.card (pdIota0 K p d hd) (bD.exteriorPower sLast.card r) =
      bPD.exteriorPower sLast.card ⟨r.1.image (pdEmbed0 hp.pos), hcard_emb r⟩ := fun r ↦ by
    rw [exteriorPower.basis_apply, exteriorPower.basis_apply, exteriorPower.ιMulti_family,
      exteriorPower.ιMulti_family, exteriorPower.map_apply_ιMulti]
    have hcomp : pdIota0 K p d hd ∘ (bD ∘ Set.powersetCard.ofFinEmbEquiv.symm r) =
        bPD ∘ (pdEmbed0 hp.pos ∘ r.1.orderEmbOfFin r.2) := funext fun i ↦ by
      simp only [Function.comp_apply, Set.powersetCard.ofFinEmbEquiv_symm_apply]; exact pdIota0_single p d hp.pos hd _
    rw [hcomp]
    have hmono : StrictMono (pdEmbed0 hp.pos ∘ r.1.orderEmbOfFin r.2) := fun i j hij ↦
      Fin.lt_def.mpr (by dsimp [pdEmbed0, pdMkIdx]; have := Fin.lt_def.mp ((r.1.orderEmbOfFin r.2).strictMono hij); omega)
    have heq := Finset.orderEmbOfFin_unique (hcard_emb r)
      (fun i ↦ Finset.mem_image_of_mem _ (Finset.orderEmbOfFin_mem r.1 r.2 i)) hmono
    congr 1; funext i; rw [Set.powersetCard.ofFinEmbEquiv_symm_apply]; exact congrArg bPD (congrFun heq i)
  have hexp_h : extMap sLast.card h (bD.exteriorPower sLast.card ⟨sLast, rfl⟩) =
      ∑ r : Set.powersetCard (Fin d) sLast.card,
        extBasisOp sLast.card h (Pi.single ⟨sLast, rfl⟩ 1) r • bD.exteriorPower sLast.card r := by
    let B := bD.exteriorPower sLast.card
    conv_lhs => rw [(B.sum_repr (extMap sLast.card h (B ⟨sLast, rfl⟩))).symm]
    refine Finset.sum_congr rfl fun r _ ↦ ?_; congr 1
    have hsymm : B.equivFun.symm (Pi.single ⟨sLast, rfl⟩ (1 : K)) = B ⟨sLast, rfl⟩ :=
      B.equivFun.injective (by rw [LinearEquiv.apply_symm_apply]; funext t; simp [Pi.single_apply, eq_comm])
    change B.equivFun (extMap sLast.card h (B ⟨sLast, rfl⟩)) r =
      B.equivFun (extMap sLast.card h (B.equivFun.symm (Pi.single ⟨sLast, rfl⟩ 1))) r
    rw [hsymm]
  have hsum_map : exteriorPower.map sLast.card (pdIota0 K p d hd)
      (extMap sLast.card h (bD.exteriorPower sLast.card ⟨sLast, rfl⟩)) =
      ∑ r : Set.powersetCard (Fin d) sLast.card,
        extBasisOp sLast.card h (Pi.single ⟨sLast, rfl⟩ 1) r •
          bPD.exteriorPower sLast.card ⟨r.1.image (pdEmbed0 hp.pos), hcard_emb r⟩ := by
    rw [hexp_h, map_sum]; exact Finset.sum_congr rfl fun r _ ↦ by rw [map_smul, hι₀_basis r]
  rw [← hsum_map, (cast_basis_exteriorPower hcard sHi hcard.symm).symm, extMap_ofEq hcard]
  congr 1
  rw [exteriorPower.basis_apply, exteriorPower.basis_apply, exteriorPower.ιMulti_family,
    exteriorPower.ιMulti_family, extMap, extMap, exteriorPower.map_apply_ιMulti,
    exteriorPower.map_apply_ιMulti, exteriorPower.map_apply_ιMulti]
  congr 1
  have hmk_last : sHi.orderEmbOfFin hcard.symm =
      (fun x : Fin d ↦ pdMkIdx ⟨p - 1, Nat.sub_lt hp.pos Nat.one_pos⟩ x) ∘ sLast.orderEmbOfFin rfl := by
    symm
    refine Finset.orderEmbOfFin_unique hcard.symm (fun i ↦ ?_) (fun i j hij ↦
      Fin.lt_def.mpr (by dsimp [pdMkIdx]; have := Fin.lt_def.mp ((sLast.orderEmbOfFin rfl).strictMono hij); omega))
    rcases Finset.mem_image.mp (Finset.orderEmbOfFin_mem sLast rfl i) with ⟨z, hz, hcol⟩
    have hz_hi : z ∈ sHi := by rwa [hsHi_eq]
    have hmk : pdMkIdx ⟨p - 1, Nat.sub_lt hp.pos Nat.one_pos⟩ (sLast.orderEmbOfFin rfl i) = z := by
      rw [← hcol, ← (Finset.mem_filter.mp hz).2, pdMkIdx_row_col hd z]
    simpa [Function.comp_apply, hmk] using hz_hi
  funext i; simp only [Function.comp_apply, Set.powersetCard.ofFinEmbEquiv_symm_apply]
  rw [congrFun hmk_last i, Function.comp_apply, pdOp_basis_hi]

private lemma extMap_pdOp_basis_act (p : ℕ) [Fact p.Prime] {d : ℕ} (hd : 0 < d)
    (h : Module.End K (Fin d → K)) (a : ℕ) (s : Set.powersetCard (Fin (p * d)) a) :
    let hp : 0 < p := (Fact.out : p.Prime).pos
    let Ba := (Pi.basisFun K (Fin (p * d))).exteriorPower a
    let sLo := s.1.filter fun z ↦ z.1 < (p - 1) * d
    let sLast := pdSlice hd s.1 ⟨p - 1, Nat.sub_lt hp Nat.one_pos⟩
    extMap a (pdOp K p hd h) (Ba s) =
      ((-1 : K) ^ (sLast.card * sLo.card)) •
        ∑ r : Set.powersetCard (Fin d) sLast.card,
          extBasisOp sLast.card h (Pi.single ⟨sLast, rfl⟩ 1) r •
            Ba ⟨r.1.image (pdEmbed0 hp) ∪ sLo.image (pdShiftZ hp hd), pdJoin_card hp hd s r⟩ := by
  have hp : p.Prime := Fact.out
  dsimp only
  let bPD := Pi.basisFun K (Fin (p * d))
  let sLo := s.1.filter fun z ↦ z.1 < (p - 1) * d
  let sHi := s.1.filter fun z ↦ ¬ (z.1 < (p - 1) * d)
  let sLast := pdSlice hd s.1 ⟨p - 1, Nat.sub_lt hp.pos Nat.one_pos⟩
  have hsLast_card : sLast.card = sHi.card := by
    rw [pdSlice_card]; congr 1; ext z; simp only [sHi, Finset.mem_filter, and_congr_right_iff]
    intro _; exact pdRow_eq_last_iff hp.pos hd z
  have hLoHi : ∀ x ∈ sLo, ∀ y ∈ sHi, x < y := fun x hx y hy ↦
    Fin.lt_def.mpr (by have := (Finset.mem_filter.mp hx).2; have := (Finset.mem_filter.mp hy).2; omega)
  have hcard_sum : sLo.card + sHi.card = a := by rw [Finset.card_filter_add_card_filter_not, s.2]
  have hsplit : bPD.exteriorPower a s =
      LinearEquiv.ofEq (⋀[K]^(sLo.card + sHi.card) (Fin (p * d) → K)) (⋀[K]^a (Fin (p * d) → K))
        (congrArg (fun k ↦ ⋀[K]^k _) hcard_sum)
        (exteriorPower.wedge K (Fin (p * d) → K) sLo.card sHi.card
          (bPD.exteriorPower sLo.card ⟨sLo, rfl⟩) (bPD.exteriorPower sHi.card ⟨sHi, rfl⟩)) := by
    rw [basis_exteriorPower_wedge_union sLo sHi hLoHi, cast_basis_exteriorPower hcard_sum]
    exact congrArg _ (Subtype.ext (Finset.filter_union_filter_not_eq _ s.1).symm)
  have hcast_trans : ∀ {n₁ n₂ n₃ : ℕ} (h₁ : n₁ = n₂) (h₂ : n₂ = n₃) (x : ⋀[K]^n₁ (Fin (p * d) → K)),
      LinearEquiv.ofEq (⋀[K]^n₂ _) (⋀[K]^n₃ _) (congrArg (fun k ↦ ⋀[K]^k _) h₂)
        (LinearEquiv.ofEq (⋀[K]^n₁ _) (⋀[K]^n₂ _) (congrArg (fun k ↦ ⋀[K]^k _) h₁) x) =
      LinearEquiv.ofEq (⋀[K]^n₁ _) (⋀[K]^n₃ _) (congrArg (fun k ↦ ⋀[K]^k _) (h₁.trans h₂)) x := by
    rintro n₁ _ _ rfl rfl x; rfl
  have hwedge_castL : ∀ {n₁ n₂ m : ℕ} (h : n₁ = n₂) (x : ⋀[K]^n₁ (Fin (p * d) → K)) (y : ⋀[K]^m (Fin (p * d) → K)),
      exteriorPower.wedge K (Fin (p * d) → K) n₂ m
        (LinearEquiv.ofEq (⋀[K]^n₁ _) (⋀[K]^n₂ _) (congrArg (fun k ↦ ⋀[K]^k _) h) x) y =
      LinearEquiv.ofEq (⋀[K]^(n₁ + m) _) (⋀[K]^(n₂ + m) _) (congrArg (fun k ↦ ⋀[K]^k _) (congrArg (· + m) h))
        (exteriorPower.wedge K (Fin (p * d) → K) n₁ m x y) := by
    rintro n₁ _ _ rfl x y; rfl
  have hcast_pair : ∀ (A B : Finset (Fin (p * d))) (m₁ m₂ : ℕ) (hA : A.card = m₁) (hB : B.card = m₂)
      (hAB : ∀ x ∈ A, ∀ y ∈ B, x < y) (hsum : m₁ + m₂ = a),
      LinearEquiv.ofEq (⋀[K]^(m₁ + m₂) _) (⋀[K]^a _) (congrArg (fun k ↦ ⋀[K]^k _) hsum)
        (exteriorPower.wedge K (Fin (p * d) → K) m₁ m₂ (bPD.exteriorPower m₁ ⟨A, hA⟩) (bPD.exteriorPower m₂ ⟨B, hB⟩)) =
      bPD.exteriorPower a ⟨A ∪ B, by
        rw [Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun x hxA hxB ↦ lt_irrefl x (hAB x hxA x hxB)), hA, hB, hsum]⟩ := by
    rintro A B _ _ rfl rfl hAB hsum; rw [basis_exteriorPower_wedge_union A B hAB, cast_basis_exteriorPower hsum]
  rw [hsplit, extMap_ofEq hcard_sum, extMap_wedge,
    extMap_pdOp_basis_lo_act p hd h sLo (fun z hz ↦ (Finset.mem_filter.mp hz).2),
    extMap_pdOp_basis_hi_act p hd h s.1,
    wedge_comm_eq sHi.card sLo.card, map_smul, hcast_trans (add_comm sHi.card sLo.card) hcard_sum,
    hwedge_castL hsLast_card, hcast_trans (congrArg (· + sLo.card) hsLast_card) ((add_comm sHi.card sLo.card).trans hcard_sum),
    hsLast_card]
  congr 1; rw [map_sum, LinearMap.coe_sum, Finset.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [LinearMap.map_smul, LinearMap.smul_apply, map_smul]; congr 1
  refine hcast_pair _ _ sLast.card sLo.card _ (Finset.card_image_of_injective sLo (pdShiftZ_bijective hp.pos hd).1)
    (fun x hx y hy ↦ by
      rcases Finset.mem_image.mp hx with ⟨x₀, _, rfl⟩
      rcases Finset.mem_image.mp hy with ⟨z, hz, rfl⟩
      rw [pdShiftZ_lo hp.pos hd z (Finset.mem_filter.mp hz).2]
      exact Fin.lt_def.mpr (by dsimp [pdEmbed0, pdMkIdx]; omega)) (by omega)

private lemma pdSlice_join_eq (hp : 0 < p) (hd : 0 < d) {a : ℕ}
    (s : Set.powersetCard (Fin (p * d)) a)
    (r : Set.powersetCard (Fin d) (pdSlice hd s.1 ⟨p - 1, Nat.sub_lt hp Nat.one_pos⟩).card) (j : Fin p) :
    pdSlice hd (r.1.image (pdEmbed0 hp) ∪ (s.1.filter fun z ↦ z.1 < (p - 1) * d).image (pdShiftZ hp hd)) j =
      if j.1 = 0 then r.1 else pdSlice hd s.1 ((cycPerm p hp).symm j) := by
  let σ := cycPerm p hp
  by_cases hj0 : j.1 = 0
  · simp only [hj0, ↓reduceIte]
    ext x; simp only [pdSlice, Finset.mem_image, Finset.mem_filter]
    refine ⟨fun ⟨w, ⟨hw, hrw⟩, hx⟩ ↦ ?_, fun hx ↦
      ⟨pdEmbed0 hp x, ⟨Finset.mem_union_left _ (Finset.mem_image_of_mem _ hx), by rw [Fin.ext hj0]; exact pdRow_mkIdx hd _ _⟩,
        pdCol_mkIdx hd _ _⟩⟩
    subst hx; rcases Finset.mem_union.mp hw with hw1 | hw2
    · rcases Finset.mem_image.mp hw1 with ⟨x₀, hx₀, rfl⟩; rwa [pdEmbed0, pdCol_mkIdx]
    · rcases Finset.mem_image.mp hw2 with ⟨z, hz, rfl⟩
      rw [pdShiftZ_lo hp hd z (Finset.mem_filter.mp hz).2] at hrw
      have h1 : 1 ≤ (z.1 + d) / d := (Nat.le_div_iff_mul_le hd).mpr (by omega)
      have h0 : (z.1 + d) / d = 0 := (congrArg Fin.val hrw).trans hj0
      omega
  · simp only [hj0, ↓reduceIte]
    have hprev : (σ.symm j).1 = j.1 - 1 := by rw [cycPerm_symm_val hp, if_neg hj0]
    ext x; simp only [pdSlice, Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨w, ⟨hw, hrw⟩, rfl⟩
      rcases Finset.mem_union.mp hw with hw1 | hw2
      · rcases Finset.mem_image.mp hw1 with ⟨x₀, _, rfl⟩
        exact absurd (hrw ▸ congrArg Fin.val (pdRow_mkIdx hd ⟨0, hp⟩ x₀)) hj0
      · rcases Finset.mem_image.mp hw2 with ⟨z, hz, rfl⟩
        refine ⟨z, ⟨(Finset.mem_filter.mp hz).1, σ.injective ?_⟩, (pdCol_mkIdx hd _ _).symm⟩
        rw [Equiv.apply_symm_apply, ← hrw]; exact (pdRow_mkIdx hd _ _).symm
    · rintro ⟨z, ⟨hz, hrz⟩, rfl⟩
      have hlo : z.1 < (p - 1) * d := by
        have hlt : (pdRow z).1 < p - 1 := by rw [hrz, hprev]; omega
        have h1 : (pdRow z).1 * d + (pdCol hd z).1 = z.1 := congrArg Fin.val (pdMkIdx_row_col hd z)
        have h2 : ((pdRow z).1 + 1) * d ≤ (p - 1) * d := Nat.mul_le_mul_right d hlt
        rw [Nat.add_mul, one_mul] at h2; omega
      exact ⟨pdShiftZ hp hd z, ⟨Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hz, hlo⟩)),
        by rw [pdShiftZ, pdRow_mkIdx hd, hrz, Equiv.apply_symm_apply]⟩, pdCol_mkIdx hd _ _⟩

private lemma pdExtOp_deg_shift (p : ℕ) [Fact p.Prime] {d : ℕ} (hd : 0 < d)
    (h : Module.End K (Fin d → K)) (a : ℕ) (s t : Set.powersetCard (Fin (p * d)) a)
    (hnz : extBasisOp a (pdOp K p hd h) (Pi.single s 1) t ≠ 0) :
    (fun j : Fin p ↦ (pdSlice hd t.1 j).card) =
      (fun j : Fin p ↦ (pdSlice hd s.1 j).card) ∘ (cycPerm p (Fact.out : p.Prime).pos).symm := by
  have hp : p.Prime := Fact.out
  let σ := cycPerm p hp.pos
  let Ba := (Pi.basisFun K (Fin (p * d))).exteriorPower a
  have hsymm : Ba.equivFun.symm (Pi.single s (1 : K)) = Ba s :=
    Ba.equivFun.injective (by rw [LinearEquiv.apply_symm_apply]; funext u; simp [Pi.single_apply, eq_comm])
  change Ba.equivFun (extMap a (pdOp K p hd h) (Ba.equivFun.symm (Pi.single s 1))) t ≠ 0 at hnz
  rw [hsymm, extMap_pdOp_basis_act p hd h a s, map_smul, Pi.smul_apply, smul_eq_mul] at hnz
  have hsum_nz := right_ne_zero_of_mul hnz
  rw [map_sum, Finset.sum_apply] at hsum_nz
  obtain ⟨r, _, hr_nz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum_nz
  rw [map_smul, Pi.smul_apply, smul_eq_mul] at hr_nz
  have hba_nz := right_ne_zero_of_mul hr_nz
  have ht_eq : t.1 = r.1.image (pdEmbed0 hp.pos) ∪
      (s.1.filter fun z : Fin (p * d) ↦ z.1 < (p - 1) * d).image (pdShiftZ hp.pos hd) := by
    by_contra hne
    let s' : Set.powersetCard (Fin (p * d)) a := ⟨_, pdJoin_card hp.pos hd s r⟩
    exact hba_nz (by simp [show s' ≠ t from fun hEq ↦ hne (congrArg Subtype.val hEq).symm])
  funext j
  change (pdSlice hd t.1 j).card = (pdSlice hd s.1 (σ.symm j)).card
  rw [ht_eq, pdSlice_join_eq hp.pos hd s r j]
  by_cases hj0 : j.1 = 0
  · simp only [hj0, ↓reduceIte]
    have hprev : σ.symm j = ⟨p - 1, Nat.sub_lt hp.pos Nat.one_pos⟩ := Fin.ext (by rw [cycPerm_symm_val hp.pos, if_pos hj0])
    rw [hprev]; exact r.2
  · simp only [hj0, ↓reduceIte]

private lemma pdExtOp_split_inIp (p : ℕ) [Fact p.Prime] [CharP K p] {d : ℕ} (hd : 0 < d)
    {h : Module.End K (Fin d → K)} (hh : IsUnipotent h) (a : ℕ) :
    let hp : 0 < p := (Fact.out : p.Prime).pos
    let isConst : Set.powersetCard (Fin (p * d)) a → Prop :=
      fun s ↦ ∀ j : Fin p, (pdSlice hd s.1 j).card = (pdSlice hd s.1 ⟨0, hp⟩).card
    let SConst := {s : Set.powersetCard (Fin (p * d)) a // isConst s}
    let uConst : Module.End K (SConst → K) :=
      { toFun := fun v t ↦ ∑ s : SConst, extBasisOp a (pdOp K p hd h) (Pi.single s.1 1) t.1 * v s
        map_add' := fun _ _ ↦ funext fun _ ↦ by simp [mul_add, Finset.sum_add_distrib]
        map_smul' := fun _ _ ↦ funext fun _ ↦ by
          simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring }
    SameModIp p (extMap a (cyclicIndOp K p h)) uConst := by
  classical
  have hp : p.Prime := Fact.out
  let σ := cycPerm p hp.pos
  let uPD := pdOp K p hd h
  let Ea := extBasisOp a uPD
  let deg (s : Set.powersetCard (Fin (p * d)) a) (j : Fin p) : ℕ := (pdSlice hd s.1 j).card
  let isConst (s : Set.powersetCard (Fin (p * d)) a) : Prop := ∀ j : Fin p, deg s j = deg s ⟨0, hp.pos⟩
  let SConst := {s : Set.powersetCard (Fin (p * d)) a // isConst s}
  let SNonConst := {s : Set.powersetCard (Fin (p * d)) a // ¬ isConst s}
  let uConst : Module.End K (SConst → K) :=
    { toFun := fun v t ↦ ∑ s : SConst, Ea (Pi.single s.1 1) t.1 * v s
      map_add' := fun _ _ ↦ funext fun _ ↦ by simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ funext fun _ ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring }
  let uNonConst : Module.End K (SNonConst → K) :=
    { toFun := fun v t ↦ ∑ s : SNonConst, Ea (Pi.single s.1 1) t.1 * v s
      map_add' := fun _ _ ↦ funext fun _ ↦ by simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ funext fun _ ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring }
  let eSplit : (Set.powersetCard (Fin (p * d)) a → K) ≃ₗ[K] ((SConst → K) × (SNonConst → K)) :=
    { toFun := fun v ↦ (fun s ↦ v s.1, fun s ↦ v s.1)
      invFun := fun w s ↦ if hc : isConst s then w.1 ⟨s, hc⟩ else w.2 ⟨s, hc⟩
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
      left_inv := fun _ ↦ funext fun s ↦ by by_cases hc : isConst s <;> simp [hc]
      right_inv := fun _ ↦ Prod.ext (funext fun ⟨_, hc⟩ ↦ by simp [hc]) (funext fun ⟨_, hc⟩ ↦ by simp [hc]) }
  have hconst_iff : ∀ s t, deg t = deg s ∘ σ.symm → (isConst t ↔ isConst s) := fun s t hEq ↦
    ⟨fun ht j ↦ by
       have h1 := ht (σ j); have h2 := ht (σ ⟨0, hp.pos⟩)
       rw [hEq, Function.comp_apply, Equiv.symm_apply_apply] at h1 h2; exact h1.trans h2.symm,
     fun hs j ↦ by rw [hEq, Function.comp_apply, Function.comp_apply, hs (σ.symm j), hs (σ.symm ⟨0, hp.pos⟩)]⟩
  have hexp_Ea : ∀ v t, Ea v t = ∑ s, Ea (Pi.single s 1) t * v s := fun v t ↦ by
    have hv : v = ∑ s, v s • Pi.single s (1 : K) := funext fun u ↦ by simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hv, map_sum]
    simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  have hsplit_conj : ∀ v, eSplit (Ea v) = LinearMap.prodMap uConst uNonConst (eSplit v) := fun v ↦
    Prod.ext (funext fun t ↦ by
      change Ea v t.1 = ∑ s : SConst, Ea (Pi.single s.1 1) t.1 * v s.1
      rw [hexp_Ea]; symm; rw [sum_subtype_eq_sum_filter isConst, Finset.sum_filter]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      split_ifs with hc
      · rfl
      · by_cases hnz : Ea (Pi.single s 1) t.1 = 0
        · simp [hnz]
        · exact absurd ((hconst_iff s t.1 (pdExtOp_deg_shift p hd h a s t.1 hnz)).mp t.2) hc)
    (funext fun t ↦ by
      change Ea v t.1 = ∑ s : SNonConst, Ea (Pi.single s.1 1) t.1 * v s.1
      rw [hexp_Ea]; symm; rw [sum_subtype_eq_sum_filter (fun s ↦ ¬ isConst s), Finset.sum_filter]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      split_ifs with hc
      · by_cases hnz : Ea (Pi.single s 1) t.1 = 0
        · simp [hnz]
        · exact absurd ((hconst_iff s t.1 (pdExtOp_deg_shift p hd h a s t.1 hnz)).mpr hc) t.2
      · rfl)
  have huPD_conj : ∀ v, pdEquiv K p d hd (cyclicIndOp K p h v) = uPD (pdEquiv K p d hd v) := fun v ↦ by
    simp [uPD, pdOp]
  have hBa := (Pi.basisFun K (Fin (p * d))).exteriorPower a
  have hBa_conj : ∀ x, hBa.equivFun (extMap a uPD x) = Ea (hBa.equivFun x) := fun x ↦ by
    simp only [Ea, extBasisOp, hBa, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
  have huNC_unip : IsUnipotent uNonConst :=
    isUnipotent_prodMap_right (isUnipotent_conj eSplit hsplit_conj
      (isUnipotent_conj hBa.equivFun hBa_conj (isUnipotent_extMap (isUnipotent_conj (pdEquiv K p d hd) huPD_conj
        (isUnipotent_cyclicIndOp p hh)) a)))
  let eShiftZ : Equiv.Perm (Fin (p * d)) := Equiv.ofBijective (pdShiftZ hp.pos hd) (pdShiftZ_bijective hp.pos hd)
  let shiftS (s : Set.powersetCard (Fin (p * d)) a) : Set.powersetCard (Fin (p * d)) a :=
    ⟨s.1.image eShiftZ, by rw [Finset.card_image_of_injective _ eShiftZ.injective, s.2]⟩
  have hdeg_shiftS : ∀ s, deg (shiftS s) = deg s ∘ σ.symm := fun s ↦ funext fun j ↦ by
    change (pdSlice hd (s.1.image eShiftZ) j).card = (pdSlice hd s.1 (σ.symm j)).card
    congr 1; ext x; simp only [pdSlice, Finset.mem_image, Finset.mem_filter]
    refine ⟨fun ⟨w, ⟨⟨z, hz, hw⟩, hrw⟩, hx⟩ ↦ ?_, fun ⟨z, ⟨hz, hrz⟩, hx⟩ ↦ ?_⟩
    · subst hw hx
      exact ⟨z, ⟨hz, σ.injective (by rw [Equiv.apply_symm_apply, ← hrw]; exact (pdRow_mkIdx hd _ _).symm)⟩,
        (pdCol_mkIdx hd _ _).symm⟩
    · subst hx
      exact ⟨eShiftZ z, ⟨⟨z, hz, rfl⟩, by change pdRow (pdShiftZ hp.pos hd z) = j; rw [pdShiftZ, pdRow_mkIdx hd, hrz, Equiv.apply_symm_apply]⟩,
        pdCol_mkIdx hd _ _⟩
  let shiftNC : Equiv.Perm SNonConst :=
    { toFun := fun s ↦ ⟨shiftS s.1, fun hc ↦ s.2 ((hconst_iff _ _ (hdeg_shiftS s.1)).mp hc)⟩
      invFun := fun s ↦ ⟨⟨s.1.1.image eShiftZ.symm, by rw [Finset.card_image_of_injective _ eShiftZ.symm.injective, s.1.2]⟩,
        fun hc ↦ s.2 <| by
          have h1 : shiftS ⟨s.1.1.image eShiftZ.symm, by rw [Finset.card_image_of_injective _ eShiftZ.symm.injective, s.1.2]⟩ = s.1 :=
            Subtype.ext (by ext z; simp [shiftS, Finset.mem_image])
          exact (h1 ▸ (hconst_iff _ _ (hdeg_shiftS _)).mpr hc)⟩
      left_inv := fun s ↦ Subtype.ext (Subtype.ext (by ext z; simp [shiftS, Finset.mem_image]))
      right_inv := fun s ↦ Subtype.ext (Subtype.ext (by ext z; simp [shiftS, Finset.mem_image])) }
  let tag : SNonConst → {t : Fin p → Fin (a + 1) // ¬ ∀ j : Fin p, t j = t ⟨0, hp.pos⟩} := fun s ↦
    ⟨fun j ↦ ⟨deg s.1 j, by
      have hle : deg s.1 j ≤ ∑ i : Fin p, deg s.1 i := Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
      have hsum : ∑ i : Fin p, deg s.1 i = a := by simpa [deg, s.1.2] using pdSlice_card_sum hd s.1.1
      omega⟩, fun hEq ↦ s.2 fun j ↦ congrArg Fin.val (hEq j)⟩
  have huNC_inIp : InIp p uNonConst :=
    inIp_of_free_cyc_action p huNC_unip tag (nonConstPerm p (Fin (a + 1)))
      (nonConstPerm_pow_self p _) (nonConstPerm_free p _) shiftNC
      (fun x ↦ Subtype.ext (funext fun j ↦ Fin.ext (congrFun (hdeg_shiftS x.1) j)))
      (fun x y hnz ↦ by
        dsimp only [uNonConst, LinearMap.coe_mk, AddHom.coe_mk] at hnz
        rw [Finset.sum_eq_single x (fun s _ hs ↦ by rw [Pi.single_eq_of_ne hs, mul_zero]) (fun h ↦ absurd (Finset.mem_univ _) h),
          Pi.single_eq_same, mul_one] at hnz
        exact Subtype.ext (funext fun j ↦ Fin.ext (congrFun (pdExtOp_deg_shift p hd h a x.1 y.1 hnz) j)))
  intro c hc
  rw [blockCount_extMap_conj (pdEquiv K p d hd) huPD_conj a c, blockCount_conj _ _ hBa.equivFun hBa_conj c,
    blockCount_conj _ _ eSplit hsplit_conj c, blockCount_prodMap, huNC_inIp c hc, add_zero]

private lemma pdExtOp_const_conj_tenOp (p : ℕ) [Fact p.Prime] (hp_odd : Odd p) {d : ℕ} (hd : 0 < d)
    (h : Module.End K (Fin d → K)) (b : ℕ) :
    let hp : 0 < p := (Fact.out : p.Prime).pos
    let isConst : Set.powersetCard (Fin (p * d)) (p * b) → Prop :=
      fun s ↦ ∀ j : Fin p, (pdSlice hd s.1 j).card = (pdSlice hd s.1 ⟨0, hp⟩).card
    let SConst := {s : Set.powersetCard (Fin (p * d)) (p * b) // isConst s}
    let uConst : Module.End K (SConst → K) :=
      { toFun := fun v t ↦ ∑ s : SConst, extBasisOp (p * b) (pdOp K p hd h) (Pi.single s.1 1) t.1 * v s
        map_add' := fun _ _ ↦ funext fun _ ↦ by simp [mul_add, Finset.sum_add_distrib]
        map_smul' := fun _ _ ↦ funext fun _ ↦ by
          simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring }
    ∃ eConst : (SConst → K) ≃ₗ[K] ((Fin p → Set.powersetCard (Fin d) b) → K),
      ∀ v, eConst (uConst v) = tenOp K p (extBasisOp b h) (eConst v) := by
  classical
  have hp : p.Prime := Fact.out
  let σ := cycPerm p hp.pos
  let a := p * b
  let Ba := (Pi.basisFun K (Fin (p * d))).exteriorPower a
  let Ea := extBasisOp a (pdOp K p hd h)
  let isConst (s : Set.powersetCard (Fin (p * d)) a) : Prop :=
    ∀ j : Fin p, (pdSlice hd s.1 j).card = (pdSlice hd s.1 ⟨0, hp.pos⟩).card
  let SConst := {s : Set.powersetCard (Fin (p * d)) a // isConst s}
  have hdeg_b : ∀ (s : SConst) (j : Fin p), (pdSlice hd s.1.1 j).card = b := fun s j ↦ by
    have hsum : p * (pdSlice hd s.1.1 ⟨0, hp.pos⟩).card = p * b := by
      calc p * (pdSlice hd s.1.1 ⟨0, hp.pos⟩).card = ∑ _i : Fin p, (pdSlice hd s.1.1 ⟨0, hp.pos⟩).card := by simp
        _ = ∑ i : Fin p, (pdSlice hd s.1.1 i).card := Finset.sum_congr rfl fun i _ ↦ (s.2 i).symm
        _ = p * b := (pdSlice_card_sum hd s.1.1).trans s.1.2
    rw [s.2 j]; exact mul_left_cancel₀ hp.ne_zero hsum
  let toTuple (s : SConst) : Fin p → Set.powersetCard (Fin d) b := fun j ↦ ⟨pdSlice hd s.1.1 j, hdeg_b s j⟩
  let ofTupleSet (α : Fin p → Set.powersetCard (Fin d) b) : Finset (Fin (p * d)) :=
    Finset.univ.biUnion fun j : Fin p ↦ (α j).1.image (pdMkIdx j)
  have hof_slice : ∀ α j, pdSlice hd (ofTupleSet α) j = (α j).1 := fun α j ↦ by
    ext x; simp only [pdSlice, ofTupleSet, Finset.mem_image, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and]
    exact ⟨fun ⟨w, ⟨⟨i, ⟨y, hy, hw⟩⟩, hrw⟩, hx⟩ ↦ by
        subst hw hx; have hik : i = j := by rwa [pdRow_mkIdx hd] at hrw
        subst hik; rwa [pdCol_mkIdx hd],
      fun hx ↦ ⟨pdMkIdx j x, ⟨⟨j, ⟨x, hx, rfl⟩⟩, pdRow_mkIdx hd j x⟩, pdCol_mkIdx hd j x⟩⟩
  let ofTuple (α : Fin p → Set.powersetCard (Fin d) b) : SConst :=
    ⟨⟨ofTupleSet α, by
      rw [← pdSlice_card_sum hd, Finset.sum_congr rfl fun j _ ↦ by rw [hof_slice, (α j).2]]; simp⟩,
     fun j ↦ by change (pdSlice hd (ofTupleSet α) j).card = _; rw [hof_slice, hof_slice, (α j).2, (α ⟨0, hp.pos⟩).2]⟩
  have hof_to : ∀ s : SConst, ofTuple (toTuple s) = s := fun s ↦ Subtype.ext (Subtype.ext (by
    ext z; simp only [ofTuple, ofTupleSet, toTuple, pdSlice, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_filter]
    exact ⟨fun ⟨j, ⟨x, ⟨w, ⟨hw, hrw⟩, hcw⟩, hz⟩⟩ ↦ by subst hcw hz; rwa [← hrw, pdMkIdx_row_col hd],
      fun hz ↦ ⟨pdRow z, ⟨pdCol hd z, ⟨z, ⟨hz, rfl⟩, rfl⟩, pdMkIdx_row_col hd z⟩⟩⟩))
  have hto_of : ∀ α, toTuple (ofTuple α) = α := fun α ↦ funext fun j ↦ Subtype.ext (hof_slice α j)
  let eT : (Fin p → Set.powersetCard (Fin d) b) ≃ SConst := ⟨ofTuple, toTuple, hto_of, hof_to⟩
  let eConst : (SConst → K) ≃ₗ[K] ((Fin p → Set.powersetCard (Fin d) b) → K) :=
    { toFun := fun v α ↦ v (ofTuple α), invFun := fun w s ↦ w (toTuple s)
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
      left_inv := fun _ ↦ funext fun _ ↦ by dsimp only; rw [hof_to]
      right_inv := fun _ ↦ funext fun _ ↦ by dsimp only; rw [hto_of] }
  have hsign_one : ∀ s : SConst,
      (-1 : K) ^ ((pdSlice hd s.1.1 ⟨p - 1, Nat.sub_lt hp.pos Nat.one_pos⟩).card *
        (s.1.1.filter fun z ↦ z.1 < (p - 1) * d).card) = 1 := fun s ↦ by
    have hcl : (pdSlice hd s.1.1 ⟨p - 1, Nat.sub_lt hp.pos Nat.one_pos⟩).card = b := hdeg_b s _
    have hhi : (s.1.1.filter fun z ↦ ¬ (z.1 < (p - 1) * d)).card = b := by
      rw [← hcl, pdSlice_card]; congr 1; ext z; simp only [Finset.mem_filter, and_congr_right_iff]
      intro _; exact (pdRow_eq_last_iff hp.pos hd z).symm
    have htot := Finset.card_filter_add_card_filter_not (s := s.1.1) (p := fun z : Fin (p * d) ↦ z.1 < (p - 1) * d)
    have hp1 : (p - 1) * b + b = p * b := by rw [← Nat.add_one_mul, Nat.sub_add_cancel hp.one_le]
    have hlo : (s.1.1.filter fun z ↦ z.1 < (p - 1) * d).card = (p - 1) * b := by rw [hhi, s.1.2] at htot; omega
    rw [hcl, hlo]; rcases hp_odd with ⟨q, hq⟩
    exact (⟨b * (q * b), by rw [show p - 1 = 2 * q by omega]; ring⟩ : Even (b * ((p - 1) * b))).neg_one_pow
  have hmat : ∀ α β : Fin p → Set.powersetCard (Fin d) b,
      Ea (Pi.single (ofTuple α).1 1) (ofTuple β).1 = tenOp K p (extBasisOp b h) (Pi.single α 1) β := fun α β ↦ by
    rw [tenOp_single]
    have hsymm : Ba.equivFun.symm (Pi.single (ofTuple α).1 (1 : K)) = Ba (ofTuple α).1 :=
      Ba.equivFun.injective (by rw [LinearEquiv.apply_symm_apply]; funext u; simp [Pi.single_apply, eq_comm])
    change Ba.equivFun (extMap a (pdOp K p hd h) (Ba.equivFun.symm (Pi.single (ofTuple α).1 1))) (ofTuple β).1 = _
    rw [hsymm, extMap_pdOp_basis_act p hd h a (ofTuple α).1, hsign_one (ofTuple α), one_smul, map_sum, Finset.sum_apply]
    simp only [map_smul, Pi.smul_apply, smul_eq_mul]
    have hcard_eq : (pdSlice hd (ofTuple α).1.1 ⟨p - 1, Nat.sub_lt hp.pos Nat.one_pos⟩).card = b := hdeg_b (ofTuple α) _
    have hprev0 : σ.symm ⟨0, hp.pos⟩ = ⟨p - 1, Nat.sub_lt hp.pos Nat.one_pos⟩ :=
      Fin.ext (by rw [cycPerm_symm_val hp.pos, if_pos rfl])
    have hjoin_iff : ∀ r : Set.powersetCard (Fin d) (pdSlice hd (ofTuple α).1.1 ⟨p - 1, Nat.sub_lt hp.pos Nat.one_pos⟩).card,
        (r.1.image (pdEmbed0 hp.pos) ∪ ((ofTuple α).1.1.filter fun z ↦ z.1 < (p - 1) * d).image (pdShiftZ hp.pos hd)) = (ofTuple β).1.1 ↔
        (⟨r.1, r.2.trans hcard_eq⟩ : Set.powersetCard (Fin d) b) = β ⟨0, hp.pos⟩ ∧
          ∀ i : Fin p, i ≠ ⟨0, hp.pos⟩ → β i = α (σ.symm i) := fun r ↦
      ⟨fun hset ↦ by
         have hsl : ∀ j, pdSlice hd (ofTuple β).1.1 j = if j.1 = 0 then r.1 else pdSlice hd (ofTuple α).1.1 (σ.symm j) :=
           fun j ↦ by rw [← hset, pdSlice_join_eq hp.pos hd (ofTuple α).1 r j]
         exact ⟨Subtype.ext (by have h0 := hsl ⟨0, hp.pos⟩; simp only [↓reduceIte] at h0; dsimp only [ofTuple] at h0; rw [hof_slice] at h0; exact h0.symm),
           fun i hi ↦ Subtype.ext (by have hi' := hsl i; simp only [show i.1 ≠ 0 from fun h0 ↦ hi (Fin.ext h0), ↓reduceIte] at hi'; dsimp only [ofTuple] at hi'; rwa [hof_slice, hof_slice] at hi')⟩,
       fun ⟨hr0, hcond⟩ ↦ by
         have hmem : ∀ (A : Finset (Fin (p * d))) z, z ∈ A ↔ pdCol hd z ∈ pdSlice hd A (pdRow z) := fun A z ↦
           ⟨fun hz ↦ Finset.mem_image.mpr ⟨z, Finset.mem_filter.mpr ⟨hz, rfl⟩, rfl⟩,
            fun h ↦ by rcases Finset.mem_image.mp h with ⟨w, hw, hcw⟩; rw [← pdMkIdx_row_col hd z, ← hcw, ← (Finset.mem_filter.mp hw).2, pdMkIdx_row_col hd]; exact (Finset.mem_filter.mp hw).1⟩
         ext z; rw [hmem, hmem, pdSlice_join_eq hp.pos hd (ofTuple α).1 r (pdRow z)]; dsimp only [ofTuple]; rw [hof_slice]
         by_cases hj0 : (pdRow z).1 = 0
         · simp only [hj0, ↓reduceIte]; rw [Fin.ext hj0]; exact congrArg Subtype.val hr0
         · simp only [hj0, ↓reduceIte]; rw [hof_slice]; exact (congrArg Subtype.val (hcond (pdRow z) (fun h ↦ hj0 (congrArg Fin.val h)))).symm⟩
    have hsum_cast : ∀ (k : ℕ) (hk : k = b) (S : Finset (Fin d)) (hS : S.card = k)
        (F : Set.powersetCard (Fin d) k → K) (G : Set.powersetCard (Fin d) b → K),
        (∀ r, F r = G ⟨r.1, r.2.trans hk⟩) →
        ∑ r : Set.powersetCard (Fin d) k, extBasisOp k h (Pi.single ⟨S, hS⟩ 1) r * F r =
        ∑ r : Set.powersetCard (Fin d) b, extBasisOp b h (Pi.single ⟨S, hS.trans hk⟩ 1) r * G r := by
      rintro k rfl S hS F G hFG; exact Finset.sum_congr rfl fun r _ ↦ by rw [hFG r]
    rw [hsum_cast _ hcard_eq _ rfl _ (fun r ↦ if r = β ⟨0, hp.pos⟩ ∧ ∀ i : Fin p, i ≠ ⟨0, hp.pos⟩ → β i = α (σ.symm i) then 1 else 0)
      (fun r ↦ by
        let s' : Set.powersetCard (Fin (p * d)) a := ⟨_, pdJoin_card hp.pos hd (ofTuple α).1 r⟩
        change Ba.equivFun (Ba s') (ofTuple β).1 = _
        by_cases hEq : s' = (ofTuple β).1
        · rw [hEq, if_pos ((hjoin_iff r).mp (congrArg Subtype.val hEq))]; simp
        · rw [if_neg (fun hc ↦ hEq (Subtype.ext ((hjoin_iff r).mpr hc)))]; simp [hEq])]
    have hsLast_sub : (⟨pdSlice hd (ofTuple α).1.1 ⟨p - 1, Nat.sub_lt hp.pos Nat.one_pos⟩, hcard_eq⟩ : Set.powersetCard (Fin d) b) = α (σ.symm ⟨0, hp.pos⟩) :=
      Subtype.ext (by change pdSlice hd (ofTupleSet α) _ = _; rw [hprev0, hof_slice])
    rw [hsLast_sub]
    split_ifs with hcond
    · rw [Finset.sum_eq_single (β ⟨0, hp.pos⟩) (fun r _ hr ↦ by simp [hr]) (fun h ↦ absurd (Finset.mem_univ _) h)]
      simp [hcond]
    · exact Finset.sum_eq_zero fun r _ ↦ by simp [hcond]
  refine ⟨eConst, fun v ↦ funext fun β ↦ ?_⟩
  change ∑ s : SConst, Ea (Pi.single s.1 1) (ofTuple β).1 * v s =
    tenOp K p (extBasisOp b h) (fun α ↦ v (ofTuple α)) β
  rw [← Equiv.sum_comp eT, Finset.sum_congr rfl fun α _ ↦ by rw [hmat α β]]
  have hexp : ∀ w : (Fin p → Set.powersetCard (Fin d) b) → K,
      tenOp K p (extBasisOp b h) w β = ∑ α, tenOp K p (extBasisOp b h) (Pi.single α 1) β * w α := fun w ↦ by
    have hw : w = ∑ α, w α • Pi.single α (1 : K) := funext fun γ ↦ by simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hw, map_sum]
    simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  exact (hexp (fun α ↦ v (ofTuple α))).symm

end PDIndex

end PrivateHelpers

public section

variable {K : Type*} [Field K]

/-! ### 1. Exterior direct-summand retract and Lucas base-`p` closure -/

section WedgeSummandAndLucasClosure

/-- Simultaneous functorial exterior direct-summand retract: if `b ≤ a` and `(a.choose b : K) ≠ 0`,
then there exist `K`-linear maps `ι, π` with `π ∘ ι = id` intertwining `extMap a f` and
`extMap b f ⊗ extMap (a - b) f` for **every** `f : Module.End K M` simultaneously. -/
theorem wedge_retract_of_choose_ne_zero_forall {M : Type*} [AddCommGroup M] [Module K M]
    {a b : ℕ} (hba : b ≤ a) (hch : (a.choose b : K) ≠ 0) :
    ∃ (ι : (⋀[K]^a M) →ₗ[K] (⋀[K]^b M) ⊗[K] (⋀[K]^(a - b) M))
      (π : (⋀[K]^b M) ⊗[K] (⋀[K]^(a - b) M) →ₗ[K] (⋀[K]^a M)),
      (∀ x, π (ι x) = x) ∧
      (∀ (f : Module.End K M) x,
        ι (extMap a f x) = TensorProduct.map (extMap b f) (extMap (a - b) f) (ι x)) ∧
      (∀ (f : Module.End K M) y,
        π (TensorProduct.map (extMap b f) (extMap (a - b) f) y) = extMap a f (π y)) := by
  have hsum : b + (a - b) = a := Nat.add_sub_of_le hba
  let castE : (⋀[K]^(b + (a - b)) M) ≃ₗ[K] (⋀[K]^a M) :=
    LinearEquiv.ofEq _ _ (congrArg (fun d ↦ ⋀[K]^d M) hsum)
  let μ : (⋀[K]^b M) ⊗[K] (⋀[K]^(a - b) M) →ₗ[K] (⋀[K]^a M) :=
    TensorProduct.lift ((exteriorPower.wedge K M b (a - b)).compr₂ castE.toLinearMap)
  let Δ : (⋀[K]^a M) →ₗ[K] (⋀[K]^b M) ⊗[K] (⋀[K]^(a - b) M) :=
    (TensorProduct.map (extProj K M b) (extProj K M (a - b))).comp
      ((extCoprodTotal K M).comp (⋀[K]^a M).subtype)
  have hμ_coe : ∀ z : (⋀[K]^b M) ⊗[K] (⋀[K]^(a - b) M),
      ((μ z : ⋀[K]^a M) : ExteriorAlgebra K M) =
        TensorProduct.lift (LinearMap.mul K (ExteriorAlgebra K M))
          (TensorProduct.map (⋀[K]^b M).subtype (⋀[K]^(a - b) M).subtype z) := fun z ↦ by
    have hcast_coe : ∀ (w : ⋀[K]^(b + (a - b)) M),
        ((castE w : ⋀[K]^a M) : ExteriorAlgebra K M) = (w : ExteriorAlgebra K M) :=
      (fun {m n} (h : m = n) (w : ⋀[K]^m M) ↦ by subst h; rfl) hsum
    induction z using TensorProduct.inductionOn with
    | tmul x y =>
      simp only [μ, TensorProduct.lift.tmul, LinearMap.compr₂_apply, LinearEquiv.coe_coe,
        hcast_coe, exteriorPower.wedge, DirectSum.gMulLHom_apply_apply, SetLike.coe_gMul,
        TensorProduct.map_tmul, Submodule.coe_subtype, LinearMap.mul_apply']
    | add _ _ h1 h2 => simp only [map_add, Submodule.coe_add, h1, h2]
  have hμΔ : ∀ x : ⋀[K]^a M, μ (Δ x) = (a.choose b : K) • x := by
    refine LinearMap.congr_fun ?_
    apply exteriorPower.linearMap_ext; apply AlternatingMap.ext; intro v
    apply Subtype.ext
    change ((μ (Δ (exteriorPower.ιMulti K a v)) : ⋀[K]^a M) : ExteriorAlgebra K M) =
      (a.choose b : K) • ExteriorAlgebra.ιMulti K a v
    rw [hμ_coe]
    have hcomp : (TensorProduct.map (⋀[K]^b M).subtype (⋀[K]^(a - b) M).subtype).comp
        (TensorProduct.map (extProj K M b) (extProj K M (a - b))) =
        TensorProduct.map (extProjE K M b) (extProjE K M (a - b)) :=
      TensorProduct.ext' fun _ _ ↦ rfl
    change TensorProduct.lift (LinearMap.mul K (ExteriorAlgebra K M))
      (((TensorProduct.map (⋀[K]^b M).subtype (⋀[K]^(a - b) M).subtype).comp
        (TensorProduct.map (extProj K M b) (extProj K M (a - b))))
        (extCoprodTotal K M (ExteriorAlgebra.ιMulti K a v))) = _
    rw [hcomp]
    exact extCoprodTotal_mul_proj a v b (a - b) hsum
  have hΔ_nat : ∀ (f : Module.End K M) x,
      Δ (extMap a f x) = TensorProduct.map (extMap b f) (extMap (a - b) f) (Δ x) := fun f x ↦ by
    dsimp only [Δ, LinearMap.comp_apply, Submodule.coe_subtype]
    rw [extMap, exteriorPower.coe_map, ← extCoprodTotal_nat]
    generalize extCoprodTotal K M x.1 = z
    induction z using TensorProduct.inductionOn with
    | tmul u w => simp only [TensorProduct.map_tmul, extProj_map]
    | add _ _ h1 h2 => simp only [map_add, h1, h2]
  have hμ_nat : ∀ (f : Module.End K M) z,
      μ (TensorProduct.map (extMap b f) (extMap (a - b) f) z) = extMap a f (μ z) := fun f z ↦ by
    induction z using TensorProduct.inductionOn with
    | tmul x y =>
      simp only [μ, TensorProduct.map_tmul, TensorProduct.lift.tmul, LinearMap.compr₂_apply,
        LinearEquiv.coe_coe, ← extMap_wedge]
      exact (extMap_ofEq hsum f _).symm
    | add _ _ h1 h2 => simp only [map_add, h1, h2]
  exact ⟨(a.choose b : K)⁻¹ • Δ, μ,
    fun x ↦ by simp only [LinearMap.smul_apply, map_smul, hμΔ, smul_smul, inv_mul_cancel₀ hch, one_smul],
    fun f x ↦ by simp only [LinearMap.smul_apply, map_smul, hΔ_nat], hμ_nat⟩

/-- Exterior direct-summand retract for a single endomorphism `f` when `(a.choose b : K) ≠ 0`. -/
theorem wedge_retract_of_choose_ne_zero {M : Type*} [AddCommGroup M] [Module K M]
    (f : Module.End K M) {a b : ℕ} (hba : b ≤ a) (hch : (a.choose b : K) ≠ 0) :
    ∃ (ι : (⋀[K]^a M) →ₗ[K] (⋀[K]^b M) ⊗[K] (⋀[K]^(a - b) M))
      (π : (⋀[K]^b M) ⊗[K] (⋀[K]^(a - b) M) →ₗ[K] (⋀[K]^a M)),
      (∀ x, π (ι x) = x) ∧
      (∀ x, ι (extMap a f x) = TensorProduct.map (extMap b f) (extMap (a - b) f) (ι x)) ∧
      (∀ y, π (TensorProduct.map (extMap b f) (extMap (a - b) f) y) = extMap a f (π y)) := by
  obtain ⟨ι, π, hπι, hι, hπ⟩ := wedge_retract_of_choose_ne_zero_forall (K := K) (M := M) hba hch
  exact ⟨ι, π, hπι, hι f, hπ f⟩

/-- Exterior summand lemma: if `b ≤ a` and `(a.choose b : K) ≠ 0`, then
`blockCount (extMap a f) c ≤ blockCount (extMap b f ⊗ extMap (a - b) f) c`. -/
theorem wedge_summand_of_choose_ne_zero {M : Type*} [AddCommGroup M] [Module K M]
    [FiniteDimensional K M] (f : Module.End K M) {a b : ℕ} (hba : b ≤ a)
    (hch : (a.choose b : K) ≠ 0) (c : ℕ) :
    blockCount (extMap a f) c ≤
      blockCount (TensorProduct.map (extMap b f) (extMap (a - b) f)) c := by
  obtain ⟨ι, π, hπι, hι, hπ⟩ := wedge_retract_of_choose_ne_zero f hba hch
  exact blockCount_le_of_retract ι π hπι hι hπ c

/-- **Lucas base-`p` closure**: a set `𝒜 ⊆ ℕ` containing `[0, p - 1] ∩ [0, d]`, symmetric under
`a ↦ d - a`, closed under non-`p`-divisible binomial additions, and containing `p^j` (`2 p^j ≤ d`)
contains every `a ≤ d`. -/
theorem lucas_parity_closure (p : ℕ) [Fact p.Prime] (d : ℕ) (𝒜 : Set ℕ)
    (hlow : ∀ a, a < p → a ≤ d → a ∈ 𝒜)
    (hsym : ∀ a, a ≤ d → a ∈ 𝒜 → d - a ∈ 𝒜)
    (hadd : ∀ a b, b ≤ a → a ≤ d → b ∈ 𝒜 → (a - b) ∈ 𝒜 → ¬ p ∣ a.choose b → a ∈ 𝒜)
    (hpow : ∀ j, 1 ≤ j → 2 * p ^ j ≤ d → p ^ j ∈ 𝒜) :
    ∀ a, a ≤ d → a ∈ 𝒜 := by
  have hp : p.Prime := Fact.out
  have hle : ∀ a, 2 * a ≤ d → a ∈ 𝒜 := fun a ↦ by
    induction a using Nat.strong_induction_on with
    | h a ih =>
      intro hhalf
      have ha : a ≤ d := by omega
      by_cases hlt : a < p
      · exact hlow a hlt ha
      · by_cases hdvd : p ∣ a
        · have ha_pos : 0 < a := by have := hp.two_le; omega
          have hfac : ∀ t, 0 < t → ∃ j m, 1 ≤ m ∧ ¬ p ∣ m ∧ t = m * p ^ j := fun t ↦ by
            induction t using Nat.strong_induction_on with
            | h t iht =>
              intro ht
              by_cases hpt : p ∣ t
              · obtain ⟨t', rfl⟩ := hpt
                have ht' : 0 < t' := by nlinarith [hp.two_le]
                obtain ⟨j, m, hm1, hpm, hEq⟩ := iht t' (by nlinarith [hp.two_le]) ht'
                exact ⟨j + 1, m, hm1, hpm, by rw [hEq]; ring⟩
              · exact ⟨0, t, ht, hpt, by simp⟩
          obtain ⟨j, m, hm1, hpm, ha_eq⟩ := hfac a ha_pos
          have hj1 : 1 ≤ j := by
            by_contra hj0
            exact hpm ((by rw [show j = 0 by omega, pow_zero, mul_one] at ha_eq; exact ha_eq) ▸ hdvd)
          by_cases hm_one : m = 1
          · rw [ha_eq, hm_one, one_mul]
            exact hpow j hj1 (by rw [ha_eq, hm_one, one_mul] at hhalf; omega)
          · have hpj_pos : 0 < p ^ j := pow_pos hp.pos j
            by_cases hmp : m < p
            · let b := p ^ j
              have hba : b < a := by change p ^ j < a; rw [ha_eq]; nlinarith
              have hch : ¬ p ∣ a.choose b := fun hd ↦ hpm <| Nat.dvd_iff_mod_eq_zero.mpr <|
                ((by rw [ha_eq]; simpa [b] using choose_mul_prime_pow_modEq (p := p) m 1 j : a.choose b ≡ m [MOD p]).symm.trans
                  (Nat.dvd_iff_mod_eq_zero.mp hd))
              exact hadd a b hba.le ha (ih b hba (by omega)) (ih (a - b) (by omega) (by omega)) hch
            · let r := m % p
              have hr_pos : 0 < r := by by_contra h0; exact hpm (Nat.dvd_of_mod_eq_zero (by omega))
              have hr_lt : r < p := Nat.mod_lt m hp.pos
              let b := r * p ^ j
              have hba : b < a := by
                change r * p ^ j < a; rw [ha_eq]
                exact Nat.mul_lt_mul_of_pos_right (lt_of_lt_of_le hr_lt (not_lt.mp hmp)) hpj_pos
              have hch : ¬ p ∣ a.choose b := fun hd ↦ by
                have hmod1 : a.choose b ≡ m.choose r [MOD p] := ha_eq ▸ choose_mul_prime_pow_modEq (p := p) m r j
                have hmod2 : m.choose r ≡ 1 [MOD p] := by
                  simpa [Nat.mod_eq_of_lt hr_lt, Nat.div_eq_of_lt hr_lt] using
                    Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := p) (m := m) (n := r)
                have h10 : 1 % p = 0 := (hmod1.trans hmod2).symm.trans (Nat.dvd_iff_mod_eq_zero.mp hd)
                rw [Nat.mod_eq_of_lt hp.one_lt] at h10; exact one_ne_zero h10
              exact hadd a b hba.le ha (ih b hba (by omega))
                (ih (a - b) (by have := Nat.mul_pos hr_pos hpj_pos; omega) (by omega)) hch
        · let b := a % p
          have hb_pos : 0 < b := by by_contra h0; exact hdvd (Nat.dvd_of_mod_eq_zero (by omega))
          have hb_lt_p : b < p := Nat.mod_lt a hp.pos
          have hba : b < a := lt_of_lt_of_le hb_lt_p (not_lt.mp hlt)
          have hch : ¬ p ∣ a.choose b := fun hd ↦ by
            have hmod : a.choose b ≡ 1 [MOD p] := by
              simpa [Nat.mod_eq_of_lt hb_lt_p, Nat.div_eq_of_lt hb_lt_p] using
                Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := p) (m := a) (n := b)
            have h10 : 1 % p = 0 := hmod.symm.trans (Nat.dvd_iff_mod_eq_zero.mp hd)
            rw [Nat.mod_eq_of_lt hp.one_lt] at h10; exact one_ne_zero h10
          exact hadd a b hba.le ha (ih b hba (by omega)) (ih (a - b) (by omega) (by omega)) hch
  intro a ha
  by_cases hhalf : 2 * a ≤ d
  · exact hle a hhalf
  · rw [← Nat.sub_sub_self ha]; exact hsym (d - a) (Nat.sub_le d a) (hle (d - a) (by omega))

/-- For `d < 2 * p`, the prime-power condition in `lucas_parity_closure` is vacuous. -/
theorem lucas_parity_closure_lt_two_mul (p : ℕ) [Fact p.Prime] {d : ℕ} (hd : d < 2 * p)
    (𝒜 : Set ℕ) (hlow : ∀ a, a < p → a ≤ d → a ∈ 𝒜) (hsym : ∀ a, a ≤ d → a ∈ 𝒜 → d - a ∈ 𝒜)
    (hadd : ∀ a b, b ≤ a → a ≤ d → b ∈ 𝒜 → (a - b) ∈ 𝒜 → ¬ p ∣ a.choose b → a ∈ 𝒜) :
    ∀ a, a ≤ d → a ∈ 𝒜 :=
  lucas_parity_closure p d 𝒜 hlow hsym hadd fun j hj hle ↦ by
    have : p ≤ p ^ j := by simpa using Nat.pow_le_pow_right (Fact.out : p.Prime).pos hj
    omega

/-- Parity law `(A)` for tensor products of Jordan blocks. -/
@[expose] def TensorParityLaw (K : Type*) [Field K] (p : ℕ) : Prop :=
  ∀ m n c : ℕ, ¬ p ∣ m → ¬ p ∣ n → ¬ p ∣ c →
    0 < blockCount (TensorProduct.map (jordanBlock K m) (jordanBlock K n)) c →
    (c : ZMod 2) = ((m + n - 1 : ℕ) : ZMod 2)

/-- Under `TensorParityLaw K p`, `HasParity` multiplies across tensor products of unipotent maps. -/
theorem hasParity_tensor_of_tensorParityLaw (p : ℕ) [Fact p.Prime] [CharP K p]
    (hA : TensorParityLaw K p) {M N : Type*}
    [AddCommGroup M] [Module K M] [FiniteDimensional K M]
    [AddCommGroup N] [Module K N] [FiniteDimensional K N]
    {f : Module.End K M} {g : Module.End K N} (hf : IsUnipotent f) (hg : IsUnipotent g)
    {ε₁ ε₂ : ZMod 2} (hpf : HasParity p f ε₁) (hpg : HasParity p g ε₂) :
    HasParity p (TensorProduct.map f g) (ε₁ + ε₂ + 1) := by
  classical
  intro c hc hne
  obtain ⟨k₁, a, ef, ha_pos, hef, ha_card⟩ := exists_piMap_jordanBlock hf
  obtain ⟨k₂, b, eg, hb_pos, heg, hb_card⟩ := exists_piMap_jordanBlock hg
  rw [blockCount_tensor_conj ef hef eg heg c, blockCount_tensor_piMap_left] at hne
  simp_rw [blockCount_tensor_piMap_right] at hne
  obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  obtain ⟨j, _, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hi
  have hai_ndvd : ¬ p ∣ a i := fun hdvd ↦ hj <|
    inIp_tensor_left p (isUnipotent_jordanBlock K (a i)) (isUnipotent_jordanBlock K (b j))
      (fun d hd ↦ by rw [blockCount_jordanBlock K (ha_pos i) d, if_neg (fun h ↦ hd (h ▸ hdvd))]) c hc
  have hbj_ndvd : ¬ p ∣ b j := fun hdvd ↦ hj <|
    inIp_tensor_right p (isUnipotent_jordanBlock K (a i)) (isUnipotent_jordanBlock K (b j))
      (fun d hd ↦ by rw [blockCount_jordanBlock K (hb_pos j) d, if_neg (fun h ↦ hd (h ▸ hdvd))]) c hc
  have ha_par : (a i : ZMod 2) = ε₁ := hpf (a i) hai_ndvd <| by
    rw [ha_card (a i) (ha_pos i)]; exact (Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩⟩).ne'
  have hb_par : (b j : ZMod 2) = ε₂ := hpg (b j) hbj_ndvd <| by
    rw [hb_card (b j) (hb_pos j)]; exact (Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, rfl⟩⟩).ne'
  rw [hA (a i) (b j) c hai_ndvd hbj_ndvd hc (Nat.pos_of_ne_zero hj),
    Nat.cast_sub (by have := ha_pos i; omega), Nat.cast_add, Nat.cast_one, ha_par, hb_par]
  exact (fun x : ZMod 2 ↦ by fin_cases x <;> decide) (ε₁ + ε₂)

/-- Reduction of full exterior parity `(B)` to below-`p` parity and `(B_core)`. -/
theorem hasParity_extMap_of_bCore (p : ℕ) [Fact p.Prime] [CharP K p] (hp_odd : Odd p)
    (hA : TensorParityLaw K p) {M : Type*} [AddCommGroup M] [Module K M] [FiniteDimensional K M]
    {f : Module.End K M} (hf : IsUnipotent f) (hd_even : Even (finrank K M))
    (hlow : ∀ r, r < p → r ≤ finrank K M → HasParity p (extMap r f) ((r + 1 : ℕ) : ZMod 2))
    (hcore : ∀ j, 1 ≤ j → 2 * p ^ j ≤ finrank K M → HasParity p (extMap (p ^ j) f) 0) :
    ∀ a, a ≤ finrank K M → HasParity p (extMap a f) ((a + 1 : ℕ) : ZMod 2) := by
  refine lucas_parity_closure p (finrank K M) {a | HasParity p (extMap a f) ((a + 1 : ℕ) : ZMod 2)}
    hlow ?_ ?_ ?_
  · intro a ha ha_mem c hc hne
    rw [blockCount_extMap_compl hf (Nat.sub_add_cancel ha) c] at hne
    rw [ha_mem c hc hne]
    rcases hd_even with ⟨t, ht⟩
    have hcast : ∀ m : ℕ, (m : ZMod 2) = ((m % 2 : ℕ) : ZMod 2) := fun m ↦ by
      conv_lhs => rw [← Nat.div_add_mod m 2]; push_cast; simp
    rw [hcast (a + 1), hcast (finrank K M - a + 1), show (finrank K M - a + 1) % 2 = (a + 1) % 2 by omega]
  · intro a b hba _ hb hab hch c hc hne
    have hch_K : (a.choose b : K) ≠ 0 := fun h0 ↦ hch ((CharP.cast_eq_zero_iff K p _).mp h0)
    have hle := wedge_summand_of_choose_ne_zero f hba hch_K c
    rw [hasParity_tensor_of_tensorParityLaw p hA (isUnipotent_extMap hf b)
      (isUnipotent_extMap hf (a - b)) hb hab c hc (by omega)]
    calc ((b + 1 : ℕ) : ZMod 2) + ((a - b + 1 : ℕ) : ZMod 2) + 1
        = ((b + (a - b) : ℕ) : ZMod 2) + (2 : ZMod 2) + 1 := by push_cast; ring
      _ = ((a + 1 : ℕ) : ZMod 2) := by rw [Nat.add_sub_of_le hba, zmod2_two_eq_zero, add_zero]; push_cast; rfl
  · intro j hj hle
    change HasParity p (extMap (p ^ j) f) ((p ^ j + 1 : ℕ) : ZMod 2)
    rw [Nat.cast_add, zmod2_cast_odd hp_odd.pow, Nat.cast_one, zmod2_add_self]
    exact hcore j hj hle

/-- Half-spin separation from `(A)` + below-`p` parity + `(B_core)`. -/
theorem half_spin_sep_of_bCore (p : ℕ) [Fact p.Prime] [CharP K p] (hp_odd : Odd p)
    (hA : TensorParityLaw K p) {M : Type*} [AddCommGroup M] [Module K M] [FiniteDimensional K M]
    {f : Module.End K M} (hf : IsUnipotent f) (heven : Even (finrank K M)) (h2 : 2 ≤ finrank K M)
    (hlow : ∀ r, r < p → r ≤ finrank K M → HasParity p (extMap r f) ((r + 1 : ℕ) : ZMod 2))
    (hcore : ∀ j, 1 ≤ j → 2 * p ^ j ≤ finrank K M → HasParity p (extMap (p ^ j) f) 0) :
    n1 (extOdd f) = 0 ∧
      ¬ ∃ e : ExtEven K M ≃ₗ[K] ExtOdd K M, ∀ x, e (extEven f x) = extOdd f (e x) := by
  have hall := hasParity_extMap_of_bCore p hp_odd hA hf heven hlow hcore
  have hn1 : n1 (extOdd f) = 0 := n1_extOdd_eq_zero_of_parity p f fun r hr ↦ by
    have hpar := hall r.1 (Nat.lt_succ_iff.mp r.2)
    rwa [Nat.cast_add, zmod2_cast_odd hr, Nat.cast_one, zmod2_add_self] at hpar
  exact ⟨hn1, half_spin_sep_of_n1_extOdd_zero hf heven h2 hn1⟩

end WedgeSummandAndLucasClosure

/-! ### 2. `Ten` ring homomorphism modulo `I_p` -/

section TenRingHom

/-- Tensor induction `tenOp K p h` preserves unipotency in characteristic `p`. -/
theorem isUnipotent_tenOp (p : ℕ) [Fact p.Prime] [CharP K p] {I : Type*}
    [Fintype I] [DecidableEq I] {h : Module.End K (I → K)} (hh : IsUnipotent h) :
    IsUnipotent (tenOp K p h) := by
  obtain ⟨N, hN⟩ := hh
  refine ⟨p ^ (N + 1), tenOp_inflation p ?_⟩
  rw [← Nat.sub_add_cancel (Nat.lt_pow_self (Fact.out : p.Prime).one_lt).le, pow_add, hN, mul_zero]

/-- Direct-sum operator on `(I₁ ⊕ I₂) → K` induced by `h₁` and `h₂`. -/
@[expose] def sumFunOp {I₁ I₂ : Type*} (h₁ : Module.End K (I₁ → K)) (h₂ : Module.End K (I₂ → K)) :
    Module.End K ((I₁ ⊕ I₂) → K) where
  toFun v s := Sum.casesOn s (fun i₁ ↦ h₁ (v ∘ Sum.inl) i₁) (fun i₂ ↦ h₂ (v ∘ Sum.inr) i₂)
  map_add' v w := funext fun s ↦ by
    cases s with
    | inl i₁ => exact congrFun (map_add h₁ (v ∘ Sum.inl) (w ∘ Sum.inl)) i₁
    | inr i₂ => exact congrFun (map_add h₂ (v ∘ Sum.inr) (w ∘ Sum.inr)) i₂
  map_smul' c v := funext fun s ↦ by
    cases s with
    | inl i₁ => exact congrFun (map_smul h₁ c (v ∘ Sum.inl)) i₁
    | inr i₂ => exact congrFun (map_smul h₂ c (v ∘ Sum.inr)) i₂

/-- **`Ten` additivity mod `I_p`**: `Ten(h₁ ⊕ h₂) ≡ Ten(h₁) ⊕ Ten(h₂) (mod I_p)`. -/
theorem tenOp_prodMap_sameModIp (p : ℕ) [Fact p.Prime] [CharP K p] {I₁ I₂ : Type*}
    [Fintype I₁] [DecidableEq I₁] [Fintype I₂] [DecidableEq I₂]
    {h₁ : Module.End K (I₁ → K)} {h₂ : Module.End K (I₂ → K)}
    (hh₁ : IsUnipotent h₁) (hh₂ : IsUnipotent h₂) :
    SameModIp p (tenOp K p (sumFunOp h₁ h₂))
      (LinearMap.prodMap (tenOp K p h₁) (tenOp K p h₂)) := by
  classical
  have hp : p.Prime := Fact.out
  let σ := cycPerm p hp.pos
  have hsum_unip : IsUnipotent (sumFunOp h₁ h₂) := by
    let eS : ((I₁ → K) × (I₂ → K)) ≃ₗ[K] ((I₁ ⊕ I₂) → K) :=
      { toFun := fun p' s ↦ Sum.casesOn s p'.1 p'.2, invFun := fun v ↦ (v ∘ Sum.inl, v ∘ Sum.inr)
        map_add' := fun _ _ ↦ funext fun s ↦ by cases s <;> rfl
        map_smul' := fun _ _ ↦ funext fun s ↦ by cases s <;> rfl
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ funext fun s ↦ by cases s <;> rfl }
    exact isUnipotent_conj eS (fun _ ↦ funext fun s ↦ by cases s <;> rfl) (isUnipotent_prodMap hh₁ hh₂)
  have hten_unip : IsUnipotent (tenOp K p (sumFunOp h₁ h₂)) := isUnipotent_tenOp p hsum_unip
  have hsum_inl_inl : ∀ x y : I₁, sumFunOp h₁ h₂ (Pi.single (Sum.inl x) 1) (Sum.inl y) = h₁ (Pi.single x 1) y :=
    fun x y ↦ congrFun (congrArg h₁ (funext fun z ↦ by simp [Pi.single_apply])) y
  have hsum_inr_inr : ∀ x y : I₂, sumFunOp h₁ h₂ (Pi.single (Sum.inr x) 1) (Sum.inr y) = h₂ (Pi.single x 1) y :=
    fun x y ↦ congrFun (congrArg h₂ (funext fun z ↦ by simp [Pi.single_apply])) y
  have hsum_inl_inr : ∀ (x : I₁) (y : I₂), sumFunOp h₁ h₂ (Pi.single (Sum.inl x) 1) (Sum.inr y) = 0 :=
    fun x y ↦ by change h₂ (Pi.single (Sum.inl x) (1 : K) ∘ Sum.inr) y = 0; rw [show Pi.single (Sum.inl x) (1 : K) ∘ Sum.inr = 0 from funext fun _ ↦ by simp, map_zero]; rfl
  have hsum_inr_inl : ∀ (x : I₂) (y : I₁), sumFunOp h₁ h₂ (Pi.single (Sum.inr x) 1) (Sum.inl y) = 0 :=
    fun x y ↦ by change h₁ (Pi.single (Sum.inr x) (1 : K) ∘ Sum.inl) y = 0; rw [show Pi.single (Sum.inr x) (1 : K) ∘ Sum.inl = 0 from funext fun _ ↦ by simp, map_zero]; rfl
  let isPureL (α : Fin p → I₁ ⊕ I₂) : Prop := ∀ j, (α j).isLeft = true
  let isPureR (α : Fin p → I₁ ⊕ I₂) : Prop := ∀ j, (α j).isLeft = false
  let Mixed := {α : Fin p → I₁ ⊕ I₂ // ¬ isPureL α ∧ ¬ isPureR α}
  let uM : Module.End K (Mixed → K) :=
    { toFun := fun v β ↦ ∑ x : I₁ ⊕ I₂, sumFunOp h₁ h₂ (Pi.single x 1) (β.1 ⟨0, hp.pos⟩) *
        if hm : ¬ isPureL (Function.update β.1 ⟨0, hp.pos⟩ x ∘ σ) ∧ ¬ isPureR (Function.update β.1 ⟨0, hp.pos⟩ x ∘ σ)
        then v ⟨Function.update β.1 ⟨0, hp.pos⟩ x ∘ σ, hm⟩ else 0
      map_add' := fun _ _ ↦ funext fun _ ↦ by rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp [mul_add]
      map_smul' := fun _ _ ↦ funext fun _ ↦ by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring }
  let ePart : ((Fin p → I₁ ⊕ I₂) → K) ≃ₗ[K] (((Fin p → I₁) → K) × ((Fin p → I₂) → K)) × (Mixed → K) :=
    { toFun := fun v ↦ ((fun α₁ ↦ v (Sum.inl ∘ α₁), fun α₂ ↦ v (Sum.inr ∘ α₂)), fun α ↦ v α.1)
      invFun := fun w α ↦
        if hL : isPureL α then w.1.1 (fun j ↦ match h : α j with | Sum.inl x => x | Sum.inr _ => False.elim (by have := hL j; rw [h] at this; simp at this))
        else if hR : isPureR α then w.1.2 (fun j ↦ match h : α j with | Sum.inr x => x | Sum.inl _ => False.elim (by have := hR j; rw [h] at this; simp at this))
        else w.2 ⟨α, hL, hR⟩
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
      left_inv := fun v ↦ funext fun α ↦ by
        dsimp only; split_ifs with hL hR
        · congr 1; funext j; dsimp; split
          · next x h => exact h.symm
          · next y h => exact False.elim (by have := hL j; rw [h] at this; simp at this)
        · congr 1; funext j; dsimp; split
          · next y h => exact h.symm
          · next x h => exact False.elim (by have := hR j; rw [h] at this; simp at this)
        · rfl
      right_inv := fun ⟨⟨w₁, w₂⟩, wM⟩ ↦ Prod.ext (Prod.ext
        (funext fun α₁ ↦ by simp only [show isPureL (Sum.inl ∘ α₁) from fun _ ↦ rfl, ↓reduceDIte]; rfl)
        (funext fun α₂ ↦ by simp only [show ¬ isPureL (Sum.inr ∘ α₂) from fun h ↦ by have := h ⟨0, hp.pos⟩; simp at this, show isPureR (Sum.inr ∘ α₂) from fun _ ↦ rfl, ↓reduceDIte]; rfl))
        (funext fun ⟨α, hL, hR⟩ ↦ by simp only [hL, hR, ↓reduceDIte]) }
  have hisL_nz : ∀ x y : I₁ ⊕ I₂, sumFunOp h₁ h₂ (Pi.single x 1) y ≠ 0 → x.isLeft = y.isLeft := fun x y hnz ↦ by
    cases x <;> cases y <;> first | rfl | exact absurd (hsum_inl_inr _ _) hnz | exact absurd (hsum_inr_inl _ _) hnz
  have hpart_conj : ∀ v, ePart (tenOp K p (sumFunOp h₁ h₂) v) =
      LinearMap.prodMap (LinearMap.prodMap (tenOp K p h₁) (tenOp K p h₂)) uM (ePart v) := fun v ↦
    Prod.ext (Prod.ext
      (funext fun α₁ ↦ by
        simp only [ePart, LinearEquiv.coe_mk, LinearMap.prodMap_apply, tenOp_apply_eq, Fintype.sum_sum_type]
        rw [Finset.sum_eq_zero (fun x _ ↦ by rw [hsum_inr_inl, zero_mul]), add_zero]
        refine Finset.sum_congr rfl fun x _ ↦ ?_; rw [hsum_inl_inl]
        congr 2; funext j; dsimp only [Function.comp_apply]
        by_cases hj : σ j = ⟨0, hp.pos⟩ <;> simp [hj])
      (funext fun α₂ ↦ by
        simp only [ePart, LinearEquiv.coe_mk, LinearMap.prodMap_apply, tenOp_apply_eq, Fintype.sum_sum_type]
        rw [Finset.sum_eq_zero (fun x _ ↦ by rw [hsum_inl_inr, zero_mul]), zero_add]
        refine Finset.sum_congr rfl fun x _ ↦ ?_; rw [hsum_inr_inr]
        congr 2; funext j; dsimp only [Function.comp_apply]
        by_cases hj : σ j = ⟨0, hp.pos⟩ <;> simp [hj]))
      (funext fun β ↦ by
        simp only [ePart, LinearEquiv.coe_mk, LinearMap.prodMap_apply, tenOp_apply_eq, uM, LinearMap.coe_mk, AddHom.coe_mk]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        by_cases hnz : sumFunOp h₁ h₂ (Pi.single x 1) (β.1 ⟨0, hp.pos⟩) = 0
        · simp [hnz]
        · have hisL := hisL_nz x _ hnz
          have hupd : ∀ j, (Function.update β.1 ⟨0, hp.pos⟩ x j).isLeft = (β.1 j).isLeft := fun j ↦ by
            by_cases hj : j = ⟨0, hp.pos⟩ <;> [subst hj; skip] <;> simp [hj, hisL]
          have hm : ¬ isPureL (Function.update β.1 ⟨0, hp.pos⟩ x ∘ σ) ∧ ¬ isPureR (Function.update β.1 ⟨0, hp.pos⟩ x ∘ σ) :=
            ⟨fun hL ↦ β.2.1 fun j ↦ by have := hL (σ.symm j); simp only [Function.comp_apply, Equiv.apply_symm_apply] at this; rwa [hupd] at this,
             fun hR ↦ β.2.2 fun j ↦ by have := hR (σ.symm j); simp only [Function.comp_apply, Equiv.apply_symm_apply] at this; rwa [hupd] at this⟩
          rw [dif_pos hm])
  have huM_unip : IsUnipotent uM := isUnipotent_prodMap_right (isUnipotent_conj ePart hpart_conj hten_unip)
  let tag : Mixed → {m : Fin p → Bool // ¬ ∀ j : Fin p, m j = m ⟨0, hp.pos⟩} := fun α ↦
    ⟨fun j ↦ (α.1 j).isLeft, fun h ↦ by cases h0 : (α.1 ⟨0, hp.pos⟩).isLeft <;> [exact α.2.2 fun j ↦ (h j).trans h0; exact α.2.1 fun j ↦ (h j).trans h0]⟩
  let shift : Equiv.Perm Mixed :=
    { toFun := fun α ↦ ⟨α.1 ∘ σ.symm, fun h ↦ α.2.1 fun j ↦ by simpa using h (σ j), fun h ↦ α.2.2 fun j ↦ by simpa using h (σ j)⟩
      invFun := fun α ↦ ⟨α.1 ∘ σ, fun h ↦ α.2.1 fun j ↦ by simpa using h (σ.symm j), fun h ↦ α.2.2 fun j ↦ by simpa using h (σ.symm j)⟩
      left_inv := fun _ ↦ Subtype.ext (funext fun _ ↦ by simp), right_inv := fun _ ↦ Subtype.ext (funext fun _ ↦ by simp) }
  have huM_inIp : InIp p uM :=
    inIp_of_free_cyc_action p huM_unip tag (nonConstPerm p Bool) (nonConstPerm_pow_self p Bool)
      (nonConstPerm_free p Bool) shift (fun _ ↦ rfl) fun α β hnz ↦ by
        obtain ⟨x, _, hx_nz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hnz
        have hisL := hisL_nz x _ (left_ne_zero_of_mul hx_nz)
        have hif := right_ne_zero_of_mul hx_nz
        split_ifs at hif with hm
        · have hα : Function.update β.1 ⟨0, hp.pos⟩ x ∘ σ = α.1 :=
            congrArg Subtype.val (Classical.byContradiction fun hne ↦ hif (Pi.single_eq_of_ne (M := fun _ ↦ K) hne 1))
          refine Subtype.ext (funext fun j ↦ ?_)
          change (β.1 j).isLeft = (α.1 (σ.symm j)).isLeft
          rw [← hα, Function.comp_apply, Equiv.apply_symm_apply]
          by_cases hj : j = ⟨0, hp.pos⟩ <;> [subst hj; skip] <;> simp [hj, hisL]
        · exact absurd rfl hif
  intro c hc
  rw [blockCount_conj _ _ ePart hpart_conj c, blockCount_prodMap, huM_inIp c hc, add_zero]

/-- Equivalence `((Fin p → I₁ × I₂) → K) ≃ₗ[K] (((Fin p → I₁) × (Fin p → I₂)) → K)`. -/
@[expose] def tenOpProdEquiv (K : Type*) [Field K] (p : ℕ) (I₁ I₂ : Type*) :
    ((Fin p → I₁ × I₂) → K) ≃ₗ[K] (((Fin p → I₁) × (Fin p → I₂)) → K) where
  toFun v β := v (fun j ↦ (β.1 j, β.2 j))
  invFun w α := w (fun j ↦ (α j).1, fun j ↦ (α j).2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

/-- **`Ten` multiplicativity**: `Ten(h₁ ⊗ h₂)` is canonically conjugate to `Ten(h₁) ⊗ Ten(h₂)`. -/
theorem tenOp_prodFunOp_conj (p : ℕ) [Fact p.Prime] {I₁ I₂ : Type*}
    [Fintype I₁] [DecidableEq I₁] [Fintype I₂] [DecidableEq I₂]
    (h₁ : Module.End K (I₁ → K)) (h₂ : Module.End K (I₂ → K)) (v : (Fin p → I₁ × I₂) → K) :
    tenOpProdEquiv K p I₁ I₂ (tenOp K p (prodFunOp h₁ h₂) v) =
      prodFunOp (tenOp K p h₁) (tenOp K p h₂) (tenOpProdEquiv K p I₁ I₂ v) := by
  have hp : p.Prime := Fact.out
  let σ := cycPerm p hp.pos
  funext ⟨β₁, β₂⟩
  simp only [tenOpProdEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, tenOp_apply_eq,
    prodFunOp_apply]
  have hpf_single : ∀ x₁ x₂ y₁ y₂, prodFunOp h₁ h₂ (Pi.single (x₁, x₂) 1) (y₁, y₂) =
      h₁ (Pi.single x₁ 1) y₁ * h₂ (Pi.single x₂ 1) y₂ := fun x₁ x₂ y₁ y₂ ↦ by
    rw [prodFunOp_apply, Finset.sum_eq_single x₁ _ (fun h ↦ absurd (Finset.mem_univ _) h)]
    · rw [Finset.sum_eq_single x₂ _ (fun h ↦ absurd (Finset.mem_univ _) h)]; simp
      · intro b _ hb; rw [Pi.single_eq_of_ne (fun h ↦ hb (congrArg Prod.snd h)), mul_zero]
    · intro a _ ha; exact Finset.sum_eq_zero fun _ _ ↦ by rw [Pi.single_eq_of_ne (fun h ↦ ha (congrArg Prod.fst h)), mul_zero]
  rw [Fintype.sum_prod_type]
  have hrhs : ∑ γ₁ : Fin p → I₁, ∑ γ₂ : Fin p → I₂,
        tenOp K p h₁ (Pi.single γ₁ 1) β₁ * tenOp K p h₂ (Pi.single γ₂ 1) β₂ * v (fun j ↦ (γ₁ j, γ₂ j)) =
      ∑ γ₁ : Fin p → I₁, tenOp K p h₁ (Pi.single γ₁ 1) β₁ *
        (∑ γ₂ : Fin p → I₂, tenOp K p h₂ (Pi.single γ₂ 1) β₂ * v (fun j ↦ (γ₁ j, γ₂ j))) :=
    Finset.sum_congr rfl fun _ _ ↦ by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hrhs, sum_tenOp_single p h₁ β₁]
  refine Finset.sum_congr rfl fun x₁ _ ↦ ?_
  rw [sum_tenOp_single p h₂ β₂, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x₂ _ ↦ ?_
  rw [hpf_single, mul_assoc]
  congr 2; congr 1; funext j; dsimp only [Function.comp_apply]
  by_cases hj : σ j = ⟨0, hp.pos⟩ <;> simp [hj]

/-- `Ten(h₁ ⊗ h₂)` has the exact same Jordan block counts as `Ten(h₁) ⊗ Ten(h₂)`. -/
theorem blockCount_tenOp_prodFunOp (p : ℕ) [Fact p.Prime] {I₁ I₂ : Type*}
    [Fintype I₁] [DecidableEq I₁] [Fintype I₂] [DecidableEq I₂]
    (h₁ : Module.End K (I₁ → K)) (h₂ : Module.End K (I₂ → K)) (c : ℕ) :
    blockCount (tenOp K p (prodFunOp h₁ h₂)) c =
      blockCount (TensorProduct.map (tenOp K p h₁) (tenOp K p h₂)) c := by
  rw [blockCount_conj _ _ (tenOpProdEquiv K p I₁ I₂) (tenOp_prodFunOp_conj p h₁ h₂) c]
  exact blockCount_conj _ _ (prodFunEquivTensor K (Fin p → I₁) (Fin p → I₂))
    (prodFunEquivTensor_map (tenOp K p h₁) (tenOp K p h₂)) c

/-- Uncurried cyclic-induction operator on `(Fin p × I) → K`, conjugate to `cyclicIndOp K p h`. -/
@[expose] def curryIndOp (p : ℕ) [Fact p.Prime] {I : Type*} (h : Module.End K (I → K)) :
    Module.End K ((Fin p × I) → K) where
  toFun v cx :=
    if h0 : cx.1.1 = 0 then h (fun y ↦ v (⟨p - 1, Nat.sub_lt (Fact.out : p.Prime).pos Nat.one_pos⟩, y)) cx.2
    else v (⟨cx.1.1 - 1, by omega⟩, cx.2)
  map_add' v w := funext fun cx ↦ by
    by_cases h0 : cx.1.1 = 0
    · simp only [h0, ↓reduceDIte, Pi.add_apply]
      exact congrFun (map_add h (fun y ↦ v (⟨p - 1, _⟩, y)) (fun y ↦ w (⟨p - 1, _⟩, y))) cx.2
    · simp only [h0, ↓reduceDIte, Pi.add_apply]
  map_smul' c v := funext fun cx ↦ by
    by_cases h0 : cx.1.1 = 0
    · simp only [h0, ↓reduceDIte, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
      exact congrFun (map_smul h c (fun y ↦ v (⟨p - 1, _⟩, y))) cx.2
    · simp only [h0, ↓reduceDIte, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]

/-- **`Ten` kills `I_p`**: for prime `p` in char `p` and unipotent `h`, `Ten(Ind(h)) ∈ I_p`. -/
theorem tenOp_cyclicIndOp_inIp (p : ℕ) [Fact p.Prime] [CharP K p] {I : Type*}
    [Fintype I] [DecidableEq I] {h : Module.End K (I → K)} (hh : IsUnipotent h) :
    InIp p (tenOp K p (curryIndOp p h)) := by
  classical
  have hp : p.Prime := Fact.out
  let σ := cycPerm p hp.pos
  have hcur_unip : IsUnipotent (curryIndOp p h) := by
    let eC : (Fin p → I → K) ≃ₗ[K] ((Fin p × I) → K) :=
      { toFun := fun w cx ↦ w cx.1 cx.2, invFun := fun v c x ↦ v (c, x)
        map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
    exact isUnipotent_conj eC (fun w ↦ funext fun cx ↦ by
      simp only [eC, LinearEquiv.coe_mk, curryIndOp, LinearMap.coe_mk, AddHom.coe_mk, cyclicIndOp_apply]
      by_cases h0 : cx.1.1 = 0 <;> simp [h0]) (isUnipotent_cyclicIndOp p hh)
  have hcur_nz : ∀ a b : Fin p × I, curryIndOp p h (Pi.single a 1) b ≠ 0 → b.1 = σ a.1 := by
    rintro ⟨c₀, x₀⟩ ⟨c₁, x₁⟩ hnz
    dsimp only [curryIndOp, LinearMap.coe_mk, AddHom.coe_mk] at hnz
    by_cases h0 : c₁.1 = 0
    · simp only [h0, ↓reduceDIte] at hnz
      have hc₀ : c₀ = ⟨p - 1, Nat.sub_lt hp.pos Nat.one_pos⟩ := Classical.byContradiction fun hne ↦ by
        have hzero : (fun y ↦ Pi.single (M := fun _ ↦ K) (c₀, x₀) (1 : K)
            (⟨p - 1, Nat.sub_lt hp.pos Nat.one_pos⟩, y)) = 0 := funext fun _ ↦
          Pi.single_eq_of_ne (M := fun _ ↦ K) (fun hEq ↦ hne (congrArg Prod.fst hEq).symm) 1
        rw [hzero, map_zero] at hnz; exact hnz rfl
      rw [hc₀]; exact Fin.ext (by change c₁.1 = (p - 1 + 1) % p; rw [Nat.sub_add_cancel hp.one_le, Nat.mod_self, h0])
    · simp only [h0, ↓reduceDIte] at hnz
      have hEq : (⟨c₁.1 - 1, by omega⟩, x₁) = (c₀, x₀) :=
        Classical.byContradiction fun hne ↦ hnz (Pi.single_eq_of_ne (M := fun _ ↦ K) hne 1)
      have hc₀ : c₀.1 = c₁.1 - 1 := congrArg Fin.val (congrArg Prod.fst hEq).symm
      exact Fin.ext (by change c₁.1 = (c₀.1 + 1) % p; rw [hc₀, Nat.sub_add_cancel (by omega), Nat.mod_eq_of_lt c₁.2])
  have hσ_cast : ∀ c : Fin p, ((σ c).1 : ZMod p) = (c.1 : ZMod p) + 1 := fun c ↦ by
    change (((c.1 + 1) % p : ℕ) : ZMod p) = (c.1 : ZMod p) + 1
    by_cases h : c.1 + 1 < p
    · rw [Nat.mod_eq_of_lt h, Nat.cast_add, Nat.cast_one]
    · have heq : c.1 + 1 = p := by omega
      rw [heq, Nat.mod_self, Nat.cast_zero, ← Nat.cast_one (R := ZMod p), ← Nat.cast_add, heq, ZMod.natCast_self]
  let tag : (Fin p → Fin p × I) → ZMod p := fun α ↦ ∑ j : Fin p, ((α j).1.1 : ZMod p)
  let ρ : Equiv.Perm (ZMod p) := Equiv.addRight (1 : ZMod p)
  have hρ_pow : ρ ^ p = 1 := by
    have hpow : ∀ k (t : ZMod p), (ρ ^ k) t = t + (k : ZMod p) := fun k ↦ by
      induction k with
      | zero => intro _; simp
      | succ k ih => intro t; rw [pow_succ', Equiv.Perm.mul_apply, ih]; change t + k + 1 = _; rw [Nat.cast_succ, add_assoc]
    exact Equiv.ext fun t ↦ by rw [hpow, ZMod.natCast_self, add_zero]; rfl
  let shift : Equiv.Perm (Fin p → Fin p × I) :=
    { toFun := fun α ↦ Function.update α ⟨0, hp.pos⟩ (σ (α ⟨0, hp.pos⟩).1, (α ⟨0, hp.pos⟩).2)
      invFun := fun α ↦ Function.update α ⟨0, hp.pos⟩ (σ.symm (α ⟨0, hp.pos⟩).1, (α ⟨0, hp.pos⟩).2)
      left_inv := fun _ ↦ funext fun j ↦ by by_cases hj : j = ⟨0, hp.pos⟩ <;> [subst hj; skip] <;> simp [hj]
      right_inv := fun _ ↦ funext fun j ↦ by by_cases hj : j = ⟨0, hp.pos⟩ <;> [subst hj; skip] <;> simp [hj] }
  refine inIp_of_free_cyc_action p (isUnipotent_tenOp p hcur_unip) tag ρ hρ_pow
    (fun t h ↦ one_ne_zero (add_left_cancel (show t + 1 = t + 0 by simpa [ρ] using h))) shift
    (fun α ↦ by
      change ∑ j : Fin p, ((shift α j).1.1 : ZMod p) = (∑ j : Fin p, ((α j).1.1 : ZMod p)) + 1
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ⟨0, hp.pos⟩),
          ← Finset.add_sum_erase _ _ (Finset.mem_univ ⟨0, hp.pos⟩),
          Finset.sum_congr rfl fun j hj ↦ by simp [shift, (Finset.mem_erase.mp hj).1]]
      simp only [shift, Equiv.coe_fn_mk, Function.update_self, hσ_cast]; ring)
    (fun α β hnz ↦ by
      rw [tenOp_single] at hnz
      split_ifs at hnz with hcond
      · change ∑ j : Fin p, ((β j).1.1 : ZMod p) = (∑ j : Fin p, ((α j).1.1 : ZMod p)) + 1
        rw [← Equiv.sum_comp σ.symm (fun j ↦ ((α j).1.1 : ZMod p)),
            ← Finset.add_sum_erase _ _ (Finset.mem_univ ⟨0, hp.pos⟩),
            ← Finset.add_sum_erase _ _ (Finset.mem_univ ⟨0, hp.pos⟩),
            Finset.sum_congr rfl fun j hj ↦ by rw [hcond j (Finset.mem_erase.mp hj).1],
            hcur_nz _ _ hnz, hσ_cast]; ring
      · exact absurd rfl hnz)

end TenRingHom

/-! ### 3. Graded tensor induction `Λ^a(Ind(h))` and `Λ^a(J_{p * e})` -/

section GradedTensorInduction

/-- Exterior-power operator `extMap b h` in the standard exterior basis. -/
@[expose] noncomputable def extMapBasisOp {d : ℕ} (b : ℕ) (h : Module.End K (Fin d → K)) :
    Module.End K (Set.powersetCard (Fin d) b → K) :=
  let B := (Pi.basisFun K (Fin d)).exteriorPower b
  B.equivFun.toLinearMap.comp ((extMap b h).comp B.equivFun.symm.toLinearMap)

theorem blockCount_extMapBasisOp {d : ℕ} (b : ℕ) (h : Module.End K (Fin d → K)) (c : ℕ) :
    blockCount (extMapBasisOp b h) c = blockCount (extMap b h) c :=
  (blockCount_conj (extMap b h) (extMapBasisOp b h) ((Pi.basisFun K (Fin d)).exteriorPower b).equivFun
    (fun _ ↦ by simp only [extMapBasisOp, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]) c).symm

/-- Graded tensor induction (non-divisible degrees): `¬ p ∣ a → Λ^a(Ind(h)) ∈ I_p`. -/
theorem extMap_cyclicIndOp_inIp_of_not_dvd (p : ℕ) [Fact p.Prime] [CharP K p] {d : ℕ}
    {h : Module.End K (Fin d → K)} (hh : IsUnipotent h) {a : ℕ} (hndvd : ¬ p ∣ a) :
    InIp p (extMap a (cyclicIndOp K p h)) := by
  have hp : p.Prime := Fact.out
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · intro c _
    have ha_pos : 0 < a := Nat.pos_of_ne_zero fun h0 ↦ hndvd (h0 ▸ dvd_zero p)
    exact blockCount_extMap_of_finrank_lt (cyclicIndOp K p h)
      (by rw [Module.finrank_pi_fintype]; simp [ha_pos]) c
  · intro c hc
    rw [pdExtOp_split_inIp p hd hh a c hc]
    haveI : IsEmpty {s : Set.powersetCard (Fin (p * d)) a //
        ∀ j : Fin p, (pdSlice hd s.1 j).card = (pdSlice hd s.1 ⟨0, hp.pos⟩).card} :=
      ⟨fun ⟨s, hs⟩ ↦ hndvd ⟨(pdSlice hd s.1 ⟨0, hp.pos⟩).card, by
        have hsum : ∑ j : Fin p, (pdSlice hd s.1 j).card = p * (pdSlice hd s.1 ⟨0, hp.pos⟩).card := by
          rw [Finset.sum_congr rfl fun j _ ↦ hs j]; simp
        exact ((pdSlice_card_sum hd s.1).symm.trans hsum).symm.trans s.2 |>.symm⟩⟩
    exact blockCount_of_subsingleton _ c

/-- Graded tensor induction (degrees `p * b`): for odd prime `p`,
`Λ^(p * b)(Ind(h)) ≡ Ten(Λ^b(h)) (mod I_p)`. -/
theorem extMap_cyclicIndOp_sameModIp_tenOp (p : ℕ) [Fact p.Prime] [CharP K p] (hp_odd : Odd p)
    {d : ℕ} {h : Module.End K (Fin d → K)} (hh : IsUnipotent h) (b : ℕ) :
    SameModIp p (extMap (p * b) (cyclicIndOp K p h)) (tenOp K p (extMapBasisOp b h)) := by
  have hp : p.Prime := Fact.out
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · intro c _
    rcases Nat.eq_zero_or_pos b with rfl | hb_pos
    · rw [mul_zero, blockCount_extMap_zero]
      have hcard1 : Fintype.card (Set.powersetCard (Fin 0) 0) = 1 :=
        Fintype.card_eq_one_iff.mpr ⟨⟨∅, rfl⟩, fun ⟨_, hs⟩ ↦ Subtype.ext (Finset.card_eq_zero.mp hs)⟩
      have hdim : finrank K ((Fin p → Set.powersetCard (Fin 0) 0) → K) = 1 := by
        rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fun, Fintype.card_fin, hcard1, one_pow]
      have hten_id : tenOp K p (extMapBasisOp 0 h) = 1 := by
        have h1 : extMapBasisOp 0 h = 1 := LinearMap.ext fun _ ↦ by
          simp only [extMapBasisOp, extMap_zero, LinearMap.comp_apply, LinearEquiv.coe_coe,
            Module.End.one_apply, LinearEquiv.apply_symm_apply]
        refine LinearMap.ext fun v ↦ funext fun α ↦ ?_
        rw [tenOp_apply_eq, h1, Module.End.one_apply, Finset.sum_eq_single (α ⟨0, hp.pos⟩)]
        · simp only [Module.End.one_apply, Pi.single_eq_same, one_mul]
          exact congrArg v (funext fun j ↦ Subtype.ext
            ((Finset.card_eq_zero.mp (Function.update α ⟨0, hp.pos⟩ (α ⟨0, hp.pos⟩) _).2).trans
              (Finset.card_eq_zero.mp (α j).2).symm))
        · intro x _ hne
          exact absurd (Subtype.ext ((Finset.card_eq_zero.mp x.2).trans (Finset.card_eq_zero.mp (α ⟨0, hp.pos⟩).2).symm)) hne
        · intro hm; exact absurd (Finset.mem_univ _) hm
      rw [hten_id, blockCount_one, hdim]
    · rw [blockCount_extMap_of_finrank_lt (cyclicIndOp K p h)
        (by rw [Module.finrank_pi_fintype]; simp [Nat.mul_pos hp.pos hb_pos]) c]
      haveI : IsEmpty (Fin p → Set.powersetCard (Fin 0) b) := ⟨fun f ↦ by
        have hcard := (f ⟨0, hp.pos⟩).2
        rw [Finset.eq_empty_of_isEmpty (f ⟨0, hp.pos⟩).1, Finset.card_empty] at hcard; omega⟩
      exact (blockCount_of_subsingleton _ c).symm
  · obtain ⟨eConst, heConst⟩ := pdExtOp_const_conj_tenOp (K := K) p hp_odd hd h b
    intro c hc
    rw [pdExtOp_split_inIp p hd hh (p * b) c hc]
    exact blockCount_conj _ _ eConst heConst c

/-- In characteristic `p`, `jordanBlock K (p * e)` (`1 ≤ e`) is conjugate to
`cyclicIndOp K p (jordanBlock K e)`. -/
theorem exists_equiv_cyclicIndOp_jordanBlock (p : ℕ) [Fact p.Prime] [CharP K p] {e : ℕ}
    (he : 1 ≤ e) :
    ∃ eqv : (Fin p → Fin e → K) ≃ₗ[K] (Fin (p * e) → K),
      ∀ v, eqv (cyclicIndOp K p (jordanBlock K e) v) = jordanBlock K (p * e) (eqv v) := by
  have hp : p.Prime := Fact.out
  refine exists_linearEquiv_of_blockCount_eq
    (isUnipotent_cyclicIndOp p (isUnipotent_jordanBlock K e))
    (isUnipotent_jordanBlock K (p * e)) fun c ↦ ?_
  rw [blockCount_jordanBlock K (Nat.mul_pos hp.pos he) c]
  by_cases hdvd : p ∣ c
  · obtain ⟨m, rfl⟩ := hdvd
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp [Nat.ne_of_gt (Nat.mul_pos hp.pos he)]
    · rw [(blockCount_cyclicIndOp p (isUnipotent_jordanBlock K e)).2 m hm, blockCount_jordanBlock K he m]
      simp [mul_right_inj' hp.ne_zero]
  · rw [(blockCount_cyclicIndOp p (isUnipotent_jordanBlock K e)).1 c hdvd,
      if_neg fun h ↦ hdvd (h ▸ dvd_mul_right p e)]

/-- For prime `p` in char `p`, `1 ≤ e`, and `¬ p ∣ a`, `Λ^a(J_{p * e}) ∈ I_p`. -/
theorem extMap_jordanBlock_mul_prime_inIp (p : ℕ) [Fact p.Prime] [CharP K p] {e : ℕ}
    (he : 1 ≤ e) {a : ℕ} (hndvd : ¬ p ∣ a) :
    InIp p (extMap a (jordanBlock K (p * e))) := by
  obtain ⟨eqv, heqv⟩ := exists_equiv_cyclicIndOp_jordanBlock (K := K) p he
  intro c hc
  rw [← blockCount_extMap_conj eqv heqv a c]
  exact extMap_cyclicIndOp_inIp_of_not_dvd p (isUnipotent_jordanBlock K e) hndvd c hc

/-- For odd prime `p` in char `p`, `1 ≤ e`, and any `b : ℕ`,
`Λ^(p * b)(J_{p * e}) ≡ Ten(Λ^b(J_e)) (mod I_p)`. -/
theorem extMap_jordanBlock_mul_prime_sameModIp (p : ℕ) [Fact p.Prime] [CharP K p]
    (hp_odd : Odd p) {e : ℕ} (he : 1 ≤ e) (b : ℕ) :
    SameModIp p (extMap (p * b) (jordanBlock K (p * e)))
      (tenOp K p (extMapBasisOp b (jordanBlock K e))) := by
  obtain ⟨eqv, heqv⟩ := exists_equiv_cyclicIndOp_jordanBlock (K := K) p he
  intro c hc
  rw [← blockCount_extMap_conj eqv heqv (p * b) c]
  exact extMap_cyclicIndOp_sameModIp_tenOp p hp_odd (isUnipotent_jordanBlock K e) b c hc

end GradedTensorInduction

end

end OddPJordan
