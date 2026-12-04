module

public import OddPJordan.Theorem3And67
public import OddPJordan.VerPAndGreenRecurrence
public import Mathlib.LinearAlgebra.PiTensorProduct.Finite

set_option linter.style.header false

/-!
# Radical Lemma (Theorem A), Layer Splitting (Corollary B), and Commuting Form (Corollary C)

Formalizes the independently verified theorems of `results/half-spin-oddp-kgen-phi-extend.md`
(§§1, 3–4, `25a6757`, fact-checked in `results/half-spin-oddp-kgen-phi-factcheck-extend.md` §1,
`25a6757`, and `results/half-spin-oddp-ar-referee.md` §5, `4e66299`) over any field `K` of prime
characteristic `p`, with zero external axioms:

1. **Antisymmetrizer & Tensor Powers** (`extToTensorPow`, `tensorPowToExt`,
   `isNegligible_extMap_of_lt_prime`): for `k < p`, `Λ^k` is a `P`-equivariant direct summand of
   `⨂^k`, so `Λ^k(f)` is negligible whenever `f` is negligible.
2. **Theorem A (Radical Lemma)** (`kgen_phi_theoremA`): for any `D : End K M` with `D^p = 0`,
   any `ρ ∈ rad(End_P(M))` (killing every layer `F_1, …, F_p`), and any `n : ℕ`,
   `Λ^n(1 + ρ) - 1` is negligible (`F_c(Λ^n(1 + ρ)) = id` for all `1 ≤ c < p`). Proved over any
   char-`p` field `K` via finite block LDU factorization (no algebraic closure or Lie algebras).
3. **Corollary B (Layer Splitting)** (`kgen_phi_corollaryB`): for any commuting pair `(D, x)`
   with `D^p = 0` and invertible `x` (in particular unipotent `x`), the non-free `P`-layers
   `F_{c'}(Λ^n M)` (`1 ≤ c' < p`) are isomorphic as `K[x]`-modules to `F_{c'}(Λ^n M^split)`.
4. **Lemma 4.1** (`kgen_phi_lemma41`) and **Corollary C** (`kgen_phi_corollaryC`): `sdimSP` is a
   ring homomorphism on commuting `C_s × P`-modules, agrees with `sdim` on `C_{ps}`-modules via
   `sdim_eq_sum_bottomLayer` (Layer Formula N3), yields the split product formula for
   `sdimLambdaPoly p (jordanBlock K (k * s + r))`, and establishes
   `Q3a(s, r) ↔ Q_r(t) = P̄_(J_r)(-t)²` together with `s`-independence of `Q_r`.
-/

@[expose] public section

namespace OddPJordan

open Module SpinJordan OddPBarrier Polynomial
open scoped TensorProduct

/-! ### 1. Antisymmetrizer and negligibility of `Λ^k` for `k < p` -/

section Antisymmetrizer

variable {K M N : Type*} [Field K]
variable [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]

/-- `k`-fold tensor power `⨂[K] (_ : Fin k), M`. -/
abbrev TenPow (K M : Type*) [Field K] [AddCommGroup M] [Module K M] (k : ℕ) : Type _ :=
  PiTensorProduct K (fun _ : Fin k ↦ M)

/-- Canonical `K`-linear equivalence `TenPow K M 0 ≃ₗ[K] K`. -/
noncomputable def tenPowZeroEquiv (K M : Type*) [Field K] [AddCommGroup M] [Module K M] :
    TenPow K M 0 ≃ₗ[K] K :=
  PiTensorProduct.isEmptyEquiv (Fin 0)

/-- Canonical `K`-linear equivalence `TenPow K M (k + 1) ≃ₗ[K] M ⊗[K] TenPow K M k`. -/
noncomputable def tenPowSuccEquiv (K M : Type*) [Field K] [AddCommGroup M] [Module K M] (k : ℕ) :
    TenPow K M (k + 1) ≃ₗ[K] M ⊗[K] TenPow K M k :=
  let toF : TenPow K M (k + 1) →ₗ[K] M ⊗[K] TenPow K M k :=
    PiTensorProduct.lift
      { toFun := fun f ↦ f 0 ⊗ₜ[K] PiTensorProduct.tprod K (fun i : Fin k ↦ f i.succ)
        map_update_add' := fun f j x y ↦ by
          refine Fin.cases ?_ ?_ j
          · simp only [Function.update_self, TensorProduct.add_tmul]
            have hL : (fun i : Fin k ↦ Function.update f 0 (x + y) i.succ) =
                fun i : Fin k ↦ f i.succ := funext fun i ↦ by simp
            have h1 : (fun i : Fin k ↦ Function.update f 0 x i.succ) =
                fun i : Fin k ↦ f i.succ := funext fun i ↦ by simp
            have h2 : (fun i : Fin k ↦ Function.update f 0 y i.succ) =
                fun i : Fin k ↦ f i.succ := funext fun i ↦ by simp
            rw [hL, h1, h2]
          · intro i
            simp only [Function.update_of_ne (Fin.succ_ne_zero i).symm]
            have h1 : (fun j : Fin k ↦ Function.update f i.succ (x + y) j.succ) =
                Function.update (fun j : Fin k ↦ f j.succ) i (x + y) := by
              funext j; by_cases h : j = i
              · subst h; simp
              · have h' : j.succ ≠ i.succ := fun hEq ↦ h (Fin.succ_injective _ hEq)
                simp [h, h']
            have h2 : (fun j : Fin k ↦ Function.update f i.succ x j.succ) =
                Function.update (fun j : Fin k ↦ f j.succ) i x := by
              funext j; by_cases h : j = i
              · subst h; simp
              · have h' : j.succ ≠ i.succ := fun hEq ↦ h (Fin.succ_injective _ hEq)
                simp [h, h']
            have h3 : (fun j : Fin k ↦ Function.update f i.succ y j.succ) =
                Function.update (fun j : Fin k ↦ f j.succ) i y := by
              funext j; by_cases h : j = i
              · subst h; simp
              · have h' : j.succ ≠ i.succ := fun hEq ↦ h (Fin.succ_injective _ hEq)
                simp [h, h']
            rw [h1, h2, h3, MultilinearMap.map_update_add, TensorProduct.tmul_add]
        map_update_smul' := fun f j c x ↦ by
          refine Fin.cases ?_ ?_ j
          · simp only [Function.update_self, TensorProduct.smul_tmul']
            have h1 : (fun i : Fin k ↦ Function.update f 0 (c • x) i.succ) =
                fun i : Fin k ↦ f i.succ := funext fun i ↦ by simp
            have h2 : (fun i : Fin k ↦ Function.update f 0 x i.succ) =
                fun i : Fin k ↦ f i.succ := funext fun i ↦ by simp
            rw [h1, h2]
          · intro i
            simp only [Function.update_of_ne (Fin.succ_ne_zero i).symm]
            have h1 : (fun j : Fin k ↦ Function.update f i.succ (c • x) j.succ) =
                Function.update (fun j : Fin k ↦ f j.succ) i (c • x) := by
              funext j; by_cases h : j = i
              · subst h; simp
              · have h' : j.succ ≠ i.succ := fun hEq ↦ h (Fin.succ_injective _ hEq)
                simp [h, h']
            have h2 : (fun j : Fin k ↦ Function.update f i.succ x j.succ) =
                Function.update (fun j : Fin k ↦ f j.succ) i x := by
              funext j; by_cases h : j = i
              · subst h; simp
              · have h' : j.succ ≠ i.succ := fun hEq ↦ h (Fin.succ_injective _ hEq)
                simp [h, h']
            rw [h1, h2, MultilinearMap.map_update_smul, TensorProduct.tmul_smul] }
  let invF : M ⊗[K] TenPow K M k →ₗ[K] TenPow K M (k + 1) :=
    TensorProduct.lift
      { toFun := fun m ↦
          PiTensorProduct.lift
            { toFun := fun g ↦ PiTensorProduct.tprod K (Fin.cons (α := fun _ ↦ M) m g)
              map_update_add' := fun g i x y ↦ by
                have h1 : Fin.cons (α := fun _ ↦ M) m (Function.update g i (x + y)) =
                    Function.update (Fin.cons (α := fun _ ↦ M) m g) i.succ (x + y) := by
                  funext j
                  refine Fin.cases
                    (by simp [Function.update_of_ne (Fin.succ_ne_zero i).symm]) (fun t ↦ ?_) j
                  by_cases h : t = i
                  · subst h; simp
                  · have h' : t.succ ≠ i.succ := fun hEq ↦ h (Fin.succ_injective _ hEq)
                    simp [h, h']
                have h2 : Fin.cons (α := fun _ ↦ M) m (Function.update g i x) =
                    Function.update (Fin.cons (α := fun _ ↦ M) m g) i.succ x := by
                  funext j
                  refine Fin.cases
                    (by simp [Function.update_of_ne (Fin.succ_ne_zero i).symm]) (fun t ↦ ?_) j
                  by_cases h : t = i
                  · subst h; simp
                  · have h' : t.succ ≠ i.succ := fun hEq ↦ h (Fin.succ_injective _ hEq)
                    simp [h, h']
                have h3 : Fin.cons (α := fun _ ↦ M) m (Function.update g i y) =
                    Function.update (Fin.cons (α := fun _ ↦ M) m g) i.succ y := by
                  funext j
                  refine Fin.cases
                    (by simp [Function.update_of_ne (Fin.succ_ne_zero i).symm]) (fun t ↦ ?_) j
                  by_cases h : t = i
                  · subst h; simp
                  · have h' : t.succ ≠ i.succ := fun hEq ↦ h (Fin.succ_injective _ hEq)
                    simp [h, h']
                rw [h1, h2, h3, MultilinearMap.map_update_add]
              map_update_smul' := fun g i c x ↦ by
                have h1 : Fin.cons (α := fun _ ↦ M) m (Function.update g i (c • x)) =
                    Function.update (Fin.cons (α := fun _ ↦ M) m g) i.succ (c • x) := by
                  funext j
                  refine Fin.cases
                    (by simp [Function.update_of_ne (Fin.succ_ne_zero i).symm]) (fun t ↦ ?_) j
                  by_cases h : t = i
                  · subst h; simp
                  · have h' : t.succ ≠ i.succ := fun hEq ↦ h (Fin.succ_injective _ hEq)
                    simp [h, h']
                have h2 : Fin.cons (α := fun _ ↦ M) m (Function.update g i x) =
                    Function.update (Fin.cons (α := fun _ ↦ M) m g) i.succ x := by
                  funext j
                  refine Fin.cases
                    (by simp [Function.update_of_ne (Fin.succ_ne_zero i).symm]) (fun t ↦ ?_) j
                  by_cases h : t = i
                  · subst h; simp
                  · have h' : t.succ ≠ i.succ := fun hEq ↦ h (Fin.succ_injective _ hEq)
                    simp [h, h']
                rw [h1, h2, MultilinearMap.map_update_smul] }
        map_add' := fun m₁ m₂ ↦ by
          apply PiTensorProduct.ext; apply MultilinearMap.ext; intro g
          simp only [LinearMap.compMultilinearMap_apply, LinearMap.add_apply,
            PiTensorProduct.lift.tprod, MultilinearMap.coe_mk]
          have h1 : Fin.cons (α := fun _ ↦ M) (m₁ + m₂) g =
              Function.update (Fin.cons (α := fun _ ↦ M) m₁ g) 0 (m₁ + m₂) := by
            funext j; refine Fin.cases (by simp) (fun t ↦ by simp) j
          have h2 : Fin.cons (α := fun _ ↦ M) m₁ g =
              Function.update (Fin.cons (α := fun _ ↦ M) m₁ g) 0 m₁ := by
            funext j; refine Fin.cases (by simp) (fun t ↦ by simp) j
          have h3 : Fin.cons (α := fun _ ↦ M) m₂ g =
              Function.update (Fin.cons (α := fun _ ↦ M) m₁ g) 0 m₂ := by
            funext j; refine Fin.cases (by simp) (fun t ↦ by simp) j
          rw [h1, MultilinearMap.map_update_add, ← h2, ← h3]
        map_smul' := fun c m ↦ by
          apply PiTensorProduct.ext; apply MultilinearMap.ext; intro g
          simp only [LinearMap.compMultilinearMap_apply, LinearMap.smul_apply, RingHom.id_apply,
            PiTensorProduct.lift.tprod, MultilinearMap.coe_mk]
          have h1 : Fin.cons (α := fun _ ↦ M) (c • m) g =
              Function.update (Fin.cons (α := fun _ ↦ M) m g) 0 (c • m) := by
            funext j; refine Fin.cases (by simp) (fun t ↦ by simp) j
          have h2 : Fin.cons (α := fun _ ↦ M) m g =
              Function.update (Fin.cons (α := fun _ ↦ M) m g) 0 m := by
            funext j; refine Fin.cases (by simp) (fun t ↦ by simp) j
          rw [h1, MultilinearMap.map_update_smul, ← h2] }
  LinearEquiv.ofLinearMap toF invF
    (by
      apply TensorProduct.ext'; intro m z
      induction z using PiTensorProduct.induction_on with
      | smul_tprod c g =>
        simp only [LinearMap.comp_apply, LinearMap.id_apply, TensorProduct.tmul_smul, map_smul,
          invF, toF, TensorProduct.lift.tmul, LinearMap.coe_mk, AddHom.coe_mk,
          PiTensorProduct.lift.tprod, MultilinearMap.coe_mk, Fin.cons_zero, Fin.cons_succ]
      | add x y hx hy => simp [TensorProduct.tmul_add, map_add, hx, hy])
    (by
      apply PiTensorProduct.ext; apply MultilinearMap.ext; intro f
      simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, LinearMap.id_apply,
        toF, invF, PiTensorProduct.lift.tprod, MultilinearMap.coe_mk, TensorProduct.lift.tmul,
        LinearMap.coe_mk, AddHom.coe_mk]
      exact congrArg (PiTensorProduct.tprod K)
        (funext fun j ↦ Fin.cases rfl (fun _ ↦ rfl) j))

@[simp]
lemma tenPowSuccEquiv_tprod (k : ℕ) (f : Fin (k + 1) → M) :
    tenPowSuccEquiv K M k (PiTensorProduct.tprod K f) =
      f 0 ⊗ₜ[K] PiTensorProduct.tprod K (fun i : Fin k ↦ f i.succ) := by
  simp [tenPowSuccEquiv]

/-- The `P`-nilpotent difference `⨂^k(1 + D) - 1` on `TenPow K M k`. -/
noncomputable def tenPowDiff (D : Module.End K M) (k : ℕ) : Module.End K (TenPow K M k) :=
  PiTensorProduct.map (fun _ : Fin k ↦ (1 + D : Module.End K M)) - 1

lemma tenPowDiff_zero (D : Module.End K M) :
    tenPowDiff D 0 = 0 := by
  apply PiTensorProduct.ext; apply MultilinearMap.ext; intro f
  simp only [LinearMap.compMultilinearMap_apply, tenPowDiff, LinearMap.sub_apply,
    Module.End.one_apply, LinearMap.zero_apply, PiTensorProduct.map_tprod, sub_eq_zero]
  exact congrArg (PiTensorProduct.tprod K) (funext fun i ↦ Fin.elim0 i)

lemma tenPowSuccEquiv_tenPowDiff (D : Module.End K M) (k : ℕ) (z : TenPow K M (k + 1)) :
    tenPowSuccEquiv K M k (tenPowDiff D (k + 1) z) =
      tensorDiff D (tenPowDiff D k) (tenPowSuccEquiv K M k z) := by
  induction z using PiTensorProduct.induction_on with
  | smul_tprod c f =>
    simp only [map_smul, tenPowDiff, LinearMap.sub_apply, Module.End.one_apply,
      PiTensorProduct.map_tprod, tenPowSuccEquiv_tprod, tensorDiff,
      TensorProduct.map_tmul, LinearMap.add_apply, add_sub_cancel, map_sub]
  | add x y hx hy => simp [map_add, hx, hy]

lemma tenPowDiff_pow_prime (p : ℕ) [Fact p.Prime] [CharP K p]
    {D : Module.End K M} (hD : D ^ p = 0) (k : ℕ) :
    tenPowDiff D k ^ p = 0 := by
  induction k with
  | zero =>
    rw [tenPowDiff_zero, zero_pow (Fact.out : Nat.Prime p).ne_zero]
  | succ k ih =>
    have htd : tensorDiff D (tenPowDiff D k) ^ p = 0 := tensorDiff_pow_prime p hD ih
    have hconj : ∀ t (z : TenPow K M (k + 1)),
        tenPowSuccEquiv K M k ((tenPowDiff D (k + 1) ^ t) z) =
          (tensorDiff D (tenPowDiff D k) ^ t) (tenPowSuccEquiv K M k z) := fun t ↦ by
      induction t with
      | zero => intro z; simp
      | succ t iht =>
        intro z
        rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply,
          tenPowSuccEquiv_tenPowDiff, iht]
    apply LinearMap.ext; intro z
    apply (tenPowSuccEquiv K M k).injective
    rw [hconj p z, htd, LinearMap.zero_apply, LinearMap.zero_apply, map_zero]

/-- Tensor-power negligibility: if `f : M →ₗ[K] N` is negligible, `DM^p = 0`, `DN^p = 0`, and
`1 ≤ k`, then `⨂^k f : TenPow K M k →ₗ[K] TenPow K N k` is negligible. -/
theorem isNegligible_tenPow_map (p : ℕ) [Fact p.Prime] [CharP K p]
    [FiniteDimensional K M] [FiniteDimensional K N]
    {DM : Module.End K M} {DN : Module.End K N}
    (hDM : DM ^ p = 0) (_hDN : DN ^ p = 0)
    {f : M →ₗ[K] N} (hf : IsNegligible DM DN f) {k : ℕ} (hk : 1 ≤ k) :
    IsNegligible (tenPowDiff DM k) (tenPowDiff DN k)
      (PiTensorProduct.map (fun _ : Fin k ↦ f)) := by
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0) with ⟨k', rfl⟩
  have hmap_equiv : ∀ z : TenPow K M (k' + 1),
      tenPowSuccEquiv K N k' (PiTensorProduct.map (fun _ : Fin (k' + 1) ↦ f) z) =
        TensorProduct.map f (PiTensorProduct.map (fun _ : Fin k' ↦ f))
          (tenPowSuccEquiv K M k' z) := fun z ↦ by
    induction z using PiTensorProduct.induction_on with
    | smul_tprod c g => simp
    | add x y hx hy => simp [map_add, hx, hy]
  have hcomp_eq : TensorProduct.map f (PiTensorProduct.map (fun _ : Fin k' ↦ f)) =
      (LinearMap.lTensor N (PiTensorProduct.map (fun _ : Fin k' ↦ f))).comp
        (LinearMap.rTensor (TenPow K M k') f) := by
    apply TensorProduct.ext'; intro m z; simp
  have hl_comm : ∀ x, LinearMap.lTensor N (PiTensorProduct.map (fun _ : Fin k' ↦ f))
      (tensorDiff DN (tenPowDiff DM k') x) =
      tensorDiff DN (tenPowDiff DN k')
        (LinearMap.lTensor N (PiTensorProduct.map (fun _ : Fin k' ↦ f)) x) := fun x ↦ by
    have hfk : ∀ z, PiTensorProduct.map (fun _ : Fin k' ↦ f) (tenPowDiff DM k' z) =
        tenPowDiff DN k' (PiTensorProduct.map (fun _ : Fin k' ↦ f) z) := fun z ↦ by
      induction z using PiTensorProduct.induction_on with
      | smul_tprod c g =>
        simp only [map_smul, tenPowDiff, LinearMap.sub_apply, Module.End.one_apply, map_sub,
          PiTensorProduct.map_tprod]
        congr 2
        exact congrArg (PiTensorProduct.tprod K) (funext fun i ↦ by
          simp only [LinearMap.add_apply, Module.End.one_apply, map_add, hf.1])
      | add a b ha hb => simp [map_add, ha, hb]
    induction x using TensorProduct.inductionOn with
    | tmul n z =>
      simp only [tensorDiff, LinearMap.sub_apply, Module.End.one_apply, LinearMap.lTensor_tmul,
        TensorProduct.map_tmul, LinearMap.add_apply, map_sub, map_add, hfk]
    | add a b ha hb => simp [map_add, ha, hb]
  have hneg_tensor : IsNegligible (tensorDiff DM (tenPowDiff DM k'))
      (tensorDiff DN (tenPowDiff DN k'))
      (TensorProduct.map f (PiTensorProduct.map (fun _ : Fin k' ↦ f))) := by
    rw [hcomp_eq]
    exact isNegligible_comp_left
      (isNegligible_tensor_right p (tenPowDiff_pow_prime p hDM k') hf) hl_comm
  have hfact : PiTensorProduct.map (fun _ : Fin (k' + 1) ↦ f) =
      (tenPowSuccEquiv K N k').symm.toLinearMap.comp
        ((TensorProduct.map f (PiTensorProduct.map (fun _ : Fin k' ↦ f))).comp
          (tenPowSuccEquiv K M k').toLinearMap) := by
    apply LinearMap.ext; intro z
    apply (tenPowSuccEquiv K N k').injective
    simp [hmap_equiv]
  rw [hfact]
  exact isNegligible_comp_left
    (isNegligible_comp_right hneg_tensor (tenPowSuccEquiv_tenPowDiff DM k'))
    (fun z ↦ (tenPowSuccEquiv K N k').injective (by
      simp only [LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
      have h := tenPowSuccEquiv_tenPowDiff DN k' ((tenPowSuccEquiv K N k').symm z)
      rw [LinearEquiv.apply_symm_apply] at h
      exact h.symm))

/-- If `ρ : End K M` is negligible and `DM^p = 0`, then `⨂^k(1 + ρ) - 1` is negligible. -/
theorem isNegligible_tenPow_one_add_sub_one (p : ℕ) [Fact p.Prime] [CharP K p]
    [FiniteDimensional K M] {DM : Module.End K M} (hDM : DM ^ p = 0)
    {ρ : Module.End K M} (hρ : IsNegligible DM DM ρ) (k : ℕ) :
    IsNegligible (tenPowDiff DM k) (tenPowDiff DM k)
      (PiTensorProduct.map (fun _ : Fin k ↦ (1 + ρ : Module.End K M)) - 1) := by
  induction k with
  | zero =>
    have h0 : PiTensorProduct.map (fun _ : Fin 0 ↦ (1 + ρ : Module.End K M)) - 1 = 0 := by
      apply PiTensorProduct.ext; apply MultilinearMap.ext; intro f
      simp only [LinearMap.compMultilinearMap_apply, LinearMap.sub_apply, Module.End.one_apply,
        LinearMap.zero_apply, PiTensorProduct.map_tprod, sub_eq_zero]
      exact congrArg (PiTensorProduct.tprod K) (funext fun i ↦ Fin.elim0 i)
    rw [h0]
    exact isNegligible_zero _ _
  | succ k ih =>
    let Fk : Module.End K (TenPow K M k) :=
      PiTensorProduct.map (fun _ : Fin k ↦ (1 + ρ : Module.End K M))
    have hmap_equiv : ∀ z : TenPow K M (k + 1),
        tenPowSuccEquiv K M k
          ((PiTensorProduct.map (fun _ : Fin (k + 1) ↦ (1 + ρ : Module.End K M)) - 1) z) =
        ((TensorProduct.map (1 + ρ) Fk - 1 : Module.End K (M ⊗[K] TenPow K M k)))
          (tenPowSuccEquiv K M k z) := fun z ↦ by
      induction z using PiTensorProduct.induction_on with
      | smul_tprod c g => simp [Fk, map_sub]
      | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
    have hsplit : (TensorProduct.map (1 + ρ) Fk - 1 : Module.End K (M ⊗[K] TenPow K M k)) =
        (LinearMap.rTensor (TenPow K M k) ρ).comp (LinearMap.lTensor M Fk) +
        LinearMap.lTensor M (Fk - 1) := by
      apply TensorProduct.ext'; intro m z
      simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply,
        Module.End.one_apply, TensorProduct.map_tmul, LinearMap.rTensor_tmul,
        LinearMap.lTensor_tmul, TensorProduct.add_tmul, TensorProduct.tmul_sub]
      abel
    have hFk_comm : ∀ x, LinearMap.lTensor M Fk (tensorDiff DM (tenPowDiff DM k) x) =
        tensorDiff DM (tenPowDiff DM k) (LinearMap.lTensor M Fk x) := fun x ↦ by
      have hFk_d : ∀ z, Fk (tenPowDiff DM k z) = tenPowDiff DM k (Fk z) := fun z ↦ by
        induction z using PiTensorProduct.induction_on with
        | smul_tprod c g =>
          simp only [Fk, map_smul, tenPowDiff, LinearMap.sub_apply, Module.End.one_apply,
            map_sub, PiTensorProduct.map_tprod]
          congr 2
          exact congrArg (PiTensorProduct.tprod K) (funext fun i ↦ by
            simp only [LinearMap.add_apply, Module.End.one_apply, map_add, hρ.1]; abel)
        | add a b ha hb => simp [map_add, ha, hb]
      induction x using TensorProduct.inductionOn with
      | tmul m z =>
        simp only [tensorDiff, LinearMap.sub_apply, Module.End.one_apply, LinearMap.lTensor_tmul,
          TensorProduct.map_tmul, LinearMap.add_apply, map_sub, map_add, hFk_d]
      | add a b ha hb => simp [map_add, ha, hb]
    have hneg_tensor : IsNegligible (tensorDiff DM (tenPowDiff DM k))
        (tensorDiff DM (tenPowDiff DM k)) (TensorProduct.map (1 + ρ) Fk - 1) := by
      rw [hsplit]
      exact isNegligible_add
        (isNegligible_comp_right
          (isNegligible_tensor_right p (tenPowDiff_pow_prime p hDM k) hρ) hFk_comm)
        (isNegligible_tensor_left p hDM ih)
    have hconj : PiTensorProduct.map (fun _ : Fin (k + 1) ↦ (1 + ρ : Module.End K M)) - 1 =
        (tenPowSuccEquiv K M k).symm.conj (TensorProduct.map (1 + ρ) Fk - 1) := by
      apply LinearMap.ext; intro z
      apply (tenPowSuccEquiv K M k).injective
      rw [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearMap.comp_apply,
        LinearEquiv.coe_coe, LinearEquiv.coe_coe, LinearEquiv.symm_symm,
        LinearEquiv.apply_symm_apply]
      exact hmap_equiv z
    rw [hconj]
    exact isNegligible_conj (tenPowSuccEquiv K M k).symm
      (fun z ↦ (tenPowSuccEquiv K M k).injective (by
        rw [LinearEquiv.apply_symm_apply, tenPowSuccEquiv_tenPowDiff,
          LinearEquiv.apply_symm_apply]))
      hneg_tensor

/-- Antisymmetrization map `ι_k : ⋀^k M →ₗ[K] ⨂^k M` sending
`v_1 ∧ … ∧ v_k ↦ ∑_{σ ∈ S_k} sgn(σ) • (v_{σ 1} ⊗ … ⊗ v_{σ k})`. -/
noncomputable def extToTensorPow (K M : Type*) [Field K] [AddCommGroup M] [Module K M] (k : ℕ) :
    (⋀[K]^k M) →ₗ[K] TenPow K M k :=
  exteriorPower.alternatingMapLinearEquiv
    { toFun := fun f ↦ ∑ σ : Equiv.Perm (Fin k),
        (Equiv.Perm.sign σ : ℤ) • PiTensorProduct.tprod K (f ∘ σ)
      map_update_add' := fun f i x y ↦ by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun σ _ ↦ ?_
        have h1 : Function.update f i (x + y) ∘ σ =
            Function.update (f ∘ σ) (σ.symm i) (x + y) := by
          funext j; by_cases h : j = σ.symm i
          · subst h; simp
          · have h' : σ j ≠ i := fun hEq ↦ h (by rw [← hEq, Equiv.symm_apply_apply])
            simp [h, h']
        have h2 : Function.update f i x ∘ σ = Function.update (f ∘ σ) (σ.symm i) x := by
          funext j; by_cases h : j = σ.symm i
          · subst h; simp
          · have h' : σ j ≠ i := fun hEq ↦ h (by rw [← hEq, Equiv.symm_apply_apply])
            simp [h, h']
        have h3 : Function.update f i y ∘ σ = Function.update (f ∘ σ) (σ.symm i) y := by
          funext j; by_cases h : j = σ.symm i
          · subst h; simp
          · have h' : σ j ≠ i := fun hEq ↦ h (by rw [← hEq, Equiv.symm_apply_apply])
            simp [h, h']
        rw [h1, h2, h3, MultilinearMap.map_update_add, zsmul_add]
      map_update_smul' := fun f i c x ↦ by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun σ _ ↦ ?_
        have h1 : Function.update f i (c • x) ∘ σ =
            Function.update (f ∘ σ) (σ.symm i) (c • x) := by
          funext j; by_cases h : j = σ.symm i
          · subst h; simp
          · have h' : σ j ≠ i := fun hEq ↦ h (by rw [← hEq, Equiv.symm_apply_apply])
            simp [h, h']
        have h2 : Function.update f i x ∘ σ = Function.update (f ∘ σ) (σ.symm i) x := by
          funext j; by_cases h : j = σ.symm i
          · subst h; simp
          · have h' : σ j ≠ i := fun hEq ↦ h (by rw [← hEq, Equiv.symm_apply_apply])
            simp [h, h']
        rw [h1, h2, MultilinearMap.map_update_smul, smul_comm]
      map_eq_zero_of_eq' := fun f i j hEq hne ↦ by
        let τ : Equiv.Perm (Fin k) := Equiv.swap i j
        have hτ_f : ∀ σ : Equiv.Perm (Fin k), f ∘ (τ * σ) = f ∘ σ := fun σ ↦ by
          funext t
          change f (Equiv.swap i j (σ t)) = f (σ t)
          by_cases h1 : σ t = i
          · rw [h1, Equiv.swap_apply_left, hEq]
          · by_cases h2 : σ t = j
            · rw [h2, Equiv.swap_apply_right, hEq]
            · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
        have hτ_sgn : Equiv.Perm.sign τ = -1 := Equiv.Perm.sign_swap hne
        let sEven := Finset.univ.filter (fun σ : Equiv.Perm (Fin k) ↦ Equiv.Perm.sign σ = 1)
        let sOdd := Finset.univ.filter (fun σ : Equiv.Perm (Fin k) ↦ Equiv.Perm.sign σ = -1)
        have hdisj : Disjoint sEven sOdd := Finset.disjoint_filter.mpr fun σ _ h1 h2 ↦ by
          have := h1.symm.trans h2; exact absurd this (by decide)
        have hunion : sEven ∪ sOdd = Finset.univ := by
          ext σ; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
            iff_true, sEven, sOdd]
          exact Int.units_eq_one_or (Equiv.Perm.sign σ)
        rw [← hunion, Finset.sum_union hdisj]
        have hbij : ∑ σ ∈ sOdd, (Equiv.Perm.sign σ : ℤ) • PiTensorProduct.tprod K (f ∘ σ) =
            -(∑ σ ∈ sEven, (Equiv.Perm.sign σ : ℤ) • PiTensorProduct.tprod K (f ∘ σ)) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_bij (fun σ _ ↦ τ * σ) ?_ ?_ ?_ ?_
          · intro σ hσ
            have h1 := (Finset.mem_filter.mp hσ).2
            rw [Finset.mem_filter]
            exact ⟨Finset.mem_univ _, by rw [map_mul, hτ_sgn, h1]; decide⟩
          · intro σ₁ _ σ₂ _ h; exact mul_left_cancel h
          · intro σ hσ
            have h1 := (Finset.mem_filter.mp hσ).2
            refine ⟨τ * σ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              rw [map_mul, hτ_sgn, h1]; decide⟩, by
              rw [← mul_assoc, Equiv.swap_mul_self, one_mul]⟩
          · intro σ hσ
            have h1 := (Finset.mem_filter.mp hσ).2
            rw [hτ_f σ, map_mul, hτ_sgn, h1]
            simp
        rw [hbij, add_neg_cancel] }

@[simp]
lemma extToTensorPow_ιMulti (k : ℕ) (f : Fin k → M) :
    extToTensorPow K M k (exteriorPower.ιMulti K k f) =
      ∑ σ : Equiv.Perm (Fin k), (Equiv.Perm.sign σ : ℤ) • PiTensorProduct.tprod K (f ∘ σ) := by
  simp [extToTensorPow]

/-- Projection map `π_k : ⨂^k M →ₗ[K] ⋀^k M` sending `v_1 ⊗ … ⊗ v_k ↦ v_1 ∧ … ∧ v_k`. -/
noncomputable def tensorPowToExt (K M : Type*) [Field K] [AddCommGroup M] [Module K M] (k : ℕ) :
    TenPow K M k →ₗ[K] (⋀[K]^k M) :=
  PiTensorProduct.lift (exteriorPower.ιMulti K k).toMultilinearMap

@[simp]
lemma tensorPowToExt_tprod (k : ℕ) (f : Fin k → M) :
    tensorPowToExt K M k (PiTensorProduct.tprod K f) = exteriorPower.ιMulti K k f := by
  simp [tensorPowToExt]

lemma tensorPowToExt_comp_extToTensorPow (k : ℕ) :
    (tensorPowToExt K M k).comp (extToTensorPow K M k) =
      ((k.factorial : K) • LinearMap.id : Module.End K (⋀[K]^k M)) := by
  apply exteriorPower.linearMap_ext; ext f
  simp only [LinearMap.compAlternatingMap_apply, LinearMap.comp_apply, LinearMap.smul_apply,
    LinearMap.id_apply, extToTensorPow_ιMulti, map_sum, map_zsmul, tensorPowToExt_tprod]
  have hterm : ∀ σ : Equiv.Perm (Fin k),
      (Equiv.Perm.sign σ : ℤ) • exteriorPower.ιMulti K k (f ∘ σ) =
        exteriorPower.ιMulti K k f := fun σ ↦ by
    rw [(exteriorPower.ιMulti K k).map_perm, Units.smul_def, smul_smul]
    have h1 : (Equiv.Perm.sign σ : ℤ) * (Equiv.Perm.sign σ : ℤ) = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
    rw [h1, one_smul]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  rw [Nat.cast_smul_eq_nsmul K]

lemma extToTensorPow_naturality (k : ℕ) (f : M →ₗ[K] N) :
    (PiTensorProduct.map (fun _ : Fin k ↦ f)).comp (extToTensorPow K M k) =
      (extToTensorPow K N k).comp (exteriorPower.map k f) := by
  apply exteriorPower.linearMap_ext; ext u
  simp only [LinearMap.compAlternatingMap_apply, LinearMap.comp_apply, extToTensorPow_ιMulti,
    exteriorPower.map_apply_ιMulti, map_sum, map_zsmul, PiTensorProduct.map_tprod]
  rfl

lemma tensorPowToExt_naturality (k : ℕ) (f : M →ₗ[K] N) :
    (exteriorPower.map k f).comp (tensorPowToExt K M k) =
      (tensorPowToExt K N k).comp (PiTensorProduct.map (fun _ : Fin k ↦ f)) := by
  apply PiTensorProduct.ext; apply MultilinearMap.ext; intro u
  simp [exteriorPower.map_apply_ιMulti]
  rfl

lemma extToTensorPow_comm_diff (DM : Module.End K M) (k : ℕ) (x : ⋀[K]^k M) :
    extToTensorPow K M k ((extMap k (1 + DM) - 1) x) =
      tenPowDiff DM k (extToTensorPow K M k x) := by
  have h := LinearMap.congr_fun (extToTensorPow_naturality k (1 + DM)) x
  simp only [LinearMap.comp_apply] at h
  simp only [tenPowDiff, LinearMap.sub_apply, Module.End.one_apply, map_sub, extMap, h]

lemma tensorPowToExt_comm_diff (DM : Module.End K M) (k : ℕ) (x : TenPow K M k) :
    tensorPowToExt K M k (tenPowDiff DM k x) =
      (extMap k (1 + DM) - 1) (tensorPowToExt K M k x) := by
  have h := LinearMap.congr_fun (tensorPowToExt_naturality k (1 + DM)) x
  simp only [LinearMap.comp_apply] at h
  simp only [tenPowDiff, LinearMap.sub_apply, Module.End.one_apply, map_sub, extMap, h]

lemma natCast_factorial_ne_zero (p : ℕ) [Fact p.Prime] [CharP K p] {k : ℕ} (hk : k < p) :
    (k.factorial : K) ≠ 0 := by
  have hp : Nat.Prime p := Fact.out
  intro h0
  have hdvd : p ∣ k.factorial := (CharP.cast_eq_zero_iff K p k.factorial).mp h0
  have hle : ∀ m, p ∣ m.factorial → p ≤ m := fun m ↦ by
    induction m with
    | zero => intro h; exact absurd (Nat.le_of_dvd Nat.one_pos h) (by have := hp.two_le; omega)
    | succ m ih =>
      intro h; rw [Nat.factorial_succ] at h
      rcases hp.dvd_mul.mp h with h1 | h2
      · exact Nat.le_of_dvd (Nat.succ_pos m) h1
      · exact (ih h2).trans (Nat.le_succ m)
  have := hle k hdvd
  omega

/-- For `1 ≤ k < p`, if `f : M →ₗ[K] N` is negligible (`DM^p = 0`, `DN^p = 0`), then
`exteriorPower.map k f : ⋀^k M →ₗ[K] ⋀^k N` is negligible. -/
theorem isNegligible_extMap_of_lt_prime (p : ℕ) [Fact p.Prime] [CharP K p]
    [FiniteDimensional K M] [FiniteDimensional K N]
    {DM : Module.End K M} {DN : Module.End K N}
    (hDM : DM ^ p = 0) (hDN : DN ^ p = 0)
    {f : M →ₗ[K] N} (hf : IsNegligible DM DN f) {k : ℕ} (hk1 : 1 ≤ k) (hkp : k < p) :
    IsNegligible (extMap k (1 + DM) - 1) (extMap k (1 + DN) - 1) (exteriorPower.map k f) := by
  have hfac : (k.factorial : K) ≠ 0 := natCast_factorial_ne_zero p hkp
  have hfact : exteriorPower.map k f =
      ((k.factorial : K)⁻¹ • (tensorPowToExt K N k)).comp
        ((PiTensorProduct.map (fun _ : Fin k ↦ f)).comp (extToTensorPow K M k)) := by
    apply exteriorPower.linearMap_ext; ext u
    have h1 := LinearMap.congr_fun (extToTensorPow_naturality k f) (exteriorPower.ιMulti K k u)
    have h2 := LinearMap.congr_fun (tensorPowToExt_comp_extToTensorPow (K := K) (M := N) k)
      (exteriorPower.map k f (exteriorPower.ιMulti K k u))
    simp only [LinearMap.compAlternatingMap_apply, LinearMap.comp_apply, LinearMap.smul_apply,
      LinearMap.id_apply] at h1 h2 ⊢
    rw [h1, h2, inv_smul_smul₀ hfac]
  rw [hfact]
  exact isNegligible_comp_left
    (isNegligible_comp_right (isNegligible_tenPow_map p hDM hDN hf hk1)
      (extToTensorPow_comm_diff DM k))
    (fun z ↦ by simp only [LinearMap.smul_apply, map_smul, tensorPowToExt_comm_diff])

/-- For `k < p`, if `ρ : End K M` is negligible (`DM^p = 0`), then `extMap k (1 + ρ) - 1`
is negligible. -/
theorem isNegligible_extMap_one_add_sub_one_of_lt_prime (p : ℕ) [Fact p.Prime] [CharP K p]
    [FiniteDimensional K M] {DM : Module.End K M} (hDM : DM ^ p = 0)
    {ρ : Module.End K M} (hρ : IsNegligible DM DM ρ) {k : ℕ} (hkp : k < p) :
    IsNegligible (extMap k (1 + DM) - 1) (extMap k (1 + DM) - 1)
      (extMap k (1 + ρ) - 1) := by
  have hfac : (k.factorial : K) ≠ 0 := natCast_factorial_ne_zero p hkp
  have hfact : extMap k (1 + ρ) - 1 =
      ((k.factorial : K)⁻¹ • (tensorPowToExt K M k)).comp
        ((PiTensorProduct.map (fun _ : Fin k ↦ (1 + ρ : Module.End K M)) - 1).comp
          (extToTensorPow K M k)) := by
    apply exteriorPower.linearMap_ext; ext u
    have h1 := LinearMap.congr_fun (extToTensorPow_naturality k (1 + ρ))
      (exteriorPower.ιMulti K k u)
    have h2 := LinearMap.congr_fun (tensorPowToExt_comp_extToTensorPow (K := K) (M := M) k)
      ((extMap k (1 + ρ) - 1) (exteriorPower.ιMulti K k u))
    simp only [LinearMap.compAlternatingMap_apply, LinearMap.comp_apply, LinearMap.sub_apply,
      Module.End.one_apply, LinearMap.smul_apply, LinearMap.id_apply, map_sub] at h1 h2 ⊢
    rw [h1, ← smul_sub]
    change ((extMap k (1 + ρ) (exteriorPower.ιMulti K k u) - exteriorPower.ιMulti K k u :
      ⋀[K]^k M) : ExteriorAlgebra K M) =
      (((k.factorial : K)⁻¹ •
        (tensorPowToExt K M k (extToTensorPow K M k
          (extMap k (1 + ρ) (exteriorPower.ιMulti K k u))) -
        tensorPowToExt K M k (extToTensorPow K M k (exteriorPower.ιMulti K k u))) :
        ⋀[K]^k M) : ExteriorAlgebra K M)
    rw [h2, ← smul_sub, inv_smul_smul₀ hfac]
  rw [hfact]
  exact isNegligible_comp_left
    (isNegligible_comp_right (isNegligible_tenPow_one_add_sub_one p hDM hρ k)
      (extToTensorPow_comm_diff DM k))
    (fun z ↦ by simp only [LinearMap.smul_apply, map_smul, tensorPowToExt_comm_diff])

end Antisymmetrizer

/-! ### 2. Radical Lemma (Theorem A) and Layer Splitting (Corollary B) -/

section TheoremAAndCorollaryB

variable {K M N : Type*} [Field K]
variable [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]

/-- A `P`-equivariant morphism `f : M →ₗ[K] N` lies in the Jacobson radical `rad_P(M, N)`
when it commutes with `DM, DN` and vanishes on EVERY `P`-layer `F_1, …, F_p`. -/
def IsInRad (p : ℕ) (DM : Module.End K M) (DN : Module.End K N) (f : M →ₗ[K] N) : Prop :=
  ∃ h : ∀ x, f (DM x) = DN (f x), ∀ c, 1 ≤ c → c ≤ p → bottomLayerHom DM DN f h c = 0

lemma isInRad_zero (p : ℕ) (DM : Module.End K M) (DN : Module.End K N) :
    IsInRad p DM DN (0 : M →ₗ[K] N) :=
  ⟨fun _ ↦ by simp, fun c _ _ ↦ bottomLayerHom_zero DM DN c⟩

lemma isInRad_add {p : ℕ} {DM : Module.End K M} {DN : Module.End K N} {f g : M →ₗ[K] N}
    (hf : IsInRad p DM DN f) (hg : IsInRad p DM DN g) :
    IsInRad p DM DN (f + g) := by
  rcases hf with ⟨hf_c, hf_0⟩; rcases hg with ⟨hg_c, hg_0⟩
  refine ⟨fun x ↦ by simp [hf_c x, hg_c x], fun c hc1 hcp ↦ ?_⟩
  rw [bottomLayerHom_add f g hf_c hg_c c, hf_0 c hc1 hcp, hg_0 c hc1 hcp, add_zero]

lemma isInRad_neg {p : ℕ} {DM : Module.End K M} {DN : Module.End K N} {f : M →ₗ[K] N}
    (hf : IsInRad p DM DN f) :
    IsInRad p DM DN (-f) := by
  rcases hf with ⟨hf_c, hf_0⟩
  have hneg_c : ∀ x, (-f) (DM x) = DN ((-f) x) := fun x ↦ by simp [hf_c x]
  refine ⟨hneg_c, fun c hc1 hcp ↦ ?_⟩
  have h := bottomLayerHom_add (-f) f hneg_c hf_c c
  have h0 : bottomLayerHom DM DN (-f + f) (fun x ↦ by simp) c = 0 := by
    apply LinearMap.ext; intro z
    rcases Submodule.Quotient.mk_surjective _ z with ⟨⟨v, hv⟩, rfl⟩
    rw [bottomLayerHom_mkQ, LinearMap.zero_apply, Submodule.Quotient.mk_eq_zero]
    convert Submodule.zero_mem (layerDen DN c)
    exact Subtype.ext (by simp)
  rw [h0, hf_0 c hc1 hcp, add_zero] at h
  exact h.symm

lemma isInRad_sub {p : ℕ} {DM : Module.End K M} {DN : Module.End K N} {f g : M →ₗ[K] N}
    (hf : IsInRad p DM DN f) (hg : IsInRad p DM DN g) :
    IsInRad p DM DN (f - g) := by
  rw [sub_eq_add_neg]; exact isInRad_add hf (isInRad_neg hg)

lemma isInRad_comp_left {p : ℕ} {P : Type*} [AddCommGroup P] [Module K P]
    {DM : Module.End K M} {DN : Module.End K N} {DP : Module.End K P}
    {f : M →ₗ[K] N} {g : N →ₗ[K] P}
    (hg : ∀ y, g (DN y) = DP (g y)) (hf : IsInRad p DM DN f) :
    IsInRad p DM DP (g.comp f) := by
  rcases hf with ⟨hf_c, hf_0⟩
  refine ⟨fun x ↦ by simp [hf_c x, hg], fun c hc1 hcp ↦ ?_⟩
  rw [← bottomLayerHom_comp g hg f hf_c c, hf_0 c hc1 hcp, LinearMap.comp_zero]

lemma isInRad_comp_right {p : ℕ} {P : Type*} [AddCommGroup P] [Module K P]
    {DM : Module.End K M} {DN : Module.End K N} {DP : Module.End K P}
    {f : M →ₗ[K] N} {g : N →ₗ[K] P}
    (hf : ∀ x, f (DM x) = DN (f x)) (hg : IsInRad p DN DP g) :
    IsInRad p DM DP (g.comp f) := by
  rcases hg with ⟨hg_c, hg_0⟩
  refine ⟨fun x ↦ by simp [hf x, hg_c], fun c hc1 hcp ↦ ?_⟩
  rw [← bottomLayerHom_comp g hg_c f hf c, hg_0 c hc1 hcp, LinearMap.zero_comp]

lemma isInRad_isNegligible (p : ℕ) [Fact p.Prime] [CharP K p]
    [FiniteDimensional K M] [FiniteDimensional K N]
    {DM : Module.End K M} {DN : Module.End K N}
    (hDM : DM ^ p = 0) (hDN : DN ^ p = 0)
    {f : M →ₗ[K] N} (hf : IsInRad p DM DN f) :
    IsNegligible DM DN f := by
  rcases hf with ⟨hcomm, h0⟩
  exact (isNegligible_iff_bottomLayerHom_zero p hDM hDN hcomm).mpr fun c hc1 hcp ↦
    h0 c hc1 (by omega)

/-- Any `shift`-commuting endomorphism `ρ` of `Fin a → K` (`1 ≤ a ≤ p`) in `IsInRad` is strictly
upper triangular (`ρ (e_j) i = 0` for `j ≤ i`), hence satisfies `ρ ^ a = 0`. -/
private lemma rad_jordanBlock_strictUpper (p : ℕ) [Fact p.Prime] {a : ℕ} (ha1 : 1 ≤ a)
    (hap : a ≤ p) {ρ : Module.End K (Fin a → K)} (hρ : IsInRad p (shift K a) (shift K a) ρ) :
    (∀ (j i : Fin a), j.1 ≤ i.1 → ρ (Pi.single (M := fun _ : Fin a ↦ K) j 1) i = 0) ∧
    ρ ^ a = 0 := by
  rcases hρ with ⟨hcomm, h0⟩
  have hshift_single : ∀ (j : Fin a), shift K a (Pi.single (M := fun _ : Fin a ↦ K) j 1) =
      if h : 0 < j.1 then Pi.single (M := fun _ : Fin a ↦ K) ⟨j.1 - 1, by omega⟩ 1 else 0 := by
    intro j; funext i
    rw [show shift K a = shift K a ^ 1 from (pow_one _).symm, shift_pow_apply]
    split_ifs with h1 h2
    · by_cases heq : i.1 + 1 = j.1
      · have hL : (⟨i.1 + 1, h1⟩ : Fin a) = j := Fin.ext heq
        have hR : i = (⟨j.1 - 1, by omega⟩ : Fin a) := Fin.ext (by dsimp; omega)
        rw [hL, Pi.single_eq_same, hR, Pi.single_eq_same]
      · have hL : (⟨i.1 + 1, h1⟩ : Fin a) ≠ j := fun h ↦ heq (congrArg Fin.val h)
        have hR : i ≠ (⟨j.1 - 1, by omega⟩ : Fin a) := fun h ↦
          heq (by have := congrArg Fin.val h; dsimp at this; omega)
        simp [Pi.single_eq_of_ne hL, Pi.single_eq_of_ne hR]
    · have hL : (⟨i.1 + 1, h1⟩ : Fin a) ≠ j := fun h ↦ by
        have := congrArg Fin.val h; dsimp at this; omega
      simp [Pi.single_eq_of_ne hL]
    · have hR : i ≠ (⟨j.1 - 1, by omega⟩ : Fin a) := fun h ↦ by
        have := congrArg Fin.val h; dsimp at this; omega
      simp [Pi.single_eq_of_ne hR]
    · rfl
  -- Step 1: `ρ e_0` is a scalar multiple of `e_0`, and `F_a(ρ) = 0` forces `ρ e_0 = 0`.
  have he0_zero : ρ (Pi.single (M := fun _ : Fin a ↦ K) ⟨0, ha1⟩ 1) = 0 := by
    have hker : shift K a (ρ (Pi.single (M := fun _ : Fin a ↦ K) ⟨0, ha1⟩ 1)) = 0 := by
      rw [← hcomm, hshift_single]; simp
    have hhi : ∀ i : Fin a, 0 < i.1 → ρ (Pi.single (M := fun _ : Fin a ↦ K) ⟨0, ha1⟩ 1) i = 0 := by
      intro i hi
      have h1 := congrFun hker ⟨i.1 - 1, by omega⟩
      rw [show shift K a = shift K a ^ 1 from (pow_one _).symm, shift_pow_apply] at h1
      have hlt : i.1 - 1 + 1 < a := by omega
      simp only [hlt, ↓reduceDIte, Pi.zero_apply] at h1
      convert h1 using 2; ext; dsimp; omega
    have hmem : Pi.single (M := fun _ : Fin a ↦ K) ⟨0, ha1⟩ (1 : K) ∈ layerNum (shift K a) a :=
      single_zero_mem_layerNum_shift ha1
    have hFa := LinearMap.congr_fun (h0 a ha1 hap) (Submodule.Quotient.mk ⟨_, hmem⟩)
    simp only [bottomLayerHom_mkQ, LinearMap.zero_apply, Submodule.Quotient.mk_eq_zero] at hFa
    rw [layerDen, Submodule.mem_comap] at hFa
    have hrange : ρ (Pi.single (M := fun _ : Fin a ↦ K) ⟨0, ha1⟩ 1) ∈
        LinearMap.range (shift K a ^ a) := hFa.2
    rw [shift_pow_self, LinearMap.range_zero, Submodule.mem_bot] at hrange
    exact hrange
  -- Step 2: By induction on `j.1`, `ρ e_j i = 0` for `j ≤ i`.
  have hupper : ∀ (n : ℕ) (hn : n < a) (i : Fin a), n ≤ i.1 →
      ρ (Pi.single (M := fun _ : Fin a ↦ K) ⟨n, hn⟩ 1) i = 0 := by
    intro n
    induction n with
    | zero => intro _ i _; rw [he0_zero]; rfl
    | succ n ih =>
      intro hn i hle
      have hshift_eq : shift K a (ρ (Pi.single (M := fun _ : Fin a ↦ K) ⟨n + 1, hn⟩ 1)) =
          ρ (Pi.single (M := fun _ : Fin a ↦ K) ⟨n, by omega⟩ 1) := by
        rw [← hcomm, hshift_single]; simp
      have h1 := congrFun hshift_eq ⟨i.1 - 1, by omega⟩
      rw [show shift K a = shift K a ^ 1 from (pow_one _).symm, shift_pow_apply] at h1
      have hlt : i.1 - 1 + 1 < a := by omega
      simp only [hlt, ↓reduceDIte] at h1
      have hidx : (⟨i.1 - 1 + 1, hlt⟩ : Fin a) = i := Fin.ext (by dsimp; omega)
      rw [hidx] at h1
      rw [h1]
      exact ih (by omega) ⟨i.1 - 1, by omega⟩ (by dsimp; omega)
  refine ⟨fun j i hji ↦ hupper j.1 j.2 i hji, ?_⟩
  have hpow_upper : ∀ (t : ℕ) (v : Fin a → K) (i : Fin a), a ≤ i.1 + t → ((ρ ^ t) v) i = 0 := by
    intro t
    induction t with
    | zero => intro v i hi; exfalso; have := i.2; omega
    | succ t ih =>
      intro v i hi
      rw [pow_succ', Module.End.mul_apply]
      have hv : (ρ ^ t) v = ∑ j : Fin a, ((ρ ^ t) v j) •
          Pi.single (M := fun _ : Fin a ↦ K) j (1 : K) := by
        funext j; rw [Finset.sum_apply, Finset.sum_eq_single j]
        · simp
        · intro j' _ hj'; simp [Pi.single_eq_of_ne hj'.symm]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      rw [hv, map_sum, Finset.sum_apply]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [map_smul, Pi.smul_apply, smul_eq_mul]
      by_cases hji : j.1 ≤ i.1
      · rw [hupper j.1 j.2 i hji, mul_zero]
      · rw [ih v j (by omega), zero_mul]
  apply LinearMap.ext; intro v; funext i
  exact hpow_upper a v i (by omega)

/-- On `Fin a → K`, if `ρ` is strictly upper triangular, then `extMap a (1 + ρ) = 1`. -/
private lemma extMap_top_one_add_eq_one_of_strictUpper {a : ℕ} {ρ : Module.End K (Fin a → K)}
    (hup : ∀ (j i : Fin a), j.1 ≤ i.1 → ρ (Pi.single (M := fun _ : Fin a ↦ K) j 1) i = 0) :
    extMap a (1 + ρ) = 1 := by
  let e : Fin a → (Fin a → K) := fun j ↦ Pi.single (M := fun _ : Fin a ↦ K) j 1
  have hρ_span : ∀ (j : Fin a),
      ρ (e j) = ∑ i ∈ Finset.univ.filter (fun i : Fin a ↦ i.1 < j.1), (ρ (e j) i) • e i := by
    intro j; funext i
    rw [Finset.sum_apply]
    by_cases hij : i.1 < j.1
    · rw [Finset.sum_eq_single i]
      · simp [e]
      · intro t _ hti; simp [e, Pi.single_eq_of_ne hti.symm]
      · intro hnot; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hij⟩) hnot
    · rw [hup j i (by omega)]
      symm
      refine Finset.sum_eq_zero fun t ht ↦ ?_
      have hti : i ≠ t := fun hEq ↦ by
        have := (Finset.mem_filter.mp ht).2; subst hEq; omega
      simp [e, Pi.single_eq_of_ne hti]
  have hstep : ∀ k : ℕ, k ≤ a →
      exteriorPower.ιMulti K a (fun j : Fin a ↦ if j.1 < k then (1 + ρ) (e j) else e j) =
        exteriorPower.ιMulti K a e := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hka
      let j₀ : Fin a := ⟨k, by omega⟩
      have hfun : (fun j : Fin a ↦ if j.1 < k + 1 then (1 + ρ) (e j) else e j) =
          Function.update (fun j : Fin a ↦ if j.1 < k then (1 + ρ) (e j) else e j)
            j₀ (e j₀ + ρ (e j₀)) := by
        funext j
        by_cases hj : j = j₀
        · subst hj; simp [j₀]
        · have hjne : j.1 ≠ k := fun h ↦ hj (Fin.ext h)
          have hiff : (j.1 < k + 1) ↔ (j.1 < k) := by omega
          simp [hj, hiff]
      rw [hfun, (exteriorPower.ιMulti K a).map_update_add]
      have hbase : Function.update (fun j : Fin a ↦ if j.1 < k then (1 + ρ) (e j) else e j)
          j₀ (e j₀) = (fun j : Fin a ↦ if j.1 < k then (1 + ρ) (e j) else e j) := by
        funext j; by_cases hj : j = j₀
        · subst hj; simp [j₀]
        · simp [hj]
      have hkill : ∀ (m : ℕ) (hm : m < a), m < k →
          exteriorPower.ιMulti K a
            (Function.update (fun j : Fin a ↦ if j.1 < k then (1 + ρ) (e j) else e j) j₀
              (e ⟨m, hm⟩)) = 0 := by
        intro m
        induction m using Nat.strong_induction_on with
        | _ m ihm =>
          intro hm hmk
          let t : Fin a := ⟨m, hm⟩
          have hadd : e t = (1 + ρ) (e t) - ρ (e t) := by simp
          rw [hadd, (exteriorPower.ιMulti K a).map_update_sub]
          have hdup : exteriorPower.ιMulti K a
              (Function.update (fun j : Fin a ↦ if j.1 < k then (1 + ρ) (e j) else e j)
                j₀ ((1 + ρ) (e t))) = 0 := by
            refine (exteriorPower.ιMulti K a).map_eq_zero_of_eq _ (i := t) (j := j₀) ?_ ?_
            · have hne : t ≠ j₀ := fun h ↦ by
                have := congrArg Fin.val h; dsimp [t, j₀] at this; omega
              simp [hne, t, hmk]
            · intro h; have := congrArg Fin.val h; dsimp [t, j₀] at this; omega
          rw [hdup, zero_sub, neg_eq_zero, hρ_span t, (exteriorPower.ιMulti K a).map_update_sum]
          refine Finset.sum_eq_zero fun s hs ↦ ?_
          rw [(exteriorPower.ιMulti K a).map_update_smul]
          have hst : s.1 < m := (Finset.mem_filter.mp hs).2
          rw [ihm s.1 hst s.2 (by omega), smul_zero]
      have hρ_zero : exteriorPower.ιMulti K a
          (Function.update (fun j : Fin a ↦ if j.1 < k then (1 + ρ) (e j) else e j)
            j₀ (ρ (e j₀))) = 0 := by
        rw [hρ_span j₀, (exteriorPower.ιMulti K a).map_update_sum]
        refine Finset.sum_eq_zero fun s hs ↦ ?_
        rw [(exteriorPower.ιMulti K a).map_update_smul, hkill s.1 s.2 (Finset.mem_filter.mp hs).2,
          smul_zero]
      rw [hbase, hρ_zero, add_zero, ih (by omega)]
  have hgen : extMap a (1 + ρ) (exteriorPower.ιMulti K a e) = exteriorPower.ιMulti K a e := by
    have h := hstep a le_rfl
    have hfun : (fun j : Fin a ↦ if j.1 < a then (1 + ρ) (e j) else e j) =
        (1 + ρ : Module.End K (Fin a → K)) ∘ e := by
      funext j; simp [j.2]
    rw [hfun] at h
    simpa [extMap, exteriorPower.map_apply_ιMulti] using h
  -- Any `ιMulti f` is a scalar multiple of `ιMulti e` in the 1-dim space `⋀^a (Fin a → K)`.
  apply exteriorPower.linearMap_ext; ext f
  simp only [LinearMap.compAlternatingMap_apply, Module.End.one_apply]
  have hf_exp : ∀ j : Fin a, f j = ∑ i : Fin a, (f j i) • e i := fun j ↦ by
    funext i; rw [Finset.sum_apply, Finset.sum_eq_single i]
    · simp [e]
    · intro t _ hti; simp [e, Pi.single_eq_of_ne hti.symm]
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  have hmem : exteriorPower.ιMulti K a f ∈ Submodule.span K {exteriorPower.ιMulti K a e} := by
    have hfun : f = fun j ↦ ∑ i : Fin a, (f j i) • e i := funext hf_exp
    rw [hfun]
    change (exteriorPower.ιMulti K a).toMultilinearMap (fun j ↦ ∑ i : Fin a, (f j i) • e i) ∈ _
    rw [MultilinearMap.map_sum_finset]
    refine Submodule.sum_mem _ fun σ _ ↦ ?_
    change (exteriorPower.ιMulti K a).toMultilinearMap (fun j ↦ (f j (σ j)) • e (σ j)) ∈ _
    rw [MultilinearMap.map_smul_univ]
    refine Submodule.smul_mem _ _ ?_
    by_cases hinj : Function.Injective σ
    · let π : Equiv.Perm (Fin a) := Equiv.ofBijective σ (Finite.injective_iff_bijective.mp hinj)
      have hπ : (fun j : Fin a ↦ e (σ j)) = e ∘ π := rfl
      change exteriorPower.ιMulti K a (e ∘ π) ∈ _
      rw [(exteriorPower.ιMulti K a).map_perm, Units.smul_def]
      exact Submodule.smul_of_tower_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
    · rw [Function.Injective] at hinj
      push Not at hinj
      obtain ⟨j₁, j₂, hσeq, hjne⟩ := hinj
      have hz : exteriorPower.ιMulti K a (fun j ↦ e (σ j)) = 0 :=
        (exteriorPower.ιMulti K a).map_eq_zero_of_eq _ (i := j₁) (j := j₂)
          (by simp [hσeq]) hjne
      change exteriorPower.ιMulti K a (fun j ↦ e (σ j)) ∈ _
      rw [hz]; exact Submodule.zero_mem _
  rcases Submodule.mem_span_singleton.mp hmem with ⟨c, hc⟩
  rw [← hc, map_smul, hgen]

/-- If `T : (Fin a → K) →ₗ[K] N` (`1 ≤ a ≤ p`) lies in `IsInRad p (shift K a) DN` (`DN^p = 0`),
then `T (e_0) = 0` whenever `a = p`, and hence `exteriorPower.map p T = 0`. -/
private lemma extMap_prime_eq_zero_of_rad (p : ℕ) [Fact p.Prime] [CharP K p]
    [FiniteDimensional K N] {a : ℕ} (ha1 : 1 ≤ a) (hap : a ≤ p)
    {DN : Module.End K N} (hDN : DN ^ p = 0)
    {T : (Fin a → K) →ₗ[K] N} (hT : IsInRad p (shift K a) DN T) :
    exteriorPower.map p T = 0 := by
  by_cases hlt : a < p
  · have hdim : finrank K (⋀[K]^p (Fin a → K)) = 0 := by
      rw [exteriorPower.finrank_eq, Module.finrank_fin_fun, Nat.choose_eq_zero_of_lt hlt]
    have _ : Subsingleton (⋀[K]^p (Fin a → K)) := Module.finrank_zero_iff.mp hdim
    apply LinearMap.ext; intro x
    rw [Subsingleton.elim x 0, map_zero, LinearMap.zero_apply]
  · have hap_eq : a = p := by omega
    subst hap_eq
    rcases hT with ⟨hcomm, h0⟩
    have hmem : Pi.single (M := fun _ : Fin a ↦ K) ⟨0, ha1⟩ (1 : K) ∈ layerNum (shift K a) a :=
      single_zero_mem_layerNum_shift ha1
    have hFa := LinearMap.congr_fun (h0 a ha1 le_rfl) (Submodule.Quotient.mk ⟨_, hmem⟩)
    simp only [bottomLayerHom_mkQ, LinearMap.zero_apply, Submodule.Quotient.mk_eq_zero] at hFa
    rw [layerDen, Submodule.mem_comap] at hFa
    have hrange : T (Pi.single (M := fun _ : Fin a ↦ K) ⟨0, ha1⟩ 1) ∈ LinearMap.range (DN ^ a) :=
      hFa.2
    rw [hDN, LinearMap.range_zero, Submodule.mem_bot] at hrange
    let e : Fin a → (Fin a → K) := fun j ↦ Pi.single (M := fun _ : Fin a ↦ K) j 1
    have hgen : exteriorPower.map a T (exteriorPower.ιMulti K a e) = 0 := by
      rw [exteriorPower.map_apply_ιMulti]
      have h0fin : (⟨0, ha1⟩ : Fin a) = 0 := rfl
      have hupd : T ∘ e = Function.update (T ∘ e) 0 0 := by
        funext i; by_cases h : i = 0
        · subst h; simp only [Function.comp_apply, Function.update_self, e, ← h0fin, hrange]
        · simp [Function.update_of_ne h]
      rw [hupd, (exteriorPower.ιMulti K a).map_update_zero]
    apply exteriorPower.linearMap_ext; ext f
    suffices hval : exteriorPower.map a T (exteriorPower.ιMulti K a f) = 0 by
      simp only [LinearMap.compAlternatingMap_apply, LinearMap.zero_apply, hval]
    have hf_exp : f = fun j ↦ ∑ i : Fin a, (f j i) • e i := by
      funext j i; rw [Finset.sum_apply, Finset.sum_eq_single i]
      · simp [e]
      · intro t _ hti; simp [e, Pi.single_eq_of_ne hti.symm]
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    rw [hf_exp]
    change exteriorPower.map a T
      ((exteriorPower.ιMulti K a).toMultilinearMap (fun j ↦ ∑ i : Fin a, (f j i) • e i)) = 0
    rw [MultilinearMap.map_sum_finset, map_sum]
    refine Finset.sum_eq_zero fun σ _ ↦ ?_
    change exteriorPower.map a T
      ((exteriorPower.ιMulti K a).toMultilinearMap (fun j ↦ (f j (σ j)) • e (σ j))) = 0
    rw [MultilinearMap.map_smul_univ, map_smul]
    by_cases hinj : Function.Injective σ
    · let π : Equiv.Perm (Fin a) := Equiv.ofBijective σ (Finite.injective_iff_bijective.mp hinj)
      have hπ : (fun j : Fin a ↦ e (σ j)) = e ∘ π := rfl
      change _ • exteriorPower.map a T (exteriorPower.ιMulti K a (e ∘ π)) = 0
      rw [(exteriorPower.ιMulti K a).map_perm, Units.smul_def, map_zsmul, hgen,
        smul_zero, smul_zero]
    · rw [Function.Injective] at hinj; push Not at hinj
      obtain ⟨j₁, j₂, hσeq, hjne⟩ := hinj
      have hz : exteriorPower.ιMulti K a (fun j ↦ e (σ j)) = 0 :=
        (exteriorPower.ιMulti K a).map_eq_zero_of_eq _ (i := j₁) (j := j₂)
          (by simp [hσeq]) hjne
      change _ • exteriorPower.map a T (exteriorPower.ιMulti K a (fun j ↦ e (σ j))) = 0
      rw [hz, map_zero, smul_zero]

/-- Single-block Theorem A: for `1 ≤ a ≤ p` and `ρ ∈ rad_P(Fin a → K)`, `extMap n (1 + ρ) - 1`
is negligible for EVERY `n : ℕ`. -/
private lemma singleBlock_rad_extMap_sub_one_isNegligible (p : ℕ) [Fact p.Prime] [CharP K p]
    {a : ℕ} (ha1 : 1 ≤ a) (hap : a ≤ p)
    {ρ : Module.End K (Fin a → K)} (hρ : IsInRad p (shift K a) (shift K a) ρ) (n : ℕ) :
    IsNegligible (extMap n (1 + shift K a) - 1) (extMap n (1 + shift K a) - 1)
      (extMap n (1 + ρ) - 1) := by
  have hD : shift K a ^ p = 0 := by
    rw [show p = a + (p - a) by omega, pow_add, shift_pow_self, zero_mul]
  by_cases hnp : n < p
  · exact isNegligible_extMap_one_add_sub_one_of_lt_prime p hD
      (isInRad_isNegligible p hD hD hρ) hnp
  · by_cases hna : n = a
    · subst hna
      have hup := (rad_jordanBlock_strictUpper p ha1 hap hρ).1
      rw [extMap_top_one_add_eq_one_of_strictUpper hup, sub_self]
      exact isNegligible_zero _ _
    · have hdim : finrank K (⋀[K]^n (Fin a → K)) = 0 := by
        rw [exteriorPower.finrank_eq, Module.finrank_fin_fun, Nat.choose_eq_zero_of_lt (by omega)]
      have _ : Subsingleton (⋀[K]^n (Fin a → K)) := Module.finrank_zero_iff.mp hdim
      have h0 : extMap n (1 + ρ) - 1 = 0 := by
        apply LinearMap.ext; intro x; exact Subsingleton.elim _ _
      rw [h0]
      exact isNegligible_zero _ _

/-- Functorial `k`-th exterior map `exteriorPower.map k T` is negligible for EVERY `k ≥ 1`
when `T : (Fin a → K) →ₗ[K] N` (`1 ≤ a ≤ p`) lies in `IsInRad p (shift K a) DN` (`DN^p = 0`). -/
private lemma singleBlock_rad_extMap_isNegligible (p : ℕ) [Fact p.Prime] [CharP K p]
    [FiniteDimensional K N] {a : ℕ} (ha1 : 1 ≤ a) (hap : a ≤ p)
    {DN : Module.End K N} (hDN : DN ^ p = 0)
    {T : (Fin a → K) →ₗ[K] N} (hT : IsInRad p (shift K a) DN T) {k : ℕ} (hk : 1 ≤ k) :
    IsNegligible (extMap k (1 + shift K a) - 1) (extMap k (1 + DN) - 1)
      (exteriorPower.map k T) := by
  have hD : shift K a ^ p = 0 := by
    rw [show p = a + (p - a) by omega, pow_add, shift_pow_self, zero_mul]
  by_cases hkp : k < p
  · exact isNegligible_extMap_of_lt_prime p hD hDN (isInRad_isNegligible p hD hDN hT) hk hkp
  · by_cases hkeq : k = p
    · rw [hkeq, extMap_prime_eq_zero_of_rad p ha1 hap hDN hT]
      exact isNegligible_zero _ _
    · have hdim : finrank K (⋀[K]^k (Fin a → K)) = 0 := by
        rw [exteriorPower.finrank_eq, Module.finrank_fin_fun, Nat.choose_eq_zero_of_lt (by omega)]
      have _ : Subsingleton (⋀[K]^k (Fin a → K)) := Module.finrank_zero_iff.mp hdim
      have h0 : exteriorPower.map k T = 0 := by
        apply LinearMap.ext; intro x
        rw [Subsingleton.elim x 0, map_zero, LinearMap.zero_apply]
      rw [h0]
      exact isNegligible_zero _ _

/-- Helper: `extCast h : ⋀^r M ≃ₗ[K] ⋀^s M` from an equality `r = s`. -/
private noncomputable def extCast {r s : ℕ} (h : r = s) : (⋀[K]^r M) ≃ₗ[K] (⋀[K]^s M) :=
  LinearEquiv.ofEq _ _ (congrArg (fun d ↦ ⋀[K]^d M) h)

private lemma extCast_ιMulti {r s : ℕ} (h : r = s) (f : Fin r → M) :
    extCast h (exteriorPower.ιMulti K r f) = exteriorPower.ιMulti K s (f ∘ Fin.cast h.symm) := by
  subst h; rfl

/-- Helper: `(extMap n (1 + D) - 1) ^ p = 0` from `D ^ p = 0`. -/
private lemma extMap_one_add_sub_one_pow_prime (p : ℕ) [Fact p.Prime] [CharP K p]
    {D : Module.End K M} (hD : D ^ p = 0) (n : ℕ) :
    (extMap n (1 + D) - 1) ^ p = 0 := by
  have h1D : (1 + D) ^ p = 1 := by
    have h := sub_one_pow_prime_pow p (1 + D) 1
    rw [pow_one, add_sub_cancel_left, hD] at h
    exact sub_eq_zero.mp h.symm
  rw [← pow_one p, sub_one_pow_prime_pow p _ 1, pow_one, extMap_pow, h1D]
  have h1 : extMap n (1 : Module.End K M) = 1 := by
    rw [extMap, Module.End.one_eq_id, exteriorPower.map_id]; rfl
  rw [h1, sub_self]

/-- Helper: `extMapLinearEquiv n e` intertwines `extMap n f - 1` and `extMap n g - 1`. -/
private lemma extMapLinearEquiv_conj_sub_one (e : M ≃ₗ[K] N) {f : Module.End K M}
    {g : Module.End K N} (he : ∀ v, e (f v) = g (e v)) (n : ℕ) (w : ⋀[K]^n M) :
    extMapLinearEquiv n e ((extMap n f - 1) w) = (extMap n g - 1) (extMapLinearEquiv n e w) := by
  simp only [LinearMap.sub_apply, Module.End.one_apply, map_sub]
  congr 1
  have hlin : (exteriorPower.map n e.toLinearMap).comp (exteriorPower.map n f) =
      (exteriorPower.map n g).comp (exteriorPower.map n e.toLinearMap) := by
    rw [← exteriorPower.map_comp, ← exteriorPower.map_comp]
    congr 1; apply LinearMap.ext; intro v; exact he v
  exact LinearMap.congr_fun hlin w

/-- Helper: `extProdEquiv` evaluated on a single summand. -/
private lemma extProdEquiv_single [FiniteDimensional K M] [FiniteDimensional K N]
    (r : ℕ) (i : Fin (r + 1)) (z : (⋀[K]^i.1 M) ⊗[K] (⋀[K]^(r - i.1) N)) :
    extProdEquiv K M N r (LinearMap.single K _ i z) = extProdSummand K M N r i z := by
  change extProdTo K M N r (LinearMap.single K _ i z) = extProdSummand K M N r i z
  simp only [extProdTo, LinearMap.coe_sum, Finset.sum_apply, LinearMap.comp_apply,
    LinearMap.proj_apply]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji; simp [Pi.single_eq_of_ne hji]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Helper: `IsNegligible` on a finite product `∀ i, Q i` follows from componentwise negligibility
on every block `Q i →ₗ[K] Q j`. -/
private lemma isNegligible_pi_of_blocks {ι : Type*} [Finite ι] [DecidableEq ι]
    {Q : ι → Type*} [∀ i, AddCommGroup (Q i)] [∀ i, Module K (Q i)]
    [∀ i, FiniteDimensional K (Q i)]
    {D : ∀ i, Module.End K (Q i)} {f : Module.End K (∀ i, Q i)}
    (hblock : ∀ i j, IsNegligible (D i) (D j)
      ((LinearMap.proj j).comp (f.comp (LinearMap.single K Q i)))) :
    IsNegligible (LinearMap.piMap D) (LinearMap.piMap D) f := by
  have : Fintype ι := Fintype.ofFinite ι
  have hdecomp : f = ∑ i : ι, ∑ j : ι,
      (LinearMap.single K Q j).comp
        (((LinearMap.proj j).comp (f.comp (LinearMap.single K Q i))).comp (LinearMap.proj i)) := by
    apply LinearMap.ext; intro v; funext j
    simp only [LinearMap.sum_apply, Finset.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply]
    have hinner : ∀ i : ι,
        (∑ j' : ι, LinearMap.single K Q j' (f (LinearMap.single K Q i (v i)) j') j) =
        f (LinearMap.single K Q i (v i)) j := fun i ↦ by
      rw [Finset.sum_eq_single j]
      · simp
      · intro j' _ hj'; simp [Pi.single_eq_of_ne hj'.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hsum_eq : ∑ i : ι,
        (∑ j' : ι, (LinearMap.single K Q j') ((f ((LinearMap.single K Q i) (v i))) j') j) =
        ∑ i : ι, f (LinearMap.single K Q i (v i)) j :=
      Finset.sum_congr rfl fun i _ ↦ hinner i
    rw [hsum_eq]
    have hv : v = ∑ i : ι, LinearMap.single K Q i (v i) := by
      funext t; rw [Finset.sum_apply, Finset.sum_eq_single t]
      · simp
      · intro i _ hi; simp [Pi.single_eq_of_ne hi.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    conv_lhs => rw [hv, map_sum]
    rw [Finset.sum_apply]
  rw [hdecomp]
  have hsum_neg : ∀ s : Finset ι,
      IsNegligible (LinearMap.piMap D) (LinearMap.piMap D)
        (∑ i ∈ s, ∑ j : ι, (LinearMap.single K Q j).comp
          (((LinearMap.proj j).comp (f.comp (LinearMap.single K Q i))).comp
            (LinearMap.proj i))) := by
    intro s; classical
    induction s using Finset.induction_on with
    | empty => simp [isNegligible_zero]
    | insert i s hi ih =>
      rw [Finset.sum_insert hi]
      refine isNegligible_add ?_ ih
      have hinner_neg : ∀ t : Finset ι,
          IsNegligible (LinearMap.piMap D) (LinearMap.piMap D)
            (∑ j ∈ t, (LinearMap.single K Q j).comp
              (((LinearMap.proj j).comp (f.comp (LinearMap.single K Q i))).comp
                (LinearMap.proj i))) := by
        intro t
        induction t using Finset.induction_on with
        | empty => simp [isNegligible_zero]
        | insert j t hj iht =>
          rw [Finset.sum_insert hj]
          refine isNegligible_add ?_ iht
          refine isNegligible_comp_left
            (isNegligible_comp_right (hblock i j) (fun _ ↦ rfl)) (fun y ↦ ?_)
          funext r
          by_cases hr : r = j
          · subst hr; simp [LinearMap.piMap]
          · simp [LinearMap.piMap, Pi.single_eq_of_ne hr]
      exact hinner_neg Finset.univ
  exact hsum_neg Finset.univ

/-- Helper: `extMap n (1 + prodMap DM DN)` intertwines with `1 + tensorDiff` on `extProdEquiv`. -/
private lemma extProdEquiv_diff [FiniteDimensional K M] [FiniteDimensional K N]
    (DM : Module.End K M) (DN : Module.End K N) (n : ℕ)
    (w : ∀ i : Fin (n + 1), (⋀[K]^i.1 M) ⊗[K] (⋀[K]^(n - i.1) N)) :
    (extMap n (1 + LinearMap.prodMap DM DN) - 1) (extProdEquiv K M N n w) =
      extProdEquiv K M N n
        (LinearMap.piMap
          (fun i : Fin (n + 1) ↦ tensorDiff (extMap i.1 (1 + DM) - 1)
            (extMap (n - i.1) (1 + DN) - 1)) w) := by
  have h1 : (1 + LinearMap.prodMap DM DN : Module.End K (M × N)) =
      LinearMap.prodMap (1 + DM) (1 + DN) := by
    apply LinearMap.ext; rintro ⟨m, x⟩; simp
  rw [h1, LinearMap.sub_apply, Module.End.one_apply, ← extProdEquiv_naturality]
  rw [← map_sub]
  congr 1; funext i
  change TensorProduct.map (extMap i.1 (1 + DM)) (extMap (n - i.1) (1 + DN)) (w i) - w i =
    tensorDiff (extMap i.1 (1 + DM) - 1) (extMap (n - i.1) (1 + DN) - 1) (w i)
  simp only [tensorDiff, add_sub_cancel, LinearMap.sub_apply, Module.End.one_apply]

/-- Helper: `(extMap n (prodMap f g) - 1)` is negligible whenever `extMap i f - 1` and
`extMap j g - 1` are negligible for all `i, j`. -/
private lemma prodMap_extMap_sub_one_isNegligible (p : ℕ) [Fact p.Prime] [CharP K p]
    [FiniteDimensional K M] [FiniteDimensional K N]
    {DM : Module.End K M} {DN : Module.End K N}
    (hDM : DM ^ p = 0) (hDN : DN ^ p = 0)
    {f : Module.End K M} {g : Module.End K N}
    (hf : ∀ i, IsNegligible (extMap i (1 + DM) - 1) (extMap i (1 + DM) - 1) (extMap i f - 1))
    (hg : ∀ j, IsNegligible (extMap j (1 + DN) - 1) (extMap j (1 + DN) - 1) (extMap j g - 1))
    (n : ℕ) :
    IsNegligible (extMap n (1 + LinearMap.prodMap DM DN) - 1)
      (extMap n (1 + LinearMap.prodMap DM DN) - 1)
      (extMap n (LinearMap.prodMap f g) - 1) := by
  have hDM_ext : ∀ i, (extMap i (1 + DM) - 1) ^ p = 0 := extMap_one_add_sub_one_pow_prime p hDM
  have hDN_ext : ∀ j, (extMap j (1 + DN) - 1) ^ p = 0 := extMap_one_add_sub_one_pow_prime p hDN
  let DP := fun i : Fin (n + 1) ↦
    tensorDiff (extMap i.1 (1 + DM) - 1) (extMap (n - i.1) (1 + DN) - 1)
  let F : Module.End K (∀ i : Fin (n + 1), (⋀[K]^i.1 M) ⊗[K] (⋀[K]^(n - i.1) N)) :=
    LinearMap.piMap
      (fun i : Fin (n + 1) ↦ TensorProduct.map (extMap i.1 f) (extMap (n - i.1) g) - 1)
  have hF_neg : IsNegligible (LinearMap.piMap DP) (LinearMap.piMap DP) F := by
    refine isNegligible_pi_of_blocks fun i j ↦ ?_
    by_cases hij : i = j
    · subst hij
      have heq : (LinearMap.proj i).comp (F.comp (LinearMap.single K _ i)) =
          TensorProduct.map (extMap i.1 f) (extMap (n - i.1) g) - 1 := by
        apply LinearMap.ext; intro x; simp [F]
      rw [heq]
      have hsplit : TensorProduct.map (extMap i.1 f) (extMap (n - i.1) g) - 1 =
          (LinearMap.rTensor _ (extMap i.1 f - 1)).comp (LinearMap.lTensor _ (extMap (n - i.1) g)) +
          LinearMap.lTensor _ (extMap (n - i.1) g - 1) := by
        apply TensorProduct.ext'; intro u v
        simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply,
          Module.End.one_apply, TensorProduct.map_tmul, LinearMap.rTensor_tmul,
          LinearMap.lTensor_tmul, TensorProduct.sub_tmul, TensorProduct.tmul_sub]
        abel
      rw [hsplit]
      have hg_comm : ∀ x, extMap (n - i.1) g ((extMap (n - i.1) (1 + DN) - 1) x) =
          (extMap (n - i.1) (1 + DN) - 1) (extMap (n - i.1) g x) := fun x ↦ by
        have h := (hg (n - i.1)).1 x
        simp only [LinearMap.sub_apply, Module.End.one_apply, map_sub] at h ⊢
        have h0 := sub_eq_zero.mpr h
        rw [← sub_eq_zero]
        calc extMap (n - i.1) g (extMap (n - i.1) (1 + DN) x) - extMap (n - i.1) g x -
              (extMap (n - i.1) (1 + DN) (extMap (n - i.1) g x) - extMap (n - i.1) g x)
            = extMap (n - i.1) g (extMap (n - i.1) (1 + DN) x) - extMap (n - i.1) (1 + DN) x -
              (extMap (n - i.1) g x - x) -
              (extMap (n - i.1) (1 + DN) (extMap (n - i.1) g x) - extMap (n - i.1) g x -
              (extMap (n - i.1) (1 + DN) x - x)) := by abel
          _ = 0 := h0
      refine isNegligible_add ?_ (isNegligible_tensor_left p (hDM_ext i.1) (hg (n - i.1)))
      refine isNegligible_comp_right
        (isNegligible_tensor_right p (hDN_ext (n - i.1)) (hf i.1)) (fun x ↦ ?_)
      induction x using TensorProduct.inductionOn with
      | tmul u v =>
        have hg_v : extMap (n - i.1) g (extMap (n - i.1) (1 + DN) v) =
            extMap (n - i.1) (1 + DN) (extMap (n - i.1) g v) := by
          have h := hg_comm v
          simp only [LinearMap.sub_apply, Module.End.one_apply, map_sub] at h
          exact sub_left_inj.mp h
        simp only [DP, tensorDiff, LinearMap.sub_apply, Module.End.one_apply,
          LinearMap.lTensor_tmul, TensorProduct.map_tmul, LinearMap.add_apply, map_sub,
          map_add, hg_v]
      | add a b ha hb => simp [map_add, ha, hb]
    · have h0 : (LinearMap.proj j).comp (F.comp (LinearMap.single K _ i)) = 0 := by
        apply LinearMap.ext; intro x
        simp [F, Pi.single_eq_of_ne (Ne.symm hij)]
      rw [h0]; exact isNegligible_zero _ _
  have hconj : extMap n (LinearMap.prodMap f g) - 1 = (extProdEquiv K M N n).conj F := by
    apply LinearMap.ext; intro v
    obtain ⟨w, rfl⟩ := (extProdEquiv K M N n).surjective v
    simp only [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearEquiv.symm_apply_apply, LinearMap.sub_apply, Module.End.one_apply, F]
    rw [← extProdEquiv_naturality, ← map_sub]
    congr 1
  rw [hconj]
  exact isNegligible_conj (extProdEquiv K M N n)
    (fun w ↦ (extProdEquiv_diff DM DN n w).symm) hF_neg

/-- Helper: functoriality of `extProdSummand` for arbitrary linear maps
`f : M → M'`, `g : N → N'`. -/
private lemma extProdSummand_map_prodMap {M' N' : Type*} [AddCommGroup M'] [Module K M']
    [AddCommGroup N'] [Module K N']
    (f : M →ₗ[K] M') (g : N →ₗ[K] N') (r : ℕ) (i : Fin (r + 1))
    (u : ⋀[K]^i.1 M) (v : ⋀[K]^(r - i.1) N) :
    exteriorPower.map r (LinearMap.prodMap f g) (extProdSummand K M N r i (u ⊗ₜ[K] v)) =
      extProdSummand K M' N' r i
        (exteriorPower.map i.1 f u ⊗ₜ[K] exteriorPower.map (r - i.1) g v) := by
  let L₁ : (⋀[K]^i.1 M) →ₗ[K] (⋀[K]^(r - i.1) N) →ₗ[K] (⋀[K]^r (M' × N')) :=
    (TensorProduct.mk K (⋀[K]^i.1 M) (⋀[K]^(r - i.1) N)).compr₂
      ((exteriorPower.map r (LinearMap.prodMap f g)).comp (extProdSummand K M N r i))
  let L₂ : (⋀[K]^i.1 M) →ₗ[K] (⋀[K]^(r - i.1) N) →ₗ[K] (⋀[K]^r (M' × N')) :=
    ((TensorProduct.mk K (⋀[K]^i.1 M') (⋀[K]^(r - i.1) N')).compl₁₂
      (exteriorPower.map i.1 f) (exteriorPower.map (r - i.1) g)).compr₂
      (extProdSummand K M' N' r i)
  suffices L₁ = L₂ from LinearMap.congr_fun (LinearMap.congr_fun this u) v
  apply exteriorPower.linearMap_ext
  refine AlternatingMap.ext fun u₀ ↦ ?_
  apply exteriorPower.linearMap_ext
  refine AlternatingMap.ext fun v₀ ↦ ?_
  change exteriorPower.map r (LinearMap.prodMap f g)
      (extProdSummand K M N r i
        (exteriorPower.ιMulti K i.1 u₀ ⊗ₜ[K] exteriorPower.ιMulti K (r - i.1) v₀)) =
    extProdSummand K M' N' r i
      (exteriorPower.map i.1 f (exteriorPower.ιMulti K i.1 u₀) ⊗ₜ[K]
        exteriorPower.map (r - i.1) g (exteriorPower.ιMulti K (r - i.1) v₀))
  rw [extProdSummand_tmul_ιMulti, exteriorPower.map_apply_ιMulti, exteriorPower.map_apply_ιMulti,
    extProdSummand_tmul_ιMulti]
  change exteriorPower.map r (LinearMap.prodMap f g)
      (extCast (by have := i.2; omega : i.1 + (r - i.1) = r) _) =
    extCast (by have := i.2; omega : i.1 + (r - i.1) = r) _
  rw [extCast_ιMulti, extCast_ιMulti, exteriorPower.map_apply_ιMulti]
  congr 1; funext t
  dsimp only [Function.comp_apply, Fin.cast_mk]
  by_cases ht : t.1 < i.1 <;> simp [Fin.append, Fin.addCases, ht]

/-- Helper: action of `(id × addN) ∘ (id × T × id)` on a decomposable summand of
`⋀^n ((X × X) × N)`. -/
private lemma offDiag_step_tmul [FiniteDimensional K M] [FiniteDimensional K N]
    (T : M →ₗ[K] N) (n : ℕ) (i : Fin (n + 1)) (k : Fin (i.1 + 1))
    (a₁ : ⋀[K]^k.1 M) (a₂ : ⋀[K]^(i.1 - k.1) M) (b : ⋀[K]^(n - i.1) N) :
    let step23 : (M × M) × N →ₗ[K] M × N :=
      { toFun := fun z ↦ (z.1.1, T z.1.2 + z.2)
        map_add' := fun _ _ ↦ Prod.ext rfl (by simp [map_add]; abel)
        map_smul' := fun _ _ ↦ Prod.ext rfl (by simp [map_smul]) }
    exteriorPower.map n step23
      (extProdSummand K (M × M) N n i
        ((extProdSummand K M M i.1 k (a₁ ⊗ₜ[K] a₂)) ⊗ₜ[K] b)) =
    extProdSummand K M N n ⟨k.1, by omega⟩
      (a₁ ⊗ₜ[K] (extCast (by omega : i.1 - k.1 + (n - i.1) = n - k.1)
        (exteriorPower.wedge K N (i.1 - k.1) (n - i.1)
          (exteriorPower.map (i.1 - k.1) T a₂) b))) := by
  intro step23
  let f_out : (⋀[K]^i.1 (M × M)) →ₗ[K] (⋀[K]^(n - i.1) N) →ₗ[K] (⋀[K]^n (M × N)) :=
    (TensorProduct.mk K (⋀[K]^i.1 (M × M)) (⋀[K]^(n - i.1) N)).compr₂
      ((exteriorPower.map n step23).comp (extProdSummand K (M × M) N n i))
  let L₁ : (⋀[K]^k.1 M) →ₗ[K] (⋀[K]^(i.1 - k.1) M) →ₗ[K]
      (⋀[K]^(n - i.1) N) →ₗ[K] (⋀[K]^n (M × N)) :=
    (TensorProduct.mk K (⋀[K]^k.1 M) (⋀[K]^(i.1 - k.1) M)).compr₂
      (f_out.comp (extProdSummand K M M i.1 k))
  let g_out : (⋀[K]^k.1 M) →ₗ[K] (⋀[K]^(n - k.1) N) →ₗ[K] (⋀[K]^n (M × N)) :=
    (TensorProduct.mk K (⋀[K]^k.1 M) (⋀[K]^(n - k.1) N)).compr₂
      (extProdSummand K M N n ⟨k.1, by omega⟩)
  let w_N : (⋀[K]^(i.1 - k.1) M) →ₗ[K] (⋀[K]^(n - i.1) N) →ₗ[K] (⋀[K]^(n - k.1) N) :=
    ((exteriorPower.wedge K N (i.1 - k.1) (n - i.1)).compl₁₂
      (exteriorPower.map (i.1 - k.1) T) LinearMap.id).compr₂
      (extCast (by omega : i.1 - k.1 + (n - i.1) = n - k.1)).toLinearMap
  let L₂ : (⋀[K]^k.1 M) →ₗ[K] (⋀[K]^(i.1 - k.1) M) →ₗ[K]
      (⋀[K]^(n - i.1) N) →ₗ[K] (⋀[K]^n (M × N)) :=
    { toFun := fun x₁ ↦ w_N.compr₂ (g_out x₁)
      map_add' := fun x₁ x₁' ↦ by ext x₂ y; simp [map_add]
      map_smul' := fun c x₁ ↦ by ext x₂ y; simp [map_smul] }
  suffices hEq : L₁ = L₂ from
    LinearMap.congr_fun (LinearMap.congr_fun (LinearMap.congr_fun hEq a₁) a₂) b
  apply exteriorPower.linearMap_ext; refine AlternatingMap.ext fun f₁ ↦ ?_
  apply exteriorPower.linearMap_ext; refine AlternatingMap.ext fun f₂ ↦ ?_
  apply exteriorPower.linearMap_ext; refine AlternatingMap.ext fun g ↦ ?_
  change exteriorPower.map n step23
      (extProdSummand K (M × M) N n i
        ((extProdSummand K M M i.1 k
          (exteriorPower.ιMulti K k.1 f₁ ⊗ₜ[K] exteriorPower.ιMulti K (i.1 - k.1) f₂)) ⊗ₜ[K]
          exteriorPower.ιMulti K (n - i.1) g)) =
    extProdSummand K M N n ⟨k.1, by omega⟩
      (exteriorPower.ιMulti K k.1 f₁ ⊗ₜ[K]
        (extCast (by omega : i.1 - k.1 + (n - i.1) = n - k.1)
          (exteriorPower.wedge K N (i.1 - k.1) (n - i.1)
            (exteriorPower.map (i.1 - k.1) T (exteriorPower.ιMulti K (i.1 - k.1) f₂))
            (exteriorPower.ιMulti K (n - i.1) g))))
  rw [extProdSummand_tmul_ιMulti]
  change exteriorPower.map n step23
      (extProdSummand K (M × M) N n i
        ((extCast (by omega : k.1 + (i.1 - k.1) = i.1) _) ⊗ₜ[K] _)) = _
  rw [extCast_ιMulti, extProdSummand_tmul_ιMulti]
  change exteriorPower.map n step23 (extCast (by omega : i.1 + (n - i.1) = n) _) = _
  rw [extCast_ιMulti, exteriorPower.map_apply_ιMulti, exteriorPower.map_apply_ιMulti,
    exteriorPower.wedge_ιMulti, extCast_ιMulti, extProdSummand_tmul_ιMulti]
  change _ = extCast (by omega : k.1 + (n - k.1) = n) _
  rw [extCast_ιMulti]
  congr 1; funext t
  by_cases ht1 : t.1 < k.1
  · have h1 : t.1 < i.1 := by omega
    simp only [Function.comp_apply, Fin.append, Fin.addCases, Fin.val_cast, Fin.val_castLT,
      step23, LinearMap.coe_mk, AddHom.coe_mk, ht1, h1, ↓reduceDIte, LinearMap.inl_apply,
      map_zero, zero_add]
    exact Prod.ext (congrArg f₁ (Fin.ext (by simp))) rfl
  · by_cases ht2 : t.1 < i.1
    · have hlt : t.1 - k.1 < i.1 - k.1 := by omega
      simp only [Function.comp_apply, Fin.append, Fin.addCases, Fin.val_cast, Fin.val_castLT,
        Fin.val_subNat, step23, LinearMap.coe_mk, AddHom.coe_mk, ht1, ht2, hlt, ↓reduceDIte,
        LinearMap.inl_apply, LinearMap.inr_apply, add_zero, eq_rec_constant]
      exact Prod.ext rfl (congrArg (fun x ↦ T (f₂ x)) (Fin.ext (by simp)))
    · have hnot : ¬ (t.1 - k.1 < i.1 - k.1) := by omega
      simp only [Function.comp_apply, Fin.append, Fin.addCases, Fin.val_cast, Fin.val_subNat,
        step23, LinearMap.coe_mk, AddHom.coe_mk, ht1, ht2, hnot, ↓reduceDIte, LinearMap.inr_apply,
        Prod.fst_zero, Prod.snd_zero, map_zero, zero_add, eq_rec_constant]
      exact Prod.ext rfl (congrArg g (Fin.ext (by simp; omega)))

/-- Helper: expansion of `extMap n φ_T` on a single summand `⋀^i M ⊗ ⋀^{n-i} N` in terms of the
diagonal coproduct on `⋀^i M`. -/
private lemma offDiag_block_formula [FiniteDimensional K M] [FiniteDimensional K N]
    (T : M →ₗ[K] N) (n : ℕ) (i : Fin (n + 1))
    (u : ⋀[K]^i.1 M) (v : ⋀[K]^(n - i.1) N) :
    let φT : Module.End K (M × N) :=
      { toFun := fun xy ↦ (xy.1, xy.2 + T xy.1)
        map_add' := fun _ _ ↦ Prod.ext rfl (by simp [map_add]; abel)
        map_smul' := fun _ _ ↦ Prod.ext rfl (by simp [map_smul]) }
    let diagM : M →ₗ[K] M × M := LinearMap.prod LinearMap.id LinearMap.id
    let eMM := extProdEquiv K M M i.1
    let coprod (k : Fin (i.1 + 1)) : (⋀[K]^i.1 M) →ₗ[K] (⋀[K]^k.1 M) ⊗[K] (⋀[K]^(i.1 - k.1) M) :=
      (LinearMap.proj k).comp (eMM.symm.toLinearMap.comp (exteriorPower.map i.1 diagM))
    extMap n φT (extProdEquiv K M N n (LinearMap.single K _ i (u ⊗ₜ[K] v))) =
      ∑ k : Fin (i.1 + 1),
        let hsum : i.1 - k.1 + (n - i.1) = n - k.1 := by omega
        let w : (⋀[K]^k.1 M) ⊗[K] (⋀[K]^(n - k.1) N) :=
          (TensorProduct.assoc K (⋀[K]^k.1 M) (⋀[K]^(i.1 - k.1) N) (⋀[K]^(n - i.1) N) |>.toLinearMap
            |>.comp (LinearMap.rTensor (⋀[K]^(n - i.1) N)
              (LinearMap.lTensor (⋀[K]^k.1 M) (exteriorPower.map (i.1 - k.1) T)))
            |>.comp (LinearMap.rTensor (⋀[K]^(n - i.1) N) (coprod k))) (u ⊗ₜ[K] v)
          |> (LinearMap.lTensor (⋀[K]^k.1 M)
              ((extCast (K := K) (M := N) hsum).toLinearMap.comp
                (TensorProduct.lift (exteriorPower.wedge K N (i.1 - k.1) (n - i.1)))))
        extProdEquiv K M N n (LinearMap.single K _ ⟨k.1, by omega⟩ w) := by
  intro φT diagM eMM coprod
  let addN : N × N →ₗ[K] N := LinearMap.fst K N N + LinearMap.snd K N N
  let step1 : M × N →ₗ[K] (M × M) × N := LinearMap.prodMap diagM LinearMap.id
  let step2 : (M × M) × N →ₗ[K] M × (N × N) :=
    { toFun := fun z ↦ (z.1.1, (T z.1.2, z.2))
      map_add' := fun _ _ ↦ Prod.ext rfl (Prod.ext (by simp [map_add]) rfl)
      map_smul' := fun _ _ ↦ Prod.ext rfl (Prod.ext (by simp [map_smul]) rfl) }
  let step3 : M × (N × N) →ₗ[K] M × N := LinearMap.prodMap LinearMap.id addN
  have hφ_fact : φT = (step3.comp step2).comp step1 := by
    apply LinearMap.ext; rintro ⟨x, y⟩
    exact Prod.ext rfl (by simp [φT, step1, step2, step3, diagM, addN, add_comm])
  have hu_eq : exteriorPower.map i.1 diagM u =
      ∑ k : Fin (i.1 + 1), eMM (LinearMap.single K _ k (coprod k u)) := by
    have hsum : eMM.symm (exteriorPower.map i.1 diagM u) =
        ∑ k : Fin (i.1 + 1), LinearMap.single K _ k (coprod k u) := by
      funext t; rw [Finset.sum_apply, Finset.sum_eq_single t]
      · simp [coprod]
      · intro k _ hk; simp [Pi.single_eq_of_ne hk.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [← eMM.apply_symm_apply (exteriorPower.map i.1 diagM u), hsum]
    exact map_sum eMM.toLinearMap _ _
  have hstep_single : ∀ (k : Fin (i.1 + 1)) (z : (⋀[K]^k.1 M) ⊗[K] (⋀[K]^(i.1 - k.1) M)),
      exteriorPower.map n (step3.comp step2)
        (extProdEquiv K (M × M) N n
          (LinearMap.single K _ i ((eMM (LinearMap.single K _ k z)) ⊗ₜ[K] v))) =
      extProdEquiv K M N n (LinearMap.single K _ ⟨k.1, by omega⟩
        ((LinearMap.lTensor (⋀[K]^k.1 M)
            ((extCast (K := K) (M := N)
                (by omega : i.1 - k.1 + (n - i.1) = n - k.1)).toLinearMap.comp
              (TensorProduct.lift (exteriorPower.wedge K N (i.1 - k.1) (n - i.1)))))
          (TensorProduct.assoc K (⋀[K]^k.1 M) (⋀[K]^(i.1 - k.1) N) (⋀[K]^(n - i.1) N)
            (LinearMap.rTensor (⋀[K]^(n - i.1) N)
              (LinearMap.lTensor (⋀[K]^k.1 M) (exteriorPower.map (i.1 - k.1) T))
              (z ⊗ₜ[K] v))))) := by
    intro k z
    let mkV : (⋀[K]^i.1 (M × M)) →ₗ[K] (⋀[K]^i.1 (M × M)) ⊗[K] (⋀[K]^(n - i.1) N) :=
      (TensorProduct.mk K _ _).flip v
    let mkV' : ((⋀[K]^k.1 M) ⊗[K] (⋀[K]^(i.1 - k.1) M)) →ₗ[K]
        ((⋀[K]^k.1 M) ⊗[K] (⋀[K]^(i.1 - k.1) M)) ⊗[K] (⋀[K]^(n - i.1) N) :=
      (TensorProduct.mk K _ _).flip v
    let lhsL : ((⋀[K]^k.1 M) ⊗[K] (⋀[K]^(i.1 - k.1) M)) →ₗ[K] ⋀[K]^n (M × N) :=
      (exteriorPower.map n (step3.comp step2)).comp
        ((extProdEquiv K (M × M) N n).toLinearMap.comp
          ((LinearMap.single K
              (fun t : Fin (n + 1) ↦ (⋀[K]^t.1 (M × M)) ⊗[K] (⋀[K]^(n - t.1) N)) i).comp
            (mkV.comp (eMM.toLinearMap.comp
              (LinearMap.single K
                (fun t : Fin (i.1 + 1) ↦ (⋀[K]^t.1 M) ⊗[K] (⋀[K]^(i.1 - t.1) M)) k)))))
    let rhsL : ((⋀[K]^k.1 M) ⊗[K] (⋀[K]^(i.1 - k.1) M)) →ₗ[K] ⋀[K]^n (M × N) :=
      (extProdEquiv K M N n).toLinearMap.comp
        ((LinearMap.single K
            (fun t : Fin (n + 1) ↦ (⋀[K]^t.1 M) ⊗[K] (⋀[K]^(n - t.1) N))
            ⟨k.1, by omega⟩).comp
          ((LinearMap.lTensor (⋀[K]^k.1 M)
              ((extCast (K := K) (M := N)
                  (by omega : i.1 - k.1 + (n - i.1) = n - k.1)).toLinearMap.comp
                (TensorProduct.lift (exteriorPower.wedge K N (i.1 - k.1) (n - i.1))))).comp
            ((TensorProduct.assoc K (⋀[K]^k.1 M) (⋀[K]^(i.1 - k.1) N)
                (⋀[K]^(n - i.1) N)).toLinearMap.comp
              ((LinearMap.rTensor (⋀[K]^(n - i.1) N)
                  (LinearMap.lTensor (⋀[K]^k.1 M) (exteriorPower.map (i.1 - k.1) T))).comp
                mkV'))))
    have heq : lhsL = rhsL := TensorProduct.ext' fun u₁ u₂ ↦ by
      simp only [lhsL, rhsL, mkV, mkV', LinearMap.comp_apply, LinearMap.flip_apply,
        TensorProduct.mk_apply, LinearEquiv.coe_coe, LinearMap.rTensor_tmul,
        LinearMap.lTensor_tmul, TensorProduct.assoc_tmul, TensorProduct.lift.tmul]
      rw [extProdEquiv_single, extProdEquiv_single, extProdEquiv_single]
      have h23 : step3.comp step2 =
          { toFun := fun z : (M × M) × N ↦ (z.1.1, T z.1.2 + z.2)
            map_add' := fun _ _ ↦ Prod.ext rfl (by simp [map_add]; abel)
            map_smul' := fun _ _ ↦ Prod.ext rfl (by simp [map_smul]) } := by
        apply LinearMap.ext; rintro ⟨⟨x₁, x₂⟩, y⟩; exact Prod.ext rfl rfl
      rw [h23]
      exact offDiag_step_tmul T n i k u₁ u₂ v
    exact LinearMap.congr_fun heq z
  have hstep1 : exteriorPower.map n step1
        (extProdEquiv K M N n (LinearMap.single K _ i (u ⊗ₜ[K] v))) =
      extProdEquiv K (M × M) N n
        (LinearMap.single K _ i (exteriorPower.map i.1 diagM u ⊗ₜ[K] v)) := by
    rw [extProdEquiv_single, extProdEquiv_single]
    have h := extProdSummand_map_prodMap diagM (LinearMap.id : Module.End K N) n i u v
    rw [exteriorPower.map_id, LinearMap.id_apply] at h
    exact h
  rw [hφ_fact, extMap, exteriorPower.map_comp, LinearMap.comp_apply, hstep1, hu_eq,
    TensorProduct.sum_tmul, map_sum, map_sum, map_sum]
  exact Finset.sum_congr rfl fun k _ ↦ hstep_single k (coprod k u)

/-- Helper: top component of the diagonal coproduct on `⋀^i M`. -/
private lemma offDiag_coprod_top [FiniteDimensional K M] (m : ℕ) (u : ⋀[K]^m M) :
    let diagM : M →ₗ[K] M × M := LinearMap.prod LinearMap.id LinearMap.id
    let eMM := extProdEquiv K M M m
    let emptyM : Fin (m - m) → M := fun t ↦ False.elim (by have := t.2; omega)
    (LinearMap.proj (R := K) (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)))
      (eMM.symm (exteriorPower.map m diagM u)) =
      u ⊗ₜ[K] exteriorPower.ιMulti K (m - m) emptyM := by
  intro diagM eMM emptyM
  let coprod (k : Fin (m + 1)) : (⋀[K]^m M) →ₗ[K] (⋀[K]^k.1 M) ⊗[K] (⋀[K]^(m - k.1) M) :=
    (LinearMap.proj k).comp (eMM.symm.toLinearMap.comp (exteriorPower.map m diagM))
  change coprod ⟨m, Nat.lt_succ_self m⟩ u = u ⊗ₜ[K] exteriorPower.ιMulti K (m - m) emptyM
  have hfst : (LinearMap.fst K M M).comp diagM = LinearMap.id := by
    apply LinearMap.ext; intro x; rfl
  have h1 : exteriorPower.map m (LinearMap.fst K M M) (exteriorPower.map m diagM u) = u := by
    rw [← LinearMap.comp_apply, ← exteriorPower.map_comp, hfst, exteriorPower.map_id,
      LinearMap.id_apply]
  have h2 : exteriorPower.map m (LinearMap.fst K M M) (exteriorPower.map m diagM u) =
      ∑ k : Fin (m + 1), exteriorPower.map m (LinearMap.fst K M M)
        (eMM (LinearMap.single K _ k (coprod k u))) := by
    have hsum : eMM.symm (exteriorPower.map m diagM u) =
        ∑ k : Fin (m + 1), LinearMap.single K _ k (coprod k u) := by
      funext t; rw [Finset.sum_apply, Finset.sum_eq_single t]
      · simp [coprod]
      · intro k _ hk; simp [Pi.single_eq_of_ne hk.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [← eMM.apply_symm_apply (exteriorPower.map m diagM u), hsum, map_sum, map_sum]
  have hkill : ∀ k : Fin (m + 1), k.1 < m →
      exteriorPower.map m (LinearMap.fst K M M)
        (eMM (LinearMap.single K _ k (coprod k u))) = 0 := by
    intro k hk
    generalize coprod k u = z
    induction z using TensorProduct.inductionOn with
    | add z₁ z₂ h₁ h₂ => rw [map_add, map_add, map_add, h₁, h₂, add_zero]
    | tmul u₁ u₂ =>
      suffices ∀ (a₁ : ⋀[K]^k.1 M) (a₂ : ⋀[K]^(m - k.1) M),
          exteriorPower.map m (LinearMap.fst K M M)
            (eMM (LinearMap.single K _ k (a₁ ⊗ₜ[K] a₂))) = 0 from this u₁ u₂
      let L : (⋀[K]^k.1 M) →ₗ[K] (⋀[K]^(m - k.1) M) →ₗ[K] (⋀[K]^m M) :=
        (TensorProduct.mk K (⋀[K]^k.1 M) (⋀[K]^(m - k.1) M)).compr₂
          ((exteriorPower.map m (LinearMap.fst K M M)).comp
            (eMM.toLinearMap.comp
              (LinearMap.single K
                (fun t : Fin (m + 1) ↦ (⋀[K]^t.1 M) ⊗[K] (⋀[K]^(m - t.1) M)) k)))
      suffices L = 0 from fun a₁ a₂ ↦ by
        have := LinearMap.congr_fun (LinearMap.congr_fun this a₁) a₂; simpa [L] using this
      apply exteriorPower.linearMap_ext; refine AlternatingMap.ext fun f₁ ↦ ?_
      apply exteriorPower.linearMap_ext; refine AlternatingMap.ext fun f₂ ↦ ?_
      change exteriorPower.map m (LinearMap.fst K M M)
          (eMM (LinearMap.single K _ k
            (exteriorPower.ιMulti K k.1 f₁ ⊗ₜ[K] exteriorPower.ιMulti K (m - k.1) f₂))) = 0
      rw [show eMM (LinearMap.single K _ k _) = _ from extProdEquiv_single m k _,
        extProdSummand_tmul_ιMulti]
      change exteriorPower.map m (LinearMap.fst K M M)
        (extCast (by omega : k.1 + (m - k.1) = m) _) = 0
      rw [extCast_ιMulti, exteriorPower.map_apply_ιMulti]
      let t₀ : Fin m := ⟨k.1, hk⟩
      have hupd : LinearMap.fst K M M ∘
          (Fin.append (LinearMap.inl K M M ∘ f₁) (LinearMap.inr K M M ∘ f₂) ∘
            Fin.cast (by omega)) =
          Function.update (LinearMap.fst K M M ∘
            (Fin.append (LinearMap.inl K M M ∘ f₁) (LinearMap.inr K M M ∘ f₂) ∘
              Fin.cast (by omega))) t₀ 0 := by
        funext t; by_cases h : t = t₀
        · subst h; simp [t₀, Fin.append, Fin.addCases]
        · simp [h]
      rw [hupd, (exteriorPower.ιMulti K m).map_update_zero]
  rw [Finset.sum_eq_single ⟨m, Nat.lt_succ_self m⟩] at h2
  · rw [h1] at h2
    have h0eq : m - m = 0 := Nat.sub_self m
    obtain ⟨w, hw⟩ : ∃ w : ⋀[K]^m M,
        coprod ⟨m, Nat.lt_succ_self m⟩ u =
          w ⊗ₜ[K] exteriorPower.ιMulti K (m - m) emptyM := by
      let e0 : (⋀[K]^m M) ⊗[K] (⋀[K]^(m - m) M) ≃ₗ[K] (⋀[K]^m M) :=
        (TensorProduct.congr (LinearEquiv.refl K _)
          ((extCast h0eq).trans (exteriorPower.zeroEquiv K M))).trans
          (TensorProduct.rid K _)
      refine ⟨e0 (coprod ⟨m, Nat.lt_succ_self m⟩ u), ?_⟩
      apply e0.injective
      have he0_one : (extCast h0eq) (exteriorPower.ιMulti K (m - m) emptyM) =
          exteriorPower.ιMulti K 0 Fin.elim0 := by
        rw [extCast_ιMulti]; congr 1
      simp only [e0, LinearEquiv.trans_apply, TensorProduct.congr_tmul, LinearEquiv.refl_apply,
        he0_one, TensorProduct.rid_tmul]
      have hz : exteriorPower.zeroEquiv K M (exteriorPower.ιMulti K 0 Fin.elim0) = 1 := by
        simp [exteriorPower.zeroEquiv]
      rw [hz, one_smul]
    rw [hw] at h2 ⊢
    have htop_eval : ∀ w : ⋀[K]^m M,
        exteriorPower.map m (LinearMap.fst K M M)
          (eMM (LinearMap.single K _ ⟨m, Nat.lt_succ_self m⟩
            (w ⊗ₜ[K] exteriorPower.ιMulti K (m - m) emptyM))) = w := by
      intro w
      let L : Module.End K (⋀[K]^m M) :=
        { toFun := fun a ↦ exteriorPower.map m (LinearMap.fst K M M)
            (eMM (LinearMap.single K _ ⟨m, Nat.lt_succ_self m⟩
              (a ⊗ₜ[K] exteriorPower.ιMulti K (m - m) emptyM)))
          map_add' := fun _ _ ↦ by rw [TensorProduct.add_tmul, map_add, map_add, map_add]
          map_smul' := fun _ _ ↦ by
            rw [← TensorProduct.smul_tmul', map_smul, map_smul, map_smul]; rfl }
      suffices L = LinearMap.id from LinearMap.congr_fun this w
      apply exteriorPower.linearMap_ext; refine AlternatingMap.ext fun f ↦ ?_
      change exteriorPower.map m (LinearMap.fst K M M)
          (eMM (LinearMap.single K _ ⟨m, Nat.lt_succ_self m⟩
            (exteriorPower.ιMulti K m f ⊗ₜ[K]
              exteriorPower.ιMulti K (m - m) emptyM))) =
        exteriorPower.ιMulti K m f
      rw [show eMM (LinearMap.single K _ _ _) = _ from extProdEquiv_single m _ _,
        extProdSummand_tmul_ιMulti]
      change exteriorPower.map m (LinearMap.fst K M M)
        (extCast (by omega : m + (m - m) = m) _) = exteriorPower.ιMulti K m f
      rw [extCast_ιMulti, exteriorPower.map_apply_ιMulti]
      congr 1; funext t
      simp only [Function.comp_apply, Fin.append, Fin.addCases, Fin.val_cast, t.2, ↓reduceDIte,
        LinearMap.inl_apply, LinearMap.fst_apply]
      exact congrArg f (Fin.ext (by simp))
    rw [htop_eval w] at h2
    rw [h2]
  · intro k _ hk
    exact hkill k (by have := k.2; have : k.1 ≠ m := fun h ↦ hk (Fin.ext h); omega)
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Helper: the `i ≤ j` blocks of `extMap n φ_T - 1` vanish identically on `⋀^i M ⊗ ⋀^{n-i} N`. -/
private lemma offDiag_upper_block_zero [FiniteDimensional K M] [FiniteDimensional K N]
    (T : M →ₗ[K] N) (n : ℕ) (i j : Fin (n + 1)) (hij_le : i.1 ≤ j.1) :
    let φT : Module.End K (M × N) :=
      { toFun := fun xy ↦ (xy.1, xy.2 + T xy.1)
        map_add' := fun _ _ ↦ Prod.ext rfl (by simp [map_add]; abel)
        map_smul' := fun _ _ ↦ Prod.ext rfl (by simp [map_smul]) }
    let G : Module.End K (∀ t : Fin (n + 1), (⋀[K]^t.1 M) ⊗[K] (⋀[K]^(n - t.1) N)) :=
      (extProdEquiv K M N n).symm.toLinearMap.comp
        ((extMap n φT - 1).comp (extProdEquiv K M N n).toLinearMap)
    (LinearMap.proj j).comp (G.comp (LinearMap.single K _ i)) = 0 := by
  intro φT G
  apply TensorProduct.ext'; intro u v
  simp only [LinearMap.comp_apply, LinearMap.proj_apply, G, LinearEquiv.coe_coe,
    LinearMap.sub_apply, Module.End.one_apply, map_sub, LinearEquiv.symm_apply_apply,
    LinearMap.zero_apply]
  rw [offDiag_block_formula T n i u v, map_sum, Finset.sum_apply]
  by_cases hij : j = i
  · subst hij
    rw [Finset.sum_eq_single ⟨j.1, Nat.lt_succ_self j.1⟩]
    · simp only [LinearEquiv.symm_apply_apply, LinearMap.single_apply, Pi.single_eq_same,
        LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.rTensor_tmul]
      rw [offDiag_coprod_top j.1 u]
      simp only [LinearMap.lTensor_tmul, TensorProduct.assoc_tmul]
      let emptyM : Fin (j.1 - j.1) → M := fun t ↦ False.elim (by have := t.2; omega)
      let emptyN : Fin (j.1 - j.1) → N := fun t ↦ False.elim (by have := t.2; omega)
      have hwedge0 : ∀ (w : ⋀[K]^(n - j.1) N),
          extCast (by omega : j.1 - j.1 + (n - j.1) = n - j.1)
            (exteriorPower.wedge K N (j.1 - j.1) (n - j.1)
              (exteriorPower.ιMulti K (j.1 - j.1) emptyN) w) = w := by
        intro w
        have hsub : j.1 - j.1 = 0 := Nat.sub_self j.1
        let L : Module.End K (⋀[K]^(n - j.1) N) :=
          (extCast (by omega : j.1 - j.1 + (n - j.1) = n - j.1)).toLinearMap.comp
            (exteriorPower.wedge K N (j.1 - j.1) (n - j.1)
              (exteriorPower.ιMulti K (j.1 - j.1) emptyN))
        suffices L = LinearMap.id from LinearMap.congr_fun this w
        apply exteriorPower.linearMap_ext; refine AlternatingMap.ext fun g ↦ ?_
        change extCast (by omega : j.1 - j.1 + (n - j.1) = n - j.1)
            (exteriorPower.wedge K N (j.1 - j.1) (n - j.1)
              (exteriorPower.ιMulti K (j.1 - j.1) emptyN) (exteriorPower.ιMulti K (n - j.1) g)) = _
        rw [exteriorPower.wedge_ιMulti, extCast_ιMulti]
        congr 1; funext t
        simp only [Function.comp_apply, Fin.append, Fin.addCases, Fin.val_cast, hsub,
          Nat.not_lt_zero, ↓reduceDIte, eq_rec_constant]
        exact congrArg g (Fin.ext (by simp))
      change u ⊗ₜ[K] (extCast (by omega : j.1 - j.1 + (n - j.1) = n - j.1)
          (exteriorPower.wedge K N (j.1 - j.1) (n - j.1)
            (exteriorPower.map (j.1 - j.1) T
              (exteriorPower.ιMulti K (j.1 - j.1) emptyM)) v)) - u ⊗ₜ[K] v = 0
      have h0T' : exteriorPower.map (j.1 - j.1) T
          (exteriorPower.ιMulti K (j.1 - j.1) emptyM) =
          exteriorPower.ιMulti K (j.1 - j.1) emptyN := by
        rw [exteriorPower.map_apply_ιMulti]
        congr 1; funext t; exact absurd t.2 (by omega)
      rw [h0T', hwedge0 v, sub_self]
    · intro k _ hk
      rw [LinearEquiv.symm_apply_apply]
      have hne : j ≠ (⟨k.1, by omega⟩ : Fin (n + 1)) := fun h ↦
        hk (Fin.ext (by have := congrArg Fin.val h; dsimp at this ⊢; omega))
      simp [Pi.single_eq_of_ne hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [LinearMap.single_apply, Pi.single_eq_of_ne hij, sub_zero]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [LinearEquiv.symm_apply_apply]
    have hne' : j ≠ (⟨k.1, by omega⟩ : Fin (n + 1)) := fun h ↦ by
      have := congrArg Fin.val h; dsimp at this; have := k.2; omega
    simp [Pi.single_eq_of_ne hne']

/-- Helper: `extCast ∘ wedge` intertwines `extMap` on the two exterior factors. -/
private lemma extCast_wedge_extMap [FiniteDimensional K N] {a b c : ℕ} (h : a + b = c)
    (f : Module.End K N) (x : ⋀[K]^a N) (y : ⋀[K]^b N) :
    extCast h (exteriorPower.wedge K N a b (extMap a f x) (extMap b f y)) =
      extMap c f (extCast h (exteriorPower.wedge K N a b x y)) := by
  let W₁ : (⋀[K]^a N) →ₗ[K] (⋀[K]^b N) →ₗ[K] (⋀[K]^c N) :=
    ((exteriorPower.wedge K N a b).compl₁₂ (extMap a f) (extMap b f)).compr₂ (extCast h).toLinearMap
  let W₂ : (⋀[K]^a N) →ₗ[K] (⋀[K]^b N) →ₗ[K] (⋀[K]^c N) :=
    (exteriorPower.wedge K N a b).compr₂ ((extMap c f).comp (extCast h).toLinearMap)
  suffices W₁ = W₂ from LinearMap.congr_fun (LinearMap.congr_fun this x) y
  apply exteriorPower.linearMap_ext; refine AlternatingMap.ext fun f₁ ↦ ?_
  apply exteriorPower.linearMap_ext; refine AlternatingMap.ext fun f₂ ↦ ?_
  change extCast h (exteriorPower.wedge K N a b
      (extMap a f (exteriorPower.ιMulti K a f₁)) (extMap b f (exteriorPower.ιMulti K b f₂))) =
    extMap c f (extCast h (exteriorPower.wedge K N a b
      (exteriorPower.ιMulti K a f₁) (exteriorPower.ιMulti K b f₂)))
  rw [extMap, extMap, extMap, exteriorPower.map_apply_ιMulti, exteriorPower.map_apply_ιMulti,
    exteriorPower.wedge_ιMulti, exteriorPower.wedge_ιMulti, extCast_ιMulti, extCast_ιMulti,
    exteriorPower.map_apply_ιMulti]
  congr 1; funext t
  dsimp only [Function.comp_apply, Fin.cast_mk]
  by_cases ht : t.1 < a <;> simp [Fin.append, Fin.addCases, ht]

/-- Helper: `leftMap` (`id ⊗ (extCast ∘ wedge)` precomposed with `TensorProduct.assoc`) intertwines
the nested `tensorDiff` with the outer `tensorDiff`. -/
private lemma offDiag_left_comm [FiniteDimensional K M] [FiniteDimensional K N]
    {a b c d : ℕ} (h : b + c = d) (DM : Module.End K M) (DN : Module.End K N) :
    let leftMap : ((⋀[K]^a M) ⊗[K] (⋀[K]^b N)) ⊗[K] (⋀[K]^c N) →ₗ[K] (⋀[K]^a M) ⊗[K] (⋀[K]^d N) :=
      (LinearMap.lTensor (⋀[K]^a M)
        ((extCast (K := K) (M := N) h).toLinearMap.comp
          (TensorProduct.lift (exteriorPower.wedge K N b c)))).comp
        (TensorProduct.assoc K (⋀[K]^a M) (⋀[K]^b N) (⋀[K]^c N)).toLinearMap
    ∀ x, leftMap (tensorDiff (tensorDiff (extMap a (1 + DM) - 1) (extMap b (1 + DN) - 1))
        (extMap c (1 + DN) - 1) x) =
      tensorDiff (extMap a (1 + DM) - 1) (extMap d (1 + DN) - 1) (leftMap x) := by
  intro leftMap x
  let D1 := tensorDiff (tensorDiff (extMap a (1 + DM) - 1) (extMap b (1 + DN) - 1))
    (extMap c (1 + DN) - 1)
  let D2 := tensorDiff (extMap a (1 + DM) - 1) (extMap d (1 + DN) - 1)
  change leftMap (D1 x) = D2 (leftMap x)
  induction x using TensorProduct.inductionOn with
  | tmul u v =>
    induction u using TensorProduct.inductionOn with
    | tmul u₁ u₂ =>
      simp only [leftMap, D1, D2, tensorDiff, LinearMap.sub_apply, Module.End.one_apply,
        add_sub_cancel, LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.map_tmul,
        TensorProduct.assoc_tmul, LinearMap.lTensor_tmul, TensorProduct.lift.tmul,
        map_sub, extCast_wedge_extMap]
    | add a' b' ha hb => rw [TensorProduct.add_tmul, map_add, map_add, map_add, map_add, ha, hb]
  | add a' b' ha hb => rw [map_add, map_add, map_add, map_add, ha, hb]

/-- Helper: the diagonal coproduct on `⋀^m M` intertwines `extMap m (1 + D) - 1` with
`tensorDiff` on `⋀^k M ⊗ ⋀^{m-k} M`. -/
private lemma offDiag_coprod_comm [FiniteDimensional K M] (DM : Module.End K M)
    (m : ℕ) (k : Fin (m + 1)) (u : ⋀[K]^m M) :
    let diagM : M →ₗ[K] M × M := LinearMap.prod LinearMap.id LinearMap.id
    let eMM := extProdEquiv K M M m
    let coprod := (LinearMap.proj (R := K) k).comp
      (eMM.symm.toLinearMap.comp (exteriorPower.map m diagM))
    coprod ((extMap m (1 + DM) - 1) u) =
      tensorDiff (extMap k.1 (1 + DM) - 1) (extMap (m - k.1) (1 + DM) - 1) (coprod u) := by
  intro diagM eMM coprod
  have hdiag_comm : diagM.comp (1 + DM) = (LinearMap.prodMap (1 + DM) (1 + DM)).comp diagM := by
    apply LinearMap.ext; intro x; ext <;> simp [diagM]
  have hnat : exteriorPower.map m diagM (extMap m (1 + DM) u) =
      extMap m (LinearMap.prodMap (1 + DM) (1 + DM)) (exteriorPower.map m diagM u) := by
    have h := LinearMap.congr_fun (by
      change (exteriorPower.map m diagM).comp (exteriorPower.map m (1 + DM)) =
        (exteriorPower.map m (LinearMap.prodMap (1 + DM) (1 + DM))).comp
          (exteriorPower.map m diagM)
      rw [← exteriorPower.map_comp, ← exteriorPower.map_comp, hdiag_comm]) u
    exact h
  have h1 := extProdEquiv_diff DM DM m (eMM.symm (exteriorPower.map m diagM u))
  rw [LinearEquiv.apply_symm_apply] at h1
  have h2 : (1 + LinearMap.prodMap DM DM : Module.End K (M × M)) =
      LinearMap.prodMap (1 + DM) (1 + DM) := by
    apply LinearMap.ext; rintro ⟨x₁, x₂⟩; simp
  rw [h2] at h1
  have h3 : eMM.symm (exteriorPower.map m diagM ((extMap m (1 + DM) - 1) u)) =
      LinearMap.piMap (fun t : Fin (m + 1) ↦
        tensorDiff (extMap t.1 (1 + DM) - 1) (extMap (m - t.1) (1 + DM) - 1))
        (eMM.symm (exteriorPower.map m diagM u)) := by
    apply eMM.injective
    rw [LinearEquiv.apply_symm_apply, LinearMap.sub_apply, Module.End.one_apply, map_sub,
      hnat, ← h1]
    simp
  exact congrFun h3 k

/-- Off-diagonal elementary Theorem A: for `Fin a → K` (`1 ≤ a ≤ p`), any `DN^p = 0`, and
any `T : (Fin a → K) →ₗ[K] N` in `IsInRad p (shift K a) DN`, the shear
`φ_T (x, y) = (x, y + T x)` satisfies `IsNegligible _ _ (extMap n φ_T - 1)` for every `n : ℕ`. -/
private lemma offDiag_extMap_sub_one_isNegligible (p : ℕ) [Fact p.Prime] [CharP K p]
    [FiniteDimensional K N] {a : ℕ} (ha1 : 1 ≤ a) (hap : a ≤ p)
    {DN : Module.End K N} (hDN : DN ^ p = 0)
    {T : (Fin a → K) →ₗ[K] N} (hT : IsInRad p (shift K a) DN T) (n : ℕ) :
    let φT : Module.End K ((Fin a → K) × N) :=
      { toFun := fun xy ↦ (xy.1, xy.2 + T xy.1)
        map_add' := fun _ _ ↦ Prod.ext rfl (by simp [map_add]; abel)
        map_smul' := fun _ _ ↦ Prod.ext rfl (by simp [map_smul]) }
    IsNegligible (extMap n (1 + LinearMap.prodMap (shift K a) DN) - 1)
      (extMap n (1 + LinearMap.prodMap (shift K a) DN) - 1)
      (extMap n φT - 1) := by
  intro φT
  let DX : Module.End K (Fin a → K) := shift K a
  have hDX : DX ^ p = 0 := by
    dsimp [DX]; rw [show p = a + (p - a) by omega, pow_add, shift_pow_self, zero_mul]
  have hDX_ext : ∀ i, (extMap i (1 + DX) - 1) ^ p = 0 := extMap_one_add_sub_one_pow_prime p hDX
  have hDN_ext : ∀ j, (extMap j (1 + DN) - 1) ^ p = 0 := extMap_one_add_sub_one_pow_prime p hDN
  let diagX : (Fin a → K) →ₗ[K] (Fin a → K) × (Fin a → K) :=
    LinearMap.prod LinearMap.id LinearMap.id
  -- Conjugate `extMap n φT - 1` onto `Π_i (⋀^i (Fin a → K) ⊗ ⋀^{n-i} N)`.
  let DP := fun i : Fin (n + 1) ↦
    tensorDiff (extMap i.1 (1 + DX) - 1) (extMap (n - i.1) (1 + DN) - 1)
  let G : Module.End K (∀ i : Fin (n + 1), (⋀[K]^i.1 (Fin a → K)) ⊗[K] (⋀[K]^(n - i.1) N)) :=
    (extProdEquiv K (Fin a → K) N n).symm.toLinearMap.comp
      ((extMap n φT - 1).comp (extProdEquiv K (Fin a → K) N n).toLinearMap)
  suffices hG : IsNegligible (LinearMap.piMap DP) (LinearMap.piMap DP) G by
    have hconj : extMap n φT - 1 = (extProdEquiv K (Fin a → K) N n).conj G := by
      apply LinearMap.ext; intro v
      simp [G, LinearEquiv.conj_apply]
    rw [hconj]
    exact isNegligible_conj (extProdEquiv K (Fin a → K) N n)
      (fun w ↦ (extProdEquiv_diff DX DN n w).symm) hG
  -- Show each `(i, j)` block of `G` is negligible!
  refine isNegligible_pi_of_blocks fun i j ↦ ?_
  let eXX := extProdEquiv K (Fin a → K) (Fin a → K) i.1
  let coprod (k : Fin (i.1 + 1)) :
      (⋀[K]^i.1 (Fin a → K)) →ₗ[K] (⋀[K]^k.1 (Fin a → K)) ⊗[K] (⋀[K]^(i.1 - k.1) (Fin a → K)) :=
    (LinearMap.proj k).comp (eXX.symm.toLinearMap.comp (exteriorPower.map i.1 diagX))
  have hcoprod_comm : ∀ (k : Fin (i.1 + 1)) (u : ⋀[K]^i.1 (Fin a → K)),
      coprod k ((extMap i.1 (1 + DX) - 1) u) =
        tensorDiff (extMap k.1 (1 + DX) - 1) (extMap (i.1 - k.1) (1 + DX) - 1) (coprod k u) :=
    fun k u ↦ offDiag_coprod_comm DX i.1 k u
  -- Now evaluate the `(i, j)` block of `G`!
  by_cases hji : j.1 < i.1
  · -- Strictly lower block (`j < i`, `k = i - j ≥ 1`): factors through `id ⊗ extMap (i - j) T`.
    let kFin : Fin (i.1 + 1) := ⟨j.1, by omega⟩
    let blk : ((⋀[K]^i.1 (Fin a → K)) ⊗[K] (⋀[K]^(n - i.1) N)) →ₗ[K]
        ((⋀[K]^j.1 (Fin a → K)) ⊗[K] (⋀[K]^(n - j.1) N)) :=
      (LinearMap.lTensor (⋀[K]^j.1 (Fin a → K))
        ((extCast (K := K) (M := N)
            (by omega : i.1 - j.1 + (n - i.1) = n - j.1)).toLinearMap.comp
          (TensorProduct.lift (exteriorPower.wedge K N (i.1 - j.1) (n - i.1))))).comp
      ((TensorProduct.assoc K (⋀[K]^j.1 (Fin a → K)) (⋀[K]^(i.1 - j.1) N)
          (⋀[K]^(n - i.1) N)).toLinearMap.comp
        ((LinearMap.rTensor (⋀[K]^(n - i.1) N)
          (LinearMap.lTensor (⋀[K]^j.1 (Fin a → K)) (exteriorPower.map (i.1 - j.1) T))).comp
        (LinearMap.rTensor (⋀[K]^(n - i.1) N) (coprod kFin))))
    have hblk_eq : (LinearMap.proj j).comp (G.comp (LinearMap.single K _ i)) = blk := by
      apply TensorProduct.ext'; intro u v
      have hne : j ≠ i := fun h ↦ by have := congrArg Fin.val h; omega
      simp only [LinearMap.comp_apply, LinearMap.proj_apply, G, LinearEquiv.coe_coe,
        LinearMap.sub_apply, Module.End.one_apply, map_sub, LinearEquiv.symm_apply_apply,
        LinearMap.single_apply, Pi.single_eq_of_ne hne, sub_zero]
      change (extProdEquiv K (Fin a → K) N n).symm
          (extMap n φT (extProdEquiv K (Fin a → K) N n (LinearMap.single K _ i (u ⊗ₜ[K] v)))) j =
        blk (u ⊗ₜ[K] v)
      rw [offDiag_block_formula T n i u v, map_sum, Finset.sum_apply, Finset.sum_eq_single kFin]
      · simp [blk, kFin, coprod, eXX, diagX]
      · intro k _ hk
        rw [LinearEquiv.symm_apply_apply]
        have hne' : j ≠ (⟨k.1, by omega⟩ : Fin (n + 1)) := fun h ↦
          hk (Fin.ext (by have := congrArg Fin.val h; dsimp [kFin] at this ⊢; omega))
        simp [Pi.single_eq_of_ne hne']
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hblk_eq]
    have hT_neg : IsNegligible (extMap (i.1 - j.1) (1 + DX) - 1)
        (extMap (i.1 - j.1) (1 + DN) - 1) (exteriorPower.map (i.1 - j.1) T) :=
      singleBlock_rad_extMap_isNegligible p ha1 hap hDN hT (by omega)
    have hmid_neg : IsNegligible
        (tensorDiff (tensorDiff (extMap j.1 (1 + DX) - 1) (extMap (i.1 - j.1) (1 + DX) - 1))
          (extMap (n - i.1) (1 + DN) - 1))
        (tensorDiff (tensorDiff (extMap j.1 (1 + DX) - 1) (extMap (i.1 - j.1) (1 + DN) - 1))
          (extMap (n - i.1) (1 + DN) - 1))
        (LinearMap.rTensor (⋀[K]^(n - i.1) N)
          (LinearMap.lTensor (⋀[K]^j.1 (Fin a → K)) (exteriorPower.map (i.1 - j.1) T))) :=
      isNegligible_tensor_right p (hDN_ext (n - i.1))
        (isNegligible_tensor_left p (hDX_ext j.1) hT_neg)
    have hright_comm : ∀ x, LinearMap.rTensor (⋀[K]^(n - i.1) N) (coprod kFin) (DP i x) =
        tensorDiff (tensorDiff (extMap j.1 (1 + DX) - 1) (extMap (i.1 - j.1) (1 + DX) - 1))
          (extMap (n - i.1) (1 + DN) - 1)
          (LinearMap.rTensor (⋀[K]^(n - i.1) N) (coprod kFin) x) := fun x ↦ by
      induction x using TensorProduct.inductionOn with
      | tmul u v =>
        have hact : coprod kFin (extMap i.1 (1 + DX) u) =
            TensorProduct.map (extMap j.1 (1 + DX)) (extMap (i.1 - j.1) (1 + DX))
              (coprod kFin u) := by
          have hc := hcoprod_comm kFin u
          simp only [LinearMap.sub_apply, Module.End.one_apply, map_sub, tensorDiff,
            add_sub_cancel] at hc
          exact sub_left_inj.mp hc
        simp only [DP, tensorDiff, LinearMap.sub_apply, Module.End.one_apply, add_sub_cancel,
          LinearMap.rTensor_tmul, TensorProduct.map_tmul, map_sub, hact]
      | add a b ha hb => simp [map_add, ha, hb]
    let leftMap :
        ((⋀[K]^j.1 (Fin a → K)) ⊗[K] (⋀[K]^(i.1 - j.1) N)) ⊗[K] (⋀[K]^(n - i.1) N) →ₗ[K]
          (⋀[K]^j.1 (Fin a → K)) ⊗[K] (⋀[K]^(n - j.1) N) :=
      (LinearMap.lTensor (⋀[K]^j.1 (Fin a → K))
        ((extCast (K := K) (M := N)
            (by omega : i.1 - j.1 + (n - i.1) = n - j.1)).toLinearMap.comp
          (TensorProduct.lift (exteriorPower.wedge K N (i.1 - j.1) (n - i.1))))).comp
        (TensorProduct.assoc K (⋀[K]^j.1 (Fin a → K)) (⋀[K]^(i.1 - j.1) N)
          (⋀[K]^(n - i.1) N)).toLinearMap
    have hleft_comm := offDiag_left_comm (a := j.1)
      (by omega : i.1 - j.1 + (n - i.1) = n - j.1) DX DN
    have hcomp1 : blk = leftMap.comp
        ((LinearMap.rTensor (⋀[K]^(n - i.1) N)
          (LinearMap.lTensor (⋀[K]^j.1 (Fin a → K)) (exteriorPower.map (i.1 - j.1) T))).comp
        (LinearMap.rTensor (⋀[K]^(n - i.1) N) (coprod kFin))) := by
      simp [blk, leftMap, LinearMap.comp_assoc]
    rw [hcomp1]
    exact isNegligible_comp_left
      (isNegligible_comp_right hmid_neg hright_comm) hleft_comm
  · -- `i ≤ j`: block is IDENTICALLY `0` via `offDiag_upper_block_zero`.
    rw [offDiag_upper_block_zero T n i j (by omega)]
    exact isNegligible_zero _ _

/-- Multiplication closure: if `extMap n f - 1` and `extMap n g - 1` are negligible, then
`extMap n (f * g) - 1` is negligible. -/
private lemma mul_extMap_sub_one_isNegligible [FiniteDimensional K M]
    {D : Module.End K M} {f g : Module.End K M} {n : ℕ}
    (hf : IsNegligible (extMap n (1 + D) - 1) (extMap n (1 + D) - 1) (extMap n f - 1))
    (hg : IsNegligible (extMap n (1 + D) - 1) (extMap n (1 + D) - 1) (extMap n g - 1)) :
    IsNegligible (extMap n (1 + D) - 1) (extMap n (1 + D) - 1) (extMap n (f * g) - 1) := by
  have hsplit : extMap n (f * g) - 1 =
      (extMap n f).comp (extMap n g - 1) + (extMap n f - 1) := by
    apply LinearMap.ext; intro x
    have hmul : extMap n (f * g) = (extMap n f).comp (extMap n g) := exteriorPower.map_comp g f
    simp [hmul]
  rw [hsplit]
  have hf_comm : ∀ x, extMap n f ((extMap n (1 + D) - 1) x) =
      (extMap n (1 + D) - 1) (extMap n f x) := fun x ↦ by
    have h := hf.1 x
    simp only [LinearMap.sub_apply, Module.End.one_apply, map_sub] at h ⊢
    have h0 := sub_eq_zero.mpr h
    rw [← sub_eq_zero]
    calc extMap n f (extMap n (1 + D) x) - extMap n f x -
          (extMap n (1 + D) (extMap n f x) - extMap n f x)
        = extMap n f (extMap n (1 + D) x) - extMap n (1 + D) x - (extMap n f x - x) -
          (extMap n (1 + D) (extMap n f x) - extMap n f x - (extMap n (1 + D) x - x)) := by abel
      _ = 0 := h0
  exact isNegligible_add (isNegligible_comp_left hg hf_comm) hf

private abbrev HeadBlock (K : Type*) [Field K] {k : ℕ} (a : Fin (k + 1) → ℕ) :=
  Fin (a 0) → K

private abbrev TailBlocks (K : Type*) [Field K] {k : ℕ} (a : Fin (k + 1) → ℕ) :=
  ∀ j : Fin k, Fin (a j.succ) → K

/-- Helper: right shear `(x, y) ↦ (x + U y, y)` for `U : TailBlocks → HeadBlock` in `IsInRad`
induces a negligible `extMap n · - 1`. -/
private lemma rightShear_extMap_sub_one_isNegligible (p : ℕ) [Fact p.Prime] [CharP K p]
    {k : ℕ} (a : Fin (k + 1) → ℕ) (ha : ∀ i, 1 ≤ a i ∧ a i ≤ p)
    (U_R : TailBlocks K a →ₗ[K] HeadBlock K a)
    (hUR_rad : IsInRad p (LinearMap.piMap fun j : Fin k ↦ shift K (a j.succ))
      (shift K (a 0)) U_R) (n : ℕ) :
    let DX : Module.End K (HeadBlock K a) := shift K (a 0)
    let DY : Module.End K (TailBlocks K a) := LinearMap.piMap fun j : Fin k ↦ shift K (a j.succ)
    let D1XY : Module.End K (HeadBlock K a × TailBlocks K a) := 1 + LinearMap.prodMap DX DY
    let fR : Module.End K (HeadBlock K a × TailBlocks K a) :=
      { toFun := fun xy ↦ (xy.1 + U_R xy.2, xy.2)
        map_add' := fun _ _ ↦ Prod.ext (by simp [map_add]; abel) rfl
        map_smul' := fun _ _ ↦ Prod.ext (by simp [map_smul]) rfl }
    IsNegligible (extMap n D1XY - 1) (extMap n D1XY - 1) (extMap n fR - 1) := by
  intro DX DY D1XY fR
  have hDX_p : DX ^ p = 0 := by
    dsimp [DX]
    rw [show p = a 0 + (p - a 0) by have := (ha 0).2; omega, pow_add, shift_pow_self, zero_mul]
  let mkR (U : TailBlocks K a →ₗ[K] HeadBlock K a) :
      Module.End K (HeadBlock K a × TailBlocks K a) :=
    { toFun := fun xy ↦ (xy.1 + U xy.2, xy.2)
      map_add' := fun _ _ ↦ Prod.ext (by simp [map_add]; abel) rfl
      map_smul' := fun _ _ ↦ Prod.ext (by simp [map_smul]) rfl }
  have hmkR_add : ∀ U₁ U₂, mkR (U₁ + U₂) = mkR U₁ * mkR U₂ := fun U₁ U₂ ↦ by
    apply LinearMap.ext; rintro ⟨x, y⟩
    exact Prod.ext (by simp [mkR]; abel) rfl
  have hmkR_zero : mkR 0 = 1 := by
    apply LinearMap.ext; rintro ⟨x, y⟩; exact Prod.ext (by simp [mkR]) rfl
  have hUR_sum : U_R = ∑ t : Fin k,
      (U_R.comp (LinearMap.single K (fun j : Fin k ↦ Fin (a j.succ) → K) t)).comp
        (LinearMap.proj t) := by
    apply LinearMap.ext; intro y
    have hy : y = ∑ t : Fin k,
        LinearMap.single K (fun j : Fin k ↦ Fin (a j.succ) → K) t (y t) := by
      funext j; rw [Finset.sum_apply, Finset.sum_eq_single j]
      · simp
      · intro t _ ht; simp [Pi.single_eq_of_ne ht.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    conv_lhs => rw [hy, map_sum]
    rw [LinearMap.sum_apply]; rfl
  have hsingle_neg : ∀ t : Fin k,
      IsNegligible (extMap n D1XY - 1) (extMap n D1XY - 1)
        (extMap n (mkR ((U_R.comp (LinearMap.single K _ t)).comp (LinearMap.proj t))) - 1) := by
    intro t
    let Y' := ∀ s : {s : Fin k // s ≠ t}, Fin (a s.1.succ) → K
    let DY' : Module.End K Y' := LinearMap.piMap fun s ↦ shift K (a s.1.succ)
    let eIso : (HeadBlock K a × TailBlocks K a) ≃ₗ[K]
        (Fin (a t.succ) → K) × (HeadBlock K a × Y') :=
      { toFun := fun ⟨x, y⟩ ↦ (y t, (x, fun s ↦ y s.1))
        invFun := fun ⟨yt, ⟨x, y'⟩⟩ ↦
          (x, fun j ↦ if h : j = t then h ▸ yt else y' ⟨j, h⟩)
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        left_inv := fun ⟨x, y⟩ ↦ by
          refine Prod.ext rfl (funext fun j ↦ ?_)
          dsimp only; split_ifs with h
          · subst h; rfl
          · rfl
        right_inv := fun ⟨yt, ⟨x, y'⟩⟩ ↦
          Prod.ext (by simp) (Prod.ext rfl (funext fun s ↦ by simp [s.2])) }
    have heIso_D : ∀ z, eIso (LinearMap.prodMap DX DY z) =
        LinearMap.prodMap (shift K (a t.succ)) (LinearMap.prodMap DX DY') (eIso z) := by
      rintro ⟨x, y⟩; rfl
    have hDY'_p : (LinearMap.prodMap DX DY') ^ p = 0 := by
      have h1 : ∀ m, (LinearMap.prodMap DX DY') ^ m = LinearMap.prodMap (DX ^ m) (DY' ^ m) := by
        intro m; induction m with
        | zero => ext ⟨_, _⟩ <;> rfl
        | succ m ihm =>
          rw [pow_succ', pow_succ', pow_succ', ihm]
          ext ⟨_, _⟩ <;> rfl
      rw [h1, hDX_p]
      have h2 : DY' ^ p = 0 := by
        have hpow : ∀ m (v : Y') (s : {s : Fin k // s ≠ t}),
            (DY' ^ m) v s = (shift K (a s.1.succ) ^ m) (v s) := by
          intro m; induction m with
          | zero => intro v s; rfl
          | succ m ihm =>
            intro v s; rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply,
              ← ihm]; rfl
        apply LinearMap.ext; intro v; funext s
        rw [hpow, show p = a s.1.succ + (p - a s.1.succ) by have := (ha s.1.succ).2; omega,
          pow_add, shift_pow_self, zero_mul]
        rfl
      rw [h2]; ext ⟨_, _⟩ <;> rfl
    let Tt : (Fin (a t.succ) → K) →ₗ[K] (HeadBlock K a × Y') :=
      (LinearMap.inl K (HeadBlock K a) Y').comp
        (U_R.comp (LinearMap.single K (fun j : Fin k ↦ Fin (a j.succ) → K) t))
    have hTt_rad : IsInRad p (shift K (a t.succ)) (LinearMap.prodMap DX DY') Tt :=
      isInRad_comp_left (fun _ ↦ Prod.ext rfl (by simp))
        (isInRad_comp_right (fun z ↦ by
          funext j; by_cases hj : j = t
          · subst hj; simp [LinearMap.piMap]
          · simp [LinearMap.piMap, Pi.single_eq_of_ne hj]) hUR_rad)
    let φt : Module.End K ((Fin (a t.succ) → K) × (HeadBlock K a × Y')) :=
      { toFun := fun xy ↦ (xy.1, xy.2 + Tt xy.1)
        map_add' := fun _ _ ↦ Prod.ext rfl (by simp [map_add]; abel)
        map_smul' := fun _ _ ↦ Prod.ext rfl (by simp [map_smul]) }
    have hneg_iso : IsNegligible
        (extMap n (1 + LinearMap.prodMap (shift K (a t.succ)) (LinearMap.prodMap DX DY')) - 1)
        (extMap n (1 + LinearMap.prodMap (shift K (a t.succ)) (LinearMap.prodMap DX DY')) - 1)
        (extMap n φt - 1) :=
      offDiag_extMap_sub_one_isNegligible p (ha t.succ).1 (ha t.succ).2 hDY'_p hTt_rad n
    have hconj_eq : extMap n (mkR ((U_R.comp
          (LinearMap.single K (fun j : Fin k ↦ Fin (a j.succ) → K) t)).comp
        (LinearMap.proj t))) - 1 =
        (extMapLinearEquiv n eIso).symm.conj (extMap n φt - 1) := by
      apply LinearMap.ext; intro w
      apply (extMapLinearEquiv n eIso).injective
      simp only [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
        LinearEquiv.apply_symm_apply]
      exact extMapLinearEquiv_conj_sub_one eIso (fun ⟨x, y⟩ ↦
        Prod.ext rfl (Prod.ext (by simp [eIso, mkR, φt, Tt]) (by simp [eIso, mkR, φt, Tt]))) n w
    rw [hconj_eq]
    refine isNegligible_conj (extMapLinearEquiv n eIso).symm (fun w ↦ ?_) hneg_iso
    apply (extMapLinearEquiv n eIso).injective
    rw [LinearEquiv.apply_symm_apply,
      extMapLinearEquiv_conj_sub_one (f := D1XY)
        (g := 1 + LinearMap.prodMap (shift K (a t.succ)) (LinearMap.prodMap DX DY')) eIso
        (fun z ↦ by
          simp only [LinearMap.add_apply, Module.End.one_apply, map_add, heIso_D, D1XY]) n,
      LinearEquiv.apply_symm_apply]
  have hfold : ∀ s : Finset (Fin k),
      IsNegligible (extMap n D1XY - 1) (extMap n D1XY - 1)
        (extMap n (mkR (∑ t ∈ s, (U_R.comp (LinearMap.single K _ t)).comp
          (LinearMap.proj t))) - 1) := by
    intro s; classical
    induction s using Finset.induction_on with
    | empty =>
      have h1 : extMap n (1 : Module.End K (HeadBlock K a × TailBlocks K a)) = 1 := by
        rw [extMap, Module.End.one_eq_id, exteriorPower.map_id]; rfl
      rw [Finset.sum_empty, hmkR_zero, h1, sub_self]
      exact isNegligible_zero _ _
    | insert t s ht ihs =>
      rw [Finset.sum_insert ht, hmkR_add]
      exact mul_extMap_sub_one_isNegligible (hsingle_neg t) ihs
  have hfin := hfold Finset.univ
  rw [← hUR_sum] at hfin
  exact hfin

/-- Block LDU induction on the number of Jordan blocks `k`: for `M = ∀ i : Fin k, Fin (a i) → K`
(`1 ≤ a i ≤ p`), any `ρ ∈ IsInRad`, and any `n : ℕ`, `extMap n (1 + ρ) - 1` is negligible. -/
private lemma piMap_rad_extMap_sub_one_isNegligible (p : ℕ) [Fact p.Prime] [CharP K p] :
    ∀ (k : ℕ) (a : Fin k → ℕ), (∀ i, 1 ≤ a i ∧ a i ≤ p) →
      ∀ (ρ : Module.End K (∀ i : Fin k, Fin (a i) → K)),
        IsInRad p (LinearMap.piMap fun i ↦ shift K (a i))
          (LinearMap.piMap fun i ↦ shift K (a i)) ρ →
        ∀ n : ℕ,
          IsNegligible
            (extMap n (1 + LinearMap.piMap fun i ↦ shift K (a i)) - 1)
            (extMap n (1 + LinearMap.piMap fun i ↦ shift K (a i)) - 1)
            (extMap n (1 + ρ) - 1) := by
  intro k
  induction k with
  | zero =>
    intro a _ ρ _ n
    have _ : Subsingleton (∀ i : Fin 0, Fin (a i) → K) := inferInstance
    have h0 : 1 + ρ = (1 : Module.End K (∀ i : Fin 0, Fin (a i) → K)) := by
      apply LinearMap.ext; intro x; exact Subsingleton.elim _ _
    have h1 : extMap n (1 : Module.End K (∀ i : Fin 0, Fin (a i) → K)) = 1 := by
      rw [extMap, Module.End.one_eq_id, exteriorPower.map_id]; rfl
    rw [h0, h1, sub_self]
    exact isNegligible_zero _ _
  | succ k ih =>
    intro a ha ρ hρ n
    let DX : Module.End K (HeadBlock K a) := shift K (a 0)
    let DY : Module.End K (TailBlocks K a) := LinearMap.piMap fun j : Fin k ↦ shift K (a j.succ)
    let D := LinearMap.piMap fun i : Fin (k + 1) ↦ shift K (a i)
    have hDX_p : DX ^ p = 0 := by
      dsimp [DX]
      rw [show p = a 0 + (p - a 0) by have := (ha 0).2; omega, pow_add, shift_pow_self, zero_mul]
    have hDY_p : DY ^ p = 0 := by
      have hpow : ∀ t (v : TailBlocks K a) (j : Fin k),
          (DY ^ t) v j = (shift K (a j.succ) ^ t) (v j) := by
        intro t; induction t with
        | zero => intro v j; rfl
        | succ t iht => intro v j; rw [pow_succ', pow_succ', Module.End.mul_apply,
            Module.End.mul_apply, ← iht]; rfl
      apply LinearMap.ext; intro v; funext j
      rw [hpow, show p = a j.succ + (p - a j.succ) by have := (ha j.succ).2; omega,
        pow_add, shift_pow_self, zero_mul]
      rfl
    -- Split equivalence `eSplit : (∀ i : Fin (k + 1), Fin (a i) → K) ≃ₗ[K] Head × Tail`.
    let eSplit : (∀ i : Fin (k + 1), Fin (a i) → K) ≃ₗ[K] (HeadBlock K a × TailBlocks K a) :=
      { toFun := fun v ↦ (v 0, fun j ↦ v j.succ)
        invFun := fun xy ↦ Fin.cons xy.1 xy.2
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        left_inv := fun v ↦ by funext i; refine Fin.cases rfl (fun _ ↦ rfl) i
        right_inv := fun ⟨_, _⟩ ↦ rfl }
    have heSplit_D : ∀ v, eSplit (D v) = LinearMap.prodMap DX DY (eSplit v) := fun v ↦ rfl
    have heSplit_D_symm : ∀ z, eSplit.symm (LinearMap.prodMap DX DY z) = D (eSplit.symm z) :=
      fun z ↦ eSplit.injective (by rw [eSplit.apply_symm_apply, heSplit_D, eSplit.apply_symm_apply])
    let ρ' : Module.End K (HeadBlock K a × TailBlocks K a) := eSplit.conj ρ
    have hρ'_rad : IsInRad p (LinearMap.prodMap DX DY) (LinearMap.prodMap DX DY) ρ' :=
      isInRad_comp_right heSplit_D_symm (isInRad_comp_left heSplit_D hρ)
    -- Extract the 4 blocks `r₀₀`, `B`, `C`, `r₁₁`.
    let r₀₀ : Module.End K (HeadBlock K a) :=
      (LinearMap.fst K (HeadBlock K a) (TailBlocks K a)).comp
        (ρ'.comp (LinearMap.inl K (HeadBlock K a) (TailBlocks K a)))
    let B : TailBlocks K a →ₗ[K] HeadBlock K a :=
      (LinearMap.fst K (HeadBlock K a) (TailBlocks K a)).comp
        (ρ'.comp (LinearMap.inr K (HeadBlock K a) (TailBlocks K a)))
    let C : HeadBlock K a →ₗ[K] TailBlocks K a :=
      (LinearMap.snd K (HeadBlock K a) (TailBlocks K a)).comp
        (ρ'.comp (LinearMap.inl K (HeadBlock K a) (TailBlocks K a)))
    let r₁₁ : Module.End K (TailBlocks K a) :=
      (LinearMap.snd K (HeadBlock K a) (TailBlocks K a)).comp
        (ρ'.comp (LinearMap.inr K (HeadBlock K a) (TailBlocks K a)))
    have hr₀₀ : IsInRad p DX DX r₀₀ :=
      isInRad_comp_left (fun _ ↦ rfl) (isInRad_comp_right (fun _ ↦ by ext <;> simp) hρ'_rad)
    have hB : IsInRad p DY DX B :=
      isInRad_comp_left (fun _ ↦ rfl) (isInRad_comp_right (fun _ ↦ by ext <;> simp) hρ'_rad)
    have hC : IsInRad p DX DY C :=
      isInRad_comp_left (fun _ ↦ rfl) (isInRad_comp_right (fun _ ↦ by ext <;> simp) hρ'_rad)
    have hr₁₁ : IsInRad p DY DY r₁₁ :=
      isInRad_comp_left (fun _ ↦ rfl) (isInRad_comp_right (fun _ ↦ by ext <;> simp) hρ'_rad)
    -- `A = 1 + r₀₀` is invertible via geometric series since `r₀₀ ^ (a 0) = 0`.
    have hr₀₀_nilp : r₀₀ ^ (a 0) = 0 := (rad_jordanBlock_strictUpper p (ha 0).1 (ha 0).2 hr₀₀).2
    let A : Module.End K (HeadBlock K a) := 1 + r₀₀
    let Ainv : Module.End K (HeadBlock K a) := ∑ t ∈ Finset.range (a 0), (-r₀₀) ^ t
    have hA_inv_left : Ainv * A = 1 := by
      have hgeom := geom_sum_mul (-r₀₀) (a 0)
      have hneg_pow : (-r₀₀) ^ (a 0) = 0 := by rw [neg_pow, hr₀₀_nilp, mul_zero]
      rw [hneg_pow, zero_sub] at hgeom
      have h1 : Ainv * (-r₀₀ - 1) = -1 := hgeom
      have h2 : Ainv * (1 + r₀₀) = -(Ainv * (-r₀₀ - 1)) := by
        rw [← mul_neg]; congr 1; abel
      rw [h2, h1, neg_neg]
    have hA_inv_right : A * Ainv = 1 := by
      have hgeom := mul_geom_sum (-r₀₀) (a 0)
      have hneg_pow : (-r₀₀) ^ (a 0) = 0 := by rw [neg_pow, hr₀₀_nilp, mul_zero]
      rw [hneg_pow, zero_sub] at hgeom
      have h2 : (1 + r₀₀) * Ainv = -((-r₀₀ - 1) * Ainv) := by
        rw [← neg_mul]; congr 1; abel
      rw [h2, hgeom, neg_neg]
    have hAinv_comm : ∀ x, Ainv (DX x) = DX (Ainv x) := fun x ↦ by
      have hpow_comm : ∀ t (v : HeadBlock K a),
          ((-r₀₀) ^ t) (DX v) = DX (((-r₀₀) ^ t) v) := fun t ↦ by
        induction t with
        | zero => intro v; rfl
        | succ t iht =>
          intro v
          rw [pow_succ', Module.End.mul_apply, Module.End.mul_apply, iht]
          rcases hr₀₀ with ⟨hc, _⟩
          simp [hc]
      simp only [Ainv, LinearMap.sum_apply, map_sum]
      exact Finset.sum_congr rfl fun t _ ↦ hpow_comm t x
    -- Define the 4 LDU factors on `HeadBlock K a × TailBlocks K a`.
    let T_L : HeadBlock K a →ₗ[K] TailBlocks K a := C.comp Ainv
    let U_R : TailBlocks K a →ₗ[K] HeadBlock K a := Ainv.comp B
    let S_rad : Module.End K (TailBlocks K a) := r₁₁ - C.comp U_R
    have hTL_rad : IsInRad p DX DY T_L := isInRad_comp_right hAinv_comm hC
    have hUR_rad : IsInRad p DY DX U_R := isInRad_comp_left hAinv_comm hB
    have hS_rad : IsInRad p DY DY S_rad :=
      isInRad_sub hr₁₁ (isInRad_comp_left hC.1 hUR_rad)
    let fL : Module.End K (HeadBlock K a × TailBlocks K a) :=
      { toFun := fun xy ↦ (xy.1, xy.2 + T_L xy.1)
        map_add' := fun _ _ ↦ Prod.ext rfl (by simp [map_add]; abel)
        map_smul' := fun _ _ ↦ Prod.ext rfl (by simp [map_smul]) }
    let fM : Module.End K (HeadBlock K a × TailBlocks K a) := LinearMap.prodMap A 1
    let fS : Module.End K (HeadBlock K a × TailBlocks K a) := LinearMap.prodMap 1 (1 + S_rad)
    let fR : Module.End K (HeadBlock K a × TailBlocks K a) :=
      { toFun := fun xy ↦ (xy.1 + U_R xy.2, xy.2)
        map_add' := fun _ _ ↦ Prod.ext (by simp [map_add]; abel) rfl
        map_smul' := fun _ _ ↦ Prod.ext (by simp [map_smul]) rfl }
    have hLDU : (1 + ρ') = fL * (fM * (fS * fR)) := by
      apply LinearMap.ext; rintro ⟨x, y⟩
      have hρxy : ρ' (x, y) = (r₀₀ x + B y, C x + r₁₁ y) := by
        have hdecomp : (x, y) = LinearMap.inl K (HeadBlock K a) (TailBlocks K a) x +
            LinearMap.inr K (HeadBlock K a) (TailBlocks K a) y :=
          Prod.ext (by simp) (by simp)
        conv_lhs => rw [hdecomp, map_add]
        exact Prod.ext rfl rfl
      have hA_Ainv : ∀ u : HeadBlock K a, A (Ainv u) = u := fun u ↦ by
        rw [← Module.End.mul_apply, hA_inv_right, Module.End.one_apply]
      have hAinv_A : ∀ u : HeadBlock K a, Ainv (A u) = u := fun u ↦ by
        rw [← Module.End.mul_apply, hA_inv_left, Module.End.one_apply]
      refine Prod.ext ?_ ?_
      · simp only [LinearMap.add_apply, Module.End.one_apply, hρxy, Prod.fst_add,
          Module.End.mul_apply, fL, fM, fS, fR, LinearMap.prodMap_apply, LinearMap.coe_mk,
          AddHom.coe_mk, map_add, U_R, LinearMap.comp_apply, hA_Ainv, A]
        abel
      · simp only [LinearMap.add_apply, Module.End.one_apply, hρxy, Prod.snd_add,
          Module.End.mul_apply, fL, fM, fS, fR, LinearMap.prodMap_apply, LinearMap.coe_mk,
          AddHom.coe_mk, map_add, T_L, U_R, S_rad, LinearMap.sub_apply, LinearMap.comp_apply,
          hA_Ainv, hAinv_A]
        abel
    -- Verify each of the 4 factors has negligible `extMap n · - 1`.
    let D1XY : Module.End K (HeadBlock K a × TailBlocks K a) := 1 + LinearMap.prodMap DX DY
    have hNeg_L : IsNegligible (extMap n D1XY - 1) (extMap n D1XY - 1) (extMap n fL - 1) :=
      offDiag_extMap_sub_one_isNegligible p (ha 0).1 (ha 0).2 hDY_p hTL_rad n
    have hNeg_M : IsNegligible (extMap n D1XY - 1) (extMap n D1XY - 1) (extMap n fM - 1) :=
      prodMap_extMap_sub_one_isNegligible p hDX_p hDY_p
        (fun i ↦ singleBlock_rad_extMap_sub_one_isNegligible p (ha 0).1 (ha 0).2 hr₀₀ i)
        (fun j ↦ by
          have h1 : extMap j (1 : Module.End K (TailBlocks K a)) = 1 := by
            rw [extMap, Module.End.one_eq_id, exteriorPower.map_id]; rfl
          rw [h1, sub_self]; exact isNegligible_zero _ _) n
    have hNeg_S : IsNegligible (extMap n D1XY - 1) (extMap n D1XY - 1) (extMap n fS - 1) :=
      prodMap_extMap_sub_one_isNegligible p hDX_p hDY_p
        (fun i ↦ by
          have h1 : extMap i (1 : Module.End K (HeadBlock K a)) = 1 := by
            rw [extMap, Module.End.one_eq_id, exteriorPower.map_id]; rfl
          rw [h1, sub_self]; exact isNegligible_zero _ _)
        (fun j ↦ ih (fun t ↦ a t.succ) (fun t ↦ ha t.succ) S_rad hS_rad j) n
    -- For `fR`, invoke the right-shear helper!
    have hNeg_R : IsNegligible (extMap n D1XY - 1) (extMap n D1XY - 1) (extMap n fR - 1) :=
      rightShear_extMap_sub_one_isNegligible p a ha U_R hUR_rad n
    have hNeg_prod : IsNegligible (extMap n D1XY - 1) (extMap n D1XY - 1)
        (extMap n (1 + ρ') - 1) := by
      rw [hLDU]
      exact mul_extMap_sub_one_isNegligible hNeg_L
        (mul_extMap_sub_one_isNegligible hNeg_M (mul_extMap_sub_one_isNegligible hNeg_S hNeg_R))
    -- Transport back from `HeadBlock K a × TailBlocks K a` via `eSplit`.
    have hconj_eq : extMap n (1 + ρ) - 1 =
        (extMapLinearEquiv n eSplit).symm.conj (extMap n (1 + ρ') - 1) := by
      apply LinearMap.ext; intro w
      apply (extMapLinearEquiv n eSplit).injective
      simp only [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
        LinearEquiv.apply_symm_apply]
      exact extMapLinearEquiv_conj_sub_one eSplit (fun v ↦ by
        simp only [LinearMap.add_apply, Module.End.one_apply, map_add, ρ', LinearEquiv.conj_apply,
          LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]) n w
    rw [hconj_eq]
    refine isNegligible_conj (extMapLinearEquiv n eSplit).symm (fun w ↦ ?_) hNeg_prod
    apply (extMapLinearEquiv n eSplit).injective
    rw [LinearEquiv.apply_symm_apply,
      extMapLinearEquiv_conj_sub_one (f := 1 + D) (g := D1XY) eSplit (fun v ↦ by
        simp only [LinearMap.add_apply, Module.End.one_apply, map_add, heSplit_D, D1XY]) n,
      LinearEquiv.apply_symm_apply]

/-- **Theorem A (Radical Lemma)** (`results/half-spin-oddp-kgen-phi-extend.md` §3, `25a6757`,
fact-checked in `results/half-spin-oddp-kgen-phi-factcheck-extend.md` §1 row 3, `25a6757`):
over ANY field `K` of prime characteristic `p`, for any finite-dimensional `K`-vector space `M`,
`D : End K M` with `D^p = 0`, `ρ ∈ rad_P(M)` (`IsInRad p D D ρ`), and `n : ℕ`:
1. `extMap n (1 + ρ) - 1` is negligible (`IsNegligible`), and
2. `extMap n (1 + ρ)` acts as the **identity** on every non-free `P`-layer `F_c(Λ^n M)`
   (`1 ≤ c ≤ p - 1`). -/
theorem kgen_phi_theoremA (p : ℕ) [Fact p.Prime] [CharP K p] [FiniteDimensional K M]
    {D ρ : Module.End K M} (hD : D ^ p = 0) (hρ : IsInRad p D D ρ) (n : ℕ) :
    let Dn := extMap n (1 + D) - 1
    IsNegligible Dn Dn (extMap n (1 + ρ) - 1) ∧
    ∀ (hcomm : Commute Dn (extMap n (1 + ρ))) (c : ℕ), 1 ≤ c → c ≤ p - 1 →
      bottomLayerMap Dn (extMap n (1 + ρ)) hcomm c = 1 := by
  have hM_unip : IsUnipotent (1 + D) := ⟨p, by simpa using hD⟩
  obtain ⟨k, a, eJ, ha_pos, heJ, ha_card⟩ := exists_piMap_jordanBlock hM_unip
  have hD' : ((1 + D) - 1) ^ p = 0 := by simpa using hD
  have ha_le : ∀ i, a i ≤ p := fun i ↦ by
    by_contra hgt
    have h0 := blockCount_eq_zero_of_sub_one_pow_eq_zero hD' (by omega : p < a i)
    rw [ha_card (a i) (ha_pos i)] at h0
    have hpos : 0 < (Finset.univ.filter fun j : Fin k ↦ a j = a i).card :=
      Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩⟩
    omega
  let DJ : Module.End K (∀ i : Fin k, Fin (a i) → K) := LinearMap.piMap fun i ↦ shift K (a i)
  have heJ_D : ∀ v, eJ (D v) = DJ (eJ v) := fun v ↦ by
    have h := heJ v
    have h1 : (LinearMap.piMap fun i ↦ jordanBlock K (a i)) = 1 + DJ := by
      apply LinearMap.ext; intro w; funext i; simp [DJ, jordanBlock]
    rw [h1] at h
    simp only [LinearMap.add_apply, Module.End.one_apply, map_add] at h
    exact add_left_cancel h
  have heJ_D_symm : ∀ w, eJ.symm (DJ w) = D (eJ.symm w) := fun w ↦
    eJ.injective (by rw [eJ.apply_symm_apply, heJ_D, eJ.apply_symm_apply])
  let ρJ : Module.End K (∀ i : Fin k, Fin (a i) → K) := eJ.conj ρ
  have hρJ : IsInRad p DJ DJ ρJ :=
    isInRad_comp_right heJ_D_symm (isInRad_comp_left heJ_D hρ)
  have hnegJ := piMap_rad_extMap_sub_one_isNegligible p k a (fun i ↦ ⟨ha_pos i, ha_le i⟩) ρJ hρJ n
  have hneg : IsNegligible (extMap n (1 + D) - 1) (extMap n (1 + D) - 1)
      (extMap n (1 + ρ) - 1) := by
    have hconj_eq : extMap n (1 + ρ) - 1 =
        (extMapLinearEquiv n eJ).symm.conj (extMap n (1 + ρJ) - 1) := by
      apply LinearMap.ext; intro w
      apply (extMapLinearEquiv n eJ).injective
      simp only [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
        LinearEquiv.apply_symm_apply]
      exact extMapLinearEquiv_conj_sub_one eJ (fun v ↦ by simp [ρJ, LinearEquiv.conj_apply]) n w
    rw [hconj_eq]
    refine isNegligible_conj (extMapLinearEquiv n eJ).symm (fun w ↦ ?_) hnegJ
    apply (extMapLinearEquiv n eJ).injective
    rw [LinearEquiv.apply_symm_apply,
      extMapLinearEquiv_conj_sub_one eJ (g := 1 + DJ) (fun v ↦ by simp [heJ_D]) n,
      LinearEquiv.apply_symm_apply]
  refine ⟨hneg, fun hcomm c hc1 hcp ↦ ?_⟩
  have hDn_p : (extMap n (1 + D) - 1) ^ p = 0 := extMap_one_add_sub_one_pow_prime p hD n
  have hzero := (isNegligible_iff_bottomLayerHom_zero p hDn_p hDn_p hneg.1).mp hneg c hc1 hcp
  apply LinearMap.ext; intro z
  rcases Submodule.Quotient.mk_surjective _ z with ⟨⟨v, hv⟩, rfl⟩
  have hz := LinearMap.congr_fun hzero (Submodule.Quotient.mk ⟨v, hv⟩)
  simp only [bottomLayerHom_mkQ, LinearMap.zero_apply, LinearMap.sub_apply, Module.End.one_apply,
    Submodule.Quotient.mk_eq_zero] at hz
  rw [bottomLayerMap_mkQ, Module.End.one_apply, ← sub_eq_zero, ← Submodule.Quotient.mk_sub,
    Submodule.Quotient.mk_eq_zero]
  exact hz

/-- Helper: `Commute (extMap n (1 + D) - 1) (extMap n x)` from `Commute D x`. -/
lemma commute_extMap_diff {D x : Module.End K M} (hDx : Commute D x) (n : ℕ) :
    Commute (extMap n (1 + D) - 1) (extMap n x) := by
  have h1 : Commute (1 + D) x := Commute.add_left (Commute.one_left x) hDx
  have h2 : Commute (extMap n (1 + D)) (extMap n x) := by
    rw [Commute, SemiconjBy, extMap, extMap, Module.End.mul_eq_comp, Module.End.mul_eq_comp,
      ← exteriorPower.map_comp, ← exteriorPower.map_comp]
    exact congrArg (exteriorPower.map n) h1.eq
  exact Commute.sub_left h2 (Commute.one_left _)

/-- Abstract form of Corollary B (Layer Splitting) over an arbitrary target space `M'`, avoiding
defeq unfolding of `PSplitSpace` inside exterior powers. -/
private theorem kgen_phi_corollaryB_aux {M' : Type*} [AddCommGroup M'] [Module K M']
    [FiniteDimensional K M'] (p : ℕ) [Fact p.Prime] [CharP K p] [FiniteDimensional K M]
    {D x : Module.End K M} {D0 x0 : Module.End K M'}
    (hD0 : D0 ^ p = 0) (hDx : Commute D x) (hDx0 : Commute D0 x0)
    (φ : M ≃ₗ[K] M') (hφ : ∀ v, φ (D v) = D0 (φ v))
    (hx0 : IsUnit x0) (hdiff_rad : IsInRad p D0 D0 (φ.conj x - x0))
    (n : ℕ) {c' : ℕ} (hc1 : 1 ≤ c') (hcp : c' ≤ p - 1) :
    ∃ e : BottomLayer (extMap n (1 + D) - 1) c' ≃ₗ[K] BottomLayer (extMap n (1 + D0) - 1) c',
      ∀ v, e (bottomLayerMap (extMap n (1 + D) - 1) (extMap n x) (commute_extMap_diff hDx n) c' v) =
        bottomLayerMap (extMap n (1 + D0) - 1) (extMap n x0)
          (commute_extMap_diff hDx0 n) c' (e v) := by
  let x' := φ.conj x
  have hφ_symm : ∀ w, φ.symm (D0 w) = D (φ.symm w) := fun w ↦
    φ.injective (by rw [φ.apply_symm_apply, hφ, φ.apply_symm_apply])
  have hDx' : Commute D0 x' := by
    apply LinearMap.ext; intro w
    have h := LinearMap.congr_fun hDx.eq (φ.symm w)
    simp only [Module.End.mul_apply, x', LinearEquiv.conj_apply, LinearMap.comp_apply,
      LinearEquiv.coe_coe] at h ⊢
    rw [hφ_symm, ← h, hφ]
  rcases hx0 with ⟨ux0, hux0⟩
  let x0Inv : Module.End K M' := (ux0⁻¹ : (Module.End K M')ˣ)
  have hx0_inv_l : x0Inv * x0 = 1 := by simp [x0Inv, ← hux0]
  have hx0_inv_r : x0 * x0Inv = 1 := by simp [x0Inv, ← hux0]
  have hDx0Inv : Commute D0 x0Inv := by
    have h := congrArg (fun f ↦ x0Inv * f * x0Inv) hDx0.eq
    simp only [mul_assoc] at h
    rw [hx0_inv_r, mul_one, ← mul_assoc, hx0_inv_l, one_mul] at h
    exact h.symm
  let ρ : Module.End K M' := x0Inv * x' - 1
  have hρ_eq : ρ = x0Inv.comp (x' - x0) := by
    change x0Inv * x' - 1 = x0Inv * (x' - x0)
    rw [mul_sub, hx0_inv_l]
  have hρ_rad : IsInRad p D0 D0 ρ := by
    rw [hρ_eq]
    exact isInRad_comp_left (fun w ↦ (LinearMap.congr_fun hDx0Inv.eq w).symm) hdiff_rad
  have hx'_eq : x' = x0 * (1 + ρ) := by
    dsimp [ρ]; rw [add_sub_cancel, ← mul_assoc, hx0_inv_r, one_mul]
  have hDρ : Commute D0 (1 + ρ) := Commute.add_right (Commute.one_right D0) (by
    rw [Commute, SemiconjBy]; apply LinearMap.ext; intro w; exact (hρ_rad.1 w).symm)
  have hThmA := (kgen_phi_theoremA p hD0 hρ_rad n).2 (commute_extMap_diff hDρ n) c' hc1 hcp
  have hlayer_eq :
      bottomLayerMap (extMap n (1 + D0) - 1) (extMap n x') (commute_extMap_diff hDx' n) c' =
      bottomLayerMap (extMap n (1 + D0) - 1) (extMap n x0) (commute_extMap_diff hDx0 n) c' := by
    have hmul : extMap n x' = (extMap n x0).comp (extMap n (1 + ρ)) := by
      rw [hx'_eq, extMap, extMap, extMap, Module.End.mul_eq_comp, exteriorPower.map_comp]
    apply LinearMap.ext; intro z
    rcases Submodule.Quotient.mk_surjective _ z with ⟨⟨u, hu⟩, rfl⟩
    have hstep := LinearMap.congr_fun hThmA (Submodule.Quotient.mk ⟨u, hu⟩)
    rw [bottomLayerMap_mkQ, Module.End.one_apply] at hstep
    have h2 := congrArg (bottomLayerMap (extMap n (1 + D0) - 1) (extMap n x0)
      (commute_extMap_diff hDx0 n) c') hstep
    rw [bottomLayerMap_mkQ, bottomLayerMap_mkQ] at h2
    rw [bottomLayerMap_mkQ, bottomLayerMap_mkQ, ← h2]
    congr 1; apply Subtype.ext
    exact LinearMap.congr_fun hmul u
  let eExt := extMapLinearEquiv n φ
  have heExt_D : ∀ w, eExt ((extMap n (1 + D) - 1) w) = (extMap n (1 + D0) - 1) (eExt w) :=
    extMapLinearEquiv_conj_sub_one φ (fun v ↦ by simp [hφ]) n
  have heExt_x : ∀ w, eExt (extMap n x w) = extMap n x' (eExt w) := by
    intro w
    have hlin : (exteriorPower.map n φ.toLinearMap).comp (exteriorPower.map n x) =
        (exteriorPower.map n x').comp (exteriorPower.map n φ.toLinearMap) := by
      rw [← exteriorPower.map_comp, ← exteriorPower.map_comp]
      congr 1; apply LinearMap.ext; intro v; simp [x', LinearEquiv.conj_apply]
    exact LinearMap.congr_fun hlin w
  refine ⟨bottomLayerEquiv _ _ eExt heExt_D c', fun v ↦ ?_⟩
  rw [bottomLayerEquiv_map (commute_extMap_diff hDx n) (commute_extMap_diff hDx' n) eExt
    heExt_D heExt_x c' v, hlayer_eq]

/-- **Corollary B (Layer Splitting)** (`results/half-spin-oddp-kgen-phi-extend.md` §3, `25a6757`,
fact-checked in `results/half-spin-oddp-kgen-phi-factcheck-extend.md` §1 row 4, `25a6757`):
over any field `K` of prime characteristic `p`, for any commuting `(D, x)` on `M` with `D^p = 0`
and invertible `x` (`IsUnit x`, in particular any unipotent `x`), every non-free `P`-layer
`F_{c'}(Λ^n M)` (`1 ≤ c' ≤ p - 1`) is isomorphic as a `K[x]`-module to
`F_{c'}(Λ^n(M^split))`, where `M^split = PSplitSpace p D` carries
`(pSplitDiff p D, pSplitOp p D x hDx)`. -/
theorem kgen_phi_corollaryB (p : ℕ) [Fact p.Prime] [CharP K p] [FiniteDimensional K M]
    {D x : Module.End K M} (hD : D ^ p = 0) (hDx : Commute D x) (hx : IsUnit x) (n : ℕ)
    {c' : ℕ} (hc1 : 1 ≤ c') (hcp : c' ≤ p - 1) :
    ∃ e : BottomLayer (extMap n (1 + D) - 1) c' ≃ₗ[K]
        BottomLayer (extMap n (1 + pSplitDiff p D) - 1) c',
      ∀ v, e (bottomLayerMap (extMap n (1 + D) - 1) (extMap n x) (commute_extMap_diff hDx n) c' v) =
        bottomLayerMap (extMap n (1 + pSplitDiff p D) - 1)
          (extMap n (pSplitOp p D x hDx))
          (commute_extMap_diff (commute_pSplitDiff_pSplitOp p D x hDx) n) c' (e v) := by
  refine (exists_pSplit_equiv p hD).elim fun φ h ↦ h.elim fun hφ hsplit ↦ ?_
  rcases hx with ⟨ux, hux⟩
  let xInv : Module.End K M := (ux⁻¹ : (Module.End K M)ˣ)
  have hx_inv_l : xInv * x = 1 := by simp [xInv, ← hux]
  have hx_inv_r : x * xInv = 1 := by simp [xInv, ← hux]
  have hDxInv : Commute D xInv := by
    have h := congrArg (fun f ↦ xInv * f * xInv) hDx.eq
    simp only [mul_assoc] at h
    rw [hx_inv_r, mul_one, ← mul_assoc, hx_inv_l, one_mul] at h
    exact h.symm
  let x0 := pSplitOp p D x hDx
  let x0Inv := pSplitOp p D xInv hDxInv
  have hx0_inv_l : x0Inv * x0 = 1 := by
    apply LinearMap.ext; intro v; funext c
    change LinearMap.rTensor (Fin (c.1 + 1) → K) (bottomLayerMap D xInv hDxInv (c.1 + 1))
        (LinearMap.rTensor (Fin (c.1 + 1) → K) (bottomLayerMap D x hDx (c.1 + 1)) (v c)) = v c
    have hcomp : (bottomLayerMap D xInv hDxInv (c.1 + 1)).comp (bottomLayerMap D x hDx (c.1 + 1)) =
        1 := by
      apply LinearMap.ext; intro z
      rcases Submodule.Quotient.mk_surjective _ z with ⟨⟨u, hu⟩, rfl⟩
      simp only [LinearMap.comp_apply, bottomLayerMap_mkQ, Module.End.one_apply]
      congr 1; apply Subtype.ext
      exact LinearMap.congr_fun hx_inv_l u
    induction v c using TensorProduct.inductionOn with
    | tmul u w =>
      have := LinearMap.congr_fun hcomp u
      simpa using congrArg (· ⊗ₜ[K] w) this
    | add a b ha hb => simp [map_add, ha, hb]
  have hx0_inv_r : x0 * x0Inv = 1 := by
    apply LinearMap.ext; intro v; funext c
    change LinearMap.rTensor (Fin (c.1 + 1) → K) (bottomLayerMap D x hDx (c.1 + 1))
        (LinearMap.rTensor (Fin (c.1 + 1) → K) (bottomLayerMap D xInv hDxInv (c.1 + 1)) (v c)) = v c
    have hcomp : (bottomLayerMap D x hDx (c.1 + 1)).comp (bottomLayerMap D xInv hDxInv (c.1 + 1)) =
        1 := by
      apply LinearMap.ext; intro z
      rcases Submodule.Quotient.mk_surjective _ z with ⟨⟨u, hu⟩, rfl⟩
      simp only [LinearMap.comp_apply, bottomLayerMap_mkQ, Module.End.one_apply]
      congr 1; apply Subtype.ext
      exact LinearMap.congr_fun hx_inv_r u
    induction v c using TensorProduct.inductionOn with
    | tmul u w =>
      have := LinearMap.congr_fun hcomp u
      simpa using congrArg (· ⊗ₜ[K] w) this
    | add a b ha hb => simp [map_add, ha, hb]
  have hx0_unit : IsUnit x0 := ⟨⟨x0, x0Inv, hx0_inv_r, hx0_inv_l⟩, rfl⟩
  have hφ_symm : ∀ w, φ.symm (pSplitDiff p D w) = D (φ.symm w) := fun w ↦
    φ.injective (by rw [φ.apply_symm_apply, hφ, φ.apply_symm_apply])
  have hdiff_rad : IsInRad p (pSplitDiff p D) (pSplitDiff p D) (φ.conj x - x0) :=
    ⟨fun w ↦ by
        have h1 : (φ.conj x) (pSplitDiff p D w) = pSplitDiff p D ((φ.conj x) w) := by
          have h := (LinearMap.congr_fun hDx.eq (φ.symm w)).symm
          simp only [Module.End.mul_apply] at h
          simp [LinearEquiv.conj_apply, hφ_symm, h, hφ]
        have h2 := (LinearMap.congr_fun (commute_pSplitDiff_pSplitOp p D x hDx).eq w).symm
        simp only [Module.End.mul_apply] at h2
        simp [h1, h2, x0],
      fun c hc1 hcp ↦ hsplit x hDx c hc1 hcp⟩
  exact kgen_phi_corollaryB_aux p (pSplitDiff_pow_prime p D) hDx
    (commute_pSplitDiff_pSplitOp p D x hDx) φ hφ hx0_unit hdiff_rad n hc1 hcp

/-- Block-count form of Corollary B (Layer Splitting): for every unipotent `x` commuting with
`D` (`D^p = 0`), `1 ≤ c' < p`, and every `n d : ℕ`, `F_{c'}(Λ^n x)` and `F_{c'}(Λ^n x^split)`
have identical Jordan block multiplicities. -/
theorem blockCount_bottomLayerMap_extMap_pSplit (p : ℕ) [Fact p.Prime] [CharP K p]
    [FiniteDimensional K M] {D x : Module.End K M} (hD : D ^ p = 0) (hDx : Commute D x)
    (hx : IsUnit x) (n : ℕ) {c' : ℕ} (hc1 : 1 ≤ c') (hcp : c' ≤ p - 1) (d : ℕ) :
    blockCount (bottomLayerMap (extMap n (1 + D) - 1) (extMap n x)
      (commute_extMap_diff hDx n) c') d =
    blockCount (bottomLayerMap (extMap n (1 + pSplitDiff p D) - 1)
      (extMap n (pSplitOp p D x hDx))
      (commute_extMap_diff (commute_pSplitDiff_pSplitOp p D x hDx) n) c') d := by
  obtain ⟨e, he⟩ := kgen_phi_corollaryB p hD hDx hx n hc1 hcp
  exact blockCount_conj' _ _ e he d

end TheoremAAndCorollaryB

/-! ### 3. `sdimSP`, Layer Formula N3, Lemma 4.1, and Corollary C -/

section SdimSPAndCorollaryC

variable {K M N : Type*} [Field K]
variable [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]

/-- Every unipotent endomorphism is a unit (explicit geometric-series inverse). -/
lemma isUnit_of_isUnipotent {f : Module.End K M} (hf : IsUnipotent f) : IsUnit f := by
  rcases hf with ⟨k, hk⟩
  let g : Module.End K M := ∑ t ∈ Finset.range k, (-(f - 1)) ^ t
  have hneg : (-(f - 1)) ^ k = 0 := by rw [neg_pow, hk, mul_zero]
  have hgl : g * f = 1 := by
    have h := geom_sum_mul (-(f - 1)) k
    rw [hneg, zero_sub] at h
    have h1 : g * f = -(g * (-(f - 1) - 1)) := by
      rw [← mul_neg]; congr 1; abel
    rw [h1, h, neg_neg]
  have hgr : f * g = 1 := by
    have h := mul_geom_sum (-(f - 1)) k
    rw [hneg, zero_sub] at h
    have h1 : f * g = -((-(f - 1) - 1) * g) := by
      rw [← neg_mul]; congr 1; abel
    rw [h1, h, neg_neg]
  exact ⟨⟨f, g, hgr, hgl⟩, rfl⟩

/-- Commuting `C_s × P` superdimension `sdim_(s, P)(M, x, D) = ∑_{c=1}^{p-1} sd(c) * sdim(F_c(x))`
(`results/half-spin-oddp-kgen-phi-extend.md` §4, `25a6757`). -/
noncomputable def sdimSP [FiniteDimensional K M] (p : ℕ) (D x : Module.End K M)
    (hDx : Commute D x) : ZMod p :=
  ∑ c ∈ Finset.Icc 1 (p - 1), sdimNat p c * sdim p (bottomLayerMap D x hDx c)

/-- Exterior-power `sdimSP` generating polynomial
`∑_{n=0}^{dim M} sdimSP(Λ^n M, Λ^n x, Λ^n(1+D) - 1) X^n ∈ (ZMod p)[X]`. -/
noncomputable def sdimSPPoly [FiniteDimensional K M] (p : ℕ) (D x : Module.End K M)
    (hDx : Commute D x) : (ZMod p)[X] :=
  ∑ n ∈ Finset.range (finrank K M + 1),
    C (sdimSP p (extMap n (1 + D) - 1) (extMap n x) (commute_extMap_diff hDx n)) * X ^ n

lemma coeff_sdimSPPoly [FiniteDimensional K M] (p : ℕ) (D x : Module.End K M)
    (hDx : Commute D x) (n : ℕ) :
    (sdimSPPoly p D x hDx).coeff n =
      if n ≤ finrank K M then
        sdimSP p (extMap n (1 + D) - 1) (extMap n x) (commute_extMap_diff hDx n)
      else 0 := by
  simp only [sdimSPPoly, finsetSum_coeff, coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq]
  simp only [Finset.mem_range, Nat.lt_succ_iff]

lemma sdimSP_of_subsingleton [FiniteDimensional K M] [Subsingleton M]
    (p : ℕ) (D x : Module.End K M) (hDx : Commute D x) :
    sdimSP p D x hDx = 0 := by
  rw [sdimSP]
  refine Finset.sum_eq_zero fun c _ ↦ ?_
  have hfin : finrank K (BottomLayer D c) = 0 := by
    have _ : Subsingleton (BottomLayer D c) := by
      refine ⟨fun a b ↦ ?_⟩
      rcases Submodule.Quotient.mk_surjective _ a with ⟨⟨u, hu⟩, rfl⟩
      rcases Submodule.Quotient.mk_surjective _ b with ⟨⟨v, hv⟩, rfl⟩
      congr 1; apply Subtype.ext; exact Subsingleton.elim u v
    exact Module.finrank_zero_of_subsingleton
  rw [sdim, hfin]; simp

/-- The identity endomorphism is unipotent. -/
lemma isUnipotent_one : IsUnipotent (1 : Module.End K M) := ⟨1, by simp⟩

/-- Tensor product of unipotent endomorphisms is unipotent in characteristic `p`. -/
lemma isUnipotent_tensorMap (p : ℕ) [Fact p.Prime] [CharP K p]
    {f : Module.End K M} {g : Module.End K N}
    (hf : IsUnipotent f) (hg : IsUnipotent g) :
    IsUnipotent (TensorProduct.map f g) := by
  rw [isUnipotent_iff_exists_pow_prime_pow_eq_one p] at hf hg ⊢
  rcases hf with ⟨a, ha⟩
  rcases hg with ⟨b, hb⟩
  refine ⟨max a b, ?_⟩
  rw [tensorMap_pow]
  have hfa : f ^ (p ^ max a b) = 1 := by
    rw [show p ^ max a b = p ^ a * p ^ (max a b - a) by rw [← pow_add]; congr 1; omega,
      pow_mul, ha, one_pow]
  have hgb : g ^ (p ^ max a b) = 1 := by
    rw [show p ^ max a b = p ^ b * p ^ (max a b - b) by rw [← pow_add]; congr 1; omega,
      pow_mul, hb, one_pow]
  rw [hfa, hgb]
  apply TensorProduct.ext'; intro x y; simp

/-- Unipotency passes to every `P`-layer `bottomLayerMap D x hDx c`. -/
lemma isUnipotent_bottomLayerMap {DM xM : Module.End K M} (hM : Commute DM xM)
    (hxM : IsUnipotent xM) (c : ℕ) :
    IsUnipotent (bottomLayerMap DM xM hM c) := by
  rcases hxM with ⟨k, hk⟩
  refine ⟨k, ?_⟩
  have hpow : ∀ t (z : BottomLayer DM c),
      ((bottomLayerMap DM xM hM c - 1) ^ t) z =
      bottomLayerHom DM DM ((xM - 1) ^ t) (fun v ↦ by
        have h1 : Commute DM (xM - 1) := Commute.sub_right hM (Commute.one_right DM)
        exact (LinearMap.congr_fun (Commute.pow_right h1 t).eq v).symm) c z := by
    intro t; induction t with
    | zero =>
      intro z
      rcases Submodule.Quotient.mk_surjective _ z with ⟨⟨v, hv⟩, rfl⟩
      simp [bottomLayerHom_mkQ]
    | succ t iht =>
      intro z
      rw [pow_succ', Module.End.mul_apply, iht]
      rcases Submodule.Quotient.mk_surjective _ z with ⟨⟨v, hv⟩, rfl⟩
      simp only [bottomLayerHom_mkQ, LinearMap.sub_apply, Module.End.one_apply,
        bottomLayerMap_mkQ, ← Submodule.Quotient.mk_sub]
      congr 1; apply Subtype.ext
      simp [pow_succ', Module.End.mul_apply]
  apply LinearMap.ext; intro z
  rw [hpow k z]
  rcases Submodule.Quotient.mk_surjective _ z with ⟨⟨v, hv⟩, rfl⟩
  rw [bottomLayerHom_mkQ, LinearMap.zero_apply, Submodule.Quotient.mk_eq_zero]
  convert Submodule.zero_mem (layerDen DM c)
  exact Subtype.ext (show ((xM - 1) ^ k) v = 0 by rw [hk]; rfl)

/-- Helper: compute `sdim p f` with any upper bound `B ≥ finrank K M`. -/
private lemma sdim_eq_sum_of_finrank_le [FiniteDimensional K M] (p : ℕ)
    {f : Module.End K M} (hf : IsUnipotent f) {B : ℕ} (hB : finrank K M ≤ B) :
    sdim p f = ∑ d ∈ Finset.Icc 1 B, (blockCount f d : ZMod p) *
      ((-1 : ZMod p) ^ (d + 1) * (d : ZMod p)) := by
  rw [sdim]
  refine Finset.sum_subset (Finset.Icc_subset_Icc_right hB) fun d hd hnot ↦ ?_
  rw [Finset.mem_Icc] at hd hnot
  rw [blockCount_eq_zero_of_isUnipotent hf (by omega), Nat.cast_zero, zero_mul]

lemma sdimSP_extMap_zero [FiniteDimensional K M] (p : ℕ) [Fact p.Prime]
    (D x : Module.End K M) (hDx : Commute D x) :
    sdimSP p (extMap 0 (1 + D) - 1) (extMap 0 x) (commute_extMap_diff hDx 0) = 1 := by
  have hp : Nat.Prime p := Fact.out
  have h0x : extMap 0 x = 1 := extMap_zero x
  have hdim1 : finrank K (⋀[K]^0 M) = 1 := by rw [exteriorPower.finrank_eq]; simp
  rw [sdimSP, Finset.sum_eq_single 1]
  · rw [sdimNat_one, one_mul]
    have hfin1 : finrank K (BottomLayer (extMap 0 (1 + D) - 1) 1) = 1 := by
      have h1 := finrank_bottomLayer_eq_blockCount (K := K) (u := extMap 0 (1 + D)) (c := 1) le_rfl
      rw [h1, extMap_zero, blockCount_one, hdim1]; simp
    have hbc : ∀ d, blockCount (bottomLayerMap (extMap 0 (1 + D) - 1) (extMap 0 x)
        (commute_extMap_diff hDx 0) 1) d = if d = 1 then 1 else 0 := fun d ↦ by
      have heq : bottomLayerMap (extMap 0 (1 + D) - 1) (extMap 0 x)
          (commute_extMap_diff hDx 0) 1 = 1 := by
        apply LinearMap.ext; intro z
        rcases Submodule.Quotient.mk_surjective _ z with ⟨⟨v, hv⟩, rfl⟩
        rw [bottomLayerMap_mkQ, Module.End.one_apply]
        congr 1; apply Subtype.ext
        exact LinearMap.congr_fun h0x v
      rw [heq, blockCount_one, hfin1]
    simp [sdim, hfin1, hbc]
  · intro c hc hc1
    rw [Finset.mem_Icc] at hc
    have hfin0 : finrank K (BottomLayer (extMap 0 (1 + D) - 1) c) = 0 := by
      have h1 := finrank_bottomLayer_eq_blockCount (K := K) (u := extMap 0 (1 + D)) (c := c) hc.1
      rw [h1, extMap_zero, blockCount_one, hdim1]
      simp [hc1]
    simp [sdim, hfin0]
  · intro hnot
    exact absurd (Finset.mem_Icc.mpr ⟨le_rfl, by have := hp.two_le; omega⟩) hnot

lemma coeff_sdimSPPoly_eq_sdimSP [FiniteDimensional K M] (p : ℕ) (D x : Module.End K M)
    (hDx : Commute D x) (n : ℕ) :
    (sdimSPPoly p D x hDx).coeff n =
      sdimSP p (extMap n (1 + D) - 1) (extMap n x) (commute_extMap_diff hDx n) := by
  rw [coeff_sdimSPPoly]
  split_ifs with hle
  · rfl
  · have hdim : finrank K (⋀[K]^n M) = 0 := by
      rw [exteriorPower.finrank_eq, Nat.choose_eq_zero_of_lt (by omega)]
    have _ : Subsingleton (⋀[K]^n M) := Module.finrank_zero_iff.mp hdim
    exact (sdimSP_of_subsingleton p _ _ _).symm

lemma sdimSP_conj [FiniteDimensional K M] [FiniteDimensional K N] (p : ℕ)
    {DM xM : Module.End K M} {DN xN : Module.End K N}
    (hM : Commute DM xM) (hN : Commute DN xN)
    (e : M ≃ₗ[K] N) (heD : ∀ v, e (DM v) = DN (e v)) (hex : ∀ v, e (xM v) = xN (e v)) :
    sdimSP p DM xM hM = sdimSP p DN xN hN := by
  rw [sdimSP, sdimSP]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  congr 1
  exact OddPBarrier.sdim_conj p _ _ (bottomLayerEquiv DM DN e heD c)
    (bottomLayerEquiv_map hM hN e heD hex c)

lemma sdimSPPoly_conj [FiniteDimensional K M] [FiniteDimensional K N] (p : ℕ)
    {DM xM : Module.End K M} {DN xN : Module.End K N}
    (hM : Commute DM xM) (hN : Commute DN xN)
    (e : M ≃ₗ[K] N) (heD : ∀ v, e (DM v) = DN (e v)) (hex : ∀ v, e (xM v) = xN (e v)) :
    sdimSPPoly p DM xM hM = sdimSPPoly p DN xN hN := by
  ext n
  rw [coeff_sdimSPPoly_eq_sdimSP, coeff_sdimSPPoly_eq_sdimSP]
  refine sdimSP_conj p _ _ (extMapLinearEquiv n e)
    (extMapLinearEquiv_conj_sub_one e (fun v ↦ by simp [heD]) n) (fun w ↦ ?_)
  have hlin : (exteriorPower.map n e.toLinearMap).comp (exteriorPower.map n xM) =
      (exteriorPower.map n xN).comp (exteriorPower.map n e.toLinearMap) := by
    rw [← exteriorPower.map_comp, ← exteriorPower.map_comp]
    congr 1; apply LinearMap.ext; intro v; exact hex v
  exact LinearMap.congr_fun hlin w

lemma sdimSP_prodMap [FiniteDimensional K M] [FiniteDimensional K N]
    (p : ℕ) [Fact p.Prime] [CharP K p]
    {DM xM : Module.End K M} {DN xN : Module.End K N}
    (hM : Commute DM xM) (hN : Commute DN xN)
    (hxM : IsUnipotent xM) (hxN : IsUnipotent xN) :
    sdimSP p (LinearMap.prodMap DM DN) (LinearMap.prodMap xM xN) (commute_prodMap hM hN) =
      sdimSP p DM xM hM + sdimSP p DN xN hN := by
  rw [sdimSP, sdimSP, sdimSP, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [← mul_add]
  congr 1
  rw [OddPBarrier.sdim_conj p _ _ (bottomLayerProdEquiv DM DN c)
    (bottomLayerProdEquiv_map hM hN c),
    sdim_prodMap p (isUnipotent_bottomLayerMap hM hxM c)
      (isUnipotent_bottomLayerMap hN hxN c)]

/-- Additivity of `sdimSP` on finite direct sums (`LinearMap.piMap`). -/
lemma sdimSP_piMap {ι : Type*} [Fintype ι] {Q : ι → Type*}
    [∀ i, AddCommGroup (Q i)] [∀ i, Module K (Q i)] [∀ i, FiniteDimensional K (Q i)]
    (p : ℕ) [Fact p.Prime] [CharP K p]
    {D x : ∀ i, Module.End K (Q i)} (hDx : ∀ i, Commute (D i) (x i))
    (hx : ∀ i, IsUnipotent (x i)) :
    sdimSP p (LinearMap.piMap D) (LinearMap.piMap x) (commute_piMap hDx) =
      ∑ i : ι, sdimSP p (D i) (x i) (hDx i) := by
  classical
  rw [sdimSP]
  have hterm : ∀ c, sdim p (bottomLayerMap (LinearMap.piMap D) (LinearMap.piMap x)
      (commute_piMap hDx) c) =
      ∑ i : ι, sdim p (bottomLayerMap (D i) (x i) (hDx i) c) := fun c ↦ by
    rw [OddPBarrier.sdim_conj p _ _ (bottomLayerPiEquiv D c)
      (bottomLayerPiEquiv_map hDx c)]
    exact sdim_piMap p _ fun i ↦ isUnipotent_bottomLayerMap (hDx i) (hx i) c
  simp_rw [hterm, Finset.mul_sum]
  rw [Finset.sum_comm]
  rfl

/-- **Lemma 4.1 (Multiplicativity & Outer-Tensor Formula for `sdimSP`)**
(`results/half-spin-oddp-kgen-phi-extend.md` §4 Lemma 4.1, `25a6757`,
`results/half-spin-oddp-ar-referee.md` §5 row 16, `4e66299`):
for every odd prime `p`, field `K` of characteristic `p`, and commuting unipotent pairs
`(DM, xM)`, `(DN, xN)` with `DM^p = 0`, `DN^p = 0`:
1. `sdimSP` is multiplicative on tensor products:
   `sdimSP p (tensorDiff DM DN) (TensorProduct.map xM xN) _ = sdimSP p DM xM _ * sdimSP p DN xN _`.
2. On an outer tensor product `A ⊠ B` (`x` on `A`, `1 + D` on `B`),
   `sdimSP p (lTensor A D) (rTensor B x) _ = sdim p x * sdim p (1 + D)`.
3. `sdimSPPoly` is exponential on direct sums:
   `sdimSPPoly p (prodMap DM DN) (prodMap xM xN) _ =
    sdimSPPoly p DM xM _ * sdimSPPoly p DN xN _`. -/
theorem kgen_phi_lemma41 [FiniteDimensional K M] [FiniteDimensional K N]
    (p : ℕ) [Fact p.Prime] [CharP K p] (hp_odd : Odd p)
    {DM xM : Module.End K M} {DN xN : Module.End K N}
    (hDM : DM ^ p = 0) (hDN : DN ^ p = 0)
    (hM : Commute DM xM) (hN : Commute DN xN)
    (hxM : IsUnipotent xM) (hxN : IsUnipotent xN) :
    sdimSP p (tensorDiff DM DN) (TensorProduct.map xM xN) (commute_tensorDiff_tensorMap hM hN) =
      sdimSP p DM xM hM * sdimSP p DN xN hN := by
  have hp : Nat.Prime p := Fact.out
  have hp_ne2 : p ≠ 2 := by rcases hp_odd with ⟨t, ht⟩; omega
  let B := max (finrank K (M ⊗[K] N)) (finrank K M * finrank K N)
  have hB_t : ∀ c, finrank K (BottomLayer (tensorDiff DM DN) c) ≤ B := fun c ↦
    le_trans (Submodule.finrank_quotient_le _ |>.trans (Submodule.finrank_le _)) (le_max_left _ _)
  have hB_ab : ∀ a b, finrank K (BottomLayer DM a ⊗[K] BottomLayer DN b) ≤ B := fun a b ↦ by
    rw [Module.finrank_tensorProduct]
    refine le_trans (Nat.mul_le_mul
      ((Submodule.finrank_quotient_le _).trans (Submodule.finrank_le _))
      ((Submodule.finrank_quotient_le _).trans (Submodule.finrank_le _))) (le_max_right _ _)
  have hxMN : IsUnipotent (TensorProduct.map xM xN) := isUnipotent_tensorMap p hxM hxN
  rw [sdimSP]
  have hterm : ∀ c ∈ Finset.Icc 1 (p - 1),
      sdimNat p c * sdim p (bottomLayerMap (tensorDiff DM DN) (TensorProduct.map xM xN)
        (commute_tensorDiff_tensorMap hM hN) c) =
      ∑ a ∈ Finset.Icc 1 (p - 1), ∑ b ∈ Finset.Icc 1 (p - 1),
        sdimNat p c *
          (blockCount (TensorProduct.map (jordanBlock K a) (jordanBlock K b)) c : ZMod p) *
          (sdim p (bottomLayerMap DM xM hM a) * sdim p (bottomLayerMap DN xN hN b)) := by
    intro c hc
    rw [Finset.mem_Icc] at hc
    rw [sdim_eq_sum_of_finrank_le p
      (isUnipotent_bottomLayerMap (commute_tensorDiff_tensorMap hM hN) hxMN c) (hB_t c),
      Finset.mul_sum]
    have hstep : ∀ d ∈ Finset.Icc 1 B,
        sdimNat p c * ((blockCount (bottomLayerMap (tensorDiff DM DN) (TensorProduct.map xM xN)
          (commute_tensorDiff_tensorMap hM hN) c) d : ZMod p) *
          ((-1 : ZMod p) ^ (d + 1) * (d : ZMod p))) =
        ∑ a ∈ Finset.Icc 1 (p - 1), ∑ b ∈ Finset.Icc 1 (p - 1),
          sdimNat p c *
            (blockCount (TensorProduct.map (jordanBlock K a) (jordanBlock K b)) c : ZMod p) *
            ((blockCount (TensorProduct.map (bottomLayerMap DM xM hM a)
              (bottomLayerMap DN xN hN b)) d : ZMod p) *
              ((-1 : ZMod p) ^ (d + 1) * (d : ZMod p))) := fun d _ ↦ by
      rw [blockCount_bottomLayerMap_tensor p hDM hDN hM hN hc.1 hc.2 d]
      push_cast
      simp only [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
    rw [Finset.sum_congr rfl hstep, Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [← sdim_tensorMap p hp_ne2 (isUnipotent_bottomLayerMap hM hxM a)
        (isUnipotent_bottomLayerMap hN hxN b),
      sdim_eq_sum_of_finrank_le p
        (isUnipotent_tensorMap p (isUnipotent_bottomLayerMap hM hxM a)
          (isUnipotent_bottomLayerMap hN hxN b)) (hB_ab a b),
      Finset.mul_sum]
  rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
  conv_lhs => arg 2; ext a; rw [Finset.sum_comm]
  rw [sdimSP, sdimSP, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b hb ↦ ?_
  rw [Finset.mem_Icc] at ha hb
  have h_sdim_ab : ∑ c ∈ Finset.Icc 1 (p - 1),
      sdimNat p c *
        (blockCount (TensorProduct.map (jordanBlock K a) (jordanBlock K b)) c : ZMod p) =
      sdimNat p a * sdimNat p b := by
    have h1 := sdim_tensor_jordanBlock_cp (K := K) p ha.1 (by omega) hb.1 (by omega)
    rw [sdimNat_eq_sdim_jordanBlock (K := K) p ha.1, sdimNat_eq_sdim_jordanBlock (K := K) p hb.1,
      ← h1]
    have hpow : (TensorProduct.map (jordanBlock K a) (jordanBlock K b) - 1) ^ p = 0 := by
      have hDa : (jordanBlock K a - 1) ^ p = 0 := by
        rw [jordanBlock_sub_one, show p = a + (p - a) by omega, pow_add, shift_pow_self, zero_mul]
      have hDb : (jordanBlock K b - 1) ^ p = 0 := by
        rw [jordanBlock_sub_one, show p = b + (p - b) by omega, pow_add, shift_pow_self, zero_mul]
      have htd := tensorDiff_pow_prime p hDa hDb
      have hEq : tensorDiff (jordanBlock K a - 1) (jordanBlock K b - 1) =
          TensorProduct.map (jordanBlock K a) (jordanBlock K b) - 1 := by
        simp [tensorDiff]
      rwa [hEq] at htd
    rw [sdim_eq_sum_of_finrank_le p ⟨p, hpow⟩ (B := max (a * b) p) (by
      rw [Module.finrank_tensorProduct, Module.finrank_fin_fun, Module.finrank_fin_fun]
      exact le_max_left (a * b) p)]
    have hsub : ∑ c ∈ Finset.Icc 1 (max (a * b) p),
        (blockCount (TensorProduct.map (jordanBlock K a) (jordanBlock K b)) c : ZMod p) *
          ((-1 : ZMod p) ^ (c + 1) * (c : ZMod p)) =
        ∑ c ∈ Finset.Icc 1 (p - 1),
          (blockCount (TensorProduct.map (jordanBlock K a) (jordanBlock K b)) c : ZMod p) *
            ((-1 : ZMod p) ^ (c + 1) * (c : ZMod p)) := by
      symm
      refine Finset.sum_subset (Finset.Icc_subset_Icc_right (le_trans (Nat.sub_le p 1)
        (le_max_right _ _))) fun c hc hnot ↦ ?_
      rw [Finset.mem_Icc] at hc hnot
      by_cases hcp : c = p
      · subst hcp; simp
      · rw [blockCount_eq_zero_of_sub_one_pow_eq_zero hpow (by omega), Nat.cast_zero, zero_mul]
    rw [hsub]
    refine Finset.sum_congr rfl fun c _ ↦ by simp only [sdimNat]; ring
  rw [← Finset.sum_mul, h_sdim_ab]; ring

/-- Outer-tensor formula (part 2 of Lemma 4.1): `sdimSP (A ⊠ B) = sdim(A) * sdim(B)`. -/
theorem sdimSP_outerTensor [FiniteDimensional K M] [FiniteDimensional K N]
    (p : ℕ) [Fact p.Prime] [CharP K p] (hp_odd : Odd p)
    {x : Module.End K M} (hx : IsUnipotent x)
    {D : Module.End K N} (hD : D ^ p = 0) :
    sdimSP p (LinearMap.lTensor M D) (LinearMap.rTensor N x)
      (by
        rw [Commute, SemiconjBy]; apply TensorProduct.ext'; intro m n; simp) =
      sdim p x * sdim p (1 + D) := by
  have h0 : (0 : Module.End K M) ^ p = 0 := zero_pow (Fact.out : Nat.Prime p).ne_zero
  have htd : tensorDiff (0 : Module.End K M) D = LinearMap.lTensor M D := by
    apply TensorProduct.ext'; intro m n
    simp [tensorDiff, TensorProduct.tmul_add]
  have htm : TensorProduct.map x (1 : Module.End K N) = LinearMap.rTensor N x := rfl
  have h1 := kgen_phi_lemma41 p hp_odd h0 hD (Commute.zero_left x) (Commute.one_right D)
    hx (isUnipotent_one (K := K) (M := N))
  have hconj : sdimSP p (tensorDiff (0 : Module.End K M) D) (TensorProduct.map x 1)
      (commute_tensorDiff_tensorMap (Commute.zero_left x) (Commute.one_right D)) =
      sdimSP p (LinearMap.lTensor M D) (LinearMap.rTensor N x)
        (by rw [Commute, SemiconjBy]; apply TensorProduct.ext'; intro m n; simp) :=
    sdimSP_conj p _ _ (LinearEquiv.refl K _) (fun v ↦ by rw [htd]; rfl) (fun v ↦ by rw [htm]; rfl)
  rw [← hconj, h1]
  have hA : sdimSP p (0 : Module.End K M) x (Commute.zero_left x) = sdim p x := by
    rw [sdimSP, Finset.sum_eq_single 1]
    · rw [sdimNat_one, one_mul]
      let e1 : BottomLayer (0 : Module.End K M) 1 ≃ₗ[K] M :=
        Submodule.quotEquivOfEqBot _ (by
          ext ⟨v, hv⟩; simp [layerDen, pow_one]) |>.trans
        (LinearEquiv.ofTop _ (by
          ext v; simp [layerNum]))
      exact OddPBarrier.sdim_conj p _ _ e1 fun w ↦ by
        rcases Submodule.Quotient.mk_surjective _ w with ⟨⟨v, hv⟩, rfl⟩; rfl
    · intro c hc hc1
      rw [Finset.mem_Icc] at hc
      have hfin : finrank K (BottomLayer (0 : Module.End K M) c) = 0 := by
        have _ : Subsingleton (BottomLayer (0 : Module.End K M) c) := by
          refine ⟨fun a b ↦ ?_⟩
          rcases Submodule.Quotient.mk_surjective _ a with ⟨⟨u, hu⟩, rfl⟩
          rcases Submodule.Quotient.mk_surjective _ b with ⟨⟨v, hv⟩, rfl⟩
          have hu0 : u = 0 := by
            have hmem : u ∈ LinearMap.range ((0 : Module.End K M) ^ (c - 1)) := hu.2
            rw [zero_pow (by omega : c - 1 ≠ 0), LinearMap.range_zero] at hmem
            simpa using hmem
          have hv0 : v = 0 := by
            have hmem : v ∈ LinearMap.range ((0 : Module.End K M) ^ (c - 1)) := hv.2
            rw [zero_pow (by omega : c - 1 ≠ 0), LinearMap.range_zero] at hmem
            simpa using hmem
          subst hu0; subst hv0; rfl
        exact Module.finrank_zero_of_subsingleton
      simp [sdim, hfin]
    · intro hnot
      exact absurd (Finset.mem_Icc.mpr ⟨le_rfl, by have := (Fact.out : Nat.Prime p).two_le; omega⟩)
        hnot
  have hB : sdimSP p D (1 : Module.End K N) (Commute.one_right D) = sdim p (1 + D) := by
    rw [sdimSP]
    have hterm : ∀ c ∈ Finset.Icc 1 (p - 1),
        sdimNat p c * sdim p (bottomLayerMap D (1 : Module.End K N) (Commute.one_right D) c) =
        (blockCount (1 + D) c : ZMod p) * ((-1 : ZMod p) ^ (c + 1) * (c : ZMod p)) := by
      intro c hc
      rw [Finset.mem_Icc] at hc
      have hid : bottomLayerMap D (1 : Module.End K N) (Commute.one_right D) c = 1 := by
        apply LinearMap.ext; intro z
        rcases Submodule.Quotient.mk_surjective _ z with ⟨⟨v, hv⟩, rfl⟩
        simp [bottomLayerMap_mkQ]
      have hbl : finrank K (BottomLayer D c) = blockCount (1 + D) c := by
        have h := finrank_bottomLayer_eq_blockCount (K := K) (u := 1 + D) hc.1
        rwa [add_sub_cancel_left] at h
      rw [hid, sdim_one, hbl, sdimNat]; ring
    rw [Finset.sum_congr rfl hterm]
    have hpow : ((1 + D) - 1) ^ p = 0 := by simpa using hD
    rw [sdim_eq_sum_of_finrank_le p ⟨p, hpow⟩ (le_max_left (finrank K N) p)]
    have hfin_le : ∀ d, p < d → blockCount (1 + D) d = 0 := fun d hd ↦
      blockCount_eq_zero_of_sub_one_pow_eq_zero hpow hd
    refine Finset.sum_subset (Finset.Icc_subset_Icc_right
      (le_trans (Nat.sub_le p 1) (le_max_right _ _))) fun c hc hnot ↦ ?_
    rw [Finset.mem_Icc] at hc hnot
    by_cases hcp : c = p
    · subst hcp; simp
    · rw [hfin_le c (by omega), Nat.cast_zero, zero_mul]
  rw [hA, hB]

/-- Exponentiality of `sdimSPPoly` on direct sums (part 3 of Lemma 4.1). -/
theorem sdimSPPoly_prodMap [FiniteDimensional K M] [FiniteDimensional K N]
    (p : ℕ) [Fact p.Prime] [CharP K p] (hp_odd : Odd p)
    {DM xM : Module.End K M} {DN xN : Module.End K N}
    (hDM : DM ^ p = 0) (hDN : DN ^ p = 0)
    (hM : Commute DM xM) (hN : Commute DN xN)
    (hxM : IsUnipotent xM) (hxN : IsUnipotent xN) :
    sdimSPPoly p (LinearMap.prodMap DM DN) (LinearMap.prodMap xM xN) (commute_prodMap hM hN) =
      sdimSPPoly p DM xM hM * sdimSPPoly p DN xN hN := by
  have hDM_ext : ∀ i, (extMap i (1 + DM) - 1) ^ p = 0 := extMap_one_add_sub_one_pow_prime p hDM
  have hDN_ext : ∀ j, (extMap j (1 + DN) - 1) ^ p = 0 := extMap_one_add_sub_one_pow_prime p hDN
  ext n
  rw [coeff_sdimSPPoly_eq_sdimSP, Polynomial.coeff_mul]
  let Q := fun i : Fin (n + 1) ↦ (⋀[K]^i.1 M) ⊗[K] (⋀[K]^(n - i.1) N)
  let DQ : ∀ i, Module.End K (Q i) := fun i ↦
    tensorDiff (extMap i.1 (1 + DM) - 1) (extMap (n - i.1) (1 + DN) - 1)
  let xQ : ∀ i, Module.End K (Q i) := fun i ↦
    TensorProduct.map (extMap i.1 xM) (extMap (n - i.1) xN)
  have hQ_comm : ∀ i, Commute (DQ i) (xQ i) := fun i ↦
    commute_tensorDiff_tensorMap (commute_extMap_diff hM i.1) (commute_extMap_diff hN (n - i.1))
  have hQ_unip : ∀ i, IsUnipotent (xQ i) := fun i ↦
    isUnipotent_tensorMap p (isUnipotent_extMap p hxM i.1) (isUnipotent_extMap p hxN (n - i.1))
  have hconj := sdimSP_conj p
    (commute_extMap_diff (commute_prodMap hM hN) n) (commute_piMap hQ_comm)
    (extProdEquiv K M N n).symm
    (fun z ↦ (extProdEquiv K M N n).injective (by
      rw [LinearEquiv.apply_symm_apply, ← extProdEquiv_diff DM DN n, LinearEquiv.apply_symm_apply]))
    (fun z ↦ (extProdEquiv K M N n).injective (by
      rw [LinearEquiv.apply_symm_apply, extProdEquiv_naturality, LinearEquiv.apply_symm_apply]))
  rw [hconj, sdimSP_piMap (Q := Q) p hQ_comm hQ_unip]
  have hmul_term : ∀ i : Fin (n + 1),
      sdimSP p (DQ i) (xQ i) (hQ_comm i) =
      (sdimSPPoly p DM xM hM).coeff i.1 * (sdimSPPoly p DN xN hN).coeff (n - i.1) := fun i ↦ by
    rw [kgen_phi_lemma41 p hp_odd (hDM_ext i.1) (hDN_ext (n - i.1))
      (commute_extMap_diff hM i.1) (commute_extMap_diff hN (n - i.1))
      (isUnipotent_extMap p hxM i.1) (isUnipotent_extMap p hxN (n - i.1)),
      coeff_sdimSPPoly_eq_sdimSP, coeff_sdimSPPoly_eq_sdimSP]
  simp_rw [hmul_term]
  refine Finset.sum_bij (fun (i : Fin (n + 1)) _ ↦ (i.1, n - i.1))
    (fun i _ ↦ Finset.mem_antidiagonal.mpr (Nat.add_sub_of_le (Nat.lt_succ_iff.mp i.2)))
    (fun i₁ _ i₂ _ h ↦ Fin.ext (congrArg Prod.fst h))
    (fun ab hab ↦ ⟨⟨ab.1, Nat.lt_succ_of_le (by
      have := Finset.mem_antidiagonal.mp hab; omega)⟩, Finset.mem_univ _,
      Prod.ext rfl (by have := Finset.mem_antidiagonal.mp hab; dsimp only; omega)⟩)
    (fun _ _ ↦ rfl)

/-- Helper: `sdimSPPoly p 0 x _ = sdimLambdaPoly p x` when `D = 0` (trivial `P`-action). -/
lemma sdimSPPoly_zero_diff [FiniteDimensional K M] (p : ℕ) [Fact p.Prime] [CharP K p]
    (hp_odd : Odd p) {x : Module.End K M} (hx : IsUnipotent x) :
    sdimSPPoly p (0 : Module.End K M) x (Commute.zero_left x) = sdimLambdaPoly p x := by
  ext n
  rw [coeff_sdimSPPoly_eq_sdimSP, coeff_sdimLambdaPoly]
  have hD0 : extMap n (1 + (0 : Module.End K M)) - 1 = 0 := by
    have h1 : extMap n (1 : Module.End K M) = 1 := by
      rw [extMap, Module.End.one_eq_id, exteriorPower.map_id]; rfl
    rw [add_zero, h1, sub_self]
  have h1 := sdimSP_outerTensor (K := K) (M := ⋀[K]^n M) (N := Fin 1 → K) p hp_odd
    (isUnipotent_extMap p hx n) (D := 0) (zero_pow (Fact.out : Nat.Prime p).ne_zero)
  have h1_sdim : sdim p (1 + (0 : Module.End K (Fin 1 → K))) = 1 := by
    rw [add_zero, sdim_one, Module.finrank_fin_fun]; simp
  rw [h1_sdim, mul_one] at h1
  let e1 : (⋀[K]^n M) ≃ₗ[K] (⋀[K]^n M) ⊗[K] (Fin 1 → K) :=
    (TensorProduct.rid K (⋀[K]^n M)).symm.trans
      (TensorProduct.congr (LinearEquiv.refl K _) (LinearEquiv.funUnique (Fin 1) K K).symm)
  have hconj := sdimSP_conj p
    (DN := LinearMap.lTensor (⋀[K]^n M) (0 : Module.End K (Fin 1 → K)))
    (xN := LinearMap.rTensor (Fin 1 → K) (extMap n x))
    (commute_extMap_diff (Commute.zero_left x) n)
    (by rw [Commute, SemiconjBy]; apply TensorProduct.ext'; intro a b; simp)
    e1
    (fun w ↦ by rw [hD0, LinearMap.zero_apply, map_zero, LinearMap.lTensor_zero,
      LinearMap.zero_apply])
    (fun w ↦ by
      simp only [e1, LinearEquiv.trans_apply, TensorProduct.rid_symm_apply,
        TensorProduct.congr_tmul, LinearEquiv.refl_apply, LinearMap.rTensor_tmul])
  rw [hconj, h1]

/-- Helper: `sdimSPPoly` of an outer tensor product `A ⊠ J_1` equals `sdimLambdaPoly p x`. -/
lemma sdimSPPoly_outer_one [FiniteDimensional K M] (p : ℕ) [Fact p.Prime] [CharP K p]
    (hp_odd : Odd p) {x : Module.End K M} (hx : IsUnipotent x) :
    sdimSPPoly p (LinearMap.lTensor M (shift K 1)) (LinearMap.rTensor (Fin 1 → K) x)
      (by rw [Commute, SemiconjBy]; apply TensorProduct.ext'; intro m v; simp) =
      sdimLambdaPoly p x := by
  let e1 : M ⊗[K] (Fin 1 → K) ≃ₗ[K] M :=
    (TensorProduct.congr (LinearEquiv.refl K M) (LinearEquiv.funUnique (Fin 1) K K)).trans
      (TensorProduct.rid K M)
  have hshift1 : shift K 1 = 0 := by
    apply LinearMap.ext; intro v; funext i
    rw [show shift K 1 = shift K 1 ^ 1 from (pow_one _).symm, shift_pow_apply]
    simp
  rw [sdimSPPoly_conj p _ (Commute.zero_left x) e1
    (fun z ↦ by rw [hshift1, LinearMap.lTensor_zero, LinearMap.zero_apply, map_zero,
      LinearMap.zero_apply])
    (fun z ↦ by
      induction z using TensorProduct.inductionOn with
      | tmul m v =>
        simp only [e1, LinearEquiv.trans_apply, TensorProduct.congr_tmul, LinearEquiv.refl_apply,
          LinearMap.rTensor_tmul, TensorProduct.rid_tmul, map_smul]
      | add a b ha hb => simp [map_add, ha, hb])]
  exact sdimSPPoly_zero_diff p hp_odd hx

/-- Commuting outer-tensor generating polynomial
`Q(x, c) := sdimSPPoly p (id ⊠ shift c) (x ⊠ id)`. -/
noncomputable def commutingCCPoly [FiniteDimensional K M] (p : ℕ) (x : Module.End K M) (c : ℕ) :
    (ZMod p)[X] :=
  sdimSPPoly p (LinearMap.lTensor M (shift K c)) (LinearMap.rTensor (Fin c → K) x)
    (by rw [Commute, SemiconjBy]; apply TensorProduct.ext'; intro m v; simp)

/-- Shorthand `Q_r(t) = ∑_j sdim_(s, P)(Λ^j(J_r ⊠ J_2^P)) t^j` from
`kgen-phi-extend.md` §4 Cor. C. -/
noncomputable def qPoly (K : Type*) [Field K] (p r : ℕ) : (ZMod p)[X] :=
  commutingCCPoly p (jordanBlock K r) 2

private lemma sdimSP_extMap_pSplit [FiniteDimensional K M] (p : ℕ) [Fact p.Prime] [CharP K p]
    {D x : Module.End K M} (hD : D ^ p = 0) (hDx : Commute D x) (hx : IsUnit x) (n : ℕ) :
    sdimSP p (extMap n (1 + D) - 1) (extMap n x) (commute_extMap_diff hDx n) =
      sdimSP p (extMap n (1 + pSplitDiff p D) - 1) (extMap n (pSplitOp p D x hDx))
        (commute_extMap_diff (commute_pSplitDiff_pSplitOp p D x hDx) n) := by
  rw [sdimSP, sdimSP]
  refine Finset.sum_congr rfl fun c hc ↦ ?_
  rw [Finset.mem_Icc] at hc
  congr 1
  exact (kgen_phi_corollaryB p hD hDx hx n hc.1 hc.2).elim fun e he ↦
    OddPBarrier.sdim_conj p _ _ e he

/-- **Corollary C (Commuting Form of `P̄`, Split Formula for `J_{k*s + r}`, and `Q3a ⇔ Q_r`)**
(`results/half-spin-oddp-kgen-phi-extend.md` §4 Cor. C, `25a6757`,
fact-checked in `results/half-spin-oddp-kgen-phi-factcheck-extend.md` §1 row 6, `25a6757`,
and `results/half-spin-oddp-ar-referee.md` §5 rows 17–18, `4e66299`):
for every odd prime `p`, field `K` of characteristic `p`, `i ≥ 1`, `s = p^i`:
1. For every `u : End K M` with `(u - 1) ^ (p * s) = 0`,
   `sdimLambdaPoly p u = sdimSPPoly p (pSplitDiff p (u^s - 1)) (pSplitOp p (u^s - 1) u _) _`.
2. For `m = k * s + r` with `1 ≤ k ≤ p - 1` and `1 ≤ r ≤ s`,
   `sdimLambdaPoly p (jordanBlock K (k * s + r)) =
    commutingCCPoly p (jordanBlock K (s - r)) k * commutingCCPoly p (jordanBlock K r) (k + 1)`.
3. For `k = 1` (`m = s + r`, `1 ≤ r ≤ s`),
   `sdimLambdaPoly p (jordanBlock K (s + r)) =
    sdimLambdaPoly p (jordanBlock K (s - r)) * qPoly K p r`,
   so `Q3a` at `(s, r)` holds iff
   `qPoly K p r = (sdimLambdaPoly p (jordanBlock K r)).comp (-X) ^ 2`
   (which is manifest and independent of `s = p^i ≥ r`). -/
theorem kgen_phi_corollaryC_general [FiniteDimensional K M] (p : ℕ) [Fact p.Prime] [CharP K p]
    (hp_odd : Odd p) {i : ℕ} (hi : 1 ≤ i) {u : Module.End K M}
    (hu : (u - 1) ^ (p * p ^ i) = 0) :
    sdimLambdaPoly p u =
      sdimSPPoly p (pSplitDiff p (u ^ (p ^ i) - 1))
        (pSplitOp p (u ^ (p ^ i) - 1) u (commute_pow_sub_one u (p ^ i)))
        (commute_pSplitDiff_pSplitOp p (u ^ (p ^ i) - 1) u (commute_pow_sub_one u (p ^ i))) := by
  have hps : p * p ^ i = p ^ (i + 1) := by rw [pow_succ']
  have hD_p : (u ^ (p ^ i) - 1) ^ p = 0 := by
    have h1 := sub_one_pow_prime_pow p (u ^ (p ^ i)) 1
    rw [pow_one] at h1
    rw [h1, ← pow_mul, mul_comm (p ^ i) p, hps, ← sub_one_pow_prime_pow p u (i + 1), ← hps, hu]
  have hu_unit : IsUnit u := isUnit_of_isUnipotent ⟨p * p ^ i, hu⟩
  ext n
  rw [coeff_sdimLambdaPoly, coeff_sdimSPPoly_eq_sdimSP]
  have hext_pow : (extMap n u - 1) ^ (p * p ^ i) = 0 := by
    rw [hps, sub_one_pow_prime_pow p (extMap n u) (i + 1), extMap_pow]
    have hup : u ^ (p ^ (i + 1)) = 1 := by
      rw [← sub_eq_zero, ← sub_one_pow_prime_pow p u (i + 1), ← hps, hu]
    have h1 : extMap n (1 : Module.End K M) = 1 := by
      rw [extMap, Module.End.one_eq_id, exteriorPower.map_id]; rfl
    rw [hup, h1, sub_self]
  have hN3 : sdim p (extMap n u) = sdimSP p (extMap n u ^ (p ^ i) - 1) (extMap n u)
      (commute_pow_sub_one (extMap n u) (p ^ i)) := by
    have hp_ne2 : p ≠ 2 := by rintro rfl; exact (Nat.not_odd_iff_even.mpr ⟨1, rfl⟩) hp_odd
    simpa [sdimSP, sdimNat] using sdim_eq_sum_bottomLayer p hp_ne2 hi hext_pow
  rw [hN3]
  have hpow_eq : extMap n u ^ (p ^ i) - 1 = extMap n (1 + (u ^ (p ^ i) - 1)) - 1 := by
    rw [add_sub_cancel, extMap_pow]
  have hconj0 : sdimSP p (extMap n u ^ (p ^ i) - 1) (extMap n u)
        (commute_pow_sub_one (extMap n u) (p ^ i)) =
      sdimSP p (extMap n (1 + (u ^ (p ^ i) - 1)) - 1) (extMap n u)
        (commute_extMap_diff (commute_pow_sub_one u (p ^ i)) n) :=
    sdimSP_conj p _ _ (LinearEquiv.refl K _) (fun v ↦ by rw [hpow_eq]; rfl) (fun _ ↦ rfl)
  rw [hconj0]
  exact sdimSP_extMap_pSplit p hD_p (commute_pow_sub_one u (p ^ i)) hu_unit n

/-- **Corollary C (split formula for `J_{k*s + r}` and `Q3a ⇔ Q_r`)**
(`results/half-spin-oddp-kgen-phi-extend.md` §4 Cor. C, `25a6757`). -/
theorem kgen_phi_corollaryC (p : ℕ) [Fact p.Prime] [CharP K p] (hp_odd : Odd p)
    {i : ℕ} (hi : 1 ≤ i) {k r : ℕ} (hk1 : 1 ≤ k) (hkp : k ≤ p - 1)
    (hr1 : 1 ≤ r) (hrs : r ≤ p ^ i) :
    let s := p ^ i
    sdimLambdaPoly p (jordanBlock K (k * s + r)) =
      commutingCCPoly p (jordanBlock K (s - r)) k *
        commutingCCPoly p (jordanBlock K r) (k + 1) := by
  dsimp only
  have hp : Nat.Prime p := Fact.out
  set s := p ^ i with hs_def
  have hs_pos : 0 < s := pow_pos hp.pos i
  set m := k * s + r with hm_def
  have hm_le : m ≤ p * s := by
    have : (k + 1) * s ≤ p * s := Nat.mul_le_mul_right s (by omega)
    rw [add_mul, one_mul] at this; omega
  have hu : (jordanBlock K m - 1) ^ (p * s) = 0 := by
    rw [jordanBlock_sub_one, show p * s = m + (p * s - m) by omega, pow_add, shift_pow_self,
      zero_mul]
  rw [kgen_phi_corollaryC_general p hp_odd hi hu]
  -- Identify `BottomLayer (J_m^s - 1) c` on `PSplitSpace`: `J_{s-r}` at `c = k`,
  -- `J_r` at `c = k + 1`, and `0` at all other `c ∈ {1, …, p}`.
  have hlayer_len : ∀ c : Fin p,
      min s (m - c.1 * s) - min s (m - (c.1 + 1) * s) =
        if c.1 + 1 = k then s - r else if c.1 + 1 = k + 1 then r else 0 := fun c ↦ by
    by_cases hck : c.1 + 1 = k
    · simp only [hck, ↓reduceIte]
      have h1 : m - c.1 * s = s + r := by
        have : c.1 * s + s = k * s := by rw [← hck, add_mul, one_mul]
        omega
      have h2 : m - k * s = r := by omega
      rw [h1, h2, min_eq_left (by omega : s ≤ s + r), min_eq_right hrs]
    · simp only [hck, ↓reduceIte]
      by_cases hck1 : c.1 + 1 = k + 1
      · simp only [hck1, ↓reduceIte]
        have hc_eq : c.1 = k := by omega
        rw [hc_eq]
        have h1 : m - k * s = r := by omega
        have h2 : m - (k + 1) * s = 0 := by rw [add_mul, one_mul]; omega
        rw [h1, h2, min_eq_right hrs, Nat.min_zero, Nat.sub_zero]
      · simp only [hck1, ↓reduceIte]
        by_cases hlt : c.1 + 1 < k
        · have h1 : s ≤ m - c.1 * s := by
            have : (c.1 + 1) * s ≤ k * s := Nat.mul_le_mul_right s hlt.le
            rw [add_mul, one_mul] at this; omega
          have h2 : s ≤ m - (c.1 + 1) * s := by
            have hle2 : (c.1 + 2) * s ≤ k * s := Nat.mul_le_mul_right s (by omega)
            have hmul : (c.1 + 2) * s = (c.1 + 1) * s + s := by ring
            omega
          rw [min_eq_left h1, min_eq_left h2, Nat.sub_self]
        · have hge : k + 2 ≤ c.1 + 1 := by omega
          have h1 : m - c.1 * s = 0 := by
            have : (k + 1) * s ≤ c.1 * s := Nat.mul_le_mul_right s (by omega)
            rw [add_mul, one_mul] at this; omega
          have h2 : m - (c.1 + 1) * s = 0 := by
            have : (k + 1) * s ≤ (c.1 + 1) * s := Nat.mul_le_mul_right s (by omega)
            rw [add_mul, one_mul] at this; omega
          rw [h1, h2, Nat.min_zero, Nat.sub_self]
  -- Explicit isomorphism of `BottomLayer (J_m^s - 1) (c + 1)` with `Fin (L c) → K`.
  have hD_eq : jordanBlock K m ^ s - 1 = shift K m ^ s := by
    have h := sub_one_pow_prime_pow p (jordanBlock K m) i
    rw [jordanBlock_sub_one] at h; exact h.symm
  have hlayer_equiv : ∀ c : Fin p,
      ∃ e : BottomLayer (jordanBlock K m ^ s - 1) (c.1 + 1) ≃ₗ[K]
          (Fin (if c.1 + 1 = k then s - r else if c.1 + 1 = k + 1 then r else 0) → K),
        ∀ w, e (bottomLayerMap (jordanBlock K m ^ s - 1) (jordanBlock K m)
            (commute_pow_sub_one (jordanBlock K m) s) (c.1 + 1) w) =
          jordanBlock K (if c.1 + 1 = k then s - r else if c.1 + 1 = k + 1 then r else 0)
            (e w) := by
    intro c
    have hlen' : min s (m - (c.1 + 1 - 1) * s) - min s (m - (c.1 + 1) * s) =
        if c.1 + 1 = k then s - r else if c.1 + 1 = k + 1 then r else 0 := by
      simpa using hlayer_len c
    have hcomm_s : Commute (shift K m ^ s) (jordanBlock K m) := by
      rw [← hD_eq]; exact commute_pow_sub_one (jordanBlock K m) s
    let e1 : BottomLayer (jordanBlock K m ^ s - 1) (c.1 + 1) ≃ₗ[K]
        BottomLayer (shift K m ^ s) (c.1 + 1) :=
      bottomLayerEquiv _ _ (LinearEquiv.refl K _) (fun v ↦ by rw [hD_eq]; rfl) (c.1 + 1)
    let e2 := bottomLayerJordanBlockEquiv (K := K) m s (c.1 + 1)
    let e3 : (Fin (min s (m - (c.1 + 1 - 1) * s) - min s (m - (c.1 + 1) * s)) → K) ≃ₗ[K]
        (Fin (if c.1 + 1 = k then s - r else if c.1 + 1 = k + 1 then r else 0) → K) :=
      LinearEquiv.funCongrLeft K K (finCongr hlen'.symm)
    refine ⟨(e1.trans e2).trans e3, fun w ↦ ?_⟩
    have h1 := bottomLayerEquiv_map (commute_pow_sub_one (jordanBlock K m) s) hcomm_s
      (LinearEquiv.refl K _) (fun v ↦ by rw [hD_eq]; rfl) (fun _ ↦ rfl) (c.1 + 1) w
    have h2 := bottomLayerJordanBlockEquiv_map (K := K) m s (c.1 + 1) hcomm_s (e1 w)
    rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, LinearEquiv.trans_apply,
      LinearEquiv.trans_apply, h1, h2]
    funext t
    change (jordanBlock K _ (e2 (e1 w))) (finCongr hlen'.symm t) =
      jordanBlock K _ (fun j ↦ e2 (e1 w) (finCongr hlen'.symm j)) t
    simp only [jordanBlock, LinearMap.add_apply, Module.End.one_apply, Pi.add_apply]
    congr 1
    rw [show shift K (min s (m - (c.1 + 1 - 1) * s) - min s (m - (c.1 + 1) * s)) =
        shift K (min s (m - (c.1 + 1 - 1) * s) - min s (m - (c.1 + 1) * s)) ^ 1 from
        (pow_one _).symm,
      show shift K (if c.1 + 1 = k then s - r else if c.1 + 1 = k + 1 then r else 0) =
        shift K (if c.1 + 1 = k then s - r else if c.1 + 1 = k + 1 then r else 0) ^ 1 from
        (pow_one _).symm,
      shift_pow_apply, shift_pow_apply]
    by_cases ht : t.1 + 1 < (if c.1 + 1 = k then s - r else if c.1 + 1 = k + 1 then r else 0)
    · have ht' : t.1 + 1 < min s (m - (c.1 + 1 - 1) * s) - min s (m - (c.1 + 1) * s) := by omega
      simp only [finCongr_apply, Fin.val_cast, ht, ht', ↓reduceDIte]
      congr 1
    · have ht' : ¬ t.1 + 1 < min s (m - (c.1 + 1 - 1) * s) - min s (m - (c.1 + 1) * s) := by omega
      simp only [finCongr_apply, Fin.val_cast, ht, ht', ↓reduceDIte]
  choose eLayer heLayer using hlayer_equiv
  -- Build equivalence `PSplitSpace p (J_m^s - 1) ≃ₗ[K] (J_{s-r} ⊗ J_k) × (J_r ⊗ J_{k+1})`.
  let cK : Fin p := ⟨k - 1, by omega⟩
  let cK1 : Fin p := ⟨k, by omega⟩
  have hcK_eq : cK.1 + 1 = k := by dsimp [cK]; omega
  have hcK1_eq : cK1.1 + 1 = k + 1 := rfl
  have hcK_ne : cK ≠ cK1 := fun h ↦ by
    have := congrArg Fin.val h; dsimp [cK, cK1] at this; omega
  let eK_fin : (Fin (if cK.1 + 1 = k then s - r else if cK.1 + 1 = k + 1 then r else 0) → K) ≃ₗ[K]
      (Fin (s - r) → K) :=
    LinearEquiv.funCongrLeft K K (finCongr (by simp [hcK_eq]))
  let eK1_fin :
      (Fin (if cK1.1 + 1 = k then s - r else if cK1.1 + 1 = k + 1 then r else 0) → K) ≃ₗ[K]
      (Fin r → K) :=
    LinearEquiv.funCongrLeft K K (finCongr (by simp [hcK1_eq]))
  let eK_P : (Fin (cK.1 + 1) → K) ≃ₗ[K] (Fin k → K) :=
    LinearEquiv.funCongrLeft K K (finCongr hcK_eq.symm)
  let eK1_P : (Fin (cK1.1 + 1) → K) ≃ₗ[K] (Fin (k + 1) → K) :=
    LinearEquiv.funCongrLeft K K (finCongr hcK1_eq.symm)
  let eK : (BottomLayer (jordanBlock K m ^ s - 1) (cK.1 + 1) ⊗[K] (Fin (cK.1 + 1) → K)) ≃ₗ[K]
      ((Fin (s - r) → K) ⊗[K] (Fin k → K)) :=
    TensorProduct.congr ((eLayer cK).trans eK_fin) eK_P
  let eK1 : (BottomLayer (jordanBlock K m ^ s - 1) (cK1.1 + 1) ⊗[K] (Fin (cK1.1 + 1) → K)) ≃ₗ[K]
      ((Fin r → K) ⊗[K] (Fin (k + 1) → K)) :=
    TensorProduct.congr ((eLayer cK1).trans eK1_fin) eK1_P
  have hother_sub : ∀ c : Fin p, c ≠ cK → c ≠ cK1 →
      Subsingleton
        (BottomLayer (jordanBlock K m ^ s - 1) (c.1 + 1) ⊗[K] (Fin (c.1 + 1) → K)) := by
    intro c hc1 hc2
    have hne1 : c.1 + 1 ≠ k := fun h ↦ hc1 (Fin.ext (by dsimp [cK]; omega))
    have hne2 : c.1 ≠ k := fun h ↦ hc2 (Fin.ext h)
    have hdim0 : finrank K (BottomLayer (jordanBlock K m ^ s - 1) (c.1 + 1)) = 0 := by
      rw [(eLayer c).finrank_eq]; simp [hne1, hne2]
    have _ : Subsingleton (BottomLayer (jordanBlock K m ^ s - 1) (c.1 + 1)) :=
      Module.finrank_zero_iff.mp hdim0
    infer_instance
  let eAll : PSplitSpace p (jordanBlock K m ^ s - 1) ≃ₗ[K]
      (((Fin (s - r) → K) ⊗[K] (Fin k → K)) × ((Fin r → K) ⊗[K] (Fin (k + 1) → K))) :=
    { toFun := fun v ↦ (eK (v cK), eK1 (v cK1))
      invFun := fun xy c ↦
        if h1 : c = cK then h1 ▸ eK.symm xy.1
        else if h2 : c = cK1 then h2 ▸ eK1.symm xy.2
        else 0
      map_add' := fun _ _ ↦ by ext <;> simp [map_add]
      map_smul' := fun _ _ ↦ by ext <;> simp [map_smul]
      left_inv := fun v ↦ by
        funext c
        by_cases h1 : c = cK
        · subst h1; simp
        · by_cases h2 : c = cK1
          · subst h2; simp [h1]
          · simp only [h1, h2, ↓reduceDIte]
            have _ := hother_sub c h1 h2; exact Subsingleton.elim _ _
      right_inv := fun ⟨x, y⟩ ↦ by ext <;> simp [hcK_ne.symm] }
  have hfunCongr_shift : ∀ {a b : ℕ} (hab : a = b) (v : Fin a → K),
      LinearEquiv.funCongrLeft K K (finCongr hab.symm) (shift K a v) =
        shift K b (LinearEquiv.funCongrLeft K K (finCongr hab.symm) v) := by
    rintro a _ rfl v; rfl
  have hfunCongr_jb : ∀ {a b : ℕ} (hab : a = b) (v : Fin a → K),
      LinearEquiv.funCongrLeft K K (finCongr hab.symm) (jordanBlock K a v) =
        jordanBlock K b (LinearEquiv.funCongrLeft K K (finCongr hab.symm) v) := by
    rintro a _ rfl v; rfl
  have heAll_D : ∀ v, eAll (pSplitDiff p (jordanBlock K m ^ s - 1) v) =
      LinearMap.prodMap (LinearMap.lTensor (Fin (s - r) → K) (shift K k))
        (LinearMap.lTensor (Fin r → K) (shift K (k + 1))) (eAll v) := fun v ↦ by
    refine Prod.ext ?_ ?_
    · change eK (LinearMap.lTensor _ (shift K (cK.1 + 1)) (v cK)) =
        LinearMap.lTensor _ (shift K k) (eK (v cK))
      induction v cK using TensorProduct.inductionOn with
      | tmul u w =>
        simp only [eK, LinearMap.lTensor_tmul, TensorProduct.congr_tmul, eK_P,
          hfunCongr_shift hcK_eq]
      | add a b ha hb => simp [map_add, ha, hb]
    · change eK1 (LinearMap.lTensor _ (shift K (cK1.1 + 1)) (v cK1)) =
        LinearMap.lTensor _ (shift K (k + 1)) (eK1 (v cK1))
      induction v cK1 using TensorProduct.inductionOn with
      | tmul u w =>
        simp only [eK1, LinearMap.lTensor_tmul, TensorProduct.congr_tmul, eK1_P,
          hfunCongr_shift hcK1_eq]
      | add a b ha hb => simp [map_add, ha, hb]
  have heAll_x : ∀ v, eAll (pSplitOp p (jordanBlock K m ^ s - 1) (jordanBlock K m)
      (commute_pow_sub_one (jordanBlock K m) s) v) =
      LinearMap.prodMap (LinearMap.rTensor (Fin k → K) (jordanBlock K (s - r)))
        (LinearMap.rTensor (Fin (k + 1) → K) (jordanBlock K r)) (eAll v) := fun v ↦ by
    refine Prod.ext ?_ ?_
    · change eK (LinearMap.rTensor _ (bottomLayerMap _ _ _ (cK.1 + 1)) (v cK)) =
        LinearMap.rTensor _ (jordanBlock K (s - r)) (eK (v cK))
      induction v cK using TensorProduct.inductionOn with
      | tmul u w =>
        simp only [eK, LinearMap.rTensor_tmul, TensorProduct.congr_tmul, LinearEquiv.trans_apply,
          heLayer cK u, eK_fin]
        congr 1; exact hfunCongr_jb (by simp [hcK_eq]) _
      | add a b ha hb => simp [map_add, ha, hb]
    · change eK1 (LinearMap.rTensor _ (bottomLayerMap _ _ _ (cK1.1 + 1)) (v cK1)) =
        LinearMap.rTensor _ (jordanBlock K r) (eK1 (v cK1))
      induction v cK1 using TensorProduct.inductionOn with
      | tmul u w =>
        simp only [eK1, LinearMap.rTensor_tmul, TensorProduct.congr_tmul, LinearEquiv.trans_apply,
          heLayer cK1 u, eK1_fin]
        congr 1
        exact hfunCongr_jb (by simp [hcK1_eq]) _
      | add a b ha hb => simp [map_add, ha, hb]
  have hD_k : (LinearMap.lTensor (Fin (s - r) → K) (shift K k)) ^ p = 0 := by
    have hlpow : ∀ t, (LinearMap.lTensor (Fin (s - r) → K) (shift K k)) ^ t =
        LinearMap.lTensor (Fin (s - r) → K) (shift K k ^ t) := fun t ↦ by
      induction t with
      | zero => ext u w; simp
      | succ t iht => ext u w; simp [pow_succ, Module.End.mul_apply, iht]
    rw [hlpow, show p = k + (p - k) by omega, pow_add, shift_pow_self, zero_mul,
      LinearMap.lTensor_zero]
  have hD_k1 : (LinearMap.lTensor (Fin r → K) (shift K (k + 1))) ^ p = 0 := by
    have hlpow : ∀ t, (LinearMap.lTensor (Fin r → K) (shift K (k + 1))) ^ t =
        LinearMap.lTensor (Fin r → K) (shift K (k + 1) ^ t) := fun t ↦ by
      induction t with
      | zero => ext u w; simp
      | succ t iht => ext u w; simp [pow_succ, Module.End.mul_apply, iht]
    rw [hlpow, show p = (k + 1) + (p - (k + 1)) by omega, pow_add, shift_pow_self, zero_mul,
      LinearMap.lTensor_zero]
  have hx_sr : IsUnipotent (LinearMap.rTensor (Fin k → K) (jordanBlock K (s - r))) :=
    isUnipotent_tensorMap p (isUnipotent_jordanBlock K (s - r)) (isUnipotent_one (K := K))
  have hx_r : IsUnipotent (LinearMap.rTensor (Fin (k + 1) → K) (jordanBlock K r)) :=
    isUnipotent_tensorMap p (isUnipotent_jordanBlock K r) (isUnipotent_one (K := K))
  have hC1 : Commute (LinearMap.lTensor (Fin (s - r) → K) (shift K k))
      (LinearMap.rTensor (Fin k → K) (jordanBlock K (s - r))) := by
    rw [Commute, SemiconjBy]; apply TensorProduct.ext'; intro a b; simp
  have hC2 : Commute (LinearMap.lTensor (Fin r → K) (shift K (k + 1)))
      (LinearMap.rTensor (Fin (k + 1) → K) (jordanBlock K r)) := by
    rw [Commute, SemiconjBy]; apply TensorProduct.ext'; intro a b; simp
  rw [sdimSPPoly_conj p _ (commute_prodMap hC1 hC2) eAll heAll_D heAll_x,
    sdimSPPoly_prodMap p hp_odd hD_k hD_k1 hC1 hC2 hx_sr hx_r]
  rfl

/-- **Corollary C (`k = 1` / `Q3a` equivalence)** (`results/half-spin-oddp-kgen-phi-extend.md`
§4 Cor. C, `25a6757`): for every odd prime `p`, field `K` of characteristic `p`, `i ≥ 1`,
`s = p^i`, and `1 ≤ r ≤ s`:
1. `sdimLambdaPoly p (jordanBlock K (s + r)) =
    sdimLambdaPoly p (jordanBlock K (s - r)) * qPoly K p r`.
2. `Q3a` at `(s, r)` holds iff `qPoly K p r = (sdimLambdaPoly p (jordanBlock K r)).comp (-X) ^ 2`
   (manifestly independent of `i` once `p^i ≥ r`). -/
theorem kgen_phi_corollaryC_Q3a (p : ℕ) [Fact p.Prime] [CharP K p] (hp_odd : Odd p)
    {i : ℕ} (hi : 1 ≤ i) {r : ℕ} (hr1 : 1 ≤ r) (hrs : r ≤ p ^ i) :
    let s := p ^ i
    sdimLambdaPoly p (jordanBlock K (s + r)) =
      sdimLambdaPoly p (jordanBlock K (s - r)) * qPoly K p r ∧
    (sdimLambdaPoly p (jordanBlock K (s + r)) =
      sdimLambdaPoly p (jordanBlock K (s - r)) *
        (sdimLambdaPoly p (jordanBlock K r)).comp (-X) ^ 2 ↔
      qPoly K p r = (sdimLambdaPoly p (jordanBlock K r)).comp (-X) ^ 2) := by
  dsimp only
  have hp : Nat.Prime p := Fact.out
  have hp3 : 3 ≤ p := by rcases hp_odd with ⟨t, ht⟩; have := hp.two_le; omega
  have hC := kgen_phi_corollaryC (K := K) p hp_odd hi (k := 1) le_rfl (by omega) hr1 hrs
  dsimp only at hC
  rw [one_mul] at hC
  have h1 : commutingCCPoly (K := K) p (jordanBlock K (p ^ i - r)) 1 =
      sdimLambdaPoly p (jordanBlock K (p ^ i - r)) :=
    sdimSPPoly_outer_one p hp_odd (isUnipotent_jordanBlock K (p ^ i - r))
  rw [h1] at hC
  change sdimLambdaPoly p (jordanBlock K (p ^ i + r)) =
    sdimLambdaPoly p (jordanBlock K (p ^ i - r)) * qPoly K p r at hC
  refine ⟨hC, ?_⟩
  have hne : sdimLambdaPoly p (jordanBlock K (p ^ i - r)) ≠ 0 := by
    intro h0
    have hc0 := congrArg (fun f : (ZMod p)[X] ↦ f.coeff 0) h0
    rw [coeff_sdimLambdaPoly] at hc0
    have hdim0 : finrank K (⋀[K]^0 (Fin (p ^ i - r) → K)) = 1 := by
      rw [exteriorPower.finrank_eq]; simp
    simp only [extMap_zero, sdim_one, hdim0, Nat.cast_one, coeff_zero] at hc0
    exact one_ne_zero hc0
  rw [hC]
  exact ⟨fun h ↦ mul_left_cancel₀ hne h, fun h ↦ congrArg _ h⟩

end SdimSPAndCorollaryC

end OddPJordan
