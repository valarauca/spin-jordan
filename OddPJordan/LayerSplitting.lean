module

public import OddPJordan.Theorem3And67
public import OddPJordan.VerPAndGreenRecurrence
public import OddPJordan.ExpAlgSplitting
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

/-- `(extMap n (1 + D) - 1) ^ p = 0` from `D ^ p = 0`. -/
lemma extMap_one_add_sub_one_pow_prime (p : ℕ) [Fact p.Prime] [CharP K p]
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

/-- `extMap n (1 + prodMap DM DN)` intertwines with `1 + tensorDiff` on `extProdEquiv`. -/
lemma extProdEquiv_diff [FiniteDimensional K M] [FiniteDimensional K N]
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


/-- Coercion of `exteriorPower.map n f` to `ExteriorAlgebra K N` equals `ExteriorAlgebra.map f`. -/
lemma exteriorPower_map_coe {M N : Type*} [AddCommGroup M] [Module K M]
    [AddCommGroup N] [Module K N] (f : M →ₗ[K] N) (n : ℕ) (x : ⋀[K]^n M) :
    (exteriorPower.map n f x : ExteriorAlgebra K N) = ExteriorAlgebra.map f x.1 := by
  let L₁ : (⋀[K]^n M) →ₗ[K] ExteriorAlgebra K N :=
    (⋀[K]^n N).subtype.comp (exteriorPower.map n f)
  let L₂ : (⋀[K]^n M) →ₗ[K] ExteriorAlgebra K N :=
    (ExteriorAlgebra.map f).toLinearMap.comp (⋀[K]^n M).subtype
  have heq : L₁ = L₂ := by
    apply exteriorPower.linearMap_ext
    apply AlternatingMap.ext; intro u
    simp only [L₁, L₂, LinearMap.compAlternatingMap_apply, LinearMap.comp_apply,
      Submodule.coe_subtype, exteriorPower.map_apply_ιMulti, exteriorPower.ιMulti_apply_coe,
      AlgHom.toLinearMap_apply, ExteriorAlgebra.map_apply_ιMulti]
  exact LinearMap.congr_fun heq x

/-- `ExteriorAlgebra.map f` preserves every exterior power `⋀[K]^n`. -/
lemma exteriorAlgebra_map_mem {M N : Type*} [AddCommGroup M] [Module K M]
    [AddCommGroup N] [Module K N] (f : M →ₗ[K] N) (n : ℕ) (x : ⋀[K]^n M) :
    ExteriorAlgebra.map f x.1 ∈ ⋀[K]^n N := by
  rw [← exteriorPower_map_coe]
  exact (exteriorPower.map n f x).2

/-- Coercion of `exteriorPower.wedge` to `ExteriorAlgebra K M` is algebra multiplication. -/
lemma exteriorPower_wedge_coe {M : Type*} [AddCommGroup M] [Module K M]
    {a b : ℕ} (x : ⋀[K]^a M) (y : ⋀[K]^b M) :
    (exteriorPower.wedge K M a b x y : ExteriorAlgebra K M) = x.1 * y.1 := by
  let L₁ : (⋀[K]^a M) →ₗ[K] (⋀[K]^b M) →ₗ[K] ExteriorAlgebra K M :=
    (exteriorPower.wedge K M a b).compr₂ (⋀[K]^(a + b) M).subtype
  let L₂ : (⋀[K]^a M) →ₗ[K] (⋀[K]^b M) →ₗ[K] ExteriorAlgebra K M :=
    LinearMap.mk₂ K (fun u v ↦ u.1 * v.1)
      (fun _ _ _ ↦ by rw [Submodule.coe_add, add_mul])
      (fun _ _ _ ↦ by rw [SetLike.val_smul, smul_mul_assoc])
      (fun _ _ _ ↦ by rw [Submodule.coe_add, mul_add])
      (fun _ _ _ ↦ by rw [SetLike.val_smul, mul_smul_comm])
  have heq : L₁ = L₂ := by
    apply exteriorPower.linearMap_ext; apply AlternatingMap.ext; intro u
    apply exteriorPower.linearMap_ext; apply AlternatingMap.ext; intro v
    change (exteriorPower.wedge K M a b (exteriorPower.ιMulti K a u)
      (exteriorPower.ιMulti K b v) : ExteriorAlgebra K M) =
      (exteriorPower.ιMulti K a u).1 * (exteriorPower.ιMulti K b v).1
    rw [exteriorPower.wedge_ιMulti, exteriorPower.ιMulti_apply_coe,
      exteriorPower.ιMulti_apply_coe, exteriorPower.ιMulti_apply_coe,
      ExteriorAlgebra.ιMulti_mul_ιMulti]
  exact LinearMap.congr_fun (LinearMap.congr_fun heq x) y

/-- Coercion of `extProdSummand` to `ExteriorAlgebra K (M × N)` is the product of `inl` and `inr`
images. -/
lemma extProdSummand_coe {M N : Type*} [AddCommGroup M] [Module K M]
    [AddCommGroup N] [Module K N] (r : ℕ) (i : Fin (r + 1))
    (x : ⋀[K]^i.1 M) (y : ⋀[K]^(r - i.1) N) :
    (extProdSummand K M N r i (x ⊗ₜ[K] y) : ExteriorAlgebra K (M × N)) =
      ExteriorAlgebra.map (LinearMap.inl K M N) x.1 *
        ExteriorAlgebra.map (LinearMap.inr K M N) y.1 := by
  let L₁ : (⋀[K]^i.1 M) →ₗ[K] (⋀[K]^(r - i.1) N) →ₗ[K] ExteriorAlgebra K (M × N) :=
    LinearMap.mk₂ K (fun a b ↦ (extProdSummand K M N r i (a ⊗ₜ[K] b) : ExteriorAlgebra K (M × N)))
      (fun _ _ _ ↦ by rw [TensorProduct.add_tmul, map_add, Submodule.coe_add])
      (fun _ _ _ ↦ by rw [← TensorProduct.smul_tmul', map_smul, SetLike.val_smul])
      (fun _ _ _ ↦ by rw [TensorProduct.tmul_add, map_add, Submodule.coe_add])
      (fun _ _ _ ↦ by rw [TensorProduct.tmul_smul, map_smul, SetLike.val_smul])
  let L₂ : (⋀[K]^i.1 M) →ₗ[K] (⋀[K]^(r - i.1) N) →ₗ[K] ExteriorAlgebra K (M × N) :=
    LinearMap.mk₂ K
      (fun a b ↦ ExteriorAlgebra.map (LinearMap.inl K M N) a.1 *
        ExteriorAlgebra.map (LinearMap.inr K M N) b.1)
      (fun _ _ _ ↦ by rw [Submodule.coe_add, map_add, add_mul])
      (fun _ _ _ ↦ by rw [SetLike.val_smul, map_smul, smul_mul_assoc])
      (fun _ _ _ ↦ by rw [Submodule.coe_add, map_add, mul_add])
      (fun _ _ _ ↦ by rw [SetLike.val_smul, map_smul, mul_smul_comm])
  have heq : L₁ = L₂ := by
    apply exteriorPower.linearMap_ext; apply AlternatingMap.ext; intro u
    apply exteriorPower.linearMap_ext; apply AlternatingMap.ext; intro v
    change (extProdSummand K M N r i
      (exteriorPower.ιMulti K i.1 u ⊗ₜ[K] exteriorPower.ιMulti K (r - i.1) v) :
        ExteriorAlgebra K (M × N)) =
      ExteriorAlgebra.map (LinearMap.inl K M N) (exteriorPower.ιMulti K i.1 u).1 *
        ExteriorAlgebra.map (LinearMap.inr K M N) (exteriorPower.ιMulti K (r - i.1) v).1
    rw [extProdSummand_tmul_ιMulti]
    have hofEq : ∀ {a b : ℕ} (h : a = b) (z : ⋀[K]^a (M × N)),
        (LinearEquiv.ofEq _ _ (congrArg (fun d ↦ ⋀[K]^d (M × N)) h) z :
          ExteriorAlgebra K (M × N)) = z.1 := by
      rintro a _ rfl z; rfl
    rw [hofEq (by have := i.2; omega), exteriorPower.ιMulti_apply_coe,
      exteriorPower.ιMulti_apply_coe, exteriorPower.ιMulti_apply_coe,
      ExteriorAlgebra.map_apply_ιMulti, ExteriorAlgebra.map_apply_ιMulti,
      ExteriorAlgebra.ιMulti_mul_ιMulti]
  exact LinearMap.congr_fun (LinearMap.congr_fun heq x) y

/-- Graded exponential algebra structure `ExpAlgData` on exterior algebras `ExteriorAlgebra K M`. -/
noncomputable def extExpAlgData (K : Type u) [Field K] :
    ExpAlgData K (fun M _ _ ↦ ExteriorAlgebra K M) where
  algMap f := ExteriorAlgebra.map f
  algMap_id _ _ _ := ExteriorAlgebra.map_id
  algMap_comp g f := (ExteriorAlgebra.map_comp_map f g).symm
  deg M _ _ n := ⋀[K]^n M
  finiteDimensional_deg _ _ _ _ _ := inferInstance
  one_mem_deg_zero M _ _ := by
    have h1 : (1 : ExteriorAlgebra K M) = (exteriorPower.ιMulti K 0 Fin.elim0).1 := by
      rw [exteriorPower.ιMulti_apply_coe, ExteriorAlgebra.ιMulti_zero_apply]
    rw [h1]
    exact (exteriorPower.ιMulti K 0 Fin.elim0).2
  mul_mem_deg hx hy := by
    rw [← exteriorPower_wedge_coe ⟨_, hx⟩ ⟨_, hy⟩]
    exact (exteriorPower.wedge K _ _ _ ⟨_, hx⟩ ⟨_, hy⟩).2
  algMap_mem_deg := fun {_ _ _ _ _ _} f {n x} hx ↦ exteriorAlgebra_map_mem f n ⟨x, hx⟩
  algMap_zero_of_pos := fun {M _ _ d z} hz hd ↦ by
    let L : (⋀[K]^d M) →ₗ[K] ExteriorAlgebra K M :=
      (ExteriorAlgebra.map (0 : M →ₗ[K] M)).toLinearMap.comp (⋀[K]^d M).subtype
    have hL : L = 0 := by
      apply exteriorPower.linearMap_ext; apply AlternatingMap.ext; intro u
      change ExteriorAlgebra.map (0 : M →ₗ[K] M) (exteriorPower.ιMulti K d u).1 = 0
      rw [exteriorPower.ιMulti_apply_coe, ExteriorAlgebra.map_apply_ιMulti]
      exact (ExteriorAlgebra.ιMulti K d).map_coord_zero ⟨0, by omega⟩ rfl
    exact LinearMap.congr_fun hL ⟨z, hz⟩
  degZeroEquiv M _ _ _ := exteriorPower.zeroEquiv K M
  degZeroEquiv_symm_apply M _ _ _ c := by
    apply (exteriorPower.zeroEquiv K M).injective
    rw [LinearEquiv.apply_symm_apply, map_smul]
    have h1 : (⟨1, by
        have h : (1 : ExteriorAlgebra K M) = (exteriorPower.ιMulti K 0 Fin.elim0).1 := by
          rw [exteriorPower.ιMulti_apply_coe, ExteriorAlgebra.ιMulti_zero_apply]
        rw [h]; exact (exteriorPower.ιMulti K 0 Fin.elim0).2⟩ : ⋀[K]^0 M) =
        exteriorPower.ιMulti K 0 Fin.elim0 :=
      Subtype.ext (by
        change (1 : ExteriorAlgebra K M) = (exteriorPower.ιMulti K 0 Fin.elim0).1
        rw [exteriorPower.ιMulti_apply_coe, ExteriorAlgebra.ιMulti_zero_apply])
    rw [h1, exteriorPower.zeroEquiv_ιMulti, smul_eq_mul, mul_one]
  prodEquiv M N _ _ _ _ _ _ n := extProdEquiv K M N n
  prodEquiv_single n i u v := by
    rw [extProdEquiv_single, extProdSummand_coe]

lemma extExpAlgData_hom {K : Type u} [Field K] {M N : Type u}
    [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
    (n : ℕ) (f : M →ₗ[K] N) :
    (extExpAlgData K).hom n f = exteriorPower.map n f := by
  apply LinearMap.ext; intro x; apply Subtype.ext
  exact (exteriorPower_map_coe f n x).symm

lemma extExpAlgData_singleBlockSubOne {K : Type u} [Field K] (p : ℕ) [Fact p.Prime] [CharP K p] :
    (extExpAlgData K).SingleBlockSubOne p := by
  intro a ha1 hap ρ hρ n
  simp only [extExpAlgData_hom]
  exact singleBlock_rad_extMap_sub_one_isNegligible p ha1 hap hρ n

lemma extExpAlgData_singleBlockMap {K : Type u} [Field K] (p : ℕ) [Fact p.Prime] [CharP K p] :
    (extExpAlgData K).SingleBlockMap p := by
  intro N _ _ _ a ha1 hap DN hDN T hT m hm
  simp only [extExpAlgData_hom]
  exact singleBlock_rad_extMap_isNegligible p ha1 hap hDN hT hm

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
      bottomLayerMap Dn (extMap n (1 + ρ)) hcomm c = 1 :=
  theoremA_of_expAlg (extExpAlgData K) p (extExpAlgData_singleBlockSubOne p)
    (extExpAlgData_singleBlockMap p) (extMap n) hD hρ n
    (extMap_one_add_sub_one_pow_prime p hD n)
    (fun _ _ e ↦ ⟨extMapLinearEquiv n e, fun f w ↦ by
      rw [extExpAlgData_hom]
      exact extMapLinearEquiv_naturality n (g := e.conj f) e
        (fun v ↦ by simp [LinearEquiv.conj_apply]) w⟩)

/-- Helper: `Commute (extMap n (1 + D) - 1) (extMap n x)` from `Commute D x`. -/
lemma commute_extMap_diff {D x : Module.End K M} (hDx : Commute D x) (n : ℕ) :
    Commute (extMap n (1 + D) - 1) (extMap n x) := by
  have h1 : Commute (1 + D) x := Commute.add_left (Commute.one_left x) hDx
  have h2 : Commute (extMap n (1 + D)) (extMap n x) := by
    rw [Commute, SemiconjBy, extMap, extMap, Module.End.mul_eq_comp, Module.End.mul_eq_comp,
      ← exteriorPower.map_comp, ← exteriorPower.map_comp]
    exact congrArg (exteriorPower.map n) h1.eq
  exact Commute.sub_left h2 (Commute.one_left _)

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
          (commute_extMap_diff (commute_pSplitDiff_pSplitOp p D x hDx) n) c' (e v) :=
  corollaryB_of_theoremA p hD hDx hx (extMap n) (extMap n)
    (fun f g ↦ by rw [extMap, extMap, extMap, Module.End.mul_eq_comp, exteriorPower.map_comp]; rfl)
    (commute_extMap_diff hDx n) (fun hy ↦ commute_extMap_diff hy n)
    (fun hρ ↦ (kgen_phi_theoremA p (pSplitDiff_pow_prime p D) hρ n).2)
    (fun φ ↦ ⟨extMapLinearEquiv n φ, fun f w ↦
      extMapLinearEquiv_naturality n (g := φ.conj f) φ
        (fun v ↦ by simp [LinearEquiv.conj_apply]) w⟩)
    hc1 hcp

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
    (fun w ↦ by
      simp only [LinearMap.sub_apply, Module.End.one_apply, map_sub]
      congr 1
      exact extMapLinearEquiv_naturality n e (fun v ↦ by simp [heD]) w)
    (fun w ↦ extMapLinearEquiv_naturality n e hex w)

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
  have hxMN : IsUnipotent (TensorProduct.map xM xN) := IsUnipotent.tensorMap hxM hxN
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
        (IsUnipotent.tensorMap (isUnipotent_bottomLayerMap hM hxM a)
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
    IsUnipotent.tensorMap (isUnipotent_extMap p hxM i.1) (isUnipotent_extMap p hxN (n - i.1))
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
    (_hr1 : 1 ≤ r) (hrs : r ≤ p ^ i) :
    let s := p ^ i
    sdimLambdaPoly p (jordanBlock K (k * s + r)) =
      commutingCCPoly p (jordanBlock K (s - r)) k *
        commutingCCPoly p (jordanBlock K r) (k + 1) := by
  dsimp only
  have hp : Nat.Prime p := Fact.out
  set s := p ^ i with hs_def
  set m := k * s + r with hm_def
  have hm_le : m ≤ p * s := by
    have : (k + 1) * s ≤ p * s := Nat.mul_le_mul_right s (by omega)
    rw [add_mul, one_mul] at this; omega
  have hu : (jordanBlock K m - 1) ^ (p * s) = 0 := jordanBlock_sub_one_pow_eq_zero hm_le
  rw [kgen_phi_corollaryC_general p hp_odd hi hu]
  obtain ⟨eAll, heAll_D, heAll_x⟩ := pSplit_jordanBlock_equiv (K := K) p hk1 hkp hrs
  have hD_k := lTensor_shift_pow_prime (K := K) p (s - r) k (by omega)
  have hD_k1 := lTensor_shift_pow_prime (K := K) p r (k + 1) (by omega)
  have hx_sr : IsUnipotent (LinearMap.rTensor (Fin k → K) (jordanBlock K (s - r))) :=
    IsUnipotent.tensorMap (isUnipotent_jordanBlock K (s - r)) (isUnipotent_one (K := K))
  have hx_r : IsUnipotent (LinearMap.rTensor (Fin (k + 1) → K) (jordanBlock K r)) :=
    IsUnipotent.tensorMap (isUnipotent_jordanBlock K r) (isUnipotent_one (K := K))
  have hC1 := commute_tensor_jordanBlock (K := K) (s - r) k
  have hC2 := commute_tensor_jordanBlock (K := K) r (k + 1)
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
