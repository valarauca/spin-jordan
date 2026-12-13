/-
Copyright (c) 2026 Spin-Jordan Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ForMathlib.LinearAlgebra.CyclicModule.RegularSymmetric
import ForMathlib.LinearAlgebra.ExteriorAlgebra.Comul

/-!
# Koszul Differential on `⋀ K ⊗ S V`

Constructs the ungraded Koszul differential `koszulDiffAlg` on `⋀ K ⊗[R] S V` and its graded
component `koszulDiff : (⋀^(r+1) K) ⊗ S^a V →ₗ[R] (⋀^r K) ⊗ S^(a+1) V` induced by any linear
map `f : K →ₗ[R] V` over an arbitrary `[CommRing R]` (with no basis, projectivity, or finiteness
hypotheses), together with `d ∘ d = 0`, functorial naturality, right `S(V)`-linearity, bidegree
projection/inclusion compatibility, and endpoint equivalences.
-/

open scoped TensorProduct

namespace KoszulComplex

variable (R : Type*) [CommRing R] {K V : Type*}
  [AddCommGroup K] [Module R K] [AddCommGroup V] [Module R V]

/-- Induction principle on `⋀ K ⊗[R] S V` along `1 ⊗ₜ s` and left exterior multiplication
`ι k * ω ⊗ₜ s`. -/
theorem tensor_induction_mulLeft {P : ExteriorAlgebra R K ⊗[R] SymmetricAlgebra R V → Prop}
    (hzero : P 0) (hadd : ∀ x y, P x → P y → P (x + y))
    (hone : ∀ (r : R) (s : SymmetricAlgebra R V), P (algebraMap R _ r ⊗ₜ[R] s))
    (hmul : ∀ (k : K) (ω : ExteriorAlgebra R K) (s : SymmetricAlgebra R V),
      P (ω ⊗ₜ[R] s) → P ((ExteriorAlgebra.ι R k * ω) ⊗ₜ[R] s))
    (z : ExteriorAlgebra R K ⊗[R] SymmetricAlgebra R V) : P z := by
  induction z using TensorProduct.inductionOn with
  | add u v hu hv => exact hadd u v hu hv
  | tmul ω s =>
    refine DirectSum.Decomposition.inductionOn (fun d => ⋀[R]^d K)
      (motive := fun ω => P (ω ⊗ₜ[R] s)) (by simpa using hzero)
      (fun {d} ⟨ω, hω⟩ => ?_)
      (fun u v hu hv => (TensorProduct.add_tmul (R := R) u v s).symm ▸ hadd _ _ hu hv) ω
    refine Submodule.pow_induction_on_left' (⋀[R]^1 K)
      (C := fun _ w _ => P (w ⊗ₜ[R] s)) (fun r => hone r s)
      (fun a b _ _ _ ha hb => (TensorProduct.add_tmul (R := R) a b s).symm ▸ hadd _ _ ha hb)
      (fun w hw _ u _ ih => ?_) (ExteriorAlgebra.exteriorPower_eq_pow_one R K d ▸ hω)
    obtain ⟨k, rfl⟩ := ExteriorAlgebra.exists_ι_of_mem_exteriorPower_one R hw
    exact hmul k u s ih

/-- Block-matrix representation `k ↦ ((x, y) ↦ (L_k x, R_k x - L_k y))` of `⋀ K` acting on
`(⋀ K ⊗ S V) × (⋀ K ⊗ S V)`. -/
noncomputable def koszulBlockHom (f : K →ₗ[R] V) :
    ExteriorAlgebra R K →ₐ[R]
      Module.End R ((ExteriorAlgebra R K ⊗[R] SymmetricAlgebra R V) ×
        (ExteriorAlgebra R K ⊗[R] SymmetricAlgebra R V)) :=
  ExteriorAlgebra.lift R
    ⟨{ toFun := fun k =>
         let Lk := (Algebra.lmul R (ExteriorAlgebra R K) (ExteriorAlgebra.ι R k)).rTensor
           (SymmetricAlgebra R V)
         let Rk := (Algebra.lmul R (SymmetricAlgebra R V) (SymmetricAlgebra.ι R V (f k))).lTensor
           (ExteriorAlgebra R K)
         (Lk.comp (LinearMap.fst R _ _)).prod
           (Rk.comp (LinearMap.fst R _ _) - Lk.comp (LinearMap.snd R _ _))
       map_add' := fun k₁ k₂ => LinearMap.ext fun ⟨x, y⟩ => by
         refine Prod.ext ?_ ?_ <;>
           simp [LinearMap.rTensor_add, LinearMap.lTensor_add, sub_add_sub_comm]
       map_smul' := fun r k => LinearMap.ext fun ⟨x, y⟩ => by
         refine Prod.ext ?_ ?_ <;>
           simp [LinearMap.rTensor_smul, LinearMap.lTensor_smul, smul_sub] },
     fun k => LinearMap.ext fun ⟨x, y⟩ => by
       have hLL : (Algebra.lmul R (ExteriorAlgebra R K) (ExteriorAlgebra.ι R k)).rTensor
           (SymmetricAlgebra R V) ∘ₗ
           (Algebra.lmul R (ExteriorAlgebra R K) (ExteriorAlgebra.ι R k)).rTensor _ = 0 :=
         TensorProduct.ext' fun a b => by simp [← mul_assoc]
       have hcomm : (Algebra.lmul R (SymmetricAlgebra R V)
           (SymmetricAlgebra.ι R V (f k))).lTensor _ ∘ₗ
           (Algebra.lmul R (ExteriorAlgebra R K) (ExteriorAlgebra.ι R k)).rTensor _ =
           (Algebra.lmul R (ExteriorAlgebra R K) (ExteriorAlgebra.ι R k)).rTensor _ ∘ₗ
             (Algebra.lmul R (SymmetricAlgebra R V) (SymmetricAlgebra.ι R V (f k))).lTensor _ :=
         TensorProduct.ext' fun _ _ => rfl
       have hx := LinearMap.congr_fun hcomm x
       have hy := LinearMap.congr_fun hLL y
       simp only [LinearMap.comp_apply, LinearMap.zero_apply] at hx hy
       refine Prod.ext (LinearMap.congr_fun hLL x) ?_
       simp only [Module.End.mul_apply, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.prod_apply,
         Function.prod_apply, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.fst_apply,
         LinearMap.snd_apply, LinearMap.zero_apply, Prod.snd_zero]
       rw [hx, map_sub, hy, sub_zero, sub_self]⟩

theorem koszulBlockHom_fst (f : K →ₗ[R] V) (ω : ExteriorAlgebra R K)
    (x y : ExteriorAlgebra R K ⊗[R] SymmetricAlgebra R V) :
    (koszulBlockHom R f ω (x, y)).1 =
      (LinearMap.mulLeft R ω).rTensor (SymmetricAlgebra R V) x := by
  induction ω using ExteriorAlgebra.induction generalizing x y with
  | algebraMap r =>
    have h : (LinearMap.mulLeft R (algebraMap R (ExteriorAlgebra R K) r)).rTensor
        (SymmetricAlgebra R V) = r • LinearMap.id :=
      TensorProduct.ext' fun u v => by
        simp [Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul']
    simpa [Algebra.algebraMap_eq_smul_one] using (LinearMap.congr_fun h x).symm
  | ι k => simp [koszulBlockHom]; rfl
  | mul a b ha hb =>
    simp only [map_mul, Module.End.mul_apply, ha, hb]
    exact LinearMap.congr_fun (TensorProduct.ext' fun u v => by simp :
      (LinearMap.mulLeft R a).rTensor _ ∘ₗ (LinearMap.mulLeft R b).rTensor _ =
        (LinearMap.mulLeft R (a * b)).rTensor (SymmetricAlgebra R V)) x
  | add a b ha hb =>
    simp only [map_add, LinearMap.add_apply, Prod.fst_add, ha, hb]
    exact LinearMap.congr_fun
      (TensorProduct.ext' fun u v => by simp [add_mul, TensorProduct.add_tmul] :
        (LinearMap.mulLeft R a).rTensor _ + (LinearMap.mulLeft R b).rTensor _ =
          (LinearMap.mulLeft R (a + b)).rTensor (SymmetricAlgebra R V)) x

/-- Ungraded Koszul differential on `⋀ K ⊗[R] S V` induced by `f : K →ₗ[R] V`. -/
noncomputable def koszulDiffAlg (f : K →ₗ[R] V) :
    ExteriorAlgebra R K ⊗[R] SymmetricAlgebra R V →ₗ[R]
      ExteriorAlgebra R K ⊗[R] SymmetricAlgebra R V :=
  TensorProduct.lift
    { toFun := fun ω =>
        { toFun := fun s => (koszulBlockHom R f ω (1 ⊗ₜ[R] s, 0)).2
          map_add' := fun s₁ s₂ => by
            rw [TensorProduct.tmul_add]
            simpa [Prod.mk_add_mk] using congrArg Prod.snd
              (map_add (koszulBlockHom R f ω) ((1 : ExteriorAlgebra R K) ⊗ₜ[R] s₁, 0)
                ((1 : ExteriorAlgebra R K) ⊗ₜ[R] s₂, 0))
          map_smul' := fun r s => by
            rw [TensorProduct.tmul_smul]
            simpa [Prod.smul_mk] using congrArg Prod.snd
              (map_smul (koszulBlockHom R f ω) r ((1 : ExteriorAlgebra R K) ⊗ₜ[R] s, 0)) }
      map_add' := fun ω₁ ω₂ => LinearMap.ext fun s => by simp
      map_smul' := fun r ω => LinearMap.ext fun s => by simp }

@[simp] theorem koszulDiffAlg_one_tmul (f : K →ₗ[R] V) (s : SymmetricAlgebra R V) :
    koszulDiffAlg R f (1 ⊗ₜ[R] s) = 0 := by simp [koszulDiffAlg]

@[simp] theorem koszulDiffAlg_algebraMap_tmul (f : K →ₗ[R] V) (r : R) (s : SymmetricAlgebra R V) :
    koszulDiffAlg R f (algebraMap R _ r ⊗ₜ[R] s) = 0 := by
  rw [Algebra.algebraMap_eq_smul_one, ← TensorProduct.smul_tmul', map_smul,
    koszulDiffAlg_one_tmul, smul_zero]

theorem koszulBlockHom_ι (f : K →ₗ[R] V) (k : K)
    (x y : ExteriorAlgebra R K ⊗[R] SymmetricAlgebra R V) :
    koszulBlockHom R f (ExteriorAlgebra.ι R k) (x, y) =
      ((LinearMap.mulLeft R (ExteriorAlgebra.ι R k)).rTensor _ x,
        (LinearMap.mulLeft R (SymmetricAlgebra.ι R V (f k))).lTensor _ x -
          (LinearMap.mulLeft R (ExteriorAlgebra.ι R k)).rTensor _ y) := by
  simp only [koszulBlockHom, ExteriorAlgebra.lift_ι_apply]; rfl

theorem koszulDiffAlg_mulLeft_tmul (f : K →ₗ[R] V) (k : K) (ω : ExteriorAlgebra R K)
    (s : SymmetricAlgebra R V) :
    koszulDiffAlg R f ((ExteriorAlgebra.ι R k * ω) ⊗ₜ[R] s) =
      ω ⊗ₜ[R] (SymmetricAlgebra.ι R V (f k) * s) -
        (LinearMap.mulLeft R (ExteriorAlgebra.ι R k)).rTensor (SymmetricAlgebra R V)
          (koszulDiffAlg R f (ω ⊗ₜ[R] s)) := by
  change (koszulBlockHom R f (ExteriorAlgebra.ι R k * ω) (1 ⊗ₜ[R] s, 0)).2 = _
  rw [map_mul, Module.End.mul_apply, koszulBlockHom_ι]
  have h1 : (koszulBlockHom R f ω (1 ⊗ₜ[R] s, 0)).1 = ω ⊗ₜ[R] s := by rw [koszulBlockHom_fst]; simp
  rw [h1]; rfl

theorem koszulDiffAlg_comp_mulLeft (f : K →ₗ[R] V) (k : K) :
    koszulDiffAlg R f ∘ₗ (LinearMap.mulLeft R (ExteriorAlgebra.ι R k)).rTensor _ =
      (LinearMap.mulLeft R (SymmetricAlgebra.ι R V (f k))).lTensor _ -
        (LinearMap.mulLeft R (ExteriorAlgebra.ι R k)).rTensor _ ∘ₗ koszulDiffAlg R f :=
  TensorProduct.ext' fun ω s => koszulDiffAlg_mulLeft_tmul R f k ω s

theorem koszulDiffAlg_mul_right (f : K →ₗ[R] V) (t : SymmetricAlgebra R V) :
    koszulDiffAlg R f ∘ₗ (LinearMap.mulRight R t).lTensor (ExteriorAlgebra R K) =
      (LinearMap.mulRight R t).lTensor (ExteriorAlgebra R K) ∘ₗ koszulDiffAlg R f := by
  let μ := (LinearMap.mulRight R t).lTensor (ExteriorAlgebra R K)
  have hblk : ∀ ω : ExteriorAlgebra R K, ∀ p,
      koszulBlockHom R f ω (μ p.1, μ p.2) =
        (μ (koszulBlockHom R f ω p).1, μ (koszulBlockHom R f ω p).2) := fun ω => by
    induction ω using ExteriorAlgebra.induction with
    | algebraMap r => intro ⟨x, y⟩; simp [Algebra.algebraMap_eq_smul_one]
    | ι k =>
      intro ⟨x, y⟩
      have hL := LinearMap.congr_fun (TensorProduct.ext' fun _ _ => rfl :
        (LinearMap.mulLeft R (ExteriorAlgebra.ι R k)).rTensor _ ∘ₗ μ =
          μ ∘ₗ (LinearMap.mulLeft R (ExteriorAlgebra.ι R k)).rTensor _)
      have hR := LinearMap.congr_fun (TensorProduct.ext' fun _ _ => by simp [μ, mul_assoc] :
        (LinearMap.mulLeft R (SymmetricAlgebra.ι R V (f k))).lTensor _ ∘ₗ μ =
          μ ∘ₗ (LinearMap.mulLeft R (SymmetricAlgebra.ι R V (f k))).lTensor _) x
      simp only [LinearMap.comp_apply] at hL hR
      rw [koszulBlockHom_ι, koszulBlockHom_ι]
      exact Prod.ext (hL x) (by rw [map_sub, hR, hL y])
    | mul a b ha hb => intro p; simp only [map_mul, Module.End.mul_apply, hb, ha]
    | add a b ha hb =>
      intro p
      simp only [map_add, LinearMap.add_apply, Prod.fst_add, Prod.snd_add, ha, hb, Prod.mk_add_mk]
  exact TensorProduct.ext' fun ω s => by
    simpa [koszulDiffAlg, μ] using congrArg Prod.snd (hblk ω (1 ⊗ₜ[R] s, 0))

theorem koszulDiffAlg_zero : koszulDiffAlg R (0 : K →ₗ[R] V) = 0 := by
  refine LinearMap.ext fun z => tensor_induction_mulLeft R
    (P := fun z => koszulDiffAlg R (0 : K →ₗ[R] V) z = 0)
    (by simp) (fun _ _ ha hb => by simp [ha, hb]) (fun _ _ => by simp)
    (fun k ω s ih => by
      rw [koszulDiffAlg_mulLeft_tmul, LinearMap.zero_apply, map_zero, zero_mul,
        TensorProduct.tmul_zero, ih, map_zero, sub_self]) z

theorem koszulDiffAlg_comp_self (f : K →ₗ[R] V) :
    koszulDiffAlg R f ∘ₗ koszulDiffAlg R f = 0 := by
  have hcomm (k : K) :
      (LinearMap.mulLeft R (SymmetricAlgebra.ι R V (f k))).lTensor (ExteriorAlgebra R K) =
      (LinearMap.mulRight R (SymmetricAlgebra.ι R V (f k))).lTensor (ExteriorAlgebra R K) :=
    TensorProduct.ext' fun _ _ => by simp [mul_comm]
  refine LinearMap.ext fun z => tensor_induction_mulLeft R
    (P := fun z => koszulDiffAlg R f (koszulDiffAlg R f z) = 0)
    (by simp) (fun _ _ ha hb => by simp [ha, hb]) (fun _ _ => by simp)
    (fun k ω s ih => by
      have h1 := LinearMap.congr_fun (koszulDiffAlg_comp_mulLeft R f k) (ω ⊗ₜ[R] s)
      have h2 := LinearMap.congr_fun (koszulDiffAlg_comp_mulLeft R f k)
        (koszulDiffAlg R f (ω ⊗ₜ[R] s))
      have hR := LinearMap.congr_fun
        (koszulDiffAlg_mul_right R f (SymmetricAlgebra.ι R V (f k))) (ω ⊗ₜ[R] s)
      simp only [LinearMap.comp_apply, LinearMap.sub_apply] at h1 h2 hR
      change koszulDiffAlg R f (koszulDiffAlg R f
        ((LinearMap.mulLeft R (ExteriorAlgebra.ι R k)).rTensor _ (ω ⊗ₜ[R] s))) = 0
      rw [h1, map_sub, hcomm k, hR, ← hcomm k, h2, ih, map_zero, sub_zero, sub_self]) z

section Graded

/-- Bidegree `(r, a)` inclusion `(⋀^r K) ⊗ S^a V →ₗ[R] ⋀ K ⊗ S V`. -/
noncomputable def koszulIncl (K V : Type*) [AddCommGroup K] [Module R K]
    [AddCommGroup V] [Module R V] (r a : ℕ) :
    (⋀[R]^r K) ⊗[R] ↥(TauCeti.SymmetricAlgebra.homogeneousSubmodule R V a) →ₗ[R]
      ExteriorAlgebra R K ⊗[R] SymmetricAlgebra R V :=
  TensorProduct.map (⋀[R]^r K).subtype
    (TauCeti.SymmetricAlgebra.homogeneousSubmodule R V a).subtype

/-- Bidegree `(r, a)` projection `⋀ K ⊗ S V →ₗ[R] (⋀^r K) ⊗ S^a V`. -/
noncomputable def koszulProj (K V : Type*) [AddCommGroup K] [Module R K]
    [AddCommGroup V] [Module R V] (r a : ℕ) :
    ExteriorAlgebra R K ⊗[R] SymmetricAlgebra R V →ₗ[R]
      (⋀[R]^r K) ⊗[R] ↥(TauCeti.SymmetricAlgebra.homogeneousSubmodule R V a) :=
  GradedAlgebra.projTensor (fun d => ⋀[R]^d K)
    (TauCeti.SymmetricAlgebra.homogeneousSubmodule R V) r a

@[simp] theorem koszulProj_comp_koszulIncl (r a : ℕ) :
    koszulProj R K V r a ∘ₗ koszulIncl R K V r a = LinearMap.id :=
  TensorProduct.ext' fun ω s => by simp [koszulProj, koszulIncl]

theorem koszulProj_koszulIncl_of_ne {r r' a a' : ℕ} (h : r ≠ r' ∨ a ≠ a') :
    koszulProj R K V r a ∘ₗ koszulIncl R K V r' a' = 0 :=
  TensorProduct.ext' fun ω s => by
    simp only [LinearMap.comp_apply, LinearMap.zero_apply, koszulProj, koszulIncl,
      TensorProduct.map_tmul, Submodule.coe_subtype, GradedAlgebra.projTensor_tmul]
    rcases h with hr | ha
    · rw [GradedAlgebra.projSub_of_mem_ne (ℳ := fun d => ⋀[R]^d K) ω.2 hr.symm,
        TensorProduct.zero_tmul]
    · rw [GradedAlgebra.projSub_of_mem_ne
        (ℳ := TauCeti.SymmetricAlgebra.homogeneousSubmodule R V) s.2 ha.symm,
        TensorProduct.tmul_zero]

theorem koszulDiffAlg_comp_incl_zero (f : K →ₗ[R] V) (a : ℕ) :
    koszulDiffAlg R f ∘ₗ koszulIncl R K V 0 a = 0 :=
  TensorProduct.ext' fun ω s => by
    have hω := (congrArg Subtype.val ((exteriorPower.zeroEquiv R K).symm_apply_apply ω)).symm
    simp only [exteriorPower.zeroEquiv_symm_apply, SetLike.val_smul,
      exteriorPower.ιMulti_apply_coe, ExteriorAlgebra.ιMulti_apply, List.ofFn_zero,
      List.prod_nil] at hω
    simp only [LinearMap.comp_apply, LinearMap.zero_apply, koszulIncl, TensorProduct.map_tmul,
      Submodule.coe_subtype]
    rw [hω, ← TensorProduct.smul_tmul', map_smul, koszulDiffAlg_one_tmul, smul_zero]

theorem exteriorMap_zero_of_mem_succ {K' : Type*} [AddCommGroup K'] [Module R K']
    {r : ℕ} {x : ExteriorAlgebra R K} (hx : x ∈ ⋀[R]^(r + 1) K) :
    ExteriorAlgebra.map (0 : K →ₗ[R] K') x = 0 :=
  GradedAlgebra.algHom_eq_zero_of_mem_succ (fun d => ⋀[R]^d K)
    (ExteriorAlgebra.exteriorPower_eq_pow_one R K) (ExteriorAlgebra.map 0)
    (fun _ hy => let ⟨_, hv⟩ := ExteriorAlgebra.exists_ι_of_mem_exteriorPower_one R hy
      hv ▸ by simp) hx

theorem symmetricMap_zero_of_mem_succ {V' : Type*} [AddCommGroup V'] [Module R V']
    {a : ℕ} {x : SymmetricAlgebra R V}
    (hx : x ∈ TauCeti.SymmetricAlgebra.homogeneousSubmodule R V (a + 1)) :
    SymmetricAlgebra.map R (0 : V →ₗ[R] V') x = 0 :=
  GradedAlgebra.algHom_eq_zero_of_mem_succ _
    (fun _ => by simp [TauCeti.SymmetricAlgebra.homogeneousSubmodule]) (SymmetricAlgebra.map R 0)
    (fun _ hy => by
      rw [TauCeti.SymmetricAlgebra.homogeneousSubmodule, pow_one] at hy
      obtain ⟨_, rfl⟩ := hy; simp) hx

theorem koszulZeroLeft_comp_incl_succ {V' : Type*} [AddCommGroup V'] [Module R V']
    (g : V →ₗ[R] V') (r a : ℕ) :
    TensorProduct.map (ExteriorAlgebra.map (0 : K →ₗ[R] K)).toLinearMap
        (SymmetricAlgebra.map R g).toLinearMap ∘ₗ koszulIncl R K V (r + 1) a = 0 :=
  TensorProduct.ext' fun ω s => by simp [koszulIncl, exteriorMap_zero_of_mem_succ R ω.2]

/-- Natural Koszul differential `(⋀^(r+1) K) ⊗ S^a V →ₗ[R] (⋀^r K) ⊗ S^(a+1) V`. -/
noncomputable def koszulDiff (f : K →ₗ[R] V) (r a : ℕ) :
    (⋀[R]^(r + 1) K) ⊗[R] ↥(TauCeti.SymmetricAlgebra.homogeneousSubmodule R V a) →ₗ[R]
      (⋀[R]^r K) ⊗[R] ↥(TauCeti.SymmetricAlgebra.homogeneousSubmodule R V (a + 1)) :=
  koszulProj R K V r (a + 1) ∘ₗ koszulDiffAlg R f ∘ₗ koszulIncl R K V (r + 1) a

theorem koszulIncl_comp_koszulDiff (f : K →ₗ[R] V) (r a : ℕ) :
    koszulIncl R K V r (a + 1) ∘ₗ koszulDiff R f r a =
      koszulDiffAlg R f ∘ₗ koszulIncl R K V (r + 1) a := by
  have hmem : ∀ (r : ℕ) (ω : ⋀[R]^(r + 1) K)
      (s : ↥(TauCeti.SymmetricAlgebra.homogeneousSubmodule R V a)),
      koszulDiffAlg R f (ω.1 ⊗ₜ[R] s.1) ∈ LinearMap.range (koszulIncl R K V r (a + 1)) := by
    intro r ω s
    induction r with
    | zero =>
      obtain ⟨k, hk⟩ := ExteriorAlgebra.exists_ι_of_mem_exteriorPower_one R ω.2
      rw [show ω.1 = ExteriorAlgebra.ι R k * 1 by rw [hk, mul_one], koszulDiffAlg_mulLeft_tmul,
        koszulDiffAlg_one_tmul, map_zero, sub_zero]
      exact ⟨⟨1, SetLike.one_mem_graded _⟩ ⊗ₜ[R]
        GradedAlgebra.mulLeftDeg (TauCeti.SymmetricAlgebra.homogeneousSubmodule R V)
          (by simp [TauCeti.SymmetricAlgebra.homogeneousSubmodule] :
            SymmetricAlgebra.ι R V (f k) ∈ _) a s, rfl⟩
    | succ r ih =>
      refine Submodule.mul_induction_on (by
          simpa [ExteriorAlgebra.exteriorPower_eq_pow_one, pow_succ'] using ω.2 :
            ω.1 ∈ (⋀[R]^1 K) * (⋀[R]^(r + 1) K))
        (fun x hx y hy => ?_)
        (fun u v hu hv => by rw [TensorProduct.add_tmul, map_add]; exact add_mem hu hv)
      obtain ⟨k, rfl⟩ := ExteriorAlgebra.exists_ι_of_mem_exteriorPower_one R hx
      rw [koszulDiffAlg_mulLeft_tmul]
      refine sub_mem
        ⟨⟨y, hy⟩ ⊗ₜ[R] GradedAlgebra.mulLeftDeg (TauCeti.SymmetricAlgebra.homogeneousSubmodule R V)
          (by simp [TauCeti.SymmetricAlgebra.homogeneousSubmodule] :
            SymmetricAlgebra.ι R V (f k) ∈ _) a s, rfl⟩ ?_
      obtain ⟨t, ht⟩ := ih ⟨y, hy⟩
      rw [← ht]
      exact ⟨(GradedAlgebra.mulLeftDeg (fun d => ⋀[R]^d K)
        (ExteriorAlgebra.ι_mem_exteriorPower_one R k) r).rTensor _ t,
        LinearMap.congr_fun (TensorProduct.ext' fun _ _ => rfl :
          koszulIncl R K V (r + 1) (a + 1) ∘ₗ (GradedAlgebra.mulLeftDeg (fun d => ⋀[R]^d K)
            (ExteriorAlgebra.ι_mem_exteriorPower_one R k) r).rTensor _ =
          (LinearMap.mulLeft R (ExteriorAlgebra.ι R k)).rTensor _ ∘ₗ
            koszulIncl R K V r (a + 1)) t⟩
  refine TensorProduct.ext' fun ω s => ?_
  obtain ⟨t, ht⟩ := hmem r ω s
  change koszulIncl R K V r (a + 1)
      (koszulProj R K V r (a + 1) (koszulDiffAlg R f (ω.1 ⊗ₜ[R] s.1))) =
    koszulDiffAlg R f (ω.1 ⊗ₜ[R] s.1)
  rw [← ht, ← LinearMap.comp_apply (f := koszulProj R K V r (a + 1)), koszulProj_comp_koszulIncl,
    LinearMap.id_apply]

theorem tensor_ext_graded {M : Type*} [AddCommGroup M] [Module R M]
    {g₁ g₂ : ExteriorAlgebra R K ⊗[R] SymmetricAlgebra R V →ₗ[R] M}
    (h : ∀ i j, g₁ ∘ₗ koszulIncl R K V i j = g₂ ∘ₗ koszulIncl R K V i j) : g₁ = g₂ := by
  refine TensorProduct.ext' fun ω s => ?_
  refine DirectSum.Decomposition.inductionOn (fun d => ⋀[R]^d K)
    (motive := fun ω => g₁ (ω ⊗ₜ[R] s) = g₂ (ω ⊗ₜ[R] s)) (by simp) (fun {i} ω => ?_)
    (fun u v hu hv => by simp [TensorProduct.add_tmul, hu, hv]) ω
  refine DirectSum.Decomposition.inductionOn
    (TauCeti.SymmetricAlgebra.homogeneousSubmodule R V)
    (motive := fun s => g₁ (ω.1 ⊗ₜ[R] s) = g₂ (ω.1 ⊗ₜ[R] s)) (by simp) (fun {j} s => ?_)
    (fun u v hu hv => by simp [TensorProduct.tmul_add, hu, hv]) s
  exact LinearMap.congr_fun (h i j) (ω ⊗ₜ[R] s)

theorem koszulProj_comp_koszulDiffAlg (f : K →ₗ[R] V) (r a : ℕ) :
    koszulProj R K V r (a + 1) ∘ₗ koszulDiffAlg R f =
      koszulDiff R f r a ∘ₗ koszulProj R K V (r + 1) a := by
  refine tensor_ext_graded R fun i j => ?_
  cases i with
  | zero =>
    rw [LinearMap.comp_assoc, koszulDiffAlg_comp_incl_zero, LinearMap.comp_assoc,
      koszulProj_koszulIncl_of_ne R (Or.inl (Nat.succ_ne_zero r))]
    simp
  | succ i =>
    rw [LinearMap.comp_assoc, ← koszulIncl_comp_koszulDiff]
    by_cases hij : i = r ∧ j = a
    · rcases hij with ⟨rfl, rfl⟩
      rw [← LinearMap.comp_assoc, koszulProj_comp_koszulIncl, LinearMap.id_comp,
        LinearMap.comp_assoc, koszulProj_comp_koszulIncl, LinearMap.comp_id]
    · rw [← LinearMap.comp_assoc, koszulProj_koszulIncl_of_ne R (by omega), LinearMap.zero_comp,
        LinearMap.comp_assoc, koszulProj_koszulIncl_of_ne R (by omega), LinearMap.comp_zero]

theorem koszulProj_zero_comp_koszulDiffAlg (f : K →ₗ[R] V) (r : ℕ) :
    koszulProj R K V r 0 ∘ₗ koszulDiffAlg R f = 0 := by
  refine tensor_ext_graded R fun i j => ?_
  cases i with
  | zero => rw [LinearMap.comp_assoc, koszulDiffAlg_comp_incl_zero]; simp
  | succ i =>
    rw [LinearMap.comp_assoc, ← koszulIncl_comp_koszulDiff, ← LinearMap.comp_assoc,
      koszulProj_koszulIncl_of_ne R (Or.inr (Nat.zero_ne_add_one j))]
    simp

theorem koszulDiff_comp_koszulDiff (f : K →ₗ[R] V) (r a : ℕ) :
    koszulDiff R f r (a + 1) ∘ₗ koszulDiff R f (r + 1) a = 0 := by
  rw [koszulDiff, LinearMap.comp_assoc, LinearMap.comp_assoc, koszulIncl_comp_koszulDiff,
    ← LinearMap.comp_assoc (koszulIncl R K V (r + 2) a), koszulDiffAlg_comp_self]
  simp

theorem koszulDiff_mul_right (f : K →ₗ[R] V) (r a b : ℕ)
    (t : ↥(TauCeti.SymmetricAlgebra.homogeneousSubmodule R V b))
    (x : (⋀[R]^(r + 1) K) ⊗[R] ↥(TauCeti.SymmetricAlgebra.homogeneousSubmodule R V a)) :
    koszulIncl R K V r (a + b + 1) (koszulDiff R f r (a + b)
        ((GradedAlgebra.mulRightDeg (TauCeti.SymmetricAlgebra.homogeneousSubmodule R V)
          t.2 a).lTensor (⋀[R]^(r + 1) K) x)) =
      (LinearMap.mulRight R t.1).lTensor (ExteriorAlgebra R K)
        (koszulIncl R K V r (a + 1) (koszulDiff R f r a x)) := by
  have h1 := LinearMap.congr_fun (koszulIncl_comp_koszulDiff R f r (a + b))
    ((GradedAlgebra.mulRightDeg _ t.2 a).lTensor (⋀[R]^(r + 1) K) x)
  have h2 := LinearMap.congr_fun (koszulIncl_comp_koszulDiff R f r a) x
  have h3 := LinearMap.congr_fun (koszulDiffAlg_mul_right R f t.1) (koszulIncl R K V (r + 1) a x)
  have h4 := LinearMap.congr_fun (TensorProduct.ext' fun _ _ => rfl :
    koszulIncl R K V (r + 1) (a + b) ∘ₗ
      (GradedAlgebra.mulRightDeg _ t.2 a).lTensor (⋀[R]^(r + 1) K) =
    (LinearMap.mulRight R t.1).lTensor (ExteriorAlgebra R K) ∘ₗ koszulIncl R K V (r + 1) a) x
  simp only [LinearMap.comp_apply] at h1 h2 h3 h4
  rw [h1, h4, h3, ← h2]

/-- Canonical top endpoint equivalence `(⋀^k K) ⊗ S^0 V ≃ₗ[R] ⋀^k K`. -/
noncomputable def koszulTopEquiv (K V : Type*) [AddCommGroup K] [Module R K]
    [AddCommGroup V] [Module R V] (k : ℕ) :
    (⋀[R]^k K) ⊗[R] ↥(TauCeti.SymmetricAlgebra.homogeneousSubmodule R V 0) ≃ₗ[R] ⋀[R]^k K :=
  ((TauCeti.SymmetricAlgebra.homogeneousSubmoduleZeroEquiv R V).lTensor (⋀[R]^k K)).trans
    (TensorProduct.rid R (⋀[R]^k K))

/-- Canonical bottom endpoint equivalence `(⋀^0 K) ⊗ S^k V ≃ₗ[R] S^k V`. -/
noncomputable def koszulBotEquiv (K V : Type*) [AddCommGroup K] [Module R K]
    [AddCommGroup V] [Module R V] (k : ℕ) :
    (⋀[R]^0 K) ⊗[R] ↥(TauCeti.SymmetricAlgebra.homogeneousSubmodule R V k) ≃ₗ[R]
      ↥(TauCeti.SymmetricAlgebra.homogeneousSubmodule R V k) :=
  ((exteriorPower.zeroEquiv R K).rTensor _).trans (TensorProduct.lid R _)

/-- Augmentation map `(⋀^0 K) ⊗ S^k V →ₗ[R] S^k W` induced by `π : V →ₗ[R] W`. -/
noncomputable def koszulAug (K : Type*) [AddCommGroup K] [Module R K]
    {V W : Type*} [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
    (π : V →ₗ[R] W) (k : ℕ) :
    (⋀[R]^0 K) ⊗[R] ↥(TauCeti.SymmetricAlgebra.homogeneousSubmodule R V k) →ₗ[R]
      ↥(TauCeti.SymmetricAlgebra.homogeneousSubmodule R W k) :=
  SymmetricAlgebra.mapDeg R π k ∘ₗ (koszulBotEquiv R K V k).toLinearMap

end Graded

section Naturality

variable {K' V' : Type*}
  [AddCommGroup K'] [Module R K'] [AddCommGroup V'] [Module R V']
  {f : K →ₗ[R] V} {f' : K' →ₗ[R] V'} {gK : K →ₗ[R] K'} {gV : V →ₗ[R] V'}

theorem koszulDiffAlg_naturality (h : gV ∘ₗ f = f' ∘ₗ gK) :
    TensorProduct.map (ExteriorAlgebra.map gK).toLinearMap
        (SymmetricAlgebra.map R gV).toLinearMap ∘ₗ koszulDiffAlg R f =
      koszulDiffAlg R f' ∘ₗ
        TensorProduct.map (ExteriorAlgebra.map gK).toLinearMap
          (SymmetricAlgebra.map R gV).toLinearMap := by
  let Φ := TensorProduct.map (ExteriorAlgebra.map gK).toLinearMap
    (SymmetricAlgebra.map R gV).toLinearMap
  have hL (k : K) :
      Φ ∘ₗ (LinearMap.mulLeft R (ExteriorAlgebra.ι R k)).rTensor _ =
        (LinearMap.mulLeft R (ExteriorAlgebra.ι R (gK k))).rTensor _ ∘ₗ Φ :=
    TensorProduct.ext' fun a b => by simp [Φ]
  refine LinearMap.ext fun z => tensor_induction_mulLeft R
    (P := fun z => Φ (koszulDiffAlg R f z) = koszulDiffAlg R f' (Φ z))
    (by simp) (fun _ _ ha hb => by simp [ha, hb]) (fun _ _ => by simp [Φ])
    (fun k ω s ih => by
      have hlhs := koszulDiffAlg_mulLeft_tmul R f k ω s
      have hrhs := koszulDiffAlg_mulLeft_tmul R f' (gK k) (ExteriorAlgebra.map gK ω)
        (SymmetricAlgebra.map R gV s)
      have hΦ : Φ ((ExteriorAlgebra.ι R k * ω) ⊗ₜ[R] s) =
          (ExteriorAlgebra.ι R (gK k) * ExteriorAlgebra.map gK ω) ⊗ₜ[R]
            SymmetricAlgebra.map R gV s := by simp [Φ]
      have hLk := LinearMap.congr_fun (hL k) (koszulDiffAlg R f (ω ⊗ₜ[R] s))
      rw [hΦ, hlhs, hrhs, map_sub, show Φ _ = _ from hLk, LinearMap.comp_apply, ih]
      simp [Φ, ← LinearMap.comp_apply (f := gV), h]) z

theorem koszulDiff_naturality (h : gV ∘ₗ f = f' ∘ₗ gK) (r a : ℕ) :
    TensorProduct.map (exteriorPower.map r gK) (SymmetricAlgebra.mapDeg R gV (a + 1)) ∘ₗ
        koszulDiff R f r a =
      koszulDiff R f' r a ∘ₗ
        TensorProduct.map (exteriorPower.map (r + 1) gK) (SymmetricAlgebra.mapDeg R gV a) := by
  have hP := GradedAlgebra.mapDeg_comp_projTensor
    (fun d => ⋀[R]^d K) (TauCeti.SymmetricAlgebra.homogeneousSubmodule R V)
    (fun d => ⋀[R]^d K') (TauCeti.SymmetricAlgebra.homogeneousSubmodule R V')
    (ExteriorAlgebra.map gK).toLinearMap (SymmetricAlgebra.map R gV).toLinearMap
    (fun _ _ hx => ExteriorAlgebra.map_mem_exteriorPower R gK _ hx)
    (SymmetricAlgebra.preservesGrading_map R gV) r (a + 1)
  rw [ExteriorAlgebra.mapDeg_eq_exteriorPower_map] at hP
  have hI : koszulIncl R K' V' (r + 1) a ∘ₗ
      TensorProduct.map (exteriorPower.map (r + 1) gK) (SymmetricAlgebra.mapDeg R gV a) =
      TensorProduct.map (ExteriorAlgebra.map gK).toLinearMap
        (SymmetricAlgebra.map R gV).toLinearMap ∘ₗ koszulIncl R K V (r + 1) a :=
    TensorProduct.ext' fun ω s => by
      simp only [LinearMap.comp_apply, koszulIncl, TensorProduct.map_tmul, Submodule.coe_subtype,
        exteriorPower.coe_map, AlgHom.toLinearMap_apply]
      rfl
  refine LinearMap.ext fun x => ?_
  have h1 := LinearMap.congr_fun hP (koszulDiffAlg R f (koszulIncl R K V (r + 1) a x))
  have h2 := LinearMap.congr_fun (koszulDiffAlg_naturality R h) (koszulIncl R K V (r + 1) a x)
  have h3 := LinearMap.congr_fun hI x
  simp only [koszulDiff, koszulProj, LinearMap.comp_apply] at h1 h2 h3 ⊢
  rw [h1, h2, ← h3]

end Naturality

end KoszulComplex
