/-
Copyright (c) 2026 Spin-Jordan Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ForMathlib.LinearAlgebra.End.NilpotentHomology
import ForMathlib.LinearAlgebra.KoszulComplex.Homotopy

/-!
# Split-SES Koszul Exactness and Equivariant Free Resolutions

Builds on `ForMathlib.LinearAlgebra.KoszulComplex.{Differential,Homotopy}`:
* `SplitShortExact`: right-split short exact sequence `0 → K —i→ V —π→ W → 0` with section `s`.
* `exists_koszulSplitAlgHomotopy`, `koszulDiff_injective_zero`, `koszulDiff_exact`, and
  `koszulDiff_exact_aug`: exactness of the degree-`k` Koszul complex over any `[CommRing R]` and
  `[Module.Projective R K]` with no flatness or projectivity hypothesis on `W`.
* `koszulKerFreeResolution` and `koszulFreeResolution`: equivariant `FreeResolution` constructors
  (uniform at `k = 0`).
-/

open scoped TensorProduct

namespace KoszulComplex

universe u v

/-- A right-split short exact sequence `0 → K —i→ V —π→ W → 0` with section `s : W →ₗ[R] V`. -/
structure SplitShortExact (R K V W : Type*) [Ring R]
    [AddCommGroup K] [Module R K] [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W] where
  i : K →ₗ[R] V
  π : V →ₗ[R] W
  s : W →ₗ[R] V
  injective_i : Function.Injective i
  exact : Function.Exact i π
  π_comp_s : π ∘ₗ s = LinearMap.id

namespace SplitShortExact

variable {R K V W : Type*} [Ring R]
  [AddCommGroup K] [Module R K] [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]

theorem range_i_eq_ker_π (E : SplitShortExact R K V W) : LinearMap.range E.i = LinearMap.ker E.π :=
  (LinearMap.exact_iff.mp E.exact).symm

theorem surjective_π (E : SplitShortExact R K V W) : Function.Surjective E.π :=
  fun w => ⟨E.s w, LinearMap.congr_fun E.π_comp_s w⟩

/-- Canonical splitting `V ≃ₗ[R] K × W` of a right-split short exact sequence. -/
noncomputable def equiv (E : SplitShortExact R K V W) : V ≃ₗ[R] K × W :=
  LinearEquiv.ofSplitExact E.i E.π E.s E.injective_i E.range_i_eq_ker_π E.π_comp_s

theorem equiv_symm_comp_inl (E : SplitShortExact R K V W) :
    E.equiv.symm.toLinearMap ∘ₗ LinearMap.inl R K W = E.i := LinearMap.ext fun _ => by simp [equiv]

theorem equiv_symm_comp_inr (E : SplitShortExact R K V W) :
    E.equiv.symm.toLinearMap ∘ₗ LinearMap.inr R K W = E.s := LinearMap.ext fun _ => by simp [equiv]

@[simp] theorem π_comp_i (E : SplitShortExact R K V W) : E.π ∘ₗ E.i = 0 :=
  LinearMap.ext fun k => by
    have hk : E.i k ∈ LinearMap.ker E.π := E.range_i_eq_ker_π ▸ ⟨k, rfl⟩
    exact LinearMap.mem_ker.mp hk

end SplitShortExact

section SplitExactness

variable {R K V W : Type*} [CommRing R]
  [AddCommGroup K] [Module R K] [Module.Projective R K]
  [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]

/-- Split-SES contracting homotopy `d ∘ H + H ∘ d = id - (map 0 ⊗ map (s ∘ π))`, requiring no
flatness or projectivity hypothesis on `W`. -/
theorem exists_koszulSplitAlgHomotopy (E : SplitShortExact R K V W) :
    ∃ H, IsKoszulAlgHomotopy R E.i (E.s ∘ₗ E.π) H := by
  obtain ⟨HK, hHK⟩ := exists_koszulAlgHomotopy R K
  let ψ : (ExteriorAlgebra R K ⊗[R] SymmetricAlgebra R K) ⊗[R] SymmetricAlgebra R W ≃ₗ[R]
      ExteriorAlgebra R K ⊗[R] SymmetricAlgebra R V :=
    (TensorProduct.assoc R _ _ _).trans
      (((SymmetricAlgebra.prodEquiv R K W).symm.toLinearEquiv.trans
        (SymmetricAlgebra.mapEquiv R E.equiv.symm).toLinearEquiv).lTensor (ExteriorAlgebra R K))
  have ext3 : ∀ {f g : (ExteriorAlgebra R K ⊗[R] SymmetricAlgebra R K) ⊗[R] SymmetricAlgebra R W
      →ₗ[R] ExteriorAlgebra R K ⊗[R] SymmetricAlgebra R V},
      (∀ ω s t, f ((ω ⊗ₜ[R] s) ⊗ₜ[R] t) = g ((ω ⊗ₜ[R] s) ⊗ₜ[R] t)) → f = g := fun {f g} h =>
    TensorProduct.ext' fun z t =>
      LinearMap.congr_fun (TensorProduct.ext' fun ω s => h ω s t :
        f ∘ₗ (TensorProduct.mk R _ _).flip t = g ∘ₗ (TensorProduct.mk R _ _).flip t) z
  have hψ_tmul : ∀ ω s t, ψ ((ω ⊗ₜ[R] s) ⊗ₜ[R] t) =
      ω ⊗ₜ[R] (SymmetricAlgebra.map R E.i s * SymmetricAlgebra.map R E.s t) := fun ω s t => by
    simp only [ψ, LinearEquiv.trans_apply, TensorProduct.assoc_tmul, LinearEquiv.lTensor_tmul,
      AlgEquiv.toLinearEquiv_apply, SymmetricAlgebra.prodEquiv_symm_tmul,
      SymmetricAlgebra.mapEquiv_apply, map_mul]
    rw [← AlgHom.comp_apply, SymmetricAlgebra.map_comp_map, E.equiv_symm_comp_inl,
      ← AlgHom.comp_apply, SymmetricAlgebra.map_comp_map, E.equiv_symm_comp_inr]
  have hd : ψ.toLinearMap ∘ₗ (koszulDiffAlg R (LinearMap.id : K →ₗ[R] K)).rTensor _ =
      koszulDiffAlg R E.i ∘ₗ ψ.toLinearMap := ext3 fun ω s t => by
    have h1 := LinearMap.congr_fun
      (koszulDiffAlg_mul_right R E.i (SymmetricAlgebra.map R E.s t))
      (ω ⊗ₜ[R] SymmetricAlgebra.map R E.i s)
    have h2 := LinearMap.congr_fun (koszulDiffAlg_naturality R (f := LinearMap.id) (f' := E.i)
      (gK := LinearMap.id) (gV := E.i) rfl) (ω ⊗ₜ[R] s)
    have hψ_rhs : ∀ u, ψ (u ⊗ₜ[R] t) =
        (LinearMap.mulRight R (SymmetricAlgebra.map R E.s t)).lTensor (ExteriorAlgebra R K)
          (TensorProduct.map (ExteriorAlgebra.map LinearMap.id).toLinearMap
            (SymmetricAlgebra.map R E.i).toLinearMap u) := fun u =>
      LinearMap.congr_fun (TensorProduct.ext' fun a b => by simp [hψ_tmul] :
        ψ.toLinearMap ∘ₗ (TensorProduct.mk R _ _).flip t =
          (LinearMap.mulRight R (SymmetricAlgebra.map R E.s t)).lTensor (ExteriorAlgebra R K) ∘ₗ
            TensorProduct.map (ExteriorAlgebra.map LinearMap.id).toLinearMap
              (SymmetricAlgebra.map R E.i).toLinearMap) u
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.rTensor_tmul] at h1 h2 ⊢
    rw [hψ_rhs, hψ_tmul, h2, TensorProduct.map_tmul, AlgHom.toLinearMap_apply,
      ExteriorAlgebra.map_id, AlgHom.id_apply]
    exact h1.symm
  have hε : ψ.toLinearMap ∘ₗ
      (TensorProduct.map (ExteriorAlgebra.map (0 : K →ₗ[R] K)).toLinearMap
        (SymmetricAlgebra.map R (0 : K →ₗ[R] K)).toLinearMap).rTensor _ =
      TensorProduct.map (ExteriorAlgebra.map (0 : K →ₗ[R] K)).toLinearMap
        (SymmetricAlgebra.map R (E.s ∘ₗ E.π)).toLinearMap ∘ₗ ψ.toLinearMap := ext3 fun ω s t => by
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.rTensor_tmul,
      TensorProduct.map_tmul, AlgHom.toLinearMap_apply, hψ_tmul, map_mul]
    have hL : SymmetricAlgebra.map R E.i (SymmetricAlgebra.map R (0 : K →ₗ[R] K) s) =
        SymmetricAlgebra.map R (0 : K →ₗ[R] V) s := by
      rw [← AlgHom.comp_apply, SymmetricAlgebra.map_comp_map, LinearMap.comp_zero]
    have hR1 : SymmetricAlgebra.map R (E.s ∘ₗ E.π) (SymmetricAlgebra.map R E.i s) =
        SymmetricAlgebra.map R (0 : K →ₗ[R] V) s := by
      rw [← AlgHom.comp_apply, SymmetricAlgebra.map_comp_map, LinearMap.comp_assoc, E.π_comp_i,
        LinearMap.comp_zero]
    have hR2 : SymmetricAlgebra.map R (E.s ∘ₗ E.π) (SymmetricAlgebra.map R E.s t) =
        SymmetricAlgebra.map R E.s t := by
      rw [← AlgHom.comp_apply, SymmetricAlgebra.map_comp_map, LinearMap.comp_assoc, E.π_comp_s,
        LinearMap.comp_id]
    rw [hL, hR1, hR2]
  refine ⟨ψ.toLinearMap ∘ₗ HK.rTensor _ ∘ₗ ψ.symm.toLinearMap, LinearMap.ext fun x => ?_⟩
  have hdx := LinearMap.congr_fun hd (HK.rTensor _ (ψ.symm x))
  have hds := congrArg ψ.symm (LinearMap.congr_fun hd (ψ.symm x))
  have hεx := LinearMap.congr_fun hε (ψ.symm x)
  have hrx := congrArg ψ (LinearMap.congr_fun (by
    rw [← LinearMap.rTensor_comp, ← LinearMap.rTensor_comp, ← LinearMap.rTensor_add, hHK,
      LinearMap.rTensor_sub, LinearMap.rTensor_id] :
      (koszulDiffAlg R LinearMap.id).rTensor (SymmetricAlgebra R W) ∘ₗ HK.rTensor _ +
        HK.rTensor _ ∘ₗ (koszulDiffAlg R LinearMap.id).rTensor _ =
        LinearMap.id - (TensorProduct.map (ExteriorAlgebra.map (0 : K →ₗ[R] K)).toLinearMap
          (SymmetricAlgebra.map R (0 : K →ₗ[R] K)).toLinearMap).rTensor _) (ψ.symm x))
  simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.id_apply,
    LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply, LinearEquiv.apply_symm_apply, map_add,
    map_sub] at hdx hds hεx hrx ⊢
  rw [← hdx, ← hds, hrx, hεx]

theorem koszulDiff_injective_zero (E : SplitShortExact R K V W) (r : ℕ) :
    Function.Injective (koszulDiff R E.i r 0) := by
  obtain ⟨H, hH⟩ := exists_koszulSplitAlgHomotopy E
  refine (injective_iff_map_eq_zero _).mpr fun x hx => ?_
  have hd : koszulDiffAlg R E.i (koszulIncl R K V (r + 1) 0 x) = 0 := by
    simpa [hx] using (LinearMap.congr_fun (koszulIncl_comp_koszulDiff R E.i r 0) x).symm
  have hε := LinearMap.congr_fun (koszulZeroLeft_comp_incl_succ R (E.s ∘ₗ E.π) r 0) x
  have h1 := congrArg (koszulProj R K V (r + 1) 0)
    (LinearMap.congr_fun hH (koszulIncl R K V (r + 1) 0 x))
  have h0 := LinearMap.congr_fun (koszulProj_zero_comp_koszulDiffAlg R E.i (r + 1))
    (H (koszulIncl R K V (r + 1) 0 x))
  have hi := LinearMap.congr_fun (koszulProj_comp_koszulIncl R (K := K) (V := V) (r + 1) 0) x
  simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.id_apply,
    LinearMap.zero_apply, map_add, map_sub] at hε h1 h0 hi
  rw [hd, map_zero, map_zero, add_zero, h0, hε, map_zero, sub_zero, hi] at h1
  exact h1.symm

theorem koszulDiff_exact (E : SplitShortExact R K V W) (r a : ℕ) :
    Function.Exact (koszulDiff R E.i (r + 1) a) (koszulDiff R E.i r (a + 1)) := by
  obtain ⟨H, hH⟩ := exists_koszulSplitAlgHomotopy E
  intro x
  refine ⟨fun hx => ?_, fun ⟨y, hy⟩ => hy ▸
    LinearMap.congr_fun (koszulDiff_comp_koszulDiff R E.i r a) y⟩
  have hd : koszulDiffAlg R E.i (koszulIncl R K V (r + 1) (a + 1) x) = 0 := by
    simpa [hx] using (LinearMap.congr_fun (koszulIncl_comp_koszulDiff R E.i r (a + 1)) x).symm
  have hε := LinearMap.congr_fun (koszulZeroLeft_comp_incl_succ R (E.s ∘ₗ E.π) r (a + 1)) x
  have h1 := congrArg (koszulProj R K V (r + 1) (a + 1))
    (LinearMap.congr_fun hH (koszulIncl R K V (r + 1) (a + 1) x))
  have hp := LinearMap.congr_fun (koszulProj_comp_koszulDiffAlg R E.i (r + 1) a)
    (H (koszulIncl R K V (r + 1) (a + 1) x))
  have hi := LinearMap.congr_fun (koszulProj_comp_koszulIncl R (K := K) (V := V) (r + 1) (a + 1)) x
  simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.id_apply,
    LinearMap.zero_apply, map_add, map_sub] at hε h1 hp hi
  rw [hd, map_zero, map_zero, add_zero, hp, hε, map_zero, sub_zero, hi] at h1
  exact ⟨koszulProj R K V (r + 2) a (H (koszulIncl R K V (r + 1) (a + 1) x)), h1⟩

theorem koszulDiff_exact_aug (E : SplitShortExact R K V W) (a : ℕ) :
    Function.Exact (koszulDiff R E.i 0 a) (koszulAug R K E.π (a + 1)) := by
  obtain ⟨H, hH⟩ := exists_koszulSplitAlgHomotopy E
  have hε_eq : TensorProduct.map (ExteriorAlgebra.map (0 : K →ₗ[R] K)).toLinearMap
      (SymmetricAlgebra.map R (E.s ∘ₗ E.π)).toLinearMap ∘ₗ koszulIncl R K V 0 (a + 1) =
      koszulIncl R K V 0 (a + 1) ∘ₗ (koszulBotEquiv R K V (a + 1)).symm.toLinearMap ∘ₗ
        SymmetricAlgebra.mapDeg R E.s (a + 1) ∘ₗ koszulAug R K E.π (a + 1) :=
    TensorProduct.ext' fun ω s => by
      have h0 : ExteriorAlgebra.map (0 : K →ₗ[R] K) ω.1 = ω.1 :=
        GradedAlgebra.algHom_eq_self_of_mem_zero (fun d => ⋀[R]^d K)
          (by rw [ExteriorAlgebra.exteriorPower_eq_pow_one, pow_zero]) (ExteriorAlgebra.map 0) ω.2
      have h1 : ((exteriorPower.zeroEquiv R K).symm 1 : ExteriorAlgebra R K) = 1 := by
        simp [exteriorPower.zeroEquiv_symm_apply, exteriorPower.ιMulti_apply_coe,
          ExteriorAlgebra.ιMulti_apply]
      have hω := (congrArg Subtype.val ((exteriorPower.zeroEquiv R K).symm_apply_apply ω)).symm
      simp only [exteriorPower.zeroEquiv_symm_apply, SetLike.val_smul,
        exteriorPower.ιMulti_apply_coe, ExteriorAlgebra.ιMulti_apply, List.ofFn_zero,
        List.prod_nil] at hω
      have hbot : (koszulBotEquiv R K V (a + 1)) (ω ⊗ₜ[R] s) =
          (exteriorPower.zeroEquiv R K ω) • s := by
        simp [koszulBotEquiv, TensorProduct.lid_tmul]
      have hsymm : ∀ y, (koszulBotEquiv R K V (a + 1)).symm y =
          (exteriorPower.zeroEquiv R K).symm 1 ⊗ₜ[R] y := fun y => by
        simp [koszulBotEquiv]
      simp only [LinearMap.comp_apply, koszulIncl, TensorProduct.map_tmul, AlgHom.toLinearMap_apply,
        Submodule.coe_subtype, h0, koszulAug, LinearEquiv.coe_coe, hbot, hsymm, h1]
      rw [hω, ← TensorProduct.smul_tmul', ← TensorProduct.tmul_smul, map_smul, map_smul,
        SetLike.val_smul]
      congr 1
      change (exteriorPower.zeroEquiv R K ω) • SymmetricAlgebra.map R (E.s ∘ₗ E.π) s.1 =
        (exteriorPower.zeroEquiv R K ω) •
          SymmetricAlgebra.map R E.s (SymmetricAlgebra.map R E.π s.1)
      rw [← AlgHom.comp_apply, ← SymmetricAlgebra.map_comp_map]
  intro x
  constructor
  · intro hx
    have hd := LinearMap.congr_fun (koszulDiffAlg_comp_incl_zero R E.i (a + 1)) x
    have hε := LinearMap.congr_fun hε_eq x
    have h1 := congrArg (koszulProj R K V 0 (a + 1))
      (LinearMap.congr_fun hH (koszulIncl R K V 0 (a + 1) x))
    have hp := LinearMap.congr_fun (koszulProj_comp_koszulDiffAlg R E.i 0 a)
      (H (koszulIncl R K V 0 (a + 1) x))
    have hi := LinearMap.congr_fun (koszulProj_comp_koszulIncl R (K := K) (V := V) 0 (a + 1)) x
    simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.id_apply,
      LinearMap.zero_apply, map_add, map_sub, hx, map_zero] at hd hε h1 hp hi
    rw [hd, map_zero, map_zero, add_zero, hp, hε, map_zero, sub_zero, hi] at h1
    exact ⟨koszulProj R K V 1 a (H (koszulIncl R K V 0 (a + 1) x)), h1⟩
  · rintro ⟨y, rfl⟩
    have hnat := koszulDiffAlg_naturality R (f := E.i) (f' := (0 : K →ₗ[R] V))
      (gK := (0 : K →ₗ[R] K)) (gV := E.s ∘ₗ E.π) (by simp [LinearMap.comp_assoc, E.π_comp_i])
    have h0 := LinearMap.congr_fun hnat (koszulIncl R K V 1 a y)
    have hdi := LinearMap.congr_fun (koszulIncl_comp_koszulDiff R E.i 0 a) y
    have hε := LinearMap.congr_fun hε_eq (koszulDiff R E.i 0 a y)
    simp only [koszulDiffAlg_zero, LinearMap.comp_apply, LinearMap.zero_apply] at h0 hdi hε
    have hp := congrArg (koszulProj R K V 0 (a + 1)) (hε.symm.trans (hdi.symm ▸ h0))
    have hi := LinearMap.congr_fun (koszulProj_comp_koszulIncl R (K := K) (V := V) 0 (a + 1))
      ((koszulBotEquiv R K V (a + 1)).symm
        (SymmetricAlgebra.mapDeg R E.s (a + 1)
          (koszulAug R K E.π (a + 1) (koszulDiff R E.i 0 a y))))
    simp only [LinearMap.comp_apply, LinearMap.id_apply, map_zero, LinearEquiv.coe_coe] at hp hi
    have h2 : SymmetricAlgebra.mapDeg R E.s (a + 1)
        (koszulAug R K E.π (a + 1) (koszulDiff R E.i 0 a y)) = 0 :=
      (koszulBotEquiv R K V (a + 1)).symm.injective (by simpa [hi] using hp)
    have hsec : SymmetricAlgebra.mapDeg R E.π (a + 1) ∘ₗ SymmetricAlgebra.mapDeg R E.s (a + 1) =
        LinearMap.id := by
      rw [← SymmetricAlgebra.mapDeg_comp, E.π_comp_s, SymmetricAlgebra.mapDeg_id]
    simpa [h2] using (LinearMap.congr_fun hsec
      (koszulAug R K E.π (a + 1) (koszulDiff R E.i 0 a y))).symm

end SplitExactness

section FreeResolutions

/-- Induced tensor endomorphism `(⋀^r gK) ⊗ S^a(gV)` on Koszul terms. -/
noncomputable abbrev koszulEnd (R : Type*) [CommRing R] {K V : Type*}
    [AddCommGroup K] [Module R K] [AddCommGroup V] [Module R V]
    (gK : Module.End R K) (gV : Module.End R V) (r a : ℕ) :
    Module.End R ((⋀[R]^r K) ⊗[R] ↥(TauCeti.SymmetricAlgebra.homogeneousSubmodule R V a)) :=
  TensorProduct.map (exteriorPower.map r gK) (SymmetricAlgebra.mapDeg R gV a)

/-- Transport the right endpoint of a `FreeResolution` along an intertwining equivalence. -/
noncomputable def freeResolutionMapRight {R : Type u} [Ring R] {n m : ℕ} {A B B' : Type v}
    [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B] [AddCommGroup B'] [Module R B']
    {N_A : Module.End R A} {N_B : Module.End R B} {N_B' : Module.End R B'}
    (res : Module.End.FreeResolution n m N_A N_B) (e : B ≃ₗ[R] B')
    (he : e.toLinearMap ∘ₗ N_B = N_B' ∘ₗ e.toLinearMap) :
    Module.End.FreeResolution n m N_A N_B' := by
  cases res with
  | zero e₀ he₀ =>
    exact .zero (e₀.trans e) (by
      change (e.toLinearMap ∘ₗ e₀.toLinearMap) ∘ₗ N_A = N_B' ∘ₗ (e.toLinearMap ∘ₗ e₀.toLinearMap)
      rw [LinearMap.comp_assoc, he₀, ← LinearMap.comp_assoc, he, LinearMap.comp_assoc])
  | succ tail step hF =>
    exact .succ tail
      { i := step.i, q := e.toLinearMap ∘ₗ step.q, injective_i := step.injective_i,
        surjective_q := e.surjective.comp step.surjective_q,
        exact := fun x => by
          simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, map_eq_zero_iff e e.injective]
          exact step.exact x
        intertwine_i := step.intertwine_i,
        intertwine_q := by
          rw [LinearMap.comp_assoc, step.intertwine_q, ← LinearMap.comp_assoc, he,
            LinearMap.comp_assoc] } hF

theorem exteriorPower_map_zero_eq_id {R K : Type*} [CommRing R] [AddCommGroup K] [Module R K]
    (g : Module.End R K) : exteriorPower.map 0 g = LinearMap.id :=
  LinearMap.ext fun x => Subtype.ext ((exteriorPower.coe_map g x).trans
    (GradedAlgebra.algHom_eq_self_of_mem_zero (fun d => ⋀[R]^d K)
      (by rw [ExteriorAlgebra.exteriorPower_eq_pow_one, pow_zero]) (ExteriorAlgebra.map g) x.2))

theorem symmetricAlgebra_mapDeg_zero_eq_id {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    (g : Module.End R V) : SymmetricAlgebra.mapDeg R g 0 = LinearMap.id :=
  LinearMap.ext fun x => Subtype.ext (GradedAlgebra.algHom_eq_self_of_mem_zero _
    (by simp [TauCeti.SymmetricAlgebra.homogeneousSubmodule]) (SymmetricAlgebra.map R g) x.2)

variable {R : Type u} [CommRing R] {K V W : Type v}
  [AddCommGroup K] [Module R K] [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
  {gK : Module.End R K} {gV : Module.End R V} {gW : Module.End R W}

theorem koszulEnd_sub_one_intertwine (S : Module.End.ShortExact gK gV gW) (r a : ℕ) :
    koszulDiff R S.i r a ∘ₗ (koszulEnd R gK gV (r + 1) a - 1) =
      (koszulEnd R gK gV r (a + 1) - 1) ∘ₗ koszulDiff R S.i r a := by
  simp only [LinearMap.comp_sub, LinearMap.sub_comp, Module.End.one_eq_id,
    LinearMap.comp_id, LinearMap.id_comp, koszulDiff_naturality R S.intertwine_i.symm]

theorem koszulBotEquiv_intertwine (k : ℕ) :
    (koszulBotEquiv R K V k).toLinearMap ∘ₗ (koszulEnd R gK gV 0 k - 1) =
      (SymmetricAlgebra.mapDeg R gV k - 1) ∘ₗ (koszulBotEquiv R K V k).toLinearMap :=
  TensorProduct.ext' fun ω s => by
    simp [koszulEnd, exteriorPower_map_zero_eq_id, koszulBotEquiv, TensorProduct.lid_tmul, smul_sub]

theorem symMapDeg_sub_one_intertwine (S : Module.End.ShortExact gK gV gW) (k : ℕ) :
    SymmetricAlgebra.mapDeg R S.q k ∘ₗ (SymmetricAlgebra.mapDeg R gV k - 1) =
      (SymmetricAlgebra.mapDeg R gW k - 1) ∘ₗ SymmetricAlgebra.mapDeg R S.q k := by
  simp only [LinearMap.comp_sub, LinearMap.sub_comp, Module.End.one_eq_id,
    LinearMap.comp_id, LinearMap.id_comp, ← SymmetricAlgebra.mapDeg_comp, S.intertwine_q]

variable [Module.Projective R K]

/-- Inductive `t`-step resolution of `range (koszulDiff R S.i r t)` (`r + t = m`). -/
noncomputable def koszulRangeFreeResolution (S : Module.End.ShortExact gK gV gW)
    (s : W →ₗ[R] V) (hsec : S.q ∘ₗ s = LinearMap.id) (n m t r : ℕ) (hrt : r + t = m)
    (hfree : ∀ r', r < r' → r' ≤ m →
      Module.End.IsFreeNilpotent (koszulEnd R gK gV r' (m + 1 - r') - 1) n) :
    Module.End.FreeResolution n t (exteriorPower.map (m + 1) gK - 1)
      ((koszulEnd R gK gV r (t + 1) - 1).restrict
        (p := LinearMap.range (koszulDiff R S.i r t)) fun _ ⟨x, hx⟩ =>
          hx ▸ ⟨(koszulEnd R gK gV (r + 1) t - 1) x,
            LinearMap.congr_fun (koszulEnd_sub_one_intertwine S r t) x⟩) := by
  induction t generalizing r with
  | zero =>
    rw [Nat.add_zero] at hrt
    subst hrt
    let E : SplitShortExact R K V W := ⟨S.i, S.q, s, S.injective_i, S.exact, hsec⟩
    let e := (koszulTopEquiv R K V (r + 1)).symm.trans
      (LinearEquiv.ofInjective (koszulDiff R S.i r 0) (koszulDiff_injective_zero E r))
    refine Module.End.FreeResolution.zero e (LinearMap.ext fun ω => Subtype.ext ?_)
    have h1 : (koszulEnd R gK gV (r + 1) 0 - 1) ((koszulTopEquiv R K V (r + 1)).symm ω) =
        (koszulTopEquiv R K V (r + 1)).symm ((exteriorPower.map (r + 1) gK - 1) ω) := by
      simp [koszulEnd, symmetricAlgebra_mapDeg_zero_eq_id, koszulTopEquiv, TensorProduct.sub_tmul]
    have h2 := LinearMap.congr_fun (koszulEnd_sub_one_intertwine S r 0)
      ((koszulTopEquiv R K V (r + 1)).symm ω)
    simpa [e] using (congrArg (koszulDiff R S.i r 0) h1.symm).trans h2
  | succ t ih =>
    let E : SplitShortExact R K V W := ⟨S.i, S.q, s, S.injective_i, S.exact, hsec⟩
    let tail := ih (r + 1) (by omega) (fun r' h1 h2 => hfree r' (by omega) h2)
    let f := koszulDiff R S.i r (t + 1)
    have hinv : ∀ r' t', ∀ x ∈ LinearMap.range (koszulDiff R S.i r' t'),
        (koszulEnd R gK gV r' (t' + 1) - 1) x ∈ LinearMap.range (koszulDiff R S.i r' t') :=
      fun r' t' _ ⟨x, hx⟩ => hx ▸ ⟨(koszulEnd R gK gV (r' + 1) t' - 1) x,
        LinearMap.congr_fun (koszulEnd_sub_one_intertwine S r' t') x⟩
    let hstep : Module.End.ShortExact
        ((koszulEnd R gK gV (r + 1) (t + 1) - 1).restrict (hinv (r + 1) t))
        (koszulEnd R gK gV (r + 1) (t + 1) - 1)
        ((koszulEnd R gK gV r (t + 2) - 1).restrict (hinv r (t + 1))) :=
      { i := (LinearMap.range (koszulDiff R S.i (r + 1) t)).subtype
        q := f.rangeRestrict, injective_i := Subtype.val_injective
        surjective_q := LinearMap.surjective_rangeRestrict f
        exact := fun x => by
          have hex : f x = 0 ↔ x ∈ Set.range (koszulDiff R S.i (r + 1) t) :=
            koszulDiff_exact E r t x
          rw [show f.rangeRestrict x = 0 ↔ f x = 0 from Subtype.ext_iff, hex]
          exact ⟨fun ⟨y, hy⟩ => ⟨⟨x, ⟨y, hy⟩⟩, rfl⟩, fun ⟨⟨_, y, hy⟩, h2⟩ => ⟨y, hy.trans h2⟩⟩
        intertwine_i := LinearMap.ext fun _ => rfl
        intertwine_q := LinearMap.ext fun x => Subtype.ext
          (LinearMap.congr_fun (koszulEnd_sub_one_intertwine S r (t + 1)) x) }
    have hF : Module.End.IsFreeNilpotent (koszulEnd R gK gV (r + 1) (t + 1) - 1) n := by
      have hr : m + 1 - (r + 1) = t + 1 := by omega
      exact hr ▸ hfree (r + 1) (Nat.lt_succ_self r) (by omega)
    exact Module.End.FreeResolution.succ tail hstep hF

/-- Truncated `m`-step `n`-free Koszul resolution `0 → ⋀^(m+1) K → … → ker (S^(m+1) S.q) → 0`. -/
noncomputable def koszulKerFreeResolution (S : Module.End.ShortExact gK gV gW)
    (s : W →ₗ[R] V) (hsec : S.q ∘ₗ s = LinearMap.id) (n m : ℕ)
    (hfree : ∀ r, 1 ≤ r → r ≤ m →
      Module.End.IsFreeNilpotent (koszulEnd R gK gV r (m + 1 - r) - 1) n) :
    Module.End.FreeResolution n m (exteriorPower.map (m + 1) gK - 1)
      ((SymmetricAlgebra.mapDeg R gV (m + 1) - 1).restrict
        (p := LinearMap.ker (SymmetricAlgebra.mapDeg R S.q (m + 1))) fun x hx =>
          LinearMap.mem_ker.mpr <| by
            simpa [LinearMap.mem_ker.mp hx] using
              LinearMap.congr_fun (symMapDeg_sub_one_intertwine S (m + 1)) x) := by
  let E : SplitShortExact R K V W := ⟨S.i, S.q, s, S.injective_i, S.exact, hsec⟩
  let res := koszulRangeFreeResolution S s hsec n m m 0 (Nat.zero_add m)
    (fun r h1 h2 => hfree r h1 h2)
  let eMap : ↥(LinearMap.range (koszulDiff R S.i 0 m)) →ₗ[R]
      ↥(LinearMap.ker (SymmetricAlgebra.mapDeg R S.q (m + 1))) :=
    ((koszulBotEquiv R K V (m + 1)).toLinearMap ∘ₗ
      (LinearMap.range (koszulDiff R S.i 0 m)).subtype).codRestrict _ fun ⟨_, y, hy⟩ =>
        LinearMap.mem_ker.mpr ((koszulDiff_exact_aug E m _).mpr ⟨y, hy⟩)
  have hbij : Function.Bijective eMap := ⟨fun _ _ h =>
    Subtype.ext ((koszulBotEquiv R K V (m + 1)).injective (congrArg Subtype.val h)),
    fun ⟨y, hy⟩ => by
      have haug : koszulAug R K S.q (m + 1) ((koszulBotEquiv R K V (m + 1)).symm y) = 0 := by
        simpa [koszulAug] using LinearMap.mem_ker.mp hy
      obtain ⟨x, hx⟩ := (koszulDiff_exact_aug E m _).mp haug
      have hx' : koszulDiff R S.i 0 m x = (koszulBotEquiv R K V (m + 1)).symm y := hx
      exact ⟨⟨koszulDiff R S.i 0 m x, ⟨x, rfl⟩⟩, Subtype.ext (by simp [eMap, hx'])⟩⟩
  exact freeResolutionMapRight res (LinearEquiv.ofBijective eMap hbij) (LinearMap.ext fun x =>
    Subtype.ext <| by
      simpa [eMap] using LinearMap.congr_fun (koszulBotEquiv_intertwine (gK := gK) (gV := gV)
        (m + 1)) x.1)

/-- Full `k`-step `n`-free Koszul resolution `0 → ⋀^k K → … → S^k V → S^k W → 0` (uniform at
`k = 0`). -/
noncomputable def koszulFreeResolution (S : Module.End.ShortExact gK gV gW)
    (s : W →ₗ[R] V) (hsec : S.q ∘ₗ s = LinearMap.id) (n : ℕ) :
    ∀ k, (∀ r, r < k → Module.End.IsFreeNilpotent (koszulEnd R gK gV r (k - r) - 1) n) →
      Module.End.FreeResolution n k
        (exteriorPower.map k gK - 1) (SymmetricAlgebra.mapDeg R gW k - 1)
  | 0, _ =>
    let e := (exteriorPower.zeroEquiv R K).trans
      (TauCeti.SymmetricAlgebra.homogeneousSubmoduleZeroEquiv R W).symm
    Module.End.FreeResolution.zero e (by
      simp [exteriorPower_map_zero_eq_id, symmetricAlgebra_mapDeg_zero_eq_id, Module.End.one_eq_id])
  | m + 1, hfree =>
    have hF0 : Module.End.IsFreeNilpotent (SymmetricAlgebra.mapDeg R gV (m + 1) - 1) n :=
      (Module.End.isFreeNilpotent_iff_of_equiv (koszulBotEquiv R K V (m + 1))
        (koszulBotEquiv_intertwine (m + 1))).mp (by simpa using hfree 0 (Nat.succ_pos m))
    Module.End.FreeResolution.succ
      (koszulKerFreeResolution S s hsec n m fun r h1 h2 => hfree r (by omega))
      (Module.End.ShortExact.ofKer (SymmetricAlgebra.mapDeg R S.q (m + 1))
        (SymmetricAlgebra.mapDeg_surjective R S.surjective_q (m + 1))
        (symMapDeg_sub_one_intertwine S (m + 1))) hF0

end FreeResolutions

end KoszulComplex

namespace Module.End

/-- Given surjective `π : E →ₗ[R] B` intertwining `N_E` with `N_B` and `Φ_B ∘ₗ π = Φ_E`, build
the canonical short exact sequence `0 → (ker π, N_E) → (ker Φ_E, N_E) → (ker Φ_B, N_B) → 0`. -/
def ShortExact.kerOfComp {R E B P : Type*} [Ring R]
    [AddCommGroup E] [Module R E] [AddCommGroup B] [Module R B] [AddCommGroup P] [Module R P]
    {N_E : Module.End R E} {N_B : Module.End R B}
    {π : E →ₗ[R] B} (hπ_surj : Function.Surjective π) (hπ_int : π ∘ₗ N_E = N_B ∘ₗ π)
    {Φ_E : E →ₗ[R] P} {Φ_B : B →ₗ[R] P} (hfac : Φ_B ∘ₗ π = Φ_E)
    {hE : ∀ x ∈ LinearMap.ker Φ_E, N_E x ∈ LinearMap.ker Φ_E}
    {hB : ∀ x ∈ LinearMap.ker Φ_B, N_B x ∈ LinearMap.ker Φ_B}
    {hK : ∀ x ∈ LinearMap.ker π, N_E x ∈ LinearMap.ker π} :
    ShortExact (N_E.restrict hK) (N_E.restrict hE) (N_B.restrict hB) where
  i := (LinearMap.ker π).subtype.codRestrict _ fun x => LinearMap.mem_ker.mpr <| by
    rw [← hfac, LinearMap.comp_apply, Submodule.coe_subtype, LinearMap.mem_ker.mp x.2, map_zero]
  q := (π ∘ₗ (LinearMap.ker Φ_E).subtype).codRestrict _ fun x => LinearMap.mem_ker.mpr <| by
    rw [LinearMap.comp_apply, Submodule.coe_subtype, ← LinearMap.comp_apply, hfac]
    exact LinearMap.mem_ker.mp x.2
  injective_i := fun _ _ h => Subtype.ext (by simpa using congrArg Subtype.val h)
  surjective_q := fun ⟨y, hy⟩ => by
    obtain ⟨x, rfl⟩ := hπ_surj y
    exact ⟨⟨x, LinearMap.mem_ker.mpr <| by
      rw [← hfac, LinearMap.comp_apply]; exact LinearMap.mem_ker.mp hy⟩, rfl⟩
  exact := fun ⟨x, _⟩ =>
    ⟨fun h0 => ⟨⟨x, LinearMap.mem_ker.mpr (congrArg Subtype.val h0)⟩, rfl⟩,
      fun ⟨⟨y, hy⟩, hxy⟩ => Subtype.ext <| by
        have hval : y = x := congrArg Subtype.val hxy
        subst hval
        exact LinearMap.mem_ker.mp hy⟩
  intertwine_i := LinearMap.ext fun _ => rfl
  intertwine_q := LinearMap.ext fun x => Subtype.ext (LinearMap.congr_fun hπ_int x.1)

end Module.End
