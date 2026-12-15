/-
Copyright (c) 2026 Spin-Jordan Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ForMathlib.LinearAlgebra.End.HomologyNaturality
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

universe u v v₂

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
  exact res.mapRight (LinearEquiv.ofBijective eMap hbij) (LinearMap.ext fun x =>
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

/-- Two-object functoriality of `koszulKerFreeResolution` for any morphism
`φ : Module.End.ShortExact.Hom S₁ S₂` of split short exact sequences over `[CommRing R]`. -/
theorem koszulKerFreeResolution_hom {R : Type u} [CommRing R]
    {K₁ V₁ W₁ : Type v} [AddCommGroup K₁] [Module R K₁] [Module.Projective R K₁]
    [AddCommGroup V₁] [Module R V₁] [AddCommGroup W₁] [Module R W₁]
    {gK₁ : Module.End R K₁} {gV₁ : Module.End R V₁} {gW₁ : Module.End R W₁}
    {K₂ V₂ W₂ : Type v₂} [AddCommGroup K₂] [Module R K₂] [Module.Projective R K₂]
    [AddCommGroup V₂] [Module R V₂] [AddCommGroup W₂] [Module R W₂]
    {gK₂ : Module.End R K₂} {gV₂ : Module.End R V₂} {gW₂ : Module.End R W₂}
    {S₁ : Module.End.ShortExact gK₁ gV₁ gW₁} {S₂ : Module.End.ShortExact gK₂ gV₂ gW₂}
    (φ : Module.End.ShortExact.Hom S₁ S₂)
    {s₁ : W₁ →ₗ[R] V₁} (hsec₁ : S₁.q ∘ₗ s₁ = LinearMap.id)
    {s₂ : W₂ →ₗ[R] V₂} (hsec₂ : S₂.q ∘ₗ s₂ = LinearMap.id) {n m : ℕ}
    (hfree₁ : ∀ r, 1 ≤ r → r ≤ m →
      Module.End.IsFreeNilpotent (koszulEnd R gK₁ gV₁ r (m + 1 - r) - 1) n)
    (hfree₂ : ∀ r, 1 ≤ r → r ≤ m →
      Module.End.IsFreeNilpotent (koszulEnd R gK₂ gV₂ r (m + 1 - r) - 1) n) :
    Module.End.FreeResolution.Hom (exteriorPower.map (m + 1) φ.f_A)
      (koszulKerFreeResolution S₁ s₁ hsec₁ n m hfree₁)
      (koszulKerFreeResolution S₂ s₂ hsec₂ n m hfree₂)
      ((SymmetricAlgebra.mapDeg R φ.f_E (m + 1)).restrict fun x hx =>
        LinearMap.mem_ker.mpr <| by
          have h := LinearMap.congr_fun ((SymmetricAlgebra.mapDeg_comp R _ _ _).symm.trans
            ((congrArg (fun u => SymmetricAlgebra.mapDeg R u _) φ.comm_q).trans
              (SymmetricAlgebra.mapDeg_comp R _ _ _))) x
          simpa [LinearMap.mem_ker.mp hx] using h) := by
  let ψ (r a : ℕ) :=
    TensorProduct.map (exteriorPower.map r φ.f_A) (SymmetricAlgebra.mapDeg R φ.f_E a)
  have hψ_int : ∀ r a, ψ r a ∘ₗ (koszulEnd R gK₁ gV₁ r a - 1) =
      (koszulEnd R gK₂ gV₂ r a - 1) ∘ₗ ψ r a := fun r a =>
    Module.End.intertwine_sub_one_iff.mpr <| by
      simp only [ψ, koszulEnd, ← TensorProduct.map_comp, ← exteriorPower.map_comp,
        ← SymmetricAlgebra.mapDeg_comp, φ.intertwine_A, φ.intertwine_E]
  have hψ_diff : ∀ r t, koszulDiff R S₂.i r t ∘ₗ ψ (r + 1) t =
      ψ r (t + 1) ∘ₗ koszulDiff R S₁.i r t := fun r t =>
    (koszulDiff_naturality R φ.comm_i.symm r t).symm
  have hrange : ∀ t r (hrt : r + t = m),
      Module.End.FreeResolution.Hom (exteriorPower.map (m + 1) φ.f_A)
        (koszulRangeFreeResolution S₁ s₁ hsec₁ n m t r hrt fun r' h1 h2 => hfree₁ r' (by omega) h2)
        (koszulRangeFreeResolution S₂ s₂ hsec₂ n m t r hrt fun r' h1 h2 => hfree₂ r' (by omega) h2)
        ((ψ r (t + 1)).restrict fun _ ⟨x, hx⟩ =>
          hx ▸ ⟨ψ (r + 1) t x, LinearMap.congr_fun (hψ_diff r t) x⟩) := by
    intro t
    induction t with
    | zero =>
      intro r hrt
      obtain rfl : r = m := by omega
      refine .zero (LinearMap.ext fun ω => Subtype.ext ?_)
      change koszulDiff R S₂.i r 0 ((koszulTopEquiv R K₂ V₂ (r + 1)).symm
          (exteriorPower.map (r + 1) φ.f_A ω)) =
        ψ r 1 (koszulDiff R S₁.i r 0 ((koszulTopEquiv R K₁ V₁ (r + 1)).symm ω))
      rw [← LinearMap.comp_apply, ← hψ_diff]
      refine congrArg (koszulDiff R S₂.i r 0) ?_
      simp only [ψ, koszulTopEquiv, LinearEquiv.trans_symm, LinearEquiv.trans_apply,
        TensorProduct.rid_symm_apply, LinearEquiv.symm_lTensor, LinearEquiv.lTensor_tmul,
        TensorProduct.map_tmul]
      refine congrArg (_ ⊗ₜ[R] ·) (Subtype.ext ?_)
      change (1 : SymmetricAlgebra R V₂) = SymmetricAlgebra.map R φ.f_E 1
      exact (map_one _).symm
    | succ t ih =>
      intro r hrt
      dsimp only [koszulRangeFreeResolution]
      let fA := (ψ (r + 1) (t + 1)).restrict (p := LinearMap.range (koszulDiff R S₁.i (r + 1) t))
        (q := LinearMap.range (koszulDiff R S₂.i (r + 1) t)) fun _ ⟨x, hx⟩ =>
          hx ▸ ⟨ψ (r + 2) t x, LinearMap.congr_fun (hψ_diff (r + 1) t) x⟩
      let fB := (ψ r (t + 2)).restrict (p := LinearMap.range (koszulDiff R S₁.i r (t + 1)))
        (q := LinearMap.range (koszulDiff R S₂.i r (t + 1))) fun _ ⟨x, hx⟩ =>
          hx ▸ ⟨ψ (r + 1) (t + 1) x, LinearMap.congr_fun (hψ_diff r (t + 1)) x⟩
      change Module.End.FreeResolution.Hom _ (.succ _ _ _) (.succ _ _ _) fB
      refine .succ
        { f_A := fA, f_E := ψ (r + 1) (t + 1), f_B := fB
          intertwine_A := ?_, intertwine_E := hψ_int _ _, intertwine_B := ?_
          comm_i := LinearMap.ext fun _ => rfl
          comm_q := LinearMap.ext fun x => Subtype.ext (LinearMap.congr_fun (hψ_diff r (t + 1)) x) }
        (ih (r + 1) (by omega)) <;>
      exact LinearMap.ext fun x => Subtype.ext (LinearMap.congr_fun (hψ_int _ _) x.1)
  unfold koszulKerFreeResolution
  refine Module.End.FreeResolution.Hom.mapRight (hrange m 0 (Nat.zero_add m))
    (LinearMap.ext fun x => Subtype.ext ?_) (LinearMap.ext fun x => Subtype.ext <|
      LinearMap.congr_fun (Module.End.intertwine_sub_one_iff.mpr <|
        (SymmetricAlgebra.mapDeg_comp R φ.f_E gV₁ (m + 1)).symm.trans <|
          (congrArg (fun u => SymmetricAlgebra.mapDeg R u (m + 1)) φ.intertwine_E).trans
            (SymmetricAlgebra.mapDeg_comp R gV₂ φ.f_E (m + 1))) x.1)
  have hbot : (koszulBotEquiv R K₂ V₂ (m + 1)).toLinearMap ∘ₗ ψ 0 (m + 1) =
      SymmetricAlgebra.mapDeg R φ.f_E (m + 1) ∘ₗ (koszulBotEquiv R K₁ V₁ (m + 1)).toLinearMap :=
    TensorProduct.ext' fun ω s => by
      have h0 := LinearMap.congr_fun (exteriorPower.zeroEquiv_naturality φ.f_A) ω
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at h0
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, ψ, TensorProduct.map_tmul,
        koszulBotEquiv, LinearEquiv.trans_apply, LinearEquiv.rTensor_tmul,
        TensorProduct.lid_tmul, h0, map_smul]
  exact LinearMap.congr_fun hbot x.1

end KoszulComplex
