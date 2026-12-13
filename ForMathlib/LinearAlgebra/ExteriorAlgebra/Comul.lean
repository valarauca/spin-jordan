/-
Copyright (c) 2026 Spin-Jordan Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ForMathlib.RingTheory.GradedAlgebra.Contraction
import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis
import Mathlib.LinearAlgebra.ExteriorAlgebra.Product
import Mathlib.LinearAlgebra.ExteriorPower.Basis

/-!
# Signed Graded Comultiplication, Contraction, and All-Bidegree Injectivity for `ExteriorAlgebra`

Develops `ExteriorAlgebra.comul` (`ε = -1`) over `[CommRing R]`: graded commutativity, product
splittings (`prodLinearEquiv`, `prodHomogeneousEquiv`, `prodShear_tmul`), interior-product action
on `ιMulti_family`, and all-bidegree projective injectivity `comulProj_injective`.
-/

open scoped DirectSum TensorProduct GradedTensorProduct

namespace ExteriorAlgebra

section GradingAndComm
variable (R : Type*) [CommRing R]
  {M N : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

/-- Degree-`n` exterior power equals the `n`-th power of degree `1`. -/
theorem exteriorPower_eq_pow_one (M : Type*) [AddCommGroup M] [Module R M] (n : ℕ) :
    (⋀[R]^n M) = (⋀[R]^1 M) ^ n := by
  simp [exteriorPower, pow_one]

theorem ι_mem_exteriorPower_one (v : M) : ι R v ∈ ⋀[R]^1 M := by
  simp [exteriorPower]

theorem exists_ι_of_mem_exteriorPower_one {w : ExteriorAlgebra R M} (hw : w ∈ ⋀[R]^1 M) :
    ∃ v : M, ι R v = w := by
  simpa [exteriorPower] using hw

@[simp] theorem coe_oneEquiv_symm (v : M) :
    ((exteriorPower.oneEquiv R M).symm v : ExteriorAlgebra R M) = ι R v := by
  simp [exteriorPower.oneEquiv_symm_apply, exteriorPower.ιMulti_apply_coe, ιMulti_apply]

@[simp] theorem oneEquiv_ι (v : M) :
    exteriorPower.oneEquiv R M ⟨ι R v, ι_mem_exteriorPower_one R v⟩ = v :=
  (exteriorPower.oneEquiv R M).symm.injective <| Subtype.ext <| by simp

/-- Graded commutativity `x * y = (-1)^(i*j) • (y * x)` for `x ∈ ⋀^i M`, `y ∈ ⋀^j M`. -/
theorem gradedComm {i j : ℕ} {x y : ExteriorAlgebra R M}
    (hx : x ∈ ⋀[R]^i M) (hy : y ∈ ⋀[R]^j M) :
    x * y = (-1 : R) ^ (i * j) • (y * x) := by
  have h1 : ∀ {k : ℕ} {v : M} {z : ExteriorAlgebra R M}, z ∈ ⋀[R]^k M →
      ι R v * z = (-1 : R) ^ k • (z * ι R v) := fun {k v z} hz => by
    refine Submodule.pow_induction_on_left' (⋀[R]^1 M)
      (C := fun d w _ => ι R v * w = (-1 : R) ^ d • (w * ι R v))
      (fun r => by simp [Algebra.commutes])
      (fun _ _ _ _ _ ha hb => by rw [mul_add, add_mul, smul_add, ha, hb])
      (fun w hw d u _ ih => ?_) (exteriorPower_eq_pow_one R M k ▸ hz)
    obtain ⟨m, rfl⟩ := exists_ι_of_mem_exteriorPower_one R hw
    rw [← mul_assoc, eq_neg_of_add_eq_zero_left (ι_add_mul_swap v m), neg_mul, mul_assoc, ih,
      mul_smul_comm, pow_succ', neg_one_mul, neg_smul, mul_assoc]
  refine Submodule.pow_induction_on_left' (⋀[R]^1 M)
    (C := fun d w _ => w * y = (-1 : R) ^ (d * j) • (y * w))
    (fun r => by simp [Algebra.commutes])
    (fun _ _ _ _ _ ha hb => by rw [add_mul, mul_add, smul_add, ha, hb])
    (fun w hw d u _ ih => ?_) (exteriorPower_eq_pow_one R M i ▸ hx)
  obtain ⟨m, rfl⟩ := exists_ι_of_mem_exteriorPower_one R hw
  rw [mul_assoc, ih, mul_smul_comm, ← mul_assoc, h1 hy, smul_mul_assoc, smul_smul,
    ← pow_add, ← Nat.succ_mul, mul_assoc]

theorem map_mem_exteriorPower (f : M →ₗ[R] N) (d : ℕ) {x : ExteriorAlgebra R M}
    (hx : x ∈ ⋀[R]^d M) : map f x ∈ ⋀[R]^d N :=
  exteriorPower.coe_map f ⟨x, hx⟩ ▸ (exteriorPower.map d f ⟨x, hx⟩).2

theorem mapDeg_eq_exteriorPower_map (f : M →ₗ[R] N) (d : ℕ) :
    GradedAlgebra.mapDeg (fun i => ⋀[R]^i M) (fun i => ⋀[R]^i N) (map f).toLinearMap
      (fun _ _ hx => map_mem_exteriorPower R f _ hx) d = exteriorPower.map d f :=
  LinearMap.ext fun x => Subtype.ext (exteriorPower.coe_map f x).symm

end GradingAndComm

section ProductSplitting
variable (R : Type*) [CommRing R]
  (M N : Type*) [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

/-- Linear exponential splitting `⋀(M × N) ≃ₗ[R] ⋀M ⊗[R] ⋀N`. -/
noncomputable def prodLinearEquiv :
    ExteriorAlgebra R (M × N) ≃ₗ[R] ExteriorAlgebra R M ⊗[R] ExteriorAlgebra R N :=
  (prodEquivTensor R M N).toLinearEquiv.trans
    (GradedTensorProduct.of R (fun i => ⋀[R]^i M) (fun i => ⋀[R]^i N)).symm

@[simp] theorem prodLinearEquiv_symm_tmul (a : ExteriorAlgebra R M) (b : ExteriorAlgebra R N) :
    (prodLinearEquiv R M N).symm (a ⊗ₜ[R] b) =
      map (LinearMap.inl R M N) a * map (LinearMap.inr R M N) b :=
  prodEquivTensor_symm_tmul R M N a b

@[simp] theorem prodLinearEquiv_ι (x : M × N) :
    prodLinearEquiv R M N (ι R x) = ι R x.1 ⊗ₜ[R] 1 + 1 ⊗ₜ[R] ι R x.2 := by
  change (GradedTensorProduct.of R _ _).symm (prodEquivTensorForward R M N (ι R x)) = _
  rw [prodEquivTensorForward_ι_apply, map_add]
  exact congrArg₂ (· + ·) (LinearEquiv.symm_apply_apply _ (ι R x.1 ⊗ₜ[R] 1))
    (LinearEquiv.symm_apply_apply _ (1 ⊗ₜ[R] ι R x.2))

/-- Bundled graded multiplicative splitting `⋀(M × N) ≃ₗ[R] ⋀M ⊗[R] ⋀N`. -/
noncomputable def prodSplitting :
    GradedAlgebra.GradedProdSplitting (fun i => ⋀[R]^i M) (fun i => ⋀[R]^i N)
      (fun i => ⋀[R]^i (M × N)) where
  equiv := prodLinearEquiv R M N
  inl := map (LinearMap.inl R M N)
  inr := map (LinearMap.inr R M N)
  symm_tmul := prodLinearEquiv_symm_tmul R M N
  inl_preserves _ _ hx := map_mem_exteriorPower R _ _ hx
  inr_preserves _ _ hx := map_mem_exteriorPower R _ _ hx

theorem prodLinearEquiv_symm_mem (d₁ d₂ : ℕ) (x : ⋀[R]^d₁ M) (y : ⋀[R]^d₂ N) :
    (prodLinearEquiv R M N).symm (x.1 ⊗ₜ[R] y.1) ∈ ⋀[R]^(d₁ + d₂) (M × N) :=
  (prodSplitting R M N).symm_tmul_mem d₁ d₂ x y

/-- Graded exponential splitting `⋀^m(M × N) ≃ₗ[R] ⨁_{j ≤ m} ⋀^j M ⊗ ⋀^{m-j} N`. -/
noncomputable def prodHomogeneousEquiv (m : ℕ) :
    (⋀[R]^m (M × N)) ≃ₗ[R] ⨁ j : Fin (m + 1), (⋀[R]^j.1 M) ⊗[R] (⋀[R]^(m - j.1) N) :=
  (prodSplitting R M N).homogeneousEquiv m

section ProdNaturality
variable {M' N' : Type*} [AddCommGroup M'] [Module R M'] [AddCommGroup N'] [Module R N']

theorem prodLinearEquiv_naturality (f : M →ₗ[R] M') (g : N →ₗ[R] N') :
    (prodLinearEquiv R M' N').toLinearMap ∘ₗ (map (f.prodMap g)).toLinearMap =
      TensorProduct.map (map f).toLinearMap (map g).toLinearMap ∘ₗ
        (prodLinearEquiv R M N).toLinearMap :=
  (prodSplitting R M N).toProdSplitting.naturality (prodSplitting R M' N').toProdSplitting
    (by simp [prodSplitting, map_comp_map]) (by simp [prodSplitting, map_comp_map])

theorem prodHomogeneousEquiv_naturality (f : M →ₗ[R] M') (g : N →ₗ[R] N') (m : ℕ) :
    (prodHomogeneousEquiv R M' N' m).toLinearMap ∘ₗ exteriorPower.map m (f.prodMap g) =
      DirectSum.lmap (fun j : Fin (m + 1) =>
          TensorProduct.map (exteriorPower.map j.1 f) (exteriorPower.map (m - j.1) g)) ∘ₗ
        (prodHomogeneousEquiv R M N m).toLinearMap := by
  have h := (prodSplitting R M N).homogeneousEquiv_naturality (prodSplitting R M' N')
    (F := map f) (G := map g) (H := map (f.prodMap g))
    (hF := fun _ _ hx => map_mem_exteriorPower R f _ hx)
    (hG := fun _ _ hx => map_mem_exteriorPower R g _ hx)
    (hH := fun _ _ hx => map_mem_exteriorPower R (f.prodMap g) _ hx)
    (by simp [prodSplitting, map_comp_map]) (by simp [prodSplitting, map_comp_map]) m
  simpa only [prodHomogeneousEquiv, mapDeg_eq_exteriorPower_map] using h

end ProdNaturality
end ProductSplitting

section SignedComul
variable (R : Type*) [CommRing R] (M : Type*) [AddCommGroup M] [Module R M]

/-- Graded-algebra comultiplication `⋀M →ₐ[R] ⋀M ᵍ⊗[R] ⋀M` induced by the diagonal map. -/
noncomputable def comulAlgHom :
    ExteriorAlgebra R M →ₐ[R] GradedTensorProduct R (fun i => ⋀[R]^i M) (fun i => ⋀[R]^i M) :=
  (prodEquivTensor R M M).toAlgHom.comp (map (LinearMap.prod LinearMap.id LinearMap.id))

/-- Linear comultiplication `⋀M →ₗ[R] ⋀M ⊗[R] ⋀M`. -/
noncomputable def comul :
    ExteriorAlgebra R M →ₗ[R] ExteriorAlgebra R M ⊗[R] ExteriorAlgebra R M :=
  (GradedTensorProduct.of R (fun i => ⋀[R]^i M) (fun i => ⋀[R]^i M)).symm.toLinearMap.comp
    (comulAlgHom R M).toLinearMap

@[simp] theorem comul_ι (v : M) : comul R M (ι R v) = ι R v ⊗ₜ[R] 1 + 1 ⊗ₜ[R] ι R v := by
  change prodLinearEquiv R M M (map (LinearMap.prod LinearMap.id LinearMap.id) (ι R v)) = _
  simp

@[simp] theorem comul_algebraMap (r : R) :
    comul R M (algebraMap R _ r) = algebraMap R _ r ⊗ₜ[R] 1 := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul, ← TensorProduct.smul_tmul']
  refine congrArg (r • ·) ?_
  change (GradedTensorProduct.of R _ _).symm (comulAlgHom R M 1) = 1 ⊗ₜ[R] 1
  rw [map_one]
  exact LinearEquiv.symm_apply_apply (GradedTensorProduct.of R _ _) (1 ⊗ₜ[R] 1)

/-- `ExteriorAlgebra R M` is `(-1)`-signed primitively generated in degree `1`. -/
theorem isSignedPrimitivelyGenerated :
    GradedAlgebra.IsSignedPrimitivelyGenerated (fun i => ⋀[R]^i M) (comul R M) (-1 : R) where
  gen := exteriorPower_eq_pow_one R M
  comul_algebraMap := comul_algebraMap R M
  eps_sq := by norm_num
  gradedComm := fun hx hy => gradedComm R hx hy
  projTensor_mul_left := fun {y} hy u a b => by
    let e := GradedTensorProduct.of R (fun i => ⋀[R]^i M) (fun i => ⋀[R]^i M)
    have hy1 : comulAlgHom R M y = y ᵍ⊗ₜ[R] 1 + 1 ᵍ⊗ₜ[R] y := by
      obtain ⟨v, rfl⟩ := exists_ι_of_mem_exteriorPower_one R hy
      exact e.symm.injective <| by
        rw [map_add]
        exact (comul_ι R M v).trans (congrArg₂ (· + ·)
          (LinearEquiv.symm_apply_apply e _).symm (LinearEquiv.symm_apply_apply e _).symm)
    let P (z : ExteriorAlgebra R M ⊗[R] ExteriorAlgebra R M) : Prop :=
      GradedAlgebra.projTensor (fun d => ⋀[R]^d M) (fun d => ⋀[R]^d M) a b
          (e.symm ((y ᵍ⊗ₜ[R] 1 + 1 ᵍ⊗ₜ[R] y) * e z)) =
        TensorProduct.map (GradedAlgebra.mulLeftShift (fun d => ⋀[R]^d M) hy a) LinearMap.id
          (GradedAlgebra.projTensor (fun d => ⋀[R]^d M) (fun d => ⋀[R]^d M) (a - 1) b z) +
        (-1 : R) ^ a • TensorProduct.map LinearMap.id
          (GradedAlgebra.mulLeftShift (fun d => ⋀[R]^d M) hy b)
          (GradedAlgebra.projTensor (fun d => ⋀[R]^d M) (fun d => ⋀[R]^d M) a (b - 1) z)
    have hadd {z₁ z₂} (h₁ : P z₁) (h₂ : P z₂) : P (z₁ + z₂) := by
      dsimp only [P] at h₁ h₂ ⊢
      rw [map_add e, mul_add, map_add, map_add, map_add, map_add, map_add, map_add, smul_add,
        h₁, h₂, add_add_add_comm]
    have hhom (i : ℕ) (p : ⋀[R]^i M) (q : ExteriorAlgebra R M) : P (p.1 ⊗ₜ[R] q) := by
      have hstep : e.symm ((y ᵍ⊗ₜ[R] 1 + 1 ᵍ⊗ₜ[R] y) * e (p.1 ⊗ₜ[R] q)) =
          (y * p.1) ⊗ₜ[R] q + (-1 : R) ^ i • (p.1 ⊗ₜ[R] (y * q)) := by
        have h2 := GradedTensorProduct.tmul_coe_mul_coe_tmul
          (fun d => ⋀[R]^d M) (fun d => ⋀[R]^d M) (1 : ExteriorAlgebra R M) (⟨y, hy⟩ : ⋀[R]^1 M) p q
        rw [one_mul, one_mul, Units.smul_def, Units.val_pow_eq_pow_val, Units.val_neg,
          Units.val_one, ← Int.cast_smul_eq_zsmul R, Int.cast_pow, Int.cast_neg, Int.cast_one] at h2
        change e.symm ((y ᵍ⊗ₜ[R] 1 + 1 ᵍ⊗ₜ[R] y) * (p.1 ᵍ⊗ₜ[R] q)) = _
        rw [add_mul, GradedTensorProduct.tmul_one_mul_coe_tmul
          (fun d : ℕ => ⋀[R]^d M) (fun d : ℕ => ⋀[R]^d M) y p q, h2, map_add, map_smul]
        exact congrArg₂ (· + ·) (LinearEquiv.symm_apply_apply e _)
          (congrArg ((-1 : R) ^ i • ·) (LinearEquiv.symm_apply_apply e _))
      dsimp only [P]
      rw [hstep, map_add, map_smul]
      congr 1
      · simp only [GradedAlgebra.projTensor_tmul, TensorProduct.map_tmul, LinearMap.id_apply]
        exact congrArg (· ⊗ₜ[R] _) (LinearMap.congr_fun
          (GradedAlgebra.projSub_comp_mulLeft (fun d => ⋀[R]^d M) hy a) p.1)
      · simp only [GradedAlgebra.projTensor_tmul, TensorProduct.map_tmul, LinearMap.id_apply]
        have hR := LinearMap.congr_fun
          (GradedAlgebra.projSub_comp_mulLeft (fun d => ⋀[R]^d M) hy b) q
        simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply] at hR
        rw [hR]
        by_cases hia : i = a
        · exact hia ▸ rfl
        · simp [DirectSum.of_eq_of_ne (β := fun d => ↥(⋀[R]^d M)) i a p (Ne.symm hia)]
    have hmul : ∀ z, P z := fun z =>
      TensorProduct.inductionOn z (fun p q =>
        DirectSum.Decomposition.inductionOn (fun d => ⋀[R]^d M) (motive := fun p => P (p ⊗ₜ[R] q))
          (by simp [P]) (fun {i} p => hhom i p q)
          (fun p₁ p₂ h₁ h₂ => (TensorProduct.add_tmul (R := R) p₁ p₂ q).symm ▸ hadd h₁ h₂) p)
        (fun _ _ => hadd)
    have hc : comul R M (y * u) = e.symm ((y ᵍ⊗ₜ[R] 1 + 1 ᵍ⊗ₜ[R] y) * e (comul R M u)) := by
      change e.symm (comulAlgHom R M (y * u)) = e.symm (_ * e (e.symm (comulAlgHom R M u)))
      rw [map_mul, hy1, LinearEquiv.apply_symm_apply e]
    exact hc ▸ hmul (comul R M u)

theorem isGradedComulHom_map {N : Type*} [AddCommGroup N] [Module R N] (f : M →ₗ[R] N) :
    GradedAlgebra.IsGradedComulHom (fun i => ⋀[R]^i M) (fun i => ⋀[R]^i N)
      (comul R M) (comul R N) (map f) where
  preserves _ _ hx := map_mem_exteriorPower R f _ hx
  map_comul := LinearMap.ext fun x => by
    have hnat := LinearMap.congr_fun (prodLinearEquiv_naturality R M M f f)
      (map (LinearMap.prod LinearMap.id LinearMap.id) x)
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, AlgHom.toLinearMap_apply] at hnat
    have hdiag : (f.prodMap f).comp (LinearMap.prod .id .id) = (LinearMap.prod .id .id).comp f :=
      LinearMap.ext fun _ => rfl
    change TensorProduct.map (map f).toLinearMap (map f).toLinearMap
        (prodLinearEquiv R M M (map (LinearMap.prod .id .id) x)) =
      prodLinearEquiv R N N (map (LinearMap.prod .id .id) (map f x))
    rw [← hnat, ← AlgHom.comp_apply, map_comp_map, hdiag, ← map_comp_map, AlgHom.comp_apply]

/-- Shear-comultiplication formula for `ExteriorAlgebra`. -/
theorem prodShear_tmul (x y : ExteriorAlgebra R M) :
    prodLinearEquiv R M M (map (LinearMap.prodShear R M)
        ((prodLinearEquiv R M M).symm (x ⊗ₜ[R] y))) =
      LinearMap.lTensor (ExteriorAlgebra R M) (LinearMap.mulRight R y) (comul R M x) :=
  (prodSplitting R M M).toProdSplitting.prodShear_tmul (map (LinearMap.prodShear R M)) (comul R M)
    (fun a => by
      change prodLinearEquiv R M M (((map (LinearMap.prodShear R M)).comp (map (.inl R M M))) a) = _
      rw [map_comp_map, LinearMap.prodShear_comp_inl]
      rfl)
    (fun b => by
      change ((map (LinearMap.prodShear R M)).comp (map (.inr R M M))) b = _
      rw [map_comp_map, LinearMap.prodShear_comp_inr]
      rfl) x y

end SignedComul

section ContractionAndInjectivity
open _root_.GradedAlgebra
variable (R : Type*) [CommRing R] {M : Type*} [AddCommGroup M] [Module R M]

/-- Right contraction by `b.coord i` kills `ιMulti R k (b ∘ f)` when `i` is not in `range f`. -/
theorem contractRightMap_ιMulti_of_ne {I : Type*} (b : Module.Basis I R M) (i : I) :
    ∀ {k : ℕ} (f : Fin k → I), (∀ r, f r ≠ i) →
      contractRightMap (fun d => ⋀[R]^d M) (comul R M)
        (b.coord i ∘ₗ (exteriorPower.oneEquiv R M).toLinearMap) (ιMulti R k (b ∘ f)) = 0
  | 0, f, _ => by
    rw [show ιMulti R 0 (b ∘ f) = algebraMap R _ 1 by simp [ιMulti_apply]]
    exact (isSignedPrimitivelyGenerated R M).toIsSignedComulRec.contractRightMap_algebraMap _ 1
  | k + 1, f, hne => by
    have hsucc : ιMulti R (k + 1) (b ∘ f) = ι R (b (f 0)) * ιMulti R k (b ∘ f ∘ Fin.succ) := by
      simp [ιMulti_apply, Function.comp_def, Matrix.vecTail]
    have hv : ιMulti R k (b ∘ f ∘ Fin.succ) ∈ ⋀[R]^k M :=
      exteriorPower.ιMulti_apply_coe R k (b ∘ f ∘ Fin.succ) ▸
        (exteriorPower.ιMulti R k (b ∘ f ∘ Fin.succ)).2
    have hfirst : contractRightMap (fun d => ⋀[R]^d M) (comul R M)
        (b.coord i ∘ₗ (exteriorPower.oneEquiv R M).toLinearMap) (ι R (b (f 0))) = 0 := by
      rw [(isSignedPrimitivelyGenerated R M).toIsSignedComulRec.contractRightMap_deg_one _
        ⟨ι R (b (f 0)), ι_mem_exteriorPower_one R (b (f 0))⟩]
      simp [oneEquiv_ι, b.coord_apply, b.repr_self, (hne 0).symm]
    rw [hsucc, (isSignedPrimitivelyGenerated R M).contractRightMap_mul _ _ hv, hfirst, zero_mul,
      smul_zero, zero_add, contractRightMap_ιMulti_of_ne b i (f ∘ Fin.succ) (fun r => hne r.succ),
      mul_zero]

theorem contractRightMap_ιMulti_family_of_not_mem {I : Type*} [LinearOrder I]
    (b : Module.Basis I R M) (i : I) {k : ℕ} (s : Set.powersetCard I k) (hi : i ∉ s.1) :
    contractRightMap (fun d => ⋀[R]^d M) (comul R M)
      (b.coord i ∘ₗ (exteriorPower.oneEquiv R M).toLinearMap) (ιMulti_family R k b s) = 0 :=
  contractRightMap_ιMulti_of_ne R b i (Set.powersetCard.ofFinEmbEquiv.symm s) fun r hr =>
    hi (hr ▸ congrArg (fun f => f r) (Set.powersetCard.ofFinEmbEquiv_symm_apply s) ▸
      Finset.orderEmbOfFin_mem s.1 _ r)

theorem contractRightMap_ιMulti_family_of_mem {I : Type*} [LinearOrder I]
    (b : Module.Basis I R M) {i : I} {m : ℕ} (s : Set.powersetCard I (m + 1)) (hi : i ∈ s.1) :
    ∃ σ : ℤˣ, contractRightMap (fun d => ⋀[R]^d M) (comul R M)
        (b.coord i ∘ₗ (exteriorPower.oneEquiv R M).toLinearMap) (ιMulti_family R (m + 1) b s) =
      σ • ιMulti_family R m b ⟨s.1.erase i, Set.powersetCard.mem_iff.mpr
        (by simp [Finset.card_erase_of_mem hi, Set.powersetCard.mem_iff.mp s.2])⟩ := by
  let t : Set.powersetCard I m := ⟨s.1.erase i, Set.powersetCard.mem_iff.mpr
    (by simp [Finset.card_erase_of_mem hi, Set.powersetCard.mem_iff.mp s.2])⟩
  let sg : Set.powersetCard I 1 := Set.powersetCard.ofSingleton i
  have hdisj : Disjoint t.1 sg.1 := Finset.disjoint_singleton_right.mpr (Finset.notMem_erase i s.1)
  have hunion : Set.powersetCard.disjUnion hdisj = s := Subtype.ext <| by
    simp [Set.powersetCard.disjUnion, t, sg, Set.powersetCard.ofSingleton, Finset.insert_erase hi]
  have hsg : ιMulti_family R 1 b sg = ι R (b i) := by
    have h0 : (Set.powersetCard.ofFinEmbEquiv.symm sg) 0 = i := by
      simpa [sg, Set.powersetCard.ofSingleton] using (Set.powersetCard.ofFinEmbEquiv_symm_apply sg
        ▸ Finset.orderEmbOfFin_mem sg.1 _ 0 : (Set.powersetCard.ofFinEmbEquiv.symm sg) 0 ∈ sg.1)
    simp [ιMulti_family, ιMulti_apply, h0]
  have hmul := ιMulti_family_mul_of_disjoint R b t sg hdisj
  rw [hsg, hunion] at hmul
  set σ : ℤˣ := Equiv.Perm.sign (Set.powersetCard.permOfDisjoint hdisj)
  have hs_eq : ιMulti_family R (m + 1) b s = σ • (ιMulti_family R m b t * ι R (b i)) := by
    rw [hmul, smul_smul, Int.units_mul_self, one_smul]
  have hdi : contractRightMap (fun d => ⋀[R]^d M) (comul R M)
      (b.coord i ∘ₗ (exteriorPower.oneEquiv R M).toLinearMap) (ι R (b i)) = 1 := by
    rw [(isSignedPrimitivelyGenerated R M).toIsSignedComulRec.contractRightMap_deg_one _
      ⟨ι R (b i), ι_mem_exteriorPower_one R (b i)⟩]
    simp [oneEquiv_ι, b.coord_apply, b.repr_self]
  exact ⟨σ, by
    rw [hs_eq, Units.smul_def, map_zsmul, ← Units.smul_def,
      (isSignedPrimitivelyGenerated R M).contractRightMap_mul _ _
        (ι_mem_exteriorPower_one R (b i)), contractRightMap_ιMulti_family_of_not_mem R b i t
        (Finset.notMem_erase i s.1), zero_mul, smul_zero, zero_add, hdi, mul_one]⟩

/-- Degree-`(m + 1) → (m, 1)` comultiplication injectivity for any free module. -/
theorem comulProj_step_one_injective_of_basis {I : Type*} (b : Module.Basis I R M) (m : ℕ) :
    Function.Injective (comulProjOf (fun d => ⋀[R]^d M) (comul R M) (m + 1) m 1) := by
  classical
  let : LinearOrder I := linearOrderOfSTO WellOrderingRel
  let B := b.exteriorPower (m + 1)
  let Bm := b.exteriorPower m
  refine comulProjOf_step_one_injective_of_contractRight B Bm fun s₀ => ?_
  obtain ⟨i, hi⟩ : s₀.1.Nonempty :=
    Finset.card_pos.mp (by simp [Set.powersetCard.mem_iff.mp s₀.2])
  let φ : (⋀[R]^1 M) →ₗ[R] R := b.coord i ∘ₗ (exteriorPower.oneEquiv R M).toLinearMap
  let mkErase (s : Set.powersetCard I (m + 1)) (his : i ∈ s.1) : Set.powersetCard I m :=
    ⟨s.1.erase i, Set.powersetCard.mem_iff.mpr
      (by simp [Finset.card_erase_of_mem his, Set.powersetCard.mem_iff.mp s.2])⟩
  have hrec := (isSignedPrimitivelyGenerated R M).toIsSignedComulRec
  have hmem : ∀ (s : Set.powersetCard I (m + 1)) (his : i ∈ s.1), ∃ σ : ℤˣ,
      contractRight (fun d => ⋀[R]^d M) (comul R M) φ (m + 1) (B s) = σ • Bm (mkErase s his) :=
    fun s his => let ⟨σ, hσ⟩ := contractRightMap_ιMulti_family_of_mem R b s his
      ⟨σ, Subtype.ext <| by
        rw [hrec.coe_contractRight_eq_contractRightMap]
        simpa [B, Bm, exteriorPower.basis_apply, exteriorPower.ιMulti_family_apply_coe] using hσ⟩
  obtain ⟨σ₀, hσ₀⟩ := hmem s₀ hi
  refine ⟨φ, mkErase s₀ hi, (σ₀ : R), isUnit_iff_exists_inv.mpr ⟨(σ₀ : R), by
    rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]⟩,
    fun s => ?_⟩
  by_cases hss : s = s₀
  · subst hss
    simp [hσ₀, Units.smul_def, map_zsmul, zsmul_eq_mul]
  · simp only [hss, ↓reduceIte]
    by_cases his : i ∈ s.1
    · obtain ⟨σ, hσ⟩ := hmem s his
      have hts_ne : mkErase s his ≠ mkErase s₀ hi := fun h => hss <| Subtype.ext <| by
        rw [← Finset.insert_erase his, ← Finset.insert_erase hi]
        exact congrArg (insert i) (congrArg Subtype.val h)
      simp [hσ, Units.smul_def, map_zsmul, Finsupp.single_eq_of_ne hts_ne.symm]
    · have h0 : contractRight (fun d => ⋀[R]^d M) (comul R M) φ (m + 1) (B s) = 0 :=
        Subtype.ext <| by
          rw [hrec.coe_contractRight_eq_contractRightMap]
          simpa [B, exteriorPower.basis_apply, exteriorPower.ιMulti_family_apply_coe] using
            contractRightMap_ιMulti_family_of_not_mem R b i s his
      simp [h0]

/-- All-bidegree injectivity of exterior comultiplication for every projective `R`-module. -/
theorem comulProj_injective (M : Type*) [AddCommGroup M] [Module R M] [Module.Projective R M]
    (a b : ℕ) :
    Function.Injective (comulProjOf (fun d => ⋀[R]^d M) (comul R M) (a + b) a b) := by
  have : Module.Flat R (⋀[R]^1 M) := Module.Flat.of_linearEquiv (exteriorPower.oneEquiv R M)
  exact (isSignedPrimitivelyGenerated R M).toIsSignedComulRec.comulProjOf_injective_of_projective
    (M := M) (ℬ := fun d => ⋀[R]^d (M →₀ R)) (ΔB := comul R (M →₀ R))
    (fun f => map f) (fun g => map g) (fun f => isGradedComulHom_map R M f)
    (fun g _ _ hx => map_mem_exteriorPower R g _ hx)
    (fun f g hgf => by rw [map_comp_map, hgf, map_id])
    fun k _ _ => comulProj_step_one_injective_of_basis R
      (Finsupp.basisSingleOne : Module.Basis M R (M →₀ R)) k

theorem comulProj_sub_one_one_injective (M : Type*) [AddCommGroup M] [Module R M]
    [Module.Projective R M] {n : ℕ} (hn : 1 ≤ n) :
    Function.Injective (comulProjOf (fun d => ⋀[R]^d M) (comul R M) n (n - 1) 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  exact comulProj_injective R M m 1

end ContractionAndInjectivity

section BasisProj
variable (R : Type*) [CommRing R] {M : Type*} [AddCommGroup M] [Module R M]

@[simp] theorem basis_empty {I : Type*} [LinearOrder I] (b : Module.Basis I R M) :
    b.ExteriorAlgebra ∅ = 1 := by
  rw [basis_apply]
  change ιMulti R 0 _ = 1
  simp [ιMulti_apply]

theorem ι_mul_basis_of_lt {I : Type*} [LinearOrder I] (b : Module.Basis I R M)
    {m : I} {s : Finset I} (hm : ∀ i ∈ s, m < i) :
    ι R (b m) * b.ExteriorAlgebra s = b.ExteriorAlgebra (insert m s) := by
  have hnot : m ∉ s := fun h => (hm m h).false
  have hcard : (insert m s).card = s.card + 1 := Finset.card_insert_of_notMem hnot
  let fs : Fin s.card → I := s.orderEmbOfFin rfl
  let fc : Fin (s.card + 1) → I := Fin.cons m fs
  have hstrict : StrictMono fc := fun i j =>
    Fin.cases
      (Fin.cases (fun h => absurd h (lt_irrefl _))
        fun j' _ => hm _ (Finset.orderEmbOfFin_mem s rfl j'))
      (fun i' => Fin.cases (fun h => absurd h (Fin.not_lt_zero _))
        fun j' h => (s.orderEmbOfFin rfl).strictMono (Fin.succ_lt_succ_iff.mp h)) i j
  have hmem : ∀ i : Fin (s.card + 1), fc i ∈ insert m s := fun i =>
    Fin.cases (Finset.mem_insert_self m s)
      (fun i' => Finset.mem_insert_of_mem (Finset.orderEmbOfFin_mem s rfl i')) i
  have hemb : fc = (insert m s).orderEmbOfFin hcard :=
    Finset.orderEmbOfFin_unique hcard hmem hstrict
  have hform : ∀ (t : Finset I) (n : ℕ) (ht : t.card = n),
      b.ExteriorAlgebra t = ιMulti R n (b ∘ t.orderEmbOfFin ht) := by
    intro t n ht
    cases ht
    rw [basis_apply]
    dsimp only [ιMulti_family]
    congr 1
  rw [hform s s.card rfl, hform (insert m s) (s.card + 1) hcard, ← hemb]
  simp [fc, fs, ιMulti_apply, Function.comp_def, Matrix.vecTail]

theorem map_proj_basis {I : Type*} [LinearOrder I] (b : Module.Basis I R M)
    (p : I → Prop) [DecidablePred p] (s : Finset I) :
    map (b.constr R fun i => if p i then b i else 0) (b.ExteriorAlgebra s) =
      if ∀ i ∈ s, p i then b.ExteriorAlgebra s else 0 := by
  induction s using Finset.induction_on_min with
  | empty => simp
  | insert m s hm ih =>
    rw [← ι_mul_basis_of_lt R b hm, map_mul, ih]
    have hι : map (b.constr R fun i => if p i then b i else 0) (ι R (b m)) =
        ι R (if p m then b m else 0) := by simp
    rw [hι]
    by_cases hpm : p m <;> by_cases hps : ∀ i ∈ s, p i
    · simp [hpm, ι_mul_basis_of_lt R b hm]
    · simp [hpm, hps]
    · simp [hpm]
    · simp [hpm]

end BasisProj

end ExteriorAlgebra
