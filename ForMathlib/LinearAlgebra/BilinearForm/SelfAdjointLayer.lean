/-
Copyright (c) 2026 Spin-Jordan Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ForMathlib.LinearAlgebra.BilinearForm.AdjointOrthogonal
import ForMathlib.LinearAlgebra.End.Layer
import Mathlib.Algebra.Algebra.Bilinear

/-!
# Sesquilinear and Bilinear Pairings on Endomorphism Layers

This file constructs the computable unshifted pairing `LinearMap.layerPairing` on bigraded
endomorphism layers `Layer e a b × Layer e' b a` for any adjoint pair `(e, e')`, establishes
diagonal shift invariance, transports to `LinearMap.bottomLayerPairing` (and
`LinearMap.BilinForm.bottomLayer`), proves sharp ring-level nondegeneracy criteria, computable
radical-quotient identifications, symmetry/reflexivity/alternativity preservation, commuting
adjointness, unconditional chain-length witnesses, and associative/commutative Frobenius algebra
specializations via `(LinearMap.mul R A).compr₂ τ`.
-/

open LinearMap Module.End

/-! ### Bigraded Layer Pairing, Diagonal Invariance, and Bottom-Layer Specialization -/

section LayerPairings

variable {R M P : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup P] [Module R P] {I : R →+* R}

section Sesquilinear

variable (B : M →ₗ[R] M →ₛₗ[I] P) {e e' : Module.End R M} (he : B.IsAdjointPair B e e')
include he

/-- Computable unshifted pairing on bigraded endomorphism layers `Layer e a b × Layer e' b a`. -/
def LinearMap.layerPairing (a b : ℕ) : Layer e a b →ₗ[R] Layer e' b a →ₛₗ[I] P :=
  liftQ₂ _ _ (B.domRestrict₁₂ (ker (e ^ (a + 1)) ⊓ range (e ^ b))
      (ker (e' ^ (b + 1)) ⊓ range (e' ^ a)))
    (by
      rw [ker_domRestrict₁₂_eq]
      exact Submodule.comap_mono
        (Submodule.ker_pow_sup_range_pow_le_orthogonalBilin_flip he a b))
    (by
      rw [ker_flip_domRestrict₁₂_eq]
      exact Submodule.comap_mono
        (Submodule.ker_pow_sup_range_pow_le_orthogonalBilin he a b))

@[simp]
theorem LinearMap.layerPairing_mk (a b : ℕ)
    (x : ↥(ker (e ^ (a + 1)) ⊓ range (e ^ b))) (y : ↥(ker (e' ^ (b + 1)) ⊓ range (e' ^ a))) :
    B.layerPairing he a b (Submodule.Quotient.mk x) (Submodule.Quotient.mk y) = B x y :=
  rfl

theorem LinearMap.layerPairing_eq_zero_add {a b k : ℕ} (hk : a + b = k)
    (x : Layer e a b) (y : Layer e' b a) :
    B.layerPairing he a b x y =
      B.layerPairing he 0 k
        (Layer.equivOfAddEq e (by omega : a + b = 0 + k) x)
        (Layer.equivOfAddEq e' (by omega : b + a = k + 0) y) := by
  subst hk
  induction x using Submodule.Quotient.induction_on with | _ x =>
  induction y using Submodule.Quotient.induction_on with | _ y =>
  obtain ⟨u, hu⟩ := x
  obtain ⟨v, hv⟩ := y
  obtain ⟨w, hw⟩ := hv.2
  have hu' : (e ^ a) u ∈ ker (e ^ 1) ⊓ range (e ^ (a + b)) :=
    ⟨by simpa [pow_succ', Module.End.mul_apply] using hu.1,
     let ⟨z, hz⟩ := hu.2; ⟨z, by rw [← hz, ← Module.End.mul_apply, ← pow_add]⟩⟩
  have hw' : w ∈ ker (e' ^ (a + b + 1)) ⊓ range (e' ^ 0) :=
    ⟨mem_ker.mpr (by
      have h1 : a + b + 1 = b + 1 + a := by omega
      rw [h1, pow_add, Module.End.mul_apply, hw, mem_ker.mp hv.1]),
     ⟨w, rfl⟩⟩
  have hx_eq : Layer.equivOfAddEq e (by omega : a + b = 0 + (a + b))
      (Submodule.Quotient.mk ⟨u, hu⟩) = Submodule.Quotient.mk ⟨(e ^ a) u, hu'⟩ := by
    apply (Layer.shiftToBottom e 0 (a + b)).injective
    simp only [Layer.equivOfAddEq, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply,
      Layer.shiftToBottom_mk]
    exact congrArg Submodule.Quotient.mk (Subtype.ext (by simp))
  have hy_eq : Layer.equivOfAddEq e' (by omega : b + a = a + b + 0)
      (Submodule.Quotient.mk ⟨v, hv⟩) = Submodule.Quotient.mk ⟨w, hw'⟩ := by
    apply (Layer.shiftToBottom e' (a + b) 0).injective
    simp only [Layer.equivOfAddEq, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply,
      Layer.shiftToBottom_mk]
    exact congrArg Submodule.Quotient.mk (Subtype.ext (show (e' ^ b) v = (e' ^ (a + b)) w by
      rw [← hw, ← Module.End.mul_apply, ← pow_add, add_comm]))
  rw [hx_eq, hy_eq, layerPairing_mk, layerPairing_mk, he.pow a, hw]

section Diagonal

variable {a₁ b₁ a₂ b₂ : ℕ} (h : a₁ + b₁ = a₂ + b₂)

theorem LinearMap.layerPairing_equivOfAddEq (x : Layer e a₁ b₁) (y : Layer e' b₁ a₁) :
    B.layerPairing he a₂ b₂ (Layer.equivOfAddEq e h x)
      (Layer.equivOfAddEq e' (by omega : b₁ + a₁ = b₂ + a₂) y) = B.layerPairing he a₁ b₁ x y := by
  rw [layerPairing_eq_zero_add B he h.symm,
    layerPairing_eq_zero_add B he (a := a₁) (b := b₁) rfl]
  have hx : Layer.equivOfAddEq e (by omega : a₂ + b₂ = 0 + (a₁ + b₁)) (Layer.equivOfAddEq e h x) =
      Layer.equivOfAddEq e (by omega : a₁ + b₁ = 0 + (a₁ + b₁)) x :=
    LinearEquiv.congr_fun (Layer.equivOfAddEq_trans e h (by omega)) x
  have hy : Layer.equivOfAddEq e' (by omega : b₂ + a₂ = (a₁ + b₁) + 0)
        (Layer.equivOfAddEq e' (by omega : b₁ + a₁ = b₂ + a₂) y) =
      Layer.equivOfAddEq e' (by omega : b₁ + a₁ = (a₁ + b₁) + 0) y :=
    LinearEquiv.congr_fun
      (Layer.equivOfAddEq_trans e' (by omega : b₁ + a₁ = b₂ + a₂) (by omega)) y
  rw [hx, hy]

theorem LinearMap.layerPairing_comp_equivOfAddEq :
    ((B.layerPairing he a₂ b₂).comp (Layer.equivOfAddEq e h).toLinearMap).compl₂
        (Layer.equivOfAddEq e' (by omega : b₁ + a₁ = b₂ + a₂)).toLinearMap =
      B.layerPairing he a₁ b₁ :=
  LinearMap.ext₂ fun x y => layerPairing_equivOfAddEq B he h x y

end Diagonal

/-- Induced pairing on `BottomLayer e k × BottomLayer e' k`, transported from `layerPairing 0 k`. -/
noncomputable def LinearMap.bottomLayerPairing (k : ℕ) :
    BottomLayer e k →ₗ[R] BottomLayer e' k →ₛₗ[I] P :=
  ((B.layerPairing he 0 k).comp (Layer.equivBottomLayer e k).symm.toLinearMap).compl₂
    (Layer.shiftToBottom e' k 0).symm.toLinearMap

@[simp]
theorem LinearMap.bottomLayerPairing_mk_shift (k : ℕ) (x : ↥(ker e ⊓ range (e ^ k))) {y : M}
    (hy : y ∈ ker (e' ^ (k + 1))) (hy' : (e' ^ k) y ∈ ker e' ⊓ range (e' ^ k)) :
    B.bottomLayerPairing he k (Submodule.Quotient.mk x)
      (Submodule.Quotient.mk ⟨(e' ^ k) y, hy'⟩) = B x y := by
  obtain ⟨u, hu⟩ := x
  have hy0 : y ∈ ker (e' ^ (k + 1)) ⊓ range (e' ^ 0) := ⟨hy, ⟨y, rfl⟩⟩
  have hshift : (Layer.shiftToBottom e' k 0).symm (Submodule.Quotient.mk ⟨(e' ^ k) y, hy'⟩) =
      Submodule.Quotient.mk ⟨y, hy0⟩ :=
    (Layer.shiftToBottom e' k 0).symm_apply_eq.mpr rfl
  rw [bottomLayerPairing, compl₂_apply, comp_apply, LinearEquiv.coe_coe, LinearEquiv.coe_coe,
    hshift]
  rfl

@[simp]
theorem LinearMap.bottomLayerPairing_shiftToBottom (k : ℕ)
    (x : ↥(ker (e ^ (k + 1)) ⊓ range (e ^ 0))) (y : ↥(ker (e' ^ (k + 1)) ⊓ range (e' ^ 0))) :
    B.bottomLayerPairing he k (Layer.shiftToBottom e k 0 (Submodule.Quotient.mk x))
      (Layer.shiftToBottom e' k 0 (Submodule.Quotient.mk y)) = B ((e ^ k) x) y :=
  B.bottomLayerPairing_mk_shift he k _ y.2.1 _

@[simp]
theorem LinearMap.bottomLayerPairing_zero_mk
    (x : ↥(ker e ⊓ range (e ^ 0))) (y : ↥(ker e' ⊓ range (e' ^ 0))) :
    B.bottomLayerPairing he 0 (Submodule.Quotient.mk x) (Submodule.Quotient.mk y) = B x y :=
  B.bottomLayerPairing_mk_shift he 0 x (by simpa using y.2.1) y.2

theorem LinearMap.separatingLeft_layerPairing_iff (a b : ℕ) :
    (B.layerPairing he a b).SeparatingLeft ↔
      ker e ⊓ range (e ^ (a + b)) ⊓ (ker (e' ^ (a + b + 1))).orthogonalBilin B.flip ≤
        range (e ^ (a + b + 1)) := by
  rw [← B.layerPairing_comp_equivOfAddEq he (zero_add (a + b)).symm,
    separatingLeft_comp_compl₂_iff, layerPairing, separatingLeft_liftQ₂_domRestrict₁₂_iff]
  simp [Module.End.one_eq_id]

theorem LinearMap.separatingRight_layerPairing_iff (a b : ℕ) :
    (B.layerPairing he a b).SeparatingRight ↔
      ker e' ⊓ range (e' ^ (a + b)) ⊓ (ker (e ^ (a + b + 1))).orthogonalBilin B ≤
        range (e' ^ (a + b + 1)) := by
  rw [← B.layerPairing_comp_equivOfAddEq he (add_zero (a + b)).symm,
    separatingRight_comp_compl₂_iff, layerPairing, separatingRight_liftQ₂_domRestrict₁₂_iff]
  simp [Module.End.one_eq_id]

theorem LinearMap.separatingLeft_bottomLayerPairing_iff (k : ℕ) :
    (B.bottomLayerPairing he k).SeparatingLeft ↔
      ker e ⊓ range (e ^ k) ⊓ (ker (e' ^ (k + 1))).orthogonalBilin B.flip ≤
        range (e ^ (k + 1)) := by
  rw [bottomLayerPairing]
  simpa using (separatingLeft_comp_compl₂_iff _ _).trans (separatingLeft_layerPairing_iff B he 0 k)

theorem LinearMap.separatingRight_bottomLayerPairing_iff (k : ℕ) :
    (B.bottomLayerPairing he k).SeparatingRight ↔
      ker e' ⊓ range (e' ^ k) ⊓ (ker (e ^ (k + 1))).orthogonalBilin B ≤ range (e' ^ (k + 1)) := by
  rw [bottomLayerPairing]
  simpa using (separatingRight_comp_compl₂_iff _ _).trans
    (separatingRight_layerPairing_iff B he 0 k)

theorem LinearMap.nondegenerate_bottomLayerPairing_iff (k : ℕ) :
    (B.bottomLayerPairing he k).Nondegenerate ↔
      (ker e ⊓ range (e ^ k) ⊓ (ker (e' ^ (k + 1))).orthogonalBilin B.flip ≤
          range (e ^ (k + 1))) ∧
        (ker e' ⊓ range (e' ^ k) ⊓ (ker (e ^ (k + 1))).orthogonalBilin B ≤
          range (e' ^ (k + 1))) :=
  and_congr (separatingLeft_bottomLayerPairing_iff B he k)
    (separatingRight_bottomLayerPairing_iff B he k)

theorem LinearMap.nondegenerate_layerPairing_iff (a b : ℕ) :
    (B.layerPairing he a b).Nondegenerate ↔ (B.bottomLayerPairing he (a + b)).Nondegenerate := by
  rw [← B.layerPairing_comp_equivOfAddEq he (zero_add (a + b)).symm,
    nondegenerate_comp_compl₂_iff, bottomLayerPairing, nondegenerate_comp_compl₂_iff]

/-- Computable identification of `Layer e a b` with the radical quotient of `B.domRestrict₁₂`. -/
def LinearMap.layerEquivQuotKer (a b : ℕ) (hsep : (B.layerPairing he a b).SeparatingLeft) :
    Layer e a b ≃ₗ[R]
      ↥(ker (e ^ (a + 1)) ⊓ range (e ^ b)) ⧸
        ker (B.domRestrict₁₂ _ (ker (e' ^ (b + 1)) ⊓ range (e' ^ a))) :=
  quotEquivQuotKerDomRestrict₁₂ _ _ hsep

/-- Computable identification `BottomLayer e 0 ≃ₗ[R] ker e ⧸ ker (B.domRestrict₁₂)`. -/
def LinearMap.bottomLayerZeroEquivQuotKerRestrict
    (h : ker e ⊓ (ker e').orthogonalBilin B.flip ≤ range e) :
    BottomLayer e 0 ≃ₗ[R] ↥(ker e) ⧸ ker (B.domRestrict₁₂ (ker e) (ker e')) :=
  (Submodule.subquotientEquivOfEq (by simp [Module.End.one_eq_id]) (by
    simp only [pow_zero, zero_add, pow_one, Module.End.one_eq_id, range_id, inf_top_eq,
      inf_left_idem]
    exact le_antisymm
      (le_inf inf_le_left (inf_le_right.trans (Submodule.range_le_orthogonalBilin_flip_ker he)))
      (le_inf inf_le_left h))).trans
    (Submodule.quotEquivOfEq _ _ (ker_domRestrict₁₂_eq B (ker e) (ker e')).symm)

end Sesquilinear

theorem LinearMap.layerPairing_flip {B : M →ₗ[R] M →ₗ[R] P} {e e' : Module.End R M}
    (he : B.IsAdjointPair B e e') (a b : ℕ) :
    (B.layerPairing he a b).flip = B.flip.layerPairing he.flip b a := by
  ext x y
  rfl

theorem LinearMap.bottomLayerPairing_flip {B : M →ₗ[R] M →ₗ[R] P} {e e' : Module.End R M}
    (he : B.IsAdjointPair B e e') (k : ℕ) :
    (B.bottomLayerPairing he k).flip = B.flip.bottomLayerPairing he.flip k := by
  refine LinearMap.ext₂ fun y x => ?_
  obtain ⟨z, rfl⟩ := (Layer.shiftToBottom e k 0).surjective x
  obtain ⟨w, rfl⟩ := (Layer.shiftToBottom e' k 0).surjective y
  exact Submodule.Quotient.induction_on _ z fun z =>
    Submodule.Quotient.induction_on _ w fun w => by
      simpa [bottomLayerPairing_shiftToBottom] using he.pow k z.1 w.1

theorem LinearMap.bottomLayerPairing_flip_eq_self {B : M →ₗ[R] M →ₗ[R] P} (hB : B.flip = B)
    {e : Module.End R M} (he : B.IsSelfAdjoint e) (k : ℕ) :
    (B.bottomLayerPairing he k).flip = B.bottomLayerPairing he k := by
  have hflip := bottomLayerPairing_flip (B := B) he k
  rw [hflip]
  exact (by rintro _ _ rfl _ _; rfl : ∀ (B₁ B₂ : M →ₗ[R] M →ₗ[R] P), B₁ = B₂ →
    ∀ (h₁ : B₁.IsSelfAdjoint e) (h₂ : B₂.IsSelfAdjoint e),
      B₁.bottomLayerPairing h₁ k = B₂.bottomLayerPairing h₂ k) _ _ hB _ _

/-- Self-adjoint `BilinForm` specialization on `BottomLayer e k`. -/
noncomputable abbrev LinearMap.BilinForm.bottomLayer (B : LinearMap.BilinForm R M)
    {e : Module.End R M} (he : B.IsSelfAdjoint e) (k : ℕ) :
    LinearMap.BilinForm R (BottomLayer e k) :=
  B.bottomLayerPairing he k

theorem LinearMap.IsRefl.bottomLayerPairing {B : M →ₗ[R] M →ₛₗ[I] P} (hB : B.IsRefl)
    {e : Module.End R M} (he : B.IsSelfAdjoint e) (k : ℕ) :
    (B.bottomLayerPairing he k).IsRefl := by
  intro x y hxy
  obtain ⟨z, rfl⟩ := (Layer.shiftToBottom e k 0).surjective x
  obtain ⟨w, rfl⟩ := (Layer.shiftToBottom e k 0).surjective y
  refine Submodule.Quotient.induction_on _ z
    (fun z => Submodule.Quotient.induction_on _ w fun w h => ?_) hxy
  rw [bottomLayerPairing_shiftToBottom B he] at h ⊢
  rw [he.pow k]
  exact hB.eq_zero h

theorem LinearMap.IsSymm.bottomLayerPairing {B : M →ₗ[R] M →ₗ[R] R} (hB : B.IsSymm)
    {e : Module.End R M} (he : B.IsSelfAdjoint e) (k : ℕ) :
    (B.bottomLayerPairing he k).IsSymm :=
  ⟨fun x y => LinearMap.congr_fun (LinearMap.congr_fun
    (bottomLayerPairing_flip_eq_self (LinearMap.ext₂ fun a b => hB.eq b a) he k) y) x⟩

theorem LinearMap.IsAlt.bottomLayerPairing_of_even {B : M →ₗ[R] M →ₛₗ[I] P} (hB : B.IsAlt)
    {e : Module.End R M} (he : B.IsSelfAdjoint e) {k : ℕ} (hk : Even k) :
    (B.bottomLayerPairing he k).IsAlt := by
  obtain ⟨m, rfl⟩ := hk
  intro x
  obtain ⟨z, rfl⟩ := (Layer.shiftToBottom e (m + m) 0).surjective x
  exact Submodule.Quotient.induction_on _ z fun z => by
    rw [bottomLayerPairing_shiftToBottom B he, pow_add, Module.End.mul_apply, he.pow m]
    exact hB _

theorem LinearMap.IsAlt.bottomLayerPairing_of_add_self_eq_zero {B : M →ₗ[R] M →ₛₗ[I] P}
    (hB : B.IsAlt) (h2 : ∀ z : P, z + z = 0 → z = 0)
    {e : Module.End R M} (he : B.IsSelfAdjoint e) (k : ℕ) :
    (B.bottomLayerPairing he k).IsAlt := by
  intro x
  obtain ⟨z, rfl⟩ := (Layer.shiftToBottom e k 0).surjective x
  exact Submodule.Quotient.induction_on _ z fun z => by
    rw [bottomLayerPairing_shiftToBottom B he]
    apply h2
    have hsum := hB ((e ^ k) z.1 + z.1)
    simp only [map_add, add_apply, hB ((e ^ k) z.1), hB z.1, zero_add, add_zero] at hsum
    rwa [← he.pow k] at hsum

section FiniteLayer

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [Module.Finite K V]
  {B : LinearMap.BilinForm K V} (hB : B.Nondegenerate) {e e' : Module.End K V}
  (he : B.IsAdjointPair B e e')
include hB

theorem LinearMap.BilinForm.nondegenerate_bottomLayerPairing (k : ℕ) :
    (B.bottomLayerPairing he k).Nondegenerate :=
  (B.nondegenerate_bottomLayerPairing_iff he k).mpr
    ⟨by rw [Submodule.orthogonalBilin_flip_ker_pow_eq_range_pow hB he]; exact inf_le_right,
     by rw [Submodule.orthogonalBilin_ker_pow_eq_range_pow hB he]; exact inf_le_right⟩

theorem LinearMap.BilinForm.nondegenerate_layerPairing (a b : ℕ) :
    (B.layerPairing he a b).Nondegenerate :=
  (B.nondegenerate_layerPairing_iff he a b).mpr (B.nondegenerate_bottomLayerPairing hB he (a + b))

/-- Finite-dimensional identification `BottomLayer e 0 ≃ₗ[K] ker e ⧸ ker (B.domRestrict₁₂)`
for any nondegenerate bilinear form `B` and adjoint pair `(e, e')`. -/
def LinearMap.BilinForm.bottomLayerZeroEquivQuotKerRestrict :
    BottomLayer e 0 ≃ₗ[K] ↥(ker e) ⧸ ker (B.domRestrict₁₂ (ker e) (ker e')) :=
  LinearMap.bottomLayerZeroEquivQuotKerRestrict B he <| by
    rw [Submodule.orthogonalBilin_flip_ker_eq_range hB.2 hB he]
    exact inf_le_right

end FiniteLayer

/-! ### Commuting Adjoints and Unconditional Chain-Length Witness -/

section CommutingMaps

variable (B : M →ₗ[R] M →ₛₗ[I] P) {e e' f f' : Module.End R M}
  (he : B.IsAdjointPair B e e') (hff' : B.IsAdjointPair B f f')
  (hf : f ∘ₗ e = e ∘ₗ f) (hf' : f' ∘ₗ e' = e' ∘ₗ f')
include hff'

theorem LinearMap.layerPairing_map_left (a b : ℕ) (x : Layer e a b) (y : Layer e' b a) :
    B.layerPairing he a b (Layer.map hf a b x) y =
      B.layerPairing he a b x (Layer.map hf' b a y) :=
  Submodule.Quotient.induction_on _ x fun ⟨u, _⟩ =>
    Submodule.Quotient.induction_on _ y fun ⟨v, _⟩ => hff' u v

theorem LinearMap.bottomLayerPairing_map_left (k : ℕ)
    (x : BottomLayer e k) (y : BottomLayer e' k) :
    B.bottomLayerPairing he k (BottomLayer.map hf k x) y =
      B.bottomLayerPairing he k x (BottomLayer.map hf' k y) := by
  obtain ⟨z, rfl⟩ := (Layer.shiftToBottom e' k 0).surjective y
  have hnat : Layer.shiftToBottom e' k 0 (Layer.map hf' k 0 z) =
      BottomLayer.map hf' k (Layer.shiftToBottom e' k 0 z) :=
    Layer.shiftToBottom_natural hf' k 0 z
  rw [← hnat]
  have hx : (Layer.equivBottomLayer e k).symm (BottomLayer.map hf k x) =
      Layer.map hf 0 k ((Layer.equivBottomLayer e k).symm x) :=
    Submodule.Quotient.induction_on _ x fun ⟨_, _⟩ => rfl
  simp only [bottomLayerPairing, compl₂_apply, comp_apply,
    LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply, hx]
  exact B.layerPairing_map_left he hff' hf hf' 0 k _ z

end CommutingMaps

theorem LinearMap.IsAdjointPair.bottomLayerMap {B : M →ₗ[R] M →ₛₗ[I] P}
    {e f f' : Module.End R M} (he : B.IsSelfAdjoint e) (hff' : B.IsAdjointPair B f f')
    (hf : f ∘ₗ e = e ∘ₗ f) (hf' : f' ∘ₗ e = e ∘ₗ f') (k : ℕ) :
    (B.bottomLayerPairing he k).IsAdjointPair (B.bottomLayerPairing he k)
      (BottomLayer.map hf k) (BottomLayer.map hf' k) :=
  B.bottomLayerPairing_map_left he hff' hf hf' k

theorem LinearMap.IsSelfAdjoint.bottomLayerMap {B : M →ₗ[R] M →ₛₗ[I] P}
    {e f : Module.End R M} (he : B.IsSelfAdjoint e) (hfB : B.IsSelfAdjoint f)
    (hf : f ∘ₗ e = e ∘ₗ f) (k : ℕ) :
    (B.bottomLayerPairing he k).IsSelfAdjoint (BottomLayer.map hf k) :=
  LinearMap.IsAdjointPair.bottomLayerMap he hfB hf hf k

section ChainWitness

variable {B : M →ₗ[R] M →ₛₗ[I] P} {e e' f : Module.End R M}
  (he : B.IsAdjointPair B e e') (hf : f ∘ₗ e = e ∘ₗ f)
include he

theorem LinearMap.pow_layerMap_mk_ne_zero (a b r : ℕ) {x y : M}
    (hx : x ∈ ker (e ^ (a + 1)) ⊓ range (e ^ b))
    (hy : y ∈ ker (e' ^ (b + 1)) ⊓ range (e' ^ a)) (hxy : B ((f ^ r) x) y ≠ 0) :
    (Layer.map hf a b ^ r) (Submodule.Quotient.mk ⟨x, hx⟩) ≠ 0 := by
  intro h0
  apply hxy
  have hval := congrArg (fun z => B.layerPairing he a b z (Submodule.Quotient.mk ⟨y, hy⟩)) h0
  simpa [Layer.map_pow] using hval

section BottomChain

variable (k : ℕ) {x y : M} (hx : x ∈ ker e ⊓ range (e ^ k)) (hy : y ∈ ker (e' ^ (k + 1)))
include hy

theorem LinearMap.pow_bottomLayerMap_mk_ne_zero (r : ℕ) (hxy : B ((f ^ r) x) y ≠ 0) :
    (BottomLayer.map hf k ^ r) (Submodule.Quotient.mk ⟨x, hx⟩) ≠ 0 := by
  intro h0
  apply hxy
  have hy' : (e' ^ k) y ∈ ker e' ⊓ range (e' ^ k) :=
    ⟨by simpa [pow_succ', Module.End.mul_apply] using hy, ⟨y, rfl⟩⟩
  have hval := congrArg
    (fun z => B.bottomLayerPairing he k z (Submodule.Quotient.mk ⟨(e' ^ k) y, hy'⟩)) h0
  simpa [BottomLayer.map_pow, bottomLayerPairing_mk_shift B he k _ hy hy'] using hval

/-- Single-pairing nonvanishing for every index `j ≤ n` of a commuting-adjoint chain in
`BottomLayer e k` (all `k : ℕ`, zero finiteness/symmetry/nondegeneracy assumptions). -/
theorem LinearMap.pow_bottomLayerMap_mk_ne_zero_of_adjoint {f' : Module.End R M}
    (hfB : B.IsAdjointPair B f f') (hf' : f' ∘ₗ e' = e' ∘ₗ f') {j n : ℕ} (hj : j ≤ n)
    (hxy : B ((f ^ n) x) y ≠ 0) :
    (BottomLayer.map hf k ^ j) (Submodule.Quotient.mk ⟨x, hx⟩) ≠ 0 := by
  refine pow_bottomLayerMap_mk_ne_zero he hf k hx
    (mapsTo_ker_pow (comp_pow_eq_pow_comp hf'.symm (n - j)).symm (k + 1) hy) j ?_
  rw [← (hfB.pow (n - j)) ((f ^ j) x) y, ← Module.End.mul_apply, ← pow_add,
    Nat.sub_add_cancel hj]
  exact hxy

end BottomChain

end ChainWitness

end LayerPairings

/-! ### Associative and Commutative Algebra (Frobenius) Specialization -/

section AlgebraSemiring

theorem LinearMap.mulLeft_comp_mulRight {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    (a b : A) : mulLeft R b ∘ₗ mulRight R a = mulRight R a ∘ₗ mulLeft R b := by
  ext x; simp [mul_assoc]

theorem LinearMap.mulLeft_comp_mulLeft {R A : Type*} [CommSemiring R] [Semiring A]
    [IsMulCommutative A] [Algebra R A] (a b : A) :
    mulLeft R b ∘ₗ mulLeft R a = mulLeft R a ∘ₗ mulLeft R b := by
  ext x
  simp only [comp_apply, mulLeft_apply, ← mul_assoc, mul_comm' b a]

section ComprMul

variable {R A P : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
  [AddCommMonoid P] [Module R P]

theorem LinearMap.isAdjointPair_mulRight_mulLeft_compr₂_mul (τ : A →ₗ[R] P) (a : A) :
    IsAdjointPair ((mul R A).compr₂ τ) ((mul R A).compr₂ τ) (mulRight R a) (mulLeft R a) :=
  fun x y => by simp [mul_assoc]

theorem LinearMap.isSelfAdjoint_mulLeft_compr₂_mul [IsMulCommutative A] (τ : A →ₗ[R] P) (a : A) :
    ((mul R A).compr₂ τ).IsSelfAdjoint (mulLeft R a) :=
  fun x y => by simp only [compr₂_apply, mul_apply', mulLeft_apply, ← mul_assoc, mul_comm' a x]

theorem LinearMap.compr₂_mul_flip [IsMulCommutative A] (τ : A →ₗ[R] P) :
    ((mul R A).compr₂ τ).flip = (mul R A).compr₂ τ := by
  ext x y; simp [mul_comm']

theorem LinearMap.isSymm_compr₂_mul [IsMulCommutative A] (τ : A →ₗ[R] R) :
    ((mul R A).compr₂ τ : LinearMap.BilinForm R A).IsSymm :=
  ⟨fun x y => by simp [mul_comm']⟩

end ComprMul

end AlgebraSemiring

section AlgebraRing

variable {R A P : Type*} [CommRing R] [Ring A] [Algebra R A] [AddCommGroup P] [Module R P]

theorem LinearMap.pow_bottomLayerMap_mulRight_mk_ne_zero (τ : A →ₗ[R] P) (a : A)
    {f : Module.End R A} (hf : f ∘ₗ mulRight R a = mulRight R a ∘ₗ f) (k r : ℕ)
    {x y : A} (hx : x ∈ ker (mulRight R a) ⊓ range (mulRight R a ^ k))
    (hy : a ^ (k + 1) * y = 0) (hxy : τ ((f ^ r) x * y) ≠ 0) :
    (BottomLayer.map hf k ^ r) (Submodule.Quotient.mk ⟨x, hx⟩) ≠ 0 :=
  pow_bottomLayerMap_mk_ne_zero (isAdjointPair_mulRight_mulLeft_compr₂_mul τ a) hf k hx
    (by simpa [pow_mulLeft] using hy) r hxy

theorem LinearMap.isSelfAdjoint_bottomLayerMap_mulLeft [IsMulCommutative A] (τ : A →ₗ[R] P)
    (a b : A) (k : ℕ) :
    (((mul R A).compr₂ τ).bottomLayerPairing
      (isSelfAdjoint_mulLeft_compr₂_mul τ a) k).IsSelfAdjoint
      (BottomLayer.map (mulLeft_comp_mulLeft (R := R) a b) k) :=
  IsSelfAdjoint.bottomLayerMap (isSelfAdjoint_mulLeft_compr₂_mul τ a)
    (isSelfAdjoint_mulLeft_compr₂_mul τ b) (mulLeft_comp_mulLeft (R := R) a b) k

theorem LinearMap.pow_bottomLayerMap_mulLeft_mk_ne_zero [IsMulCommutative A] (τ : A →ₗ[R] P)
    (a b : A) (k r : ℕ) {x y : A} (hx : x ∈ ker (mulLeft R a) ⊓ range (mulLeft R a ^ k))
    (hy : a ^ (k + 1) * y = 0) (hxy : τ (b ^ r * x * y) ≠ 0) :
    (BottomLayer.map (mulLeft_comp_mulLeft (R := R) a b) k ^ r)
      (Submodule.Quotient.mk ⟨x, hx⟩) ≠ 0 := by
  have h : ∀ (e : Module.End R A) (_ : e = mulRight R a)
      (hf : mulLeft R b ∘ₗ e = e ∘ₗ mulLeft R b) (hx' : x ∈ ker e ⊓ range (e ^ k)),
      (BottomLayer.map hf k ^ r) (Submodule.Quotient.mk ⟨x, hx'⟩) ≠ 0 := by
    rintro _ rfl hf hx'
    exact pow_bottomLayerMap_mulRight_mk_ne_zero τ a hf k r hx' hy
      (by simpa [pow_mulLeft] using hxy)
  exact h (mulLeft R a) (LinearMap.ext fun z => mul_comm' a z) _ hx

end AlgebraRing

section AlgebraField

variable {K A : Type*} [Field K] [Ring A] [Algebra K A] [Module.Finite K A]
  (τ : A →ₗ[K] K) (hτ : ((mul K A).compr₂ τ).Nondegenerate) (a : A)
include hτ

theorem LinearMap.BilinForm.nondegenerate_layerPairing_mulRight_mulLeft (a_deg b_deg : ℕ) :
    (((mul K A).compr₂ τ).layerPairing
      (isAdjointPair_mulRight_mulLeft_compr₂_mul τ a) a_deg b_deg).Nondegenerate :=
  nondegenerate_layerPairing hτ (isAdjointPair_mulRight_mulLeft_compr₂_mul τ a) a_deg b_deg

theorem LinearMap.BilinForm.nondegenerate_bottomLayer_mulLeft [IsMulCommutative A] (k : ℕ) :
    (LinearMap.BilinForm.bottomLayer ((mul K A).compr₂ τ)
      (isSelfAdjoint_mulLeft_compr₂_mul τ a) k).Nondegenerate :=
  nondegenerate_bottomLayerPairing hτ (isSelfAdjoint_mulLeft_compr₂_mul τ a) k

end AlgebraField
