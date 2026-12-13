/-
Copyright (c) 2026 Spin-Jordan Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ForMathlib.LinearAlgebra.End.DualLayer
import ForMathlib.LinearAlgebra.ExteriorAlgebra.WedgeDuality
import Mathlib.LinearAlgebra.ExteriorPower.WedgePairing

/-!
# Ring-Level Exterior Poincaré Duality and Field-Level `BottomLayer` Symmetry

Generalizes exterior wedge duality from `(n - 1, 1)` to arbitrary complementary degrees
`k + l = Module.finrank R M`:
* `exteriorPower.wedgePairing_map`: `det`-twisted functoriality of `exteriorPower.wedgePairing`
  for arbitrary `[CommRing R] [Module.Free R M] [Module.Finite R M]` and `f : Module.End R M`.
* `exteriorPower.poincareDualEquiv` and `exteriorPower.poincareDualEquiv_natural`: ring-level
  Poincaré duality `⋀[R]^k M ≃ₗ[R] Module.Dual R (⋀[R]^l M)` with `det`-twisted naturality for
  every `g : M ≃ₗ[R] M`.
* `exteriorPower.finrank_bottomLayer_poincareDual`: exact bottom-layer Poincaré symmetry over
  arbitrary `[Field K] [Module.Finite K V]` (no `[CharP]` or `[Fact p.Prime]`) whenever
  `LinearMap.det g.toLinearMap = 1`.
-/

open LinearMap Module Module.End

namespace exteriorPower

section RingPoincare

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [Module.Free R M] [Module.Finite R M]

/-- Functorial `det`-scaling law for `exteriorPower.wedgePairing` on any `f : Module.End R M`
and complementary degrees `k + l = Module.finrank R M`. -/
theorem wedgePairing_map {k l : ℕ} (vol : ↥(⋀[R]^(Module.finrank R M) M) ≃ₗ[R] R)
    (hkl : k + l = Module.finrank R M) (f : Module.End R M)
    (x : ↥(⋀[R]^k M)) (y : ↥(⋀[R]^l M)) :
    wedgePairing vol hkl (map k f x) (map l f y) =
      LinearMap.det f * wedgePairing vol hkl x y := by
  have hcast : ∀ {a b : ℕ} (h : a = b) (φ : ↥(⋀[R]^b M) →ₗ[R] R) (u : ↥(⋀[R]^a M)),
      (h ▸ φ) u = φ ⟨u.1, h ▸ u.2⟩ := by
    rintro a _ rfl φ u
    rfl
  simp only [wedgePairing, LinearMap.compr₂_apply, hcast hkl vol.toLinearMap,
    LinearEquiv.coe_toLinearMap]
  let z : ↥(⋀[R]^(Module.finrank R M) M) := ⟨(wedge R M k l x y).1, hkl ▸ (wedge R M k l x y).2⟩
  have hmap : (⟨(wedge R M k l (map k f x) (map l f y)).1,
      hkl ▸ (wedge R M k l (map k f x) (map l f y)).2⟩ : ↥(⋀[R]^(Module.finrank R M) M)) =
      map (Module.finrank R M) f z := Subtype.ext <| by
    rw [← ExteriorAlgebra.mapDeg_eq_exteriorPower_map,
      ← ExteriorAlgebra.mapDeg_eq_exteriorPower_map,
      ← ExteriorAlgebra.mapDeg_eq_exteriorPower_map]
    change ExteriorAlgebra.map f x.1 * ExteriorAlgebra.map f y.1 =
      ExteriorAlgebra.map f (x.1 * y.1)
    exact (map_mul (ExteriorAlgebra.map f) x.1 y.1).symm
  rw [hmap, map_top_eq_det_smul f, LinearMap.smul_apply, LinearMap.id_apply, map_smul,
    smul_eq_mul]

/-- Ring-level Poincaré duality `⋀[R]^k M ≃ₗ[R] Module.Dual R (⋀[R]^l M)` for arbitrary
`[CommRing R] [Module.Free R M] [Module.Finite R M]` and `k + l = Module.finrank R M`. -/
noncomputable def poincareDualEquiv {k l : ℕ}
    (vol : ↥(⋀[R]^(Module.finrank R M) M) ≃ₗ[R] R) (hkl : k + l = Module.finrank R M) :
    ↥(⋀[R]^k M) ≃ₗ[R] Module.Dual R ↥(⋀[R]^l M) :=
  LinearEquiv.ofBijective (wedgePairing vol hkl) <| by
    rcases subsingleton_or_nontrivial R with _ | _
    · have := Module.subsingleton R ↥(⋀[R]^k M)
      have := Module.subsingleton R (Module.Dual R ↥(⋀[R]^l M))
      exact ⟨fun _ _ _ => Subsingleton.elim _ _, fun _ => ⟨0, Subsingleton.elim _ _⟩⟩
    · have : StrongRankCondition R := commRing_strongRankCondition R
      exact (instIsPerfPairWedgePairing vol hkl).bijective_left

/-- Determinant-twisted naturality of `poincareDualEquiv` for any automorphism `g : M ≃ₗ[R] M`. -/
theorem poincareDualEquiv_natural {k l : ℕ}
    (vol : ↥(⋀[R]^(Module.finrank R M) M) ≃ₗ[R] R) (hkl : k + l = Module.finrank R M)
    (g : M ≃ₗ[R] M) :
    (poincareDualEquiv vol hkl).toLinearMap ∘ₗ map k g.toLinearMap =
      (LinearMap.det g.toLinearMap • (map l g.symm.toLinearMap).dualMap) ∘ₗ
        (poincareDualEquiv vol hkl).toLinearMap :=
  LinearMap.ext fun x => LinearMap.ext fun y => by
    have hgy : map l g.toLinearMap (map l g.symm.toLinearMap y) = y := by
      rw [← LinearMap.comp_apply, ← map_comp, g.comp_symm, map_id, LinearMap.id_apply]
    have hw := wedgePairing_map vol hkl g.toLinearMap x (map l g.symm.toLinearMap y)
    rw [hgy] at hw
    simpa [poincareDualEquiv, LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.dualMap_apply,
      smul_eq_mul] using hw

end RingPoincare

section FieldPoincare

/-- Exact field-level `BottomLayer` Poincaré duality over an arbitrary `[Field K]` (no `[CharP]`
or `[Fact p.Prime]` hypotheses) whenever `LinearMap.det g.toLinearMap = 1`. -/
theorem finrank_bottomLayer_poincareDual {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [Module.Finite K V] {k l : ℕ} (hkl : k + l = Module.finrank K V)
    (g : V ≃ₗ[K] V) (hdet : LinearMap.det g.toLinearMap = 1) (c : ℕ) :
    Module.finrank K (BottomLayer (map k g.toLinearMap - 1) c) =
      Module.finrank K (BottomLayer (map l g.toLinearMap - 1) c) := by
  let vol : ↥(⋀[K]^(Module.finrank K V) V) ≃ₗ[K] K :=
    topBasisEquiv (Module.finBasis K V) (Fintype.card_fin _)
  have hB : (wedgePairing vol hkl).Nondegenerate :=
    (instIsPerfPairWedgePairing vol hkl).nondegenerate
  have hadj : ∀ x y,
      wedgePairing vol hkl ((map k g.toLinearMap - 1) x) y =
        wedgePairing vol hkl x ((map l g.symm.toLinearMap - 1) y) := fun x y => by
    have hnat := LinearMap.congr_fun (LinearMap.congr_fun (poincareDualEquiv_natural vol hkl g) x) y
    simp only [poincareDualEquiv, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      LinearEquiv.ofBijective_apply, LinearMap.dualMap_apply, hdet, one_smul] at hnat
    simp only [LinearMap.sub_apply, Module.End.one_apply, map_sub, hnat]
  have hsymm : BottomLayer (map l g.symm.toLinearMap - 1) c ≃ₗ[K]
      BottomLayer (map l g.toLinearMap - 1) c := by
    have h1 : (mapEquiv l g).symm.toLinearMap = map l g.symm.toLinearMap :=
      LinearMap.ext fun y => (mapEquiv l g).injective <| by
        rw [LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply]
        symm
        change (mapEquiv l g).toLinearMap (map l g.symm.toLinearMap y) = y
        rw [mapEquiv_toLinearMap, ← LinearMap.comp_apply, ← map_comp, g.comp_symm, map_id,
          LinearMap.id_apply]
    have h2 : (mapEquiv l g).toLinearMap = map l g.toLinearMap := mapEquiv_toLinearMap l g
    rw [← h1, ← h2]
    exact BottomLayer.symmSubOneEquiv (mapEquiv l g) c
  exact (finrank_bottomLayer_of_nondegenerate hB hadj c).trans hsymm.finrank_eq

end FieldPoincare

end exteriorPower
