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
  rw [← mapEquiv_toLinearMap k g, ← mapEquiv_toLinearMap l g]
  exact finrank_bottomLayer_of_invariant_pairing
    (instIsPerfPairWedgePairing vol hkl).nondegenerate (mapEquiv k g) (mapEquiv l g)
    (fun x y => by
      change wedgePairing vol hkl ((mapEquiv k g).toLinearMap x) ((mapEquiv l g).toLinearMap y) = _
      rw [mapEquiv_toLinearMap, mapEquiv_toLinearMap, wedgePairing_map, hdet, one_mul]) c

end FieldPoincare

section JordanLayers

/-- All-`c`, ring-level `BottomLayer` dimension of `⋀^a(J_c)` for `a ≤ 1 ∨ c ≤ a` over any
`[CommRing R] [StrongRankCondition R]`.
(Boundary notes: at `c = 0`, only `(a, k) = (0, 0)` is `1`-dimensional; at `c = 1`, `(0, 0)` and
`(1, 0)` are `1`-dimensional; for `c = 2`, `hdeg` holds for all `a : ℕ`.) -/
theorem finrank_bottomLayer_jordan {R : Type u} [CommRing R] [StrongRankCondition R]
    {c a k : ℕ} (hdeg : a ≤ 1 ∨ c ≤ a) :
    Module.finrank R (BottomLayer (map a (JordanBlock.unip R c) - 1) k) =
      if (a = 0 ∨ a = c) ∧ k = 0 then 1
      else if a = 1 ∧ 1 ≤ c ∧ k = c - 1 then 1
      else 0 := by
  have hzero : ∀ {M : Type u} [AddCommGroup M] [Module R M] (e : M ≃ₗ[R] R),
      Module.finrank R (BottomLayer (0 : Module.End R M) k) = if k = 0 then 1 else 0 := by
    intro M _ _ e
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · rw [(BottomLayer.zeroZeroEquiv.trans e).finrank_eq, Module.finrank_self]
      simp
    · have := BottomLayer.subsingleton_zero (R := R) (M := M) hk
      rw [Module.finrank_zero_of_subsingleton]
      simp [Nat.ne_of_gt hk]
  by_cases ha0 : a = 0
  · subst ha0
    have hmap : map 0 (JordanBlock.unip R c) - 1 = 0 :=
      sub_eq_zero.mpr (LinearMap.ext fun x => (zeroEquiv R _).injective
        (LinearMap.congr_fun (zeroEquiv_naturality (JordanBlock.unip R c)) x))
    rw [hmap, hzero (zeroEquiv R _)]
    simp
  · by_cases ha1 : a = 1
    · subst ha1
      have h1 : (oneEquiv R (Fin c → R)).toLinearMap ∘ₗ (map 1 (JordanBlock.unip R c) - 1) =
          JordanBlock.shift R c ∘ₗ (oneEquiv R (Fin c → R)).toLinearMap := by
        simpa [JordanBlock.unip] using
          intertwine_sub_one_iff.mpr (oneEquiv_naturality (JordanBlock.unip R c))
      rw [(BottomLayer.equiv (oneEquiv R _) h1 k).finrank_eq]
      by_cases hck : 1 ≤ c ∧ k = c - 1
      · rw [hck.2, (JordanBlock.bottomLayerEquiv R hck.1).finrank_eq, Module.finrank_self]
        split_ifs with h' h'' <;> omega
      · have := JordanBlock.subsingleton_bottomLayer R (d := c) (k := k) (by omega)
        have hnc : ¬(1 = c ∧ k = 0) := fun h => hck ⟨by omega, by omega⟩
        rw [Module.finrank_zero_of_subsingleton]
        simp [hck, hnc]
    · by_cases hac : a = c
      · subst hac
        have htop : map a (JordanBlock.unip R a) - 1 = 0 := by
          have hdim : Module.finrank R (Fin a → R) = a := Module.finrank_fin_fun R
          have hdet := map_top_eq_det_smul (JordanBlock.unip R a)
          rw [hdim, JordanBlock.det_unip, one_smul] at hdet
          rw [hdet, ← Module.End.one_eq_id, sub_self]
        rw [htop, hzero (topBasisEquiv (Pi.basisFun R (Fin a)) (Fintype.card_fin a))]
        simp [ha1]
      · have : Subsingleton ↥(⋀[R]^a (Fin c → R)) :=
          subsingleton_of_finrank_lt (by rw [Module.finrank_fin_fun]; omega)
        rw [Module.finrank_zero_of_subsingleton]
        simp [ha0, ha1, hac]

end JordanLayers

end exteriorPower
