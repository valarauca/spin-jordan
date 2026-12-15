/-
Copyright (c) 2026 Spin-Jordan Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Core.JordanBlock
import ForMathlib.LinearAlgebra.BilinearForm.SkewAdjointNormalForm
import Mathlib.LinearAlgebra.QuadraticForm.Radical
import TauCeti.RepresentationTheory.Spin.Polarization.Basic

/-!
# Cayley-Transported Unipotent Hyperbolic Normal Form and Orthogonal Lagrangian Polarization

Transfers the skew-adjoint nilpotent hyperbolic normal form
(`LinearMap.BilinForm.exists_skewHyperbolicDecomp`) across the ring-level Cayley transform to
unipotent isometries of `ε`-symmetric bilinear forms and builds the resulting even
`TauCeti.SpinPolarizationData`:

* `LinearMap.BilinForm.SkewHyperbolicDecomp.blockCount_eq`: exact doubled `blockCount` formula
  over any `[CommRing R] [Nontrivial R]`.
* `LinearMap.BilinForm.exists_skewHyperbolicDecomp_sub_one_of_isometry`: unified hyperbolic
  Lagrangian normal form over any `[Field K]` with `IsUnit (2 : K)` for any unipotent
  `B`-isometry `g : Module.End K V` (`B.flip = ε • B`, `B.SeparatingLeft`), simultaneously
  covering orthogonal very-even (`ε = 1`) and symplectic very-odd (`ε = -1`) unipotents.
  Boundary behavior: `Subsingleton V` yields `numBlocks = 0`; on nontrivial spaces,
  `B.flip = ε • B` and `B.SeparatingLeft` force `ε * ε = 1`.
* `Core.HalfSpin.spinPolarizationDataOfCompl`: characteristic-free even-polarization constructor
  over arbitrary `[CommRing R] [AddCommGroup V] [Module R V]`, with `line = ⊥` definitionally.
* `Core.HalfSpin.lagrangian_normalForm_of_orthogonal_even` (Proposition 2.1) and
  `Core.HalfSpin.even_blockCount_of_orthogonal_veryEven`: for any nondegenerate quadratic space
  `(V, Q)` over `[Field K]` with `IsUnit (2 : K)` and any very-even unipotent orthogonal
  endomorphism `g : Module.End K V`, constructs an even `TauCeti.SpinPolarizationData Q`
  (`P.line = ⊥`) stabilized by `g` with `JordanBlock.unip` normal forms on BOTH Lagrangians
  `P.W` and `P.W'`, exact doubled `blockCount` multiplicities, and `Even (blockCount (g - 1) m)`.
  Boundary behavior: `Subsingleton V` yields `k = 0`, `P.W = P.W' = P.line = ⊥`.
-/

open LinearMap Module.End

/-! ### 1. Block-Count Formula and Unified `ε`-Symmetric Unipotent Hyperbolic Normal Form -/

namespace LinearMap.BilinForm

/-- Over `[CommRing R] [Nontrivial R]`, every `SkewHyperbolicDecomp` has exact doubled
`blockCount` matching its block-size list. -/
theorem SkewHyperbolicDecomp.blockCount_eq {R M : Type*} [CommRing R] [Nontrivial R]
    [AddCommGroup M] [Module R M] {B : LinearMap.BilinForm R M} {N : Module.End R M}
    (D : B.SkewHyperbolicDecomp N) (m : ℕ) :
    Module.End.blockCount N m = 2 * ∑ i : Fin D.numBlocks, if m = D.size i then 1 else 0 := by
  cases m with
  | zero =>
    simp [Module.End.blockCount, fun i => Nat.ne_of_lt (D.size_pos i)]
  | succ k =>
    simp only [Module.End.blockCount, Nat.succ_ne_zero, ↓reduceIte, Nat.succ_sub_one,
      D.finrank_bottomLayer_eq k]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by simp [eq_comm]

section FieldUnipotent

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [Module.Finite K V]

/-- Unified hyperbolic Lagrangian normal form for unipotent `B`-isometries over `[Field K]`
(`IsUnit (2 : K)`, `B.flip = ε • B`, `B.SeparatingLeft`, arbitrary `g : Module.End K V`),
simultaneously covering orthogonal very-even (`ε = 1`) and symplectic very-odd (`ε = -1`)
unipotents. For `Subsingleton V`, `D.numBlocks = 0`; on nontrivial spaces, `B.flip = ε • B` and
`B.SeparatingLeft` automatically force `ε * ε = 1`. -/
theorem exists_skewHyperbolicDecomp_sub_one_of_isometry
    (h2 : IsUnit (2 : K)) {B : LinearMap.BilinForm K V} {ε : K}
    (hB : B.flip = ε • B) (hsep : B.SeparatingLeft)
    {g : Module.End K V} (hBg : ∀ u v, B (g u) (g v) = B u v)
    (hg : IsNilpotent (g - 1))
    (hpar : ∀ m : ℕ, (-1 : K) ^ (m + 1) ≠ ε → Subsingleton (Module.End.BottomLayer (g - 1) m)) :
    ∃ D : B.SkewHyperbolicDecomp (g - 1), ∀ i, (-1 : K) ^ D.size i = ε := by
  have h2E : IsUnit (2 : Module.End K V) := by
    simpa using Module.End.isUnit_natCast (M := V) (n := 2) (by simpa using h2)
  have hx : IsUnit (1 + g) := isUnit_one_add_of_isNilpotent h2E hg
  let N : Module.End K V := cayley hx
  have hN_nil : IsNilpotent N := (isNilpotent_cayley_iff hx).mpr hg
  have hN_skew : B.IsAdjointPair B N (-N : Module.End K V) :=
    (cayley_isAdjointPair_neg_iff h2E hx hx).mpr hBg
  have hN_par : ∀ m : ℕ, (-1 : K) ^ (m + 1) ≠ ε → Subsingleton (Module.End.BottomLayer N m) :=
    fun m hm =>
      haveI := hpar m hm
      (Module.End.cayley_bottomLayerEquiv hx m).injective.subsingleton
  obtain ⟨D, hD_size⟩ := B.exists_skewHyperbolicDecomp h2 hB hsep hN_skew hN_nil hN_par
  have htrans : ∀ (U : Submodule K V) (hUN : U.map N ≤ U)
      (eN : U ≃ₗ[K] (∀ i : Fin D.numBlocks, Fin (D.size i) → K)),
      eN.toLinearMap ∘ₗ N.restrict (fun _ h => hUN ⟨_, h, rfl⟩) =
        LinearMap.piMap (fun i => JordanBlock.shift K (D.size i)) ∘ₗ eN.toLinearMap →
      ∃ (hU : U.map (g - 1) ≤ U)
        (eU : U ≃ₗ[K] (∀ i : Fin D.numBlocks, Fin (D.size i) → K)),
        eU.toLinearMap ∘ₗ (g - 1).restrict (fun _ h => hU ⟨_, h, rfl⟩) =
          LinearMap.piMap (fun i => JordanBlock.shift K (D.size i)) ∘ₗ eU.toLinearMap := by
    intro U hUN eN heN
    have hUg : U.map g ≤ U := (submodule_map_le_iff_cayley h2 hg hx U).mpr hUN
    have hU : U.map (g - 1) ≤ U := by
      rintro _ ⟨x, hxU, rfl⟩
      exact U.sub_mem (hUg ⟨x, hxU, rfl⟩) hxU
    let gU : Module.End K U := g.restrict fun _ h => hUg ⟨_, h, rfl⟩
    have hgU_sub : gU - 1 = (g - 1).restrict fun _ h => hU ⟨_, h, rfl⟩ :=
      LinearMap.ext fun _ => Subtype.ext rfl
    have hgU_nil : IsNilpotent (gU - 1) := by
      obtain ⟨n, hn⟩ := hg
      refine ⟨n, ?_⟩
      rw [hgU_sub, Module.End.pow_restrict]
      exact LinearMap.ext fun x => Subtype.ext (by simp [hn])
    have h2U : IsUnit (2 : Module.End K U) := by
      simpa using Module.End.isUnit_natCast (M := U) (n := 2) (by simpa using h2)
    have hxU : IsUnit (1 + gU) := isUnit_one_add_of_isNilpotent h2U hgU_nil
    have hNU : N.restrict (fun _ h => hUN ⟨_, h, rfl⟩) = cayley hxU :=
      LinearMap.ext fun x => Subtype.ext <|
        (LinearMap.congr_fun
          (Module.End.comp_cayley_eq_cayley_comp hxU hx (f := U.subtype) rfl) x).symm
    obtain ⟨e, he⟩ := Module.End.exists_equiv_mul_unit (u := -hxU.unit⁻¹)
      (cayley_eq_neg_inv_mul hxU).2 hgU_nil
    rw [← (cayley_eq_neg_inv_mul hxU).1, ← hNU, hgU_sub] at he
    refine ⟨hU, e.trans eN, ?_⟩
    change eN.toLinearMap ∘ₗ (e.toLinearMap ∘ₗ _) = _
    rw [he, ← LinearMap.comp_assoc, heN, LinearMap.comp_assoc]
    rfl
  obtain ⟨hL, eL, heL⟩ := htrans D.L D.map_L_le D.equivL D.intertwineL
  obtain ⟨hL', eL', heL'⟩ := htrans D.L' D.map_L'_le D.equivL' D.intertwineL'
  exact ⟨{
    L := D.L, L' := D.L', isCompl := D.isCompl
    map_L_le := hL, map_L'_le := hL'
    isotropic_L := D.isotropic_L, isotropic_L' := D.isotropic_L'
    numBlocks := D.numBlocks, size := D.size, size_pos := D.size_pos
    equivL := eL, intertwineL := heL
    equivL' := eL', intertwineL' := heL' }, hD_size⟩

end FieldUnipotent

end LinearMap.BilinForm

/-! ### 2. `SpinPolarizationData` Constructor, Proposition 2.1, and Even-Multiplicity Corollary -/

namespace Core.HalfSpin

/-- Characteristic-free even-polarization constructor (`line = ⊥` definitionally) from any
complementary `Q`-isotropic submodules `W, W'` over an arbitrary `[CommRing R] [Module R V]`
whose restricted polar pairing is left-separating and whose flipped pairing is bijective. -/
noncomputable def spinPolarizationDataOfCompl {R V : Type*} [CommRing R] [AddCommGroup V]
    [Module R V] (Q : QuadraticForm R V) (W W' : Submodule R V) (hcompl : IsCompl W W')
    (hW : ∀ x : W, Q x = 0) (hW' : ∀ y : W', Q y = 0)
    (hsep : (Q.polarBilin.domRestrict₁₂ W W').SeparatingLeft)
    (hbij : Function.Bijective (Q.polarBilin.domRestrict₁₂ W W').flip) :
    TauCeti.SpinPolarizationData Q where
  W := W
  W' := W'
  line := ⊥
  decompositionEquiv :=
    (LinearEquiv.prodUnique (R := R) (M := ↥W × ↥W') (M₂ := ↥(⊥ : Submodule R V))).trans
      (Submodule.prodEquivOfIsCompl W W' hcompl)
  decompositionEquiv_apply := fun ⟨⟨_, _⟩, z⟩ => by
    have hz : (z : V) = 0 := z.2
    simp [hz]
  isotropic_W := hW
  isotropic_W' := hW'
  pairingEquiv := LinearEquiv.ofBijective (Q.polarBilin.domRestrict₁₂ W W').flip hbij
  pairingEquiv_apply := fun _ _ => rfl
  pairing_separatingLeft := hsep
  lineCoordinate := 0
  lineCoordinate_injective := fun _ _ _ => Subsingleton.elim _ _
  lineCoordinate_sq := fun z => by
    have hz : (z : V) = 0 := z.2
    simp [hz]
  line_orthogonal_W := fun z _ => by
    have hz : (z : V) = 0 := z.2
    simp [hz]
  line_orthogonal_W' := fun z _ => by
    have hz : (z : V) = 0 := z.2
    simp [hz]

section OrthogonalEven

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [Module.Finite K V]
  (h2 : IsUnit (2 : K)) (Q : QuadraticForm K V) (hQ : Q.Nondegenerate)
  {g : Module.End K V} (hQg : ∀ v, Q (g v) = Q v)
  (hg_unip : IsNilpotent (g - 1))
  (hg_even : ∀ d, Odd d → Module.End.blockCount (g - 1) d = 0)
include h2 hQ hQg hg_unip hg_even

/-- Proposition 2.1 (Orthogonal Very-Even Unipotent Lagrangian Normal Form): over any `[Field K]`
with `IsUnit (2 : K)`, any finite-dimensional nondegenerate quadratic space `(V, Q)`, and any
very-even unipotent orthogonal endomorphism `g : Module.End K V`, there exists an even
`TauCeti.SpinPolarizationData Q` (`P.line = ⊥`) stabilized by `g` such that `g` acts on BOTH
Lagrangians `P.W` and `P.W'` as the same direct sum of even-size `JordanBlock.unip` blocks, with
`2 * ∑ i, d i = finrank K V` and exact doubled `blockCount` multiplicities. When `Subsingleton V`,
this returns `k = 0` and `P.W = P.W' = P.line = ⊥`. -/
theorem lagrangian_normalForm_of_orthogonal_even :
    ∃ (P : TauCeti.SpinPolarizationData Q) (hW : P.W.map g ≤ P.W)
      (hW' : P.W'.map g ≤ P.W') (k : ℕ) (d : Fin k → ℕ),
      P.line = ⊥ ∧
      (∀ i, Even (d i) ∧ 0 < d i) ∧
      2 * (∑ i : Fin k, d i) = Module.finrank K V ∧
      (∀ m, Module.End.blockCount (g - 1) m = 2 * ∑ i : Fin k, if m = d i then 1 else 0) ∧
      (∃ eL : P.W ≃ₗ[K] (∀ i : Fin k, Fin (d i) → K),
        eL.toLinearMap ∘ₗ g.restrict (fun _ hx => hW ⟨_, hx, rfl⟩) =
          (LinearMap.piMap fun i => JordanBlock.unip K (d i)) ∘ₗ eL.toLinearMap) ∧
      (∃ eL' : P.W' ≃ₗ[K] (∀ i : Fin k, Fin (d i) → K),
        eL'.toLinearMap ∘ₗ g.restrict (fun _ hx => hW' ⟨_, hx, rfl⟩) =
          (LinearMap.piMap fun i => JordanBlock.unip K (d i)) ∘ₗ eL'.toLinearMap) := by
  let _ : Invertible (2 : K) := h2.invertible
  have hB_ndeg : Q.polarBilin.Nondegenerate := QuadraticMap.nondegenerate_polar_iff.mpr hQ
  have hB_flip : Q.polarBilin.flip = (1 : K) • Q.polarBilin :=
    LinearMap.ext fun x => LinearMap.ext fun y => by
      simpa [one_smul] using QuadraticMap.polar_comm Q y x
  have hBg : ∀ u v, Q.polarBilin (g u) (g v) = Q.polarBilin u v := fun u v => by
    simp [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar, ← map_add, hQg]
  have hpar : ∀ m : ℕ, (-1 : K) ^ (m + 1) ≠ 1 → Subsingleton (Module.End.BottomLayer (g - 1) m) :=
    fun m hm => by
      have hodd : Odd (m + 1) :=
        (Nat.even_or_odd (m + 1)).resolve_left fun hev => hm hev.neg_one_pow
      have hfr := hg_even (m + 1) hodd
      simp only [Module.End.blockCount, Nat.succ_ne_zero, ↓reduceIte, Nat.succ_sub_one] at hfr
      exact Module.finrank_zero_iff.mp hfr
  obtain ⟨D, hD_even⟩ := LinearMap.BilinForm.exists_skewHyperbolicDecomp_sub_one_of_isometry
    h2 hB_flip hB_ndeg.1 hBg hg_unip hpar
  have hneg1_ne_1 : (-1 : K) ≠ 1 := fun h => h2.ne_zero <| by
    rw [← one_add_one_eq_two]
    exact add_eq_zero_iff_neg_eq.mpr h
  have hd_even : ∀ i, Even (D.size i) := fun i =>
    (Nat.even_or_odd (D.size i)).resolve_right fun hodd =>
      hneg1_ne_1 (hodd.neg_one_pow.symm.trans (hD_even i))
  have hiso : ∀ {U : Submodule K V}, (∀ x ∈ U, ∀ y ∈ U, Q.polarBilin x y = 0) → ∀ x : U, Q x = 0 :=
    fun hU x => h2.mul_right_eq_zero.mp <| by
      simpa [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_self, two_smul, two_mul] using
        hU x.1 x.2 x.1 x.2
  have hpair : (Q.polarBilin.domRestrict₁₂ D.L D.L').Nondegenerate :=
    D.nondegenerate_pairing hB_ndeg
  let P : TauCeti.SpinPolarizationData Q :=
    spinPolarizationDataOfCompl Q D.L D.L' D.isCompl (hiso D.isotropic_L) (hiso D.isotropic_L')
      hpair.1 (LinearMap.flip_nondegenerate.mpr hpair).equivDual.bijective
  have hlift : ∀ {U : Submodule K V} (hU : U.map (g - 1) ≤ U)
      (e : U ≃ₗ[K] (∀ i : Fin D.numBlocks, Fin (D.size i) → K)),
      e.toLinearMap ∘ₗ (g - 1).restrict (fun _ hx => hU ⟨_, hx, rfl⟩) =
        LinearMap.piMap (fun i => JordanBlock.shift K (D.size i)) ∘ₗ e.toLinearMap →
      ∃ hUg : U.map g ≤ U,
        e.toLinearMap ∘ₗ g.restrict (fun _ hx => hUg ⟨_, hx, rfl⟩) =
          (LinearMap.piMap fun i => JordanBlock.unip K (D.size i)) ∘ₗ e.toLinearMap := by
    intro U hU e he
    have hUg : U.map g ≤ U := by
      rintro _ ⟨x, hx, rfl⟩
      simpa using U.add_mem (hU ⟨x, hx, rfl⟩) hx
    refine ⟨hUg, Module.End.intertwine_sub_one_iff.mp ?_⟩
    have hres : g.restrict (fun _ hx => hUg ⟨_, hx, rfl⟩) - 1 =
        (g - 1).restrict (fun _ hx => hU ⟨_, hx, rfl⟩) := LinearMap.ext fun _ => Subtype.ext rfl
    have hunip : LinearMap.piMap (fun i => JordanBlock.unip K (D.size i)) - 1 =
        LinearMap.piMap (fun i => JordanBlock.shift K (D.size i)) :=
      LinearMap.ext fun _ => funext fun _ => by simp [JordanBlock.unip, add_sub_cancel_left]
    rw [hres, hunip]
    exact he
  obtain ⟨hW, heL⟩ := hlift D.map_L_le D.equivL D.intertwineL
  obtain ⟨hW', heL'⟩ := hlift D.map_L'_le D.equivL' D.intertwineL'
  exact ⟨P, hW, hW', D.numBlocks, D.size, rfl, fun i => ⟨hd_even i, D.size_pos i⟩, D.finrank_eq,
    D.blockCount_eq, ⟨D.equivL, heL⟩, ⟨D.equivL', heL'⟩⟩

/-- Even Jordan block multiplicities for any very-even unipotent orthogonal endomorphism over any
`[Field K]` with `IsUnit (2 : K)`. -/
theorem even_blockCount_of_orthogonal_veryEven (m : ℕ) :
    Even (Module.End.blockCount (g - 1) m) := by
  obtain ⟨_, _, _, _, _, _, _, _, hbc, _, _⟩ :=
    lagrangian_normalForm_of_orthogonal_even h2 Q hQ hQg hg_unip hg_even
  exact ⟨_, by rw [hbc m, two_mul]⟩

end OrthogonalEven

end Core.HalfSpin
