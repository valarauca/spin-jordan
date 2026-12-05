module

public import OddPJordan.CharZeroAndConnecting
public import OddPJordan.Char3Complete
public import OddPJordan.TowerLifting
public import Mathlib.Algebra.Central.End
public import Mathlib.LinearAlgebra.GeneralLinearGroup.AlgEquiv
public import TauCeti.LinearAlgebra.CliffordAlgebra.Spin.Action
public import TauCeti.LinearAlgebra.CliffordAlgebra.Spin.Basic
public import TauCeti.LinearAlgebra.CliffordAlgebra.Spin.Kernel
public import TauCeti.LinearAlgebra.ExteriorPower.Basis
public import TauCeti.RepresentationTheory.Spin.Structure
public import TauCeti.RepresentationTheory.Spin.Polarization.Exists
public import TauCeti.RepresentationTheory.Spin.Polarization.Split.Even

set_option linter.style.header false

/-!
# Spin Group and Half-Spin Lagrangian Bridge (`solve.md` Propositions 2.1 & 2.2)

Connects Mathlib's `CliffordAlgebra.spinGroup Q` and TauCeti's half-spin modules
`TauCeti.spinPlus Q P` and `TauCeti.spinMinus Q P` directly to the exterior-power models
`OddPBarrier.ExtEven` and `OddPBarrier.ExtOdd` of `⨁ J_{d_i}` (`results/half-spin-oddp-solve.md`
§2 Propositions 2.1 & 2.2, `f21407e`), and lifts the unconditional half-spin separation theorems
(characteristic `0`, characteristic `3`, and general odd-`p` tower-settled families) directly onto
`CliffordAlgebra.spinGroup Q` and `TauCeti.spinPlus` / `TauCeti.spinMinus`.

1. **Exterior Parity Grading Bridge** (`evenOddZeroEquivExtEven`, `evenOddZeroEquivExtOdd`):
   characteristic-free canonical linear equivalences
   `CliffordAlgebra.evenOdd (0 : QuadraticForm K M) 0 ≃ₗ[K] ExtEven K M` and
   `CliffordAlgebra.evenOdd (0 : QuadraticForm K M) 1 ≃ₗ[K] ExtOdd K M`, intertwining
   `ExteriorAlgebra.map f` with `extEven f` and `extOdd f`.
2. **Proposition 2.1 (`solve_prop21_lagrangian_normalForm`)**:
   over ANY field `K` with `[Invertible (2 : K)]`, for any finite-dimensional nondegenerate
   quadratic space `(V, Q)` and any orthogonal unipotent `g` with all Jordan blocks even, the
   Cayley transform `N = (1 - g)(1 + g)⁻¹` yields a `g`-invariant hyperbolic polarization
   `P : TauCeti.SpinPolarizationData Q` (`P.line = ⊥`, `g(P.W) ≤ P.W`, `g(P.W') ≤ P.W'`) with
   `P.W ≃ₗ[K] ∀ i : Fin k, Fin (d i) → K` intertwining `g|_{P.W}` with `⨁ J_{d_i}` (`d_i` even,
   positive), and every Jordan block of `g` automatically has even multiplicity
   (`even_blockCount_of_orthogonal_veryEven`).
3. **Proposition 2.2 (`spinRep_eq_smul_exteriorAlgebra_map`, `spinHalfSpin_equiv_of_polarizations`,
   `solve_prop22_spinGroup_halfSpin_model`)**:
   * On any `u`-adapted polarization `P` (`P.line = ⊥`), `TauCeti.spinRep Q P u` equals
     `c • ExteriorAlgebra.map (g|_{P.W})` for a scalar `c : K` satisfying
     `c ^ 2 * LinearMap.det (g|_{P.W}) = 1` (via the Chevalley reversal form on `⋀·P.W`), so
     `c ^ 2 = 1` for unipotent `g` and `c = 1 ↔ IsUnipotent (TauCeti.spinRep Q P u)`.
   * Any two polarizations `P₁, P₂` of `(V, Q)` with `line = ⊥` and `2 ≤ finrank K V` induce the
     same unordered pair of half-spin representations `{spinPlus, spinMinus}` of
     `CliffordAlgebra.even Q` (via `evenCliffordEquivProdEnd` and Skolem–Noether).
   * Consequently, for ANY polarization `P` (`P.line = ⊥`, `2 ≤ finrank K V`) and ANY
     `u : CliffordAlgebra.spinGroup Q` with unipotent very-even vector action, the pair of
     half-spin operators `{spinPlusAction u, spinMinusAction u}` is conjugate to
     `{c • extEven (⨁ J_{d_i}), c • extOdd (⨁ J_{d_i})}` with `c ^ 2 = 1`.
   * Explicit Siegel transvection construction (`siegelTransvection_mem_spinGroup`,
     `exists_unipotent_spinGroup_of_partition`) realizes any partition `d` as an explicit
     unipotent element of `CliffordAlgebra.spinGroup (TauCeti.splitEvenForm K (∑ i, d i))` over
     every field with `[Invertible (2 : K)]`.
4. **End-to-End Unconditional `Spin(Q)` Separation Theorems**:
   * `solve_thm31_charZero_spinGroup` and `solve_thm31_charZero_spinGroup_ofNondegenerate`:
     unconditional characteristic-`0` half-spin separation `S⁺ ≇ S⁻` directly on
     `CliffordAlgebra.spinGroup Q` and `TauCeti.spinPlus` / `TauCeti.spinMinus`.
   * `solve_thm69_char3_spinGroup`: unconditional characteristic-`3` half-spin separation directly
     on `CliffordAlgebra.spinGroup Q` and `TauCeti.spinPlus` / `TauCeti.spinMinus`.
   * `solve_thm69_tower_spinGroup`: general odd-prime `p` tower-settled half-spin separation
     directly on `CliffordAlgebra.spinGroup Q` and `TauCeti.spinPlus` / `TauCeti.spinMinus`.
-/

@[expose] public section

namespace OddPJordan

open Module SpinJordan OddPBarrier CliffordAlgebra TauCeti
open scoped TensorProduct

/-! ### 1. Exterior Parity Grading Bridge (`evenOdd 0 0 / 1 ≃ ExtEven / ExtOdd`) -/

section ExteriorParityBridge

variable {K M N : Type*} [Field K] [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]

private lemma exteriorAlgebra_ιMulti_mem_evenOdd (r : ℕ) (v : Fin r → M) :
    ExteriorAlgebra.ιMulti K r v ∈
      CliffordAlgebra.evenOdd (0 : QuadraticForm K M) (r : ZMod 2) := by
  induction r with
  | zero =>
    rw [ExteriorAlgebra.ιMulti_apply]
    simpa using SetLike.one_mem_graded (CliffordAlgebra.evenOdd (0 : QuadraticForm K M))
  | succ r ih =>
    rw [ExteriorAlgebra.ιMulti_succ_apply]
    have h1 : ExteriorAlgebra.ι K (v 0) ∈
        CliffordAlgebra.evenOdd (0 : QuadraticForm K M) (1 : ZMod 2) :=
      CliffordAlgebra.ι_mem_evenOdd_one (0 : QuadraticForm K M) (v 0)
    have hmul := SetLike.mul_mem_graded h1 (ih (v ∘ Fin.succ))
    have hcast : (1 : ZMod 2) + (r : ZMod 2) = ((r + 1 : ℕ) : ZMod 2) := by push_cast; ring
    rwa [hcast] at hmul

private lemma exteriorPower_le_evenOdd (r : ℕ) :
    (⋀[K]^r M : Submodule K (ExteriorAlgebra K M)) ≤
      CliffordAlgebra.evenOdd (0 : QuadraticForm K M) (r : ZMod 2) := by
  rw [← exteriorPower.ιMulti_span_fixedDegree K r, Submodule.span_le]
  rintro _ ⟨v, rfl⟩
  exact exteriorAlgebra_ιMulti_mem_evenOdd r v

private lemma even_cast_zmod2 {r : ℕ} (hr : Even r) : (r : ZMod 2) = 0 := by
  obtain ⟨k, rfl⟩ := hr
  push_cast
  have h2 : (2 : ZMod 2) = 0 := by decide
  rw [← two_mul, h2, zero_mul]

private lemma odd_cast_zmod2 {r : ℕ} (hr : Odd r) : (r : ZMod 2) = 1 := by
  obtain ⟨k, rfl⟩ := hr
  push_cast
  have h2 : (2 : ZMod 2) = 0 := by decide
  rw [h2, zero_mul, zero_add]

lemma exteriorAlgebra_map_mem_evenOdd (f : M →ₗ[K] N) {i : ZMod 2}
    {s : ExteriorAlgebra K M}
    (hs : s ∈ CliffordAlgebra.evenOdd (0 : QuadraticForm K M) i) :
    ExteriorAlgebra.map f s ∈ CliffordAlgebra.evenOdd (0 : QuadraticForm K N) i := by
  have htwice : ∀ c : ZMod 2, c + 1 + 1 = c := by decide
  induction s, hs using CliffordAlgebra.evenOdd_induction with
  | range_ι_pow v hv =>
    rcases (by decide : ∀ c : ZMod 2, c = 0 ∨ c = 1) i with rfl | rfl
    · obtain ⟨c, rfl⟩ := CliffordAlgebra.exists_algebraMap_of_mem_range_ι_pow_zero hv
      rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one]
      exact Submodule.smul_mem _ c
        (SetLike.one_mem_graded (CliffordAlgebra.evenOdd (0 : QuadraticForm K N)))
    · obtain ⟨a, rfl⟩ := CliffordAlgebra.exists_ι_of_mem_range_ι_pow_one hv
      rw [ExteriorAlgebra.map_apply_ι]
      exact CliffordAlgebra.ι_mem_evenOdd_one (0 : QuadraticForm K N) (f a)
  | add x y hx hy ihx ihy =>
    rw [map_add]
    exact add_mem ihx ihy
  | ι_mul_ι_mul m₁ m₂ x hx ih =>
    rw [map_mul, map_mul, ExteriorAlgebra.map_apply_ι, ExteriorAlgebra.map_apply_ι, mul_assoc]
    have h1 := CliffordAlgebra.ι_mem_evenOdd_one (0 : QuadraticForm K N) (f m₁)
    have h2 := CliffordAlgebra.ι_mem_evenOdd_one (0 : QuadraticForm K N) (f m₂)
    have hmul := SetLike.mul_mem_graded h1 (SetLike.mul_mem_graded h2 ih)
    have heq : (1 : ZMod 2) + (1 + i) = i := by
      have := htwice i
      calc (1 : ZMod 2) + (1 + i) = i + 1 + 1 := by ring
        _ = i := this
    rwa [heq] at hmul

variable (K M) in
/-- Canonical inclusion `ExtEven K M →ₗ[K] evenOdd 0 0` summing the even exterior powers. -/
noncomputable def extEvenToEvenOdd [FiniteDimensional K M] :
    ExtEven K M →ₗ[K] CliffordAlgebra.evenOdd (0 : QuadraticForm K M) 0 where
  toFun x := ∑ r : {r : Fin (finrank K M + 1) // Even r.1},
    ⟨(x r : ExteriorAlgebra K M), by
      have hle := exteriorPower_le_evenOdd (K := K) (M := M) r.1.1
      rw [even_cast_zmod2 r.2] at hle
      exact hle (x r).2⟩
  map_add' x y := by
    ext
    simp only [Pi.add_apply, AddSubmonoidClass.coe_finsetSum, Submodule.coe_add,
      Finset.sum_add_distrib]
  map_smul' c x := by
    ext
    simp only [Pi.smul_apply, RingHom.id_apply, AddSubmonoidClass.coe_finsetSum, SetLike.val_smul,
      Finset.smul_sum]

variable (K M) in
/-- Canonical inclusion `ExtOdd K M →ₗ[K] evenOdd 0 1` summing the odd exterior powers. -/
noncomputable def extOddToEvenOdd [FiniteDimensional K M] :
    ExtOdd K M →ₗ[K] CliffordAlgebra.evenOdd (0 : QuadraticForm K M) 1 where
  toFun x := ∑ r : {r : Fin (finrank K M + 1) // Odd r.1},
    ⟨(x r : ExteriorAlgebra K M), by
      have hle := exteriorPower_le_evenOdd (K := K) (M := M) r.1.1
      rw [odd_cast_zmod2 r.2] at hle
      exact hle (x r).2⟩
  map_add' x y := by
    ext
    simp only [Pi.add_apply, AddSubmonoidClass.coe_finsetSum, Submodule.coe_add,
      Finset.sum_add_distrib]
  map_smul' c x := by
    ext
    simp only [Pi.smul_apply, RingHom.id_apply, AddSubmonoidClass.coe_finsetSum, SetLike.val_smul,
      Finset.smul_sum]

private lemma extEvenOdd_sum_bijective [FiniteDimensional K M] :
    Function.Bijective
      (((CliffordAlgebra.evenOdd (0 : QuadraticForm K M) 0).subtype.comp (extEvenToEvenOdd K M))
        |>.coprod
        ((CliffordAlgebra.evenOdd (0 : QuadraticForm K M) 1).subtype.comp
          (extOddToEvenOdd K M))) := by
  classical
  set Φ :=
    ((CliffordAlgebra.evenOdd (0 : QuadraticForm K M) 0).subtype.comp (extEvenToEvenOdd K M)).coprod
      ((CliffordAlgebra.evenOdd (0 : QuadraticForm K M) 1).subtype.comp (extOddToEvenOdd K M))
  have hsurj : Function.Surjective Φ := by
    rw [← LinearMap.range_eq_top, eq_top_iff]
    let b := Module.finBasis K M
    rw [← b.ExteriorAlgebra.span_eq, Submodule.span_le]
    rintro _ ⟨S, rfl⟩
    have hcard : S.card < finrank K M + 1 := by
      have hle : S.card ≤ Fintype.card (Fin (finrank K M)) := Finset.card_le_univ S
      rw [Fintype.card_fin] at hle
      omega
    let t : Set.powersetCard (Fin (finrank K M)) S.card := ⟨S, rfl⟩
    have hcoe : (b.exteriorPower S.card t : ExteriorAlgebra K M) = b.ExteriorAlgebra S :=
      (ExteriorAlgebra.basis_eq_coe_basis b t).symm
    rcases Nat.even_or_odd S.card with hev | hodd
    · let r0 : {r : Fin (finrank K M + 1) // Even r.1} := ⟨⟨S.card, hcard⟩, hev⟩
      refine ⟨(Pi.single r0 (b.exteriorPower S.card t), 0), ?_⟩
      change (extEvenToEvenOdd K M (Pi.single r0 (b.exteriorPower S.card t)) :
        ExteriorAlgebra K M) + (extOddToEvenOdd K M 0 : ExteriorAlgebra K M) = _
      rw [map_zero, ZeroMemClass.coe_zero, add_zero]
      simp only [extEvenToEvenOdd, LinearMap.coe_mk, AddHom.coe_mk, AddSubmonoidClass.coe_finsetSum]
      rw [Finset.sum_eq_single r0]
      · rw [Pi.single_eq_same]; exact hcoe
      · intro r _ hne
        simp [Pi.single_eq_of_ne hne]
      · intro hnot; exact absurd (Finset.mem_univ r0) hnot
    · let r0 : {r : Fin (finrank K M + 1) // Odd r.1} := ⟨⟨S.card, hcard⟩, hodd⟩
      refine ⟨(0, Pi.single r0 (b.exteriorPower S.card t)), ?_⟩
      change (extEvenToEvenOdd K M 0 : ExteriorAlgebra K M) +
        (extOddToEvenOdd K M (Pi.single r0 (b.exteriorPower S.card t)) :
          ExteriorAlgebra K M) = _
      rw [map_zero, ZeroMemClass.coe_zero, zero_add]
      simp only [extOddToEvenOdd, LinearMap.coe_mk, AddHom.coe_mk, AddSubmonoidClass.coe_finsetSum]
      rw [Finset.sum_eq_single r0]
      · rw [Pi.single_eq_same]; exact hcoe
      · intro r _ hne
        simp [Pi.single_eq_of_ne hne]
      · intro hnot; exact absurd (Finset.mem_univ r0) hnot
  have hfin : finrank K (ExtEven K M × ExtOdd K M) = finrank K (ExteriorAlgebra K M) := by
    rw [Module.finrank_prod, Module.finrank_pi_fintype, Module.finrank_pi_fintype,
      TauCeti.ExteriorAlgebra.finrank_eq_two_pow]
    have hsum_ev : ∑ r : {r : Fin (finrank K M + 1) // Even r.1},
        finrank K (⋀[K]^r.1.1 M) =
        ∑ r ∈ Finset.univ.filter (fun r : Fin (finrank K M + 1) ↦ Even r.1),
          (finrank K M).choose r.1 := by
      simp_rw [exteriorPower.finrank_eq K M]
      exact (Finset.sum_subtype (Finset.univ.filter (fun r : Fin (finrank K M + 1) ↦ Even r.1))
        (by intro x; simp) (fun r : Fin (finrank K M + 1) ↦ (finrank K M).choose r.1)).symm
    have hsum_odd : ∑ r : {r : Fin (finrank K M + 1) // Odd r.1},
        finrank K (⋀[K]^r.1.1 M) =
        ∑ r ∈ Finset.univ.filter (fun r : Fin (finrank K M + 1) ↦ ¬ Even r.1),
          (finrank K M).choose r.1 := by
      simp_rw [exteriorPower.finrank_eq K M]
      have hpred : Finset.univ.filter (fun r : Fin (finrank K M + 1) ↦ Odd r.1) =
          Finset.univ.filter (fun r : Fin (finrank K M + 1) ↦ ¬ Even r.1) := by
        ext r; simp [Nat.not_even_iff_odd]
      rw [← hpred]
      exact (Finset.sum_subtype (Finset.univ.filter (fun r : Fin (finrank K M + 1) ↦ Odd r.1))
        (by intro x; simp) (fun r : Fin (finrank K M + 1) ↦ (finrank K M).choose r.1)).symm
    rw [hsum_ev, hsum_odd, Finset.sum_filter_add_sum_filter_not, Fin.sum_univ_eq_sum_range,
      Nat.sum_range_choose]
  exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mpr hsurj, hsurj⟩

lemma extEvenToEvenOdd_bijective [FiniteDimensional K M] :
    Function.Bijective (extEvenToEvenOdd K M) := by
  have hbij := extEvenOdd_sum_bijective (K := K) (M := M)
  constructor
  · intro x y hxy
    have h := hbij.1 (a₁ := (x, 0)) (a₂ := (y, 0)) (by
      change (extEvenToEvenOdd K M x : ExteriorAlgebra K M) + (extOddToEvenOdd K M 0 : _) =
        (extEvenToEvenOdd K M y : ExteriorAlgebra K M) + (extOddToEvenOdd K M 0 : _)
      rw [hxy])
    exact congrArg Prod.fst h
  · intro z
    obtain ⟨⟨x, y⟩, hxy⟩ := hbij.2 (z : ExteriorAlgebra K M)
    change (extEvenToEvenOdd K M x : ExteriorAlgebra K M) +
      (extOddToEvenOdd K M y : ExteriorAlgebra K M) = (z : ExteriorAlgebra K M) at hxy
    have hy0 : (extOddToEvenOdd K M y : ExteriorAlgebra K M) = 0 := by
      have hmem0 : (extOddToEvenOdd K M y : ExteriorAlgebra K M) ∈
          CliffordAlgebra.evenOdd (0 : QuadraticForm K M) 0 := by
        have heq : (extOddToEvenOdd K M y : ExteriorAlgebra K M) =
            (z : ExteriorAlgebra K M) - (extEvenToEvenOdd K M x : ExteriorAlgebra K M) := by
          rw [← hxy]; abel
        rw [heq]
        exact Submodule.sub_mem _ z.2 (extEvenToEvenOdd K M x).2
      have hmem1 : (extOddToEvenOdd K M y : ExteriorAlgebra K M) ∈
          CliffordAlgebra.evenOdd (0 : QuadraticForm K M) 1 := (extOddToEvenOdd K M y).2
      have hdisj := (CliffordAlgebra.evenOdd_isCompl (Q := (0 : QuadraticForm K M))).disjoint
      exact (Submodule.mem_bot K).mp (disjoint_iff.mp hdisj ▸ ⟨hmem0, hmem1⟩)
    refine ⟨x, Subtype.ext ?_⟩
    rw [← hxy, hy0, add_zero]

lemma extOddToEvenOdd_bijective [FiniteDimensional K M] :
    Function.Bijective (extOddToEvenOdd K M) := by
  have hbij := extEvenOdd_sum_bijective (K := K) (M := M)
  constructor
  · intro x y hxy
    have h := hbij.1 (a₁ := (0, x)) (a₂ := (0, y)) (by
      change (extEvenToEvenOdd K M 0 : ExteriorAlgebra K M) + (extOddToEvenOdd K M x : _) =
        (extEvenToEvenOdd K M 0 : ExteriorAlgebra K M) + (extOddToEvenOdd K M y : _)
      rw [hxy])
    exact congrArg Prod.snd h
  · intro z
    obtain ⟨⟨x, y⟩, hxy⟩ := hbij.2 (z : ExteriorAlgebra K M)
    change (extEvenToEvenOdd K M x : ExteriorAlgebra K M) +
      (extOddToEvenOdd K M y : ExteriorAlgebra K M) = (z : ExteriorAlgebra K M) at hxy
    have hx0 : (extEvenToEvenOdd K M x : ExteriorAlgebra K M) = 0 := by
      have hmem1 : (extEvenToEvenOdd K M x : ExteriorAlgebra K M) ∈
          CliffordAlgebra.evenOdd (0 : QuadraticForm K M) 1 := by
        have heq : (extEvenToEvenOdd K M x : ExteriorAlgebra K M) =
            (z : ExteriorAlgebra K M) - (extOddToEvenOdd K M y : ExteriorAlgebra K M) := by
          rw [← hxy]; abel
        rw [heq]
        exact Submodule.sub_mem _ z.2 (extOddToEvenOdd K M y).2
      have hmem0 : (extEvenToEvenOdd K M x : ExteriorAlgebra K M) ∈
          CliffordAlgebra.evenOdd (0 : QuadraticForm K M) 0 := (extEvenToEvenOdd K M x).2
      have hdisj := (CliffordAlgebra.evenOdd_isCompl (Q := (0 : QuadraticForm K M))).disjoint
      exact (Submodule.mem_bot K).mp (disjoint_iff.mp hdisj ▸ ⟨hmem0, hmem1⟩)
    refine ⟨y, Subtype.ext ?_⟩
    rw [← hxy, hx0, zero_add]

variable (K M) in
/-- **Canonical Even Exterior Equivalence**: `evenOdd 0 0 ≃ₗ[K] ExtEven K M`. -/
noncomputable def evenOddZeroEquivExtEven [FiniteDimensional K M] :
    CliffordAlgebra.evenOdd (0 : QuadraticForm K M) 0 ≃ₗ[K] ExtEven K M :=
  (LinearEquiv.ofBijective (extEvenToEvenOdd K M) extEvenToEvenOdd_bijective).symm

variable (K M) in
/-- **Canonical Odd Exterior Equivalence**: `evenOdd 0 1 ≃ₗ[K] ExtOdd K M`. -/
noncomputable def evenOddZeroEquivExtOdd [FiniteDimensional K M] :
    CliffordAlgebra.evenOdd (0 : QuadraticForm K M) 1 ≃ₗ[K] ExtOdd K M :=
  (LinearEquiv.ofBijective (extOddToEvenOdd K M) extOddToEvenOdd_bijective).symm

/-- `evenOddZeroEquivExtEven` intertwines `ExteriorAlgebra.map f` with `extEven f`. -/
theorem evenOddZeroEquivExtEven_map [FiniteDimensional K M] (f : Module.End K M)
    (s : CliffordAlgebra.evenOdd (0 : QuadraticForm K M) 0) :
    evenOddZeroEquivExtEven K M ⟨ExteriorAlgebra.map f s, exteriorAlgebra_map_mem_evenOdd f s.2⟩ =
      extEven f (evenOddZeroEquivExtEven K M s) := by
  apply (evenOddZeroEquivExtEven K M).symm.injective
  rw [LinearEquiv.symm_apply_apply]
  ext
  change ExteriorAlgebra.map f (s : ExteriorAlgebra K M) =
    (extEvenToEvenOdd K M (extEven f (evenOddZeroEquivExtEven K M s)) : ExteriorAlgebra K M)
  have hs : (s : ExteriorAlgebra K M) =
      (extEvenToEvenOdd K M (evenOddZeroEquivExtEven K M s) : ExteriorAlgebra K M) :=
    congrArg Subtype.val ((evenOddZeroEquivExtEven K M).symm_apply_apply s).symm
  conv_lhs => rw [hs]
  simp only [extEvenToEvenOdd, extEven, extMap, LinearMap.coe_mk, AddHom.coe_mk,
    AddSubmonoidClass.coe_finsetSum, map_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  exact (exteriorPower.coe_map f _).symm

/-- `evenOddZeroEquivExtOdd` intertwines `ExteriorAlgebra.map f` with `extOdd f`. -/
theorem evenOddZeroEquivExtOdd_map [FiniteDimensional K M] (f : Module.End K M)
    (s : CliffordAlgebra.evenOdd (0 : QuadraticForm K M) 1) :
    evenOddZeroEquivExtOdd K M ⟨ExteriorAlgebra.map f s, exteriorAlgebra_map_mem_evenOdd f s.2⟩ =
      extOdd f (evenOddZeroEquivExtOdd K M s) := by
  apply (evenOddZeroEquivExtOdd K M).symm.injective
  rw [LinearEquiv.symm_apply_apply]
  ext
  change ExteriorAlgebra.map f (s : ExteriorAlgebra K M) =
    (extOddToEvenOdd K M (extOdd f (evenOddZeroEquivExtOdd K M s)) : ExteriorAlgebra K M)
  have hs : (s : ExteriorAlgebra K M) =
      (extOddToEvenOdd K M (evenOddZeroEquivExtOdd K M s) : ExteriorAlgebra K M) :=
    congrArg Subtype.val ((evenOddZeroEquivExtOdd K M).symm_apply_apply s).symm
  conv_lhs => rw [hs]
  simp only [extOddToEvenOdd, extOdd, extMap, LinearMap.coe_mk, AddHom.coe_mk,
    AddSubmonoidClass.coe_finsetSum, map_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  exact (exteriorPower.coe_map f _).symm

/-- Transport `ExtEven` along a linear equivalence `e : M ≃ₗ[K] N`. -/
noncomputable def extEvenCongr [FiniteDimensional K M] [FiniteDimensional K N]
    (e : M ≃ₗ[K] N) : ExtEven K M ≃ₗ[K] ExtEven K N :=
  (evenOddZeroEquivExtEven K M).symm.trans <|
    (LinearEquiv.ofBijective
      ((ExteriorAlgebra.map e.toLinearMap).toLinearMap.restrict
        fun s hs ↦ exteriorAlgebra_map_mem_evenOdd e.toLinearMap hs)
      ⟨fun x y hxy ↦ Subtype.ext <| by
          have h := congrArg (ExteriorAlgebra.map e.symm.toLinearMap) (congrArg Subtype.val hxy)
          change ExteriorAlgebra.map e.symm.toLinearMap (ExteriorAlgebra.map e.toLinearMap x) =
            ExteriorAlgebra.map e.symm.toLinearMap (ExteriorAlgebra.map e.toLinearMap y) at h
          rw [← AlgHom.comp_apply, ← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map] at h
          simpa using h,
       fun y ↦ ⟨⟨ExteriorAlgebra.map e.symm.toLinearMap y,
          exteriorAlgebra_map_mem_evenOdd e.symm.toLinearMap y.2⟩,
          Subtype.ext <| by
            change ExteriorAlgebra.map e.toLinearMap (ExteriorAlgebra.map e.symm.toLinearMap y) = y
            rw [← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map]
            simp⟩⟩).trans (evenOddZeroEquivExtEven K N)

/-- Transport `ExtOdd` along a linear equivalence `e : M ≃ₗ[K] N`. -/
noncomputable def extOddCongr [FiniteDimensional K M] [FiniteDimensional K N]
    (e : M ≃ₗ[K] N) : ExtOdd K M ≃ₗ[K] ExtOdd K N :=
  (evenOddZeroEquivExtOdd K M).symm.trans <|
    (LinearEquiv.ofBijective
      ((ExteriorAlgebra.map e.toLinearMap).toLinearMap.restrict
        fun s hs ↦ exteriorAlgebra_map_mem_evenOdd e.toLinearMap hs)
      ⟨fun x y hxy ↦ Subtype.ext <| by
          have h := congrArg (ExteriorAlgebra.map e.symm.toLinearMap) (congrArg Subtype.val hxy)
          change ExteriorAlgebra.map e.symm.toLinearMap (ExteriorAlgebra.map e.toLinearMap x) =
            ExteriorAlgebra.map e.symm.toLinearMap (ExteriorAlgebra.map e.toLinearMap y) at h
          rw [← AlgHom.comp_apply, ← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map] at h
          simpa using h,
       fun y ↦ ⟨⟨ExteriorAlgebra.map e.symm.toLinearMap y,
          exteriorAlgebra_map_mem_evenOdd e.symm.toLinearMap y.2⟩,
          Subtype.ext <| by
            change ExteriorAlgebra.map e.toLinearMap (ExteriorAlgebra.map e.symm.toLinearMap y) = y
            rw [← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map]
            simp⟩⟩).trans (evenOddZeroEquivExtOdd K N)

theorem extEvenCongr_map [FiniteDimensional K M] [FiniteDimensional K N]
    (e : M ≃ₗ[K] N) {f : Module.End K M} {g : Module.End K N}
    (hfg : ∀ x, e (f x) = g (e x)) (z : ExtEven K M) :
    extEvenCongr e (extEven f z) = extEven g (extEvenCongr e z) := by
  have hcomp : e.toLinearMap.comp f = g.comp e.toLinearMap := LinearMap.ext hfg
  set w := (evenOddZeroEquivExtEven K M).symm z
  have h1 : (evenOddZeroEquivExtEven K M).symm (extEven f z) =
      ⟨ExteriorAlgebra.map f w, exteriorAlgebra_map_mem_evenOdd f w.2⟩ := by
    apply (evenOddZeroEquivExtEven K M).injective
    rw [LinearEquiv.apply_symm_apply, evenOddZeroEquivExtEven_map, LinearEquiv.apply_symm_apply]
  have hval : ExteriorAlgebra.map e.toLinearMap (ExteriorAlgebra.map f w) =
      ExteriorAlgebra.map g (ExteriorAlgebra.map e.toLinearMap w) := by
    rw [← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map, hcomp, ← ExteriorAlgebra.map_comp_map,
      AlgHom.comp_apply]
  have hsub : (⟨ExteriorAlgebra.map e.toLinearMap (ExteriorAlgebra.map f w),
        exteriorAlgebra_map_mem_evenOdd e.toLinearMap (exteriorAlgebra_map_mem_evenOdd f w.2)⟩ :
        CliffordAlgebra.evenOdd (0 : QuadraticForm K N) 0) =
      ⟨ExteriorAlgebra.map g (ExteriorAlgebra.map e.toLinearMap w),
        exteriorAlgebra_map_mem_evenOdd g (exteriorAlgebra_map_mem_evenOdd e.toLinearMap w.2)⟩ :=
    Subtype.ext hval
  have hL : extEvenCongr e (extEven f z) =
      evenOddZeroEquivExtEven K N
        ⟨ExteriorAlgebra.map e.toLinearMap (ExteriorAlgebra.map f w),
          exteriorAlgebra_map_mem_evenOdd e.toLinearMap
            (exteriorAlgebra_map_mem_evenOdd f w.2)⟩ := by
    simp only [extEvenCongr, LinearEquiv.trans_apply, h1]
    rfl
  rw [hL, hsub]
  exact evenOddZeroEquivExtEven_map g
    ⟨ExteriorAlgebra.map e.toLinearMap w, exteriorAlgebra_map_mem_evenOdd e.toLinearMap w.2⟩

theorem extOddCongr_map [FiniteDimensional K M] [FiniteDimensional K N]
    (e : M ≃ₗ[K] N) {f : Module.End K M} {g : Module.End K N}
    (hfg : ∀ x, e (f x) = g (e x)) (z : ExtOdd K M) :
    extOddCongr e (extOdd f z) = extOdd g (extOddCongr e z) := by
  have hcomp : e.toLinearMap.comp f = g.comp e.toLinearMap := LinearMap.ext hfg
  set w := (evenOddZeroEquivExtOdd K M).symm z
  have h1 : (evenOddZeroEquivExtOdd K M).symm (extOdd f z) =
      ⟨ExteriorAlgebra.map f w, exteriorAlgebra_map_mem_evenOdd f w.2⟩ := by
    apply (evenOddZeroEquivExtOdd K M).injective
    rw [LinearEquiv.apply_symm_apply, evenOddZeroEquivExtOdd_map, LinearEquiv.apply_symm_apply]
  have hval : ExteriorAlgebra.map e.toLinearMap (ExteriorAlgebra.map f w) =
      ExteriorAlgebra.map g (ExteriorAlgebra.map e.toLinearMap w) := by
    rw [← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map, hcomp, ← ExteriorAlgebra.map_comp_map,
      AlgHom.comp_apply]
  have hsub : (⟨ExteriorAlgebra.map e.toLinearMap (ExteriorAlgebra.map f w),
        exteriorAlgebra_map_mem_evenOdd e.toLinearMap (exteriorAlgebra_map_mem_evenOdd f w.2)⟩ :
        CliffordAlgebra.evenOdd (0 : QuadraticForm K N) 1) =
      ⟨ExteriorAlgebra.map g (ExteriorAlgebra.map e.toLinearMap w),
        exteriorAlgebra_map_mem_evenOdd g (exteriorAlgebra_map_mem_evenOdd e.toLinearMap w.2)⟩ :=
    Subtype.ext hval
  have hL : extOddCongr e (extOdd f z) =
      evenOddZeroEquivExtOdd K N
        ⟨ExteriorAlgebra.map e.toLinearMap (ExteriorAlgebra.map f w),
          exteriorAlgebra_map_mem_evenOdd e.toLinearMap
            (exteriorAlgebra_map_mem_evenOdd f w.2)⟩ := by
    simp only [extOddCongr, LinearEquiv.trans_apply, h1]
    rfl
  rw [hL, hsub]
  exact evenOddZeroEquivExtOdd_map g
    ⟨ExteriorAlgebra.map e.toLinearMap w, exteriorAlgebra_map_mem_evenOdd e.toLinearMap w.2⟩

end ExteriorParityBridge

/-! ### 2. Cayley Transform and Proposition 2.1 (Orthogonal Unipotent Normal Form) -/

section Prop21LagrangianNormalForm

variable {K V : Type*} [Field K] [Invertible (2 : K)] [AddCommGroup V] [Module K V]

lemma isUnit_one_add_of_isUnipotent {g : Module.End K V} (hg : IsUnipotent g) :
    IsUnit (1 + g) := by
  have hnil : IsNilpotent ((⅟(2 : K)) • (g - 1)) := by
    obtain ⟨n, hn⟩ := hg
    exact ⟨n, by rw [smul_pow, hn, smul_zero]⟩
  have h1 : IsUnit (1 + (⅟(2 : K)) • (g - 1)) := hnil.isUnit_one_add
  have h2 : (1 + g : Module.End K V) =
      algebraMap K (Module.End K V) 2 * (1 + (⅟(2 : K)) • (g - 1)) := by
    rw [← Algebra.smul_def, smul_add, smul_smul, mul_invOf_self, one_smul]
    ext v
    simp only [LinearMap.add_apply, LinearMap.smul_apply, Module.End.one_apply,
      LinearMap.sub_apply]
    module
  rw [h2]
  exact ((isUnit_of_invertible (2 : K)).map (algebraMap K (Module.End K V))).mul h1

/-- **Cayley transform** `N = (1 - g)(1 + g)⁻¹` of a unipotent endomorphism `g` in
characteristic `≠ 2`. -/
noncomputable def cayleyNilpotent {g : Module.End K V} (hg : IsUnipotent g) : Module.End K V :=
  (1 - g) * (↑((isUnit_one_add_of_isUnipotent hg).unit⁻¹) : Module.End K V)

private lemma cayleyNilpotent_commute_one_add {g : Module.End K V} (hg : IsUnipotent g) :
    Commute (1 - g) (↑((isUnit_one_add_of_isUnipotent hg).unit⁻¹) : Module.End K V) := by
  have hcomm : Commute (1 - g) (↑(isUnit_one_add_of_isUnipotent hg).unit : Module.End K V) := by
    change (1 - g) * (1 + g) = (1 + g) * (1 - g)
    noncomm_ring
  exact hcomm.units_inv_right

lemma cayleyNilpotent_mul_one_add {g : Module.End K V} (hg : IsUnipotent g) :
    cayleyNilpotent hg * (1 + g) = 1 - g := by
  rw [cayleyNilpotent, mul_assoc]
  have h : (↑((isUnit_one_add_of_isUnipotent hg).unit⁻¹) : Module.End K V) * (1 + g) = 1 := by
    change (↑((isUnit_one_add_of_isUnipotent hg).unit⁻¹) : Module.End K V) *
      ↑(isUnit_one_add_of_isUnipotent hg).unit = 1
    exact Units.inv_mul _
  rw [h, mul_one]

lemma one_add_mul_cayleyNilpotent {g : Module.End K V} (hg : IsUnipotent g) :
    (1 + g) * cayleyNilpotent hg = 1 - g := by
  rw [cayleyNilpotent, (cayleyNilpotent_commute_one_add hg).eq, ← mul_assoc]
  have h : (1 + g) * (↑((isUnit_one_add_of_isUnipotent hg).unit⁻¹) : Module.End K V) = 1 := by
    change (↑(isUnit_one_add_of_isUnipotent hg).unit : Module.End K V) *
      ↑((isUnit_one_add_of_isUnipotent hg).unit⁻¹) = 1
    exact Units.mul_inv _
  rw [h, one_mul]

lemma isNilpotent_cayleyNilpotent {g : Module.End K V} (hg : IsUnipotent g) :
    IsNilpotent (cayleyNilpotent hg) := by
  have hg' := hg
  obtain ⟨n, hn⟩ := hg'
  refine ⟨n, ?_⟩
  rw [cayleyNilpotent, (cayleyNilpotent_commute_one_add hg).mul_pow]
  have h1 : (1 - g) ^ n = 0 := by
    have : 1 - g = -(g - 1) := by abel
    rw [this, neg_pow, hn, mul_zero]
  rw [h1, zero_mul]

lemma cayleyNilpotent_pow_eq {g : Module.End K V} (hg : IsUnipotent g) (k : ℕ) :
    cayleyNilpotent hg ^ k =
      ((-(↑((isUnit_one_add_of_isUnipotent hg).unit⁻¹) : Module.End K V)) ^ k) * (g - 1) ^ k := by
  have hsub : 1 - g = -(g - 1) := by abel
  set inv : Module.End K V := ↑((isUnit_one_add_of_isUnipotent hg).unit⁻¹)
  have hc1 : (1 - g) * inv = inv * (1 - g) := (cayleyNilpotent_commute_one_add hg).eq
  have hcomm : Commute (-inv) (g - 1) := by
    change (-inv) * (g - 1) = (g - 1) * (-inv)
    rw [neg_mul, mul_neg]
    congr 1
    have h1 : -(g - 1) * inv = inv * -(g - 1) := by rwa [← hsub]
    rw [neg_mul, mul_neg] at h1
    exact (neg_inj.mp h1).symm
  calc cayleyNilpotent hg ^ k
      = ((1 - g) * inv) ^ k := rfl
    _ = ((-inv) * (g - 1)) ^ k := by
        congr 1
        rw [hc1, hsub, mul_neg, neg_mul]
    _ = ((-inv) ^ k) * (g - 1) ^ k := hcomm.mul_pow k

lemma blockCount_one_add_cayleyNilpotent [FiniteDimensional K V] {g : Module.End K V}
    (hg : IsUnipotent g) (d : ℕ) :
    blockCount (1 + cayleyNilpotent hg) d = blockCount g d := by
  have hrank : ∀ k, rankSeq (1 + cayleyNilpotent hg) k = rankSeq g k := fun k ↦ by
    rw [rankSeq, rankSeq, add_sub_cancel_left, cayleyNilpotent_pow_eq hg k]
    have hunit : IsUnit ((-(↑((isUnit_one_add_of_isUnipotent hg).unit⁻¹) : Module.End K V)) ^ k) :=
      (((isUnit_one_add_of_isUnipotent hg).unit⁻¹).isUnit.neg).pow k
    let e : V ≃ₗ[K] V := LinearMap.GeneralLinearGroup.generalLinearEquiv K V hunit.unit
    have hrange : LinearMap.range (((-(↑((isUnit_one_add_of_isUnipotent hg).unit⁻¹) :
        Module.End K V)) ^ k) * (g - 1) ^ k) =
        (LinearMap.range ((g - 1) ^ k)).map e.toLinearMap := by
      ext v
      simp only [LinearMap.mem_range, Module.End.mul_apply, Submodule.mem_map, LinearEquiv.coe_coe]
      constructor
      · rintro ⟨x, rfl⟩
        exact ⟨((g - 1) ^ k) x, ⟨x, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
        exact ⟨x, rfl⟩
    rw [hrange, LinearEquiv.finrank_map_eq]
  simp only [blockCount, hrank]

omit [Invertible (2 : K)] in
private lemma submodule_map_le_of_inv_one_add_nilp {A : Module.End K V}
    (hA : IsNilpotent A) {U : Submodule K V} (hU : U.map A ≤ U) :
    U.map (↑(hA.isUnit_one_add.unit⁻¹) : Module.End K V) ≤ U := by
  have hA' := hA
  obtain ⟨m, hm⟩ := hA'
  have hpow : ∀ k, U.map ((-A) ^ k) ≤ U := fun k ↦ by
    induction k with
    | zero =>
      rw [pow_zero]
      exact le_of_eq (Submodule.map_id U)
    | succ k ih =>
      rw [pow_succ', Module.End.mul_eq_comp, Submodule.map_comp]
      refine (Submodule.map_mono ih).trans ?_
      rintro _ ⟨u, hu, rfl⟩
      simpa using Submodule.neg_mem U (hU ⟨u, hu, rfl⟩)
  let S : Module.End K V := ∑ j ∈ Finset.range m, (-A) ^ j
  have hmul : (1 + A) * S = 1 := by
    have hgeom : (1 + A) * S = 1 - (-A) ^ m := by
      simp only [S]
      clear hm hU hpow
      induction m with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ, mul_add, ih, add_mul, one_mul]
        have hstep : A * (-A) ^ k = -((-A) ^ (k + 1)) := by
          rw [pow_succ', neg_mul, neg_neg]
        rw [hstep]
        abel
    rw [hgeom, neg_pow, hm, mul_zero, sub_zero]
  have hS : (↑(hA.isUnit_one_add.unit⁻¹) : Module.End K V) = S := by
    have h1 := congrArg (fun f ↦ (↑(hA.isUnit_one_add.unit⁻¹) : Module.End K V) * f) hmul
    rw [← mul_assoc] at h1
    have hinv : (↑(hA.isUnit_one_add.unit⁻¹) : Module.End K V) * (1 + A) = 1 :=
      hA.isUnit_one_add.unit.inv_mul
    rw [hinv, one_mul, mul_one] at h1
    exact h1.symm
  rw [hS]
  rintro _ ⟨u, hu, rfl⟩
  simp only [S, LinearMap.sum_apply]
  exact Submodule.sum_mem _ fun j _ ↦ hpow j ⟨u, hu, rfl⟩

lemma submodule_map_le_iff_cayley {g : Module.End K V} (hg : IsUnipotent g) (U : Submodule K V) :
    U.map g ≤ U ↔ U.map (cayleyNilpotent hg) ≤ U := by
  have hg_sub : U.map g ≤ U ↔ U.map (g - 1) ≤ U := by
    constructor
    · rintro h _ ⟨u, hu, rfl⟩
      simpa using Submodule.sub_mem U (h ⟨u, hu, rfl⟩) hu
    · rintro h _ ⟨u, hu, rfl⟩
      have h1 := Submodule.add_mem U (h ⟨u, hu, rfl⟩) hu
      simpa using h1
  constructor
  · intro hgU
    have hsubU : U.map (g - 1) ≤ U := hg_sub.mp hgU
    have hnil : IsNilpotent ((⅟(2 : K)) • (g - 1)) := by
      obtain ⟨m, hm⟩ := hg
      exact ⟨m, by rw [smul_pow, hm, smul_zero]⟩
    have hnilU : U.map ((⅟(2 : K)) • (g - 1)) ≤ U := by
      rintro _ ⟨u, hu, rfl⟩
      exact Submodule.smul_mem U _ (hsubU ⟨u, hu, rfl⟩)
    have hinv_eq : (↑((isUnit_one_add_of_isUnipotent hg).unit⁻¹) : Module.End K V) =
        (⅟(2 : K)) • (↑(hnil.isUnit_one_add.unit⁻¹) : Module.End K V) := by
      have h2 : (1 + g : Module.End K V) = (2 : K) • (1 + (⅟(2 : K)) • (g - 1)) := by
        rw [smul_add, smul_smul, mul_invOf_self, one_smul]
        ext v
        simp only [LinearMap.add_apply, LinearMap.smul_apply, Module.End.one_apply,
          LinearMap.sub_apply]
        module
      apply (isUnit_one_add_of_isUnipotent hg).mul_left_cancel
      change (1 + g) * (↑((isUnit_one_add_of_isUnipotent hg).unit⁻¹) : Module.End K V) =
        (1 + g) * ((⅟(2 : K)) • (↑(hnil.isUnit_one_add.unit⁻¹) : Module.End K V))
      have hL : (1 + g) * (↑((isUnit_one_add_of_isUnipotent hg).unit⁻¹) : Module.End K V) = 1 :=
        (isUnit_one_add_of_isUnipotent hg).unit.mul_inv
      rw [hL, h2, mul_smul_comm, smul_mul_assoc, smul_smul, invOf_mul_self, one_smul]
      exact (hnil.isUnit_one_add.unit.mul_inv).symm
    have hinvU : U.map (↑((isUnit_one_add_of_isUnipotent hg).unit⁻¹) : Module.End K V) ≤ U := by
      rw [hinv_eq]
      rintro _ ⟨u, hu, rfl⟩
      exact Submodule.smul_mem U _ (submodule_map_le_of_inv_one_add_nilp hnil hnilU ⟨u, hu, rfl⟩)
    rw [cayleyNilpotent, Module.End.mul_eq_comp, Submodule.map_comp]
    refine (Submodule.map_mono hinvU).trans ?_
    rintro _ ⟨u, hu, rfl⟩
    simpa using Submodule.sub_mem U hu (hgU ⟨u, hu, rfl⟩)
  · intro hNU
    have hnilN : IsNilpotent (cayleyNilpotent hg) := isNilpotent_cayleyNilpotent hg
    have hinvN : U.map (↑(hnilN.isUnit_one_add.unit⁻¹) : Module.End K V) ≤ U :=
      submodule_map_le_of_inv_one_add_nilp hnilN hNU
    have hg_eq : g = (1 - cayleyNilpotent hg) *
        (↑(hnilN.isUnit_one_add.unit⁻¹) : Module.End K V) := by
      have hmul : g * (1 + cayleyNilpotent hg) = 1 - cayleyNilpotent hg := by
        have h1 := one_add_mul_cayleyNilpotent hg
        rw [add_mul, one_mul] at h1
        rw [mul_add, mul_one]
        calc g + g * cayleyNilpotent hg
            = g + ((1 - g) - cayleyNilpotent hg) := by congr 1; rw [← h1]; abel
          _ = 1 - cayleyNilpotent hg := by abel
      have hmul1 : (1 + cayleyNilpotent hg) *
          (↑(hnilN.isUnit_one_add.unit⁻¹) : Module.End K V) = 1 :=
        hnilN.isUnit_one_add.unit.mul_inv
      calc g = g * ((1 + cayleyNilpotent hg) *
              (↑(hnilN.isUnit_one_add.unit⁻¹) : Module.End K V)) := by
            rw [hmul1, mul_one]
        _ = (1 - cayleyNilpotent hg) * (↑(hnilN.isUnit_one_add.unit⁻¹) : Module.End K V) := by
            rw [← mul_assoc, hmul]
    rw [hg_eq, Module.End.mul_eq_comp, Submodule.map_comp]
    refine (Submodule.map_mono hinvN).trans ?_
    rintro _ ⟨u, hu, rfl⟩
    simpa using Submodule.sub_mem U hu (hNU ⟨u, hu, rfl⟩)

lemma cayleyNilpotent_skewAdjoint (B : LinearMap.BilinForm K V) {g : Module.End K V}
    (hg : IsUnipotent g) (hB : ∀ x y, B (g x) (g y) = B x y) (x y : V) :
    B (cayleyNilpotent hg x) y + B x (cayleyNilpotent hg y) = 0 := by
  let inv : Module.End K V := ↑((isUnit_one_add_of_isUnipotent hg).unit⁻¹)
  let u := inv x
  let v := inv y
  have hmul : (1 + g) * inv = 1 := (isUnit_one_add_of_isUnipotent hg).unit.mul_inv
  have hx : x = u + g u := by
    have h := LinearMap.congr_fun hmul x
    change u + g u = x at h
    exact h.symm
  have hy : y = v + g v := by
    have h := LinearMap.congr_fun hmul y
    change v + g v = y at h
    exact h.symm
  have hNx : cayleyNilpotent hg x = u - g u := rfl
  have hNy : cayleyNilpotent hg y = v - g v := rfl
  rw [hNx, hNy, hx, hy]
  simp only [map_sub, map_add, LinearMap.sub_apply, LinearMap.add_apply, hB u v]
  ring

omit [Invertible (2 : K)] in
private lemma skewAdjoint_pow {B : LinearMap.BilinForm K V} {N : Module.End K V}
    (hskew : ∀ x y, B (N x) y + B x (N y) = 0) (k : ℕ) (x y : V) :
    B ((N ^ k) x) y = (-1 : K) ^ k * B x ((N ^ k) y) := by
  induction k generalizing x y with
  | zero => simp
  | succ k ih =>
    conv_lhs => rw [pow_succ', Module.End.mul_apply]
    have h1 : B (N ((N ^ k) x)) y = -B ((N ^ k) x) (N y) :=
      eq_neg_of_add_eq_zero_left (hskew _ _)
    rw [h1, ih x (N y)]
    have hpowN : (N ^ k) (N y) = (N ^ (k + 1)) y := by rw [pow_succ, Module.End.mul_apply]
    rw [hpowN, pow_succ (-1 : K) k]
    ring

private lemma skewAdjoint_symm_pow_self_odd {B : LinearMap.BilinForm K V}
    (hsym : ∀ x y, B x y = B y x) {N : Module.End K V}
    (hskew : ∀ x y, B (N x) y + B x (N y) = 0) {k : ℕ} (hk : Odd k) (x : V) :
    B x ((N ^ k) x) = 0 := by
  have h1 : B x ((N ^ k) x) = B ((N ^ k) x) x := (hsym _ _).symm
  rw [skewAdjoint_pow hskew k x x, hk.neg_one_pow, neg_one_mul] at h1
  have h2 : (2 : K) * B x ((N ^ k) x) = 0 := by linear_combination h1
  have := congrArg (⅟(2 : K) * ·) h2
  simpa [← mul_assoc] using this

omit [Invertible (2 : K)] in
private lemma skewAdjoint_symm_swap_pow {B : LinearMap.BilinForm K V}
    (hsym : ∀ x y, B x y = B y x) {N : Module.End K V}
    (hskew : ∀ x y, B (N x) y + B x (N y) = 0) (r s : ℕ) (x y : V) :
    B ((N ^ r) y) ((N ^ s) x) = (-1 : K) ^ s * B x ((N ^ (r + s)) y) := by
  rw [skewAdjoint_pow hskew r y ((N ^ s) x), ← Module.End.mul_apply, ← pow_add,
    hsym y _, skewAdjoint_pow hskew (r + s) x y, pow_add]
  have hsq : (-1 : K) ^ r * (-1 : K) ^ r = 1 := by
    rw [← mul_pow]; norm_num
  calc (-1 : K) ^ r * ((-1 : K) ^ r * (-1 : K) ^ s * B x ((N ^ (r + s)) y))
      = ((-1 : K) ^ r * (-1 : K) ^ r) * ((-1 : K) ^ s * B x ((N ^ (r + s)) y)) := by ring
    _ = (-1 : K) ^ s * B x ((N ^ (r + s)) y) := by rw [hsq, one_mul]

private lemma isotropize_first {B : LinearMap.BilinForm K V} (hsym : ∀ x y, B x y = B y x)
    {N : Module.End K V} (hskew : ∀ x y, B (N x) y + B x (N y) = 0)
    {m : ℕ} (hm_even : Even m) (hm2 : 2 ≤ m) (hNm : N ^ m = 0)
    (x y : V) (hxy : B x ((N ^ (m - 1)) y) = 1) :
    ∃ x' : V, B x' ((N ^ (m - 1)) y) = 1 ∧ ∀ s, B x' ((N ^ s) x') = 0 := by
  have hNge : ∀ t, m ≤ t → N ^ t = 0 := fun t ht ↦ by
    rw [show t = (t - m) + m by omega, pow_add, hNm, mul_zero]
  have hstep : ∀ k, 2 * k ≤ m →
      ∃ x' : V, B x' ((N ^ (m - 1)) y) = 1 ∧ ∀ s, m - 2 * k ≤ s → B x' ((N ^ s) x') = 0 := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨x, hxy, fun s hs ↦ ?_⟩
      rw [hNge s (by omega), LinearMap.zero_apply, map_zero]
    | succ k ih =>
      intro hk
      obtain ⟨x₁, hx₁y, hx₁_iso⟩ := ih (by omega)
      set s₀ := m - 2 * (k + 1)
      set r := 2 * k + 1
      have hs₀_even : Even s₀ := by obtain ⟨t, ht⟩ := hm_even; refine ⟨t - (k + 1), by omega⟩
      have hr_ge : 1 ≤ r := by omega
      have hs₀r : s₀ + r = m - 1 := by omega
      let c : K := -(⅟(2 : K)) * B x₁ ((N ^ s₀) x₁)
      let x₂ : V := x₁ + c • (N ^ r) y
      refine ⟨x₂, ?_, ?_⟩
      · simp only [x₂, map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
          hx₁y]
        rw [skewAdjoint_pow hskew r y _, ← Module.End.mul_apply, ← pow_add,
          hNge (r + (m - 1)) (by omega), LinearMap.zero_apply, map_zero, mul_zero, mul_zero,
          add_zero]
      · intro s hs
        rcases Nat.even_or_odd s with hs_ev | hs_odd
        · by_cases hgt : s₀ < s
          · have hge_prev : m - 2 * k ≤ s := by
              obtain ⟨a, ha⟩ := hs_ev
              obtain ⟨b, hb⟩ := hs₀_even
              omega
            have hsr : m ≤ s + r := by omega
            have hs2r : m ≤ r + (s + r) := by omega
            simp only [x₂, map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply,
              smul_eq_mul, hx₁_iso s hge_prev]
            rw [← Module.End.mul_apply, ← pow_add, hNge (s + r) hsr, LinearMap.zero_apply,
              map_zero, map_zero, skewAdjoint_symm_swap_pow hsym hskew r s x₁ y,
              hNge (r + s) (by omega), LinearMap.zero_apply, map_zero]
            ring
          · have hseq : s = s₀ := by omega
            subst hseq
            simp only [x₂, map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply,
              smul_eq_mul]
            rw [← Module.End.mul_apply, ← pow_add, hs₀r, hx₁y,
              skewAdjoint_symm_swap_pow hsym hskew r s₀ x₁ y,
              show r + s₀ = m - 1 by omega, hx₁y, hs₀_even.neg_one_pow, one_mul,
              skewAdjoint_pow hskew r y _, ← Module.End.mul_apply, ← pow_add,
              hNge (r + (m - 1)) (by omega), LinearMap.zero_apply, map_zero, mul_zero, mul_zero,
              add_zero]
            simp only [c]
            have h2inv : (2 : K) * ⅟(2 : K) = 1 := mul_invOf_self 2
            linear_combination -B x₁ ((N ^ s₀) x₁) * h2inv
        · exact skewAdjoint_symm_pow_self_odd hsym hskew hs_odd x₂
  obtain ⟨t, ht⟩ := hm_even
  obtain ⟨x', hx'y, hx'0⟩ := hstep t (by omega)
  exact ⟨x', hx'y, fun s ↦ hx'0 s (by omega)⟩

private lemma isotropize_pair {B : LinearMap.BilinForm K V} (hsym : ∀ x y, B x y = B y x)
    {N : Module.End K V} (hskew : ∀ x y, B (N x) y + B x (N y) = 0)
    {m : ℕ} (hm_even : Even m) (hm2 : 2 ≤ m) (hNm : N ^ m = 0)
    (x y : V) (hxy : B x ((N ^ (m - 1)) y) = 1) :
    ∃ x' y' : V, B x' ((N ^ (m - 1)) y') = 1 ∧
      (∀ s, B x' ((N ^ s) x') = 0) ∧ (∀ s, B y' ((N ^ s) y') = 0) := by
  obtain ⟨x', hx'y, hx'0⟩ := isotropize_first hsym hskew hm_even hm2 hNm x y hxy
  have hm1_odd : Odd (m - 1) := by obtain ⟨t, ht⟩ := hm_even; refine ⟨t - 1, by omega⟩
  have hyx' : B y ((N ^ (m - 1)) (-x')) = 1 := by
    rw [map_neg, map_neg, hsym y _, skewAdjoint_pow hskew (m - 1) x' y,
      hm1_odd.neg_one_pow, neg_one_mul, neg_neg, hx'y]
  obtain ⟨y', hy'x', hy'0⟩ := isotropize_first hsym hskew hm_even hm2 hNm y (-x') hyx'
  have hx'y' : B x' ((N ^ (m - 1)) y') = 1 := by
    rw [hsym x' _, skewAdjoint_pow hskew (m - 1) y' x', hm1_odd.neg_one_pow, neg_one_mul]
    have := hy'x'
    rw [map_neg, map_neg] at this
    exact this
  exact ⟨x', y', hx'y', hx'0, hy'0⟩

omit [Invertible (2 : K)] in
private lemma cyclic_block_equiv_jordan [FiniteDimensional K V] {g : Module.End K V}
    (_hg : IsUnipotent g) {m : ℕ} (hm : 1 ≤ m) {U : Submodule K V} (hU : U.map g ≤ U)
    (hfin : finrank K U = m) {x : V} (hxU : x ∈ U)
    (hpow0 : ∀ u ∈ U, ((g - 1) ^ m) u = 0) (hpow1 : ((g - 1) ^ (m - 1)) x ≠ 0) :
    ∃ e : U ≃ₗ[K] (Fin m → K), ∀ u : U, e ⟨g u, hU ⟨u, u.2, rfl⟩⟩ = jordanBlock K m (e u) := by
  let gU : Module.End K U := g.restrict (fun u hu ↦ hU ⟨u, hu, rfl⟩)
  have hpowU : ∀ (k : ℕ) (u : U), (((gU - 1) ^ k) u : V) = ((g - 1) ^ k) u := fun k ↦ by
    induction k with
    | zero => intro u; rfl
    | succ k ih =>
      intro u
      rw [pow_succ', Module.End.mul_apply, pow_succ', Module.End.mul_apply]
      change g (((gU - 1) ^ k) u : V) - (((gU - 1) ^ k) u : V) = _
      rw [ih u]
      rfl
  let xU : U := ⟨x, hxU⟩
  let f : (Fin m → K) →ₗ[K] U :=
    { toFun := fun c ↦ ∑ i : Fin m, c i • ((gU - 1) ^ (m - 1 - i.1)) xU
      map_add' := fun c₁ c₂ ↦ by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun a c ↦ by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
        Finset.smul_sum, smul_smul] }
  have hfinj : Function.Injective f := by
    rw [injective_iff_map_eq_zero]
    intro c hc
    have hc0 : ∀ k, k < m → ∀ j : Fin m, m - 1 - k ≤ j.1 → c j = 0 := by
      intro k
      induction k with
      | zero =>
        intro _ j hj
        have hjm : j.1 = m - 1 := by omega
        have happly := congrArg (fun u : U ↦ (((gU - 1) ^ (m - 1)) u : V)) hc
        rw [map_zero, ZeroMemClass.coe_zero] at happly
        simp only [f, LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_smul,
          AddSubmonoidClass.coe_finsetSum, SetLike.val_smul] at happly
        rw [Finset.sum_eq_single j] at happly
        · rw [hjm, Nat.sub_self, pow_zero, Module.End.one_apply, hpowU] at happly
          exact (smul_eq_zero.mp happly).resolve_right hpow1
        · intro i _ hij
          have hilt : i.1 < m - 1 := by
            have := i.2
            have hne : i.1 ≠ j.1 := fun h ↦ hij (Fin.ext h)
            omega
          rw [← Module.End.mul_apply, ← pow_add,
            show m - 1 + (m - 1 - i.1) = (m - 1 - i.1 - 1) + m by omega,
            hpowU, pow_add, Module.End.mul_apply, hpow0 x hxU, map_zero, smul_zero]
        · intro hnot; exact absurd (Finset.mem_univ j) hnot
      | succ k ih =>
        intro hk j hj
        by_cases hgt : m - 1 - k ≤ j.1
        · exact ih (by omega) j hgt
        · have hjeq : j.1 = m - 1 - (k + 1) := by omega
          have happly := congrArg (fun u : U ↦ (((gU - 1) ^ (m - 1 - (k + 1))) u : V)) hc
          rw [map_zero, ZeroMemClass.coe_zero] at happly
          simp only [f, LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_smul,
            AddSubmonoidClass.coe_finsetSum, SetLike.val_smul] at happly
          rw [Finset.sum_eq_single j] at happly
          · rw [← Module.End.mul_apply, ← pow_add,
              show m - 1 - (k + 1) + (m - 1 - j.1) = m - 1 by omega, hpowU] at happly
            exact (smul_eq_zero.mp happly).resolve_right hpow1
          · intro i _ hij
            by_cases higt : m - 1 - k ≤ i.1
            · rw [ih (by omega) i higt, zero_smul]
            · have hilt : i.1 < m - 1 - (k + 1) := by
                have hne : i.1 ≠ j.1 := fun h ↦ hij (Fin.ext h)
                omega
              rw [← Module.End.mul_apply, ← pow_add,
                show m - 1 - (k + 1) + (m - 1 - i.1) =
                  (m - 1 - (k + 1) + (m - 1 - i.1) - m) + m by omega,
                hpowU, pow_add, Module.End.mul_apply, hpow0 x hxU, map_zero, smul_zero]
          · intro hnot; exact absurd (Finset.mem_univ j) hnot
    funext j
    exact hc0 (m - 1) (by omega) j (by omega)
  have hfbij : Function.Bijective f :=
    ⟨hfinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by rw [Module.finrank_fin_fun, hfin])).mp hfinj⟩
  let e : U ≃ₗ[K] (Fin m → K) := (LinearEquiv.ofBijective f hfbij).symm
  refine ⟨e, fun u ↦ ?_⟩
  apply e.symm.injective
  rw [LinearEquiv.symm_apply_apply]
  set c := e u
  have hu : u = f c := (e.symm_apply_apply u).symm
  rw [hu]
  change gU (f c) = f (jordanBlock K m c)
  have hsub : (gU - 1) (f c) = f (shift K m c) := by
    simp only [f, LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_smul]
    have hL : ∑ i : Fin m, c i • (gU - 1) (((gU - 1) ^ (m - 1 - i.1)) xU) =
        ∑ i : Fin m, if h : i.1 = 0 then 0 else c i • ((gU - 1) ^ (m - i.1)) xU := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hi0 : i.1 = 0
      · simp only [hi0, ↓reduceDIte]
        rw [← Module.End.mul_apply, ← pow_succ', show m - 1 - 0 + 1 = m by omega]
        have h0 : ((gU - 1) ^ m) xU = 0 := Subtype.ext (by rw [hpowU]; exact hpow0 x hxU)
        rw [h0, smul_zero]
      · simp only [hi0, ↓reduceDIte]
        rw [← Module.End.mul_apply, ← pow_succ', show m - 1 - i.1 + 1 = m - i.1 by omega]
    have hR : ∑ i : Fin m, shift K m c i • ((gU - 1) ^ (m - 1 - i.1)) xU =
        ∑ i : Fin m, if h : i.1 + 1 < m then
          c ⟨i.1 + 1, h⟩ • ((gU - 1) ^ (m - 1 - i.1)) xU else 0 := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [shift, LinearMap.pi_apply]
      split_ifs <;> simp
    rw [hL, hR]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin m ↦ i.1 = 0),
      ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin m ↦ i.1 + 1 < m)]
    have h0L : ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ i.1 = 0),
        (if h : i.1 = 0 then (0 : U) else c i • ((gU - 1) ^ (m - i.1)) xU) = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by simp [(Finset.mem_filter.mp hi).2]
    have h0R : ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ ¬ i.1 + 1 < m),
        (if h : i.1 + 1 < m then c ⟨i.1 + 1, h⟩ • ((gU - 1) ^ (m - 1 - i.1)) xU else (0 : U)) =
        0 :=
      Finset.sum_eq_zero fun i hi ↦ by simp [(Finset.mem_filter.mp hi).2]
    rw [h0L, zero_add, h0R, add_zero]
    refine Finset.sum_bij (fun i hi ↦ ⟨i.1 - 1, by omega⟩) ?_ ?_ ?_ ?_
    · intro i hi
      have hne : i.1 ≠ 0 := (Finset.mem_filter.mp hi).2
      have hlt : i.1 < m := i.2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩
    · intro i₁ hi₁ i₂ hi₂ hEq
      have h1 : i₁.1 ≠ 0 := (Finset.mem_filter.mp hi₁).2
      have h2 : i₂.1 ≠ 0 := (Finset.mem_filter.mp hi₂).2
      have hval := congrArg Fin.val hEq
      dsimp at hval
      exact Fin.ext (by omega)
    · intro j hj
      have hlt : j.1 + 1 < m := (Finset.mem_filter.mp hj).2
      refine ⟨⟨j.1 + 1, hlt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩,
        Fin.ext (by dsimp)⟩
    · intro i hi
      have hne : i.1 ≠ 0 := (Finset.mem_filter.mp hi).2
      have hlt : i.1 < m := i.2
      have hlt' : i.1 - 1 + 1 < m := by omega
      simp only [hne, ↓reduceDIte, hlt']
      have hfinEq : (⟨i.1 - 1 + 1, hlt'⟩ : Fin m) = i := Fin.ext (by dsimp; omega)
      rw [hfinEq, show m - 1 - (i.1 - 1) = m - i.1 by omega]
  calc gU (f c) = f c + (gU - 1) (f c) := by simp
    _ = f c + f (shift K m c) := by rw [hsub]
    _ = f (jordanBlock K m c) := by rw [← map_add]; rfl

private lemma skewAdjoint_nilpotent_even_hyperbolic_decomp :
    ∀ (n : ℕ) (V : Type*) [AddCommGroup V] [Module K V] [FiniteDimensional K V]
      (_ : finrank K V = n) (B : LinearMap.BilinForm K V)
      (_ : ∀ x y, B x y = B y x) (_ : B.Nondegenerate) (N : Module.End K V)
      (_ : IsNilpotent N) (_ : ∀ x y, B (N x) y + B x (N y) = 0)
      (_ : ∀ d, Odd d → blockCount (1 + N) d = 0),
    ∃ (L L' : Submodule K V) (hLN : L.map N ≤ L) (_ : L'.map N ≤ L')
      (k : ℕ) (d : Fin k → ℕ),
      IsCompl L L' ∧
      (∀ x ∈ L, ∀ y ∈ L, B x y = 0) ∧
      (∀ x ∈ L', ∀ y ∈ L', B x y = 0) ∧
      (∀ i, Even (d i) ∧ 0 < d i) ∧
      (∀ m, blockCount (1 + N) m = 2 * ∑ i : Fin k, if m = d i then 1 else 0) ∧
      ∃ (eL : L ≃ₗ[K] (∀ i : Fin k, Fin (d i) → K)),
        ∀ u : L, eL ⟨N u, hLN ⟨u, u.2, rfl⟩⟩ =
          (LinearMap.piMap fun i ↦ shift K (d i)) (eL u) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro V _ _ _ hfin B hsym hndeg N hNnil hskew heven
    classical
    by_cases hn0 : n = 0
    · subst hn0
      have hsub : Subsingleton V := (Module.finrank_zero_iff (R := K)).mp hfin
      refine ⟨⊥, ⊥, by simp, by simp, 0, Fin.elim0, ?_, by simp, by simp,
        fun i ↦ Fin.elim0 i, ?_, ?_⟩
      · constructor
        · simp
        · rw [codisjoint_iff, sup_idem]
          ext v; simp [Subsingleton.elim v 0]
      · intro m
        simp only [Finset.univ_eq_empty, Finset.sum_empty, mul_zero]
        have hr : ∀ j, rankSeq (1 + N) j = 0 := fun j ↦
          (Module.finrank_zero_iff (R := K)).mpr (inferInstance : Subsingleton _)
        simp [blockCount, hr]
      · refine ⟨{ toFun := fun _ i ↦ Fin.elim0 i
                  invFun := fun _ ↦ 0
                  left_inv := fun u ↦ Subsingleton.elim _ _
                  right_inv := fun v ↦ funext fun i ↦ Fin.elim0 i
                  map_add' := fun _ _ ↦ funext fun i ↦ Fin.elim0 i
                  map_smul' := fun _ _ ↦ funext fun i ↦ Fin.elim0 i }, fun _ ↦
          funext fun i ↦ Fin.elim0 i⟩
    · have hVpos : 0 < finrank K V := by omega
      have hVnontriv : Nontrivial V := Module.nontrivial_of_finrank_pos hVpos
      have hex_pow : ∃ r, N ^ r = 0 := hNnil
      let m := Nat.find hex_pow
      have hNm : N ^ m = 0 := Nat.find_spec hex_pow
      have hm1 : 1 ≤ m := by
        by_contra h0
        have hm0 : m = 0 := by omega
        rw [hm0, pow_zero] at hNm
        obtain ⟨v, hv⟩ := exists_ne (0 : V)
        exact hv (by simpa using LinearMap.congr_fun hNm v)
      have hNm1 : N ^ (m - 1) ≠ 0 := Nat.find_min hex_pow (by omega)
      have hbc_m : 0 < blockCount (1 + N) m := by
        have hr_m : rankSeq (1 + N) m = 0 := by
          rw [rankSeq, add_sub_cancel_left, hNm, LinearMap.range_zero, finrank_bot]
        have hr_m1 : 0 < rankSeq (1 + N) (m - 1) := by
          rw [rankSeq, add_sub_cancel_left]
          have hne_bot : LinearMap.range (N ^ (m - 1)) ≠ ⊥ := by
            intro hbot
            apply hNm1
            ext v
            exact (Submodule.mem_bot K).mp (hbot ▸ LinearMap.mem_range_self _ v)
          obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
          exact Module.finrank_pos_iff_exists_ne_zero.mpr
            ⟨⟨v, hv⟩, fun h ↦ hv0 (congrArg Subtype.val h)⟩
        simp only [blockCount, hr_m, Nat.sub_zero]
        omega
      have hm_even : Even m := by
        rcases Nat.even_or_odd m with h | h
        · exact h
        · exact absurd (heven m h) (Nat.pos_iff_ne_zero.mp hbc_m)
      have hm2 : 2 ≤ m := by obtain ⟨t, ht⟩ := hm_even; omega
      have hm1_odd : Odd (m - 1) := by obtain ⟨t, ht⟩ := hm_even; refine ⟨t - 1, by omega⟩
      have hex_xy : ∃ x y : V, B x ((N ^ (m - 1)) y) = 1 := by
        have hex_y : ∃ y : V, (N ^ (m - 1)) y ≠ 0 := by
          by_contra hall; push Not at hall
          exact hNm1 (LinearMap.ext hall)
        obtain ⟨y₀, hy₀⟩ := hex_y
        have hex_x : ∃ x : V, B x ((N ^ (m - 1)) y₀) ≠ 0 := by
          by_contra hall; push Not at hall
          exact hy₀ (hndeg.2 _ hall)
        obtain ⟨x₀, hx₀⟩ := hex_x
        refine ⟨x₀, (B x₀ ((N ^ (m - 1)) y₀))⁻¹ • y₀, ?_⟩
        rw [map_smul, map_smul, smul_eq_mul, inv_mul_cancel₀ hx₀]
      obtain ⟨x₀, y₀, hxy₀⟩ := hex_xy
      obtain ⟨x, y, hxy, hx_iso, hy_iso⟩ := isotropize_pair hsym hskew hm_even hm2 hNm x₀ y₀ hxy₀
      have hNge : ∀ t, m ≤ t → N ^ t = 0 := fun t ht ↦ by
        rw [show t = (t - m) + m by omega, pow_add, hNm, mul_zero]
      let U₁ : Submodule K V := Submodule.span K (Set.range fun i : Fin m ↦ (N ^ i.1) x)
      let U₂ : Submodule K V := Submodule.span K (Set.range fun i : Fin m ↦ (N ^ i.1) y)
      let W : Submodule K V := U₁ ⊔ U₂
      have hU₁_N : U₁.map N ≤ U₁ := by
        rw [Submodule.map_span_le]
        rintro _ ⟨i, rfl⟩
        rw [← Module.End.mul_apply, ← pow_succ']
        by_cases hlt : i.1 + 1 < m
        · exact Submodule.subset_span ⟨⟨i.1 + 1, hlt⟩, rfl⟩
        · rw [hNge (i.1 + 1) (by omega), LinearMap.zero_apply]
          exact Submodule.zero_mem _
      have hU₂_N : U₂.map N ≤ U₂ := by
        rw [Submodule.map_span_le]
        rintro _ ⟨i, rfl⟩
        rw [← Module.End.mul_apply, ← pow_succ']
        by_cases hlt : i.1 + 1 < m
        · exact Submodule.subset_span ⟨⟨i.1 + 1, hlt⟩, rfl⟩
        · rw [hNge (i.1 + 1) (by omega), LinearMap.zero_apply]
          exact Submodule.zero_mem _
      have hW_N : W.map N ≤ W := by
        rw [Submodule.map_sup]
        exact sup_le (hU₁_N.trans le_sup_left) (hU₂_N.trans le_sup_right)
      have hU₁_iso : ∀ u ∈ U₁, ∀ v ∈ U₁, B u v = 0 := by
        intro u hu v hv
        refine Submodule.span_induction (p := fun a _ ↦ ∀ b ∈ U₁, B a b = 0) ?_ ?_ ?_ ?_ hu v hv
        · rintro _ ⟨i, rfl⟩ b hb
          refine Submodule.span_induction (p := fun b _ ↦ B ((N ^ i.1) x) b = 0) ?_ ?_ ?_ ?_ hb
          · rintro _ ⟨j, rfl⟩
            rw [skewAdjoint_pow hskew i.1 x _, ← Module.End.mul_apply, ← pow_add, hx_iso, mul_zero]
          · simp
          · intro a b _ _ ha hb; rw [map_add, ha, hb, add_zero]
          · intro c a _ ha; rw [map_smul, ha, smul_zero]
        · intro b _; simp
        · intro a b _ _ ha hb c hc; rw [map_add, LinearMap.add_apply, ha c hc, hb c hc, add_zero]
        · intro c a _ ha b hb; rw [map_smul, LinearMap.smul_apply, ha b hb, smul_zero]
      have hU₂_iso : ∀ u ∈ U₂, ∀ v ∈ U₂, B u v = 0 := by
        intro u hu v hv
        refine Submodule.span_induction (p := fun a _ ↦ ∀ b ∈ U₂, B a b = 0) ?_ ?_ ?_ ?_ hu v hv
        · rintro _ ⟨i, rfl⟩ b hb
          refine Submodule.span_induction (p := fun b _ ↦ B ((N ^ i.1) y) b = 0) ?_ ?_ ?_ ?_ hb
          · rintro _ ⟨j, rfl⟩
            rw [skewAdjoint_pow hskew i.1 y _, ← Module.End.mul_apply, ← pow_add, hy_iso, mul_zero]
          · simp
          · intro a b _ _ ha hb; rw [map_add, ha, hb, add_zero]
          · intro c a _ ha; rw [map_smul, ha, smul_zero]
        · intro b _; simp
        · intro a b _ _ ha hb c hc; rw [map_add, LinearMap.add_apply, ha c hc, hb c hc, add_zero]
        · intro c a _ ha b hb; rw [map_smul, LinearMap.smul_apply, ha b hb, smul_zero]
      let φ : ((Fin m → K) × (Fin m → K)) →ₗ[K] V :=
        { toFun := fun ab ↦
            ∑ i : Fin m, ab.1 i • (N ^ i.1) x + ∑ j : Fin m, ab.2 j • (N ^ j.1) y
          map_add' := fun p q ↦ by
            simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, add_smul, Finset.sum_add_distrib]
            abel
          map_smul' := fun c p ↦ by
            simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
              smul_add, Finset.smul_sum, smul_smul] }
      have hφ_range : LinearMap.range φ = W := by
        apply le_antisymm
        · rintro _ ⟨⟨a, b⟩, rfl⟩
          exact Submodule.add_mem W
            (Submodule.mem_sup_left (Submodule.sum_mem _ fun i _ ↦
              Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)))
            (Submodule.mem_sup_right (Submodule.sum_mem _ fun j _ ↦
              Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)))
        · refine sup_le ?_ ?_
          · rw [Submodule.span_le]
            rintro _ ⟨i, rfl⟩
            refine ⟨(Pi.single i 1, 0), ?_⟩
            simp only [φ, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply, zero_smul,
              Finset.sum_const_zero, add_zero]
            rw [Finset.sum_eq_single i]
            · simp
            · intro j _ hne; simp [Pi.single_eq_of_ne hne]
            · intro hnot; exact absurd (Finset.mem_univ i) hnot
          · rw [Submodule.span_le]
            rintro _ ⟨j, rfl⟩
            refine ⟨(0, Pi.single j 1), ?_⟩
            simp only [φ, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply, zero_smul,
              Finset.sum_const_zero, zero_add]
            rw [Finset.sum_eq_single j]
            · simp
            · intro i _ hne; simp [Pi.single_eq_of_ne hne]
            · intro hnot; exact absurd (Finset.mem_univ j) hnot
      have hφ_ortho_zero : ∀ p : (Fin m → K) × (Fin m → K),
          (∀ w ∈ W, B (φ p) w = 0) → p = 0 := by
        rintro ⟨a, b⟩ hperp
        have hstep : ∀ k, k ≤ m → ∀ i : Fin m, i.1 < k → a i = 0 ∧ b i = 0 := by
          intro k
          induction k with
          | zero => intro _ i hi; omega
          | succ k ihk =>
            intro hk i hi
            by_cases hilt : i.1 < k
            · exact ihk (by omega) i hilt
            · have hieq : i.1 = k := by omega
              have hBy : B (φ (a, b)) ((N ^ (m - 1 - k)) y) = 0 :=
                hperp _ (Submodule.mem_sup_right
                  (Submodule.subset_span ⟨⟨m - 1 - k, by omega⟩, rfl⟩))
              have hBx : B (φ (a, b)) ((N ^ (m - 1 - k)) x) = 0 :=
                hperp _ (Submodule.mem_sup_left
                  (Submodule.subset_span ⟨⟨m - 1 - k, by omega⟩, rfl⟩))
              have hsum_y_zero : B (∑ j : Fin m, b j • (N ^ j.1) y) ((N ^ (m - 1 - k)) y) = 0 :=
                hU₂_iso _ (Submodule.sum_mem _ fun j _ ↦
                  Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)) _
                  (Submodule.subset_span ⟨⟨m - 1 - k, by omega⟩, rfl⟩)
              have hsum_x_zero : B (∑ j : Fin m, a j • (N ^ j.1) x) ((N ^ (m - 1 - k)) x) = 0 :=
                hU₁_iso _ (Submodule.sum_mem _ fun j _ ↦
                  Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)) _
                  (Submodule.subset_span ⟨⟨m - 1 - k, by omega⟩, rfl⟩)
              have ha_eq : a i = 0 := by
                simp only [φ, LinearMap.coe_mk, AddHom.coe_mk, map_add, LinearMap.add_apply] at hBy
                rw [hsum_y_zero, add_zero] at hBy
                simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply,
                  smul_eq_mul] at hBy
                rw [Finset.sum_eq_single i] at hBy
                · rw [skewAdjoint_pow hskew i.1 x _, ← Module.End.mul_apply, ← pow_add,
                    show i.1 + (m - 1 - k) = m - 1 by omega, hxy, mul_one] at hBy
                  have hne : (-1 : K) ^ i.1 ≠ 0 := pow_ne_zero _ (by norm_num)
                  exact (mul_eq_zero.mp hBy).resolve_right hne
                · intro j _ hji
                  by_cases hjlt : j.1 < k
                  · rw [(ihk (by omega) j hjlt).1, zero_mul]
                  · have hjgt : k < j.1 := by
                      have hne : j.1 ≠ i.1 := fun h ↦ hji (Fin.ext h)
                      omega
                    rw [skewAdjoint_pow hskew j.1 x _, ← Module.End.mul_apply, ← pow_add,
                      hNge (j.1 + (m - 1 - k)) (by omega), LinearMap.zero_apply, map_zero,
                      mul_zero, mul_zero]
                · intro hnot; exact absurd (Finset.mem_univ i) hnot
              have hb_eq : b i = 0 := by
                simp only [φ, LinearMap.coe_mk, AddHom.coe_mk, map_add, LinearMap.add_apply] at hBx
                rw [hsum_x_zero, zero_add] at hBx
                simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply,
                  smul_eq_mul] at hBx
                rw [Finset.sum_eq_single i] at hBx
                · rw [skewAdjoint_symm_swap_pow hsym hskew i.1 (m - 1 - k) x y,
                    show i.1 + (m - 1 - k) = m - 1 by omega, hxy, mul_one] at hBx
                  have hne : (-1 : K) ^ (m - 1 - k) ≠ 0 := pow_ne_zero _ (by norm_num)
                  exact (mul_eq_zero.mp hBx).resolve_right hne
                · intro j _ hji
                  by_cases hjlt : j.1 < k
                  · rw [(ihk (by omega) j hjlt).2, zero_mul]
                  · have hjgt : k < j.1 := by
                      have hne : j.1 ≠ i.1 := fun h ↦ hji (Fin.ext h)
                      omega
                    rw [skewAdjoint_symm_swap_pow hsym hskew j.1 (m - 1 - k) x y,
                      hNge (j.1 + (m - 1 - k)) (by omega), LinearMap.zero_apply, map_zero,
                      mul_zero, mul_zero]
                · intro hnot; exact absurd (Finset.mem_univ i) hnot
              exact ⟨ha_eq, hb_eq⟩
        ext i
        · exact (hstep m le_rfl i i.2).1
        · exact (hstep m le_rfl i i.2).2
      have hφ_inj : Function.Injective φ := by
        rw [injective_iff_map_eq_zero]
        intro p hp
        exact hφ_ortho_zero p fun w _ ↦ by rw [hp, map_zero, LinearMap.zero_apply]
      have hdisj_U : Disjoint U₁ U₂ := by
        rw [Submodule.disjoint_def]
        intro v hv1 hv2
        have hv1' : v ∈ LinearMap.range φ := hφ_range ▸ Submodule.mem_sup_left hv1
        have h1 : ∃ a : Fin m → K, v = ∑ i : Fin m, a i • (N ^ i.1) x := by
          refine Submodule.span_induction ?_ ?_ ?_ ?_ hv1
          · rintro _ ⟨i, rfl⟩
            refine ⟨Pi.single i 1, ?_⟩
            rw [Finset.sum_eq_single i]
            · simp
            · intro j _ hne; simp [Pi.single_eq_of_ne hne]
            · intro hnot; exact absurd (Finset.mem_univ i) hnot
          · exact ⟨0, by simp⟩
          · rintro _ _ _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
            exact ⟨a + b, by simp [add_smul, Finset.sum_add_distrib]⟩
          · rintro c _ _ ⟨a, rfl⟩
            exact ⟨c • a, by simp [Finset.smul_sum, smul_smul]⟩
        have h2 : ∃ b : Fin m → K, v = ∑ j : Fin m, b j • (N ^ j.1) y := by
          refine Submodule.span_induction ?_ ?_ ?_ ?_ hv2
          · rintro _ ⟨j, rfl⟩
            refine ⟨Pi.single j 1, ?_⟩
            rw [Finset.sum_eq_single j]
            · simp
            · intro i _ hne; simp [Pi.single_eq_of_ne hne]
            · intro hnot; exact absurd (Finset.mem_univ j) hnot
          · exact ⟨0, by simp⟩
          · rintro _ _ _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
            exact ⟨a + b, by simp [add_smul, Finset.sum_add_distrib]⟩
          · rintro c _ _ ⟨a, rfl⟩
            exact ⟨c • a, by simp [Finset.smul_sum, smul_smul]⟩
        obtain ⟨a, ha⟩ := h1
        obtain ⟨b, hb⟩ := h2
        have heq : φ (a, 0) = φ (0, b) := by simp [φ, ← ha, ← hb]
        have hzero := hφ_inj heq
        have ha0 : a = 0 := congrArg Prod.fst hzero
        rw [ha, ha0]; simp
      let Wperp : Submodule K V :=
        { carrier := {v : V | ∀ w ∈ W, B w v = 0}
          add_mem' := fun ha hb w hw ↦ by rw [map_add, ha w hw, hb w hw, add_zero]
          zero_mem' := fun w _ ↦ by simp
          smul_mem' := fun c _ ha w hw ↦ by rw [map_smul, ha w hw, smul_zero] }
      have hWperp_N : Wperp.map N ≤ Wperp := by
        rintro _ ⟨v, hv, rfl⟩ w hw
        have h1 := hskew w v
        have h2 : B (N w) v = 0 := hv (N w) (hW_N ⟨w, hw, rfl⟩)
        linear_combination h1 - h2
      have hdisj_W : Disjoint W Wperp := by
        rw [Submodule.disjoint_def]
        intro v hvW hvP
        rw [← hφ_range] at hvW
        obtain ⟨p, rfl⟩ := hvW
        have hp0 : p = 0 := hφ_ortho_zero p fun w hw ↦ by rw [hsym]; exact hvP w hw
        rw [hp0, map_zero]
      have hfinW : finrank K W = 2 * m := by
        rw [← hφ_range, LinearMap.finrank_range_of_inj hφ_inj, Module.finrank_prod,
          Module.finrank_fin_fun, two_mul]
      have hfinWperp_ge : finrank K V ≤ finrank K W + finrank K Wperp := by
        let res : V →ₗ[K] Module.Dual K W :=
          { toFun := fun v ↦ { toFun := fun w ↦ B w.1 v
                               map_add' := fun a b ↦ by simp
                               map_smul' := fun c a ↦ by simp }
            map_add' := fun u v ↦ by ext w; simp
            map_smul' := fun c u ↦ by ext w; simp }
        have hker : LinearMap.ker res = Wperp := by
          ext v
          simp only [LinearMap.mem_ker, LinearMap.ext_iff, LinearMap.zero_apply]
          constructor
          · intro h w hw; exact h ⟨w, hw⟩
          · intro h w; exact h w.1 w.2
        have hrk := LinearMap.finrank_range_add_finrank_ker res
        rw [hker] at hrk
        have hle : finrank K (LinearMap.range res) ≤ finrank K (Module.Dual K W) :=
          Submodule.finrank_le _
        rw [Subspace.dual_finrank_eq] at hle
        omega
      have hcompl_W : IsCompl W Wperp := by
        refine ⟨hdisj_W, codisjoint_iff.mpr (Submodule.eq_top_of_finrank_eq ?_)⟩
        have hsup := Submodule.finrank_sup_add_finrank_inf_eq W Wperp
        rw [disjoint_iff.mp hdisj_W, finrank_bot, add_zero] at hsup
        have hle : finrank K ↥(W ⊔ Wperp) ≤ finrank K V := Submodule.finrank_le _
        omega
      have hfinWperp : finrank K Wperp = n - 2 * m := by
        have hsup := Submodule.finrank_sup_add_finrank_inf_eq W Wperp
        rw [codisjoint_iff.mp hcompl_W.codisjoint, disjoint_iff.mp hcompl_W.disjoint,
          finrank_top, finrank_bot, add_zero, hfin, hfinW] at hsup
        omega
      have hU₁_fin : finrank K U₁ = m := by
        let φ₁ : (Fin m → K) →ₗ[K] V := φ.comp (LinearMap.inl K (Fin m → K) (Fin m → K))
        have hrange₁ : LinearMap.range φ₁ = U₁ := by
          apply le_antisymm
          · rintro _ ⟨a, rfl⟩
            change ∑ i : Fin m, a i • (N ^ i.1) x + ∑ j : Fin m, (0 : K) • (N ^ j.1) y ∈ U₁
            simp only [zero_smul, Finset.sum_const_zero, add_zero]
            exact Submodule.sum_mem _ fun i _ ↦
              Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
          · rw [Submodule.span_le]
            rintro _ ⟨i, rfl⟩
            refine ⟨Pi.single i 1, ?_⟩
            change ∑ j : Fin m, (Pi.single i (1 : K) : Fin m → K) j • (N ^ j.1) x +
              ∑ j : Fin m, (0 : K) • (N ^ j.1) y = (N ^ i.1) x
            simp only [zero_smul, Finset.sum_const_zero, add_zero]
            rw [Finset.sum_eq_single i]
            · simp
            · intro j _ hne; simp [Pi.single_eq_of_ne hne]
            · intro hnot; exact absurd (Finset.mem_univ i) hnot
        have hinj₁ : Function.Injective φ₁ := hφ_inj.comp fun a b h ↦ by simpa using h
        rw [← hrange₁, LinearMap.finrank_range_of_inj hinj₁, Module.finrank_fin_fun]
      have hU₂_fin : finrank K U₂ = m := by
        have hsup := Submodule.finrank_sup_add_finrank_inf_eq U₁ U₂
        rw [disjoint_iff.mp hdisj_U, finrank_bot, add_zero] at hsup
        have hW_eq : finrank K ↥(U₁ ⊔ U₂) = 2 * m := hfinW
        omega
      have hNx1 : (N ^ (m - 1)) x ≠ 0 := by
        intro h0
        have := congrArg (B · y) h0
        rw [map_zero, LinearMap.zero_apply, skewAdjoint_pow hskew (m - 1) x y, hxy, mul_one] at this
        exact pow_ne_zero (m - 1) (by norm_num : (-1 : K) ≠ 0) this
      have hNy1 : (N ^ (m - 1)) y ≠ 0 := by
        intro h0
        rw [h0, map_zero] at hxy
        exact zero_ne_one hxy
      have hU₁_jb : ∃ e1 : U₁ ≃ₗ[K] (Fin m → K),
          ∀ u : U₁, e1 ⟨N u, hU₁_N ⟨u, u.2, rfl⟩⟩ = shift K m (e1 u) := by
        obtain ⟨e1, he1⟩ := cyclic_block_equiv_jordan (g := 1 + N) (x := x) ⟨m, by simpa using hNm⟩
          hm1 (by
            rintro _ ⟨u, hu, rfl⟩
            exact Submodule.add_mem U₁ hu (hU₁_N ⟨u, hu, rfl⟩))
          hU₁_fin (Submodule.subset_span ⟨⟨0, by omega⟩, by simp⟩)
          (fun u _ ↦ by simpa [add_sub_cancel_left] using LinearMap.congr_fun hNm u)
          (by simpa [add_sub_cancel_left] using hNx1)
        refine ⟨e1, fun u ↦ ?_⟩
        have h1 := he1 u
        have hadd : (⟨(1 + N) u, _⟩ : U₁) = u + ⟨N u, hU₁_N ⟨u, u.2, rfl⟩⟩ := Subtype.ext rfl
        rw [hadd, map_add] at h1
        change e1 u + e1 ⟨N u, _⟩ = e1 u + shift K m (e1 u) at h1
        exact add_left_cancel h1
      have hU₂_jb : ∃ e2 : U₂ ≃ₗ[K] (Fin m → K),
          ∀ u : U₂, e2 ⟨N u, hU₂_N ⟨u, u.2, rfl⟩⟩ = shift K m (e2 u) := by
        obtain ⟨e2, he2⟩ := cyclic_block_equiv_jordan (g := 1 + N) (x := y) ⟨m, by simpa using hNm⟩
          hm1 (by
            rintro _ ⟨u, hu, rfl⟩
            exact Submodule.add_mem U₂ hu (hU₂_N ⟨u, hu, rfl⟩))
          hU₂_fin (Submodule.subset_span ⟨⟨0, by omega⟩, by simp⟩)
          (fun u _ ↦ by simpa [add_sub_cancel_left] using LinearMap.congr_fun hNm u)
          (by simpa [add_sub_cancel_left] using hNy1)
        refine ⟨e2, fun u ↦ ?_⟩
        have h1 := he2 u
        have hadd : (⟨(1 + N) u, _⟩ : U₂) = u + ⟨N u, hU₂_N ⟨u, u.2, rfl⟩⟩ := Subtype.ext rfl
        rw [hadd, map_add] at h1
        change e2 u + e2 ⟨N u, _⟩ = e2 u + shift K m (e2 u) at h1
        exact add_left_cancel h1
      obtain ⟨e1, he1⟩ := hU₁_jb
      obtain ⟨e2, he2⟩ := hU₂_jb
      let NW : Module.End K W := N.restrict fun u hu ↦ hW_N ⟨u, hu, rfl⟩
      let NP : Module.End K Wperp := N.restrict fun u hu ↦ hWperp_N ⟨u, hu, rfl⟩
      have hbc_split : ∀ r, blockCount (1 + N) r = blockCount (1 + NW) r + blockCount (1 + NP) r :=
        fun r ↦ by
          have h1 : W.map (1 + N) ≤ W := by
            rintro _ ⟨u, hu, rfl⟩; exact Submodule.add_mem W hu (hW_N ⟨u, hu, rfl⟩)
          have h2 : Wperp.map (1 + N) ≤ Wperp := by
            rintro _ ⟨u, hu, rfl⟩; exact Submodule.add_mem Wperp hu (hWperp_N ⟨u, hu, rfl⟩)
          have h := blockCount_add_of_isCompl hcompl_W h1 h2 r
          have heqW : (1 + N).restrict (fun x hx ↦ h1 ⟨x, hx, rfl⟩) = 1 + NW := by
            ext u; rfl
          have heqP : (1 + N).restrict (fun x hx ↦ h2 ⟨x, hx, rfl⟩) = 1 + NP := by
            ext u; rfl
          rwa [heqW, heqP] at h
      have hbc_W : ∀ r, blockCount (1 + NW) r = if r = m then 2 else 0 := fun r ↦ by
        let eW : (U₁ × U₂) ≃ₗ[K] W :=
          LinearEquiv.ofBijective
            ({ toFun := fun p ↦ ⟨(p.1 : V) + (p.2 : V),
                  Submodule.add_mem W (Submodule.mem_sup_left p.1.2)
                    (Submodule.mem_sup_right p.2.2)⟩
               map_add' := fun p q ↦ Subtype.ext (by simp; abel)
               map_smul' := fun c p ↦ Subtype.ext (by simp) } : U₁ × U₂ →ₗ[K] W)
            ⟨fun p q hpq ↦ by
              have hsub : ((p.1 : V) - (q.1 : V)) = ((q.2 : V) - (p.2 : V)) := by
                have h := congrArg Subtype.val hpq
                dsimp at h
                exact eq_sub_of_add_eq (by rw [sub_add_eq_add_sub, h]; abel)
              have hmem1 : (p.1 : V) - (q.1 : V) ∈ U₁ := Submodule.sub_mem U₁ p.1.2 q.1.2
              have hmem2 : (p.1 : V) - (q.1 : V) ∈ U₂ := hsub ▸ Submodule.sub_mem U₂ q.2.2 p.2.2
              have h0 : (p.1 : V) - (q.1 : V) = 0 :=
                (Submodule.mem_bot K).mp (disjoint_iff.mp hdisj_U ▸ ⟨hmem1, hmem2⟩)
              exact Prod.ext (Subtype.ext (sub_eq_zero.mp h0))
                (Subtype.ext (sub_eq_zero.mp (hsub.symm.trans h0)).symm),
             fun w ↦ by
              obtain ⟨u₁, hu₁, u₂, hu₂, hEq⟩ := Submodule.mem_sup.mp w.2
              exact ⟨(⟨u₁, hu₁⟩, ⟨u₂, hu₂⟩), Subtype.ext hEq⟩⟩
        let eFull : W ≃ₗ[K] (Fin m → K) × (Fin m → K) := eW.symm.trans (e1.prodCongr e2)
        have hconj : ∀ w : W, eFull ((1 + NW) w) =
            LinearMap.prodMap (jordanBlock K m) (jordanBlock K m) (eFull w) := by
          intro w
          obtain ⟨⟨u₁, u₂⟩, rfl⟩ := eW.surjective w
          have hNW : (1 + NW) (eW (u₁, u₂)) =
              eW (u₁ + ⟨N u₁, hU₁_N ⟨u₁, u₁.2, rfl⟩⟩, u₂ + ⟨N u₂, hU₂_N ⟨u₂, u₂.2, rfl⟩⟩) := by
            apply Subtype.ext
            change (u₁ : V) + (u₂ : V) + N ((u₁ : V) + (u₂ : V)) =
              ((u₁ : V) + N u₁) + ((u₂ : V) + N u₂)
            rw [map_add]
            abel
          rw [hNW]
          simp only [eFull, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply,
            LinearEquiv.prodCongr_apply, map_add, he1, he2, LinearMap.prodMap_apply]
          rfl
        rw [blockCount_conj' (1 + NW) _ eFull hconj r, blockCount_prodMap,
          blockCount_jordanBlock K (by omega : 0 < m) r]
        split_ifs <;> omega
      let BP : LinearMap.BilinForm K Wperp := B.comp Wperp.subtype Wperp.subtype
      have hBP_sym : ∀ a b : Wperp, BP a b = BP b a := fun a b ↦ hsym a.1 b.1
      have hBP_ndeg : BP.Nondegenerate := by
        have hleft : ∀ a : Wperp, (∀ b : Wperp, BP a b = 0) → a = 0 := fun a ha ↦ by
          apply Subtype.ext
          apply hndeg.1 a.1
          intro v
          have hv : v ∈ W ⊔ Wperp := by
            rw [codisjoint_iff.mp hcompl_W.codisjoint]; trivial
          obtain ⟨w, hw, p, hp, rfl⟩ := Submodule.mem_sup.mp hv
          rw [map_add, hsym a.1 w, a.2 w hw, zero_add]
          exact ha ⟨p, hp⟩
        exact ⟨hleft, fun a ha ↦ hleft a fun b ↦ by rw [hBP_sym]; exact ha b⟩
      have hNP_nil : IsNilpotent NP := ⟨m, by
        ext ⟨v, hv⟩
        have hpowP : ∀ k (u : Wperp), ((NP ^ k) u : V) = (N ^ k) u := fun k ↦ by
          induction k with
          | zero => intro _; rfl
          | succ k ihk =>
            intro u
            rw [pow_succ', Module.End.mul_apply, pow_succ', Module.End.mul_apply]
            exact congrArg N (ihk u)
        rw [hpowP, hNm]; rfl⟩
      have hNP_skew : ∀ a b : Wperp, BP (NP a) b + BP a (NP b) = 0 := fun a b ↦ hskew a.1 b.1
      have hNP_even : ∀ r, Odd r → blockCount (1 + NP) r = 0 := fun r hr ↦ by
        have h0 := heven r hr
        rw [hbc_split r] at h0
        omega
      obtain ⟨Lp, Lp', hLp_N, hLp'_N, kp, dp, hcompl_p, hLp_iso, hLp'_iso, hdp_ev, hdp_bc,
        eLp, heLp⟩ :=
        ih (n - 2 * m) (by omega) Wperp hfinWperp BP hBP_sym hBP_ndeg NP hNP_nil hNP_skew hNP_even
      let L : Submodule K V := U₁ ⊔ Lp.map Wperp.subtype
      let L' : Submodule K V := U₂ ⊔ Lp'.map Wperp.subtype
      have hL_N : L.map N ≤ L := by
        rw [Submodule.map_sup]
        refine sup_le (hU₁_N.trans le_sup_left) ?_
        rintro _ ⟨_, ⟨a, ha, rfl⟩, rfl⟩
        exact Submodule.mem_sup_right ⟨NP a, hLp_N ⟨a, ha, rfl⟩, rfl⟩
      have hL'_N : L'.map N ≤ L' := by
        rw [Submodule.map_sup]
        refine sup_le (hU₂_N.trans le_sup_left) ?_
        rintro _ ⟨_, ⟨a, ha, rfl⟩, rfl⟩
        exact Submodule.mem_sup_right ⟨NP a, hLp'_N ⟨a, ha, rfl⟩, rfl⟩
      have hcompl_L : IsCompl L L' := by
        constructor
        · rw [Submodule.disjoint_def]
          intro v hvL hvL'
          obtain ⟨u₁, hu₁, _, ⟨a, ha, rfl⟩, hEq1⟩ := Submodule.mem_sup.mp hvL
          obtain ⟨u₂, hu₂, _, ⟨b, hb, rfl⟩, hEq2⟩ := Submodule.mem_sup.mp hvL'
          have hW_eq : u₁ - u₂ = (b : V) - (a : V) :=
            eq_sub_of_add_eq (by
              have hEq12 : u₁ + (a : V) = u₂ + (b : V) := hEq1.trans hEq2.symm
              rw [sub_add_eq_add_sub, hEq12]; abel)
          have hmemW : u₁ - u₂ ∈ W :=
            Submodule.sub_mem W (Submodule.mem_sup_left hu₁) (Submodule.mem_sup_right hu₂)
          have hmemP : u₁ - u₂ ∈ Wperp := hW_eq ▸ Submodule.sub_mem Wperp b.2 a.2
          have hu_zero : u₁ - u₂ = 0 :=
            (Submodule.mem_bot K).mp (disjoint_iff.mp hdisj_W ▸ ⟨hmemW, hmemP⟩)
          have hu12 : u₁ = u₂ := sub_eq_zero.mp hu_zero
          have hu1_zero : u₁ = 0 :=
            (Submodule.mem_bot K).mp (disjoint_iff.mp hdisj_U ▸ ⟨hu₁, hu12 ▸ hu₂⟩)
          have hab : a = b := Subtype.ext (sub_eq_zero.mp (hW_eq.symm.trans hu_zero)).symm
          have ha0 : a = 0 :=
            (Submodule.mem_bot K).mp (disjoint_iff.mp hcompl_p.disjoint ▸ ⟨ha, hab ▸ hb⟩)
          rw [← hEq1, hu1_zero, ha0, map_zero, add_zero]
        · rw [codisjoint_iff, eq_top_iff]
          intro v _
          have hv : v ∈ W ⊔ Wperp := by rw [codisjoint_iff.mp hcompl_W.codisjoint]; trivial
          obtain ⟨w, hw, p, hp, rfl⟩ := Submodule.mem_sup.mp hv
          obtain ⟨u₁, hu₁, u₂, hu₂, rfl⟩ := Submodule.mem_sup.mp hw
          have hp_split : (⟨p, hp⟩ : Wperp) ∈ Lp ⊔ Lp' := by
            rw [codisjoint_iff.mp hcompl_p.codisjoint]; trivial
          obtain ⟨a, ha, b, hb, hEqp⟩ := Submodule.mem_sup.mp hp_split
          have hp_val : p = (a : V) + (b : V) := (congrArg Subtype.val hEqp).symm
          rw [hp_val, show u₁ + u₂ + ((a : V) + (b : V)) = (u₁ + (a : V)) + (u₂ + (b : V)) by abel]
          exact Submodule.add_mem_sup
            (Submodule.add_mem L (Submodule.mem_sup_left hu₁)
              (Submodule.mem_sup_right ⟨a, ha, rfl⟩))
            (Submodule.add_mem L' (Submodule.mem_sup_left hu₂)
              (Submodule.mem_sup_right ⟨b, hb, rfl⟩))
      have hL_iso : ∀ u ∈ L, ∀ v ∈ L, B u v = 0 := by
        intro u hu v hv
        obtain ⟨u₁, hu₁, _, ⟨a, ha, rfl⟩, rfl⟩ := Submodule.mem_sup.mp hu
        obtain ⟨v₁, hv₁, _, ⟨b, hb, rfl⟩, rfl⟩ := Submodule.mem_sup.mp hv
        simp only [map_add, LinearMap.add_apply, Submodule.coe_subtype]
        rw [hU₁_iso u₁ hu₁ v₁ hv₁, b.2 u₁ (Submodule.mem_sup_left hu₁),
          hsym a.1 v₁, a.2 v₁ (Submodule.mem_sup_left hv₁)]
        have hab : B a.1 b.1 = 0 := hLp_iso a ha b hb
        rw [hab]
        simp
      have hL'_iso : ∀ u ∈ L', ∀ v ∈ L', B u v = 0 := by
        intro u hu v hv
        obtain ⟨u₂, hu₂, _, ⟨a, ha, rfl⟩, rfl⟩ := Submodule.mem_sup.mp hu
        obtain ⟨v₂, hv₂, _, ⟨b, hb, rfl⟩, rfl⟩ := Submodule.mem_sup.mp hv
        simp only [map_add, LinearMap.add_apply, Submodule.coe_subtype]
        rw [hU₂_iso u₂ hu₂ v₂ hv₂, b.2 u₂ (Submodule.mem_sup_right hu₂),
          hsym a.1 v₂, a.2 v₂ (Submodule.mem_sup_right hv₂)]
        have hab : B a.1 b.1 = 0 := hLp'_iso a ha b hb
        rw [hab]
        simp
      let d : Fin (kp + 1) → ℕ := Fin.cons m dp
      have hd_ev : ∀ i, Even (d i) ∧ 0 < d i := fun i ↦ by
        refine Fin.cases ?_ ?_ i
        · change Even m ∧ 0 < m
          exact ⟨hm_even, by omega⟩
        · exact hdp_ev
      have hd_bc : ∀ r, blockCount (1 + N) r =
          2 * ∑ i : Fin (kp + 1), if r = d i then 1 else 0 := fun r ↦ by
        rw [hbc_split r, hbc_W r, hdp_bc r, Fin.sum_univ_succ]
        simp only [d, Fin.cons_zero, Fin.cons_succ]
        split_ifs <;> omega
      let eL_split : (U₁ × Lp) ≃ₗ[K] L :=
        LinearEquiv.ofBijective
          ({ toFun := fun p ↦ ⟨(p.1 : V) + ((p.2 : Wperp) : V),
                Submodule.add_mem L (Submodule.mem_sup_left p.1.2)
                  (Submodule.mem_sup_right ⟨p.2.1, p.2.2, rfl⟩)⟩
             map_add' := fun p q ↦ Subtype.ext (by simp; abel)
             map_smul' := fun c p ↦ Subtype.ext (by simp) } : U₁ × Lp →ₗ[K] L)
          ⟨fun p q hpq ↦ by
            have hsub : (p.1 : V) - (q.1 : V) = ((q.2 : Wperp) : V) - ((p.2 : Wperp) : V) := by
              have h := congrArg Subtype.val hpq
              dsimp at h
              exact eq_sub_of_add_eq (by rw [sub_add_eq_add_sub, h]; abel)
            have hmemW : (p.1 : V) - (q.1 : V) ∈ W :=
              Submodule.mem_sup_left (Submodule.sub_mem U₁ p.1.2 q.1.2)
            have hmemP : (p.1 : V) - (q.1 : V) ∈ Wperp :=
              hsub ▸ Submodule.sub_mem Wperp q.2.1.2 p.2.1.2
            have h0 : (p.1 : V) - (q.1 : V) = 0 :=
              (Submodule.mem_bot K).mp (disjoint_iff.mp hdisj_W ▸ ⟨hmemW, hmemP⟩)
            exact Prod.ext (Subtype.ext (sub_eq_zero.mp h0))
              (Subtype.ext (Subtype.ext (sub_eq_zero.mp (hsub.symm.trans h0)).symm)),
           fun w ↦ by
            obtain ⟨u₁, hu₁, _, ⟨a, ha, rfl⟩, hEq⟩ := Submodule.mem_sup.mp w.2
            exact ⟨(⟨u₁, hu₁⟩, ⟨a, ha⟩), Subtype.ext hEq⟩⟩
      let eCons : ((Fin m → K) × (∀ i : Fin kp, Fin (dp i) → K)) ≃ₗ[K]
          (∀ i : Fin (kp + 1), Fin (d i) → K) :=
        { toFun := fun p i ↦ Fin.cases p.1 p.2 i
          invFun := fun f ↦ (f 0, fun i ↦ f i.succ)
          left_inv := fun ⟨a, b⟩ ↦ Prod.ext rfl rfl
          right_inv := fun f ↦ funext fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i
          map_add' := fun p q ↦ funext fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i
          map_smul' := fun c p ↦ funext fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i }
      let eL : L ≃ₗ[K] (∀ i : Fin (kp + 1), Fin (d i) → K) :=
        eL_split.symm.trans ((e1.prodCongr eLp).trans eCons)
      refine ⟨L, L', hL_N, hL'_N, kp + 1, d, hcompl_L, hL_iso, hL'_iso, hd_ev, hd_bc, eL, ?_⟩
      intro u
      obtain ⟨⟨u₁, a⟩, rfl⟩ := eL_split.surjective u
      have hNu : (⟨N (eL_split (u₁, a)), hL_N ⟨eL_split (u₁, a), (eL_split (u₁, a)).2, rfl⟩⟩ : L) =
          eL_split (⟨N u₁, hU₁_N ⟨u₁, u₁.2, rfl⟩⟩, ⟨NP a, hLp_N ⟨a, a.2, rfl⟩⟩) := by
        apply Subtype.ext
        change N ((u₁ : V) + ((a : Wperp) : V)) = N u₁ + N ((a : Wperp) : V)
        exact map_add N _ _
      rw [hNu]
      funext i
      refine Fin.cases ?_ ?_ i
      · simp only [eL, eCons, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply,
          LinearEquiv.prodCongr_apply, LinearEquiv.coe_mk, LinearMap.coe_mk,
          AddHom.coe_mk, he1]
        rfl
      · intro j
        simp only [eL, eCons, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply,
          LinearEquiv.prodCongr_apply, LinearEquiv.coe_mk, LinearMap.coe_mk,
          AddHom.coe_mk]
        have hj := congrFun (heLp a) j
        exact hj

/-- **Solve Proposition 2.1 (`solve_prop21_lagrangian_normalForm`)**
(`results/half-spin-oddp-solve.md` §2 Proposition 2.1, `f21407e`):
over ANY field `K` with `[Invertible (2 : K)]`, for any finite-dimensional nondegenerate quadratic
space `(V, Q)` and any orthogonal unipotent `g : V ≃ₗ[K] V` (`∀ v, Q (g v) = Q v`, `IsUnipotent g`)
with all Jordan blocks even (`∀ d, Odd d → blockCount g d = 0`):
1. there exists a `g`-invariant hyperbolic polarization `P : TauCeti.SpinPolarizationData Q` with
   `P.line = ⊥`, `P.W.map g ≤ P.W`, and `P.W'.map g ≤ P.W'`;
2. there exist `k : ℕ`, positive even sizes `d : Fin k → ℕ`, and a linear equivalence
   `eL : P.W ≃ₗ[K] (∀ i : Fin k, Fin (d i) → K)` intertwining `g|_{P.W}` with
   `LinearMap.piMap fun i ↦ jordanBlock K (d i)`;
3. `2 * ∑ i, d i = finrank K V`, and every Jordan block multiplicity of `g` is automatically even:
   `blockCount g m = 2 * ∑ i, if m = d i then 1 else 0`. -/
theorem solve_prop21_lagrangian_normalForm [FiniteDimensional K V]
    (Q : QuadraticForm K V) (hQ : Q.Nondegenerate) (g : V ≃ₗ[K] V)
    (hQg : ∀ v, Q (g v) = Q v) (hg_unip : IsUnipotent g.toLinearMap)
    (hg_even : ∀ d, Odd d → blockCount g.toLinearMap d = 0) :
    ∃ (P : SpinPolarizationData Q) (hW : P.W.map g.toLinearMap ≤ P.W)
      (_ : P.W'.map g.toLinearMap ≤ P.W') (k : ℕ) (d : Fin k → ℕ),
      P.line = ⊥ ∧
      (∀ i, Even (d i) ∧ 0 < d i) ∧
      2 * (∑ i : Fin k, d i) = finrank K V ∧
      (∀ m, blockCount g.toLinearMap m = 2 * ∑ i : Fin k, if m = d i then 1 else 0) ∧
      ∃ eL : P.W ≃ₗ[K] (∀ i : Fin k, Fin (d i) → K),
        ∀ u : P.W, eL ⟨g u, hW ⟨u, u.2, rfl⟩⟩ =
          (LinearMap.piMap fun i ↦ jordanBlock K (d i)) (eL u) := by
  let N := cayleyNilpotent hg_unip
  have hB_pres : ∀ x y, Q.polarBilin (g x) (g y) = Q.polarBilin x y := fun x y ↦ by
    simp only [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar, ← map_add, hQg]
  have hB_sym : ∀ x y, Q.polarBilin x y = Q.polarBilin y x :=
    fun x y ↦ QuadraticMap.polar_comm Q x y
  have hB_ndeg : Q.polarBilin.Nondegenerate := QuadraticMap.nondegenerate_polar_iff.mpr hQ
  have hN_even : ∀ d, Odd d → blockCount (1 + N) d = 0 := fun d hd ↦ by
    rw [blockCount_one_add_cayleyNilpotent hg_unip d]
    exact hg_even d hd
  obtain ⟨L, L', hLN, hL'N, k, d, hcompl, hL_iso, hL'_iso, hd_ev, hd_bc, eLN, heLN⟩ :=
    skewAdjoint_nilpotent_even_hyperbolic_decomp (finrank K V) V rfl Q.polarBilin hB_sym hB_ndeg
      N (isNilpotent_cayleyNilpotent hg_unip)
      (cayleyNilpotent_skewAdjoint Q.polarBilin hg_unip hB_pres) hN_even
  have hLg : L.map g.toLinearMap ≤ L := (submodule_map_le_iff_cayley hg_unip L).mpr hLN
  have hL'g : L'.map g.toLinearMap ≤ L' := (submodule_map_le_iff_cayley hg_unip L').mpr hL'N
  have hQ_of_B : ∀ v, Q.polarBilin v v = 0 → Q v = 0 := fun v hv ↦ by
    have h2 : (2 : K) * Q v = 0 := by
      have hpol : Q.polarBilin v v = Q (v + v) - Q v - Q v := rfl
      have hv2 : v + v = (2 : K) • v := by module
      rw [hpol, hv2, QuadraticMap.map_smul, smul_eq_mul] at hv
      linear_combination hv
    have := congrArg (⅟(2 : K) * ·) h2
    simpa [← mul_assoc] using this
  have hpair_left : ∀ x : L, (∀ y : L', QuadraticMap.polar Q x y = 0) → x = 0 := fun x hx ↦ by
    apply Subtype.ext
    apply hB_ndeg.1 x.1
    intro v
    have hv : v ∈ L ⊔ L' := by rw [codisjoint_iff.mp hcompl.codisjoint]; trivial
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hv
    rw [map_add, hL_iso x.1 x.2 a ha, zero_add]
    exact hx ⟨b, hb⟩
  let pairMap : L' →ₗ[K] Module.Dual K L :=
    { toFun := fun y ↦
        { toFun := fun x ↦ QuadraticMap.polar Q x y
          map_add' := fun x₁ x₂ ↦ by
            simp [← QuadraticMap.polarBilin_apply_apply]
          map_smul' := fun c x ↦ by
            simp [← QuadraticMap.polarBilin_apply_apply] }
      map_add' := fun y₁ y₂ ↦ by
        ext x
        simp [← QuadraticMap.polarBilin_apply_apply]
      map_smul' := fun c y ↦ by
        ext x
        simp [← QuadraticMap.polarBilin_apply_apply] }
  have hpair_inj : Function.Injective pairMap := by
    rw [injective_iff_map_eq_zero]
    intro y hy
    apply Subtype.ext
    apply hB_ndeg.2 y.1
    intro v
    have hv : v ∈ L ⊔ L' := by rw [codisjoint_iff.mp hcompl.codisjoint]; trivial
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hv
    rw [map_add, LinearMap.add_apply, hL'_iso b hb y.1 y.2, add_zero]
    exact LinearMap.congr_fun hy ⟨a, ha⟩
  let pairMapRev : L →ₗ[K] Module.Dual K L' :=
    { toFun := fun x ↦
        { toFun := fun y ↦ QuadraticMap.polar Q x y
          map_add' := fun y₁ y₂ ↦ by
            simp [← QuadraticMap.polarBilin_apply_apply]
          map_smul' := fun c y ↦ by
            simp [← QuadraticMap.polarBilin_apply_apply] }
      map_add' := fun x₁ x₂ ↦ by
        ext y
        simp [← QuadraticMap.polarBilin_apply_apply]
      map_smul' := fun c x ↦ by
        ext y
        simp [← QuadraticMap.polarBilin_apply_apply] }
  have hpairRev_inj : Function.Injective pairMapRev := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    exact hpair_left x fun y ↦ LinearMap.congr_fun hx y
  have hfin_eq : finrank K L' = finrank K (Module.Dual K L) := by
    have h1 : finrank K L' ≤ finrank K (Module.Dual K L) :=
      LinearMap.finrank_le_finrank_of_injective hpair_inj
    have h2 : finrank K L ≤ finrank K (Module.Dual K L') :=
      LinearMap.finrank_le_finrank_of_injective hpairRev_inj
    rw [Subspace.dual_finrank_eq] at h1 h2 ⊢
    omega
  let pairEquiv : L' ≃ₗ[K] Module.Dual K L :=
    LinearEquiv.ofBijective pairMap
      ⟨hpair_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin_eq).mp hpair_inj⟩
  let P : SpinPolarizationData Q :=
    { W := L
      W' := L'
      line := ⊥
      decompositionEquiv :=
        LinearEquiv.prodUnique.trans (Submodule.prodEquivOfIsCompl L L' hcompl)
      decompositionEquiv_apply := fun x ↦ by
        rw [LinearEquiv.trans_apply, LinearEquiv.prodUnique_apply,
          Submodule.coe_prodEquivOfIsCompl', (Submodule.mem_bot K).mp x.2.2, add_zero]
      isotropic_W := fun x ↦ hQ_of_B x.1 (hL_iso x.1 x.2 x.1 x.2)
      isotropic_W' := fun y ↦ hQ_of_B y.1 (hL'_iso y.1 y.2 y.1 y.2)
      pairingEquiv := pairEquiv
      pairingEquiv_apply := fun _ _ ↦ rfl
      pairing_separatingLeft := hpair_left
      lineCoordinate := 0
      lineCoordinate_injective := fun a b _ ↦ Subtype.ext <| by
        rw [(Submodule.mem_bot K).mp a.2, (Submodule.mem_bot K).mp b.2]
      lineCoordinate_sq := fun z ↦ by
        rw [(Submodule.mem_bot K).mp z.2, map_zero, LinearMap.zero_apply, mul_zero]
      line_orthogonal_W := fun z x ↦ by
        rw [(Submodule.mem_bot K).mp z.2, QuadraticMap.polar_zero_left]
      line_orthogonal_W' := fun z y ↦ by
        rw [(Submodule.mem_bot K).mp z.2, QuadraticMap.polar_zero_left] }
  have hfinL : finrank K L = ∑ i : Fin k, d i := by
    rw [eLN.finrank_eq, Module.finrank_pi_fintype]
    exact Finset.sum_congr rfl fun i _ ↦ Module.finrank_fin_fun K
  have hfinV : 2 * (∑ i : Fin k, d i) = finrank K V := by
    have hsup := Submodule.finrank_sup_add_finrank_inf_eq L L'
    rw [codisjoint_iff.mp hcompl.codisjoint, disjoint_iff.mp hcompl.disjoint,
      finrank_top, finrank_bot, add_zero] at hsup
    rw [Subspace.dual_finrank_eq] at hfin_eq
    omega
  let gL : Module.End K L := g.toLinearMap.restrict fun u hu ↦ hLg ⟨u, hu, rfl⟩
  let NL : Module.End K L := N.restrict fun u hu ↦ hLN ⟨u, hu, rfl⟩
  have hgL_unip : IsUnipotent gL := by
    obtain ⟨r, hr⟩ := hg_unip
    refine ⟨r, ?_⟩
    ext ⟨u, hu⟩
    have hpowL : ∀ (t : ℕ) (v : L), (((gL - 1) ^ t) v : V) = ((g.toLinearMap - 1) ^ t) v :=
      fun t ↦ by
        induction t with
        | zero => intro _; rfl
        | succ t iht =>
          intro v
          rw [pow_succ', Module.End.mul_apply, pow_succ', Module.End.mul_apply]
          change g (((gL - 1) ^ t) v : V) - (((gL - 1) ^ t) v : V) = _
          rw [iht v]; rfl
    rw [hpowL, hr]; rfl
  have hNL_eq_cayley : NL = cayleyNilpotent hgL_unip := by
    have hmul : (1 + gL) * NL = 1 - gL := by
      ext ⟨u, hu⟩
      have h1 := LinearMap.congr_fun (one_add_mul_cayleyNilpotent hg_unip) u
      simpa [gL, NL, N, Module.End.mul_apply] using h1
    apply (isUnit_one_add_of_isUnipotent hgL_unip).mul_left_cancel
    rw [hmul, one_add_mul_cayleyNilpotent hgL_unip]
  have hpiece : ∀ i : Fin k,
      let Ui : Submodule K L :=
        Submodule.map eLN.symm.toLinearMap
          (LinearMap.range (LinearMap.single K (fun j : Fin k ↦ Fin (d j) → K) i))
      Ui.map NL ≤ Ui ∧ ∃ hUi_gL : Ui.map gL ≤ Ui,
      ∃ ei : Ui ≃ₗ[K] (Fin (d i) → K),
        ∀ u : Ui, ei ⟨gL u, hUi_gL ⟨u, u.2, rfl⟩⟩ = jordanBlock K (d i) (ei u) := by
    intro i
    let Ui : Submodule K L :=
      Submodule.map eLN.symm.toLinearMap
        (LinearMap.range (LinearMap.single K (fun j : Fin k ↦ Fin (d j) → K) i))
    have hUi_NL : Ui.map NL ≤ Ui := by
      rintro _ ⟨_, ⟨_, ⟨v, rfl⟩, rfl⟩, rfl⟩
      refine ⟨LinearMap.single K (fun j : Fin k ↦ Fin (d j) → K) i (shift K (d i) v),
        ⟨shift K (d i) v, rfl⟩, ?_⟩
      apply eLN.injective
      rw [LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
      have h := heLN (eLN.symm (LinearMap.single K (fun j : Fin k ↦ Fin (d j) → K) i v))
      rw [LinearEquiv.apply_symm_apply] at h
      change eLN (NL _) = _ at h
      rw [h]
      funext j
      simp only [LinearMap.piMap, LinearMap.pi_apply, LinearMap.comp_apply, LinearMap.proj_apply,
        LinearMap.single_apply]
      by_cases hji : j = i
      · subst hji; simp
      · simp [Pi.single_eq_of_ne hji]
    have hUi_gL : Ui.map gL ≤ Ui := by
      rw [submodule_map_le_iff_cayley hgL_unip Ui, ← hNL_eq_cayley]
      exact hUi_NL
    have hdi_pos : 1 ≤ d i := (hd_ev i).2
    let x0 : L := eLN.symm (LinearMap.single K (fun j : Fin k ↦ Fin (d j) → K) i
      (Pi.single ⟨d i - 1, by omega⟩ 1))
    have hx0_mem : x0 ∈ Ui := ⟨_, ⟨_, rfl⟩, rfl⟩
    have hpow_NL : ∀ t (v : Fin (d i) → K),
        (NL ^ t) (eLN.symm (LinearMap.single K (fun j : Fin k ↦ Fin (d j) → K) i v)) =
          eLN.symm (LinearMap.single K (fun j : Fin k ↦ Fin (d j) → K) i ((shift K (d i) ^ t) v)) :=
      fun t ↦ by
        induction t with
        | zero => intro _; simp
        | succ t iht =>
          intro v
          rw [pow_succ', Module.End.mul_apply, iht, pow_succ', Module.End.mul_apply]
          apply eLN.injective
          rw [LinearEquiv.apply_symm_apply]
          have h := heLN (eLN.symm (LinearMap.single K (fun j : Fin k ↦ Fin (d j) → K) i
            ((shift K (d i) ^ t) v)))
          rw [LinearEquiv.apply_symm_apply] at h
          change eLN (NL _) = _ at h
          rw [h]
          funext j
          simp only [LinearMap.piMap, LinearMap.pi_apply, LinearMap.comp_apply,
            LinearMap.proj_apply, LinearMap.single_apply]
          by_cases hji : j = i
          · subst hji; simp
          · simp [Pi.single_eq_of_ne hji]
    have hUi_fin : finrank K Ui = d i := by
      have hinj : Function.Injective (eLN.symm.toLinearMap.comp
          (LinearMap.single K (fun j : Fin k ↦ Fin (d j) → K) i)) :=
        eLN.symm.injective.comp (Pi.single_injective (M := fun j : Fin k ↦ Fin (d j) → K) i)
      have hrange : LinearMap.range (eLN.symm.toLinearMap.comp
          (LinearMap.single K (fun j : Fin k ↦ Fin (d j) → K) i)) = Ui := by
        rw [LinearMap.range_comp]
      rw [← hrange, LinearMap.finrank_range_of_inj hinj, Module.finrank_fin_fun]
    have hpow_gL_eq : ∀ t (u : L),
        ((gL - 1) ^ t) u =
          (((-(1 + gL) : Module.End K L) ^ t) * (NL ^ t)) u := fun t u ↦ by
      rw [hNL_eq_cayley, cayleyNilpotent_pow_eq hgL_unip t]
      let invL : Module.End K L := ↑((isUnit_one_add_of_isUnipotent hgL_unip).unit⁻¹)
      have hcomm : Commute (-(1 + gL) : Module.End K L) (-invL) := by
        change (-(1 + gL)) * (-invL) = (-invL) * (-(1 + gL))
        rw [neg_mul_neg, neg_mul_neg]
        change (↑(isUnit_one_add_of_isUnipotent hgL_unip).unit : Module.End K L) * invL =
          invL * ↑(isUnit_one_add_of_isUnipotent hgL_unip).unit
        rw [Units.mul_inv, Units.inv_mul]
      rw [← mul_assoc, ← hcomm.mul_pow t]
      have h1 : (-(1 + gL)) * (-invL) = 1 := by
        rw [neg_mul_neg]
        exact (isUnit_one_add_of_isUnipotent hgL_unip).unit.mul_inv
      rw [h1, one_pow, one_mul]
    have hpow0_Ui : ∀ u ∈ Ui, ((gL - 1) ^ d i) u = 0 := by
      rintro _ ⟨_, ⟨v, rfl⟩, rfl⟩
      rw [hpow_gL_eq, Module.End.mul_apply, LinearEquiv.coe_coe, hpow_NL, shift_pow_self,
        LinearMap.zero_apply, map_zero, map_zero, map_zero]
    have hpow1_x0 : ((gL - 1) ^ (d i - 1)) x0 ≠ 0 := by
      rw [hpow_gL_eq, Module.End.mul_apply]
      have hunit : IsUnit ((-(1 + gL) : Module.End K L) ^ (d i - 1)) :=
        ((isUnit_one_add_of_isUnipotent hgL_unip).neg).pow (d i - 1)
      intro h0
      have hNL0 : (NL ^ (d i - 1)) x0 = 0 := by
        have h2 := congrArg (fun z ↦ (↑(hunit.unit⁻¹) : Module.End K L) z) h0
        rw [map_zero, ← Module.End.mul_apply] at h2
        have hinv : (↑(hunit.unit⁻¹) : Module.End K L) *
            ((-(1 + gL) : Module.End K L) ^ (d i - 1)) = 1 := hunit.unit.inv_mul
        rw [hinv, Module.End.one_apply] at h2
        exact h2
      rw [hpow_NL] at hNL0
      have h4 := congrArg (fun z ↦ (eLN z) i ⟨0, by omega⟩) hNL0
      rw [map_zero, LinearEquiv.apply_symm_apply] at h4
      simp only [LinearMap.single_apply, Pi.single_eq_same, Pi.zero_apply, shift_pow_apply] at h4
      have hlt : 0 + (d i - 1) < d i := by omega
      simp only [hlt, ↓reduceDIte] at h4
      have hfin0 : (⟨0 + (d i - 1), hlt⟩ : Fin (d i)) = ⟨d i - 1, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [hfin0, Pi.single_eq_same] at h4
      exact one_ne_zero h4
    obtain ⟨ei, hei⟩ := cyclic_block_equiv_jordan hgL_unip hdi_pos hUi_gL hUi_fin hx0_mem
      hpow0_Ui hpow1_x0
    exact ⟨hUi_NL, hUi_gL, ei, hei⟩
  choose hUi_NL hUi_gL ei hei using hpiece
  let projUi : ∀ i : Fin k, L →ₗ[K]
      Submodule.map eLN.symm.toLinearMap
        (LinearMap.range (LinearMap.single K (fun j : Fin k ↦ Fin (d j) → K) i)) := fun i ↦
    { toFun := fun u ↦
        ⟨eLN.symm (LinearMap.single K (fun j : Fin k ↦ Fin (d j) → K) i (eLN u i)),
          ⟨_, ⟨eLN u i, rfl⟩, rfl⟩⟩
      map_add' := fun u v ↦ Subtype.ext (by simp [Pi.single_add])
      map_smul' := fun c u ↦ Subtype.ext (by simp) }
  let eL_map : L →ₗ[K] (∀ i : Fin k, Fin (d i) → K) :=
    LinearMap.pi fun i ↦ (ei i).toLinearMap.comp (projUi i)
  have hsum_proj : ∀ u : L, ∑ i : Fin k, ((projUi i u : L)) = u := fun u ↦ by
    apply eLN.injective
    rw [map_sum]
    funext j
    simp only [Finset.sum_apply, projUi, LinearMap.coe_mk, AddHom.coe_mk,
      LinearEquiv.apply_symm_apply, LinearMap.single_apply]
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hne; simp [Pi.single_eq_of_ne (Ne.symm hne)]
    · intro hnot; exact absurd (Finset.mem_univ j) hnot
  have heL_inj : Function.Injective eL_map := by
    rw [injective_iff_map_eq_zero]
    intro u hu
    rw [← hsum_proj u]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hi : ei i (projUi i u) = 0 := congrFun hu i
    exact congrArg Subtype.val ((ei i).map_eq_zero_iff.mp hi)
  have heL_fin : finrank K L = finrank K (∀ i : Fin k, Fin (d i) → K) := by
    rw [hfinL, Module.finrank_pi_fintype]
    exact Finset.sum_congr rfl fun i _ ↦ (Module.finrank_fin_fun K).symm
  let eL : P.W ≃ₗ[K] (∀ i : Fin k, Fin (d i) → K) :=
    LinearEquiv.ofBijective eL_map
      ⟨heL_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank heL_fin).mp heL_inj⟩
  have hproj_gL : ∀ i (u : L),
      projUi i (gL u) = ⟨gL (projUi i u), hUi_gL i ⟨_, (projUi i u).2, rfl⟩⟩ :=
    fun i u ↦ by
      have hsum := congrArg gL (hsum_proj u)
      rw [map_sum] at hsum
      have hmem : ∀ j : Fin k, gL (projUi j u) ∈
          Submodule.map eLN.symm.toLinearMap
            (LinearMap.range (LinearMap.single K (fun t : Fin k ↦ Fin (d t) → K) j)) := fun j ↦
        hUi_gL j ⟨_, (projUi j u).2, rfl⟩
      apply Subtype.ext
      apply eLN.injective
      change eLN (eLN.symm (LinearMap.single K (fun t : Fin k ↦ Fin (d t) → K) i (eLN (gL u) i))) =
        eLN (gL (projUi i u))
      rw [LinearEquiv.apply_symm_apply, ← hsum, map_sum]
      funext t
      simp only [LinearMap.single_apply, Finset.sum_apply]
      obtain ⟨_, ⟨vi, hvi⟩, hmemi⟩ := hmem i
      have hcoord : ∀ j : Fin k, ∀ s : Fin k, s ≠ j → eLN (gL (projUi j u)) s = 0 :=
        fun j s hsj ↦ by
          obtain ⟨_, ⟨vj, rfl⟩, hj⟩ := hmem j
          rw [← hj]
          change eLN (eLN.symm (LinearMap.single K (fun t : Fin k ↦ Fin (d t) → K) j vj)) s = 0
          rw [LinearEquiv.apply_symm_apply]
          simp [Pi.single_eq_of_ne hsj]
      by_cases hti : t = i
      · subst hti
        rw [Pi.single_eq_same, Finset.sum_eq_single t]
        · intro j _ hne; exact hcoord j t (Ne.symm hne)
        · intro hnot; exact absurd (Finset.mem_univ t) hnot
      · rw [Pi.single_eq_of_ne hti]
        exact (hcoord i t hti).symm
  refine ⟨P, hLg, hL'g, k, d, rfl, hd_ev, hfinV, ?_, eL, fun u ↦ ?_⟩
  · intro m
    rw [← blockCount_one_add_cayleyNilpotent hg_unip m]
    exact hd_bc m
  · funext i
    simp only [eL, eL_map, LinearMap.piMap, LinearMap.pi_apply,
      LinearMap.comp_apply, LinearMap.proj_apply]
    change ei i (projUi i (gL u)) = jordanBlock K (d i) (ei i (projUi i u))
    rw [hproj_gL i u]
    exact hei i (projUi i u)

/-- **Bonus Corollary of Proposition 2.1**: every Jordan block of an orthogonal unipotent element
with all blocks even automatically occurs with even multiplicity. -/
theorem even_blockCount_of_orthogonal_veryEven [FiniteDimensional K V]
    (Q : QuadraticForm K V) (hQ : Q.Nondegenerate) (g : V ≃ₗ[K] V)
    (hQg : ∀ v, Q (g v) = Q v) (hg_unip : IsUnipotent g.toLinearMap)
    (hg_even : ∀ d, Odd d → blockCount g.toLinearMap d = 0) (m : ℕ) :
    Even (blockCount g.toLinearMap m) := by
  obtain ⟨_, _, _, k, d, _, _, _, hbc, _⟩ :=
    solve_prop21_lagrangian_normalForm Q hQ g hQg hg_unip hg_even
  rw [hbc m]
  exact even_two_mul _

end Prop21LagrangianNormalForm

/-! ### 3. Proposition 2.2 (Lagrangian Model of `Spin(Q)`, Polarization Independence) -/

section Prop22SpinGroupModel

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

private lemma exteriorMap_contractLeft_aux {W : Type*} [AddCommGroup W] [Module K W]
    (h : W →ₗ[K] W) (d : Module.Dual K W) (s : ExteriorAlgebra K W) :
    ExteriorAlgebra.map h (CliffordAlgebra.contractLeft (d ∘ₗ h) s) =
      CliffordAlgebra.contractLeft d (ExteriorAlgebra.map h s) := by
  induction s using CliffordAlgebra.left_induction with
  | algebraMap r => simp [CliffordAlgebra.contractLeft_algebraMap]
  | add x y hx hy => simp only [map_add, hx, hy]
  | ι_mul x m hx =>
    rw [CliffordAlgebra.contractLeft_ι_mul, map_sub, map_smul, map_mul, hx]
    have hι : ExteriorAlgebra.map h (CliffordAlgebra.ι (0 : QuadraticForm K W) m) =
        CliffordAlgebra.ι (0 : QuadraticForm K W) (h m) :=
      ExteriorAlgebra.map_apply_ι h m
    rw [map_mul, hι, CliffordAlgebra.contractLeft_ι_mul]
    rfl

private lemma topCoord_contractLeft_eq_zero {W : Type*} [AddCommGroup W] [Module K W]
    [FiniteDimensional K W] (φ : Module.Dual K W) (z : ExteriorAlgebra K W) :
    (Module.finBasis K W).ExteriorAlgebra.coord Finset.univ
      (CliffordAlgebra.contractLeft φ z) = 0 := by
  let b := Module.finBasis K W
  let n := finrank K W
  have hmem_pow : ∀ r (v : Fin r → W),
      CliffordAlgebra.contractLeft φ (ExteriorAlgebra.ιMulti K r v) ∈
        (⋀[K]^(r - 1) W : Submodule K (ExteriorAlgebra K W)) := by
    intro r
    induction r with
    | zero =>
      intro v
      rw [ExteriorAlgebra.ιMulti_apply]
      simp [CliffordAlgebra.contractLeft_one]
    | succ r ih =>
      intro v
      rw [ExteriorAlgebra.ιMulti_succ_apply, CliffordAlgebra.contractLeft_ι_mul]
      refine Submodule.sub_mem _ ?_ ?_
      · exact Submodule.smul_mem _ _ (ExteriorAlgebra.ιMulti_range K r ⟨v ∘ Fin.succ, rfl⟩)
      · cases r with
        | zero =>
          rw [ExteriorAlgebra.ιMulti_apply]
          simp [CliffordAlgebra.contractLeft_one]
        | succ r =>
          have hprev := ih (v ∘ Fin.succ)
          have hmul : ∀ a ∈ (⋀[K]^r W : Submodule K (ExteriorAlgebra K W)),
              ExteriorAlgebra.ι K (v 0) * a ∈
                (⋀[K]^(r + 1) W : Submodule K (ExteriorAlgebra K W)) := fun a ha ↦ by
            rw [← exteriorPower.ιMulti_span_fixedDegree K r] at ha
            refine Submodule.span_induction ?_ ?_ ?_ ?_ ha
            · rintro _ ⟨w, rfl⟩
              have h1 : ExteriorAlgebra.ι K (v 0) * ExteriorAlgebra.ιMulti K r w =
                  ExteriorAlgebra.ιMulti K (r + 1) (Fin.cons (v 0) w) := by
                rw [ExteriorAlgebra.ιMulti_succ_apply, Fin.cons_zero]
                rfl
              rw [h1]
              exact ExteriorAlgebra.ιMulti_range K (r + 1) ⟨_, rfl⟩
            · simp
            · intro a₁ a₂ _ _ h1 h2; rw [mul_add]; exact Submodule.add_mem _ h1 h2
            · intro c a₁ _ h1; rw [mul_smul_comm]; exact Submodule.smul_mem _ c h1
          exact hmul _ hprev
  have htop_lt : ∀ r, r < n → ∀ w ∈ (⋀[K]^r W : Submodule K (ExteriorAlgebra K W)),
      b.ExteriorAlgebra.coord Finset.univ w = 0 := by
    intro r hr w hw
    let w' : ⋀[K]^r W := ⟨w, hw⟩
    have hspan : w' ∈ Submodule.span K (Set.range (b.exteriorPower r)) := by
      rw [(b.exteriorPower r).span_eq]; trivial
    have hlin : (b.ExteriorAlgebra.coord Finset.univ).comp (⋀[K]^r W).subtype w' = 0 := by
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hspan
      · rintro _ ⟨t, rfl⟩
        simp only [LinearMap.comp_apply, Submodule.coe_subtype,
          ← ExteriorAlgebra.basis_eq_coe_basis]
        have hne : t.1 ≠ Finset.univ := by
          intro heq
          have hcard : t.1.card = r := t.2
          rw [heq, Finset.card_univ, Fintype.card_fin] at hcard
          omega
        rw [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_of_ne hne.symm]
      · simp
      · intro a₁ a₂ _ _ h1 h2; rw [map_add, h1, h2, add_zero]
      · intro c a₁ _ h1; rw [map_smul, h1, smul_zero]
    exact hlin
  have hz : z ∈ Submodule.span K (Set.range b.ExteriorAlgebra) := by
    rw [b.ExteriorAlgebra.span_eq]; trivial
  have hgoal : (b.ExteriorAlgebra.coord Finset.univ).comp
      (CliffordAlgebra.contractLeft φ) z = 0 := by
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
    · rintro _ ⟨S, rfl⟩
      simp only [LinearMap.comp_apply]
      by_cases hS0 : S.card = 0
      · have hSe : S = ∅ := Finset.card_eq_zero.mp hS0
        subst hSe
        rw [ExteriorAlgebra.basis_apply_ofCard b (n := 0) rfl]
        simp only [ExteriorAlgebra.ιMulti_family, ExteriorAlgebra.ιMulti_apply]
        simp [CliffordAlgebra.contractLeft_one]
      · have hle : S.card ≤ n := by
          have := Finset.card_le_univ S
          rwa [Fintype.card_fin] at this
        rw [ExteriorAlgebra.basis_apply_ofCard b (n := S.card) rfl]
        exact htop_lt (S.card - 1) (by omega) _ (hmem_pow S.card _)
    · simp
    · intro a₁ a₂ _ _ h1 h2; rw [map_add, h1, h2, add_zero]
    · intro c a₁ _ h1; rw [map_smul, h1, smul_zero]
  exact hgoal

private lemma chevalley_form_contractLeft {W : Type*} [AddCommGroup W] [Module K W]
    [FiniteDimensional K W] (φ : Module.Dual K W) (s t : ExteriorAlgebra K W) :
    let top := (Module.finBasis K W).ExteriorAlgebra.coord Finset.univ
    top (CliffordAlgebra.reverse (CliffordAlgebra.contractLeft φ s) * t) =
      top (CliffordAlgebra.reverse s * CliffordAlgebra.contractLeft φ t) := by
  dsimp only
  set top := (Module.finBasis K W).ExteriorAlgebra.coord Finset.univ
  have hwedge : ∀ (x : W) (a b : ExteriorAlgebra K W),
      top (CliffordAlgebra.reverse (ExteriorAlgebra.ι K x * a) * b) =
        top (CliffordAlgebra.reverse a * (ExteriorAlgebra.ι K x * b)) := fun x a b ↦ by
    rw [CliffordAlgebra.reverse.map_mul, CliffordAlgebra.reverse_ι, mul_assoc]
  induction s using CliffordAlgebra.left_induction generalizing t with
  | algebraMap r =>
    rw [CliffordAlgebra.contractLeft_algebraMap, map_zero, zero_mul, map_zero,
      CliffordAlgebra.reverse.commutes, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
      map_smul, topCoord_contractLeft_eq_zero, smul_zero]
  | add a b iha ihb =>
    simp only [map_add, add_mul, iha, ihb]
  | ι_mul a x ih =>
    rw [CliffordAlgebra.contractLeft_ι_mul, map_sub, map_smul, sub_mul, smul_mul_assoc, map_sub,
      map_smul, hwedge, ih (ExteriorAlgebra.ι K x * t), CliffordAlgebra.contractLeft_ι_mul,
      mul_sub, mul_smul_comm, map_sub, map_smul, sub_sub_cancel, hwedge]

private lemma chevalley_form_spinAction {Q : QuadraticForm K V} (P : SpinPolarizationData Q)
    [FiniteDimensional K V] (hline : P.line = ⊥) (a : CliffordAlgebra Q)
    (s t : ExteriorAlgebra K P.W) :
    let top := (Module.finBasis K P.W).ExteriorAlgebra.coord Finset.univ
    top (CliffordAlgebra.reverse (spinAction Q P a s) * t) =
      top (CliffordAlgebra.reverse s * spinAction Q P (CliffordAlgebra.reverse a) t) := by
  dsimp only
  set top := (Module.finBasis K P.W).ExteriorAlgebra.coord Finset.univ
  have hvec : ∀ (v : V) (s t : ExteriorAlgebra K P.W),
      top (CliffordAlgebra.reverse (P.cliffordOperator v s) * t) =
        top (CliffordAlgebra.reverse s * P.cliffordOperator v t) := fun v s t ↦ by
    obtain ⟨⟨⟨x, y⟩, z⟩, rfl⟩ := P.decompositionEquiv.surjective v
    have hz : (z : V) = 0 := (Submodule.mem_bot K).mp (hline ▸ z.2)
    rw [P.decompositionEquiv_apply, hz, add_zero, map_add, LinearMap.add_apply, LinearMap.add_apply,
      P.cliffordOperator_coe_W, P.cliffordOperator_coe_W', P.wedge_apply, P.wedge_apply,
      P.contract_apply, P.contract_apply, map_add, add_mul, mul_add, map_add, map_add]
    congr 1
    · rw [CliffordAlgebra.reverse.map_mul, CliffordAlgebra.reverse_ι, mul_assoc]
    · exact chevalley_form_contractLeft (P.pairingEquiv y) s t
  induction a using CliffordAlgebra.left_induction generalizing s t with
  | algebraMap r =>
    simp only [CliffordAlgebra.reverse.commutes, AlgHom.commutes,
      Module.algebraMap_end_apply, map_smul, smul_mul_assoc, mul_smul_comm]
  | add x y ihx ihy =>
    simp only [map_add, LinearMap.add_apply, add_mul, mul_add, ihx, ihy]
  | ι_mul x v ih =>
    rw [map_mul (spinAction Q P), Module.End.mul_apply, spinAction_ι,
      CliffordAlgebra.reverse.map_mul, CliffordAlgebra.reverse_ι,
      map_mul (spinAction Q P), Module.End.mul_apply, spinAction_ι, hvec, ih]

/-- **Solve Proposition 2.2 (Action on a `u`-Adapted Polarization)**
(`results/half-spin-oddp-solve.md` §2 Proposition 2.2, `f21407e`):
over ANY field `K` with `[Invertible (2 : K)]`, for any finite-dimensional `(V, Q)`, any
polarization `P : SpinPolarizationData Q` with `P.line = ⊥`, and any `u : spinGroup Q` whose vector
action `g = spinVectorAction Q u` stabilizes `P.W` and `P.W'` (inducing `gW : Module.End K P.W`),
there exists a scalar `c : K` such that:
1. `TauCeti.spinRep Q P u = c • (ExteriorAlgebra.map gW).toLinearMap`,
2. `c ^ 2 * LinearMap.det gW = 1` (hence `c ≠ 0`),
3. if `IsUnipotent gW`, then `c ^ 2 = 1` (`c = 1 ∨ c = -1`) and
   `IsUnipotent (TauCeti.spinRep Q P u) ↔ c = 1`. -/
theorem spinRep_eq_smul_exteriorAlgebra_map [Invertible (2 : K)] [FiniteDimensional K V]
    {Q : QuadraticForm K V} (P : SpinPolarizationData Q) (hline : P.line = ⊥)
    (u : spinGroup Q)
    (hW : P.W.map (spinVectorAction Q u).toLinearMap ≤ P.W)
    (hW' : P.W'.map (spinVectorAction Q u).toLinearMap ≤ P.W') :
    let gW : Module.End K P.W :=
      (spinVectorAction Q u).toLinearMap.restrict fun x hx ↦ hW ⟨x, hx, rfl⟩
    ∃ c : K,
      (TauCeti.spinRep Q P u : Module.End K (ExteriorAlgebra K P.W)) =
        c • (ExteriorAlgebra.map gW).toLinearMap ∧
      c ^ 2 * LinearMap.det gW = 1 ∧
      (IsUnipotent gW → (c = 1 ∨ c = -1) ∧
        (IsUnipotent (TauCeti.spinRep Q P u : Module.End K (ExteriorAlgebra K P.W)) ↔ c = 1)) := by
  dsimp only
  set g := spinVectorAction Q u
  set gW : Module.End K P.W := g.toLinearMap.restrict fun x hx ↦ hW ⟨x, hx, rfl⟩
  have hgW_inj : Function.Injective gW := fun x y hxy ↦
    Subtype.ext (g.injective (congrArg Subtype.val hxy))
  have hgW_bij : Function.Bijective gW :=
    ⟨hgW_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hgW_inj⟩
  let gWEquiv : P.W ≃ₗ[K] P.W := LinearEquiv.ofBijective gW hgW_bij
  let Φ : ExteriorAlgebra K P.W ≃ₐ[K] ExteriorAlgebra K P.W :=
    AlgEquiv.ofAlgHom (ExteriorAlgebra.map gWEquiv.toLinearMap)
      (ExteriorAlgebra.map gWEquiv.symm.toLinearMap)
      (by rw [ExteriorAlgebra.map_comp_map]; simp)
      (by rw [ExteriorAlgebra.map_comp_map]; simp)
  have hΦ_cliff : ∀ (v : V) (s : ExteriorAlgebra K P.W),
      Φ (P.cliffordOperator v s) = P.cliffordOperator (g v) (Φ s) := by
    intro v s
    obtain ⟨⟨⟨x, y⟩, z⟩, rfl⟩ := P.decompositionEquiv.surjective v
    have hz : (z : V) = 0 := (Submodule.mem_bot K).mp (hline ▸ z.2)
    simp only [P.decompositionEquiv_apply, hz, add_zero, map_add, LinearMap.add_apply]
    congr 1
    · have hgx : g (x : V) = (gW x : V) := rfl
      rw [P.cliffordOperator_coe_W, hgx, P.cliffordOperator_coe_W, P.wedge_apply, P.wedge_apply,
        map_mul]
      change ExteriorAlgebra.map gW (ExteriorAlgebra.ι K x) * Φ s = _
      rw [ExteriorAlgebra.map_apply_ι]
    · let gy : P.W' := ⟨g y, hW' ⟨y, y.2, rfl⟩⟩
      have hgy : g (y : V) = (gy : V) := rfl
      rw [P.cliffordOperator_coe_W', hgy, P.cliffordOperator_coe_W', P.contract_apply,
        P.contract_apply]
      have hpair : P.pairingEquiv y = (P.pairingEquiv gy).comp gW := by
        ext a
        simp only [LinearMap.comp_apply, P.pairingEquiv_apply]
        have hpol : QuadraticMap.polar Q (g a) (g y) = QuadraticMap.polar Q a y := by
          simp only [g, QuadraticMap.polar, ← map_add, spinVectorAction_map_app]
        exact hpol.symm
      rw [hpair]
      exact exteriorMap_contractLeft_aux gW (P.pairingEquiv gy) s
  set T : Module.End K (ExteriorAlgebra K P.W) := TauCeti.spinRep Q P u
  have hT_cliff : ∀ (v : V) (s : ExteriorAlgebra K P.W),
      T (P.cliffordOperator v s) = P.cliffordOperator (g v) (T s) := fun v s ↦ by
    have h1 : CliffordAlgebra.ι Q (g v) * (u : CliffordAlgebra Q) =
        (u : CliffordAlgebra Q) * CliffordAlgebra.ι Q v := by
      rw [CliffordAlgebra.ι_spinVectorAction_apply, mul_assoc]
      have hinv : star (u : CliffordAlgebra Q) * (u : CliffordAlgebra Q) = 1 := by
        have h' := congrArg (fun z : spinGroup Q ↦ (z : CliffordAlgebra Q)) (inv_mul_cancel u)
        rw [← spinGroup.star_eq_inv u] at h'
        simp
      rw [hinv, mul_one]
    have h2 := congrArg (fun a ↦ spinAction Q P a s) h1
    simpa [T, Module.End.mul_apply] using h2.symm
  let Z : Module.End K (ExteriorAlgebra K P.W) := Φ.symm.toLinearMap.comp T
  have hZ_comm_cliff : ∀ v : V, Z * P.cliffordOperator v = P.cliffordOperator v * Z := fun v ↦ by
    apply LinearMap.ext; intro s
    simp only [Z, Module.End.mul_apply, LinearMap.comp_apply, AlgEquiv.toLinearMap_apply]
    apply Φ.injective
    rw [AlgEquiv.apply_symm_apply, hT_cliff, hΦ_cliff, AlgEquiv.apply_symm_apply]
  have hZ_center : Z ∈ Subalgebra.center K (Module.End K (ExteriorAlgebra K P.W)) := by
    rw [Subalgebra.mem_center_iff]
    intro A
    obtain ⟨a, rfl⟩ := TauCeti.spinAction_surjective P A
    induction a using CliffordAlgebra.left_induction with
    | algebraMap r =>
      rw [AlgHom.commutes, Algebra.commutes]
    | add x y ihx ihy =>
      rw [map_add, mul_add, add_mul, ihx, ihy]
    | ι_mul x v ih =>
      rw [map_mul, spinAction_ι, mul_assoc, ih, ← mul_assoc, (hZ_comm_cliff v).symm, mul_assoc]
  rw [Algebra.IsCentral.center_eq_bot] at hZ_center
  obtain ⟨c, hc⟩ := Algebra.mem_bot.mp hZ_center
  have hT_eq : T = c • (ExteriorAlgebra.map gW).toLinearMap := by
    apply LinearMap.ext; intro s
    have h1 := LinearMap.congr_fun hc s
    simp only [Z, LinearMap.comp_apply, AlgEquiv.toLinearMap_apply,
      Module.algebraMap_end_apply] at h1
    have h2 := congrArg Φ h1
    rw [AlgEquiv.apply_symm_apply, map_smul] at h2
    exact h2.symm
  have htop_sq : c ^ 2 * LinearMap.det gW = 1 := by
    let b := Module.finBasis K P.W
    let top := b.ExteriorAlgebra.coord Finset.univ
    let ω : ExteriorAlgebra K P.W := b.ExteriorAlgebra Finset.univ
    have htopω : top ω = 1 := by
      simp [top, ω, Module.Basis.coord_apply]
    have hrev_u :
        CliffordAlgebra.reverse (u : CliffordAlgebra Q) * (u : CliffordAlgebra Q) = 1 := by
      have hinv : star (u : CliffordAlgebra Q) * (u : CliffordAlgebra Q) = 1 := by
        have h' := congrArg (fun z : spinGroup Q ↦ (z : CliffordAlgebra Q)) (inv_mul_cancel u)
        rw [← spinGroup.star_eq_inv u] at h'
        simp
      rwa [CliffordAlgebra.star_def, spinGroup.involute_eq u.2] at hinv
    have hpres : top (CliffordAlgebra.reverse (T 1) * T ω) = top ω := by
      have h1 := chevalley_form_spinAction P hline (u : CliffordAlgebra Q) 1 (T ω)
      dsimp only at h1
      have hTu : ∀ x, spinAction Q P (u : CliffordAlgebra Q) x = T x :=
        fun x ↦ (LinearMap.congr_fun (TauCeti.spinRep_apply Q P u) x).symm
      rw [hTu 1, ← hTu ω] at h1
      have hcancel : spinAction Q P (CliffordAlgebra.reverse (u : CliffordAlgebra Q))
          (spinAction Q P (u : CliffordAlgebra Q) ω) = ω := by
        rw [← Module.End.mul_apply, ← map_mul, hrev_u, map_one, Module.End.one_apply]
      rw [hcancel, CliffordAlgebra.reverse.map_one, one_mul, hTu ω] at h1
      exact h1
    have hT1 : T 1 = c • (1 : ExteriorAlgebra K P.W) := by
      rw [hT_eq, LinearMap.smul_apply, AlgHom.toLinearMap_apply, map_one]
    have hTω : T ω = (c * LinearMap.det gW) • ω := by
      rw [hT_eq, LinearMap.smul_apply, AlgHom.toLinearMap_apply]
      let t_top : Set.powersetCard (Fin (finrank K P.W)) (finrank K P.W) :=
        ⟨Finset.univ, by simp⟩
      have hω_coe : ω = (b.exteriorPower (finrank K P.W) t_top : ExteriorAlgebra K P.W) :=
        ExteriorAlgebra.basis_eq_coe_basis b t_top
      have hmap_ω : ExteriorAlgebra.map gW ω = LinearMap.det gW • ω := by
        rw [hω_coe, ← exteriorPower.coe_map gW _,
          LinearMap.map_exteriorPower_finrank_eq_det_smul gW]
        rfl
      rw [hmap_ω, smul_smul]
    rw [hT1, hTω, map_smul, CliffordAlgebra.reverse.map_one, smul_mul_assoc, mul_smul_comm,
      one_mul, map_smul, map_smul, htopω, smul_eq_mul, smul_eq_mul, mul_one] at hpres
    linear_combination hpres
  refine ⟨c, hT_eq, htop_sq, fun hunip ↦ ?_⟩
  have hdet1 : LinearMap.det gW = 1 := det_eq_one_of_isUnipotent hunip
  rw [hdet1, mul_one] at htop_sq
  have hc_pm : c = 1 ∨ c = -1 := sq_eq_one_iff.mp htop_sq
  refine ⟨hc_pm, ?_⟩
  constructor
  · intro hTunip
    obtain ⟨m, hm⟩ := hTunip
    have hpow1 : ∀ k, ((T - 1) ^ k) (1 : ExteriorAlgebra K P.W) =
        ((c - 1) ^ k) • (1 : ExteriorAlgebra K P.W) := fun k ↦ by
      induction k with
      | zero => simp
      | succ k ihk =>
        rw [pow_succ', Module.End.mul_apply, ihk, map_smul, LinearMap.sub_apply,
          Module.End.one_apply, hT_eq, LinearMap.smul_apply, AlgHom.toLinearMap_apply, map_one]
        have hsub1 : c • (1 : ExteriorAlgebra K P.W) - 1 = (c - 1) • 1 := by
          rw [sub_smul, one_smul]
        rw [hsub1, smul_smul, pow_succ]
    have h0 : ((c - 1) ^ m) • (1 : ExteriorAlgebra K P.W) = 0 := by
      rw [← hpow1 m, hm]; rfl
    have h1ne : (1 : ExteriorAlgebra K P.W) ≠ 0 := one_ne_zero
    have hcm0 : (c - 1) ^ m = 0 := (smul_eq_zero.mp h0).resolve_right h1ne
    exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero hcm0)
  · rintro rfl
    rw [hT_eq, one_smul]
    obtain ⟨m, hm⟩ := hunip
    set Mmap : ExteriorAlgebra K P.W →ₐ[K] ExteriorAlgebra K P.W := ExteriorAlgebra.map gW
    set Δ : Module.End K (ExteriorAlgebra K P.W) := Mmap.toLinearMap - 1
    have hcomm : ∀ (k : ℕ) (x : ExteriorAlgebra K P.W), (Δ ^ k) (Mmap x) = Mmap ((Δ ^ k) x) :=
      fun k ↦ by
        induction k with
        | zero => intro _; rfl
        | succ k ihk =>
          intro x
          rw [pow_succ', Module.End.mul_apply, Module.End.mul_apply, ihk]
          change Mmap (Mmap _) - Mmap _ = Mmap (Mmap _ - _)
          rw [map_sub, Module.End.one_apply]
    have hleib : ∀ (n : ℕ) (p q : ℕ), p + q = n →
        ∀ (a b : ExteriorAlgebra K P.W),
          (Δ ^ p) a = 0 → (Δ ^ q) b = 0 → (Δ ^ n) (a * b) = 0 := fun n ↦ by
      induction n with
      | zero =>
        intro p q hpq a b ha hb
        have hp0 : p = 0 := by omega
        subst hp0
        simp only [pow_zero, Module.End.one_apply] at ha ⊢
        rw [ha, zero_mul]
      | succ n ihn =>
        intro p q hpq a b ha hb
        cases p with
        | zero =>
          simp only [pow_zero, Module.End.one_apply] at ha
          rw [ha, zero_mul, map_zero]
        | succ p =>
          cases q with
          | zero =>
            simp only [pow_zero, Module.End.one_apply] at hb
            rw [hb, mul_zero, map_zero]
          | succ q =>
            rw [pow_succ, Module.End.mul_apply]
            have hstep : Δ (a * b) = Δ a * Mmap b + a * Δ b := by
              change Mmap (a * b) - a * b = (Mmap a - a) * Mmap b + a * (Mmap b - b)
              rw [map_mul, sub_mul, mul_sub]
              abel
            rw [hstep, map_add]
            have h1 : (Δ ^ n) (Δ a * Mmap b) = 0 :=
              ihn p (q + 1) (by omega) (Δ a) (Mmap b)
                (by rw [← Module.End.mul_apply, ← pow_succ]; exact ha)
                (by rw [hcomm, hb, map_zero])
            have h2 : (Δ ^ n) (a * Δ b) = 0 :=
              ihn (p + 1) q (by omega) a (Δ b) ha
                (by rw [← Module.End.mul_apply, ← pow_succ]; exact hb)
            rw [h1, h2, add_zero]
    have hpow_ι : ∀ (k : ℕ) (x : P.W),
        (Δ ^ k) (ExteriorAlgebra.ι K x) = ExteriorAlgebra.ι K (((gW - 1) ^ k) x) := fun k ↦ by
      induction k with
      | zero => intro _; simp
      | succ k ihk =>
        intro x
        rw [pow_succ', Module.End.mul_apply, ihk, pow_succ', Module.End.mul_apply]
        change ExteriorAlgebra.map gW (ExteriorAlgebra.ι K _) - ExteriorAlgebra.ι K _ = _
        rw [ExteriorAlgebra.map_apply_ι, LinearMap.sub_apply, Module.End.one_apply, map_sub]
    have hιMulti : ∀ (r : ℕ) (v : Fin r → P.W),
        (Δ ^ (r * m + 1)) (ExteriorAlgebra.ιMulti K r v) = 0 := fun r ↦ by
      induction r with
      | zero =>
        intro v
        simp [ExteriorAlgebra.ιMulti_apply, Δ, Mmap]
      | succ r ihr =>
        intro v
        rw [ExteriorAlgebra.ιMulti_succ_apply]
        exact hleib ((r + 1) * m + 1) m (r * m + 1) (by ring) _ _
          (by rw [hpow_ι, hm, LinearMap.zero_apply, map_zero])
          (ihr (v ∘ Fin.succ))
    refine ⟨finrank K P.W * m + 1, ?_⟩
    let b := Module.finBasis K P.W
    apply b.ExteriorAlgebra.ext
    intro S
    have hle : S.card ≤ finrank K P.W := by
      have := Finset.card_le_univ S
      rwa [Fintype.card_fin] at this
    rw [ExteriorAlgebra.basis_apply_ofCard b (n := S.card) rfl, LinearMap.zero_apply]
    have hpow_eq : finrank K P.W * m + 1 =
        (finrank K P.W * m - S.card * m) + (S.card * m + 1) := by
      have := Nat.mul_le_mul_right m hle
      omega
    rw [hpow_eq, pow_add, Module.End.mul_apply, hιMulti S.card _, map_zero]

private lemma prod_end_algEquiv_cases
    {A₁ B₁ A₂ B₂ : Type*} [AddCommGroup A₁] [Module K A₁] [FiniteDimensional K A₁] [Nontrivial A₁]
    [AddCommGroup B₁] [Module K B₁] [FiniteDimensional K B₁] [Nontrivial B₁]
    [AddCommGroup A₂] [Module K A₂] [FiniteDimensional K A₂] [Nontrivial A₂]
    [AddCommGroup B₂] [Module K B₂] [FiniteDimensional K B₂] [Nontrivial B₂]
    (Ψ : (Module.End K A₁ × Module.End K B₁) ≃ₐ[K] (Module.End K A₂ × Module.End K B₂)) :
    (∃ (eA : A₁ ≃ₗ[K] A₂) (eB : B₁ ≃ₗ[K] B₂),
      ∀ (f : Module.End K A₁) (g : Module.End K B₁),
        (∀ a, eA (f a) = (Ψ (f, g)).1 (eA a)) ∧
        (∀ b, eB (g b) = (Ψ (f, g)).2 (eB b))) ∨
    (∃ (eA : A₁ ≃ₗ[K] B₂) (eB : B₁ ≃ₗ[K] A₂),
      ∀ (f : Module.End K A₁) (g : Module.End K B₁),
        (∀ a, eA (f a) = (Ψ (f, g)).2 (eA a)) ∧
        (∀ b, eB (g b) = (Ψ (f, g)).1 (eB b))) := by
  have h10_cent : Ψ (1, 0) ∈ Subalgebra.center K (Module.End K A₂ × Module.End K B₂) := by
    rw [Subalgebra.mem_center_iff]
    intro y
    obtain ⟨x, rfl⟩ := Ψ.surjective y
    rw [← map_mul, ← map_mul]
    congr 1
    ext <;> simp
  have h1_cent : (Ψ (1, 0)).1 ∈ Subalgebra.center K (Module.End K A₂) := by
    rw [Subalgebra.mem_center_iff]
    intro r
    have h := (Subalgebra.mem_center_iff.mp h10_cent) (r, 0)
    exact congrArg Prod.fst h
  have h2_cent : (Ψ (1, 0)).2 ∈ Subalgebra.center K (Module.End K B₂) := by
    rw [Subalgebra.mem_center_iff]
    intro r
    have h := (Subalgebra.mem_center_iff.mp h10_cent) (0, r)
    exact congrArg Prod.snd h
  rw [Algebra.IsCentral.center_eq_bot] at h1_cent h2_cent
  obtain ⟨c₁, hc₁⟩ := Algebra.mem_bot.mp h1_cent
  obtain ⟨c₂, hc₂⟩ := Algebra.mem_bot.mp h2_cent
  have hidem : Ψ (1, 0) * Ψ (1, 0) = Ψ (1, 0) := by
    rw [← map_mul]; congr 1
  have hc₁_sq : c₁ * c₁ = c₁ := by
    have h := congrArg Prod.fst hidem
    rw [Prod.fst_mul, ← hc₁, ← map_mul] at h
    obtain ⟨a, ha⟩ := exists_ne (0 : A₂)
    have h' := LinearMap.congr_fun h a
    simp only [Module.algebraMap_end_apply] at h'
    exact smul_left_injective K ha h'
  have hc₂_sq : c₂ * c₂ = c₂ := by
    have h := congrArg Prod.snd hidem
    rw [Prod.snd_mul, ← hc₂, ← map_mul] at h
    obtain ⟨b, hb⟩ := exists_ne (0 : B₂)
    have h' := LinearMap.congr_fun h b
    simp only [Module.algebraMap_end_apply] at h'
    exact smul_left_injective K hb h'
  have hc₁_01 : c₁ = 0 ∨ c₁ = 1 := by
    have : c₁ * (c₁ - 1) = 0 := by linear_combination hc₁_sq
    rcases mul_eq_zero.mp this with h | h
    · exact Or.inl h
    · exact Or.inr (sub_eq_zero.mp h)
  have hc₂_01 : c₂ = 0 ∨ c₂ = 1 := by
    have : c₂ * (c₂ - 1) = 0 := by linear_combination hc₂_sq
    rcases mul_eq_zero.mp this with h | h
    · exact Or.inl h
    · exact Or.inr (sub_eq_zero.mp h)
  rcases hc₁_01 with rfl | rfl <;> rcases hc₂_01 with rfl | rfl
  · exfalso
    have h0 : Ψ (1, 0) = Ψ (0, 0) := by
      rw [show ((0 : Module.End K A₁), (0 : Module.End K B₁)) = 0 from rfl, map_zero]
      exact Prod.ext (by rw [← hc₁, map_zero]; rfl) (by rw [← hc₂, map_zero]; rfl)
    have h10 : (1 : Module.End K A₁) = 0 := congrArg Prod.fst (Ψ.injective h0)
    obtain ⟨a, ha⟩ := exists_ne (0 : A₁)
    exact ha (by simpa using LinearMap.congr_fun h10 a)
  · right
    have hΨ10 : Ψ (1, 0) = (0, 1) :=
      Prod.ext (by rw [← hc₁, map_zero]) (by rw [← hc₂, map_one])
    have hΨ01 : Ψ (0, 1) = (1, 0) := by
      have hsum : (1, 0) + (0, 1) = (1 : Module.End K A₁ × Module.End K B₁) := by
        apply Prod.ext <;> simp
      have h := congrArg Ψ hsum
      rw [map_add, map_one, hΨ10] at h
      apply Prod.ext
      · have h1 := congrArg Prod.fst h; simpa using h1
      · have h2 := congrArg Prod.snd h; simpa using h2
    have hΨ_fg : ∀ f g, Ψ (f, g) = ((Ψ (0, g)).1, (Ψ (f, 0)).2) := fun f g ↦ by
      have hf0 : Ψ (f, 0) = (0, (Ψ (f, 0)).2) := by
        have h := congrArg Ψ (show (f, (0 : Module.End K B₁)) * (1, 0) = (f, 0) by
          apply Prod.ext <;> simp)
        rw [map_mul, hΨ10] at h
        apply Prod.ext
        · have h1 := congrArg Prod.fst h; simpa using h1.symm
        · rfl
      have h0g : Ψ (0, g) = ((Ψ (0, g)).1, 0) := by
        have h := congrArg Ψ (show ((0 : Module.End K A₁), g) * (0, 1) = (0, g) by
          apply Prod.ext <;> simp)
        rw [map_mul, hΨ01] at h
        apply Prod.ext
        · rfl
        · have h2 := congrArg Prod.snd h; simpa using h2.symm
      have hsplit : (f, g) = (f, 0) + (0, g) := by apply Prod.ext <;> simp
      rw [hsplit, map_add, hf0, h0g]
      apply Prod.ext <;> simp
    have hsymm01 : Ψ.symm (0, 1) = (1, 0) := Ψ.symm_apply_eq.mpr hΨ10.symm
    have hsymm10 : Ψ.symm (1, 0) = (0, 1) := Ψ.symm_apply_eq.mpr hΨ01.symm
    let φA : Module.End K A₁ ≃ₐ[K] Module.End K B₂ :=
      { toFun := fun f ↦ (Ψ (f, 0)).2
        invFun := fun g ↦ (Ψ.symm (0, g)).1
        left_inv := fun f ↦ by
          have h1 : Ψ (f, 0) = (0, (Ψ (f, 0)).2) := by
            have h := hΨ_fg f 0
            rw [show ((0 : Module.End K A₁), (0 : Module.End K B₁)) = 0 from rfl, map_zero] at h
            exact h
          have h2 := congrArg (fun p ↦ (Ψ.symm p).1) h1
          simpa using h2.symm
        right_inv := fun g ↦ by
          have h1 : Ψ.symm (0, g) = ((Ψ.symm (0, g)).1, 0) := by
            have h := congrArg Ψ.symm (show ((0 : Module.End K A₂), g) * (0, 1) = (0, g) by
              apply Prod.ext <;> simp)
            rw [map_mul, hsymm01] at h
            apply Prod.ext
            · rfl
            · have h2 := congrArg Prod.snd h; simpa using h2.symm
          have h2 := congrArg (fun p ↦ (Ψ p).2) h1
          simpa using h2.symm
        map_mul' := fun f₁ f₂ ↦ by
          have h := congrArg Prod.snd (map_mul Ψ (f₁, (0 : Module.End K B₁)) (f₂, 0))
          simpa using h
        map_add' := fun f₁ f₂ ↦ by
          have h := congrArg Prod.snd (map_add Ψ (f₁, (0 : Module.End K B₁)) (f₂, 0))
          simpa using h
        commutes' := fun r ↦ by
          have h1 : Ψ (algebraMap K (Module.End K A₁) r, 0) =
              algebraMap K (Module.End K A₂ × Module.End K B₂) r * Ψ (1, 0) := by
            rw [← AlgHomClass.commutes Ψ r, ← map_mul]
            congr 1; apply Prod.ext <;> simp
          have h2 := congrArg Prod.snd h1
          simpa [hΨ10] using h2 }
    let φB : Module.End K B₁ ≃ₐ[K] Module.End K A₂ :=
      { toFun := fun g ↦ (Ψ (0, g)).1
        invFun := fun f ↦ (Ψ.symm (f, 0)).2
        left_inv := fun g ↦ by
          have h1 : Ψ (0, g) = ((Ψ (0, g)).1, 0) := by
            have h := hΨ_fg 0 g
            rw [show ((0 : Module.End K A₁), (0 : Module.End K B₁)) = 0 from rfl, map_zero] at h
            exact h
          have h2 := congrArg (fun p ↦ (Ψ.symm p).2) h1
          simpa using h2.symm
        right_inv := fun f ↦ by
          have h1 : Ψ.symm (f, 0) = (0, (Ψ.symm (f, 0)).2) := by
            have h := congrArg Ψ.symm (show (f, (0 : Module.End K B₂)) * (1, 0) = (f, 0) by
              apply Prod.ext <;> simp)
            rw [map_mul, hsymm10] at h
            apply Prod.ext
            · have h2 := congrArg Prod.fst h; simpa using h2.symm
            · rfl
          have h2 := congrArg (fun p ↦ (Ψ p).1) h1
          simpa using h2.symm
        map_mul' := fun g₁ g₂ ↦ by
          have h := congrArg Prod.fst (map_mul Ψ ((0 : Module.End K A₁), g₁) (0, g₂))
          simpa using h
        map_add' := fun g₁ g₂ ↦ by
          have h := congrArg Prod.fst (map_add Ψ ((0 : Module.End K A₁), g₁) (0, g₂))
          simpa using h
        commutes' := fun r ↦ by
          have h1 : Ψ (0, algebraMap K (Module.End K B₁) r) =
              algebraMap K (Module.End K A₂ × Module.End K B₂) r * Ψ (0, 1) := by
            rw [← AlgHomClass.commutes Ψ r, ← map_mul]
            congr 1; apply Prod.ext <;> simp
          have h2 := congrArg Prod.fst h1
          simpa [hΨ01] using h2 }
    obtain ⟨eA, heA⟩ := φA.eq_linearEquivConjAlgEquiv
    obtain ⟨eB, heB⟩ := φB.eq_linearEquivConjAlgEquiv
    refine ⟨eA, eB, fun f g ↦ ⟨fun a ↦ ?_, fun b ↦ ?_⟩⟩
    · have h1 := congrArg (fun T : Module.End K B₂ ↦ T (eA a)) (AlgEquiv.ext_iff.mp heA f)
      simp only [φA, AlgEquiv.coe_mk, Equiv.coe_fn_mk, LinearEquiv.conjAlgEquiv_apply,
        LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply] at h1
      rw [hΨ_fg f g]
      exact h1.symm
    · have h1 := congrArg (fun T : Module.End K A₂ ↦ T (eB b)) (AlgEquiv.ext_iff.mp heB g)
      simp only [φB, AlgEquiv.coe_mk, Equiv.coe_fn_mk, LinearEquiv.conjAlgEquiv_apply,
        LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply] at h1
      rw [hΨ_fg f g]
      exact h1.symm
  · left
    have hΨ10 : Ψ (1, 0) = (1, 0) :=
      Prod.ext (by rw [← hc₁, map_one]) (by rw [← hc₂, map_zero])
    have hΨ01 : Ψ (0, 1) = (0, 1) := by
      have hsum : (1, 0) + (0, 1) = (1 : Module.End K A₁ × Module.End K B₁) := by
        apply Prod.ext <;> simp
      have h := congrArg Ψ hsum
      rw [map_add, map_one, hΨ10] at h
      apply Prod.ext
      · have h1 := congrArg Prod.fst h; simpa using h1
      · have h2 := congrArg Prod.snd h; simpa using h2
    have hΨ_fg : ∀ f g, Ψ (f, g) = ((Ψ (f, 0)).1, (Ψ (0, g)).2) := fun f g ↦ by
      have hf0 : Ψ (f, 0) = ((Ψ (f, 0)).1, 0) := by
        have h := congrArg Ψ (show (f, (0 : Module.End K B₁)) * (1, 0) = (f, 0) by
          apply Prod.ext <;> simp)
        rw [map_mul, hΨ10] at h
        apply Prod.ext
        · rfl
        · have h2 := congrArg Prod.snd h; simpa using h2.symm
      have h0g : Ψ (0, g) = (0, (Ψ (0, g)).2) := by
        have h := congrArg Ψ (show ((0 : Module.End K A₁), g) * (0, 1) = (0, g) by
          apply Prod.ext <;> simp)
        rw [map_mul, hΨ01] at h
        apply Prod.ext
        · have h1 := congrArg Prod.fst h; simpa using h1.symm
        · rfl
      have hsplit : (f, g) = (f, 0) + (0, g) := by apply Prod.ext <;> simp
      rw [hsplit, map_add, hf0, h0g]
      apply Prod.ext <;> simp
    have hsymm10 : Ψ.symm (1, 0) = (1, 0) := Ψ.symm_apply_eq.mpr hΨ10.symm
    have hsymm01 : Ψ.symm (0, 1) = (0, 1) := Ψ.symm_apply_eq.mpr hΨ01.symm
    let φA : Module.End K A₁ ≃ₐ[K] Module.End K A₂ :=
      { toFun := fun f ↦ (Ψ (f, 0)).1
        invFun := fun f ↦ (Ψ.symm (f, 0)).1
        left_inv := fun f ↦ by
          have h1 : Ψ (f, 0) = ((Ψ (f, 0)).1, 0) := by
            have h := hΨ_fg f 0
            rw [show ((0 : Module.End K A₁), (0 : Module.End K B₁)) = 0 from rfl, map_zero] at h
            exact h
          have h2 := congrArg (fun p ↦ (Ψ.symm p).1) h1
          simpa using h2.symm
        right_inv := fun f ↦ by
          have h1 : Ψ.symm (f, 0) = ((Ψ.symm (f, 0)).1, 0) := by
            have h := congrArg Ψ.symm (show (f, (0 : Module.End K B₂)) * (1, 0) = (f, 0) by
              apply Prod.ext <;> simp)
            rw [map_mul, hsymm10] at h
            apply Prod.ext
            · rfl
            · have h2 := congrArg Prod.snd h; simpa using h2.symm
          have h2 := congrArg (fun p ↦ (Ψ p).1) h1
          simpa using h2.symm
        map_mul' := fun f₁ f₂ ↦ by
          have h := congrArg Prod.fst (map_mul Ψ (f₁, (0 : Module.End K B₁)) (f₂, 0))
          simpa using h
        map_add' := fun f₁ f₂ ↦ by
          have h := congrArg Prod.fst (map_add Ψ (f₁, (0 : Module.End K B₁)) (f₂, 0))
          simpa using h
        commutes' := fun r ↦ by
          have h1 : Ψ (algebraMap K (Module.End K A₁) r, 0) =
              algebraMap K (Module.End K A₂ × Module.End K B₂) r * Ψ (1, 0) := by
            rw [← AlgHomClass.commutes Ψ r, ← map_mul]
            congr 1; apply Prod.ext <;> simp
          have h2 := congrArg Prod.fst h1
          simpa [hΨ10] using h2 }
    let φB : Module.End K B₁ ≃ₐ[K] Module.End K B₂ :=
      { toFun := fun g ↦ (Ψ (0, g)).2
        invFun := fun g ↦ (Ψ.symm (0, g)).2
        left_inv := fun g ↦ by
          have h1 : Ψ (0, g) = (0, (Ψ (0, g)).2) := by
            have h := hΨ_fg 0 g
            rw [show ((0 : Module.End K A₁), (0 : Module.End K B₁)) = 0 from rfl, map_zero] at h
            exact h
          have h2 := congrArg (fun p ↦ (Ψ.symm p).2) h1
          simpa using h2.symm
        right_inv := fun g ↦ by
          have h1 : Ψ.symm (0, g) = (0, (Ψ.symm (0, g)).2) := by
            have h := congrArg Ψ.symm (show ((0 : Module.End K A₂), g) * (0, 1) = (0, g) by
              apply Prod.ext <;> simp)
            rw [map_mul, hsymm01] at h
            apply Prod.ext
            · have h2 := congrArg Prod.fst h; simpa using h2.symm
            · rfl
          have h2 := congrArg (fun p ↦ (Ψ p).2) h1
          simpa using h2.symm
        map_mul' := fun g₁ g₂ ↦ by
          have h := congrArg Prod.snd (map_mul Ψ ((0 : Module.End K A₁), g₁) (0, g₂))
          simpa using h
        map_add' := fun g₁ g₂ ↦ by
          have h := congrArg Prod.snd (map_add Ψ ((0 : Module.End K A₁), g₁) (0, g₂))
          simpa using h
        commutes' := fun r ↦ by
          have h1 : Ψ (0, algebraMap K (Module.End K B₁) r) =
              algebraMap K (Module.End K A₂ × Module.End K B₂) r * Ψ (0, 1) := by
            rw [← AlgHomClass.commutes Ψ r, ← map_mul]
            congr 1; apply Prod.ext <;> simp
          have h2 := congrArg Prod.snd h1
          simpa [hΨ01] using h2 }
    obtain ⟨eA, heA⟩ := φA.eq_linearEquivConjAlgEquiv
    obtain ⟨eB, heB⟩ := φB.eq_linearEquivConjAlgEquiv
    refine ⟨eA, eB, fun f g ↦ ⟨fun a ↦ ?_, fun b ↦ ?_⟩⟩
    · have h1 := congrArg (fun T : Module.End K A₂ ↦ T (eA a)) (AlgEquiv.ext_iff.mp heA f)
      simp only [φA, AlgEquiv.coe_mk, Equiv.coe_fn_mk, LinearEquiv.conjAlgEquiv_apply,
        LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply] at h1
      rw [hΨ_fg f g]
      exact h1.symm
    · have h1 := congrArg (fun T : Module.End K B₂ ↦ T (eB b)) (AlgEquiv.ext_iff.mp heB g)
      simp only [φB, AlgEquiv.coe_mk, Equiv.coe_fn_mk, LinearEquiv.conjAlgEquiv_apply,
        LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply] at h1
      rw [hΨ_fg f g]
      exact h1.symm
  · exfalso
    have h1 : Ψ (1, 0) = Ψ (1, 1) := by
      rw [show ((1 : Module.End K A₁), (1 : Module.End K B₁)) = 1 from rfl, map_one]
      exact Prod.ext (by rw [← hc₁, map_one]; rfl) (by rw [← hc₂, map_one]; rfl)
    have h01 : (0 : Module.End K B₁) = 1 := congrArg Prod.snd (Ψ.injective h1)
    obtain ⟨b, hb⟩ := exists_ne (0 : B₁)
    exact hb (by simpa using (LinearMap.congr_fun h01 b).symm)

/-- **Polarization Independence of Half-Spin Representations**:
over ANY field `K` with `[Invertible (2 : K)]`, for any finite-dimensional `(V, Q)` with
`2 ≤ finrank K V`, any two polarizations `P₁, P₂ : TauCeti.SpinPolarizationData Q` with
`P₁.line = ⊥` and `P₂.line = ⊥` yield the same unordered pair of half-spin representations of
`CliffordAlgebra.even Q` (hence of `CliffordAlgebra.spinGroup Q`). -/
theorem spinHalfSpin_equiv_of_polarizations [Invertible (2 : K)] [FiniteDimensional K V]
    {Q : QuadraticForm K V} (hV2 : 2 ≤ finrank K V)
    (P₁ P₂ : SpinPolarizationData Q) (hline₁ : P₁.line = ⊥) (hline₂ : P₂.line = ⊥) :
    (∃ (eP : spinPlus Q P₁ ≃ₗ[K] spinPlus Q P₂) (eM : spinMinus Q P₁ ≃ₗ[K] spinMinus Q P₂),
      ∀ x : CliffordAlgebra.even Q,
        (∀ s, eP (spinPlusAction Q P₁ hline₁ x s) = spinPlusAction Q P₂ hline₂ x (eP s)) ∧
        (∀ s, eM (spinMinusAction Q P₁ hline₁ x s) = spinMinusAction Q P₂ hline₂ x (eM s))) ∨
    (∃ (eP : spinPlus Q P₁ ≃ₗ[K] spinMinus Q P₂) (eM : spinMinus Q P₁ ≃ₗ[K] spinPlus Q P₂),
      ∀ x : CliffordAlgebra.even Q,
        (∀ s, eP (spinPlusAction Q P₁ hline₁ x s) = spinMinusAction Q P₂ hline₂ x (eP s)) ∧
        (∀ s, eM (spinMinusAction Q P₁ hline₁ x s) = spinPlusAction Q P₂ hline₂ x (eM s))) := by
  have hW₁ : P₁.W ≠ ⊥ := by
    intro hbot
    have hdim := P₁.finrank_eq_two_mul_finrank_W_add_finrank_line
    rw [hbot, hline₁, finrank_bot] at hdim
    omega
  have hW₂ : P₂.W ≠ ⊥ := by
    intro hbot
    have hdim := P₂.finrank_eq_two_mul_finrank_W_add_finrank_line
    rw [hbot, hline₂, finrank_bot] at hdim
    omega
  have : Nontrivial (spinPlus Q P₁) := nontrivial_spinPlus P₁
  have : Nontrivial (spinMinus Q P₁) := nontrivial_spinMinus P₁ hW₁
  have : Nontrivial (spinPlus Q P₂) := nontrivial_spinPlus P₂
  have : Nontrivial (spinMinus Q P₂) := nontrivial_spinMinus P₂ hW₂
  let Ψ := (P₁.evenCliffordEquivProdEnd hline₁).symm.trans (P₂.evenCliffordEquivProdEnd hline₂)
  rcases prod_end_algEquiv_cases Ψ with ⟨eP, eM, h⟩ | ⟨eP, eM, h⟩
  · left
    refine ⟨eP, eM, fun x ↦ ?_⟩
    have hx := h (spinPlusAction Q P₁ hline₁ x) (spinMinusAction Q P₁ hline₁ x)
    have hΨx : Ψ (spinPlusAction Q P₁ hline₁ x, spinMinusAction Q P₁ hline₁ x) =
        (spinPlusAction Q P₂ hline₂ x, spinMinusAction Q P₂ hline₂ x) := by
      simp only [Ψ, AlgEquiv.trans_apply, ← evenSpinActionProd_apply,
        ← P₁.evenCliffordEquivProdEnd_apply hline₁, AlgEquiv.symm_apply_apply,
        P₂.evenCliffordEquivProdEnd_apply hline₂]
    rw [hΨx] at hx
    exact hx
  · right
    refine ⟨eP, eM, fun x ↦ ?_⟩
    have hx := h (spinPlusAction Q P₁ hline₁ x) (spinMinusAction Q P₁ hline₁ x)
    have hΨx : Ψ (spinPlusAction Q P₁ hline₁ x, spinMinusAction Q P₁ hline₁ x) =
        (spinPlusAction Q P₂ hline₂ x, spinMinusAction Q P₂ hline₂ x) := by
      simp only [Ψ, AlgEquiv.trans_apply, ← evenSpinActionProd_apply,
        ← P₁.evenCliffordEquivProdEnd_apply hline₁, AlgEquiv.symm_apply_apply,
        P₂.evenCliffordEquivProdEnd_apply hline₂]
    rw [hΨx] at hx
    exact hx

private lemma spinRep_scalar_eq_one_of_isUnipotent [Invertible (2 : K)] [FiniteDimensional K V]
    {Q : QuadraticForm K V} (hV2 : 2 ≤ finrank K V)
    (P P₀ : SpinPolarizationData Q) (hline : P.line = ⊥) (hline₀ : P₀.line = ⊥)
    (u : spinGroup Q) (hW₀ : P₀.W.map (spinVectorAction Q u).toLinearMap ≤ P₀.W) (c : K)
    (hT₀ : (TauCeti.spinRep Q P₀ u : Module.End K (ExteriorAlgebra K P₀.W)) =
      c • (ExteriorAlgebra.map
        ((spinVectorAction Q u).toLinearMap.restrict fun x hx ↦ hW₀ ⟨x, hx, rfl⟩)).toLinearMap)
    (hgW₀_unip : IsUnipotent
      ((spinVectorAction Q u).toLinearMap.restrict fun x hx ↦ hW₀ ⟨x, hx, rfl⟩))
    (hPunip : IsUnipotent (TauCeti.spinRep Q P u : Module.End K (ExteriorAlgebra K P.W))) :
    c = 1 := by
  set gW₀ : Module.End K P₀.W :=
    (spinVectorAction Q u).toLinearMap.restrict fun x hx ↦ hW₀ ⟨x, hx, rfl⟩
  obtain ⟨m, hm⟩ := hPunip
  have hplus_unip : ((spinPlusAction Q P hline (spinGroupToEven Q u) - 1) ^ m) = 0 := by
    apply LinearMap.ext; intro s
    apply Subtype.ext
    have hpow : ∀ (t : ℕ) (a : spinPlus Q P),
        (((spinPlusAction Q P hline (spinGroupToEven Q u) - 1) ^ t) a : ExteriorAlgebra K P.W) =
          ((((TauCeti.spinRep Q P u : Module.End K (ExteriorAlgebra K P.W)) - 1) ^ t) a) :=
      fun t ↦ by
        induction t with
        | zero => intro _; rfl
        | succ t iht =>
          intro a
          rw [pow_succ', Module.End.mul_apply, pow_succ', Module.End.mul_apply, ← iht]
          simp only [LinearMap.sub_apply, Module.End.one_apply, Submodule.coe_sub,
            coe_spinPlusAction_apply, coe_spinGroupToEven_apply, TauCeti.spinRep_apply]
    rw [hpow, hm]; rfl
  rcases spinHalfSpin_equiv_of_polarizations hV2 P P₀ hline hline₀ with
    ⟨eP, eM, hPM⟩ | ⟨eP, eM, hPM⟩
  · have h0 : ((spinPlusAction Q P₀ hline₀ (spinGroupToEven Q u) - 1) ^ m) = 0 := by
      apply LinearMap.ext; intro s
      apply eP.symm.injective
      have hconj : ∀ (t : ℕ) (a : spinPlus Q P),
          eP (((spinPlusAction Q P hline (spinGroupToEven Q u) - 1) ^ t) a) =
            ((spinPlusAction Q P₀ hline₀ (spinGroupToEven Q u) - 1) ^ t) (eP a) := fun t ↦ by
        induction t with
        | zero => intro _; rfl
        | succ t iht =>
          intro a
          rw [pow_succ', Module.End.mul_apply, pow_succ', Module.End.mul_apply, ← iht]
          change eP (spinPlusAction Q P hline (spinGroupToEven Q u) _ - _) = _
          rw [map_sub, (hPM (spinGroupToEven Q u)).1]
          rfl
      have h := congrArg eP.symm (hconj m (eP.symm s))
      rw [LinearEquiv.symm_apply_apply, LinearEquiv.apply_symm_apply, hplus_unip] at h
      simpa using h.symm
    have h1_mem : (1 : ExteriorAlgebra K P₀.W) ∈ spinPlus Q P₀ := by
      rw [mem_spinPlus]; exact SetLike.one_mem_graded _
    have hpow1 : ∀ t, (((spinPlusAction Q P₀ hline₀ (spinGroupToEven Q u) - 1) ^ t)
        ⟨1, h1_mem⟩ : ExteriorAlgebra K P₀.W) = ((c - 1) ^ t) • (1 : ExteriorAlgebra K P₀.W) :=
      fun t ↦ by
        induction t with
        | zero => simp
        | succ t iht =>
          rw [pow_succ', Module.End.mul_apply]
          have hsub : ((spinPlusAction Q P₀ hline₀ (spinGroupToEven Q u) - 1)
              (((spinPlusAction Q P₀ hline₀ (spinGroupToEven Q u) - 1) ^ t) ⟨1, h1_mem⟩) :
              ExteriorAlgebra K P₀.W) =
              (TauCeti.spinRep Q P₀ u - 1)
                ((((spinPlusAction Q P₀ hline₀ (spinGroupToEven Q u) - 1) ^ t) ⟨1, h1_mem⟩) :
                  ExteriorAlgebra K P₀.W) := by
            simp only [LinearMap.sub_apply, Module.End.one_apply, Submodule.coe_sub,
              coe_spinPlusAction_apply, coe_spinGroupToEven_apply, TauCeti.spinRep_apply]
          rw [hsub, iht, map_smul, LinearMap.sub_apply, Module.End.one_apply, hT₀,
            LinearMap.smul_apply, AlgHom.toLinearMap_apply, map_one]
          have hsub1 : c • (1 : ExteriorAlgebra K P₀.W) - 1 = (c - 1) • 1 := by
            rw [sub_smul, one_smul]
          rw [hsub1, smul_smul, pow_succ]
    have hcm : ((c - 1) ^ m) • (1 : ExteriorAlgebra K P₀.W) = 0 := by
      rw [← hpow1 m, h0]; rfl
    exact sub_eq_zero.mp
      (eq_zero_of_pow_eq_zero ((smul_eq_zero.mp hcm).resolve_right one_ne_zero))
  · have h0 : ((spinMinusAction Q P₀ hline₀ (spinGroupToEven Q u) - 1) ^ m) = 0 := by
      apply LinearMap.ext; intro s
      apply eP.symm.injective
      have hconj : ∀ (t : ℕ) (a : spinPlus Q P),
          eP (((spinPlusAction Q P hline (spinGroupToEven Q u) - 1) ^ t) a) =
            ((spinMinusAction Q P₀ hline₀ (spinGroupToEven Q u) - 1) ^ t) (eP a) := fun t ↦ by
        induction t with
        | zero => intro _; rfl
        | succ t iht =>
          intro a
          rw [pow_succ', Module.End.mul_apply, pow_succ', Module.End.mul_apply, ← iht]
          change eP (spinPlusAction Q P hline (spinGroupToEven Q u) _ - _) = _
          rw [map_sub, (hPM (spinGroupToEven Q u)).1]
          rfl
      have h := congrArg eP.symm (hconj m (eP.symm s))
      rw [LinearEquiv.symm_apply_apply, LinearEquiv.apply_symm_apply, hplus_unip] at h
      simpa using h.symm
    have hW₀_ne : P₀.W ≠ ⊥ := by
      intro hbot
      have hdim := P₀.finrank_eq_two_mul_finrank_W_add_finrank_line
      rw [hbot, hline₀, finrank_bot] at hdim
      omega
    have hex_fix : ∃ w : P₀.W, w ≠ 0 ∧ gW₀ w = w := by
      classical
      have : Nontrivial P₀.W := Submodule.nontrivial_iff_ne_bot.mpr hW₀_ne
      obtain ⟨r, hr⟩ := hgW₀_unip
      let r0 := Nat.find (⟨r, hr⟩ : ∃ t, (gW₀ - 1) ^ t = 0)
      have hr0 : (gW₀ - 1) ^ r0 = 0 := Nat.find_spec (⟨r, hr⟩ : ∃ t, (gW₀ - 1) ^ t = 0)
      have hr1 : 1 ≤ r0 := by
        by_contra h1
        have : r0 = 0 := by omega
        rw [this, pow_zero] at hr0
        obtain ⟨w, hw⟩ := exists_ne (0 : P₀.W)
        exact hw (by simpa using LinearMap.congr_fun hr0 w)
      have hrp : (gW₀ - 1) ^ (r0 - 1) ≠ 0 :=
        Nat.find_min (⟨r, hr⟩ : ∃ t, (gW₀ - 1) ^ t = 0) (by omega)
      obtain ⟨v, hv⟩ : ∃ v : P₀.W, ((gW₀ - 1) ^ (r0 - 1)) v ≠ 0 := by
        by_contra hall; push Not at hall; exact hrp (LinearMap.ext hall)
      refine ⟨((gW₀ - 1) ^ (r0 - 1)) v, hv, ?_⟩
      have hsub : (gW₀ - 1) (((gW₀ - 1) ^ (r0 - 1)) v) = 0 := by
        rw [← Module.End.mul_apply, ← pow_succ', Nat.sub_add_cancel hr1, hr0]; rfl
      exact sub_eq_zero.mp hsub
    obtain ⟨w, hw0, hgw⟩ := hex_fix
    have hι_mem : ExteriorAlgebra.ι K w ∈ spinMinus Q P₀ := by
      rw [mem_spinMinus]; exact CliffordAlgebra.ι_mem_evenOdd_one (0 : QuadraticForm K P₀.W) w
    have hι_ne : ExteriorAlgebra.ι K w ≠ 0 := fun h ↦
      hw0 (CliffordAlgebra.ι_injective (0 : QuadraticForm K P₀.W) (by simpa using h))
    have hpow_ι : ∀ t, (((spinMinusAction Q P₀ hline₀ (spinGroupToEven Q u) - 1) ^ t)
        ⟨ExteriorAlgebra.ι K w, hι_mem⟩ : ExteriorAlgebra K P₀.W) =
        ((c - 1) ^ t) • ExteriorAlgebra.ι K w := fun t ↦ by
      induction t with
      | zero => simp
      | succ t iht =>
        rw [pow_succ', Module.End.mul_apply]
        have hsub : ((spinMinusAction Q P₀ hline₀ (spinGroupToEven Q u) - 1)
            (((spinMinusAction Q P₀ hline₀ (spinGroupToEven Q u) - 1) ^ t)
              ⟨ExteriorAlgebra.ι K w, hι_mem⟩) : ExteriorAlgebra K P₀.W) =
            (TauCeti.spinRep Q P₀ u - 1)
              ((((spinMinusAction Q P₀ hline₀ (spinGroupToEven Q u) - 1) ^ t)
                ⟨ExteriorAlgebra.ι K w, hι_mem⟩) : ExteriorAlgebra K P₀.W) := by
          simp only [LinearMap.sub_apply, Module.End.one_apply, Submodule.coe_sub,
            coe_spinMinusAction_apply, coe_spinGroupToEven_apply, TauCeti.spinRep_apply]
        rw [hsub, iht, map_smul, LinearMap.sub_apply, Module.End.one_apply, hT₀,
          LinearMap.smul_apply, AlgHom.toLinearMap_apply, ExteriorAlgebra.map_apply_ι, hgw]
        have hsub1 : c • ExteriorAlgebra.ι K w - ExteriorAlgebra.ι K w =
            (c - 1) • ExteriorAlgebra.ι K w := by
          rw [sub_smul, one_smul]
        rw [hsub1, smul_smul, pow_succ]
    have hcm : ((c - 1) ^ m) • ExteriorAlgebra.ι K w = 0 := by
      rw [← hpow_ι m, h0]; rfl
    exact sub_eq_zero.mp
      (eq_zero_of_pow_eq_zero ((smul_eq_zero.mp hcm).resolve_right hι_ne))

/-- **Solve Proposition 2.2 (Full Lagrangian Model for Arbitrary Polarizations)**
(`results/half-spin-oddp-solve.md` §2 Propositions 2.1 & 2.2, `f21407e`):
over ANY field `K` with `[Invertible (2 : K)]`, for any finite-dimensional `(V, Q)` with
`2 ≤ finrank K V`, **ANY** polarization `P : TauCeti.SpinPolarizationData Q` with `P.line = ⊥`,
and **ANY** `u : CliffordAlgebra.spinGroup Q` whose vector action `g = spinVectorAction Q u` is
unipotent with all Jordan blocks even:
there exist `k : ℕ`, positive even `d : Fin k → ℕ` (`2 * ∑ i, d i = finrank K V`,
`blockCount g m = 2 * ∑ i, if m = d i then 1 else 0`), and a scalar `c : K` (`c = 1 ∨ c = -1`,
with `c = 1` whenever `IsUnipotent (TauCeti.spinRep Q P u)`) such that, letting
`f = LinearMap.piMap fun i ↦ jordanBlock K (d i)`, the half-spin pair
`(spinPlusAction Q P hline (spinGroupToEven Q u), spinMinusAction Q P hline (spinGroupToEven Q u))`
is conjugate (up to swapping the two half-spin summands) to `(c • extEven f, c • extOdd f)`. -/
theorem solve_prop22_spinGroup_halfSpin_model [Invertible (2 : K)] [FiniteDimensional K V]
    {Q : QuadraticForm K V} (hV2 : 2 ≤ finrank K V)
    (P : SpinPolarizationData Q) (hline : P.line = ⊥)
    (u : spinGroup Q) (hu_unip : IsUnipotent (spinVectorAction Q u).toLinearMap)
    (hu_even : ∀ m, Odd m → blockCount (spinVectorAction Q u).toLinearMap m = 0) :
    ∃ (k : ℕ) (d : Fin k → ℕ) (c : K),
      (∀ i, Even (d i) ∧ 0 < d i) ∧
      2 * (∑ i : Fin k, d i) = finrank K V ∧
      (∀ m, blockCount (spinVectorAction Q u).toLinearMap m =
        2 * ∑ i : Fin k, if m = d i then 1 else 0) ∧
      (c = 1 ∨ c = -1) ∧
      (IsUnipotent (TauCeti.spinRep Q P u : Module.End K (ExteriorAlgebra K P.W)) → c = 1) ∧
      let f : Module.End K (∀ i : Fin k, Fin (d i) → K) :=
        LinearMap.piMap fun i ↦ jordanBlock K (d i)
      ((∃ (eP : spinPlus Q P ≃ₗ[K] ExtEven K (∀ i : Fin k, Fin (d i) → K))
          (eM : spinMinus Q P ≃ₗ[K] ExtOdd K (∀ i : Fin k, Fin (d i) → K)),
          (∀ s, eP (spinPlusAction Q P hline (spinGroupToEven Q u) s) = c • extEven f (eP s)) ∧
          (∀ s, eM (spinMinusAction Q P hline (spinGroupToEven Q u) s) = c • extOdd f (eM s))) ∨
       (∃ (eP : spinPlus Q P ≃ₗ[K] ExtOdd K (∀ i : Fin k, Fin (d i) → K))
          (eM : spinMinus Q P ≃ₗ[K] ExtEven K (∀ i : Fin k, Fin (d i) → K)),
          (∀ s, eP (spinPlusAction Q P hline (spinGroupToEven Q u) s) = c • extOdd f (eP s)) ∧
          (∀ s, eM (spinMinusAction Q P hline (spinGroupToEven Q u) s) =
            c • extEven f (eM s)))) := by
  have hQ : Q.Nondegenerate := P.nondegenerate_of_line_eq_bot hline
  obtain ⟨P₀, hW₀, hW₀', k, d, hline₀, hd_ev, hfinV, hbc, eL, heL⟩ :=
    solve_prop21_lagrangian_normalForm Q hQ (spinVectorAction Q u)
      (spinVectorAction_map_app Q u) hu_unip hu_even
  obtain ⟨c, hT₀, _, hc_unip⟩ := spinRep_eq_smul_exteriorAlgebra_map P₀ hline₀ u hW₀ hW₀'
  set gW₀ : Module.End K P₀.W :=
    (spinVectorAction Q u).toLinearMap.restrict fun x hx ↦ hW₀ ⟨x, hx, rfl⟩
  set f : Module.End K (∀ i : Fin k, Fin (d i) → K) :=
    LinearMap.piMap fun i ↦ jordanBlock K (d i)
  have heL' : ∀ v : P₀.W, eL (gW₀ v) = f (eL v) := heL
  have hf_unip : IsUnipotent f :=
    isUnipotent_piMap (fun i ↦ jordanBlock K (d i)) (fun i ↦ isUnipotent_jordanBlock K (d i))
  have hgW₀_unip : IsUnipotent gW₀ := isUnipotent_of_conj eL heL' hf_unip
  obtain ⟨hc_pm, hc_iff⟩ := hc_unip hgW₀_unip
  let eP₀ : spinPlus Q P₀ ≃ₗ[K] ExtEven K (∀ i : Fin k, Fin (d i) → K) :=
    (LinearEquiv.ofEq _ _ (spinPlus_def P₀)).trans
      ((evenOddZeroEquivExtEven K P₀.W).trans (extEvenCongr eL))
  let eM₀ : spinMinus Q P₀ ≃ₗ[K] ExtOdd K (∀ i : Fin k, Fin (d i) → K) :=
    (LinearEquiv.ofEq _ _ (spinMinus_def P₀)).trans
      ((evenOddZeroEquivExtOdd K P₀.W).trans (extOddCongr eL))
  have heP₀ : ∀ s : spinPlus Q P₀,
      eP₀ (spinPlusAction Q P₀ hline₀ (spinGroupToEven Q u) s) = c • extEven f (eP₀ s) := by
    intro s
    have hact : (spinPlusAction Q P₀ hline₀ (spinGroupToEven Q u) s : ExteriorAlgebra K P₀.W) =
        c • ExteriorAlgebra.map gW₀ s := by
      rw [coe_spinPlusAction_apply, coe_spinGroupToEven_apply, ← TauCeti.spinRep_apply]
      exact LinearMap.congr_fun hT₀ s
    let s' : CliffordAlgebra.evenOdd (0 : QuadraticForm K P₀.W) 0 :=
      LinearEquiv.ofEq _ _ (spinPlus_def P₀) s
    have hs_eq : LinearEquiv.ofEq _ _ (spinPlus_def P₀)
        (spinPlusAction Q P₀ hline₀ (spinGroupToEven Q u) s) =
        c • ⟨ExteriorAlgebra.map gW₀ s', exteriorAlgebra_map_mem_evenOdd gW₀ s'.2⟩ :=
      Subtype.ext hact
    simp only [eP₀, LinearEquiv.trans_apply, hs_eq, map_smul, evenOddZeroEquivExtEven_map,
      extEvenCongr_map eL heL']
    rfl
  have heM₀ : ∀ s : spinMinus Q P₀,
      eM₀ (spinMinusAction Q P₀ hline₀ (spinGroupToEven Q u) s) = c • extOdd f (eM₀ s) := by
    intro s
    have hact : (spinMinusAction Q P₀ hline₀ (spinGroupToEven Q u) s : ExteriorAlgebra K P₀.W) =
        c • ExteriorAlgebra.map gW₀ s := by
      rw [coe_spinMinusAction_apply, coe_spinGroupToEven_apply, ← TauCeti.spinRep_apply]
      exact LinearMap.congr_fun hT₀ s
    let s' : CliffordAlgebra.evenOdd (0 : QuadraticForm K P₀.W) 1 :=
      LinearEquiv.ofEq _ _ (spinMinus_def P₀) s
    have hs_eq : LinearEquiv.ofEq _ _ (spinMinus_def P₀)
        (spinMinusAction Q P₀ hline₀ (spinGroupToEven Q u) s) =
        c • ⟨ExteriorAlgebra.map gW₀ s', exteriorAlgebra_map_mem_evenOdd gW₀ s'.2⟩ :=
      Subtype.ext hact
    simp only [eM₀, LinearEquiv.trans_apply, hs_eq, map_smul, evenOddZeroEquivExtOdd_map,
      extOddCongr_map eL heL']
    rfl
  have hunip_P_imp : IsUnipotent (TauCeti.spinRep Q P u : Module.End K (ExteriorAlgebra K P.W)) →
      c = 1 :=
    spinRep_scalar_eq_one_of_isUnipotent hV2 P P₀ hline hline₀ u hW₀ c hT₀ hgW₀_unip
  refine ⟨k, d, c, hd_ev, hfinV, hbc, hc_pm, hunip_P_imp, ?_⟩
  rcases spinHalfSpin_equiv_of_polarizations hV2 P P₀ hline hline₀ with
    ⟨eP, eM, hPM⟩ | ⟨eP, eM, hPM⟩
  · left
    refine ⟨eP.trans eP₀, eM.trans eM₀, fun s ↦ ?_, fun s ↦ ?_⟩
    · simp only [LinearEquiv.trans_apply, (hPM (spinGroupToEven Q u)).1 s, heP₀]; rfl
    · simp only [LinearEquiv.trans_apply, (hPM (spinGroupToEven Q u)).2 s, heM₀]; rfl
  · right
    refine ⟨eP.trans eM₀, eM.trans eP₀, fun s ↦ ?_, fun s ↦ ?_⟩
    · simp only [LinearEquiv.trans_apply, (hPM (spinGroupToEven Q u)).1 s, heM₀]; rfl
    · simp only [LinearEquiv.trans_apply, (hPM (spinGroupToEven Q u)).2 s, heP₀]; rfl

/-- **Siegel Transvection in `CliffordAlgebra.spinGroup Q`**:
over ANY field `K` with `[Invertible (2 : K)]`, for any hyperbolic pair `e, f : V`
(`Q e = 0`, `Q f = 0`, `polar Q e f = 1`) and orthogonal isotropic vector `y : V`
(`Q y = 0`, `polar Q e y = 0`, `polar Q f y = 0`), the unipotent Clifford element
`1 + ι Q e * ι Q y` belongs to `CliffordAlgebra.spinGroup Q` (as a product of two pairs of
anisotropic Clifford vectors). -/
theorem siegelTransvection_mem_spinGroup [Invertible (2 : K)] (Q : QuadraticForm K V)
    (e f y : V) (he : Q e = 0) (hf : Q f = 0) (hy : Q y = 0)
    (hef : QuadraticMap.polar Q e f = 1)
    (hey : QuadraticMap.polar Q e y = 0) (hfy : QuadraticMap.polar Q f y = 0) :
    1 + CliffordAlgebra.ι Q e * CliffordAlgebra.ι Q y ∈ spinGroup Q := by
  have hQ_ef : Q (e + f) = 1 := by
    rw [QuadraticMap.map_add Q, he, hf, hef]; ring
  have hQ_efy : Q (e + f + (⅟(2 : K)) • y) = 1 := by
    rw [QuadraticMap.map_add Q, hQ_ef, QuadraticMap.map_smul, hy, smul_zero,
      QuadraticMap.polar_add_left, QuadraticMap.polar_smul_right, QuadraticMap.polar_smul_right,
      hey, hfy]
    simp
  have hQ_sub : Q (e - f) = -1 := by
    rw [sub_eq_add_neg, QuadraticMap.map_add Q, he, QuadraticMap.map_neg, hf,
      QuadraticMap.polar_neg_right, hef]; ring
  have hQ_suby : Q (-e + f + (⅟(2 : K)) • y) = -1 := by
    have h1 : -e + f = -(e - f) := by abel
    rw [QuadraticMap.map_add Q, h1, QuadraticMap.map_neg, hQ_sub, QuadraticMap.map_smul, hy,
      smul_zero, QuadraticMap.polar_neg_left, QuadraticMap.polar_sub_left,
      QuadraticMap.polar_smul_right, QuadraticMap.polar_smul_right, hey, hfy]
    simp
  have hmem1 : CliffordAlgebra.ι Q (e + f) * CliffordAlgebra.ι Q (e + f + (⅟(2 : K)) • y) ∈
      spinGroup Q :=
    CliffordAlgebra.ι_mul_ι_mem_spinGroup_of_norm_mul_norm_eq_one _ _ (by rw [hQ_ef, hQ_efy]; ring)
  have hmem2 : CliffordAlgebra.ι Q (e - f) * CliffordAlgebra.ι Q (-e + f + (⅟(2 : K)) • y) ∈
      spinGroup Q :=
    CliffordAlgebra.ι_mul_ι_mem_spinGroup_of_norm_mul_norm_eq_one _ _
      (by rw [hQ_sub, hQ_suby]; ring)
  have hprod_mem := (spinGroup Q).mul_mem hmem1 hmem2
  have hiy_sq : CliffordAlgebra.ι Q y * CliffordAlgebra.ι Q y = 0 := by
    rw [CliffordAlgebra.ι_sq_scalar, hy, map_zero]
  have hye : CliffordAlgebra.ι Q y * CliffordAlgebra.ι Q e =
      -(CliffordAlgebra.ι Q e * CliffordAlgebra.ι Q y) := by
    have h := CliffordAlgebra.ι_mul_ι_add_swap (Q := Q) e y
    rw [hey, map_zero] at h
    exact eq_neg_of_add_eq_zero_right h
  have hyf : CliffordAlgebra.ι Q y * CliffordAlgebra.ι Q f =
      -(CliffordAlgebra.ι Q f * CliffordAlgebra.ι Q y) := by
    have h := CliffordAlgebra.ι_mul_ι_add_swap (Q := Q) f y
    rw [hfy, map_zero] at h
    exact eq_neg_of_add_eq_zero_right h
  have hfac1 : CliffordAlgebra.ι Q (e + f) * CliffordAlgebra.ι Q (e + f + (⅟(2 : K)) • y) =
      1 + (⅟(2 : K)) • (CliffordAlgebra.ι Q e + CliffordAlgebra.ι Q f) * CliffordAlgebra.ι Q y := by
    rw [map_add (CliffordAlgebra.ι Q) (e + f), map_smul, mul_add, CliffordAlgebra.ι_sq_scalar,
      hQ_ef, map_one, map_add (CliffordAlgebra.ι Q) e f, mul_smul_comm, smul_mul_assoc]
  have hfac2 : CliffordAlgebra.ι Q (e - f) * CliffordAlgebra.ι Q (-e + f + (⅟(2 : K)) • y) =
      1 + (⅟(2 : K)) • (CliffordAlgebra.ι Q e - CliffordAlgebra.ι Q f) * CliffordAlgebra.ι Q y := by
    have hneg : -e + f = -(e - f) := by abel
    rw [map_add (CliffordAlgebra.ι Q) (-e + f), hneg, map_neg, map_smul, mul_add, mul_neg,
      CliffordAlgebra.ι_sq_scalar, hQ_sub, map_neg, map_one, neg_neg,
      map_sub (CliffordAlgebra.ι Q) e f, mul_smul_comm, smul_mul_assoc]
  have hquad : ((⅟(2 : K)) • (CliffordAlgebra.ι Q e + CliffordAlgebra.ι Q f) *
      CliffordAlgebra.ι Q y) *
      ((⅟(2 : K)) • (CliffordAlgebra.ι Q e - CliffordAlgebra.ι Q f) *
        CliffordAlgebra.ι Q y) = 0 := by
    calc ((⅟(2 : K)) • (CliffordAlgebra.ι Q e + CliffordAlgebra.ι Q f) * CliffordAlgebra.ι Q y) *
          ((⅟(2 : K)) • (CliffordAlgebra.ι Q e - CliffordAlgebra.ι Q f) * CliffordAlgebra.ι Q y)
        = (⅟(2 : K) * ⅟(2 : K)) •
          ((CliffordAlgebra.ι Q e + CliffordAlgebra.ι Q f) *
            (CliffordAlgebra.ι Q y * (CliffordAlgebra.ι Q e - CliffordAlgebra.ι Q f)) *
            CliffordAlgebra.ι Q y) := by
          simp only [smul_mul_assoc, mul_smul_comm, smul_smul, mul_assoc]
      _ = (⅟(2 : K) * ⅟(2 : K)) •
          ((CliffordAlgebra.ι Q e + CliffordAlgebra.ι Q f) *
            (-((CliffordAlgebra.ι Q e - CliffordAlgebra.ι Q f) * CliffordAlgebra.ι Q y)) *
            CliffordAlgebra.ι Q y) := by
          congr 3
          rw [mul_sub, hye, hyf, sub_mul]
          abel
      _ = 0 := by
          rw [mul_neg, neg_mul, mul_assoc, mul_assoc, hiy_sq, mul_zero, mul_zero, neg_zero,
            smul_zero]
  have hprod_eq :
      (CliffordAlgebra.ι Q (e + f) * CliffordAlgebra.ι Q (e + f + (⅟(2 : K)) • y)) *
      (CliffordAlgebra.ι Q (e - f) * CliffordAlgebra.ι Q (-e + f + (⅟(2 : K)) • y)) =
      1 + CliffordAlgebra.ι Q e * CliffordAlgebra.ι Q y := by
    rw [hfac1, hfac2, add_mul, mul_add, mul_add, one_mul, mul_one, one_mul, hquad, add_zero,
      add_assoc]
    congr 1
    rw [← add_mul, ← smul_add]
    have hsum : (CliffordAlgebra.ι Q e - CliffordAlgebra.ι Q f) +
        (CliffordAlgebra.ι Q e + CliffordAlgebra.ι Q f) = (2 : K) • CliffordAlgebra.ι Q e := by
      rw [two_smul]; abel
    rw [hsum, smul_smul, invOf_mul_self, one_smul]
  rwa [hprod_eq] at hprod_mem

private noncomputable def siegelTransvectionElem [Invertible (2 : K)] (n : ℕ) (i j : Fin n)
    (hij : i ≠ j) : spinGroup (TauCeti.splitEvenForm K n) :=
  let Q := TauCeti.splitEvenForm K n
  let P := TauCeti.splitEvenPolarization K n
  let bW := TauCeti.splitEvenBasis K n
  let bW' := P.dualBasis bW
  ⟨1 + CliffordAlgebra.ι Q (bW i : SplitEvenSpace K n) *
      CliffordAlgebra.ι Q (bW' j : SplitEvenSpace K n),
    siegelTransvection_mem_spinGroup Q (bW i : SplitEvenSpace K n) (bW' i : SplitEvenSpace K n)
      (bW' j : SplitEvenSpace K n) (P.isotropic_W (bW i)) (P.isotropic_W' (bW' i))
      (P.isotropic_W' (bW' j))
      (by rw [P.dualBasis_apply, P.polar_dualVector]; simp)
      (by rw [P.dualBasis_apply, P.polar_dualVector]; simp [hij])
      (P.polar_W'_eq_zero (bW' i) (bW' j))⟩

private lemma siegelTransvectionElem_vec [Invertible (2 : K)] (n : ℕ) (i j : Fin n) (hij : i ≠ j)
    (v : SplitEvenSpace K n) :
    let Q := TauCeti.splitEvenForm K n
    let P := TauCeti.splitEvenPolarization K n
    let bW := TauCeti.splitEvenBasis K n
    let bW' := P.dualBasis bW
    spinVectorAction Q (siegelTransvectionElem (K := K) n i j hij) v =
      v + QuadraticMap.polar Q (bW' j : SplitEvenSpace K n) v • (bW i : SplitEvenSpace K n) -
        QuadraticMap.polar Q (bW i : SplitEvenSpace K n) v • (bW' j : SplitEvenSpace K n) := by
  dsimp only
  set Q := TauCeti.splitEvenForm K n
  set P := TauCeti.splitEvenPolarization K n
  let bW := TauCeti.splitEvenBasis K n
  let bW' := P.dualBasis bW
  have hQ_e : Q (bW i : SplitEvenSpace K n) = 0 := P.isotropic_W (bW i)
  have hQ_f : Q (bW' j : SplitEvenSpace K n) = 0 := P.isotropic_W' (bW' j)
  have hpol_ef : QuadraticMap.polar Q (bW i : SplitEvenSpace K n) (bW' j : SplitEvenSpace K n) =
      0 := by
    rw [P.dualBasis_apply, P.polar_dualVector]; simp [hij]
  apply CliffordAlgebra.ι_injective Q
  rw [CliffordAlgebra.ι_spinVectorAction_apply]
  have hstar : star (siegelTransvectionElem (K := K) n i j hij : CliffordAlgebra Q) =
      1 - CliffordAlgebra.ι Q (bW i : SplitEvenSpace K n) *
        CliffordAlgebra.ι Q (bW' j : SplitEvenSpace K n) := by
    change star (1 + CliffordAlgebra.ι Q (bW i : SplitEvenSpace K n) *
      CliffordAlgebra.ι Q (bW' j : SplitEvenSpace K n)) = _
    rw [star_add, star_one, star_mul, CliffordAlgebra.star_ι, CliffordAlgebra.star_ι, neg_mul_neg]
    have hanti : CliffordAlgebra.ι Q (bW' j : SplitEvenSpace K n) *
        CliffordAlgebra.ι Q (bW i : SplitEvenSpace K n) =
        -(CliffordAlgebra.ι Q (bW i : SplitEvenSpace K n) *
          CliffordAlgebra.ι Q (bW' j : SplitEvenSpace K n)) := by
      have h := CliffordAlgebra.ι_mul_ι_add_swap (Q := Q) (bW i : SplitEvenSpace K n)
        (bW' j : SplitEvenSpace K n)
      rw [hpol_ef, map_zero] at h
      exact eq_neg_of_add_eq_zero_right h
    rw [hanti]; abel
  rw [hstar]
  change (1 + CliffordAlgebra.ι Q (bW i : SplitEvenSpace K n) *
      CliffordAlgebra.ι Q (bW' j : SplitEvenSpace K n)) * CliffordAlgebra.ι Q v *
    (1 - CliffordAlgebra.ι Q (bW i : SplitEvenSpace K n) *
      CliffordAlgebra.ι Q (bW' j : SplitEvenSpace K n)) = _
  set xi := CliffordAlgebra.ι Q (bW i : SplitEvenSpace K n)
  set yj := CliffordAlgebra.ι Q (bW' j : SplitEvenSpace K n)
  set xv := CliffordAlgebra.ι Q v
  have hxi2 : xi * xi = 0 := by rw [CliffordAlgebra.ι_sq_scalar, hQ_e, map_zero]
  have hyj2 : yj * yj = 0 := by rw [CliffordAlgebra.ι_sq_scalar, hQ_f, map_zero]
  have hanti : yj * xi = -(xi * yj) := by
    have h := CliffordAlgebra.ι_mul_ι_add_swap (Q := Q) (bW i : SplitEvenSpace K n)
      (bW' j : SplitEvenSpace K n)
    rw [hpol_ef, map_zero] at h
    exact eq_neg_of_add_eq_zero_right h
  have hyv : yj * xv = algebraMap K _ (QuadraticMap.polar Q (bW' j : SplitEvenSpace K n) v) -
      xv * yj := eq_sub_of_add_eq (CliffordAlgebra.ι_mul_ι_add_swap (Q := Q) _ v)
  have hcomm : xi * yj * xv - xv * (xi * yj) =
      QuadraticMap.polar Q (bW' j : SplitEvenSpace K n) v • xi -
      QuadraticMap.polar Q (bW i : SplitEvenSpace K n) v • yj := by
    calc xi * yj * xv - xv * (xi * yj)
        = xi * (yj * xv) - xv * xi * yj := by noncomm_ring
      _ = xi * (algebraMap K _ (QuadraticMap.polar Q (bW' j : SplitEvenSpace K n) v) - xv * yj) -
            xv * xi * yj := by rw [hyv]
      _ = algebraMap K _ (QuadraticMap.polar Q (bW' j : SplitEvenSpace K n) v) * xi -
            (xi * xv + xv * xi) * yj := by
            rw [mul_sub, Algebra.commutes]; noncomm_ring
      _ = QuadraticMap.polar Q (bW' j : SplitEvenSpace K n) v • xi -
            QuadraticMap.polar Q (bW i : SplitEvenSpace K n) v • yj := by
            rw [CliffordAlgebra.ι_mul_ι_add_swap, Algebra.smul_def, Algebra.smul_def]
  have hquad : xi * yj * xv * (xi * yj) = 0 := by
    have hcomm_r : xi * algebraMap K _ (QuadraticMap.polar Q (bW' j : SplitEvenSpace K n) v) =
        algebraMap K _ (QuadraticMap.polar Q (bW' j : SplitEvenSpace K n) v) * xi :=
      (Algebra.commutes _ _).symm
    calc xi * yj * xv * (xi * yj)
        = xi * (yj * xv) * (xi * yj) := by noncomm_ring
      _ = xi * (algebraMap K _ (QuadraticMap.polar Q (bW' j : SplitEvenSpace K n) v) - xv * yj) *
            (xi * yj) := by rw [hyv]
      _ = algebraMap K _ (QuadraticMap.polar Q (bW' j : SplitEvenSpace K n) v) *
            ((xi * xi) * yj) - xi * xv * (yj * xi) * yj := by
            rw [mul_sub, sub_mul, hcomm_r]; noncomm_ring
      _ = - -(xi * xv * xi * (yj * yj)) := by
            rw [hxi2, zero_mul, mul_zero, zero_sub, hanti]; noncomm_ring
      _ = 0 := by
            rw [hyj2, mul_zero, neg_zero, neg_zero]
  have hexp : (1 + xi * yj) * xv * (1 - xi * yj) =
      xv + (xi * yj * xv - xv * (xi * yj)) - xi * yj * xv * (xi * yj) := by noncomm_ring
  rw [hexp, hcomm, hquad, sub_zero, map_sub, map_add, map_smul, map_smul]
  abel

private lemma siegelTransvectionElem_W [Invertible (2 : K)] (n : ℕ) (i j : Fin n) (hij : i ≠ j) :
    (TauCeti.splitEvenPolarization K n).W.map
        (spinVectorAction (TauCeti.splitEvenForm K n)
          (siegelTransvectionElem (K := K) n i j hij)).toLinearMap ≤
      (TauCeti.splitEvenPolarization K n).W := by
  rintro _ ⟨v, hv, rfl⟩
  change spinVectorAction (TauCeti.splitEvenForm K n) (siegelTransvectionElem n i j hij) v ∈ _
  rw [siegelTransvectionElem_vec n i j hij v,
    (TauCeti.splitEvenPolarization K n).polar_W_eq_zero (TauCeti.splitEvenBasis K n i) ⟨v, hv⟩,
    zero_smul, sub_zero]
  exact Submodule.add_mem _ hv (Submodule.smul_mem _ _ (TauCeti.splitEvenBasis K n i).2)

private lemma siegelTransvectionElem_W' [Invertible (2 : K)] (n : ℕ) (i j : Fin n) (hij : i ≠ j) :
    (TauCeti.splitEvenPolarization K n).W'.map
        (spinVectorAction (TauCeti.splitEvenForm K n)
          (siegelTransvectionElem (K := K) n i j hij)).toLinearMap ≤
      (TauCeti.splitEvenPolarization K n).W' := by
  rintro _ ⟨v, hv, rfl⟩
  change spinVectorAction (TauCeti.splitEvenForm K n) (siegelTransvectionElem n i j hij) v ∈ _
  rw [siegelTransvectionElem_vec n i j hij v,
    (TauCeti.splitEvenPolarization K n).polar_W'_eq_zero
      ((TauCeti.splitEvenPolarization K n).dualBasis (TauCeti.splitEvenBasis K n) j) ⟨v, hv⟩,
    zero_smul, add_zero]
  exact Submodule.sub_mem _ hv
    (Submodule.smul_mem _ _
      ((TauCeti.splitEvenPolarization K n).dualBasis (TauCeti.splitEvenBasis K n) j).2)

private lemma siegelTransvectionElem_on_bW [Invertible (2 : K)] (n : ℕ) (i j t : Fin n)
    (hij : i ≠ j) :
    spinVectorAction (TauCeti.splitEvenForm K n) (siegelTransvectionElem (K := K) n i j hij)
        (TauCeti.splitEvenBasis K n t : SplitEvenSpace K n) =
      (TauCeti.splitEvenBasis K n t : SplitEvenSpace K n) +
        if t = j then (TauCeti.splitEvenBasis K n i : SplitEvenSpace K n) else 0 := by
  set P := TauCeti.splitEvenPolarization K n
  rw [siegelTransvectionElem_vec n i j hij,
    P.polar_W_eq_zero (TauCeti.splitEvenBasis K n i) (TauCeti.splitEvenBasis K n t),
    zero_smul, sub_zero, QuadraticMap.polar_comm, P.dualBasis_apply, P.polar_dualVector]
  split_ifs <;> simp

private lemma siegelTransvectionElem_spin1 [Invertible (2 : K)] (n : ℕ) (i j : Fin n)
    (hij : i ≠ j) :
    TauCeti.spinRep (TauCeti.splitEvenForm K n) (TauCeti.splitEvenPolarization K n)
      (siegelTransvectionElem (K := K) n i j hij) (1 : ExteriorAlgebra K _) = 1 := by
  set Q := TauCeti.splitEvenForm K n
  set P := TauCeti.splitEvenPolarization K n
  rw [TauCeti.spinRep_apply]
  change spinAction Q P (1 + CliffordAlgebra.ι Q (TauCeti.splitEvenBasis K n i : _) *
    CliffordAlgebra.ι Q (P.dualBasis (TauCeti.splitEvenBasis K n) j : _)) 1 = 1
  rw [map_add (spinAction Q P), map_one (spinAction Q P), map_mul (spinAction Q P),
    LinearMap.add_apply, Module.End.one_apply, Module.End.mul_apply,
    TauCeti.spinAction_ι_contract, CliffordAlgebra.contractLeft_one, map_zero, add_zero]

private noncomputable def partitionIdx {k : ℕ} (d : Fin k → ℕ) :
    (Σ i : Fin k, Fin (d i)) ≃ Fin (∑ i : Fin k, d i) :=
  Fintype.equivFinOfCardEq (by rw [Fintype.card_sigma]; simp)

private lemma partitionIdx_ne_adj {k : ℕ} (d : Fin k → ℕ) (i : Fin k) (r : ℕ)
    (h1 : r < d i) (h2 : r + 1 < d i) :
    partitionIdx d ⟨i, ⟨r, h1⟩⟩ ≠ partitionIdx d ⟨i, ⟨r + 1, h2⟩⟩ := fun hEq ↦ by
  have hsig := (partitionIdx d).injective hEq
  have hval : r = r + 1 := congrArg Fin.val (eq_of_heq (Sigma.mk.inj_iff.mp hsig).2)
  omega

private noncomputable def partitionBlockElem [Invertible (2 : K)] {k : ℕ} (d : Fin k → ℕ)
    (i : Fin k) : spinGroup (TauCeti.splitEvenForm K (∑ j : Fin k, d j)) :=
  ((List.finRange (d i - 1)).reverse.map fun t : Fin (d i - 1) ↦
    siegelTransvectionElem (K := K) (∑ j : Fin k, d j)
      (partitionIdx d ⟨i, ⟨t.1, by omega⟩⟩)
      (partitionIdx d ⟨i, ⟨t.1 + 1, by omega⟩⟩)
      (partitionIdx_ne_adj d i t.1 (by omega) (by omega))).prod

private noncomputable def partitionSpinElem [Invertible (2 : K)] {k : ℕ} (d : Fin k → ℕ) :
    spinGroup (TauCeti.splitEvenForm K (∑ j : Fin k, d j)) :=
  ((List.finRange k).map (partitionBlockElem (K := K) d)).prod

private lemma list_prod_stabilizes_submodule [Invertible (2 : K)] (n : ℕ)
    (U : Submodule K (SplitEvenSpace K n))
    (l : List (spinGroup (TauCeti.splitEvenForm K n)))
    (hl : ∀ g ∈ l,
      U.map (spinVectorAction (TauCeti.splitEvenForm K n) g).toLinearMap ≤ U) :
    U.map (spinVectorAction (TauCeti.splitEvenForm K n) l.prod).toLinearMap ≤ U := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.prod_cons, spinVectorAction_mul]
    have ha := hl a (by simp)
    have ht := ih fun g hg ↦ hl g (by simp [hg])
    rintro _ ⟨v, hv, rfl⟩
    exact ha ⟨spinVectorAction (TauCeti.splitEvenForm K n) t.prod v, ht ⟨v, hv, rfl⟩, rfl⟩

private lemma list_prod_spin1 [Invertible (2 : K)] (n : ℕ)
    (l : List (spinGroup (TauCeti.splitEvenForm K n)))
    (hl : ∀ g ∈ l,
      TauCeti.spinRep (TauCeti.splitEvenForm K n) (TauCeti.splitEvenPolarization K n) g
        (1 : ExteriorAlgebra K (TauCeti.splitEvenPolarization K n).W) = 1) :
    TauCeti.spinRep (TauCeti.splitEvenForm K n) (TauCeti.splitEvenPolarization K n) l.prod
      (1 : ExteriorAlgebra K (TauCeti.splitEvenPolarization K n).W) = 1 := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.prod_cons, map_mul, Module.End.mul_apply,
      ih (fun g hg ↦ hl g (by simp [hg])), hl a (by simp)]

private lemma partitionSpinElem_W [Invertible (2 : K)] {k : ℕ} (d : Fin k → ℕ) :
    (TauCeti.splitEvenPolarization K (∑ j, d j)).W.map
      (spinVectorAction (TauCeti.splitEvenForm K (∑ j, d j))
        (partitionSpinElem (K := K) d)).toLinearMap ≤
    (TauCeti.splitEvenPolarization K (∑ j, d j)).W := by
  refine list_prod_stabilizes_submodule (K := K) (∑ j, d j) _ _ fun g hg ↦ ?_
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hg
  refine list_prod_stabilizes_submodule (K := K) (∑ j, d j) _ _ fun g' hg' ↦ ?_
  obtain ⟨t, _, rfl⟩ := List.mem_map.mp hg'
  exact siegelTransvectionElem_W (∑ j, d j) _ _ _

private lemma partitionSpinElem_W' [Invertible (2 : K)] {k : ℕ} (d : Fin k → ℕ) :
    (TauCeti.splitEvenPolarization K (∑ j, d j)).W'.map
      (spinVectorAction (TauCeti.splitEvenForm K (∑ j, d j))
        (partitionSpinElem (K := K) d)).toLinearMap ≤
    (TauCeti.splitEvenPolarization K (∑ j, d j)).W' := by
  refine list_prod_stabilizes_submodule (K := K) (∑ j, d j) _ _ fun g hg ↦ ?_
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hg
  refine list_prod_stabilizes_submodule (K := K) (∑ j, d j) _ _ fun g' hg' ↦ ?_
  obtain ⟨t, _, rfl⟩ := List.mem_map.mp hg'
  exact siegelTransvectionElem_W' (∑ j, d j) _ _ _

private lemma partitionSpinElem_spin1 [Invertible (2 : K)] {k : ℕ} (d : Fin k → ℕ) :
    TauCeti.spinRep (TauCeti.splitEvenForm K (∑ j, d j))
      (TauCeti.splitEvenPolarization K (∑ j, d j)) (partitionSpinElem (K := K) d)
      (1 : ExteriorAlgebra K (TauCeti.splitEvenPolarization K (∑ j, d j)).W) = 1 := by
  refine list_prod_spin1 (K := K) (∑ j, d j) _ fun g hg ↦ ?_
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hg
  refine list_prod_spin1 (K := K) (∑ j, d j) _ fun g' hg' ↦ ?_
  obtain ⟨t, _, rfl⟩ := List.mem_map.mp hg'
  exact siegelTransvectionElem_spin1 (∑ j, d j) _ _
    (partitionIdx_ne_adj d i t.1 (by omega) (by omega))

private lemma partitionBlockElem_act [Invertible (2 : K)] {k : ℕ} (d : Fin k → ℕ)
    (i i' : Fin k) (s : Fin (d i')) :
    spinVectorAction (TauCeti.splitEvenForm K (∑ j, d j))
      (partitionBlockElem (K := K) d i)
      (TauCeti.splitEvenBasis K (∑ j, d j) (partitionIdx d ⟨i', s⟩) :
        SplitEvenSpace K (∑ j, d j)) =
      (TauCeti.splitEvenBasis K (∑ j, d j) (partitionIdx d ⟨i', s⟩) :
        SplitEvenSpace K (∑ j, d j)) +
      if h : i' = i ∧ 0 < s.1 then
        (TauCeti.splitEvenBasis K (∑ j, d j) (partitionIdx d ⟨i', ⟨s.1 - 1, by omega⟩⟩) :
          SplitEvenSpace K (∑ j, d j))
      else 0 := by
  set n := ∑ j : Fin k, d j
  set Q := TauCeti.splitEvenForm K n
  set bW := TauCeti.splitEvenBasis K n
  have haux : ∀ (r : ℕ) (hr : r ≤ d i - 1),
      let seg : List (spinGroup Q) :=
        ((List.finRange r).reverse.map fun t : Fin r ↦
          siegelTransvectionElem (K := K) n (partitionIdx d ⟨i, ⟨t.1, by omega⟩⟩)
            (partitionIdx d ⟨i, ⟨t.1 + 1, by omega⟩⟩)
            (partitionIdx_ne_adj d i t.1 (by omega) (by omega)))
      spinVectorAction Q seg.prod (bW (partitionIdx d ⟨i', s⟩) : SplitEvenSpace K n) =
        (bW (partitionIdx d ⟨i', s⟩) : SplitEvenSpace K n) +
        if h : i' = i ∧ 0 < s.1 ∧ s.1 ≤ r then
          (bW (partitionIdx d ⟨i', ⟨s.1 - 1, by omega⟩⟩) : SplitEvenSpace K n)
        else 0 := by
    intro r
    induction r with
    | zero =>
      intro _
      have h0 : ¬ (i' = i ∧ 0 < s.1 ∧ s.1 ≤ 0) := by omega
      simp only [List.finRange_zero, List.reverse_nil, List.map_nil, List.prod_nil,
        spinVectorAction_one, LinearEquiv.refl_apply, h0, ↓reduceDIte, add_zero]
    | succ r ihr =>
      intro hr
      have hlist : (List.finRange (r + 1)).reverse =
          ⟨r, Nat.lt_succ_self r⟩ :: (List.finRange r).reverse.map Fin.castSucc := by
        rw [List.finRange_succ_last, List.reverse_append, List.reverse_singleton,
          List.singleton_append, List.map_reverse]
        rfl
      dsimp only
      rw [hlist, List.map_cons, List.prod_cons, spinVectorAction_mul]
      have htail : ((List.finRange r).reverse.map Fin.castSucc).map
          (fun t : Fin (r + 1) ↦ siegelTransvectionElem (K := K) n
            (partitionIdx d ⟨i, ⟨t.1, by omega⟩⟩) (partitionIdx d ⟨i, ⟨t.1 + 1, by omega⟩⟩)
            (partitionIdx_ne_adj d i t.1 (by omega) (by omega))) =
          (List.finRange r).reverse.map (fun t : Fin r ↦
            siegelTransvectionElem (K := K) n (partitionIdx d ⟨i, ⟨t.1, by omega⟩⟩)
              (partitionIdx d ⟨i, ⟨t.1 + 1, by omega⟩⟩)
              (partitionIdx_ne_adj d i t.1 (by omega) (by omega))) := by
        rw [List.map_map]; rfl
      rw [htail]
      change spinVectorAction Q (siegelTransvectionElem (K := K) n
          (partitionIdx d ⟨i, ⟨r, by omega⟩⟩) (partitionIdx d ⟨i, ⟨r + 1, by omega⟩⟩) _)
        (spinVectorAction Q _ (bW (partitionIdx d ⟨i', s⟩) : SplitEvenSpace K n)) = _
      rw [ihr (by omega)]
      by_cases hcond : i' = i ∧ 0 < s.1 ∧ s.1 ≤ r
      · rw [dite_eq_left_of_eq_true (eq_true hcond), map_add]
        have h1 : partitionIdx d ⟨i', s⟩ ≠ partitionIdx d ⟨i, ⟨r + 1, by omega⟩⟩ := by
          intro hEq
          have hsig := (partitionIdx d).injective hEq
          rcases hcond with ⟨rfl, _, hsr⟩
          have hsval : s.1 = r + 1 := congrArg Fin.val (eq_of_heq (Sigma.mk.inj_iff.mp hsig).2)
          omega
        have h2 : partitionIdx d ⟨i', ⟨s.1 - 1, by omega⟩⟩ ≠
            partitionIdx d ⟨i, ⟨r + 1, by omega⟩⟩ := by
          intro hEq
          have hsig := (partitionIdx d).injective hEq
          rcases hcond with ⟨rfl, _, hsr⟩
          have hsval : s.1 - 1 = r + 1 := congrArg Fin.val (eq_of_heq (Sigma.mk.inj_iff.mp hsig).2)
          omega
        rw [siegelTransvectionElem_on_bW, siegelTransvectionElem_on_bW]
        simp only [h1, h2, ↓reduceIte, add_zero]
        have hcond' : i' = i ∧ 0 < s.1 ∧ s.1 ≤ r + 1 := by omega
        rw [dite_eq_left_of_eq_true (eq_true hcond')]
      · rw [dite_eq_right_of_eq_false (eq_false hcond), add_zero, siegelTransvectionElem_on_bW]
        by_cases hEq : partitionIdx d ⟨i', s⟩ = partitionIdx d ⟨i, ⟨r + 1, by omega⟩⟩
        · have hsig := (partitionIdx d).injective hEq
          have hii : i' = i := congrArg Sigma.fst hsig
          subst hii
          have hsval : s.1 = r + 1 := congrArg Fin.val (eq_of_heq (Sigma.mk.inj_iff.mp hsig).2)
          have hcond' : i' = i' ∧ 0 < s.1 ∧ s.1 ≤ r + 1 := ⟨rfl, by omega, by omega⟩
          rw [dite_eq_left_of_eq_true (eq_true hcond')]
          simp only [hEq, ↓reduceIte]
          have hidx : partitionIdx d ⟨i', ⟨r, by omega⟩⟩ =
              partitionIdx d ⟨i', ⟨s.1 - 1, by omega⟩⟩ :=
            congrArg (partitionIdx d) (Sigma.ext rfl (heq_of_eq (Fin.ext (by dsimp; omega))))
          rw [hidx]
        · have hcond' : ¬ (i' = i ∧ 0 < s.1 ∧ s.1 ≤ r + 1) := by
            rintro ⟨rfl, hpos, hle⟩
            by_cases hle' : s.1 ≤ r
            · exact hcond ⟨rfl, hpos, hle'⟩
            · apply hEq
              exact congrArg (partitionIdx d)
                (Sigma.ext rfl (heq_of_eq (Fin.ext (by dsimp; omega))))
          simp only [hEq, ↓reduceIte]
          rw [dite_eq_right_of_eq_false (eq_false hcond')]
  have hfull := haux (d i - 1) le_rfl
  change spinVectorAction Q (partitionBlockElem (K := K) d i)
    (bW (partitionIdx d ⟨i', s⟩) : SplitEvenSpace K n) = _
  rw [partitionBlockElem, hfull]
  congr 1
  by_cases h1 : i' = i ∧ 0 < s.1
  · have h2 : i' = i ∧ 0 < s.1 ∧ s.1 ≤ d i - 1 := by
      rcases h1 with ⟨rfl, hpos⟩; exact ⟨rfl, hpos, by omega⟩
    rw [dite_eq_left_of_eq_true (eq_true h1), dite_eq_left_of_eq_true (eq_true h2)]
  · have h2 : ¬ (i' = i ∧ 0 < s.1 ∧ s.1 ≤ d i - 1) := by tauto
    rw [dite_eq_right_of_eq_false (eq_false h1), dite_eq_right_of_eq_false (eq_false h2)]

private lemma partitionSpinElem_act [Invertible (2 : K)] {k : ℕ} (d : Fin k → ℕ)
    (i' : Fin k) (s : Fin (d i')) :
    spinVectorAction (TauCeti.splitEvenForm K (∑ j, d j))
      (partitionSpinElem (K := K) d)
      (TauCeti.splitEvenBasis K (∑ j, d j) (partitionIdx d ⟨i', s⟩) :
        SplitEvenSpace K (∑ j, d j)) =
      (TauCeti.splitEvenBasis K (∑ j, d j) (partitionIdx d ⟨i', s⟩) :
        SplitEvenSpace K (∑ j, d j)) +
      if h : 0 < s.1 then
        (TauCeti.splitEvenBasis K (∑ j, d j) (partitionIdx d ⟨i', ⟨s.1 - 1, by omega⟩⟩) :
          SplitEvenSpace K (∑ j, d j))
      else 0 := by
  set n := ∑ j : Fin k, d j
  set Q := TauCeti.splitEvenForm K n
  set bW := TauCeti.splitEvenBasis K n
  have hlist_act : ∀ (l : List (Fin k)), l.Nodup →
      spinVectorAction Q (l.map (partitionBlockElem (K := K) d)).prod
        (bW (partitionIdx d ⟨i', s⟩) : SplitEvenSpace K n) =
        (bW (partitionIdx d ⟨i', s⟩) : SplitEvenSpace K n) +
        if h : i' ∈ l ∧ 0 < s.1 then
          (bW (partitionIdx d ⟨i', ⟨s.1 - 1, by omega⟩⟩) : SplitEvenSpace K n)
        else 0 := fun l hl ↦ by
    induction l with
    | nil => simp
    | cons a t ih =>
      rw [List.nodup_cons] at hl
      rw [List.map_cons, List.prod_cons, spinVectorAction_mul]
      change spinVectorAction Q (partitionBlockElem (K := K) d a)
        (spinVectorAction Q (t.map (partitionBlockElem (K := K) d)).prod
          (bW (partitionIdx d ⟨i', s⟩) : SplitEvenSpace K n)) = _
      rw [ih hl.2]
      by_cases hmem : i' ∈ t ∧ 0 < s.1
      · have hne : i' ≠ a := fun h ↦ hl.1 (h ▸ hmem.1)
        have hmem' : i' ∈ a :: t ∧ 0 < s.1 := ⟨List.mem_cons_of_mem a hmem.1, hmem.2⟩
        rw [dite_eq_left_of_eq_true (eq_true hmem), dite_eq_left_of_eq_true (eq_true hmem'),
          map_add, partitionBlockElem_act, partitionBlockElem_act]
        have hnot1 : ¬ (i' = a ∧ 0 < s.1) := fun h ↦ hne h.1
        have hnot2 : ¬ (i' = a ∧ 0 < s.1 - 1) := fun h ↦ hne h.1
        rw [dite_eq_right_of_eq_false (eq_false hnot1),
          dite_eq_right_of_eq_false (eq_false hnot2), add_zero, add_zero]
      · rw [dite_eq_right_of_eq_false (eq_false hmem), add_zero, partitionBlockElem_act]
        by_cases hia : i' = a ∧ 0 < s.1
        · have hmem' : i' ∈ a :: t ∧ 0 < s.1 := ⟨hia.1 ▸ List.mem_cons_self, hia.2⟩
          rw [dite_eq_left_of_eq_true (eq_true hia), dite_eq_left_of_eq_true (eq_true hmem')]
        · have hmem' : ¬ (i' ∈ a :: t ∧ 0 < s.1) := by
            rintro ⟨h1, h2⟩
            rcases List.mem_cons.mp h1 with rfl | ht
            · exact hia ⟨rfl, h2⟩
            · exact hmem ⟨ht, h2⟩
          rw [dite_eq_right_of_eq_false (eq_false hia),
            dite_eq_right_of_eq_false (eq_false hmem')]
  have hfin := hlist_act (List.finRange k) (List.nodup_finRange k)
  change spinVectorAction Q (partitionSpinElem (K := K) d)
    (bW (partitionIdx d ⟨i', s⟩) : SplitEvenSpace K n) = _
  rw [partitionSpinElem, hfin]
  congr 1
  by_cases hpos : 0 < s.1
  · have hmem : i' ∈ List.finRange k ∧ 0 < s.1 := ⟨List.mem_finRange i', hpos⟩
    rw [dite_eq_left_of_eq_true (eq_true hmem), dite_eq_left_of_eq_true (eq_true hpos)]
  · have hmem : ¬ (i' ∈ List.finRange k ∧ 0 < s.1) := fun h ↦ hpos h.2
    rw [dite_eq_right_of_eq_false (eq_false hmem), dite_eq_right_of_eq_false (eq_false hpos)]

private lemma partitionSpinElem_conj_jordan [Invertible (2 : K)] {k : ℕ} (d : Fin k → ℕ) :
    let n := ∑ i : Fin k, d i
    let Q := TauCeti.splitEvenForm K n
    let P := TauCeti.splitEvenPolarization K n
    let u := partitionSpinElem (K := K) d
    let gW : Module.End K P.W :=
      (spinVectorAction Q u).toLinearMap.restrict fun x hx ↦
        partitionSpinElem_W (K := K) d ⟨x, hx, rfl⟩
    ∃ eW : P.W ≃ₗ[K] (∀ i : Fin k, Fin (d i) → K),
      ∀ w : P.W, eW (gW w) = (LinearMap.piMap fun i ↦ jordanBlock K (d i)) (eW w) := by
  classical
  dsimp only
  set n := ∑ i : Fin k, d i
  set Q := TauCeti.splitEvenForm K n
  set P := TauCeti.splitEvenPolarization K n
  set bW := TauCeti.splitEvenBasis K n
  set equivIdx := partitionIdx d
  set u := partitionSpinElem (K := K) d
  let gW : Module.End K P.W :=
    (spinVectorAction Q u).toLinearMap.restrict fun x hx ↦
      partitionSpinElem_W (K := K) d ⟨x, hx, rfl⟩
  let eW : P.W ≃ₗ[K] (∀ i : Fin k, Fin (d i) → K) :=
    bW.equivFun.trans
      { toFun := fun f i s ↦ f (equivIdx ⟨i, s⟩)
        invFun := fun f j ↦ f (equivIdx.symm j).1 (equivIdx.symm j).2
        left_inv := fun f ↦ by funext j; simp
        right_inv := fun f ↦ by funext i s; dsimp only; rw [Equiv.symm_apply_apply]
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
  refine ⟨eW, ?_⟩
  have hbasis : ∀ j : Fin n, eW (gW (bW j)) =
      (LinearMap.piMap fun i ↦ jordanBlock K (d i)) (eW (bW j)) := by
    intro j
    obtain ⟨⟨i', s⟩, rfl⟩ := equivIdx.surjective j
    have hgw : gW (bW (equivIdx ⟨i', s⟩)) = bW (equivIdx ⟨i', s⟩) +
        if h : 0 < s.1 then bW (equivIdx ⟨i', ⟨s.1 - 1, by omega⟩⟩) else 0 := by
      apply Subtype.ext
      change spinVectorAction Q u (bW (equivIdx ⟨i', s⟩) : SplitEvenSpace K n) = _
      rw [partitionSpinElem_act (K := K) d i' s]
      split_ifs <;> simp only [Submodule.coe_add, ZeroMemClass.coe_zero] <;> rfl
    rw [hgw, map_add]
    funext i t
    simp only [eW, LinearEquiv.trans_apply, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
      LinearMap.piMap, LinearMap.pi_apply, LinearMap.comp_apply, LinearMap.proj_apply,
      Pi.add_apply, jordanBlock, LinearMap.add_apply, Module.End.one_apply, shift]
    congr 1
    by_cases h1 : 0 < s.1
    · simp only [h1, ↓reduceDIte, Module.Basis.equivFun_self]
      by_cases h2 : t.1 + 1 < d i
      · simp only [h2, ↓reduceDIte, LinearMap.proj_apply]
        by_cases hEq : equivIdx ⟨i, t⟩ = equivIdx ⟨i', ⟨s.1 - 1, by omega⟩⟩
        · have hsig := equivIdx.injective hEq
          have hii : i = i' := congrArg Sigma.fst hsig
          subst hii
          have htval : t.1 = s.1 - 1 := by
            have := eq_of_heq (Sigma.mk.inj_iff.mp hsig).2
            exact congrArg Fin.val this
          have hEq2 : equivIdx ⟨i, ⟨t.1 + 1, h2⟩⟩ = equivIdx ⟨i, s⟩ := by
            congr 1; exact Sigma.ext rfl (heq_of_eq (Fin.ext (by dsimp; omega)))
          simp only [hEq.symm, hEq2.symm, ↓reduceIte]
        · have hEq_s : equivIdx ⟨i', ⟨s.1 - 1, by omega⟩⟩ ≠ equivIdx ⟨i, t⟩ :=
            fun h ↦ hEq h.symm
          have hEq2_s : equivIdx ⟨i', s⟩ ≠ equivIdx ⟨i, ⟨t.1 + 1, h2⟩⟩ := by
            intro h
            have hsig := equivIdx.injective h.symm
            have hii : i = i' := congrArg Sigma.fst hsig
            subst hii
            have htval : t.1 + 1 = s.1 := by
              have := eq_of_heq (Sigma.mk.inj_iff.mp hsig).2
              exact congrArg Fin.val this
            apply hEq
            congr 1; exact Sigma.ext rfl (heq_of_eq (Fin.ext (by dsimp; omega)))
          simp only [hEq_s, hEq2_s, ↓reduceIte]
      · simp only [h2, ↓reduceDIte, LinearMap.zero_apply]
        have hEq_s : equivIdx ⟨i', ⟨s.1 - 1, by omega⟩⟩ ≠ equivIdx ⟨i, t⟩ := by
          intro h
          have hsig := equivIdx.injective h.symm
          have hii : i = i' := congrArg Sigma.fst hsig
          subst hii
          have htval : t.1 = s.1 - 1 := by
            have := eq_of_heq (Sigma.mk.inj_iff.mp hsig).2
            exact congrArg Fin.val this
          omega
        simp only [hEq_s, ↓reduceIte]
    · simp only [h1, ↓reduceDIte, map_zero, Pi.zero_apply]
      by_cases h2 : t.1 + 1 < d i
      · simp only [h2, ↓reduceDIte, LinearMap.proj_apply, Module.Basis.equivFun_self]
        have hEq2_s : equivIdx ⟨i', s⟩ ≠ equivIdx ⟨i, ⟨t.1 + 1, h2⟩⟩ := by
          intro h
          have hsig := equivIdx.injective h.symm
          have hii : i = i' := congrArg Sigma.fst hsig
          subst hii
          have htval : t.1 + 1 = s.1 := by
            have := eq_of_heq (Sigma.mk.inj_iff.mp hsig).2
            exact congrArg Fin.val this
          omega
        simp only [hEq2_s, ↓reduceIte]
      · simp [h2]
  intro w
  have hEq : eW.toLinearMap.comp gW =
      (LinearMap.piMap fun i ↦ jordanBlock K (d i)).comp eW.toLinearMap :=
    bW.ext fun j ↦ hbasis j
  exact LinearMap.congr_fun hEq w

/-- **Explicit Unipotent Lift in `CliffordAlgebra.spinGroup`** (non-vacuity over ANY field `K`
with `[Invertible (2 : K)]`):
given any partition `d : Fin k → ℕ` with positive parts `0 < d i`, for the standard split
quadratic form `Q = TauCeti.splitEvenForm K (∑ i, d i)` on `SplitEvenSpace K (∑ i, d i)`, there
exists an explicit `u : CliffordAlgebra.spinGroup Q` (built as a product of Siegel transvections)
whose vector action `spinVectorAction Q u` is unipotent, whose spin representation
`TauCeti.spinRep Q (splitEvenPolarization K (∑ i, d i)) u` is unipotent, and whose vector action
has Jordan block counts `blockCount (spinVectorAction Q u) m = 2 * #{i | d i = m}`. -/
theorem exists_unipotent_spinGroup_of_partition [Invertible (2 : K)] {k : ℕ} (d : Fin k → ℕ)
    (hd_pos : ∀ i, 0 < d i) :
    ∃ u : spinGroup (TauCeti.splitEvenForm K (∑ i : Fin k, d i)),
      IsUnipotent
        (spinVectorAction (TauCeti.splitEvenForm K (∑ i : Fin k, d i)) u).toLinearMap ∧
      IsUnipotent
        (TauCeti.spinRep (TauCeti.splitEvenForm K (∑ i : Fin k, d i))
          (TauCeti.splitEvenPolarization K (∑ i : Fin k, d i)) u :
          Module.End K
            (ExteriorAlgebra K (TauCeti.splitEvenPolarization K (∑ i : Fin k, d i)).W)) ∧
      (∀ m, blockCount
          (spinVectorAction (TauCeti.splitEvenForm K (∑ i : Fin k, d i)) u).toLinearMap m =
        2 * ∑ i : Fin k, if m = d i then 1 else 0) := by
  classical
  set n := ∑ i : Fin k, d i
  set Q := TauCeti.splitEvenForm K n
  set P := TauCeti.splitEvenPolarization K n
  set u : spinGroup Q := partitionSpinElem (K := K) d
  have hu_W : P.W.map (spinVectorAction Q u).toLinearMap ≤ P.W := partitionSpinElem_W (K := K) d
  have hu_W' : P.W'.map (spinVectorAction Q u).toLinearMap ≤ P.W' := partitionSpinElem_W' (K := K) d
  have hu_spin1 : TauCeti.spinRep Q P u (1 : ExteriorAlgebra K P.W) = 1 :=
    partitionSpinElem_spin1 (K := K) d
  let gW : Module.End K P.W :=
    (spinVectorAction Q u).toLinearMap.restrict fun x hx ↦ hu_W ⟨x, hx, rfl⟩
  obtain ⟨eW, heW_conj⟩ := partitionSpinElem_conj_jordan (K := K) d
  have hgW_unip : IsUnipotent gW :=
    isUnipotent_of_conj eW heW_conj
      (isUnipotent_piMap (fun i ↦ jordanBlock K (d i)) (fun i ↦ isUnipotent_jordanBlock K (d i)))
  let gW' : Module.End K P.W' :=
    (spinVectorAction Q u).toLinearMap.restrict fun y hy ↦ hu_W' ⟨y, hy, rfl⟩
  have hgW_inj : Function.Injective gW := fun a b h ↦
    Subtype.ext ((spinVectorAction Q u).injective (congrArg Subtype.val h))
  let gE : P.W ≃ₗ[K] P.W :=
    LinearEquiv.ofBijective gW
      ⟨hgW_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hgW_inj⟩
  have hgW'_dual : ∀ y : P.W', P.pairingEquiv (gW' y) =
      (P.pairingEquiv y).comp gE.symm.toLinearMap := by
    intro y
    ext x
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, P.pairingEquiv_apply]
    have hpol := spinVectorAction_map_app Q u
    have hinv : gW (gE.symm x) = x := LinearEquiv.apply_symm_apply gE x
    have hpol' : QuadraticMap.polar Q (spinVectorAction Q u (gE.symm x : SplitEvenSpace K n))
        (spinVectorAction Q u y) =
        QuadraticMap.polar Q (gE.symm x : SplitEvenSpace K n) y := by
      simp only [QuadraticMap.polar, ← map_add, hpol]
    have hx' : spinVectorAction Q u (gE.symm x : SplitEvenSpace K n) =
        (x : SplitEvenSpace K n) :=
      congrArg Subtype.val hinv
    rw [hx'] at hpol'
    exact hpol'
  have hcompl_P : IsCompl P.W P.W' := by
    have hline : P.line = ⊥ := splitEvenPolarization_line K n
    constructor
    · rw [Submodule.disjoint_def]
      intro v hvW hvW'
      have h1 : P.decompositionEquiv.symm v = ((⟨v, hvW⟩, 0), 0) :=
        P.decompositionEquiv_symm_coe_W ⟨v, hvW⟩
      have h2 : P.decompositionEquiv.symm v = ((0, ⟨v, hvW'⟩), 0) :=
        P.decompositionEquiv_symm_coe_W' ⟨v, hvW'⟩
      have hEq := h1.symm.trans h2
      exact congrArg (fun z ↦ (z.1.1 : SplitEvenSpace K n)) hEq
    · rw [codisjoint_iff, eq_top_iff]
      intro v _
      obtain ⟨⟨⟨x, y⟩, z⟩, rfl⟩ := P.decompositionEquiv.surjective v
      have hz : (z : SplitEvenSpace K n) = 0 := (Submodule.mem_bot K).mp (hline ▸ z.2)
      rw [P.decompositionEquiv_apply, hz, add_zero]
      exact Submodule.add_mem_sup x.2 y.2
  have hgW'_unip : IsUnipotent gW' := by
    have hgW_inv_unip : IsUnipotent gE.symm.toLinearMap := isUnipotent_inv gE hgW_unip
    obtain ⟨r, hr⟩ := hgW_inv_unip
    refine ⟨r, ?_⟩
    apply LinearMap.ext; intro y
    apply P.pairingEquiv.injective
    rw [LinearMap.zero_apply, map_zero]
    have hpow : ∀ (t : ℕ) (z : P.W'), P.pairingEquiv (((gW' - 1) ^ t) z) =
        (P.pairingEquiv z).comp ((gE.symm.toLinearMap - 1) ^ t) :=
      fun t ↦ by
        induction t with
        | zero => intro _; ext x; simp
        | succ t iht =>
          intro z
          rw [pow_succ', Module.End.mul_apply, pow_succ, Module.End.mul_eq_comp,
            ← LinearMap.comp_assoc, ← iht]
          ext x
          change P.pairingEquiv (gW' _ - _) x = _
          rw [map_sub, LinearMap.sub_apply, hgW'_dual]
          simp only [LinearMap.comp_apply, LinearMap.sub_apply, Module.End.one_apply, map_sub]
    rw [hpow, hr, LinearMap.comp_zero]
  have hu_unip : IsUnipotent (spinVectorAction Q u).toLinearMap := by
    obtain ⟨r1, hr1⟩ := hgW_unip
    obtain ⟨r2, hr2⟩ := hgW'_unip
    refine ⟨max r1 r2, ?_⟩
    apply LinearMap.ext; intro v
    have hv : v ∈ P.W ⊔ P.W' := by rw [codisjoint_iff.mp hcompl_P.codisjoint]; trivial
    obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.mp hv
    rw [map_add, LinearMap.zero_apply]
    have hpowW : ∀ (t : ℕ) (a : P.W),
        (((spinVectorAction Q u).toLinearMap - 1) ^ t) (a : SplitEvenSpace K n) =
          (((gW - 1) ^ t) a : SplitEvenSpace K n) := fun t ↦ by
      induction t with
      | zero => intro _; rfl
      | succ t iht =>
        intro a; rw [pow_succ', Module.End.mul_apply, iht, pow_succ', Module.End.mul_apply]; rfl
    have hpowW' : ∀ (t : ℕ) (b : P.W'),
        (((spinVectorAction Q u).toLinearMap - 1) ^ t) (b : SplitEvenSpace K n) =
          (((gW' - 1) ^ t) b : SplitEvenSpace K n) := fun t ↦ by
      induction t with
      | zero => intro _; rfl
      | succ t iht =>
        intro b; rw [pow_succ', Module.End.mul_apply, iht, pow_succ', Module.End.mul_apply]; rfl
    have h1 : (((spinVectorAction Q u).toLinearMap - 1) ^ max r1 r2) x = 0 := by
      rw [hpowW (max r1 r2) ⟨x, hx⟩, show max r1 r2 = (max r1 r2 - r1) + r1 by omega, pow_add,
        Module.End.mul_apply, hr1, LinearMap.zero_apply, map_zero, ZeroMemClass.coe_zero]
    have h2 : (((spinVectorAction Q u).toLinearMap - 1) ^ max r1 r2) y = 0 := by
      rw [hpowW' (max r1 r2) ⟨y, hy⟩, show max r1 r2 = (max r1 r2 - r2) + r2 by omega, pow_add,
        Module.End.mul_apply, hr2, LinearMap.zero_apply, map_zero, ZeroMemClass.coe_zero]
    rw [h1, h2, add_zero]
  obtain ⟨c, hT_eq, _, hc_unip⟩ :=
    spinRep_eq_smul_exteriorAlgebra_map P (splitEvenPolarization_line K n) u hu_W hu_W'
  have hc1 : c = 1 := by
    have h1 := LinearMap.congr_fun hT_eq (1 : ExteriorAlgebra K P.W)
    rw [hu_spin1, LinearMap.smul_apply, AlgHom.toLinearMap_apply, map_one] at h1
    have hsub : (c - 1) • (1 : ExteriorAlgebra K P.W) = 0 := by
      rw [sub_smul, one_smul, ← h1, sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right one_ne_zero)
  have hspin_unip : IsUnipotent (TauCeti.spinRep Q P u : Module.End K (ExteriorAlgebra K P.W)) :=
    (hc_unip hgW_unip).2.mpr hc1
  have hbc : ∀ m, blockCount (spinVectorAction Q u).toLinearMap m =
      2 * ∑ i : Fin k, if m = d i then 1 else 0 := fun m ↦ by
    rw [blockCount_add_of_isCompl hcompl_P hu_W hu_W' m]
    have hbcW : blockCount gW m = ∑ i : Fin k, if m = d i then 1 else 0 := by
      rw [blockCount_conj' gW _ eW heW_conj m, blockCount_piMap]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      exact blockCount_jordanBlock K (hd_pos i) m
    have hbcW' : blockCount gW' m = blockCount gW m :=
      (blockCount_conj' gW' _ P.pairingEquiv hgW'_dual m).trans (blockCount_dual_inv_eq gE m)
    change blockCount gW m + blockCount gW' m = _
    rw [hbcW', hbcW, two_mul]
  exact ⟨u, hu_unip, hspin_unip, hbc⟩

end Prop22SpinGroupModel

/-! ### 4. Unconditional `Spin(Q)` Half-Spin Separation Headlines -/

section SpinGroupSeparation

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

private lemma not_equiv_of_smul_not_equiv {A B : Type*} [AddCommGroup A] [Module K A]
    [AddCommGroup B] [Module K B] {fA : Module.End K A} {fB : Module.End K B}
    {c : K} (hc : c ≠ 0)
    (hnot : ¬ ∃ e : A ≃ₗ[K] B, ∀ a, e (fA a) = fB (e a)) :
    ¬ ∃ e : A ≃ₗ[K] B, ∀ a, e ((c • fA) a) = (c • fB) (e a) := by
  rintro ⟨e, he⟩
  apply hnot
  refine ⟨e, fun a ↦ ?_⟩
  have h := he a
  simp only [LinearMap.smul_apply, map_smul] at h
  exact smul_right_injective B hc h

private lemma spinGroup_sep_of_ext_sep [Invertible (2 : K)] [FiniteDimensional K V]
    {Q : QuadraticForm K V} (hV2 : 2 ≤ finrank K V)
    (P : SpinPolarizationData Q) (hline : P.line = ⊥)
    (u : spinGroup Q) (hu_unip : IsUnipotent (spinVectorAction Q u).toLinearMap)
    (hu_even : ∀ m, Odd m → blockCount (spinVectorAction Q u).toLinearMap m = 0)
    (hsep : ∀ (k : ℕ) (d : Fin k → ℕ),
      (∀ i, Even (d i) ∧ 0 < d i) →
      2 * (∑ i : Fin k, d i) = finrank K V →
      (∀ m, blockCount (spinVectorAction Q u).toLinearMap m =
        2 * ∑ i : Fin k, if m = d i then 1 else 0) →
      let f : Module.End K (∀ i : Fin k, Fin (d i) → K) :=
        LinearMap.piMap fun i ↦ jordanBlock K (d i)
      ¬ ∃ e : ExtEven K (∀ i : Fin k, Fin (d i) → K) ≃ₗ[K]
          ExtOdd K (∀ i : Fin k, Fin (d i) → K),
        ∀ x, e (extEven f x) = extOdd f (e x)) :
    ¬ ∃ e : spinPlus Q P ≃ₗ[K] spinMinus Q P,
      ∀ s, e (spinPlusAction Q P hline (spinGroupToEven Q u) s) =
        spinMinusAction Q P hline (spinGroupToEven Q u) (e s) := by
  obtain ⟨k, d, c, hd_ev, hfinV, hbc, hc_pm, _, hmodel⟩ :=
    solve_prop22_spinGroup_halfSpin_model hV2 P hline u hu_unip hu_even
  have hc_ne : c ≠ 0 := by rcases hc_pm with rfl | rfl <;> simp
  have hnot := not_equiv_of_smul_not_equiv hc_ne (hsep k d hd_ev hfinV hbc)
  rintro ⟨e, he⟩
  rcases hmodel with ⟨eP, eM, heP, heM⟩ | ⟨eP, eM, heP, heM⟩
  · apply hnot
    refine ⟨eP.symm.trans (e.trans eM), fun x ↦ ?_⟩
    simp only [LinearEquiv.trans_apply]
    have h1 : spinPlusAction Q P hline (spinGroupToEven Q u) (eP.symm x) =
        eP.symm ((c • extEven (LinearMap.piMap fun i ↦ jordanBlock K (d i))) x) := by
      apply eP.injective
      rw [heP, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
      rfl
    rw [← h1, he, heM]
    rfl
  · apply hnot
    refine ⟨eM.symm.trans (e.symm.trans eP), fun x ↦ ?_⟩
    simp only [LinearEquiv.trans_apply]
    have h1 : spinMinusAction Q P hline (spinGroupToEven Q u) (eM.symm x) =
        eM.symm ((c • extEven (LinearMap.piMap fun i ↦ jordanBlock K (d i))) x) := by
      apply eM.injective
      rw [heM, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
      rfl
    have he_symm : ∀ t, e.symm (spinMinusAction Q P hline (spinGroupToEven Q u) t) =
        spinPlusAction Q P hline (spinGroupToEven Q u) (e.symm t) := fun t ↦ by
      apply e.injective
      rw [LinearEquiv.apply_symm_apply, he, LinearEquiv.apply_symm_apply]
    rw [← h1, he_symm, heP]
    rfl

/-- **Unconditional Characteristic-`0` Half-Spin Separation on `CliffordAlgebra.spinGroup Q`**
(`results/half-spin-oddp-solve.md` §2–§3 Propositions 2.1, 2.2 & Theorem 3.1, `f21407e`):
over ANY field `K` of characteristic `0`, for ANY finite-dimensional quadratic space `(V, Q)` with
`2 ≤ finrank K V`, ANY polarization `P : TauCeti.SpinPolarizationData Q` with `P.line = ⊥`, and
ANY `u : CliffordAlgebra.spinGroup Q` whose vector action `spinVectorAction Q u` is unipotent with
all Jordan blocks even, the two half-spin modules `TauCeti.spinPlus Q P` and `TauCeti.spinMinus Q P`
are **not** isomorphic as `⟨u⟩`-modules (`S⁺ ≇ S⁻`). -/
theorem solve_thm31_charZero_spinGroup [CharZero K] [FiniteDimensional K V]
    {Q : QuadraticForm K V} (hV2 : 2 ≤ finrank K V)
    (P : SpinPolarizationData Q) (hline : P.line = ⊥)
    (u : spinGroup Q)
    (hu_unip : IsUnipotent (spinVectorAction Q u).toLinearMap)
    (hu_even : ∀ m, Odd m → blockCount (spinVectorAction Q u).toLinearMap m = 0) :
    ¬ ∃ e : spinPlus Q P ≃ₗ[K] spinMinus Q P,
      ∀ s, e (spinPlusAction Q P hline (spinGroupToEven Q u) s) =
        spinMinusAction Q P hline (spinGroupToEven Q u) (e s) := by
  refine spinGroup_sep_of_ext_sep hV2 P hline u hu_unip hu_even fun k d hd_ev hfinV _ ↦ ?_
  have hpos : ∃ i : Fin k, 0 < d i := by
    by_contra hall
    push Not at hall
    have h0 : ∑ i : Fin k, d i = 0 :=
      Finset.sum_eq_zero fun i _ ↦ Nat.eq_zero_of_le_zero (hall i)
    omega
  exact (solve_thm31_charZero_half_spin_sep d (fun i ↦ (hd_ev i).1) hpos).2.2

/-- **Unconditional Characteristic-`0` Half-Spin Separation for Any Nondegenerate Even-Dimensional
Quadratic Space over a Separably Closed Field** (using `SpinPolarizationData.ofNondegenerate`):
over any separably closed field `K` of characteristic `0`, for any nondegenerate even-dimensional
`(V, Q)` (`2 ≤ finrank K V`) and any `u : CliffordAlgebra.spinGroup Q` with unipotent very-even
vector action, the half-spin modules of `SpinPolarizationData.ofNondegenerate Q hQ` are not
isomorphic as `⟨u⟩`-modules. -/
theorem solve_thm31_charZero_spinGroup_ofNondegenerate [CharZero K] [IsSepClosed K]
    [FiniteDimensional K V] {Q : QuadraticForm K V} (hQ : Q.Nondegenerate)
    (hV_even : Even (finrank K V)) (hV2 : 2 ≤ finrank K V) (u : spinGroup Q)
    (hu_unip : IsUnipotent (spinVectorAction Q u).toLinearMap)
    (hu_even : ∀ m, Odd m → blockCount (spinVectorAction Q u).toLinearMap m = 0) :
    ¬ ∃ e : spinPlus Q (SpinPolarizationData.ofNondegenerate Q hQ) ≃ₗ[K]
        spinMinus Q (SpinPolarizationData.ofNondegenerate Q hQ),
      ∀ s, e (spinPlusAction Q (SpinPolarizationData.ofNondegenerate Q hQ)
          ((SpinPolarizationData.ofNondegenerate Q hQ).line_eq_bot_of_even_finrank hV_even)
          (spinGroupToEven Q u) s) =
        spinMinusAction Q (SpinPolarizationData.ofNondegenerate Q hQ)
          ((SpinPolarizationData.ofNondegenerate Q hQ).line_eq_bot_of_even_finrank hV_even)
          (spinGroupToEven Q u) (e s) :=
  solve_thm31_charZero_spinGroup hV2 (SpinPolarizationData.ofNondegenerate Q hQ)
    ((SpinPolarizationData.ofNondegenerate Q hQ).line_eq_bot_of_even_finrank hV_even) u
    hu_unip hu_even

/-- **Unconditional Characteristic-`3` Half-Spin Separation on `CliffordAlgebra.spinGroup Q`**:
over ANY field `K` of characteristic `3`, for ANY finite-dimensional quadratic space `(V, Q)` with
`2 ≤ finrank K V`, ANY polarization `P : TauCeti.SpinPolarizationData Q` with `P.line = ⊥`, and
ANY `u : CliffordAlgebra.spinGroup Q` whose vector action `spinVectorAction Q u` is unipotent with
all Jordan blocks even, `TauCeti.spinPlus Q P` and `TauCeti.spinMinus Q P` are **not** isomorphic
as `⟨u⟩`-modules (`S⁺ ≇ S⁻`). -/
theorem solve_thm69_char3_spinGroup [CharP K 3] [Invertible (2 : K)] [FiniteDimensional K V]
    {Q : QuadraticForm K V} (hV2 : 2 ≤ finrank K V)
    (P : SpinPolarizationData Q) (hline : P.line = ⊥)
    (u : spinGroup Q)
    (hu_unip : IsUnipotent (spinVectorAction Q u).toLinearMap)
    (hu_even : ∀ m, Odd m → blockCount (spinVectorAction Q u).toLinearMap m = 0) :
    ¬ ∃ e : spinPlus Q P ≃ₗ[K] spinMinus Q P,
      ∀ s, e (spinPlusAction Q P hline (spinGroupToEven Q u) s) =
        spinMinusAction Q P hline (spinGroupToEven Q u) (e s) := by
  refine spinGroup_sep_of_ext_sep hV2 P hline u hu_unip hu_even fun k d hd_ev hfinV _ ↦ ?_
  have hdim2 : 2 ≤ ∑ i : Fin k, d i := by
    have hpos : ∃ i : Fin k, 0 < d i := by
      by_contra hall; push Not at hall
      have h0 : ∑ i : Fin k, d i = 0 :=
        Finset.sum_eq_zero fun i _ ↦ Nat.eq_zero_of_le_zero (hall i)
      omega
    obtain ⟨i₀, hi₀⟩ := hpos
    obtain ⟨t, ht⟩ := (hd_ev i₀).1
    have hge2 : 2 ≤ d i₀ := by omega
    exact hge2.trans (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i₀))
  exact (solve_thm69_char3_unconditional d (fun i ↦ (hd_ev i).1) hdim2).2.2.2

/-- **Tower-Settled General Odd-Prime `p` Half-Spin Separation on `CliffordAlgebra.spinGroup Q`**:
over ANY field `K` of odd prime characteristic `p`, for ANY finite-dimensional `(V, Q)` with
`2 ≤ finrank K V`, ANY polarization `P : TauCeti.SpinPolarizationData Q` with `P.line = ⊥`, and
ANY `u : CliffordAlgebra.spinGroup Q` whose vector action is unipotent with all Jordan blocks even
and tower-settled (`m = p ^ k * e` with `Even e` and `IsTowerSettledBlock p e`),
`TauCeti.spinPlus Q P` and `TauCeti.spinMinus Q P` are **not** isomorphic as `⟨u⟩`-modules
(`S⁺ ≇ S⁻`). -/
theorem solve_thm69_tower_spinGroup (p : ℕ) [Fact p.Prime] [CharP K p] [Invertible (2 : K)]
    (hp_odd : Odd p) [FiniteDimensional K V] {Q : QuadraticForm K V} (hV2 : 2 ≤ finrank K V)
    (P : SpinPolarizationData Q) (hline : P.line = ⊥)
    (u : spinGroup Q)
    (hu_unip : IsUnipotent (spinVectorAction Q u).toLinearMap)
    (hu_even : ∀ m, Odd m → blockCount (spinVectorAction Q u).toLinearMap m = 0)
    (hu_settled : ∀ m, blockCount (spinVectorAction Q u).toLinearMap m ≠ 0 →
      ∃ ki ei, Even ei ∧ m = p ^ ki * ei ∧ IsTowerSettledBlock p ei) :
    ¬ ∃ e : spinPlus Q P ≃ₗ[K] spinMinus Q P,
      ∀ s, e (spinPlusAction Q P hline (spinGroupToEven Q u) s) =
        spinMinusAction Q P hline (spinGroupToEven Q u) (e s) := by
  refine spinGroup_sep_of_ext_sep hV2 P hline u hu_unip hu_even fun k d hd_ev hfinV hbc ↦ ?_
  have hdim2 : 2 ≤ ∑ i : Fin k, d i := by
    have hpos : ∃ i : Fin k, 0 < d i := by
      by_contra hall; push Not at hall
      have h0 : ∑ i : Fin k, d i = 0 :=
        Finset.sum_eq_zero fun i _ ↦ Nat.eq_zero_of_le_zero (hall i)
      omega
    obtain ⟨i₀, hi₀⟩ := hpos
    obtain ⟨t, ht⟩ := (hd_ev i₀).1
    have hge2 : 2 ≤ d i₀ := by omega
    exact hge2.trans (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i₀))
  have hform : ∀ i : Fin k, ∃ ki ei, Even ei ∧ d i = p ^ ki * ei ∧ IsTowerSettledBlock p ei := by
    intro i
    apply hu_settled (d i)
    rw [hbc (d i)]
    have hpos : 1 ≤ ∑ j : Fin k, if d i = d j then 1 else 0 := by
      have hle := Finset.single_le_sum (f := fun j : Fin k ↦ if d i = d j then 1 else 0)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
      simpa using hle
    omega
  exact (solve_thm69_tower p hp_odd d hdim2 hform).2.2.2

end SpinGroupSeparation

end OddPJordan
