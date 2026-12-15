/-
Copyright (c) 2026 Spin-Jordan Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ForMathlib.LinearAlgebra.BilinearForm.AdjointOrthogonal
import ForMathlib.LinearAlgebra.End.DualLayer
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.NoncommRing

/-!
# Ring-Level Cayley Transform and Skew-Adjoint Isotropization

General Mathlib-level algebra for the involutive ring-level Cayley transform
`cayley {x : A} (hx : IsUnit (1 + x)) := (1 - x) * ↑hx.unit⁻¹` over `[Ring A]`, its endomorphism
and rectangular sesquilinear properties (`Module.End.isUnit_natCast`,
`Module.End.comp_cayley_eq_cayley_comp`, `cayley_bottomLayerEquiv`,
`submodule_map_le_iff_cayley`, `cayley_isAdjointPair_neg_iff`), sesquilinear skew-adjoint power
identities (`skew_pow_apply`, `skew_pow_right_apply`, `skew_swap_pow`, `skew_pow_self_eq_zero` for
`B.flip = ε • B`), and unified `ε`-symmetric local-nilpotent isotropization and anti-diagonalization
(`antidiagonalize_of_isotropic`, `isotropize_first`, `isotropize_pair`) for all `0 < d` with
`B.flip = (-1 : R) ^ d • B` (covering symmetric even-`d` and skew-symmetric odd-`d` blocks,
including `d = 1` symplectic pairs, while `0 < d` excludes the degenerate `d = 0` case).
-/

/-! ### 1. Ring-Level Cayley Transform -/

section RingCayley

variable {A : Type*} [Ring A]

/-- For a nilpotent element `a : A` (`a ^ m = 0`), the inverse of any unit witness
`hu : IsUnit (1 + a)` is the finite alternating geometric sum `∑ j ∈ range m, (-a) ^ j`. -/
theorem inv_one_add_eq_geom_sum {a : A} {m : ℕ} (ha : a ^ m = 0) (hu : IsUnit (1 + a)) :
    (↑hu.unit⁻¹ : A) = ∑ j ∈ Finset.range m, (-a) ^ j := by
  have hmul : (1 + a) * ∑ j ∈ Finset.range m, (-a) ^ j = 1 := by
    have h := mul_neg_geom_sum (-a) m
    rwa [sub_neg_eq_add, neg_pow, ha, mul_zero, sub_zero] at h
  exact hu.mul_right_inj.mp (by rw [hu.mul_val_inv, hmul])

/-- When `2` is a unit and `g - 1` is nilpotent in an associative ring, `2⁻¹ * (g - 1)` is
nilpotent and `(1 + g)⁻¹ = (1 + 2⁻¹ * (g - 1))⁻¹ * 2⁻¹`. -/
theorem inv_one_add_eq_mul_inv_two (h2 : IsUnit (2 : A)) {g : A} (hg : IsNilpotent (g - 1)) :
    ∃ (hn : IsNilpotent ((↑h2.unit⁻¹ : A) * (g - 1))) (hx : IsUnit (1 + g)),
      (↑hx.unit⁻¹ : A) = ↑hn.isUnit_one_add.unit⁻¹ * ↑h2.unit⁻¹ := by
  have hcomm : Commute (↑h2.unit⁻¹ : A) (g - 1) :=
    (show Commute (↑h2.unit : A) (g - 1) by
      rw [Commute, SemiconjBy, h2.unit_spec, two_mul, mul_two]).units_inv_left
  obtain ⟨m, hm⟩ := hg
  have hn : IsNilpotent ((↑h2.unit⁻¹ : A) * (g - 1)) :=
    ⟨m, by rw [hcomm.mul_pow, hm, mul_zero]⟩
  have hfac : (1 + g : A) = 2 * (1 + (↑h2.unit⁻¹ : A) * (g - 1)) := by
    rw [mul_add, mul_one, ← mul_assoc, h2.mul_val_inv, one_mul, ← one_add_one_eq_two]
    abel
  have hx : IsUnit (1 + g) := hfac ▸ h2.mul hn.isUnit_one_add
  refine ⟨hn, hx, hx.mul_right_inj.mp ?_⟩
  rw [hx.mul_val_inv, hfac, mul_assoc, ← mul_assoc (1 + _), hn.isUnit_one_add.mul_val_inv,
    one_mul, h2.mul_val_inv]

/-- In any associative ring with `IsUnit (2 : A)`, `1 + g` is a unit whenever `g - 1` is
nilpotent. -/
theorem isUnit_one_add_of_isNilpotent (h2 : IsUnit (2 : A)) {g : A} (hg : IsNilpotent (g - 1)) :
    IsUnit (1 + g) :=
  (inv_one_add_eq_mul_inv_two h2 hg).choose_spec.choose

/-- The ring-level Cayley transform `x ↦ (1 - x) * (1 + x)⁻¹` on any element `x` of an
associative ring for which `1 + x` is a unit. -/
noncomputable def cayley {x : A} (hx : IsUnit (1 + x)) : A :=
  (1 - x) * ↑hx.unit⁻¹

theorem cayley_eq_neg_inv_mul {x : A} (hx : IsUnit (1 + x)) :
    cayley hx = (↑(-hx.unit⁻¹) : A) * (x - 1) ∧
      Commute (↑(-hx.unit⁻¹) : A) (x - 1) := by
  have hcomm_inv : Commute (↑hx.unit⁻¹ : A) (x - 1) :=
    (show Commute (x - 1) (↑hx.unit : A) by
      rw [Commute, SemiconjBy, hx.unit_spec]; noncomm_ring).units_inv_right.symm
  refine ⟨?_, by simpa only [Units.val_neg] using hcomm_inv.neg_left⟩
  rw [cayley, Units.val_neg, neg_mul, hcomm_inv.eq, ← neg_mul]
  congr 1
  noncomm_ring

theorem cayley_mul_one_add {x : A} (hx : IsUnit (1 + x)) :
    cayley hx * (1 + x) = 1 - x := by
  rw [cayley, mul_assoc, hx.val_inv_mul, mul_one]

theorem one_add_mul_cayley {x : A} (hx : IsUnit (1 + x)) :
    (1 + x) * cayley hx = 1 - x := by
  obtain ⟨heq, _⟩ := cayley_eq_neg_inv_mul hx
  rw [heq, Units.val_neg, neg_mul, mul_neg, ← mul_assoc, hx.mul_val_inv, one_mul, neg_sub]

theorem cayley_pow_eq {x : A} (hx : IsUnit (1 + x)) (k : ℕ) :
    cayley hx ^ k = (-(↑hx.unit⁻¹ : A)) ^ k * (x - 1) ^ k := by
  obtain ⟨heq, hcomm⟩ := cayley_eq_neg_inv_mul hx
  rw [heq, hcomm.mul_pow, Units.val_neg]

theorem cayley_pow_eq_zero_iff {x : A} (hx : IsUnit (1 + x)) (k : ℕ) :
    cayley hx ^ k = 0 ↔ (x - 1) ^ k = 0 := by
  rw [cayley_pow_eq, ← Units.val_neg, ← Units.val_pow_eq_pow_val]
  exact ((-hx.unit⁻¹) ^ k).isUnit.mul_right_eq_zero

theorem isNilpotent_cayley_iff {x : A} (hx : IsUnit (1 + x)) :
    IsNilpotent (cayley hx) ↔ IsNilpotent (x - 1) :=
  exists_congr fun k => cayley_pow_eq_zero_iff hx k

theorem one_add_cayley {x : A} (hx : IsUnit (1 + x)) :
    1 + cayley hx = 2 * ↑hx.unit⁻¹ := by
  have h : (1 + cayley hx) * (1 + x) = 2 := by
    rw [add_mul, one_mul, cayley_mul_one_add, ← one_add_one_eq_two]
    abel
  exact hx.mul_left_inj.mp (by rw [mul_assoc, hx.val_inv_mul, mul_one, h])

theorem isUnit_one_add_cayley (h2 : IsUnit (2 : A)) {x : A} (hx : IsUnit (1 + x)) :
    IsUnit (1 + cayley hx) := by
  rw [one_add_cayley]
  exact h2.mul hx.unit⁻¹.isUnit

/-- The ring-level Cayley transform is an involution on `{x : A | IsUnit (1 + x)}`, requiring
neither `IsUnit (2 : A)` nor nilpotency. -/
theorem cayley_cayley {x : A} (hx : IsUnit (1 + x)) (hc : IsUnit (1 + cayley hx)) :
    cayley hc = x := by
  have h2 : 1 - cayley hx = x * (1 + cayley hx) := hx.mul_left_inj.mp <| by
    rw [sub_mul, one_mul, cayley_mul_one_add, mul_assoc, add_mul, one_mul, cayley_mul_one_add]
    noncomm_ring
  rw [cayley, h2, mul_assoc, hc.mul_val_inv, mul_one]

end RingCayley

/-! ### 2. Endomorphisms, `BottomLayer`, Submodule Invariance, and Sesquilinear Skew-Adjointness -/

/-- Lifting `IsUnit (n : R)` to `IsUnit (n : Module.End R M)` for any natural number `n` over an
arbitrary `[Semiring R]` and `[AddCommMonoid M] [Module R M]`. -/
theorem Module.End.isUnit_natCast {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    {n : ℕ} (hn : IsUnit (n : R)) : IsUnit (n : Module.End R M) := by
  have hcomm : ∀ r : R, (↑hn.unit⁻¹ : R) * r = r * (↑hn.unit⁻¹ : R) := fun r =>
    (show Commute (↑hn.unit : R) r by
      rw [Commute, SemiconjBy, hn.unit_spec]; exact Nat.cast_comm n r).units_inv_left.eq
  have hnv : ∀ v : M, (n : Module.End R M) v = (n : R) • v := fun v => by
    rw [← nsmul_one, LinearMap.smul_apply, Module.End.one_apply, Nat.cast_smul_eq_nsmul]
  let inv : Module.End R M :=
    { toFun := fun v => (↑hn.unit⁻¹ : R) • v
      map_add' := fun x y => smul_add _ x y
      map_smul' := fun r x => by simp only [RingHom.id_apply, smul_smul, hcomm r] }
  exact ⟨⟨(n : Module.End R M), inv,
    LinearMap.ext fun v => by simp [inv, hnv, smul_smul],
    LinearMap.ext fun v => by simp [inv, hnv, smul_smul]⟩, rfl⟩

/-- Monotonicity of local nilpotency: if `(N ^ d) x = 0` and `d ≤ m`, then `(N ^ m) x = 0`. -/
theorem Module.End.pow_apply_eq_zero_of_le {R M : Type*} [Semiring R] [AddCommMonoid M]
    [Module R M] {N : Module.End R M} {d m : ℕ} (hdm : d ≤ m) {x : M} (hx : (N ^ d) x = 0) :
    (N ^ m) x = 0 := by
  rw [← Nat.sub_add_cancel hdm, pow_add, Module.End.mul_apply, hx, map_zero]

section RingEnd

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]

/-- Ring-level linear intertwining for the Cayley transform: any linear map `f : M →ₗ[R] M'`
intertwining `g` and `g'` intertwines `cayley hx` and `cayley hx'` (with zero nilpotency or
`IsUnit (2 : R)` hypotheses). -/
theorem Module.End.comp_cayley_eq_cayley_comp {M' : Type*} [AddCommGroup M'] [Module R M']
    {g : Module.End R M} {g' : Module.End R M'} (hx : IsUnit (1 + g)) (hx' : IsUnit (1 + g'))
    {f : M →ₗ[R] M'} (hf : f ∘ₗ g = g' ∘ₗ f) : f ∘ₗ cayley hx = cayley hx' ∘ₗ f := by
  have hmul : (1 + g') ∘ₗ (f ∘ₗ cayley hx) = (1 + g') ∘ₗ (cayley hx' ∘ₗ f) := by
    have h1 : (1 + g') ∘ₗ f = f ∘ₗ (1 + g) := by
      simp [LinearMap.add_comp, LinearMap.comp_add, Module.End.one_eq_id, hf]
    have h2 : (1 - g') ∘ₗ f = f ∘ₗ (1 - g) := by
      simp [LinearMap.sub_comp, LinearMap.comp_sub, Module.End.one_eq_id, hf]
    rw [← LinearMap.comp_assoc, h1, LinearMap.comp_assoc, ← Module.End.mul_eq_comp,
      one_add_mul_cayley hx, ← h2, ← one_add_mul_cayley hx', Module.End.mul_eq_comp,
      LinearMap.comp_assoc]
  refine LinearMap.ext fun x => ?_
  simpa only [LinearMap.comp_apply, ← Module.End.mul_apply, ← mul_assoc, hx'.val_inv_mul,
    one_mul, Module.End.one_apply] using
    congrArg (↑hx'.unit⁻¹ : Module.End R M') (LinearMap.congr_fun hmul x)

/-- Canonical ring-level bottom-layer equivalence
`BottomLayer (cayley hx) k ≃ₗ[R] BottomLayer (x - 1) k` for any `x : Module.End R M` with
`IsUnit (1 + x)`, requiring neither `IsUnit (2 : R)` nor nilpotency. -/
noncomputable def Module.End.cayley_bottomLayerEquiv {x : Module.End R M} (hx : IsUnit (1 + x))
    (k : ℕ) : Module.End.BottomLayer (cayley hx) k ≃ₗ[R] Module.End.BottomLayer (x - 1) k :=
  have h := cayley_eq_neg_inv_mul hx
  (Submodule.subquotientEquivOfEq (by rw [h.1]) (by rw [h.1])).trans
    (Module.End.BottomLayer.mulUnitEquiv (u := -hx.unit⁻¹) h.2 k)

/-- Any submodule invariant under a nilpotent endomorphism `A` is invariant under `(1 + A)⁻¹` for
any unit witness `hu : IsUnit (1 + A)`. -/
theorem Submodule.map_inv_one_add_le {A : Module.End R M} (hA : IsNilpotent A)
    (hu : IsUnit (1 + A)) {U : Submodule R M} (hU : U.map A ≤ U) :
    U.map (↑hu.unit⁻¹ : Module.End R M) ≤ U := by
  obtain ⟨m, hm⟩ := hA
  rw [inv_one_add_eq_geom_sum hm hu]
  have hpow : ∀ j : ℕ, U.map ((-A) ^ j) ≤ U := fun j => by
    induction j with
    | zero => simp [Module.End.one_eq_id]
    | succ j ih =>
      rintro _ ⟨x, hx, rfl⟩
      rw [pow_succ', Module.End.mul_apply, LinearMap.neg_apply]
      exact U.neg_mem (hU ⟨_, ih ⟨x, hx, rfl⟩, rfl⟩)
  rintro _ ⟨x, hx, rfl⟩
  rw [LinearMap.sum_apply]
  exact U.sum_mem fun j _ => hpow j ⟨x, hx, rfl⟩

/-- Over any associative ring `[Ring R]` with `IsUnit (2 : R)`, a submodule `U` is invariant under
a unipotent endomorphism `g` (`IsNilpotent (g - 1)`) iff `U` is invariant under `cayley hx`. -/
theorem submodule_map_le_iff_cayley (h2 : IsUnit (2 : R)) {g : Module.End R M}
    (hg : IsNilpotent (g - 1)) (hx : IsUnit (1 + g)) (U : Submodule R M) :
    U.map g ≤ U ↔ U.map (cayley hx) ≤ U := by
  constructor
  · intro hU
    have h2E : IsUnit (2 : Module.End R M) := by
      simpa using Module.End.isUnit_natCast (M := M) (n := 2) (by simpa using h2)
    have hU2 : U.map (↑h2E.unit⁻¹ : Module.End R M) ≤ U := by
      rintro _ ⟨x, hxU, rfl⟩
      have hmul : (2 : R) • ((↑h2E.unit⁻¹ : Module.End R M) x) = x := by
        simpa only [Module.End.mul_apply, Module.End.one_apply, ← one_add_one_eq_two,
          LinearMap.add_apply, add_smul, one_smul] using LinearMap.congr_fun h2E.mul_val_inv x
      rw [show (↑h2E.unit⁻¹ : Module.End R M) x = (↑h2.unit⁻¹ : R) • x by
        rw [← one_smul R ((↑h2E.unit⁻¹ : Module.End R M) x), ← h2.val_inv_mul, mul_smul, hmul]]
      exact U.smul_mem _ hxU
    obtain ⟨hnil, _, hfac⟩ := inv_one_add_eq_mul_inv_two h2E hg
    have hU' : U.map ((↑h2E.unit⁻¹ : Module.End R M) * (g - 1)) ≤ U := by
      rintro _ ⟨x, hxU, rfl⟩
      exact hU2 ⟨_, U.sub_mem (hU ⟨x, hxU, rfl⟩) hxU, rfl⟩
    rintro _ ⟨x, hxU, rfl⟩
    rw [cayley, Module.End.mul_apply, hfac, Module.End.mul_apply]
    have hx1 := Submodule.map_inv_one_add_le hnil hnil.isUnit_one_add hU'
      ⟨_, hU2 ⟨x, hxU, rfl⟩, rfl⟩
    exact U.sub_mem hx1 (hU ⟨_, hx1, rfl⟩)
  · intro hU
    have hN : IsNilpotent (cayley hx) := (isNilpotent_cayley_iff hx).mpr hg
    have hc : IsUnit (1 + cayley hx) := hN.isUnit_one_add
    rintro _ ⟨x, hxU, rfl⟩
    rw [← cayley_cayley hx hc, cayley, Module.End.mul_apply]
    have hx1 := Submodule.map_inv_one_add_le hN hc hU ⟨x, hxU, rfl⟩
    exact U.sub_mem hx1 (hU ⟨_, hx1, rfl⟩)

end RingEnd

section RectangularSesquilinear

variable {R M₁ M₂ P : Type*} [CommRing R] [AddCommGroup M₁] [Module R M₁]
  [AddCommGroup M₂] [Module R M₂] [AddCommGroup P] [Module R P] {I : R →+* R}

/-- Rectangular sesquilinear skew-adjointness characterization of the Cayley transform: for any
sesquilinear pairing `B : M₁ →ₗ[R] M₂ →ₛₗ[I] P` and any endomorphisms `x₁, x₂` with `1 + x₁` and
`1 + x₂` units, `(cayley hx₁, -cayley hx₂)` intertwines `B` iff `B (x₁ u) (x₂ v) = B u v` for all
`u, v` (requiring `IsUnit (2 : Module.End R M₁)` and no nilpotency; for `M₁ = M₂`, the left-hand
side is definitionally `LinearMap.IsAdjointPair B B (cayley hx₁) (-cayley hx₂)`). -/
theorem cayley_isAdjointPair_neg_iff {B : M₁ →ₗ[R] M₂ →ₛₗ[I] P}
    (h2 : IsUnit (2 : Module.End R M₁)) {x₁ : Module.End R M₁} {x₂ : Module.End R M₂}
    (hx₁ : IsUnit (1 + x₁)) (hx₂ : IsUnit (1 + x₂)) :
    (∀ u v, B (cayley hx₁ u) v = B u ((-cayley hx₂ : Module.End R M₂) v)) ↔
      ∀ u v, B (x₁ u) (x₂ v) = B u v := by
  constructor
  · intro hadj u v
    let u' : M₁ := (↑h2.unit⁻¹ : Module.End R M₁) u
    have hu : u' + u' = u := by
      simpa only [u', Module.End.mul_apply, Module.End.one_apply, ← one_add_one_eq_two,
        LinearMap.add_apply] using LinearMap.congr_fun h2.mul_val_inv u
    have h := hadj ((1 + x₁) u') ((1 + x₂) v)
    simp only [LinearMap.neg_apply, ← Module.End.mul_apply, cayley_mul_one_add] at h
    simp only [LinearMap.add_apply, LinearMap.sub_apply, Module.End.one_apply, map_add, map_sub,
      map_neg] at h
    have hdiff : B (x₁ u') (x₂ v) + B (x₁ u') (x₂ v) = B u' v + B u' v := by
      rw [← sub_eq_zero]
      calc (B (x₁ u') (x₂ v) + B (x₁ u') (x₂ v)) - (B u' v + B u' v)
          = -(((B u' v - B (x₁ u') v) + (B u' (x₂ v) - B (x₁ u') (x₂ v))) -
              (-(B u' v + B (x₁ u') v - (B u' (x₂ v) + B (x₁ u') (x₂ v))))) := by abel
        _ = 0 := by rw [sub_eq_zero.mpr h, neg_zero]
    simpa only [← hu, map_add, LinearMap.add_apply] using hdiff
  · intro hinv a b
    let u : M₁ := (↑hx₁.unit⁻¹ : Module.End R M₁) a
    let v : M₂ := (↑hx₂.unit⁻¹ : Module.End R M₂) b
    have ha : a = u + x₁ u := by
      simpa only [u, Module.End.mul_apply, Module.End.one_apply, LinearMap.add_apply] using
        (LinearMap.congr_fun hx₁.mul_val_inv a).symm
    have hb : b = v + x₂ v := by
      simpa only [v, Module.End.mul_apply, Module.End.one_apply, LinearMap.add_apply] using
        (LinearMap.congr_fun hx₂.mul_val_inv b).symm
    change B (u - x₁ u) b = B a (-(v - x₂ v))
    rw [ha, hb]
    simp only [map_add, map_sub, map_neg, LinearMap.add_apply, LinearMap.sub_apply, hinv]
    abel

end RectangularSesquilinear

/-! ### 3. Skew-Adjoint Power Identities and Unified `ε`-Symmetric Isotropization -/

section SkewAdjointPowers

variable {R M P : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup P] [Module R P] {N : Module.End R M}

section SesquilinearSkew

variable {I : R →+* R} {B : M →ₗ[R] M →ₛₗ[I] P}
  (h : LinearMap.IsAdjointPair B B N (-N : Module.End R M))
include h

theorem LinearMap.IsAdjointPair.skew_pow_apply (a b : ℕ) (x y : M) :
    B ((N ^ a) x) ((N ^ b) y) = (-1 : R) ^ a • B x ((N ^ (a + b)) y) := by
  rw [h.pow a x ((N ^ b) y), ← neg_one_smul R N, smul_pow, LinearMap.smul_apply,
    ← Module.End.mul_apply, ← pow_add, map_smulₛₗ, map_pow, map_neg, map_one]

theorem LinearMap.IsAdjointPair.skew_pow_right_apply (a b : ℕ) (x y : M) :
    B ((N ^ a) x) ((N ^ b) y) = (-1 : R) ^ b • B ((N ^ (a + b)) x) y := by
  have h1 := h.skew_pow_apply (a + b) 0 x y
  simp only [add_zero, pow_zero, Module.End.one_apply] at h1
  rw [h1, smul_smul, h.skew_pow_apply a b x y]
  congr 1
  rw [pow_add, mul_left_comm, ← mul_pow, neg_one_mul, neg_neg, one_pow, mul_one]

end SesquilinearSkew

section SkewSwap

variable {B : M →ₗ[R] M →ₗ[R] P} {ε : R} (hB : B.flip = ε • B)
  (h : LinearMap.IsAdjointPair B B N (-N : Module.End R M))
include hB h

theorem LinearMap.IsAdjointPair.skew_swap_pow (k : ℕ) (x y : M) :
    B ((N ^ k) y) x = ((-1 : R) ^ k * ε) • B ((N ^ k) x) y := by
  have hflip : ∀ u v, B v u = ε • B u v := fun u v => by
    simpa [LinearMap.flip_apply, LinearMap.smul_apply] using
      LinearMap.congr_fun (LinearMap.congr_fun hB u) v
  have h0 := h.skew_pow_apply k 0 y x
  simp only [add_zero, pow_zero, Module.End.one_apply] at h0
  rw [h0, hflip, smul_smul]

theorem LinearMap.IsAdjointPair.skew_pow_self_eq_zero (h2 : ∀ z : P, z + z = 0 → z = 0)
    {k : ℕ} (hk : (-1 : R) ^ k * ε = -1) (x : M) :
    B ((N ^ k) x) x = 0 := by
  apply h2
  have hswap := h.skew_swap_pow hB k x x
  rw [hk, neg_one_smul] at hswap
  exact add_eq_zero_iff_eq_neg.mpr hswap

end SkewSwap

end SkewAdjointPowers

section Isotropization

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  {B : LinearMap.BilinForm R M} {N : Module.End R M}
  (hskew : LinearMap.IsAdjointPair B B N (-N : Module.End R M)) {d : ℕ} (hd_pos : 0 < d)
include hskew hd_pos

/-- Anti-diagonalization of a skew-adjoint chain pair `(v, w)` given only local nilpotency
`(N ^ d) w = 0`, unit top pairing, and full self-isotropy of `w` (no `IsUnit (2 : R)`, symmetry
of `B`, or `(N ^ d) v = 0`), while retaining `(N ^ d) w' = 0`. -/
theorem LinearMap.BilinForm.antidiagonalize_of_isotropic
    {v w : M} (hw_pow : (N ^ d) w = 0) (hu : IsUnit (B ((N ^ (d - 1)) v) w))
    (hw : ∀ k, B ((N ^ k) w) w = 0) :
    ∃ w' : M, (N ^ d) w' = 0 ∧
      B ((N ^ (d - 1)) v) w' = 1 ∧
      (∀ k, B ((N ^ k) w') w' = 0) ∧
      (∀ k, k ≠ d - 1 → B ((N ^ k) v) w' = 0) := by
  have hstep : ∀ j ≤ d - 1, ∃ w₁ : M, (N ^ d) w₁ = 0 ∧
      B ((N ^ (d - 1)) v) w₁ = 1 ∧
      (∀ k, B ((N ^ k) w₁) w₁ = 0) ∧
      (∀ s, d - 1 - j ≤ s → s < d - 1 → B ((N ^ s) v) w₁ = 0) := by
    intro j
    induction j with
    | zero =>
      exact fun _ => ⟨(↑hu.unit⁻¹ : R) • w, by simp [map_smul, hw_pow],
        by simp only [map_smul, smul_eq_mul, hu.val_inv_mul],
        fun k => by simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, hw k, mul_zero],
        fun _ h1 h2 => by omega⟩
    | succ j ih =>
      intro hj
      obtain ⟨w₁, hw₁_pow, hpair₁, hw₁_iso, hcross₁⟩ := ih (Nat.le_of_succ_le hj)
      let c : R := -((-1 : R) ^ (j + 1) * B ((N ^ (d - 1 - (j + 1))) v) w₁)
      let w₂ : M := w₁ + c • (N ^ (j + 1)) w₁
      refine ⟨w₂, ?_, ?_, fun k => ?_, fun s hs hlt => ?_⟩
      · simp only [w₂, map_add, map_smul, hw₁_pow, zero_add, ← Module.End.mul_apply, ← pow_add]
        rw [Module.End.pow_apply_eq_zero_of_le (by omega) hw₁_pow, smul_zero]
      · simp only [w₂, map_add, map_smul, smul_eq_mul, hpair₁]
        rw [hskew.skew_pow_apply (d - 1) (j + 1) v w₁,
          Module.End.pow_apply_eq_zero_of_le (by omega) hw₁_pow, map_zero, smul_zero, mul_zero,
          add_zero]
      · simp only [w₂, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
          ← Module.End.mul_apply, ← pow_add, hskew.skew_pow_right_apply, hw₁_iso, mul_zero,
          add_zero]
      · simp only [w₂, map_add, map_smul, smul_eq_mul]
        rcases eq_or_lt_of_le hs with rfl | hs_gt
        · rw [hskew.skew_pow_right_apply, show d - 1 - (j + 1) + (j + 1) = d - 1 by omega,
            hpair₁, smul_eq_mul, mul_one]
          have hsq : (-1 : R) ^ (j + 1) * (-1 : R) ^ (j + 1) = 1 := by
            rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
          dsimp only [c]
          linear_combination -(B ((N ^ (d - 1 - (j + 1))) v) w₁) * hsq
        · rw [hcross₁ s (by omega) hlt, zero_add, hskew.skew_pow_apply s (j + 1) v w₁,
            Module.End.pow_apply_eq_zero_of_le (by omega) hw₁_pow, map_zero, smul_zero, mul_zero]
  obtain ⟨w', hw'_pow, hpair', hw'_iso, hcross'⟩ := hstep (d - 1) le_rfl
  refine ⟨w', hw'_pow, hpair', hw'_iso, fun k hk => ?_⟩
  rcases lt_or_gt_of_ne hk with hlt | hgt
  · exact hcross' k (by omega) hlt
  · have h0 := hskew.skew_pow_apply k 0 v w'
    simp only [add_zero, pow_zero, Module.End.one_apply] at h0
    rw [h0, Module.End.pow_apply_eq_zero_of_le (by omega) hw'_pow, map_zero, smul_zero]

section SymmetricOrSkew

variable (h2 : IsUnit (2 : R)) (hB : B.flip = (-1 : R) ^ d • B)
  {v w : M} (hv : (N ^ d) v = 0) (hw : (N ^ d) w = 0)
  (hu : IsUnit (B ((N ^ (d - 1)) v) w))
include h2 hB hv hw hu

/-- Unified `ε`-symmetric local-nilpotent isotropization of the first vector in a hyperbolic chain
pair of length `d` (`0 < d`, `B.flip = (-1 : R) ^ d • B`), covering symmetric even-`d` and
skew-symmetric odd-`d` blocks (including `d = 1` symplectic pairs), retaining `(N ^ d) v' = 0`. -/
theorem LinearMap.BilinForm.isotropize_first :
    ∃ v' : M, (N ^ d) v' = 0 ∧
      B ((N ^ (d - 1)) v') w = B ((N ^ (d - 1)) v) w ∧
      ∀ k, B ((N ^ k) v') v' = 0 := by
  have h2_zero : ∀ z : R, z + z = 0 → z = 0 := fun z hz =>
    h2.mul_right_eq_zero.mp (by rwa [two_mul])
  have hstep : ∀ j ≤ d, ∃ v₁ : M, (N ^ d) v₁ = 0 ∧
      B ((N ^ (d - 1)) v₁) w = B ((N ^ (d - 1)) v) w ∧
      ∀ s, d - j ≤ s → B ((N ^ s) v₁) v₁ = 0 := by
    intro j
    induction j with
    | zero =>
      exact fun _ => ⟨v, hv, rfl, fun s hs => by
        rw [Module.End.pow_apply_eq_zero_of_le (by omega) hv, map_zero, LinearMap.zero_apply]⟩
    | succ j ih =>
      intro hj
      obtain ⟨v₁, hv₁, hpair₁, hiso₁⟩ := ih (Nat.le_of_succ_le hj)
      rcases Nat.even_or_odd j with ⟨m, hm⟩ | ⟨m, hm⟩
      · refine ⟨v₁, hv₁, hpair₁, fun s hs => ?_⟩
        rcases eq_or_lt_of_le hs with rfl | hlt
        · exact hskew.skew_pow_self_eq_zero hB h2_zero (by
            rw [← pow_add, show d - (j + 1) + d = 2 * (d - (j + 1) + m) + 1 by omega]
            exact Odd.neg_one_pow ⟨d - (j + 1) + m, rfl⟩) v₁
        · exact hiso₁ s (by omega)
      · let c : R := (↑h2.unit⁻¹ : R) * (↑hu.unit⁻¹ : R) * B ((N ^ (d - (j + 1))) v₁) v₁
        let v₂ : M := v₁ + c • (N ^ j) w
        refine ⟨v₂, ?_, ?_, fun s hs => ?_⟩
        · simp only [v₂, map_add, map_smul, hv₁, zero_add, ← Module.End.mul_apply, ← pow_add]
          rw [Module.End.pow_apply_eq_zero_of_le (by omega) hw, smul_zero]
        · simp only [v₂, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
            ← Module.End.mul_apply, ← pow_add, hpair₁]
          rw [Module.End.pow_apply_eq_zero_of_le (by omega) hw, map_zero, LinearMap.zero_apply,
            mul_zero, add_zero]
        · have hw_kill : B ((N ^ (s + j)) w) ((N ^ j) w) = 0 := by
            rw [hskew.skew_pow_right_apply, Module.End.pow_apply_eq_zero_of_le (by omega) hw,
              map_zero, LinearMap.zero_apply, smul_zero]
          have hexp : B ((N ^ s) v₂) v₂ = B ((N ^ s) v₁) v₁ +
              c * B ((N ^ s) v₁) ((N ^ j) w) + c * B ((N ^ (s + j)) w) v₁ := by
            simp only [v₂, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
              smul_eq_mul, ← Module.End.mul_apply, ← pow_add, hw_kill, mul_zero, add_zero]
            ring
          rw [hexp, hskew.skew_pow_right_apply s j v₁ w, hskew.skew_swap_pow hB (s + j) v₁ w]
          rcases eq_or_lt_of_le hs with rfl | hlt
          · have hneg_d : (-1 : R) ^ (d - 1) * (-1 : R) ^ d = -1 := by
              rw [← pow_add, show d - 1 + d = 2 * (d - 1) + 1 by omega]
              exact Odd.neg_one_pow ⟨d - 1, rfl⟩
            rw [show d - (j + 1) + j = d - 1 by omega, hpair₁, Odd.neg_one_pow ⟨m, hm⟩, hneg_d]
            simp only [smul_eq_mul, neg_one_mul]
            dsimp only [c]
            linear_combination
              -((B ((N ^ (d - 1)) v) w * ↑hu.unit⁻¹) * B ((N ^ (d - (j + 1))) v₁) v₁) *
                  h2.mul_val_inv -
                B ((N ^ (d - (j + 1))) v₁) v₁ * hu.mul_val_inv
          · rw [hiso₁ s (by omega), Module.End.pow_apply_eq_zero_of_le (by omega) hv₁]
            simp only [map_zero, LinearMap.zero_apply, smul_zero, mul_zero, add_zero]
  obtain ⟨v', hv', hpair', hiso'⟩ := hstep d le_rfl
  exact ⟨v', hv', hpair', fun k => hiso' k (by omega)⟩

/-- Unified `ε`-symmetric local-nilpotent hyperbolic pair isotropization and anti-diagonalization
for `0 < d` with `B.flip = (-1 : R) ^ d • B`, retaining `(N ^ d) v' = 0` and `(N ^ d) w' = 0`. -/
theorem LinearMap.BilinForm.isotropize_pair :
    ∃ v' w' : M, (N ^ d) v' = 0 ∧ (N ^ d) w' = 0 ∧
      B ((N ^ (d - 1)) v') w' = 1 ∧
      (∀ k, B ((N ^ k) v') v' = 0) ∧
      (∀ k, B ((N ^ k) w') w' = 0) ∧
      (∀ k, k ≠ d - 1 → B ((N ^ k) v') w' = 0) := by
  have hu_sign : IsUnit ((-1 : R) ^ (d - 1) * (-1 : R) ^ d) :=
    (isUnit_one.neg.pow _).mul (isUnit_one.neg.pow _)
  obtain ⟨v', hv'_pow, hv'_pair, hv'_iso⟩ := isotropize_first hskew hd_pos h2 hB hv hw hu
  have hu_swap : IsUnit (B ((N ^ (d - 1)) w) v') := by
    rw [hskew.skew_swap_pow hB (d - 1) v' w, smul_eq_mul, hv'_pair]
    exact hu_sign.mul hu
  obtain ⟨w₁, hw₁_pow, hw₁_pair, hw₁_iso⟩ :=
    isotropize_first hskew hd_pos h2 hB hw hv'_pow hu_swap
  have hu₁ : IsUnit (B ((N ^ (d - 1)) v') w₁) := by
    rw [hskew.skew_swap_pow hB (d - 1) w₁ v', smul_eq_mul, hw₁_pair]
    exact hu_sign.mul hu_swap
  obtain ⟨w', hw'_pow, hw'_pair, hw'_iso, hw'_cross⟩ :=
    antidiagonalize_of_isotropic hskew hd_pos hw₁_pow hu₁ hw₁_iso
  exact ⟨v', w', hv'_pow, hw'_pow, hw'_pair, hv'_iso, hw'_iso, hw'_cross⟩

end SymmetricOrSkew

end Isotropization
