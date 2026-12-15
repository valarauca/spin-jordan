/-
Copyright (c) 2026 Spin-Jordan Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Algebra.Module.Submodule.Ker
import Mathlib.Algebra.Module.Submodule.Lattice
import Mathlib.Algebra.Module.Submodule.Range
import Mathlib.LinearAlgebra.Pi
import Mathlib.Order.ModularLattice

/-!
# Endomorphism Iteration, Semilinear Intertwining, and Stabilization

This file establishes order-free sequence stabilization (`Function.iterate_eq_of_succ_eq`),
semilinear power-intertwining without `RingHomSurjective`, and kernel/range stabilization
for module endomorphisms over arbitrary `[Semiring R] [AddCommMonoid M]`.

## Main results

* `Function.iterate_eq_of_succ_eq`: fixed-point stabilization for any recursively defined
  sequence `u (n + 1) = f (u n)`.
* `Module.End.symm_comp_eq_comp_symm`: intertwining inversion for two semilinear equivalences.
* `LinearEquiv.ofFunctorComp`: functorial `LinearEquiv` constructor over arbitrary `[Semiring R]`.
* `Module.End.intertwine_of_conj_eq`, `Module.End.pow_eq_zero_of_equiv`, `Module.End.piMap_pow`,
  `Module.End.intertwine_sub_one_iff`: basic equivariance, power-nilpotency, and shift-intertwining
  identities.
* `Module.End.comp_pow_eq_pow_comp`, `Module.End.mapsTo_ker_pow`,
  `Module.End.mapsTo_range_pow`: semilinear intertwining invariance of kernels and ranges.
* `Module.End.ker_pow_succ`, `Module.End.range_pow_eq_of_range_pow_succ_eq`,
  `Module.End.ker_pow_eq_of_ker_pow_succ_eq`: kernel and range stabilization over arbitrary
  semirings and additive commutative monoids.
-/

theorem Function.iterate_eq_of_succ_eq {α : Type*} (f : α → α) {u : ℕ → α}
    (hstep : ∀ n, u (n + 1) = f (u n)) {k m : ℕ} (h : u (k + 1) = u k) (hm : k ≤ m) :
    u m = u k := by
  induction m, hm using Nat.le_induction with
  | base => rfl
  | succ m _ ih => rw [hstep, ih, ← hstep, h]

namespace Module.End

section SemiringIntertwining

variable {R R' M M' : Type*} [Semiring R] [Semiring R'] [AddCommMonoid M] [AddCommMonoid M']
  [Module R M] [Module R' M'] {σ : R →+* R'} {N : Module.End R M} {N' : Module.End R' M'}

theorem symm_comp_eq_comp_symm {M₁ M₂ M₁' M₂' : Type*}
    [AddCommMonoid M₁] [Module R M₁] [AddCommMonoid M₂] [Module R M₂]
    [AddCommMonoid M₁'] [Module R' M₁'] [AddCommMonoid M₂'] [Module R' M₂']
    {σ' : R' →+* R} [RingHomInvPair σ σ'] [RingHomInvPair σ' σ]
    {e₁ : M₁ ≃ₛₗ[σ] M₁'} {e₂ : M₂ ≃ₛₗ[σ] M₂'} {f : M₁ →ₗ[R] M₂} {g : M₁' →ₗ[R'] M₂'}
    (h : e₂.toLinearMap ∘ₛₗ f = g ∘ₛₗ e₁.toLinearMap) :
    e₂.symm.toLinearMap ∘ₛₗ g = f ∘ₛₗ e₁.symm.toLinearMap := by
  ext x
  apply e₂.injective
  simpa using (LinearMap.congr_fun h (e₁.symm x)).symm

theorem piMap_pow {ι : Type*} {F : ι → Type*} [∀ i, AddCommMonoid (F i)] [∀ i, Module R (F i)]
    (f : ∀ i, Module.End R (F i)) :
    ∀ k, LinearMap.piMap f ^ k = LinearMap.piMap fun i => f i ^ k
  | 0 => LinearMap.ext fun _ => funext fun _ => rfl
  | k + 1 => by
    rw [pow_succ, piMap_pow f k]
    exact LinearMap.ext fun _ => funext fun _ => by simp [pow_succ]

theorem trans_intertwine {M'' : Type*} [AddCommMonoid M''] [Module R M''] [Module R M']
    {N₁ : Module.End R M} {N₂ : Module.End R M''} {N₃ : Module.End R M'}
    {e₁ : M ≃ₗ[R] M''} {e₂ : M'' ≃ₗ[R] M'}
    (h₁ : e₁.toLinearMap ∘ₗ N₁ = N₂ ∘ₗ e₁.toLinearMap)
    (h₂ : e₂.toLinearMap ∘ₗ N₂ = N₃ ∘ₗ e₂.toLinearMap) :
    (e₁.trans e₂).toLinearMap ∘ₗ N₁ = N₃ ∘ₗ (e₁.trans e₂).toLinearMap := by
  change (e₂.toLinearMap ∘ₗ e₁.toLinearMap) ∘ₗ N₁ = N₃ ∘ₗ (e₂.toLinearMap ∘ₗ e₁.toLinearMap)
  rw [LinearMap.comp_assoc, h₁, ← LinearMap.comp_assoc, h₂, LinearMap.comp_assoc]

section Map

variable {T : M →ₛₗ[σ] M'} (hT : T ∘ₛₗ N = N' ∘ₛₗ T)
include hT

theorem comp_pow_eq_pow_comp (n : ℕ) : T ∘ₛₗ (N ^ n) = (N' ^ n) ∘ₛₗ T := by
  induction n with
  | zero => ext; simp
  | succ n ih =>
    ext x
    have h1 := LinearMap.congr_fun ih (N x)
    have h2 := LinearMap.congr_fun hT x
    simp only [LinearMap.comp_apply] at h1 h2
    simpa [pow_succ, Module.End.mul_apply, h2] using h1

theorem mapsTo_ker_pow (n : ℕ) :
    Set.MapsTo T (LinearMap.ker (N ^ n)) (LinearMap.ker (N' ^ n)) := fun x hx => by
  rw [SetLike.mem_coe, LinearMap.mem_ker] at hx ⊢
  simpa [hx] using (LinearMap.congr_fun (comp_pow_eq_pow_comp hT n) x).symm

theorem mapsTo_range_pow (n : ℕ) :
    Set.MapsTo T (LinearMap.range (N ^ n)) (LinearMap.range (N' ^ n)) := by
  rintro _ ⟨x, rfl⟩
  exact ⟨T x, (LinearMap.congr_fun (comp_pow_eq_pow_comp hT n) x).symm⟩

theorem pow_eq_zero_of_surjective (hsurj : Function.Surjective T) {k : ℕ} (hN : N ^ k = 0) :
    N' ^ k = 0 :=
  LinearMap.ext fun v => by
    obtain ⟨u, rfl⟩ := hsurj v
    simpa [hN] using (LinearMap.congr_fun (comp_pow_eq_pow_comp hT k) u).symm

end Map

section Equiv

variable {σ' : R' →+* R} [RingHomInvPair σ σ'] [RingHomInvPair σ' σ] (e : M ≃ₛₗ[σ] M')

theorem pow_eq_zero_of_equiv {k : ℕ} (he : e.toLinearMap ∘ₛₗ N = N' ∘ₛₗ e.toLinearMap)
    (hN : N ^ k = 0) : N' ^ k = 0 :=
  pow_eq_zero_of_surjective he e.surjective hN

/-- Nilpotency transfers across any intertwining semilinear equivalence over `[Semiring R]`. -/
theorem isNilpotent_iff_of_equiv (he : e.toLinearMap ∘ₛₗ N = N' ∘ₛₗ e.toLinearMap) :
    IsNilpotent N ↔ IsNilpotent N' :=
  ⟨fun ⟨k, hk⟩ => ⟨k, pow_eq_zero_of_equiv e he hk⟩,
    fun ⟨k, hk⟩ => ⟨k, pow_eq_zero_of_equiv e.symm (symm_comp_eq_comp_symm he) hk⟩⟩

/-- Semilinear equivalence between submodules mapped into each other by `e` and `e.symm`. -/
def submoduleEquivOfMapsTo {S : Submodule R M} {S' : Submodule R' M'}
    (h₁ : Set.MapsTo e.toLinearMap S S') (h₂ : Set.MapsTo e.symm.toLinearMap S' S) :
    ↥S ≃ₛₗ[σ] ↥S' where
  toFun x := ⟨e x.1, h₁ x.2⟩
  invFun y := ⟨e.symm y.1, h₂ y.2⟩
  map_add' _ _ := Subtype.ext (map_add e _ _)
  map_smul' _ _ := Subtype.ext (map_smulₛₗ e _ _)
  left_inv x := Subtype.ext (e.symm_apply_apply x.1)
  right_inv y := Subtype.ext (e.apply_symm_apply y.1)

/-- Intertwining semilinear equivalence on `ker (N ^ n)`. -/
def kerPowEquiv (he : e.toLinearMap ∘ₛₗ N = N' ∘ₛₗ e.toLinearMap) (n : ℕ) :
    ↥(LinearMap.ker (N ^ n)) ≃ₛₗ[σ] ↥(LinearMap.ker (N' ^ n)) :=
  submoduleEquivOfMapsTo e (mapsTo_ker_pow he n) (mapsTo_ker_pow (symm_comp_eq_comp_symm he) n)

/-- Intertwining semilinear equivalence on `range (N ^ n)`. -/
def rangePowEquiv (he : e.toLinearMap ∘ₛₗ N = N' ∘ₛₗ e.toLinearMap) (n : ℕ) :
    ↥(LinearMap.range (N ^ n)) ≃ₛₗ[σ] ↥(LinearMap.range (N' ^ n)) :=
  submoduleEquivOfMapsTo e (mapsTo_range_pow he n) (mapsTo_range_pow (symm_comp_eq_comp_symm he) n)

/-- Intertwining semilinear equivalence on `ker N`. -/
def kerEquiv (he : e.toLinearMap ∘ₛₗ N = N' ∘ₛₗ e.toLinearMap) :
    ↥(LinearMap.ker N) ≃ₛₗ[σ] ↥(LinearMap.ker N') :=
  (LinearEquiv.ofEq _ _ (congrArg LinearMap.ker (pow_one N).symm)).trans
    ((kerPowEquiv e he 1).trans (LinearEquiv.ofEq _ _ (congrArg LinearMap.ker (pow_one N'))))

/-- Intertwining semilinear equivalence on `range N`. -/
def rangeEquiv (he : e.toLinearMap ∘ₛₗ N = N' ∘ₛₗ e.toLinearMap) :
    ↥(LinearMap.range N) ≃ₛₗ[σ] ↥(LinearMap.range N') :=
  (LinearEquiv.ofEq _ _ (congrArg LinearMap.range (pow_one N).symm)).trans
    ((rangePowEquiv e he 1).trans (LinearEquiv.ofEq _ _ (congrArg LinearMap.range (pow_one N'))))

end Equiv

theorem ker_pow_succ (N : Module.End R M) (n : ℕ) :
    LinearMap.ker (N ^ (n + 1)) = (LinearMap.ker (N ^ n)).comap N := by
  rw [pow_succ, Module.End.mul_eq_comp, LinearMap.ker_comp]

theorem range_pow_eq_of_range_pow_succ_eq (N : Module.End R M) {k m : ℕ}
    (h : LinearMap.range (N ^ (k + 1)) = LinearMap.range (N ^ k)) (hm : k ≤ m) :
    LinearMap.range (N ^ m) = LinearMap.range (N ^ k) :=
  Function.iterate_eq_of_succ_eq (Submodule.map N) (fun n => LinearMap.iterateRange_succ (n := n))
    h hm

theorem ker_pow_eq_of_ker_pow_succ_eq (N : Module.End R M) {k m : ℕ}
    (h : LinearMap.ker (N ^ (k + 1)) = LinearMap.ker (N ^ k)) (hm : k ≤ m) :
    LinearMap.ker (N ^ m) = LinearMap.ker (N ^ k) :=
  Function.iterate_eq_of_succ_eq (u := fun n => LinearMap.ker (N ^ n))
    (Submodule.comap N) (ker_pow_succ N) h hm

section CommUnit

variable {u : (Module.End R M)ˣ} {N : Module.End R M}
  (hu : (u : Module.End R M) * N = N * (u : Module.End R M))
include hu

theorem ker_mul_unit_pow (k : ℕ) :
    LinearMap.ker (((u : Module.End R M) * N) ^ k) = LinearMap.ker (N ^ k) := by
  rw [Commute.mul_pow hu k, ← Units.val_pow_eq_pow_val]
  ext x
  simp only [LinearMap.mem_ker, Module.End.mul_apply]
  exact ⟨fun h => by
      have h' := congrArg (↑(u ^ k)⁻¹ : Module.End R M) h
      simpa only [← Module.End.mul_apply, ← mul_assoc, Units.inv_mul, one_mul, map_zero] using h',
    fun h => by rw [h, map_zero]⟩

theorem range_mul_unit_pow (k : ℕ) :
    LinearMap.range (((u : Module.End R M) * N) ^ k) = LinearMap.range (N ^ k) := by
  rw [Commute.mul_pow hu k, (Commute.pow_pow hu k k).eq, ← Units.val_pow_eq_pow_val]
  ext y
  simp only [LinearMap.mem_range, Module.End.mul_apply]
  exact ⟨fun ⟨x, hx⟩ => ⟨(↑(u ^ k) : Module.End R M) x, hx⟩,
    fun ⟨x, hx⟩ => ⟨(↑(u ^ k)⁻¹ : Module.End R M) x, by
      simpa only [← Module.End.mul_apply, mul_assoc, Units.mul_inv, mul_one] using hx⟩⟩

end CommUnit

end SemiringIntertwining

theorem intertwine_of_conj_eq {R V W : Type*} [CommSemiring R] [AddCommMonoid V]
    [Module R V] [AddCommMonoid W] [Module R W] {e : V ≃ₗ[R] W} {A : Module.End R V}
    {B : Module.End R W} (h : e.conj A = B) : e.toLinearMap ∘ₗ A = B ∘ₗ e.toLinearMap :=
  LinearMap.ext fun v => by simpa using LinearMap.congr_fun h (e v)

section RingSubmoduleIdentities

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]

theorem intertwine_sub_one_iff {M₁ M₂ : Type*} [AddCommGroup M₁] [Module R M₁]
    [AddCommGroup M₂] [Module R M₂] {f : Module.End R M₁} {g : Module.End R M₂}
    {T : M₁ →ₗ[R] M₂} : T ∘ₗ (f - 1) = (g - 1) ∘ₗ T ↔ T ∘ₗ f = g ∘ₗ T := by
  simp only [LinearMap.comp_sub, LinearMap.sub_comp, Module.End.one_eq_id, LinearMap.comp_id,
    LinearMap.id_comp, sub_left_inj]

/-- Modular cross-distribution in any modular lattice: if `K₁ ≤ K₂` and `R₂ ≤ R₁`, then
`(K₁ ⊔ R₂) ⊓ (K₂ ⊓ R₁) = (K₁ ⊓ R₁) ⊔ (K₂ ⊓ R₂)`. -/
theorem _root_.Submodule.sup_inf_inf_of_le {α : Type*} [Lattice α] [IsModularLattice α]
    {K₁ K₂ R₁ R₂ : α} (hK : K₁ ≤ K₂) (hR : R₂ ≤ R₁) :
    (K₁ ⊔ R₂) ⊓ (K₂ ⊓ R₁) = (K₁ ⊓ R₁) ⊔ (K₂ ⊓ R₂) := by
  rw [← inf_assoc, sup_inf_assoc_of_le R₂ hK, sup_comm,
    sup_inf_assoc_of_le K₁ (inf_le_left.trans hR), sup_comm, inf_comm R₂ K₂]

theorem comap_range_pow_succ (N : Module.End R M) (k : ℕ) :
    (LinearMap.range (N ^ (k + 1))).comap N = LinearMap.ker N ⊔ LinearMap.range (N ^ k) := by
  refine le_antisymm (fun x ⟨y, hy⟩ => ?_)
    (sup_le (fun x hx => ⟨0, by simp [LinearMap.mem_ker.mp hx]⟩)
      (by rintro _ ⟨y, rfl⟩; exact ⟨y, by rw [← Module.End.mul_apply, ← pow_succ']⟩))
  have hker : x - (N ^ k) y ∈ LinearMap.ker N := by
    rw [LinearMap.mem_ker, map_sub, ← Module.End.mul_apply, ← pow_succ', hy, sub_self]
  simpa [sub_add_cancel] using Submodule.add_mem_sup hker
    (show (N ^ k) y ∈ LinearMap.range (N ^ k) from ⟨y, rfl⟩)

theorem map_pow_ker_inf_range (N : Module.End R M) {m k t : ℕ} (ht : t ≤ m) :
    (LinearMap.ker (N ^ m) ⊓ LinearMap.range (N ^ k)).map (N ^ t) =
      LinearMap.ker (N ^ (m - t)) ⊓ LinearMap.range (N ^ (k + t)) := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨w, ⟨hwK, y, rfl⟩, rfl⟩
    refine ⟨LinearMap.mem_ker.mpr ?_, ⟨y, by rw [← Module.End.mul_apply, ← pow_add, add_comm]⟩⟩
    rw [← Module.End.mul_apply, ← pow_add, Nat.sub_add_cancel ht, LinearMap.mem_ker.mp hwK]
  · rintro v ⟨hvK, y, rfl⟩
    refine ⟨(N ^ k) y, ⟨LinearMap.mem_ker.mpr ?_, ⟨y, rfl⟩⟩, by
      rw [← Module.End.mul_apply, ← pow_add, add_comm]⟩
    have h1 : (N ^ m) ((N ^ k) y) = (N ^ (m - t)) ((N ^ (k + t)) y) := by
      rw [← Module.End.mul_apply, ← pow_add, ← Module.End.mul_apply, ← pow_add,
        show m - t + (k + t) = m + k by omega]
    rw [h1, LinearMap.mem_ker.mp hvK]

/-- Canonical `+1`/`-1` eigenspace splitting `M ≃ₗ[R] ker (τ - 1) × ker (τ + 1)` for any
involution `τ : Module.End R M` (`∀ x, τ (τ x) = x`) over `[Ring R]` with `IsUnit (2 : R)`. -/
noncomputable def involutionSplitEquiv (τ : Module.End R M) (hτ : ∀ x, τ (τ x) = x)
    (h2 : IsUnit (2 : R)) : M ≃ₗ[R] ↥(LinearMap.ker (τ - 1)) × ↥(LinearMap.ker (τ + 1)) :=
  have hu2 : ∀ z : M, (↑h2.unit⁻¹ : R) • (z + z) = z := fun z => by
    rw [← two_smul R z, smul_smul,
      (congrArg ((↑h2.unit⁻¹ : R) * ·) h2.unit_spec).symm.trans h2.unit.inv_mul, one_smul]
  (LinearEquiv.ofBijective
    ((LinearMap.ker (τ - 1)).subtype.coprod (LinearMap.ker (τ + 1)).subtype)
    ⟨(injective_iff_map_eq_zero _).mpr fun ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ hxy => by
        have h1 : x - y = 0 := by
          simpa [map_add, sub_eq_zero.mp (LinearMap.mem_ker.mp hx),
            eq_neg_of_add_eq_zero_left (LinearMap.mem_ker.mp hy), sub_eq_add_neg] using
              congrArg τ (hxy : x + y = 0)
        have hx0 : x = 0 := by
          rw [← hu2 x, ← add_add_sub_cancel x x y, show x + y = 0 from hxy, h1, add_zero, smul_zero]
        exact Prod.ext (Subtype.ext hx0) (Subtype.ext (by simpa [hx0] using (hxy : x + y = 0))),
      fun x =>
        ⟨(⟨(↑h2.unit⁻¹ : R) • (x + τ x), LinearMap.mem_ker.mpr <| by
            rw [LinearMap.sub_apply, Module.End.one_eq_id, LinearMap.id_apply, map_smul, map_add,
              hτ x, add_comm, sub_self]⟩,
          ⟨(↑h2.unit⁻¹ : R) • (x - τ x), LinearMap.mem_ker.mpr <| by
            rw [LinearMap.add_apply, Module.End.one_eq_id, LinearMap.id_apply, map_smul, map_sub,
              hτ x, ← smul_add, sub_add_sub_cancel, sub_self, smul_zero]⟩),
          by rw [LinearMap.coprod_apply, Submodule.coe_subtype, Submodule.coe_subtype, ← smul_add,
            add_add_sub_cancel, hu2]⟩⟩).symm

@[simp] theorem involutionSplitEquiv_symm_apply (τ : Module.End R M) (hτ : ∀ x, τ (τ x) = x)
    (h2 : IsUnit (2 : R)) (p : ↥(LinearMap.ker (τ - 1)) × ↥(LinearMap.ker (τ + 1))) :
    (involutionSplitEquiv τ hτ h2).symm p = p.1.1 + p.2.1 := rfl

/-- Naturality of `involutionSplitEquiv` for any linear map `f : M →ₗ[R] N` intertwining
involutions `τM` and `τN`. -/
theorem involutionSplitEquiv_natural {N : Type*} [AddCommGroup N] [Module R N]
    {τM : Module.End R M} (hτM : ∀ x, τM (τM x) = x)
    {τN : Module.End R N} (hτN : ∀ y, τN (τN y) = y) (h2 : IsUnit (2 : R))
    {f : M →ₗ[R] N} (hf : f ∘ₗ τM = τN ∘ₗ f) :
    (involutionSplitEquiv τN hτN h2).toLinearMap ∘ₗ f =
      ((f.domRestrict _).codRestrict (LinearMap.ker (τN - 1)) fun x => LinearMap.mem_ker.mpr <| by
          rw [LinearMap.sub_apply, LinearMap.domRestrict_apply, ← LinearMap.comp_apply, ← hf,
            LinearMap.comp_apply, sub_eq_zero.mp (LinearMap.mem_ker.mp x.2),
            Module.End.one_apply, Module.End.one_apply, sub_self]).prodMap
        ((f.domRestrict _).codRestrict (LinearMap.ker (τN + 1)) fun x => LinearMap.mem_ker.mpr <| by
          rw [LinearMap.add_apply, LinearMap.domRestrict_apply, ← LinearMap.comp_apply, ← hf,
            LinearMap.comp_apply, eq_neg_of_add_eq_zero_left (LinearMap.mem_ker.mp x.2),
            Module.End.one_apply, Module.End.one_apply, map_neg, neg_add_cancel]) ∘ₗ
        (involutionSplitEquiv τM hτM h2).toLinearMap :=
  LinearMap.ext fun x => (involutionSplitEquiv τN hτN h2).symm.injective <| by
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply,
      involutionSplitEquiv_symm_apply, LinearMap.prodMap_apply, LinearMap.codRestrict_apply,
      LinearMap.domRestrict_apply, ← map_add]
    exact congrArg f ((involutionSplitEquiv τM hτM h2).symm_apply_apply x).symm

end RingSubmoduleIdentities

end Module.End

/-- Functorial `LinearEquiv` constructor over arbitrary `[Semiring R]` and `[AddCommMonoid]`:
any maps `f : M₁ →ₗ[R] M₂`, `g : M₂ →ₗ[R] M₁` satisfying `F₂ (e ∘ₗ e.symm) = f ∘ₗ g`,
`F₁ (e.symm ∘ₗ e) = g ∘ₗ f`, and `F₁ id = id`, `F₂ id = id` yield `M₁ ≃ₗ[R] M₂`. -/
def LinearEquiv.ofFunctorComp {R V₁ V₂ M₁ M₂ : Type*} [Semiring R]
    [AddCommMonoid V₁] [Module R V₁] [AddCommMonoid V₂] [Module R V₂]
    [AddCommMonoid M₁] [Module R M₁] [AddCommMonoid M₂] [Module R M₂]
    {F₁ : Module.End R V₁ → Module.End R M₁} {F₂ : Module.End R V₂ → Module.End R M₂}
    (e : V₁ ≃ₗ[R] V₂) (f : M₁ →ₗ[R] M₂) (g : M₂ →ₗ[R] M₁)
    (hcomp₂ : F₂ (e.toLinearMap ∘ₗ e.symm.toLinearMap) = f ∘ₗ g)
    (hcomp₁ : F₁ (e.symm.toLinearMap ∘ₗ e.toLinearMap) = g ∘ₗ f)
    (hid₂ : F₂ LinearMap.id = LinearMap.id) (hid₁ : F₁ LinearMap.id = LinearMap.id) :
    M₁ ≃ₗ[R] M₂ :=
  LinearEquiv.ofLinearMap f g (by rw [← hcomp₂, e.comp_symm, hid₂])
    (by rw [← hcomp₁, e.symm_comp, hid₁])
