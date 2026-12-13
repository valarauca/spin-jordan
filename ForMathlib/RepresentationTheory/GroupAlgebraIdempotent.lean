/-
Copyright (c) 2026 Spin-Jordan Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Algebra.DirectSum.Module
import Mathlib.LinearAlgebra.Projection
import Mathlib.RingTheory.Idempotents
import TauCeti.Algebra.MonoidAlgebra.SubgroupCharSum
import TauCeti.RepresentationTheory.CharacterTable.CentralIdempotent

/-!
# Idempotent Module Splittings, Character Twists, and Group-Algebra Character Sums

This file provides general infrastructure for idempotent decompositions of modules and group
algebras:

* Module-level internal direct-sum decompositions from `CompleteOrthogonalIdempotents` and
  `OrthogonalIdempotents` (with complementary `Option` summand), plus ring-level commuting and
  semiring-level intertwining invariance lemmas.
* Split linear retractions (`r ∘ₗ s = id`) producing idempotents `s ∘ₗ r` and complementary
  decompositions `IsCompl (range s) (ker r)`.
* Quasi-idempotent normalization (`a * a = κ • a` with `IsUnit κ`) over arbitrary commutative
  semirings and algebras.
* Multiplicative character twists `MonoidAlgebra.twistAlgHom` and `MonoidAlgebra.twistAlgEquiv`,
  acting directly on `TauCeti.subgroupCharSum`.
* General group-algebra character sums `MonoidAlgebra.charSum`, trace commutativity
  `MonoidAlgebra.sum_coeff_mul_conj`, and the bridge to `TauCeti.Representation.characterSum`
  over `[Field k] [IsAlgClosed k] [Invertible (Nat.card G : k)]`.
-/

open scoped DirectSum MonoidAlgebra

section RetractAndInvariance

namespace LinearMap

section Semiring

variable {R M N M' : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
  [AddCommMonoid N] [Module R N] [AddCommMonoid M'] [Module R M']

/-- A split linear retraction `r ∘ₗ s = id` induces an idempotent endomorphism `s ∘ₗ r`. -/
theorem isIdempotentElem_comp_of_retract {s : M →ₗ[R] N} {r : N →ₗ[R] M}
    (h : r ∘ₗ s = LinearMap.id) : IsIdempotentElem (s ∘ₗ r) := by
  rw [IsIdempotentElem, Module.End.mul_eq_comp, ← LinearMap.comp_assoc, LinearMap.comp_assoc s,
    h, LinearMap.comp_id]

/-- Any linear map intertwining `p` and `p'` maps `range p` into `range p'`. -/
theorem mapsTo_range_of_comp {p : Module.End R M} {p' : Module.End R M'} {f : M →ₗ[R] M'}
    (hf : f ∘ₗ p = p' ∘ₗ f) :
    Set.MapsTo f (LinearMap.range p) (LinearMap.range p') := by
  rintro _ ⟨x, rfl⟩
  exact ⟨f x, (LinearMap.congr_fun hf x).symm⟩

end Semiring

section Ring

variable {R M N : Type*} [Ring R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

/-- A split linear retraction `r ∘ₗ s = id` decomposes the ambient module as
`IsCompl (range s) (ker r)`. -/
theorem isCompl_range_ker_of_retract {s : M →ₗ[R] N} {r : N →ₗ[R] M}
    (h : r ∘ₗ s = LinearMap.id) : IsCompl (LinearMap.range s) (LinearMap.ker r) := by
  have hs : Function.Injective s :=
    Function.LeftInverse.injective (fun x => LinearMap.congr_fun h x)
  have hr : Function.Surjective r :=
    Function.RightInverse.surjective (fun x => LinearMap.congr_fun h x)
  have hcomp := LinearMap.IsIdempotentElem.isCompl (isIdempotentElem_comp_of_retract h)
  rwa [LinearMap.range_comp_of_range_eq_top s (LinearMap.range_eq_top.mpr hr),
    LinearMap.ker_comp_of_ker_eq_bot r (LinearMap.ker_eq_bot.mpr hs)] at hcomp

end Ring

end LinearMap

/-- Commuting with every member of a finite family in a ring implies commuting with the
complementary element `1 - ∑ i, p i` at `none`. -/
theorem Commute.option_one_sub_sum {A ι : Type*} [Ring A] [Fintype ι] {a : A} {p : ι → A}
    (h : ∀ i, Commute a (p i)) (o : Option ι) :
    Commute a (Option.elim o (1 - ∑ i, p i) p) := by
  cases o with
  | none => exact (Commute.one_right a).sub_right (Commute.sum_right _ _ _ fun i _ => h i)
  | some i => exact h i

end RetractAndInvariance

section OrthogonalIdempotentSplitting

namespace CompleteOrthogonalIdempotents

variable {R M ι : Type*} [Semiring R] [AddCommMonoid M] [Module R M] [Fintype ι] [DecidableEq ι]

/-- Constructive linear equivalence `(⨁ i, range (p i)) ≃ₗ[R] M` from a complete family of
orthogonal idempotent endomorphisms. -/
noncomputable def directSumRangeEquiv {p : ι → Module.End R M}
    (hp : CompleteOrthogonalIdempotents p) :
    (⨁ i, LinearMap.range (p i)) ≃ₗ[R] M :=
  LinearEquiv.ofLinearMap
    (DirectSum.coeLinearMap fun i => LinearMap.range (p i))
    (∑ i, (DirectSum.lof R ι (fun j => LinearMap.range (p j)) i).comp (p i).rangeRestrict)
    (LinearMap.ext fun m => by
      simp only [LinearMap.comp_apply, LinearMap.sum_apply, map_sum, DirectSum.lof_eq_of,
        DirectSum.coeLinearMap_of, LinearMap.id_apply]
      change ∑ x, p x m = m
      rw [← LinearMap.sum_apply, hp.complete, Module.End.one_apply])
    (DirectSum.linearMap_ext R fun i => LinearMap.ext fun ⟨m, hm⟩ => by
      obtain ⟨x, rfl⟩ := hm
      simp only [LinearMap.comp_apply, DirectSum.lof_eq_of, DirectSum.coeLinearMap_of,
        LinearMap.sum_apply, LinearMap.id_apply]
      rw [Finset.sum_eq_single i]
      · congr 1
        apply Subtype.ext
        simpa [Module.End.mul_apply] using LinearMap.congr_fun (hp.idem i).eq x
      · intro j _ hji
        have h0 : p j (p i x) = 0 := by
          simpa [Module.End.mul_apply] using LinearMap.congr_fun (hp.ortho hji) x
        have hsub : (p j).rangeRestrict (p i x) = 0 := Subtype.ext h0
        rw [hsub, map_zero]
      · intro hi
        exact absurd (Finset.mem_univ i) hi)

/-- A complete family of orthogonal idempotent endomorphisms splits `M` as an internal direct sum
of their ranges. -/
theorem isInternal_range {p : ι → Module.End R M} (hp : CompleteOrthogonalIdempotents p) :
    DirectSum.IsInternal (fun i => LinearMap.range (p i)) :=
  hp.directSumRangeEquiv.bijective

end CompleteOrthogonalIdempotents

namespace OrthogonalIdempotents

variable {R M ι : Type*} [Ring R] [AddCommGroup M] [Module R M] [Fintype ι]

/-- Any finite family of orthogonal idempotent endomorphisms splits `M` into the internal direct
sum of their ranges together with the complementary range `range (1 - ∑ i, p i)` at `none`. -/
theorem isInternal_range_option [DecidableEq ι] {p : ι → Module.End R M}
    (hp : OrthogonalIdempotents p) :
    DirectSum.IsInternal (fun o : Option ι =>
      LinearMap.range (Option.elim o (1 - ∑ i, p i) p)) :=
  (CompleteOrthogonalIdempotents.option hp).isInternal_range

/-- Any endomorphism commuting with every `p i` preserves every summand of the `Option` splitting,
including the complementary summand `range (1 - ∑ i, p i)`. -/
theorem commute_range_option_invariant {p : ι → Module.End R M} {f : Module.End R M}
    (hf : ∀ i, Commute f (p i)) (o : Option ι) :
    Set.MapsTo f (LinearMap.range (Option.elim o (1 - ∑ i, p i) p))
      (LinearMap.range (Option.elim o (1 - ∑ i, p i) p)) :=
  LinearMap.mapsTo_range_of_comp (Commute.option_one_sub_sum hf o).eq

end OrthogonalIdempotents

end OrthogonalIdempotentSplitting

section QuasiIdempotentNormalization

variable {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]

/-- Normalizing a quasi-idempotent `a * a = κ • a` by a unit `κ` yields an idempotent. -/
theorem isIdempotentElem_inv_smul_of_mul_self {a : A} {κ : R}
    (ha : a * a = κ • a) (hκ : IsUnit κ) :
    IsIdempotentElem ((↑hκ.unit⁻¹ : R) • a) := by
  rw [IsIdempotentElem, smul_mul_smul_comm, ha, smul_smul, mul_assoc, hκ.val_inv_mul, mul_one]

/-- Normalizing a central quasi-idempotent stays in the center. -/
theorem inv_smul_mem_center_of_mem_center {a : A} {κ : R}
    (ha : a ∈ Subalgebra.center R A) (hκ : IsUnit κ) :
    (↑hκ.unit⁻¹ : R) • a ∈ Subalgebra.center R A :=
  Subalgebra.smul_mem _ ha _

/-- Normalizing pairwise orthogonal quasi-idempotents yields `OrthogonalIdempotents`. -/
theorem orthogonalIdempotents_inv_smul {ι : Type*} {a : ι → A} {κ : ι → R}
    (hsq : ∀ i, a i * a i = κ i • a i) (hκ : ∀ i, IsUnit (κ i))
    (hortho : Pairwise (fun i j => a i * a j = 0)) :
    OrthogonalIdempotents (fun i => (↑(hκ i).unit⁻¹ : R) • a i) where
  idem i := isIdempotentElem_inv_smul_of_mul_self (hsq i) (hκ i)
  ortho _ _ hij := by
    dsimp only
    rw [smul_mul_smul_comm, hortho hij, smul_zero]

end QuasiIdempotentNormalization

namespace MonoidAlgebra

section Twist

variable {R S G : Type*} [CommSemiring R] [CommSemiring S] [Monoid G]

/-- The `R`-algebra endomorphism of `R[G]` twisting each group element `g` by `ε g`. -/
noncomputable def twistAlgHom (ε : G →* R) : MonoidAlgebra R G →ₐ[R] MonoidAlgebra R G :=
  MonoidAlgebra.lift R (MonoidAlgebra R G) G
    { toFun := fun g => single g (ε g)
      map_one' := by simp [one_def]
      map_mul' := fun g h => by simp [single_mul_single] }

@[simp]
theorem twistAlgHom_single (ε : G →* R) (g : G) (r : R) :
    twistAlgHom ε (single g r) = single g (r * ε g) := by
  rw [twistAlgHom, lift_single]
  simp [smul_single]

@[simp]
theorem twistAlgHom_of (ε : G →* R) (g : G) :
    twistAlgHom ε (of R G g) = ε g • of R G g := by
  simp [of_apply, smul_single]

@[simp]
theorem coeff_twistAlgHom (ε : G →* R) (x : MonoidAlgebra R G) (g : G) :
    (twistAlgHom ε x).coeff g = ε g * x.coeff g := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy, mul_add]
  | single h r =>
    rw [twistAlgHom_single, coeff_single, coeff_single]
    by_cases hgh : h = g
    · subst hgh; simp [mul_comm]
    · simp [hgh]

theorem twistAlgHom_one : twistAlgHom (R := R) (G := G) 1 = AlgHom.id R _ := by
  ext x g
  simp

theorem twistAlgHom_comp (ε₁ ε₂ : G →* R) :
    (twistAlgHom ε₁).comp (twistAlgHom ε₂) = twistAlgHom (ε₁ * ε₂) := by
  ext x g
  simp [mul_comm]

theorem mapRingHom_twistAlgHom (f : R →+* S) (ε : G →* R) (x : MonoidAlgebra R G) :
    mapRingHom G f (twistAlgHom ε x) =
      twistAlgHom (f.toMonoidHom.comp ε) (mapRingHom G f x) := by
  ext g
  simp [coeff_mapRingHom]

/-- Twisting a subgroup character sum `TauCeti.subgroupCharSum χ H` by `ε` produces the character
sum for `ε * χ`. -/
theorem twistAlgHom_subgroupCharSum {G : Type*} [Group G] (ε χ : G →* R) (H : Subgroup G)
    [Fintype H] :
    twistAlgHom ε (TauCeti.subgroupCharSum χ H) = TauCeti.subgroupCharSum (ε * χ) H := by
  rw [TauCeti.subgroupCharSum_def, TauCeti.subgroupCharSum_def, map_sum]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [map_smul, twistAlgHom_of, smul_smul, MonoidHom.mul_apply, mul_comm]

/-- Transporting a subgroup character sum along a group isomorphism `ψ` maps it to the subgroup
character sum over the image subgroup. -/
theorem domCongr_subgroupCharSum {G H : Type*} [Group G] [Group H]
    (ψ : G ≃* H) (χ : G →* R) (K : Subgroup G) (L : Subgroup H) [Fintype K] [Fintype L]
    (hKL : ∀ g, ψ g ∈ L ↔ g ∈ K) :
    domCongr R R ψ (TauCeti.subgroupCharSum χ K) =
      TauCeti.subgroupCharSum (χ.comp ψ.symm.toMonoidHom) L := by
  classical
  ext h
  rw [coeff_domCongr, TauCeti.subgroupCharSum_coeff, TauCeti.subgroupCharSum_coeff]
  have hmem : h ∈ L ↔ ψ.symm h ∈ K := by simpa using hKL (ψ.symm h)
  by_cases hh : ψ.symm h ∈ K
  · rw [ite_eq_left hh, ite_eq_left (hmem.mpr hh)]; rfl
  · rw [ite_eq_right hh, ite_eq_right (mt hmem.mp hh)]

/-- The `R`-algebra automorphism of `R[G]` twisting coefficients by a linear character
`ε : G →* Rˣ`. -/
noncomputable def twistAlgEquiv (ε : G →* Rˣ) : MonoidAlgebra R G ≃ₐ[R] MonoidAlgebra R G :=
  AlgEquiv.ofAlgHom
    (twistAlgHom ((Units.coeHom R).comp ε))
    (twistAlgHom (((Units.coeHom R).comp (MulEquiv.inv Rˣ).toMonoidHom).comp ε))
    (by
      ext x g
      simp)
    (by
      ext x g
      simp)

@[simp]
theorem twistAlgEquiv_toAlgHom (ε : G →* Rˣ) :
    (twistAlgEquiv ε).toAlgHom = twistAlgHom ((Units.coeHom R).comp ε) :=
  rfl

@[simp]
theorem coeff_twistAlgEquiv (ε : G →* Rˣ) (x : MonoidAlgebra R G) (g : G) :
    (twistAlgEquiv ε x).coeff g = (ε g : R) * x.coeff g :=
  coeff_twistAlgHom ((Units.coeHom R).comp ε) x g

end Twist

section CharSum

theorem coeff_mapDomain_inv {R G : Type*} [Semiring R] [Group G]
    (x : MonoidAlgebra R G) (g : G) :
    (mapDomain Inv.inv x).coeff g = x.coeff g⁻¹ := by
  classical
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [mapDomain_add, coeff_add, Finsupp.add_apply, hx, hy]
  | single h r =>
    simp only [mapDomain_single, coeff_single, Finsupp.single_apply, inv_eq_iff_eq_inv]

/-- The group-algebra element `∑ g, f g⁻¹ [g]` attached to a function `f : G → R`. -/
noncomputable def charSum {R G : Type*} [Semiring R] [Group G] [Fintype G] (f : G → R) :
    MonoidAlgebra R G :=
  ∑ g : G, single g (f g⁻¹)

@[simp]
theorem coeff_charSum {R G : Type*} [Semiring R] [Group G] [Fintype G]
    (f : G → R) (g : G) : (charSum f).coeff g = f g⁻¹ := by
  classical
  simp [charSum, coeff_sum, Finsupp.finsetSum_apply, Finsupp.single_apply]

@[simp]
theorem mapRingHom_charSum {R S G : Type*} [Semiring R] [Semiring S] [Group G] [Fintype G]
    (φ : R →+* S) (f : G → R) :
    mapRingHom G φ (charSum f) = charSum (φ ∘ f) := by
  ext g
  simp [coeff_mapRingHom]

@[simp]
theorem mapDomain_inv_charSum {R G : Type*} [Semiring R] [Group G] [Fintype G] (f : G → R) :
    mapDomain Inv.inv (charSum f) = charSum (fun g => f g⁻¹) := by
  ext g
  rw [coeff_mapDomain_inv, coeff_charSum, coeff_charSum, inv_inv]

@[simp]
theorem twistAlgHom_charSum {R G : Type*} [CommSemiring R] [Group G] [Fintype G]
    (ε : G →* R) (f : G → R) :
    twistAlgHom ε (charSum f) = charSum (fun g => ε g⁻¹ * f g) := by
  ext g
  simp

/-- The character sum of any class function lies in the center of `R[G]`. -/
theorem charSum_mem_center {R G : Type*} [CommSemiring R] [Group G] [Fintype G]
    (f : G → R) (hf : ∀ g h : G, f (h * g * h⁻¹) = f g) :
    charSum f ∈ Subalgebra.center R (MonoidAlgebra R G) := by
  rw [Subalgebra.mem_center_iff]
  intro x
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => rw [mul_add, add_mul, hx, hy]
  | single h r =>
    ext g
    simp only [coeff_single_mul_apply, coeff_mul_single_apply, coeff_charSum]
    have hconj : f (h⁻¹ * g)⁻¹ = f (g * h⁻¹)⁻¹ := by
      simpa [mul_assoc] using (hf (g⁻¹ * h) h).symm
    rw [hconj, mul_comm]

/-- Averaging coefficients of a product over a conjugacy class is symmetric in the two factors. -/
theorem sum_coeff_mul_conj {R G : Type*} [CommSemiring R] [Group G] [Fintype G]
    (x y : MonoidAlgebra R G) (g : G) :
    ∑ σ : G, (x * y).coeff (σ * g * σ⁻¹) = ∑ σ : G, (y * x).coeff (σ * g * σ⁻¹) := by
  classical
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x₁ x₂ h₁ h₂ =>
    simp only [add_mul, mul_add, coeff_add, Finsupp.add_apply, Finset.sum_add_distrib, h₁, h₂]
  | single u r =>
    induction y using MonoidAlgebra.induction_linear with
    | zero => simp
    | add y₁ y₂ h₁ h₂ =>
      simp only [mul_add, add_mul, coeff_add, Finsupp.add_apply, Finset.sum_add_distrib, h₁, h₂]
    | single v s =>
      simp only [single_mul_single, coeff_single]
      refine Fintype.sum_equiv (Equiv.mulLeft v) _ _ fun σ => ?_
      have heq : u * v = σ * g * σ⁻¹ ↔ v * u = (v * σ) * g * (v * σ)⁻¹ := by
        constructor <;> intro h
        · calc
            v * u = v * (u * v) * v⁻¹ := by group
            _ = v * (σ * g * σ⁻¹) * v⁻¹ := by rw [h]
            _ = (v * σ) * g * (v * σ)⁻¹ := by group
        · calc
            u * v = v⁻¹ * (v * u) * v := by group
            _ = v⁻¹ * ((v * σ) * g * (v * σ)⁻¹) * v := by rw [h]
            _ = σ * g * σ⁻¹ := by group
      simp [Finsupp.single_apply, heq, mul_comm]

/-- `MonoidAlgebra.charSum ρ.character` coincides with `TauCeti.Representation.characterSum ρ`. -/
theorem charSum_character_eq {k G V : Type*} [Field k] [Group G] [Fintype G]
    [AddCommGroup V] [Module k V] (ρ : Representation k G V) :
    charSum ρ.character = TauCeti.Representation.characterSum ρ := by
  rw [TauCeti.Representation.characterSum_eq_sum]
  rfl

/-- Essential idempotence of `charSum ρ.character` for any finite-dimensional irreducible
representation over an algebraically closed field where `|G|` is invertible. -/
theorem charSum_mul_self_of_isIrreducible {k G V : Type*} [Field k] [IsAlgClosed k]
    [Group G] [Fintype G] [Invertible (Nat.card G : k)]
    [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (ρ : Representation k G V) [ρ.IsIrreducible] :
    (Module.finrank k V : k) • (charSum ρ.character * charSum ρ.character) =
      (Nat.card G : k) • charSum ρ.character := by
  rw [charSum_character_eq, TauCeti.Representation.characterSum_mul_characterSum, smul_smul]
  have h := TauCeti.Representation.centralCharacter_characterSumCenter_mul_character_one ρ ρ
  rw [ite_eq_left ⟨Representation.Equiv.refl ρ⟩, mul_one, Representation.char_one] at h
  rw [mul_comm, h]

/-- Orthogonality of `charSum` for inequivalent finite-dimensional irreducible representations
over an algebraically closed field where `|G|` is invertible. -/
theorem charSum_mul_eq_zero_of_isEmpty_equiv {k G V₁ V₂ : Type*} [Field k] [IsAlgClosed k]
    [Group G] [Fintype G] [Invertible (Nat.card G : k)]
    [AddCommGroup V₁] [Module k V₁] [FiniteDimensional k V₁]
    [AddCommGroup V₂] [Module k V₂] [FiniteDimensional k V₂]
    (ρ₁ : Representation k G V₁) (ρ₂ : Representation k G V₂)
    [ρ₁.IsIrreducible] [ρ₂.IsIrreducible] (hne : IsEmpty (ρ₁.Equiv ρ₂)) :
    charSum ρ₁.character * charSum ρ₂.character = 0 := by
  rw [charSum_character_eq, charSum_character_eq,
    TauCeti.Representation.characterSum_mul_characterSum]
  have h := TauCeti.Representation.centralCharacter_characterSumCenter_mul_character_one ρ₁ ρ₂
  rw [ite_eq_right (not_nonempty_iff.mpr hne), mul_zero] at h
  have hc : TauCeti.Representation.centralCharacter ρ₂
      (TauCeti.Representation.characterSumCenter ρ₁) = 0 :=
    mul_right_cancel₀ (TauCeti.Representation.isUnit_char_one ρ₂).ne_zero (by simpa using h)
  rw [hc, zero_smul]

/-- Coefficient of `x * charSum σ.character` at `g` equals `Tr(σ g⁻¹ ∘ σ.asAlgebraHom x)`. -/
theorem coeff_mul_charSum {k G W : Type*} [Field k] [Group G] [Fintype G]
    [AddCommGroup W] [Module k W] (σ : Representation k G W) (x : MonoidAlgebra k G) (g : G) :
    (x * charSum σ.character).coeff g = LinearMap.trace k W (σ g⁻¹ ∘ₗ σ.asAlgebraHom x) := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x₁ x₂ h₁ h₂ => simp [add_mul, LinearMap.comp_add, map_add, h₁, h₂]
  | single h r =>
    rw [coeff_single_mul_apply, coeff_charSum, mul_inv_rev, inv_inv,
      Representation.asAlgebraHom_single, LinearMap.comp_smul, map_smul, smul_eq_mul,
      ← Module.End.mul_eq_comp, ← map_mul]
    rfl

/-- Multiplying `charSum σ.character` by a central element scales it by `centralCharacter σ z`,
without requiring `|G|` to be invertible in `k`. -/
theorem mul_charSum_eq_centralCharacter_smul {k G W : Type*} [Field k] [IsAlgClosed k]
    [Group G] [Fintype G] [AddCommGroup W] [Module k W] [FiniteDimensional k W]
    (σ : Representation k G W) [σ.IsIrreducible] (z : Subalgebra.center k (MonoidAlgebra k G)) :
    (z : MonoidAlgebra k G) * charSum σ.character =
      TauCeti.Representation.centralCharacter σ z • charSum σ.character := by
  ext g
  rw [coeff_mul_charSum, TauCeti.Representation.asAlgebraHom_center σ z, LinearMap.comp_smul,
    LinearMap.comp_id, map_smul, coeff_smul_apply, coeff_charSum]
  rfl

end CharSum

/-- The conjugate sum `∑ σ : G, [σ⁻¹] * y * [σ]` is central in `R[G]` over any `[CommSemiring R]`
and finite group `G`. -/
theorem sum_conj_mem_center {R G : Type*} [CommSemiring R] [Group G] [Fintype G]
    (y : MonoidAlgebra R G) :
    (∑ σ : G, MonoidAlgebra.single σ⁻¹ (1 : R) * y * MonoidAlgebra.single σ (1 : R)) ∈
      Subalgebra.center R (MonoidAlgebra R G) := by
  refine Subalgebra.mem_center_iff.mpr fun a => ?_
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x₁ x₂ h₁ h₂ => rw [mul_add, add_mul, h₁, h₂]
  | single g r =>
    have hsmul : MonoidAlgebra.single g r = r • MonoidAlgebra.single g (1 : R) := by
      simp [MonoidAlgebra.smul_single]
    rw [hsmul, mul_smul_comm, smul_mul_assoc]
    congr 1
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Fintype.sum_equiv (Equiv.mulRight g⁻¹) _ _ fun σ => ?_
    simp only [Equiv.coe_mulRight, mul_inv_rev, inv_inv, mul_assoc,
      MonoidAlgebra.single_mul_single, one_mul]
    rw [← mul_assoc (MonoidAlgebra.single g (1 : R)), MonoidAlgebra.single_mul_single, one_mul,
      inv_mul_cancel, mul_one]

end MonoidAlgebra

/-- Characteristic-free signed-subgroup cancellation: if `τ ∈ H` has `ε τ = -1` and fixes `m`,
then the signed subgroup sum `∑ q : H, ε(q) [q]` annihilates `m` over any `[CommRing R]`. -/
theorem Representation.asAlgebraHom_sum_signed_subgroup_eq_zero {R G M : Type*} [CommRing R]
    [Group G] [AddCommGroup M] [Module R M] (ρ : Representation R G M)
    (H : Subgroup G) [Fintype H] (ε : G →* ℤˣ) {m : M}
    (hτ : ∃ τ ∈ H, ε τ = -1 ∧ ρ τ m = m) :
    ρ.asAlgebraHom (∑ q : H, MonoidAlgebra.single q.1 ((ε q.1 : ℤ) : R)) m = 0 := by
  classical
  obtain ⟨τ, hτH, hετ, hρτ⟩ := hτ
  let s := Finset.univ.filter (fun q : H => ε q.1 = 1)
  rw [map_sum, LinearMap.sum_apply]
  simp_rw [Representation.asAlgebraHom_single, LinearMap.smul_apply]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun q : H => ε q.1 = 1)]
  have hneg : ∑ q ∈ Finset.univ.filter (fun q : H => ¬ ε q.1 = 1),
      ((ε q.1 : ℤ) : R) • ρ q.1 m = ∑ q ∈ s, -ρ q.1 m := by
    refine (Finset.sum_nbij' (fun q : H => q * ⟨τ, hτH⟩) (fun q : H => q * ⟨τ⁻¹, H.inv_mem hτH⟩)
      ?_ ?_ ?_ ?_ ?_).symm
    · intro q hq
      simp only [s, Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
      rw [Subgroup.coe_mul, map_mul, hq, hετ, one_mul]
      decide
    · intro q hq
      simp only [s, Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
      have hqm : ε q.1 = -1 := (Int.units_eq_one_or (ε q.1)).resolve_left hq
      rw [Subgroup.coe_mul, map_mul, hqm, map_inv, hετ]
      decide
    · intro q _; ext; simp [mul_assoc]
    · intro q _; ext; simp [mul_assoc]
    · intro q hq
      simp only [s, Finset.mem_filter, Finset.mem_univ, true_and] at hq
      rw [Subgroup.coe_mul, map_mul, hq, hετ, one_mul, Units.val_neg, Units.val_one,
        Int.cast_neg, Int.cast_one, neg_one_smul, map_mul, Module.End.mul_apply, hρτ]
  have hpos : ∑ q ∈ s, ((ε q.1 : ℤ) : R) • ρ q.1 m = ∑ q ∈ s, ρ q.1 m :=
    Finset.sum_congr rfl fun q hq => by
      rw [(Finset.mem_filter.mp hq).2, Units.val_one, Int.cast_one, one_smul]
  change (∑ q ∈ s, _) + _ = 0
  rw [hpos, hneg, Finset.sum_neg_distrib, add_neg_cancel]
