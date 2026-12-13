/-
Copyright (c) 2026 Spin-Jordan Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ForMathlib.LinearAlgebra.Subquotient
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Exact.Basic
import Mathlib.Algebra.Group.Units.Basic
import Mathlib.Data.ENat.Monoid
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Dimension.Subsingleton
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.RingTheory.Length
import Mathlib.SetTheory.Cardinal.Arithmetic
import Mathlib.SetTheory.Cardinal.ToNat

/-!
# Additive Module Invariants, Telescoping, and Exhaustion

This file develops order-free telescoping and exhaustion lemmas over `[AddCommMonoid α]`,
cardinality/extended-natural bridges, and a bundled interface `Module.AdditiveInvariant` for
short-exact-additive module invariants such as `Module.length` and `Module.rank`.

## Main definitions

* `Module.IsoInvariant`: isomorphism-invariant function on `R`-modules.
* `Module.AdditiveInvariant`: short-exact-additive, `LinearEquiv`-invariant,
  subsingleton-vanishing invariant on `R`-modules valued in an `[AddCommMonoid α]`.
* `Module.AdditiveInvariant.ofQuotientAdd`: constructs an `AdditiveInvariant` from quotient
  additivity.
* `Module.AdditiveInvariant.length`: `Module.length R` as an `AdditiveInvariant` valued in `ℕ∞`.
* `Module.AdditiveInvariant.rank`: `Module.rank R` as an `AdditiveInvariant` valued in `Cardinal`
  for any ring satisfying `[HasRankNullity R]`.

## Main results

* `Finset.sum_Ico_add_eq_of_step` and `Finset.add_sum_Ico_eq_of_step`: subtraction-free
  descending and ascending interval telescoping over `[AddCommMonoid α]`.
* `Finset.eq_zero_of_sum_add_eq` and `Finset.eq_zero_of_sum_nsmul_add_eq`: order-free
  exhaustion lemmas over `[AddCommMonoid α] [Subsingleton (AddUnits α)]`.
* `Module.AdditiveInvariant.sum_Ico_quotient_add_of_antitone` and
  `Module.AdditiveInvariant.add_sum_Ico_quotient_of_monotone`: general submodule-filtration
  telescoping.
-/

namespace Finset

section Telescoping

variable {α : Type*} [AddCommMonoid α]

/-- Subtraction-free descending telescoping over `Finset.Ico a n` in an `AddCommMonoid`. -/
theorem sum_Ico_add_eq_of_step {f d : ℕ → α} {a n : ℕ} (han : a ≤ n)
    (hstep : ∀ k, a ≤ k → k < n → f k = d k + f (k + 1)) :
    (∑ k ∈ Finset.Ico a n, d k) + f n = f a := by
  induction n, han using Nat.le_induction with
  | base => simp
  | succ n han ih =>
    rw [Finset.sum_Ico_succ_top han, add_assoc, ← hstep n han (Nat.lt_succ_self n)]
    exact ih fun k hak hkn => hstep k hak (Nat.lt_succ_of_lt hkn)

/-- Subtraction-free ascending telescoping over `Finset.Ico a n` in an `AddCommMonoid`. -/
theorem add_sum_Ico_eq_of_step {g c : ℕ → α} {a n : ℕ} (han : a ≤ n)
    (hstep : ∀ k, a ≤ k → k < n → g (k + 1) = g k + c k) :
    g a + ∑ k ∈ Finset.Ico a n, c k = g n := by
  induction n, han using Nat.le_induction with
  | base => simp
  | succ n han ih =>
    rw [Finset.sum_Ico_succ_top han, ← add_assoc,
      ih fun k hak hkn => hstep k hak (Nat.lt_succ_of_lt hkn),
      ← hstep n han (Nat.lt_succ_self n)]

/-- Triangular double-sum identity `∑ a < n, ∑ k ∈ [a, n), d k = ∑ k < n, (k + 1) • d k`. -/
theorem sum_range_sum_Ico (d : ℕ → α) (n : ℕ) :
    ∑ a ∈ Finset.range n, ∑ k ∈ Finset.Ico a n, d k =
      ∑ k ∈ Finset.range n, (k + 1) • d k := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Nat.Ico_succ_singleton,
      Finset.sum_singleton]
    have hsplit :
        ∑ a ∈ Finset.range n, ∑ k ∈ Finset.Ico a (n + 1), d k =
          (∑ a ∈ Finset.range n, ∑ k ∈ Finset.Ico a n, d k) + n • d n := by
      calc
        ∑ a ∈ Finset.range n, ∑ k ∈ Finset.Ico a (n + 1), d k
            = ∑ a ∈ Finset.range n, ((∑ k ∈ Finset.Ico a n, d k) + d n) :=
              Finset.sum_congr rfl fun a ha =>
                Finset.sum_Ico_succ_top (Nat.le_of_lt (Finset.mem_range.mp ha)) d
        _ = (∑ a ∈ Finset.range n, ∑ k ∈ Finset.Ico a n, d k) + n • d n := by
              rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range]
    rw [hsplit, ih, add_assoc, ← succ_nsmul]

end Telescoping

section Exhaustion

variable {ι α : Type*} [AddCommMonoid α] [Subsingleton (AddUnits α)]

/-- Order-free exhaustion: if a sum over `t ⊇ s` plus a remainder equals the add-left-regular
sub-sum over `s`, then the remainder and all terms in `t \ s` vanish. -/
theorem eq_zero_of_sum_add_eq {s t : Finset ι} (hst : s ⊆ t) {f : ι → α} {rem : α}
    (hreg : IsAddLeftRegular (∑ i ∈ s, f i))
    (heq : (∑ i ∈ t, f i) + rem = ∑ i ∈ s, f i) :
    rem = 0 ∧ ∀ i ∈ t, i ∉ s → f i = 0 := by
  classical
  have h0 : (∑ i ∈ t \ s, f i) + rem = 0 := by
    apply hreg
    calc
      (∑ i ∈ s, f i) + ((∑ i ∈ t \ s, f i) + rem)
          = (∑ i ∈ t, f i) + rem := by
            rw [← add_assoc, add_comm (∑ i ∈ s, f i), Finset.sum_sdiff hst]
      _ = (∑ i ∈ s, f i) + 0 := by rw [heq, add_zero]
  obtain ⟨hsum, hrem⟩ := add_eq_zero.mp h0
  refine ⟨hrem, fun i hit his => ?_⟩
  have hi : i ∈ t \ s := Finset.mem_sdiff.mpr ⟨hit, his⟩
  exact (add_eq_zero.mp (by rwa [← Finset.add_sum_erase _ _ hi] at hsum)).1

/-- Weighted exhaustion derived from `eq_zero_of_sum_add_eq`. -/
theorem eq_zero_of_sum_nsmul_add_eq {s t : Finset ι} (hst : s ⊆ t) {w : ι → ℕ} {f : ι → α}
    {rem : α} (hreg : IsAddLeftRegular (∑ i ∈ s, w i • f i))
    (heq : (∑ i ∈ t, w i • f i) + rem = ∑ i ∈ s, w i • f i) :
    rem = 0 ∧ ∀ i ∈ t, i ∉ s → w i ≠ 0 → f i = 0 := by
  obtain ⟨hrem, hzero⟩ := eq_zero_of_sum_add_eq hst hreg heq
  refine ⟨hrem, fun i hit his hw => ?_⟩
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hw
  have hsmul : w i • f i = 0 := hzero i hit his
  rw [hm, succ_nsmul] at hsmul
  exact (add_eq_zero.mp hsmul).2

end Exhaustion

end Finset

section CardinalENatBridges

universe u

theorem Cardinal.toNat_nsmul (n : ℕ) (c : Cardinal.{u}) :
    Cardinal.toNat (n • c) = n * Cardinal.toNat c := by
  rw [nsmul_eq_mul, Cardinal.toNat_mul, Cardinal.toNat_natCast]

theorem Cardinal.toNat_sum_of_lt_aleph0 {ι : Type*} {s : Finset ι} {f : ι → Cardinal.{u}}
    (h : ∑ i ∈ s, f i < Cardinal.aleph0) :
    Cardinal.toNat (∑ i ∈ s, f i) = ∑ i ∈ s, Cardinal.toNat (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha] at h
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      Cardinal.toNat_add (lt_of_le_of_lt le_self_add h) (lt_of_le_of_lt le_add_self h),
      ih (lt_of_le_of_lt le_add_self h)]

theorem Cardinal.isAddLeftRegular_of_lt_aleph0 {c : Cardinal.{u}} (hc : c < Cardinal.aleph0) :
    IsAddLeftRegular c := fun _ _ h =>
  (Cardinal.add_right_inj_of_lt_aleph0 hc).mp (by simpa [add_comm] using h)

theorem ENat.isAddLeftRegular_of_ne_top {a : ℕ∞} (ha : a ≠ ⊤) : IsAddLeftRegular a :=
  ENat.add_right_injective_of_ne_top ha

end CardinalENatBridges

namespace Module

/-- An isomorphism-invariant function on `R`-modules. -/
structure IsoInvariant.{u, v, w} (R : Type u) [Ring R] (α : Type w) where
  /-- Value of the invariant on an `R`-module. -/
  eval : ∀ (X : Type v) [AddCommGroup X] [Module R X], α
  /-- Invariance under `R`-linear equivalences. -/
  map_equiv : ∀ {X Y : Type v} [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y],
    (X ≃ₗ[R] Y) → eval X = eval Y

/-- A short-exact-additive, isomorphism-invariant, subsingleton-vanishing invariant on
`R`-modules valued in an `AddCommMonoid`. -/
structure AdditiveInvariant.{u, v, w} (R : Type u) [Ring R] (α : Type w) [AddCommMonoid α]
    extends IsoInvariant.{u, v, w} R α where
  /-- Additivity on short exact sequences. -/
  add_of_exact : ∀ {X Y Z : Type v} [AddCommGroup X] [Module R X]
    [AddCommGroup Y] [Module R Y] [AddCommGroup Z] [Module R Z]
    (f : X →ₗ[R] Y) (g : Y →ₗ[R] Z),
    Function.Injective f → Function.Surjective g → Function.Exact f g →
    eval Y = eval X + eval Z
  /-- Vanishing on subsingleton modules. -/
  map_subsingleton : ∀ (X : Type v) [AddCommGroup X] [Module R X] [Subsingleton X],
    eval X = 0

namespace AdditiveInvariant

universe u v w

section General

variable {R : Type u} [Ring R] {α : Type w} [AddCommMonoid α]

/-- Construct an `AdditiveInvariant` from an `IsoInvariant` satisfying quotient additivity. -/
def ofQuotientAdd (base : IsoInvariant.{u, v, w} R α)
    (add_quotient : ∀ {X : Type v} [AddCommGroup X] [Module R X] (p : Submodule R X),
      base.eval X = base.eval ↥p + base.eval (X ⧸ p))
    (map_subsingleton : ∀ (X : Type v) [AddCommGroup X] [Module R X] [Subsingleton X],
      base.eval X = 0) : AdditiveInvariant.{u, v, w} R α where
  toIsoInvariant := base
  map_subsingleton := map_subsingleton
  add_of_exact {_ _ _} _ _ _ _ _ _ f g hf hg hfg := by
    have hker : LinearMap.range f = LinearMap.ker g := (LinearMap.exact_iff.mp hfg).symm
    have e₁ := (LinearEquiv.ofInjective f hf).trans (LinearEquiv.ofEq _ _ hker)
    have e₂ := (LinearMap.quotKerEquivRange g).trans
      ((LinearEquiv.ofEq _ _ (LinearMap.range_eq_top.mpr hg)).trans Submodule.topEquiv)
    rw [add_quotient (LinearMap.ker g), base.map_equiv e₁, base.map_equiv e₂]

variable (μ : AdditiveInvariant.{u, v, w} R α)

theorem add_quotient {M : Type v} [AddCommGroup M] [Module R M] (p : Submodule R M) :
    μ.eval M = μ.eval ↥p + μ.eval (M ⧸ p) :=
  μ.add_of_exact p.subtype p.mkQ Subtype.val_injective (Submodule.mkQ_surjective p)
    (LinearMap.exact_subtype_mkQ p)

theorem add_quotient_of_le {M : Type v} [AddCommGroup M] [Module R M]
    {p q : Submodule R M} (hpq : p ≤ q) :
    μ.eval ↥q = μ.eval ↥p + μ.eval (↥q ⧸ p.submoduleOf q) := by
  refine μ.add_of_exact (Submodule.inclusion hpq) (p.submoduleOf q).mkQ
    (Submodule.inclusion_injective hpq) (Submodule.mkQ_surjective _) fun x => ?_
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  exact ⟨fun hx => ⟨⟨x.1, hx⟩, rfl⟩, fun ⟨y, hy⟩ => hy ▸ y.2⟩

theorem map_prod (M₁ M₂ : Type v) [AddCommGroup M₁] [Module R M₁]
    [AddCommGroup M₂] [Module R M₂] :
    μ.eval (M₁ × M₂) = μ.eval M₁ + μ.eval M₂ :=
  μ.add_of_exact (LinearMap.inl R M₁ M₂) (LinearMap.snd R M₁ M₂)
    LinearMap.inl_injective Prod.snd_surjective fun ⟨_, _⟩ => by simp [eq_comm]

theorem map_submodule_of_eq_bot {M : Type v} [AddCommGroup M] [Module R M]
    {p : Submodule R M} (hp : p = ⊥) : μ.eval ↥p = 0 :=
  (μ.map_equiv (LinearEquiv.ofEq p ⊥ hp)).trans (μ.map_subsingleton _)

/-- Three-term subquotient additivity `μ (P / Q) = μ (M' / Q) + μ (P / M')` for `Q ≤ M' ≤ P`. -/
theorem subquotient_add_of_le {M : Type v} [AddCommGroup M] [Module R M]
    {P M' Q : Submodule R M} (hQM : Q ≤ M') (hMP : M' ≤ P) :
    μ.eval (↥P ⧸ Q.submoduleOf P) =
      μ.eval (↥M' ⧸ Q.submoduleOf M') + μ.eval (↥P ⧸ M'.submoduleOf P) := by
  let f : (↥M' ⧸ Q.submoduleOf M') →ₗ[R] (↥P ⧸ Q.submoduleOf P) :=
    Submodule.subquotientMap (LinearMap.id : M →ₗ[R] M) hMP inf_le_right
  let g : (↥P ⧸ Q.submoduleOf P) →ₗ[R] (↥P ⧸ M'.submoduleOf P) :=
    Submodule.subquotientMap (LinearMap.id : M →ₗ[R] M) le_rfl (inf_le_right.trans hQM)
  refine μ.add_of_exact f g ((Submodule.subquotientMap_injective_iff _ _ _).mpr inf_le_right)
    (fun z => Submodule.Quotient.induction_on _ z fun ⟨x, hx⟩ =>
      ⟨Submodule.Quotient.mk ⟨x, hx⟩, rfl⟩)
    fun z => Submodule.Quotient.induction_on _ z fun ⟨x, hx⟩ => ?_
  change g (Submodule.Quotient.mk ⟨x, hx⟩) = 0 ↔ _
  rw [Submodule.subquotientMap_mk, Submodule.Quotient.mk_eq_zero]
  refine ⟨fun hxM => ⟨Submodule.Quotient.mk ⟨x, hxM⟩, rfl⟩, fun ⟨w, hw⟩ =>
    Submodule.Quotient.induction_on _ w (fun ⟨y, hy⟩ h => ?_) hw⟩
  change x ∈ M'
  simpa [sub_sub_cancel] using sub_mem hy (hQM ((Submodule.Quotient.eq (Q.submoduleOf P)).mp h))

/-- Second-isomorphism-theorem evaluation `μ ((U ⊔ V) / V) = μ (U / (U ⊓ V))`. -/
theorem eval_sup_quotient_eq_inf {M : Type v} [AddCommGroup M] [Module R M]
    (U V : Submodule R M) :
    μ.eval (↥(U ⊔ V) ⧸ V.submoduleOf (U ⊔ V)) = μ.eval (↥U ⧸ (U ⊓ V).submoduleOf U) := by
  have e₁ : (↥U ⧸ (U ⊓ V).submoduleOf U) ≃ₗ[R]
      (↥U ⧸ Submodule.comap U.subtype U ⊓ Submodule.comap U.subtype V) :=
    Submodule.quotEquivOfEq _ _ (by ext ⟨x, hx⟩; simp [Submodule.submoduleOf])
  exact (μ.map_equiv (e₁.trans (LinearMap.quotientInfEquivSupQuotient U V))).symm

/-- General descending filtration telescoping for an antitone sequence of submodules. -/
theorem sum_Ico_quotient_add_of_antitone {M : Type v} [AddCommGroup M] [Module R M]
    {p : ℕ → Submodule R M} (hp : Antitone p) {a n : ℕ} (han : a ≤ n) :
    (∑ k ∈ Finset.Ico a n, μ.eval (↥(p k) ⧸ (p (k + 1)).submoduleOf (p k))) +
        μ.eval ↥(p n) = μ.eval ↥(p a) :=
  Finset.sum_Ico_add_eq_of_step (f := fun k => μ.eval ↥(p k)) han fun k _ _ => by
    rw [add_comm, ← μ.add_quotient_of_le (hp k.le_succ)]

/-- General ascending filtration telescoping for a monotone sequence of submodules. -/
theorem add_sum_Ico_quotient_of_monotone {M : Type v} [AddCommGroup M] [Module R M]
    {p : ℕ → Submodule R M} (hp : Monotone p) {a n : ℕ} (han : a ≤ n) :
    μ.eval ↥(p a) +
        ∑ k ∈ Finset.Ico a n, μ.eval (↥(p (k + 1)) ⧸ (p k).submoduleOf (p (k + 1))) =
      μ.eval ↥(p n) :=
  Finset.add_sum_Ico_eq_of_step (g := fun k => μ.eval ↥(p k)) han fun k _ _ =>
    μ.add_quotient_of_le (hp k.le_succ)

/-- Additivity of an `AdditiveInvariant` over finite suprema of an independent submodule family. -/
theorem eval_biSup_of_iSupIndep {M : Type v} [AddCommGroup M] [Module R M]
    {ι : Type*} {S : ι → Submodule R M} (hS : iSupIndep S) (s : Finset ι) :
    μ.eval ↥(⨆ i ∈ s, S i) = ∑ i ∈ s, μ.eval ↥(S i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using μ.map_submodule_of_eq_bot (p := (⨆ i ∈ (∅ : Finset ι), S i)) (by simp)
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, ← ih, μ.map_equiv (LinearEquiv.ofEq _ _ (Finset.iSup_insert a s S)),
      μ.add_quotient_of_le le_sup_right, μ.eval_sup_quotient_eq_inf, add_comm]
    have hdisj : S a ⊓ ⨆ i ∈ s, S i = ⊥ :=
      disjoint_iff.mp ((hS a).mono_right (iSup₂_le fun i hi =>
        le_iSup₂_of_le i (ne_of_mem_of_not_mem hi ha) le_rfl))
    congr 1
    exact (μ.map_equiv (Submodule.quotEquivOfEq _ ⊥ (by simp [Submodule.submoduleOf, hdisj]))).trans
      (μ.map_equiv (Submodule.quotEquivOfEqBot ⊥ rfl))

/-- Graded range additivity for any `AdditiveInvariant` when images of spanning pieces are
independent. -/
theorem eval_range_eq_sum_map_grade {M : Type*} {M' : Type v}
    [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R M'] {ι : Type*}
    {G : ι → Submodule R M} {s : Finset ι} (hG : ⨆ i ∈ s, G i = ⊤) {f : M →ₗ[R] M'}
    (hInd : iSupIndep fun i => (G i).map f) :
    μ.eval ↥(LinearMap.range f) = ∑ i ∈ s, μ.eval ↥((G i).map f) := by
  have hran : LinearMap.range f = ⨆ i ∈ s, (G i).map f := by
    rw [← Submodule.map_top, ← hG, Submodule.map_iSup]
    exact iSup_congr fun i => Submodule.map_iSup _ _
  exact (μ.map_equiv (LinearEquiv.ofEq _ _ hran)).trans (μ.eval_biSup_of_iSupIndep hInd s)

end General

/-- Module length `Module.length R` as an `AdditiveInvariant` valued in `ℕ∞`. -/
noncomputable def length (R : Type u) [Ring R] : AdditiveInvariant.{u, v, 0} R ℕ∞ where
  eval X _ _ := Module.length R X
  map_equiv e := e.length_eq
  add_of_exact f g hf hg hfg := Module.length_eq_add_of_exact f g hf hg hfg
  map_subsingleton _ _ _ _ := Module.length_eq_zero_iff.mpr inferInstance

@[simp]
theorem length_eval (R : Type u) [Ring R] (X : Type v) [AddCommGroup X] [Module R X] :
    (length R).eval X = Module.length R X :=
  rfl

/-- Module rank `Module.rank R` as an `AdditiveInvariant` valued in `Cardinal` for any ring
satisfying `[HasRankNullity R]`. -/
noncomputable def rank (R : Type u) [Ring R] [HasRankNullity.{v, u} R] :
    AdditiveInvariant.{u, v, v + 1} R Cardinal.{v} :=
  ofQuotientAdd
    ⟨fun X _ _ => Module.rank R X, fun e => e.rank_eq⟩
    (fun p => by rw [add_comm, HasRankNullity.rank_quotient_add_rank])
    (fun X _ _ _ => rank_subsingleton' R X)

@[simp]
theorem rank_eval (R : Type u) [Ring R] [HasRankNullity.{v, u} R]
    (X : Type v) [AddCommGroup X] [Module R X] :
    (rank R).eval X = Module.rank R X :=
  rfl

end AdditiveInvariant

end Module

/-- Discrete summation-by-parts for a nearest-neighbor shift on `Finset.range p`. -/
theorem Finset.sum_range_mul_shift {R : Type*} [NonUnitalNonAssocSemiring R]
    (p : ℕ) (c f : ℕ → R) :
    ∑ m ∈ Finset.range p, c m * ((if 0 < m then f (m - 1) else 0) +
        (if m + 1 < p then f (m + 1) else 0)) =
      ∑ m ∈ Finset.range p, ((if 0 < m then c (m - 1) else 0) +
        (if m + 1 < p then c (m + 1) else 0)) * f m := by
  cases p with
  | zero => simp
  | succ p =>
    simp_rw [mul_add, add_mul, Finset.sum_add_distrib]
    rw [add_comm]
    have h1 : ∑ m ∈ Finset.range (p + 1), c m * (if 0 < m then f (m - 1) else 0) =
        ∑ m ∈ Finset.range (p + 1), (if m + 1 < p + 1 then c (m + 1) else 0) * f m := by
      rw [Finset.sum_range_succ', Finset.sum_range_succ]
      simp only [lt_self_iff_false, ↓reduceIte, mul_zero, zero_mul, add_zero]
      exact Finset.sum_congr rfl fun m hm => by simp [Finset.mem_range.mp hm]
    have h2 : ∑ m ∈ Finset.range (p + 1), c m * (if m + 1 < p + 1 then f (m + 1) else 0) =
        ∑ m ∈ Finset.range (p + 1), (if 0 < m then c (m - 1) else 0) * f m := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ']
      simp only [lt_self_iff_false, ↓reduceIte, mul_zero, zero_mul, add_zero]
      exact Finset.sum_congr rfl fun m hm => by simp [Finset.mem_range.mp hm]
    rw [h1, h2]
