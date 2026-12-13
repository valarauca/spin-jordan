/-
Copyright (c) 2026 Spin-Jordan Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ForMathlib.LinearAlgebra.End.NilpotentHomology
import ForMathlib.RingTheory.GradedAlgebra.Bialgebra
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Finsupp.ToDFinsupp
import Mathlib.Data.ZMod.Basic
import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.LinearAlgebra.Finsupp.Defs
import Mathlib.LinearAlgebra.Finsupp.LSum
import Mathlib.LinearAlgebra.StdBasis

/-!
# Binomial-Vanishing Norms, Permutation Endomorphisms, and Orbit Splitting

Universal `[Ring R]` norm identities `(g - 1) ^ (n - 1) = ∑ k < n, g ^ k` and
`(g - 1) ^ n = g ^ n - 1` under middle-binomial vanishing, `Module.Basis.permEnd`, `regularShift`,
and the unified all-`k` orbit decomposition `Module.Basis.permEnd_sub_one_bottomLayerEquiv`.
-/

open LinearMap
open scoped DirectSum

/-- Prime-power middle binomials vanish in any `[NonAssocSemiring R]` with `(p : R) = 0`. -/
theorem choose_prime_pow_eq_zero_of_natCast_eq_zero {R : Type*} [NonAssocSemiring R] {p : ℕ}
    (hp : p.Prime) (hp0 : (p : R) = 0) (e k : ℕ) (hk₀ : 0 < k) (hk : k < p ^ e) :
    ((p ^ e).choose k : R) = 0 := by
  obtain ⟨m, hm⟩ := hp.dvd_choose_pow (Nat.ne_of_gt hk₀) (Nat.ne_of_lt hk)
  rw [hm, Nat.cast_mul, hp0, zero_mul]

theorem choose_prime_eq_zero_of_natCast_eq_zero {R : Type*} [NonAssocSemiring R] {p : ℕ}
    (hp : p.Prime) (hp0 : (p : R) = 0) {k : ℕ} (hk₀ : 0 < k) (hk : k < p) :
    (p.choose k : R) = 0 :=
  by simpa using choose_prime_pow_eq_zero_of_natCast_eq_zero hp hp0 1 k hk₀ (by simpa using hk)

theorem natCast_end_eq_zero_of_natCast_eq_zero {R M : Type*} [Semiring R] [AddCommMonoid M]
    [Module R M] {n : ℕ} (hn : (n : R) = 0) : (n : Module.End R M) = 0 :=
  LinearMap.ext fun x => by simp [Module.End.natCast_apply, ← Nat.cast_smul_eq_nsmul R n x, hn]

section RingNorm

variable {R : Type*} [Ring R] (g : R)

section BinomialPow

variable {n : ℕ} (hn : 1 ≤ n) (hchoose : ∀ k, 0 < k → k < n → (n.choose k : R) = 0)
include hn hchoose

/-- Over an arbitrary `[Ring R]`, if `(n.choose k : R) = 0` for `0 < k < n`, then
`(g - 1) ^ (n - 1) = ∑ k ∈ Finset.range n, g ^ k`. -/
theorem sub_one_pow_sub_one_eq_geom_sum_of_choose_eq_zero :
    (g - 1) ^ (n - 1) = ∑ k ∈ Finset.range n, g ^ k := by
  rw [sub_eq_add_neg, (Commute.neg_one_right g).add_pow, Nat.sub_add_cancel hn]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hmlt : m < n := Finset.mem_range.mp hm
  rw [natCast_choose_sub_one_eq_neg_one_pow hn hchoose hmlt, mul_assoc, ← pow_add,
    Nat.sub_add_cancel (Nat.le_sub_one_of_lt hmlt), neg_one_pow_sub_one_eq_one hn hchoose, mul_one]

/-- Over any `[Ring R]` with vanishing middle binomials, `(g - 1) ^ n = g ^ n - 1`. -/
theorem sub_one_pow_eq_pow_sub_one_of_choose_eq_zero : (g - 1) ^ n = g ^ n - 1 := by
  have h1 := sub_one_pow_sub_one_eq_geom_sum_of_choose_eq_zero g hn hchoose
  rw [show n = n - 1 + 1 by omega, pow_succ, h1, geom_sum_mul, Nat.sub_add_cancel hn]

theorem sub_one_pow_eq_zero_of_pow_eq_one (hg : g ^ n = 1) : (g - 1) ^ n = 0 := by
  rw [sub_one_pow_eq_pow_sub_one_of_choose_eq_zero g hn hchoose, hg, sub_self]

end BinomialPow

theorem sub_one_pow_sub_one_eq_geom_sum_prime_pow {p : ℕ} (hp : p.Prime) (hp0 : (p : R) = 0)
    (e : ℕ) : (g - 1) ^ (p ^ e - 1) = ∑ k ∈ Finset.range (p ^ e), g ^ k :=
  sub_one_pow_sub_one_eq_geom_sum_of_choose_eq_zero g (Nat.one_le_pow e p hp.pos)
    (choose_prime_pow_eq_zero_of_natCast_eq_zero hp hp0 e)

theorem sub_one_pow_eq_pow_sub_one_prime_pow {p : ℕ} (hp : p.Prime) (hp0 : (p : R) = 0) (e : ℕ) :
    (g - 1) ^ (p ^ e) = g ^ (p ^ e) - 1 :=
  sub_one_pow_eq_pow_sub_one_of_choose_eq_zero g (Nat.one_le_pow e p hp.pos)
    (choose_prime_pow_eq_zero_of_natCast_eq_zero hp hp0 e)

theorem sub_one_pow_sub_one_eq_geom_sum {p : ℕ} [hp : Fact p.Prime] [CharP R p] :
    (g - 1) ^ (p - 1) = ∑ k ∈ Finset.range p, g ^ k :=
  by simpa using sub_one_pow_sub_one_eq_geom_sum_prime_pow g hp.out (CharP.cast_eq_zero R p) 1

theorem sub_one_pow_eq_pow_sub_one {p : ℕ} [hp : Fact p.Prime] [CharP R p] :
    (g - 1) ^ p = g ^ p - 1 :=
  by simpa using sub_one_pow_eq_pow_sub_one_prime_pow g hp.out (CharP.cast_eq_zero R p) 1

end RingNorm

namespace Module.Basis

variable {R M ι : Type*} [Semiring R] [AddCommMonoid M] [Module R M] (b : Module.Basis ι R M)

/-- Endomorphism of `M` permuting a basis `b` by `σ : Equiv.Perm ι`. -/
noncomputable def permEnd (σ : Equiv.Perm ι) : Module.End R M :=
  b.repr.symm.toLinearMap ∘ₗ Finsupp.lmapDomain R R σ ∘ₗ b.repr.toLinearMap

@[simp]
theorem permEnd_apply (σ : Equiv.Perm ι) (i : ι) : b.permEnd σ (b i) = b (σ i) := by
  simp [permEnd, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]

theorem permEnd_repr (σ : Equiv.Perm ι) :
    b.repr.toLinearMap ∘ₗ b.permEnd σ = Finsupp.lmapDomain R R σ ∘ₗ b.repr.toLinearMap :=
  b.ext fun _ => by simp [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]

@[simp]
theorem permEnd_one : b.permEnd 1 = 1 := b.ext fun _ => by simp

@[simp]
theorem permEnd_mul (σ τ : Equiv.Perm ι) : b.permEnd (σ * τ) = b.permEnd σ * b.permEnd τ :=
  b.ext fun _ => by simp [Module.End.mul_apply]

@[simp]
theorem permEnd_pow (σ : Equiv.Perm ι) (k : ℕ) : b.permEnd σ ^ k = b.permEnd (σ ^ k) :=
  Nat.rec (by simp) (fun _ ih => by rw [pow_succ, pow_succ, ih, ← permEnd_mul]) k

end Module.Basis

namespace Module.End

/-- Regular cyclic shift endomorphism on `ZMod d → R` permuting the standard basis by `+ 1`. -/
noncomputable def regularShift (R : Type*) [Semiring R] (d : ℕ) [NeZero d] :
    Module.End R (ZMod d → R) :=
  (Pi.basisFun R (ZMod d)).permEnd (Equiv.addRight (1 : ZMod d))

section RegularShiftSemiring

variable {R : Type*} [Semiring R] {d : ℕ} [NeZero d]

@[simp]
theorem regularShift_apply (f : ZMod d → R) (a : ZMod d) :
    regularShift R d f a = f (a - 1) := by
  change (Finsupp.mapDomain (Equiv.addRight (1 : ZMod d)) ((Pi.basisFun R (ZMod d)).repr f)) a =
    f (a - 1)
  rw [Finsupp.mapDomain_equiv_apply, Pi.basisFun_repr]
  simp [sub_eq_add_neg]

theorem regularShift_pow_apply (k : ℕ) (f : ZMod d → R) (a : ZMod d) :
    (regularShift R d ^ k) f a = f (a - k) :=
  Nat.rec (fun _ => by simp) (fun _ ih a => by
    rw [pow_succ', Module.End.mul_apply, regularShift_apply, ih, Nat.cast_succ,
      sub_sub, add_comm (1 : ZMod d)]) k a

theorem regularShift_pow_self : regularShift R d ^ d = 1 :=
  LinearMap.ext fun _ => funext fun _ => by simp [regularShift_pow_apply]

end RegularShiftSemiring

section RegularShiftRing

variable {R : Type*} [Ring R] {d : ℕ} [NeZero d]
  (hchoose : ∀ k, 0 < k → k < d → (d.choose k : R) = 0)
include hchoose

theorem regularShift_sub_one_pow_self : (regularShift R d - 1) ^ d = 0 :=
  sub_one_pow_eq_zero_of_pow_eq_one (regularShift R d) (Nat.pos_of_ne_zero (NeZero.ne d))
    (fun k hk₀ hk => natCast_end_eq_zero_of_natCast_eq_zero (hchoose k hk₀ hk))
    regularShift_pow_self

theorem regularShift_sub_one_pow_sub_one_apply (f : ZMod d → R) (a : ZMod d) :
    ((regularShift R d - 1) ^ (d - 1)) f a = ∑ b : ZMod d, f b := by
  rw [sub_one_pow_sub_one_eq_geom_sum_of_choose_eq_zero (regularShift R d)
      (Nat.pos_of_ne_zero (NeZero.ne d))
      (fun k hk₀ hk => natCast_end_eq_zero_of_natCast_eq_zero (hchoose k hk₀ hk)),
    LinearMap.sum_apply, Finset.sum_apply]
  simp only [regularShift_pow_apply]
  rw [← Fin.sum_univ_eq_sum_range (fun k => f (a - k))]
  exact Fintype.sum_equiv
    { toFun := fun i : Fin d => a - (i.val : ZMod d)
      invFun := fun b => ⟨(a - b).val, ZMod.val_lt _⟩
      left_inv := fun i => Fin.ext (by simp [ZMod.val_natCast_of_lt i.isLt])
      right_inv := fun b => by simp } _ f fun _ => rfl

theorem isFreeNilpotent_regularShift_sub_one : IsFreeNilpotent (regularShift R d - 1) d := by
  refine (isFreeNilpotent_iff_pow_and_ker_le_range _ _).mpr
    ⟨regularShift_sub_one_pow_self hchoose, fun f hf => ⟨Pi.single 0 (f 0), funext fun a => ?_⟩⟩
  have hsub : ∀ (a : ZMod d) (k : ℕ), f (a - k) = f a := fun a =>
    Nat.rec (by simp) fun k ih => by
      have hstep : f (a - k - 1) = f (a - k) :=
        sub_eq_zero.mp (by simpa using congrFun (mem_ker.mp hf) (a - k))
      rw [Nat.cast_succ, ← sub_sub, hstep, ih]
  rw [regularShift_sub_one_pow_sub_one_apply hchoose, Finset.sum_pi_single']
  simpa [Finset.mem_univ] using hsub a a.val

/-- The top bottom-layer of `regularShift R d - 1` is canonically isomorphic to `R`. -/
noncomputable def regularShift_sub_one_bottomLayer_sub_one_equiv :
    BottomLayer (regularShift R d - 1) (d - 1) ≃ₗ[R] R :=
  (BottomLayer.equivRangeOfPowEqZero _
      (Eq.mp (congrArg (fun m => (regularShift R d - 1) ^ m = 0)
        (Nat.sub_add_cancel (Nat.pos_of_ne_zero (NeZero.ne d))).symm)
        (regularShift_sub_one_pow_self hchoose))).trans
    (LinearEquiv.ofBijective ((LinearMap.proj (R := R) (0 : ZMod d)).comp (Submodule.subtype _))
      ⟨(injective_iff_map_eq_zero _).mpr fun ⟨f, g, hg⟩ h0 => Subtype.ext (funext fun a => by
          change f a = 0
          rw [← hg, regularShift_sub_one_pow_sub_one_apply hchoose,
            (regularShift_sub_one_pow_sub_one_apply hchoose g 0).symm.trans
              ((congrFun hg 0).trans h0)]),
       fun r => ⟨⟨((regularShift R d - 1) ^ (d - 1)) (Pi.single 0 r), ⟨Pi.single 0 r, rfl⟩⟩,
          by simp [regularShift_sub_one_pow_sub_one_apply hchoose]⟩⟩)

theorem regularShift_sub_one_subsingleton_bottomLayer {k : ℕ} (hk : k ≠ d - 1) :
    Subsingleton (BottomLayer (regularShift R d - 1) k) :=
  (lt_or_gt_of_ne hk).elim
    (fun hlt => ((isFreeNilpotent_iff_subsingleton_bottomLayer _ d).mp
      (isFreeNilpotent_regularShift_sub_one hchoose)).2 k hlt)
    (fun hgt => (Layer.equivBottomLayer _ k).toEquiv.subsingleton_congr.mp
      (Layer.subsingleton_of_pow_eq_zero_of_le _ (regularShift_sub_one_pow_self hchoose)
        (by have := Nat.pos_of_ne_zero (NeZero.ne d); omega)))

end RegularShiftRing

section PermOrbits

variable {ι : Type*} (σ : Equiv.Perm ι)

/-- Orbit equivalence relation generated by `σ : Equiv.Perm ι`. -/
def sameCycleSetoid : Setoid ι where
  r := σ.SameCycle
  iseqv := ⟨Equiv.Perm.SameCycle.refl σ, fun h => h.symm, fun h₁ h₂ => h₁.trans h₂⟩

/-- Minimal period (size) of an orbit `c : Quotient (sameCycleSetoid σ)`. -/
noncomputable def orbitSize (c : Quotient (sameCycleSetoid σ)) : ℕ :=
  Function.minimalPeriod σ (Quotient.out c)

theorem minimalPeriod_dvd_of_pow_apply_eq {σ : Equiv.Perm ι} {n : ℕ} {i : ι}
    (h : (σ ^ n) i = i) : Function.minimalPeriod σ i ∣ n :=
  (show Function.IsPeriodicPt σ n i by
    simpa [Function.IsPeriodicPt, Function.IsFixedPt, Equiv.Perm.coe_pow] using h).minimalPeriod_dvd

theorem minimalPeriod_eq_of_sameCycle {σ : Equiv.Perm ι} {i j : ι}
    (h : σ.SameCycle i j) : Function.minimalPeriod σ i = Function.minimalPeriod σ j := by
  have hnat : ∀ n x, Function.minimalPeriod σ ((σ ^ n) x) = Function.minimalPeriod σ x :=
    Nat.rec (fun _ => rfl) fun _ ih x =>
      (Function.minimalPeriod_eq_minimalPeriod_iff.mpr fun _ => by
        simp [Function.IsPeriodicPt, Function.IsFixedPt, ← Function.iterate_succ_apply,
          Function.iterate_succ_apply', σ.injective.eq_iff, pow_succ']).trans (ih x)
  obtain ⟨z, rfl⟩ := h
  cases z with
  | ofNat n => exact (hnat n i).symm
  | negSucc n =>
    exact (congrArg (Function.minimalPeriod σ) (show (σ ^ (n + 1)) ((σ ^ Int.negSucc n) i) = i by
      simp [← Equiv.Perm.mul_apply, ← zpow_natCast, ← zpow_add, Int.negSucc_eq]).symm).trans
      (hnat (n + 1) _)

theorem orbitSize_mk (i : ι) :
    orbitSize σ (Quotient.mk (sameCycleSetoid σ) i) = Function.minimalPeriod σ i :=
  minimalPeriod_eq_of_sameCycle (Quotient.mk_out (s := sameCycleSetoid σ) i)

/-- Decomposition of `ι` into the disjoint union of its `σ`-orbits `ZMod (orbitSize σ c)`. -/
noncomputable def orbitSigmaEquiv {σ : Equiv.Perm ι} (hper : ∀ i, 0 < Function.minimalPeriod σ i) :
    (Σ c : Quotient (sameCycleSetoid σ), ZMod (orbitSize σ c)) ≃ ι :=
  have : ∀ c, NeZero (orbitSize σ c) := fun c => ⟨Nat.ne_of_gt (hper (Quotient.out c))⟩
  Equiv.ofBijective (fun p => (σ ^ p.2.val) (Quotient.out p.1))
    ⟨fun ⟨c₁, j₁⟩ ⟨c₂, j₂⟩ heq => by
      dsimp only at heq
      have hc : c₁ = c₂ := by
        rw [← Quotient.out_eq c₁, ← Quotient.out_eq c₂]
        exact Quotient.sound ⟨(j₁.val : ℤ) - (j₂.val : ℤ), by
          rw [sub_eq_add_neg, add_comm, zpow_add, zpow_neg, zpow_natCast, zpow_natCast,
            Equiv.Perm.mul_apply, heq, ← Equiv.Perm.mul_apply, inv_mul_cancel,
            Equiv.Perm.one_apply]⟩
      subst hc
      exact Sigma.ext rfl (heq_of_eq (ZMod.val_injective _
        (Function.iterate_injOn_Iio_minimalPeriod (by simpa [orbitSize] using ZMod.val_lt j₁)
          (by simpa [orbitSize] using ZMod.val_lt j₂) (by simpa [Equiv.Perm.coe_pow] using heq)))),
     fun i => by
      let c := Quotient.mk (sameCycleSetoid σ) i
      obtain ⟨z, hz⟩ : σ.SameCycle (Quotient.out c) i := Quotient.mk_out (s := sameCycleSetoid σ) i
      obtain ⟨m, hm⟩ : ∃ m : ℕ, (σ ^ m) (Quotient.out c) = i := by
        cases z with
        | ofNat n => exact ⟨n, by simpa using hz⟩
        | negSucc n =>
          refine ⟨(n + 1) * orbitSize σ c - (n + 1), (σ ^ (n + 1)).injective ?_⟩
          rw [← hz, Int.negSucc_eq, ← Equiv.Perm.mul_apply, ← pow_add]
          dsimp only [orbitSize]
          rw [Nat.add_sub_of_le (Nat.le_mul_of_pos_right _ (hper (Quotient.out c))),
            Equiv.Perm.coe_pow, (Function.isPeriodicPt_minimalPeriod σ _).const_mul (n + 1),
            ← zpow_natCast, ← Equiv.Perm.mul_apply, ← zpow_add, Nat.cast_add, Nat.cast_one,
            add_neg_cancel, zpow_zero, Equiv.Perm.one_apply]
      exact ⟨⟨c, (m : ZMod (orbitSize σ c))⟩, by
        change (σ ^ (m : ZMod (orbitSize σ c)).val) (Quotient.out c) = i
        rw [ZMod.val_natCast, Equiv.Perm.coe_pow]
        exact (Function.iterate_mod_minimalPeriod_eq (f := σ) (x := Quotient.out c) (n := m)).trans
          (by simpa [Equiv.Perm.coe_pow] using hm)⟩⟩

theorem orbitSigmaEquiv_add_one {σ : Equiv.Perm ι} (hper : ∀ i, 0 < Function.minimalPeriod σ i)
    (c : Quotient (sameCycleSetoid σ)) (j : ZMod (orbitSize σ c)) :
    orbitSigmaEquiv hper ⟨c, j + 1⟩ = σ (orbitSigmaEquiv hper ⟨c, j⟩) := by
  have : NeZero (orbitSize σ c) := ⟨Nat.ne_of_gt (hper (Quotient.out c))⟩
  change (σ ^ (j + 1).val) (Quotient.out c) = σ ((σ ^ j.val) (Quotient.out c))
  rw [show j + 1 = ((j.val + 1 : ℕ) : ZMod (orbitSize σ c)) by simp, ZMod.val_natCast]
  simp [orbitSize, Function.iterate_mod_minimalPeriod_eq, Function.iterate_succ_apply',
    Equiv.Perm.coe_pow]

end PermOrbits

/-- A permutation `σ` is `R`-regularly periodic if every element has a positive minimal period `d`
whose middle binomial coefficients `(d.choose k : R) = 0` vanish in `R`. -/
structure IsRegularPeriodic (R : Type*) [Semiring R] {ι : Type*} (σ : Equiv.Perm ι) : Prop where
  pos_minimalPeriod : ∀ i, 0 < Function.minimalPeriod σ i
  choose_eq_zero : ∀ i k, 0 < k → k < Function.minimalPeriod σ i →
    ((Function.minimalPeriod σ i).choose k : R) = 0

section RegularPeriodicConstructors

variable {R ι : Type*} [Semiring R] {σ : Equiv.Perm ι}

theorem IsRegularPeriodic.of_pow_prime_pow {p : ℕ} (hp : p.Prime) (hp0 : (p : R) = 0)
    (hper : ∀ i, ∃ e, (σ ^ (p ^ e)) i = i) : IsRegularPeriodic R σ :=
  ⟨fun i => by
     obtain ⟨e, he⟩ := hper i
     exact Function.minimalPeriod_pos_of_mem_periodicPts ⟨p ^ e, Nat.pow_pos hp.pos, by
       simpa [Function.IsPeriodicPt, Function.IsFixedPt, Equiv.Perm.coe_pow] using he⟩,
   fun i k hk₀ hk => by
     obtain ⟨_, he⟩ := hper i
     obtain ⟨m, _, hm⟩ := (Nat.dvd_prime_pow hp).mp (minimalPeriod_dvd_of_pow_apply_eq he)
     exact hm ▸ choose_prime_pow_eq_zero_of_natCast_eq_zero hp hp0 m k hk₀ (hm ▸ hk)⟩

theorem IsRegularPeriodic.of_pow_eq_one_orbits {n : ℕ} (hn : 1 ≤ n)
    (hchoose : ∀ k, 0 < k → k < n → (n.choose k : R) = 0)
    (hpow : σ ^ n = 1) (horb : ∀ i, σ i ≠ i → ∀ k, 0 < k → k < n → (σ ^ k) i ≠ i) :
    IsRegularPeriodic R σ := by
  have hpos : ∀ i, 0 < Function.minimalPeriod σ i := fun i =>
    Function.minimalPeriod_pos_of_mem_periodicPts ⟨n, hn, by
      simp [Function.IsPeriodicPt, Function.IsFixedPt, ← Equiv.Perm.coe_pow, hpow]⟩
  refine ⟨hpos, fun i k hk₀ hk => ?_⟩
  by_cases hfix : σ i = i
  · exact absurd hk (by rw [Function.minimalPeriod_eq_one_iff_isFixedPt.mpr hfix]; omega)
  · have heq : Function.minimalPeriod σ i = n := le_antisymm
      (Nat.le_of_dvd hn (minimalPeriod_dvd_of_pow_apply_eq (by simp [hpow])))
      (not_lt.mp fun hlt => horb i hfix _ (hpos i) hlt (by simp [Equiv.Perm.coe_pow]))
    exact heq ▸ hchoose k hk₀ (heq ▸ hk)

theorem IsRegularPeriodic.of_pow_prime_pow_eq_one {p : ℕ} [hp : Fact p.Prime] [CharP R p]
    {e : ℕ} (hpow : σ ^ (p ^ e) = 1) : IsRegularPeriodic R σ :=
  .of_pow_prime_pow hp.out (CharP.cast_eq_zero R p) fun _ => ⟨e, by simp [hpow]⟩

theorem IsRegularPeriodic.of_pow_prime_eq_one {p : ℕ} [hp : Fact p.Prime] [CharP R p]
    (hpow : σ ^ p = 1) : IsRegularPeriodic R σ :=
  .of_pow_prime_pow_eq_one (e := 1) (by simpa using hpow)

end RegularPeriodicConstructors

/-- Collapse a direct sum whose summands are `R` on `P i` and `Subsingleton` off `P i`
into `{i // P i} →₀ R`. -/
noncomputable def directSumEquivFinsuppSubtype {R ι : Type*} [Semiring R] {F : ι → Type*}
    [∀ i, AddCommMonoid (F i)] [∀ i, Module R (F i)] {P : ι → Prop}
    (e : ∀ i, P i → F i ≃ₗ[R] R) (hsub : ∀ i, ¬ P i → Subsingleton (F i)) :
    (⨁ i, F i) ≃ₗ[R] ({i // P i} →₀ R) := by
  classical
  let fwd : (⨁ i, F i) →ₗ[R] ({i // P i} →₀ R) := DirectSum.toModule R ι _ fun i =>
    if h : P i then (Finsupp.lsingle ⟨i, h⟩).comp (e i h).toLinearMap else 0
  let inv : ({i // P i} →₀ R) →ₗ[R] (⨁ i, F i) :=
    Finsupp.linearCombination R fun i : {i // P i} => DirectSum.lof R ι F i.1 ((e i.1 i.2).symm 1)
  exact LinearEquiv.ofLinearMap fwd inv
    (Finsupp.lhom_ext' fun ⟨_, hi⟩ => LinearMap.ext_ring (by simp [fwd, inv, hi]))
    (DirectSum.linearMap_ext R fun i => LinearMap.ext fun x => if hi : P i then by
      simp [fwd, inv, hi, ← map_smul]
    else by have := hsub i hi; simp [Subsingleton.elim x 0])

/-- Conjugation of `Finsupp.lmapDomain R R σ` to the direct sum of regular cyclic shifts. -/
noncomputable def finsuppEquivDirectSumOrbits (R : Type*) [Semiring R] {ι : Type*}
    {σ : Equiv.Perm ι} (hper : ∀ i, 0 < Function.minimalPeriod σ i) :
    (ι →₀ R) ≃ₗ[R] ⨁ c : Quotient (sameCycleSetoid σ), (ZMod (orbitSize σ c) → R) :=
  have : ∀ c, NeZero (orbitSize σ c) := fun c => ⟨Nat.ne_of_gt (hper (Quotient.out c))⟩
  ((Finsupp.domLCongr (orbitSigmaEquiv hper).symm).trans (sigmaFinsuppLequivDFinsupp R)).trans
    (DFinsupp.mapRange.linearEquiv fun c =>
      Finsupp.linearEquivFunOnFinite R R (ZMod (orbitSize σ c)))

theorem finsuppEquivDirectSumOrbits_intertwine (R : Type*) [Semiring R] {ι : Type*}
    {σ : Equiv.Perm ι} (hper : ∀ i, 0 < Function.minimalPeriod σ i) :
    let : ∀ c, NeZero (orbitSize σ c) := fun c => ⟨Nat.ne_of_gt (hper (Quotient.out c))⟩
    (finsuppEquivDirectSumOrbits R hper).toLinearMap ∘ₗ Finsupp.lmapDomain R R σ =
      DirectSum.lmap (fun c => regularShift R (orbitSize σ c)) ∘ₗ
        (finsuppEquivDirectSumOrbits R hper).toLinearMap := by
  classical
  have : ∀ c, NeZero (orbitSize σ c) := fun c => ⟨Nat.ne_of_gt (hper (Quotient.out c))⟩
  refine Finsupp.lhom_ext' fun i => LinearMap.ext_ring ?_
  obtain ⟨⟨c, j⟩, rfl⟩ := (orbitSigmaEquiv hper).surjective i
  have hsingle : ∀ a : ZMod (orbitSize σ c),
      (finsuppEquivDirectSumOrbits R hper) (Finsupp.single (orbitSigmaEquiv hper ⟨c, a⟩) 1) =
        DirectSum.of (fun c => ZMod (orbitSize σ c) → R) c (Pi.single a 1) := fun a => by
    ext c' x
    simp only [finsuppEquivDirectSumOrbits, LinearEquiv.trans_apply, Finsupp.domLCongr_single,
      Equiv.symm_apply_apply]
    change (Finsupp.single (⟨c, a⟩ : Σ c, ZMod (orbitSize σ c)) (1 : R)) ⟨c', x⟩ =
      DirectSum.of (fun c => ZMod (orbitSize σ c) → R) c (Pi.single a 1) c' x
    by_cases hcc : c = c'
    · subst hcc
      simp [Finsupp.single_apply, Pi.single_apply, eq_comm]
    · simp [DirectSum.of_eq_of_ne _ _ _ (Ne.symm hcc), hcc]
  simp only [comp_apply, LinearEquiv.coe_toLinearMap, Finsupp.lsingle_apply,
    Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, ← orbitSigmaEquiv_add_one hper c j]
  rw [hsingle (j + 1), hsingle j, DirectSum.lmap_of]
  exact congrArg (DirectSum.of _ c) (funext fun x => by simp [Pi.single_apply, sub_eq_iff_eq_add])

end Module.End

namespace Module.Basis

open Module.End

variable {R M ι : Type*} [Ring R] [AddCommGroup M] [Module R M]
  (b : Module.Basis ι R M) {σ : Equiv.Perm ι}

/-- Master orbit-decomposition equivalence for all `k : ℕ`:
`BottomLayer (b.permEnd σ - 1) k ≃ₗ[R] ({c // orbitSize σ c = k + 1} →₀ R)`. -/
noncomputable def permEnd_sub_one_bottomLayerEquiv (hreg : IsRegularPeriodic R σ) (k : ℕ) :
    BottomLayer (b.permEnd σ - 1) k ≃ₗ[R]
      ({c : Quotient (sameCycleSetoid σ) // orbitSize σ c = k + 1} →₀ R) := by
  classical
  have : ∀ c, NeZero (orbitSize σ c) := fun c => ⟨Nat.ne_of_gt (hreg.pos_minimalPeriod _)⟩
  let e := b.repr.trans (finsuppEquivDirectSumOrbits R hreg.pos_minimalPeriod)
  let N_sum : Module.End R (⨁ c, (ZMod (orbitSize σ c) → R)) :=
    DirectSum.lmap fun c => regularShift R (orbitSize σ c) - 1
  have hint : e.toLinearMap ∘ₗ (b.permEnd σ - 1) = N_sum ∘ₗ e.toLinearMap := by
    have hsub : N_sum = DirectSum.lmap (fun c => regularShift R (orbitSize σ c)) - 1 :=
      DirectSum.linearMap_ext R fun c => LinearMap.ext fun f => by simp [N_sum]
    rw [hsub, comp_sub, sub_comp, LinearEquiv.coe_trans, comp_assoc, b.permEnd_repr, ← comp_assoc,
      finsuppEquivDirectSumOrbits_intertwine, comp_assoc]
    simp only [Module.End.one_eq_id, comp_id, id_comp]
  have hch : ∀ c j, 0 < j → j < orbitSize σ c → ((orbitSize σ c).choose j : R) = 0 :=
    fun c => hreg.choose_eq_zero (Quotient.out c)
  refine ((BottomLayer.equiv e hint k).trans ((Layer.equivBottomLayer N_sum k).symm.trans
    ((Layer.directSumEquiv _ 0 k).trans
      (DFinsupp.mapRange.linearEquiv fun c => Layer.equivBottomLayer _ k)))).trans
    (directSumEquivFinsuppSubtype (fun c hc => ?_) (fun c hc =>
      regularShift_sub_one_subsingleton_bottomLayer (hch c)
        (by have := NeZero.pos (orbitSize σ c); omega)))
  have hk : k = orbitSize σ c - 1 := by omega
  exact (Submodule.subquotientEquivOfEq (by rw [hk]) (by rw [hk])).trans
    (regularShift_sub_one_bottomLayer_sub_one_equiv (hch c))

/-- Fixed-point characterization of `BottomLayer (b.permEnd σ - 1) 0`. -/
noncomputable def permEnd_sub_one_bottomLayer_zero_equiv (hreg : IsRegularPeriodic R σ) :
    BottomLayer (b.permEnd σ - 1) 0 ≃ₗ[R] ({i // σ i = i} →₀ R) :=
  (b.permEnd_sub_one_bottomLayerEquiv hreg 0).trans (Finsupp.domLCongr
    { toFun := fun ⟨c, hc⟩ => ⟨Quotient.out c, Function.minimalPeriod_eq_one_iff_isFixedPt.mp hc⟩
      invFun := fun ⟨i, hi⟩ =>
        ⟨Quotient.mk _ i, orbitSize_mk σ i ▸ Function.minimalPeriod_eq_one_iff_isFixedPt.mpr hi⟩
      left_inv := fun ⟨c, _⟩ => Subtype.ext (Quotient.out_eq c)
      right_inv := fun ⟨i, hi⟩ => Subtype.ext (by
        obtain ⟨z, hz⟩ : σ.SameCycle i _ := (Quotient.mk_out (s := sameCycleSetoid σ) i).symm
        exact hz.symm.trans (Int.induction_on z rfl
          (fun _ ih => by rw [add_comm, zpow_add, zpow_one, Equiv.Perm.mul_apply, ih, hi])
          (fun _ ih => by rw [sub_eq_add_neg, add_comm, zpow_add, zpow_neg_one,
            Equiv.Perm.mul_apply, ih, Equiv.Perm.inv_eq_iff_eq.mpr hi.symm]))) })

theorem permEnd_sub_one_subsingleton_bottomLayer (hreg : IsRegularPeriodic R σ) {k : ℕ}
    (hno : ∀ i, Function.minimalPeriod σ i ≠ k + 1) :
    Subsingleton (BottomLayer (b.permEnd σ - 1) k) :=
  have : IsEmpty {c : Quotient (sameCycleSetoid σ) // orbitSize σ c = k + 1} :=
    ⟨fun ⟨c, hc⟩ => hno (Quotient.out c) hc⟩
  (b.permEnd_sub_one_bottomLayerEquiv hreg k).toEquiv.subsingleton_congr.mpr inferInstance

/-- If every `σ`-orbit has the same regular period `n`, then `b.permEnd σ - 1` is `n`-free. -/
theorem isFreeNilpotent_permEnd_sub_one (hreg : IsRegularPeriodic R σ) {n : ℕ}
    (hper : ∀ i, Function.minimalPeriod σ i = n) :
    IsFreeNilpotent (b.permEnd σ - 1) n := by
  rcases isEmpty_or_nonempty ι with hempty | ⟨⟨i₀⟩⟩
  · have : Subsingleton M := b.repr.toEquiv.subsingleton_congr.mpr inferInstance
    exact IsFreeNilpotent.of_subsingleton _ n
  · refine (isFreeNilpotent_iff_subsingleton_bottomLayer _ n).mpr ⟨?_, fun k hk =>
      b.permEnd_sub_one_subsingleton_bottomLayer hreg fun i heq => by have := hper i; omega⟩
    exact sub_one_pow_eq_zero_of_pow_eq_one (b.permEnd σ) (hper i₀ ▸ hreg.pos_minimalPeriod i₀)
      (fun k hk₀ hk => natCast_end_eq_zero_of_natCast_eq_zero
        (hper i₀ ▸ hreg.choose_eq_zero i₀ k hk₀ (hper i₀ ▸ hk)))
      (by rw [b.permEnd_pow,
        show σ ^ n = 1 from Equiv.ext fun i => by simp [← hper i, Equiv.Perm.coe_pow],
        b.permEnd_one])

section PrimeOrbit

variable {p : ℕ} (hp : p.Prime) (hp0 : (p : R) = 0) (hpow : σ ^ p = 1)
include hp hp0 hpow

theorem isFreeNilpotent_permEnd_sub_one_prime (hfree : ∀ i, σ i ≠ i) :
    IsFreeNilpotent (b.permEnd σ - 1) p :=
  b.isFreeNilpotent_permEnd_sub_one (.of_pow_prime_pow hp hp0 fun _ => ⟨1, by simp [hpow]⟩)
    fun i => (Nat.dvd_prime hp).mp (minimalPeriod_dvd_of_pow_apply_eq (by rw [hpow]; rfl))
      |>.resolve_left fun h1 => hfree i (Function.minimalPeriod_eq_one_iff_isFixedPt.mp h1)

noncomputable def permEnd_sub_one_bottomLayer_zero_equiv_prime :
    BottomLayer (b.permEnd σ - 1) 0 ≃ₗ[R] ({i // σ i = i} →₀ R) :=
  b.permEnd_sub_one_bottomLayer_zero_equiv (.of_pow_prime_pow hp hp0 fun _ => ⟨1, by simp [hpow]⟩)

theorem permEnd_sub_one_subsingleton_bottomLayer_prime {k : ℕ} (hk1 : 1 ≤ k) (hkp : k < p - 1) :
    Subsingleton (BottomLayer (b.permEnd σ - 1) k) :=
  b.permEnd_sub_one_subsingleton_bottomLayer (.of_pow_prime_pow hp hp0 fun _ => ⟨1, by simp [hpow]⟩)
    fun i heq => by
      have := hp.two_le
      rcases (Nat.dvd_prime hp).mp (minimalPeriod_dvd_of_pow_apply_eq (i := i) (by rw [hpow]; rfl))
        with h1 | hp' <;> omega

end PrimeOrbit

end Module.Basis
