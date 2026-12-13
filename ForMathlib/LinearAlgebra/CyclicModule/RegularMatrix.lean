/-
Copyright (c) 2026 Spin-Jordan Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ForMathlib.LinearAlgebra.CyclicModule.RegularNorm
import ForMathlib.LinearAlgebra.End.FreeSubmoduleQuotient
import Mathlib.LinearAlgebra.Matrix.StdBasis
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Regular Matrix Conjugation on `gl_n`, `sl_n`, and `psl_n`

Over any ring `R` and any `[NeZero n]` with vanishing middle binomial coefficients
`∀ k, 0 < k → k < n → (n.choose k : R) = 0`:
* `Matrix.conjShift R n` (`X ↦ (a, b ↦ X (a - 1) (b - 1))`) satisfies
  `IsFreeNilpotent (conjShift - 1) n`, with `(conjShift - 1) ^ (n - 1)` having diagonal equal to
  `Matrix.trace` and mapping `Matrix.single 0 0 1` to `1`.

Over any commutative ring `R` and `n ≥ 2` with vanishing middle binomials (forcing `(n : R) = 0`):
* On `sl_n(R) = ker(trace)`: `BottomLayer (slShiftSubOne R n) (n - 2) ≃ₗ[R] R`,
  `BottomLayer (slShiftSubOne R n) (n - 1) ≃ₗ[R] ({d : ZMod n // d ≠ 0} → R)`, and `Subsingleton`
  for `k < n - 2`.
* `HasSocleHeight (slShiftSubOne R n) (R ∙ I) (n - 2)` with surjectivity onto `BottomLayer (n - 2)`,
  yielding on `psl_n(R) = sl_n(R) / (R ∙ I)`:
  `pslShiftSubOne ^ n = 0`, `BottomLayer (n - 1) ≃ₗ[R] ({d : ZMod n // d ≠ 0} → R)`, and
  uniformly for all `n ≥ 2` and `k < n - 1`:
  `BottomLayer (pslShiftSubOne R n _) k ≃ₗ[R] BottomLayer (JordanBlock.shift R (n - 2)) k`.
-/

open Module Module.End LinearMap

namespace Matrix

section ConjShiftDef

variable (R : Type*) [Semiring R] (n : ℕ) [NeZero n]

/-- Cyclic conjugation shift on `n × n` matrices: `(conjShift R n X) a b = X (a - 1) (b - 1)`. -/
noncomputable def conjShift : Module.End R (Matrix (ZMod n) (ZMod n) R) :=
  (Matrix.stdBasis R (ZMod n) (ZMod n)).permEnd
    (Equiv.prodCongr (Equiv.addRight (1 : ZMod n)) (Equiv.addRight (1 : ZMod n)))

@[simp] theorem conjShift_apply (X : Matrix (ZMod n) (ZMod n) R) (a b : ZMod n) :
    conjShift R n X a b = X (a - 1) (b - 1) := by
  have hsingle : ∀ i j : ZMod n,
      conjShift R n (Matrix.single i j (1 : R)) = Matrix.single (i + 1) (j + 1) 1 := fun i j => by
    rw [conjShift, ← Matrix.stdBasis_eq_single R i j, Module.Basis.permEnd_apply]
    simpa [Equiv.prodCongr_apply] using Matrix.stdBasis_eq_single R (i + 1) (j + 1)
  have hX : X = ∑ p : ZMod n × ZMod n, X p.1 p.2 • Matrix.single p.1 p.2 (1 : R) := by
    ext r c
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul, mul_ite,
      mul_one, mul_zero]
    rw [Finset.sum_eq_single (r, c) (fun q _ hq => by
      simp [show ¬ (q.1 = r ∧ q.2 = c) from fun ⟨h1, h2⟩ => hq (Prod.ext h1 h2)])
      (fun h => absurd (Finset.mem_univ _) h)]
    simp
  conv_lhs => rw [hX]
  rw [map_sum]
  simp only [map_smul, hsingle, Matrix.sum_apply, Matrix.smul_apply, Matrix.single_apply,
    smul_eq_mul, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single (a - 1, b - 1)
    (fun q _ hq => ite_eq_right_iff.mpr fun ⟨h1, h2⟩ =>
      absurd (Prod.ext (eq_sub_of_add_eq h1) (eq_sub_of_add_eq h2)) hq)
    (fun h => absurd (Finset.mem_univ _) h)]
  simp

theorem conjShift_pow_apply (k : ℕ) (X : Matrix (ZMod n) (ZMod n) R) (a b : ZMod n) :
    (conjShift R n ^ k) X a b = X (a - k) (b - k) := by
  induction k generalizing a b with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply, conjShift_apply, ih, Nat.cast_succ, sub_sub, sub_sub,
      add_comm (1 : ZMod n)]

theorem trace_conjShift (X : Matrix (ZMod n) (ZMod n) R) :
    (conjShift R n X).trace = X.trace := by
  simp only [Matrix.trace, Matrix.diag_apply, conjShift_apply]
  exact Fintype.sum_equiv (Equiv.subRight (1 : ZMod n)) _ _ fun _ => rfl

end ConjShiftDef

section ConjShiftRing

variable (R : Type*) [Ring R] {n : ℕ} [NeZero n]
  (hchoose : ∀ k, 0 < k → k < n → (n.choose k : R) = 0)
include hchoose

theorem isFreeNilpotent_conjShift_sub_one : IsFreeNilpotent (conjShift R n - 1) n := by
  let σ : Equiv.Perm (ZMod n × ZMod n) :=
    Equiv.prodCongr (Equiv.addRight (1 : ZMod n)) (Equiv.addRight (1 : ZMod n))
  have hpow : ∀ k : ℕ, ∀ p : ZMod n × ZMod n, (σ ^ k) p = (p.1 + k, p.2 + k) := fun k p => by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, ih]
      simp [σ, Nat.cast_succ, add_assoc]
  have hper : ∀ p : ZMod n × ZMod n, Function.minimalPeriod σ p = n := fun p => by
    have hfix : (σ ^ n) p = p := by
      rw [hpow]
      simp
    have hdvd1 : Function.minimalPeriod σ p ∣ n := minimalPeriod_dvd_of_pow_apply_eq hfix
    have hiter : (σ ^ Function.minimalPeriod σ p) p = p := by
      rw [Equiv.Perm.coe_pow]
      exact Function.iterate_minimalPeriod
    rw [hpow] at hiter
    have hcast : (Function.minimalPeriod σ p : ZMod n) = 0 := by
      have h1 := congrArg Prod.fst hiter
      simpa using h1
    have hdvd2 : n ∣ Function.minimalPeriod σ p := (ZMod.natCast_eq_zero_iff _ _).mp hcast
    exact Nat.dvd_antisymm hdvd1 hdvd2
  exact (Matrix.stdBasis R (ZMod n) (ZMod n)).isFreeNilpotent_permEnd_sub_one
    ⟨fun p => by rw [hper p]; exact NeZero.pos n,
     fun p k hk0 hk => by rw [hper p] at hk ⊢; exact hchoose k hk0 hk⟩
    hper

theorem conjShift_sub_one_pow_sub_one_apply (X : Matrix (ZMod n) (ZMod n) R) (a b : ZMod n) :
    (((conjShift R n - 1) ^ (n - 1)) X) a b = ∑ k : ZMod n, X (a - k) (b - k) := by
  rw [sub_one_pow_sub_one_eq_geom_sum_of_choose_eq_zero (conjShift R n) (NeZero.pos n)
    (fun k hk0 hk => natCast_end_eq_zero_of_natCast_eq_zero (hchoose k hk0 hk))]
  simp only [LinearMap.sum_apply, Matrix.sum_apply, conjShift_pow_apply]
  rw [← Fin.sum_univ_eq_sum_range (fun k : ℕ => X (a - (k : ZMod n)) (b - (k : ZMod n))) n]
  let e : Fin n ≃ ZMod n :=
    { toFun := fun i => (i.1 : ZMod n)
      invFun := fun z => ⟨z.val, ZMod.val_lt z⟩
      left_inv := fun i => Fin.ext (ZMod.val_natCast_of_lt i.2)
      right_inv := fun z => ZMod.natCast_zmod_val z }
  exact Fintype.sum_equiv e _ _ fun _ => rfl

theorem conjShift_sub_one_pow_sub_one_diag (X : Matrix (ZMod n) (ZMod n) R) (a : ZMod n) :
    (((conjShift R n - 1) ^ (n - 1)) X) a a = X.trace := by
  rw [conjShift_sub_one_pow_sub_one_apply R hchoose]
  exact Fintype.sum_equiv (Equiv.subLeft a) _ _ fun _ => rfl

theorem conjShift_sub_one_pow_sub_one_single :
    ((conjShift R n - 1) ^ (n - 1)) (Matrix.single (0 : ZMod n) (0 : ZMod n) (1 : R)) = 1 := by
  ext a b
  rw [conjShift_sub_one_pow_sub_one_apply R hchoose]
  rw [Finset.sum_eq_single a
    (fun k _ hka => by
      rw [Matrix.single_apply]
      exact ite_eq_right_iff.mpr fun h => absurd (sub_eq_zero.mp h.1.symm).symm hka)
    (fun h => absurd (Finset.mem_univ _) h)]
  simp only [Matrix.single_apply, sub_self, true_and, Matrix.one_apply]
  exact if_congr (by rw [eq_comm, sub_eq_zero, eq_comm]) rfl rfl

end ConjShiftRing

section SlPsl

variable (R : Type*) [CommRing R] (n : ℕ) [NeZero n]

/-- Traceless `n × n` matrices `sl_n(R) = ker(trace)`. -/
def slSubmodule : Submodule R (Matrix (ZMod n) (ZMod n) R) :=
  LinearMap.ker (Matrix.traceLinearMap (ZMod n) R R)

theorem conjShift_sub_one_mem_slSubmodule (X : Matrix (ZMod n) (ZMod n) R) :
    (conjShift R n - 1) X ∈ slSubmodule R n := by
  change ((conjShift R n - 1) X).trace = 0
  rw [LinearMap.sub_apply, Module.End.one_apply, Matrix.trace_sub, trace_conjShift, sub_self]

/-- Restriction of `conjShift R n - 1` to `sl_n(R)`. -/
noncomputable def slShiftSubOne : Module.End R ↥(slSubmodule R n) :=
  (conjShift R n - 1).restrict fun X _ => conjShift_sub_one_mem_slSubmodule R n X

@[simp] theorem coe_slShiftSubOne_apply (X : ↥(slSubmodule R n)) :
    (slShiftSubOne R n X : Matrix (ZMod n) (ZMod n) R) = (conjShift R n - 1) X.1 := rfl

theorem coe_slShiftSubOne_pow_apply (k : ℕ) (X : ↥(slSubmodule R n)) :
    ((slShiftSubOne R n ^ k) X : Matrix (ZMod n) (ZMod n) R) = ((conjShift R n - 1) ^ k) X.1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply, coe_slShiftSubOne_apply, ih, pow_succ',
      Module.End.mul_apply]

theorem trace_single_zero (r : R) :
    (Matrix.single (0 : ZMod n) (0 : ZMod n) r).trace = r := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.single_apply]
  rw [Finset.sum_eq_single (0 : ZMod n)
    (fun a _ ha => ite_eq_right_iff.mpr fun h => absurd h.1.symm ha)
    (fun h => absurd (Finset.mem_univ _) h)]
  simp

/-- Short exact sequence `0 → sl_n(R) → gl_n(R) →[trace] R → 0` intertwining `conjShift - 1`. -/
noncomputable def slShortExact :
    ShortExact (slShiftSubOne R n) (conjShift R n - 1) (0 : Module.End R R) where
  i := (slSubmodule R n).subtype
  q := Matrix.traceLinearMap (ZMod n) R R
  injective_i := Subtype.val_injective
  surjective_q r := ⟨Matrix.single 0 0 r, trace_single_zero R n r⟩
  exact := by
    rw [LinearMap.exact_iff, Submodule.range_subtype]
    rfl
  intertwine_i := rfl
  intertwine_q := LinearMap.ext fun X => conjShift_sub_one_mem_slSubmodule R n X

theorem one_mem_slSubmodule (hn0 : (n : R) = 0) :
    (1 : Matrix (ZMod n) (ZMod n) R) ∈ slSubmodule R n := by
  change (1 : Matrix (ZMod n) (ZMod n) R).trace = 0
  rw [Matrix.trace_one, ZMod.card, hn0]

/-- The identity matrix viewed as an element of `sl_n(R)` when `(n : R) = 0`. -/
def oneSl (hn0 : (n : R) = 0) : ↥(slSubmodule R n) := ⟨1, one_mem_slSubmodule R n hn0⟩

theorem slShiftSubOne_oneSl (hn0 : (n : R) = 0) : slShiftSubOne R n (oneSl R n hn0) = 0 :=
  Subtype.ext (Matrix.ext fun a b => by
    change ((conjShift R n - 1) (1 : Matrix (ZMod n) (ZMod n) R)) a b = 0
    simp only [LinearMap.sub_apply, Module.End.one_apply, Matrix.sub_apply, conjShift_apply,
      Matrix.one_apply, sub_eq_zero]
    exact if_congr (sub_left_inj (a := (1 : ZMod n))) rfl rfl)

/-- The projective traceless quotient `psl_n(R) = sl_n(R) / (R ∙ I)`. -/
abbrev pslQuotient (hn0 : (n : R) = 0) := ↥(slSubmodule R n) ⧸ (R ∙ oneSl R n hn0)

/-- Conjugation shift minus `1` induced on `psl_n(R)`. -/
noncomputable def pslShiftSubOne (hn0 : (n : R) = 0) : Module.End R (pslQuotient R n hn0) :=
  Submodule.mapQ (R ∙ oneSl R n hn0) (R ∙ oneSl R n hn0) (slShiftSubOne R n)
    (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (by simp [slShiftSubOne_oneSl])))

/-- `R ≃ₗ[R] R ∙ I` inside `sl_n(R)` when `(n : R) = 0` (`n ≠ 0`). -/
noncomputable def oneSlSpanEquiv (hn0 : (n : R) = 0) : R ≃ₗ[R] ↥(R ∙ oneSl R n hn0) :=
  LinearEquiv.ofBijective
    ((LinearMap.toSpanSingleton R ↥(slSubmodule R n) (oneSl R n hn0)).codRestrict _
      fun r => Submodule.mem_span_singleton.mpr ⟨r, rfl⟩)
    ⟨fun r₁ r₂ h => by
      have h00 := congrArg (fun x : ↥(R ∙ oneSl R n hn0) => x.1.1 0 0) h
      change (r₁ • (1 : Matrix (ZMod n) (ZMod n) R)) 0 0 =
        (r₂ • (1 : Matrix (ZMod n) (ZMod n) R)) 0 0 at h00
      simpa using h00,
     fun ⟨x, hx⟩ => by
      obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hx
      exact ⟨r, Subtype.ext rfl⟩⟩

end SlPsl

section BinomialVanishing

variable (R : Type*) [CommRing R] {n : ℕ} [NeZero n] (hn : 2 ≤ n)
  (hchoose : ∀ k, 0 < k → k < n → (n.choose k : R) = 0)
include hn hchoose

omit [NeZero n] in
theorem natCast_eq_zero_of_choose : (n : R) = 0 := by
  simpa [Nat.choose_one_right] using hchoose 1 (by omega) (by omega)

/-- `BottomLayer (slShiftSubOne R n) (n - 2) ≃ₗ[R] R`. -/
noncomputable def slShiftSubOne_bottomLayer_sub_two_equiv :
    BottomLayer (slShiftSubOne R n) (n - 2) ≃ₗ[R] R :=
  ((slShortExact R n).hellerEquiv (isFreeNilpotent_conjShift_sub_one R hchoose)
    (k := n - 2) (by omega)).symm.trans
    ((Submodule.subquotientEquivOfEq (by rw [Nat.sub_self]) (by rw [Nat.sub_self])).trans
      BottomLayer.zeroZeroEquiv)

theorem slShiftSubOne_subsingleton_bottomLayer {k : ℕ} (hk : k < n - 2) :
    Subsingleton (BottomLayer (slShiftSubOne R n) k) :=
  ((slShortExact R n).hellerEquiv (isFreeNilpotent_conjShift_sub_one R hchoose)
    (k := k) (by omega)).toEquiv.subsingleton_congr.mp
    (BottomLayer.subsingleton_zero (by omega))

/-- `BottomLayer (slShiftSubOne R n) (n - 1) ≃ₗ[R] ({d : ZMod n // d ≠ 0} → R)`. -/
noncomputable def slShiftSubOne_bottomLayer_sub_one_equiv :
    BottomLayer (slShiftSubOne R n) (n - 1) ≃ₗ[R] ({d : ZMod n // d ≠ 0} → R) := by
  have hpow : slShiftSubOne R n ^ (n - 1 + 1) = 0 := by
    rw [Nat.sub_add_cancel (by omega)]
    exact (slShortExact R n).pow_eq_zero_left
      (isFreeNilpotent_conjShift_sub_one R hchoose).pow_eq_zero
  let fwd : ↥(range (slShiftSubOne R n ^ (n - 1))) →ₗ[R] ({d : ZMod n // d ≠ 0} → R) :=
    { toFun := fun Y d => Y.1.1 0 d.1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let liftMat : ({d : ZMod n // d ≠ 0} → R) →ₗ[R] ↥(slSubmodule R n) :=
    { toFun := fun f =>
        ⟨Matrix.of fun a b => if a = 0 then (if h : b ≠ 0 then f ⟨b, h⟩ else 0) else 0, by
          change (Matrix.of fun a b =>
            if a = 0 then (if h : b ≠ 0 then f ⟨b, h⟩ else 0) else 0).trace = 0
          refine Finset.sum_eq_zero fun a _ => ?_
          by_cases ha : a = 0 <;> simp [ha]⟩
      map_add' := fun f g => Subtype.ext (Matrix.ext fun a b => by
        by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> simp [ha, hb])
      map_smul' := fun r f => Subtype.ext (Matrix.ext fun a b => by
        by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> simp [ha, hb]) }
  let inv : ({d : ZMod n // d ≠ 0} → R) →ₗ[R] ↥(range (slShiftSubOne R n ^ (n - 1))) :=
    (slShiftSubOne R n ^ (n - 1)).rangeRestrict.comp liftMat
  have hinv_eval : ∀ (f : {d : ZMod n // d ≠ 0} → R) (a b : ZMod n),
      (inv f).1.1 a b = if h : b - a ≠ 0 then f ⟨b - a, h⟩ else 0 := fun f a b => by
    change ((slShiftSubOne R n ^ (n - 1)) (liftMat f)).1 a b = _
    rw [coe_slShiftSubOne_pow_apply, conjShift_sub_one_pow_sub_one_apply R hchoose]
    simp only [liftMat, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply]
    rw [Finset.sum_eq_single a
      (fun k _ hka => ite_eq_right_iff.mpr fun h => absurd (sub_eq_zero.mp h).symm hka)
      (fun h => absurd (Finset.mem_univ _) h)]
    simp
  refine (BottomLayer.equivRangeOfPowEqZero (slShiftSubOne R n) hpow).trans
    { fwd with
      invFun := inv
      left_inv := fun ⟨Y, X, hXY⟩ => Subtype.ext (Subtype.ext (Matrix.ext fun a b => ?_))
      right_inv := fun f => funext fun d => by simp [fwd, hinv_eval, d.2] }
  change (inv (fwd ⟨Y, X, hXY⟩)).1.1 a b = Y.1 a b
  rw [hinv_eval]
  have hY : ∀ r c : ZMod n, Y.1 r c = ∑ k : ZMod n, X.1 (r - k) (c - k) := fun r c => by
    rw [← hXY, coe_slShiftSubOne_pow_apply, conjShift_sub_one_pow_sub_one_apply R hchoose]
  split_ifs with hba
  · change Y.1 0 (b - a) = Y.1 a b
    rw [hY 0 (b - a), hY a b]
    refine Fintype.sum_equiv (Equiv.addRight a) _ _ fun k => ?_
    simp [sub_sub, add_comm]
  · have hab : a = b := (sub_eq_zero.mp (not_not.mp hba)).symm
    subst hab
    rw [← hXY, coe_slShiftSubOne_pow_apply, conjShift_sub_one_pow_sub_one_diag R hchoose]
    exact X.2.symm

/-- `R ∙ I` has socle height `n - 2` for `slShiftSubOne R n`. -/
theorem hasSocleHeight_oneSl :
    HasSocleHeight (slShiftSubOne R n) (R ∙ oneSl R n (natCast_eq_zero_of_choose R hn hchoose))
      (n - 2) := by
  refine HasSocleHeight.of_subsingleton_lt_sub_two hn
    (fun _ hk => slShiftSubOne_subsingleton_bottomLayer R hn hchoose hk)
    (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (slShiftSubOne_oneSl R n _))) ?_
  rw [Submodule.disjoint_def]
  rintro y hyS ⟨X, hX⟩
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hyS
  have hc : c = 0 := by
    have h00 := congrArg (fun M : ↥(slSubmodule R n) => M.1 0 0) hX
    rw [coe_slShiftSubOne_pow_apply, conjShift_sub_one_pow_sub_one_diag R hchoose] at h00
    have htr : X.1.trace = 0 := X.2
    simpa [oneSl, htr] using h00.symm
  simp [hc]

/-- `R ∙ I` surjects onto `BottomLayer (slShiftSubOne R n) (n - 2)`. -/
theorem slShiftSubOne_ker_inf_range_le_oneSl :
    ker (slShiftSubOne R n) ⊓ range (slShiftSubOne R n ^ (n - 2)) ≤
      (R ∙ oneSl R n (natCast_eq_zero_of_choose R hn hchoose)) ⊔
        range (slShiftSubOne R n ^ (n - 1)) := by
  let x : Matrix (ZMod n) (ZMod n) R := Matrix.single 0 0 1
  let a : ↥(slSubmodule R n) := ⟨(conjShift R n - 1) x, conjShift_sub_one_mem_slSubmodule R n x⟩
  have ha_pow : (slShiftSubOne R n ^ (n - 2)) a =
      oneSl R n (natCast_eq_zero_of_choose R hn hchoose) :=
    Subtype.ext (by
      rw [coe_slShiftSubOne_pow_apply]
      change ((conjShift R n - 1) ^ (n - 2)) ((conjShift R n - 1) x) = 1
      rw [← Module.End.mul_apply, ← pow_succ, show n - 2 + 1 = n - 1 by omega]
      exact conjShift_sub_one_pow_sub_one_single R hchoose)
  have h := (slShortExact R n).ker_inf_range_le_span_sup_range_of_isFreeNilpotent
    (isFreeNilpotent_conjShift_sub_one R hchoose) (k := n - 2) (by omega)
    (x := x) (a := a) (by simp [Module.End.one_eq_id]) rfl
    (by simp [slShortExact, x])
  rwa [ha_pow, show n - 2 + 1 = n - 1 by omega] at h

/-- `BottomLayer (pslShiftSubOne R n _) (n - 1) ≃ₗ[R] ({d : ZMod n // d ≠ 0} → R)`. -/
noncomputable def pslShiftSubOne_bottomLayer_sub_one_equiv :
    BottomLayer (pslShiftSubOne R n (natCast_eq_zero_of_choose R hn hchoose)) (n - 1) ≃ₗ[R]
      ({d : ZMod n // d ≠ 0} → R) :=
  ((hasSocleHeight_oneSl R hn hchoose).bottomLayer_quot_sub_one_equiv hn).trans
    (slShiftSubOne_bottomLayer_sub_one_equiv R hn hchoose)

theorem pslShiftSubOne_pow_eq_zero :
    pslShiftSubOne R n (natCast_eq_zero_of_choose R hn hchoose) ^ n = 0 :=
  (hasSocleHeight_oneSl R hn hchoose).shortExact.pow_eq_zero_right
    ((slShortExact R n).pow_eq_zero_left
      (isFreeNilpotent_conjShift_sub_one R hchoose).pow_eq_zero)

/-- Uniform all-`n ≥ 2` bottom-layer equivalence
`BottomLayer (pslShiftSubOne R n _) k ≃ₗ[R] BottomLayer (JordanBlock.shift R (n - 2)) k`
for all `k < n - 1`. -/
noncomputable def pslShiftSubOne_bottomLayerEquiv_shift {k : ℕ} (hk : k < n - 1) :
    BottomLayer (pslShiftSubOne R n (natCast_eq_zero_of_choose R hn hchoose)) k ≃ₗ[R]
      BottomLayer (JordanBlock.shift R (n - 2)) k :=
  (hasSocleHeight_oneSl R hn hchoose).bottomLayerQuotEquivShift hn
    ((slShortExact R n).pow_eq_zero_left
      (isFreeNilpotent_conjShift_sub_one R hchoose).pow_eq_zero)
    (fun _ hlt => slShiftSubOne_subsingleton_bottomLayer R hn hchoose hlt)
    (slShiftSubOne_ker_inf_range_le_oneSl R hn hchoose)
    (oneSlSpanEquiv R n (natCast_eq_zero_of_choose R hn hchoose)).symm hk

end BinomialVanishing

end Matrix
