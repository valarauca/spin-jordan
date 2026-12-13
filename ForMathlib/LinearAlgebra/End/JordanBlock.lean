/-
Copyright (c) 2026 Spin-Jordan Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ForMathlib.LinearAlgebra.CyclicModule.RegularNorm
import ForMathlib.LinearAlgebra.End.AdjoinRootConjugation
import ForMathlib.LinearAlgebra.End.BottomLayer
import ForMathlib.LinearAlgebra.End.LayerSplit
import ForMathlib.LinearAlgebra.End.NilpotentHomology
import Mathlib.LinearAlgebra.Trace

/-!
# Canonical Nilpotent Jordan Blocks and Jordan Normal Form over Division Rings

Canonical lower-shift Jordan block `JordanBlock.shift R d` on `Fin d → R` (`e_i ↦ e_{i+1}`,
`e_{d-1} ↦ 0`), uniform at `d = 0`: shift/unipotent API, kernels/ranges, `IsFreeNilpotent`,
`bottomLayerEquiv`, `bottomLayer_map_shift_eq_zero_iff`, `unip_pow_sub_one_of_choose_eq_zero`,
`isUnit_of_comm_shift`, cyclic maps `ofKerPow`/`toOfCompPow`, `adjoinRootEquiv`,
`comm_shift_eq_sum_pow`, `trace_of_comm_shift`, and `[DivisionRing K]` Jordan normal form
`exists_jordanDecomposition`.
-/

open LinearMap Module.End
open scoped Polynomial

namespace JordanBlock

section SemiringShift

variable (R : Type*) [Semiring R]

/-- Canonical lower-shift Jordan block on `Fin d → R` (`e_i ↦ e_{i+1}`, `e_{d-1} ↦ 0`). -/
def shift (d : ℕ) : Module.End R (Fin d → R) where
  toFun v i := if h : 0 < i.1 then v ⟨i.1 - 1, by omega⟩ else 0
  map_add' u v := funext fun i => by
    dsimp only [Pi.add_apply]
    split_ifs <;> simp
  map_smul' r v := funext fun i => by
    dsimp only [Pi.smul_apply, RingHom.id_apply]
    split_ifs <;> simp

/-- Canonical unipotent Jordan block `1 + shift R d`. -/
def unip (d : ℕ) : Module.End R (Fin d → R) := 1 + shift R d

@[simp]
theorem shift_apply {d : ℕ} (v : Fin d → R) (i : Fin d) :
    shift R d v i = if h : 0 < i.1 then v ⟨i.1 - 1, by omega⟩ else 0 := rfl

theorem shift_pow_apply {d : ℕ} (m : ℕ) (v : Fin d → R) (i : Fin d) :
    (shift R d ^ m) v i = if h : m ≤ i.1 then v ⟨i.1 - m, by omega⟩ else 0 := by
  induction m generalizing i with
  | zero => simp [Module.End.one_eq_id]
  | succ m ih =>
    rw [pow_succ', Module.End.mul_apply, shift_apply]
    split_ifs with h1 h2
    · rw [ih, dite_eq_left (by dsimp; omega)]
      exact congrArg v (Fin.ext (by dsimp; omega))
    · rw [ih, dite_eq_right (by dsimp; omega)]
    · omega
    · rfl

theorem shift_pow_single {d : ℕ} (m : ℕ) (k : Fin d) (c : R) :
    (shift R d ^ m) (Pi.single k c) =
      if h : k.1 + m < d then Pi.single ⟨k.1 + m, h⟩ c else 0 := by
  ext i
  rw [shift_pow_apply]
  split_ifs with h1 h2
  · simp [Pi.single_apply, Fin.ext_iff, show i.1 - m = k.1 ↔ i.1 = k.1 + m by omega]
  · simp [Fin.ext_iff, show i.1 - m ≠ k.1 by omega]
  · simp [Fin.ext_iff, show i.1 ≠ k.1 + m by omega]
  · rfl

theorem shift_single {d : ℕ} (k : Fin d) (c : R) :
    shift R d (Pi.single k c) =
      if h : k.1 + 1 < d then Pi.single ⟨k.1 + 1, h⟩ c else 0 := by
  simpa using shift_pow_single R 1 k c

theorem shift_pow_single_zero {d : ℕ} (hd : 1 ≤ d) (k : Fin d) (c : R) :
    (shift R d ^ k.1) (Pi.single ⟨0, hd⟩ c) = Pi.single k c := by
  rw [shift_pow_single, dite_eq_left (by simp : 0 + k.1 < d)]
  exact congrArg (Pi.single · c) (Fin.ext (by simp))

theorem shift_pow_self (d : ℕ) : shift R d ^ d = 0 :=
  LinearMap.ext fun v => funext fun i => by
    rw [shift_pow_apply, dite_eq_right (not_le.mpr i.2)]
    rfl

theorem shift_pow_eq_zero_of_le {d n : ℕ} (h : d ≤ n) : shift R d ^ n = 0 := by
  rw [← Nat.add_sub_cancel' h, pow_add, shift_pow_self, zero_mul]

/-- Any endomorphism commuting with `shift R d` is determined on basis vectors by `T e₀`. -/
theorem comm_shift_single {d : ℕ} (hd : 1 ≤ d) {T : Module.End R (Fin d → R)}
    (hT : Commute T (shift R d)) (k : Fin d) :
    T (Pi.single k 1) = (shift R d ^ k.1) (T (Pi.single ⟨0, hd⟩ 1)) := by
  rw [← shift_pow_single_zero R hd k 1, ← Module.End.mul_apply, (hT.pow_right k.1).eq,
    Module.End.mul_apply]

/-- Coordinate formula for any endomorphism commuting with `shift R d` over `[Semiring R]`. -/
theorem comm_shift_apply {d : ℕ} (hd : 1 ≤ d) {T : Module.End R (Fin d → R)}
    (hT : Commute T (shift R d)) (v : Fin d → R) (i : Fin d) :
    T v i = ∑ k : Fin d,
      if h : k.1 ≤ i.1 then v k * T (Pi.single ⟨0, hd⟩ 1) ⟨i.1 - k.1, by omega⟩ else 0 := by
  conv_lhs => rw [← (Pi.basisFun R (Fin d)).sum_repr v]
  rw [map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul, Pi.smul_apply, smul_eq_mul, Pi.basisFun_repr, Pi.basisFun_apply,
    comm_shift_single R hd hT k, shift_pow_apply]
  split_ifs <;> simp

end SemiringShift

section RingShift

variable (R : Type*) [Ring R]

theorem mem_ker_shift_pow {d m : ℕ} (v : Fin d → R) :
    v ∈ LinearMap.ker (shift R d ^ m) ↔ ∀ i : Fin d, i.1 + m < d → v i = 0 := by
  rw [LinearMap.mem_ker, funext_iff]
  refine ⟨fun h i hi => by simpa [shift_pow_apply, Nat.le_add_left] using h ⟨i.1 + m, hi⟩,
    fun h i => ?_⟩
  rw [shift_pow_apply]
  split_ifs with hm
  · exact h ⟨i.1 - m, by omega⟩ (by dsimp; omega)
  · rfl

theorem mem_range_shift_pow {d m : ℕ} (v : Fin d → R) :
    v ∈ LinearMap.range (shift R d ^ m) ↔ ∀ i : Fin d, i.1 < m → v i = 0 := by
  refine ⟨fun ⟨w, hw⟩ i hi => by rw [← hw, shift_pow_apply, dite_eq_right (not_le.mpr hi)],
    fun hv => ⟨fun i => if h : i.1 + m < d then v ⟨i.1 + m, h⟩ else 0, funext fun i => ?_⟩⟩
  rw [shift_pow_apply]
  split_ifs with h1 h2
  · exact congrArg v (Fin.ext (by dsimp; omega))
  · dsimp at h2
    omega
  · exact (hv i (not_le.mp h1)).symm

theorem isFreeNilpotent_shift (d : ℕ) : Module.End.IsFreeNilpotent (shift R d) d :=
  (isFreeNilpotent_iff_pow_and_ker_le_range _ d).mpr ⟨shift_pow_self R d, fun v hv => by
    rw [mem_range_shift_pow]
    rw [← pow_one (shift R d), mem_ker_shift_pow] at hv
    exact fun i hi => hv i (by omega)⟩

/-- Canonical equivalence `BottomLayer (shift R d) (d - 1) ≃ₗ[R] R` for `1 ≤ d`. -/
noncomputable def bottomLayerEquiv {d : ℕ} (hd : 1 ≤ d) :
    Module.End.BottomLayer (shift R d) (d - 1) ≃ₗ[R] R :=
  let hlt : d - 1 < d := Nat.sub_lt hd Nat.one_pos
  (BottomLayer.equivRangeOfPowEqZero (shift R d) (by
    rw [Nat.sub_add_cancel hd]
    exact shift_pow_self R d)).trans
    { toFun := fun v => v.1 ⟨d - 1, hlt⟩
      invFun := fun r => ⟨Pi.single ⟨d - 1, hlt⟩ r, (mem_range_shift_pow R _).mpr fun i hi =>
        Pi.single_eq_of_ne (Fin.ne_of_val_ne (by dsimp; omega)) _⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun ⟨v, hv⟩ => Subtype.ext <| funext fun i => by
        dsimp only
        by_cases hi : i = ⟨d - 1, hlt⟩
        · subst hi
          exact Pi.single_eq_same _ _
        · rw [Pi.single_eq_of_ne hi]
          exact ((mem_range_shift_pow R v).mp hv i
            (Nat.lt_of_le_of_ne (Nat.le_sub_one_of_lt i.2) (Fin.val_ne_of_ne hi))).symm
      right_inv := fun r => by simp [Pi.single_eq_same] }

theorem subsingleton_bottomLayer {d k : ℕ} (hk : d = 0 ∨ k ≠ d - 1) :
    Subsingleton (Module.End.BottomLayer (shift R d) k) := by
  rcases hk with rfl | hne
  · exact inferInstance
  · rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ((isFreeNilpotent_iff_subsingleton_bottomLayer _ d).mp
        (isFreeNilpotent_shift R d)).2 k hlt
    · simpa using (Layer.subsingleton_iff_bottomLayer _ 0 k).mp
        (Layer.subsingleton_of_pow_eq_zero_of_le _ (shift_pow_self R d) (by omega))

/-- Under vanishing middle binomials, `unip R d ^ n - 1 = shift R d ^ n` over any `[Ring R]`. -/
theorem unip_pow_sub_one_of_choose_eq_zero {d n : ℕ} (hn : 1 ≤ n)
    (hchoose : ∀ k, 0 < k → k < n → (n.choose k : R) = 0) :
    unip R d ^ n - 1 = shift R d ^ n := by
  have hE : ∀ k, 0 < k → k < n → (n.choose k : Module.End R (Fin d → R)) = 0 :=
    fun k hk0 hkn => natCast_end_eq_zero_of_natCast_eq_zero (hchoose k hk0 hkn)
  simpa [unip] using (sub_one_pow_eq_pow_sub_one_of_choose_eq_zero (unip R d) hn hE).symm

/-- Over any `[Ring R]`, an endomorphism commuting with `shift R d` (`1 ≤ d`) kills the top
bottom layer iff its `(0, 0)`-entry vanishes. -/
theorem bottomLayer_map_shift_eq_zero_iff {d : ℕ} (hd : 1 ≤ d) {T : Module.End R (Fin d → R)}
    (hT : T ∘ₗ shift R d = shift R d ∘ₗ T) :
    BottomLayer.map hT (d - 1) = 0 ↔ T (Pi.single ⟨0, hd⟩ 1) ⟨0, hd⟩ = 0 := by
  have hlt : d - 1 < d := Nat.sub_lt hd Nat.one_pos
  let e := bottomLayerEquiv R hd
  have he_mk : ∀ v (hv : v ∈ LinearMap.ker (shift R d) ⊓ LinearMap.range (shift R d ^ (d - 1))),
      e (Submodule.Quotient.mk ⟨v, hv⟩) = v ⟨d - 1, hlt⟩ := fun _ _ => by
    simp [e, bottomLayerEquiv, BottomLayer.equivRangeOfPowEqZero]
  have hconj : ∀ r : R, e (BottomLayer.map hT (d - 1) (e.symm r)) =
      r * T (Pi.single ⟨0, hd⟩ 1) ⟨0, hd⟩ := fun r => by
    have hmem : Pi.single (⟨d - 1, hlt⟩ : Fin d) r ∈
        LinearMap.ker (shift R d) ⊓ LinearMap.range (shift R d ^ (d - 1)) :=
      ⟨(mem_ker_shift_pow R (m := 1) _).mpr fun i hi =>
          Pi.single_eq_of_ne (Fin.ne_of_val_ne (by dsimp; omega)) _,
        (mem_range_shift_pow R _).mpr fun i hi =>
          Pi.single_eq_of_ne (Fin.ne_of_val_ne (by dsimp; omega)) _⟩
    have hesymm : e.symm r = Submodule.Quotient.mk ⟨Pi.single ⟨d - 1, hlt⟩ r, hmem⟩ :=
      e.injective (by rw [LinearEquiv.apply_symm_apply, he_mk, Pi.single_eq_same])
    rw [hesymm, BottomLayer.map_mk]
    refine (he_mk _ _).trans ?_
    rw [show Pi.single (⟨d - 1, hlt⟩ : Fin d) r = r • Pi.single ⟨d - 1, hlt⟩ (1 : R) by
        ext i
        simp [Pi.single_apply],
      map_smul, Pi.smul_apply, smul_eq_mul, comm_shift_single R hd hT ⟨d - 1, hlt⟩,
      shift_pow_apply, dite_eq_left le_rfl]
    exact congrArg (r * T (Pi.single ⟨0, hd⟩ 1) ·) (Fin.ext (Nat.sub_self _))
  refine ⟨fun h0 => by simpa [h0] using (hconj 1).symm, fun hc0 => LinearMap.ext fun z => ?_⟩
  exact e.injective (by simpa [hc0] using (congrArg e (congrArg (BottomLayer.map hT (d - 1))
    (e.symm_apply_apply z).symm)).trans (hconj (e z)))

/-- Over an arbitrary `[Ring R]`, a shift-commuting endomorphism with unit `(0, 0)`-entry
is a unit. -/
theorem isUnit_of_comm_shift {d : ℕ} (hd : 1 ≤ d) {T : Module.End R (Fin d → R)}
    (hT : Commute T (shift R d)) (hu : IsUnit (T (Pi.single ⟨0, hd⟩ 1) ⟨0, hd⟩)) : IsUnit T := by
  let u : Rˣ := hu.unit
  let rmul : R → Module.End R (Fin d → R) := fun a =>
    { toFun := fun v i => v i * a
      map_add' := fun _ _ => funext fun _ => add_mul _ _ _
      map_smul' := fun _ _ => funext fun _ => mul_assoc _ _ _ }
  have hrmul : ∀ a b, rmul a ∘ₗ rmul b = rmul (b * a) := fun _ _ =>
    LinearMap.ext fun _ => funext fun _ => mul_assoc _ _ _
  have hDu : IsUnit (rmul (u : R)) :=
    ⟨⟨rmul u, rmul (u⁻¹ : Rˣ),
      by rw [Module.End.mul_eq_comp, hrmul, Units.inv_mul]; ext; simp [rmul],
      by rw [Module.End.mul_eq_comp, hrmul, Units.mul_inv]; ext; simp [rmul]⟩, rfl⟩
  let N' : Module.End R (Fin d → R) := rmul (u⁻¹ : Rˣ) ∘ₗ T - 1
  have hstep : ∀ (v : Fin d → R) m, (∀ i : Fin d, i.1 < m → v i = 0) →
      ∀ i : Fin d, i.1 < m + 1 → N' v i = 0 := fun v m hv i hi => by
    change (T v i) * (u⁻¹ : Rˣ) - v i = 0
    rw [comm_shift_apply R hd hT, Finset.sum_mul, sub_eq_zero, Finset.sum_eq_single i]
    · simp [mul_assoc, show T (Pi.single ⟨0, hd⟩ 1) ⟨0, hd⟩ = (u : R) from hu.unit_spec.symm]
    · intro k _ hne
      split_ifs with hki
      · rw [hv k (by have := Fin.val_ne_of_ne hne; omega), zero_mul, zero_mul]
      · simp
    · exact fun h => absurd (Finset.mem_univ _) h
  have hpow : ∀ m (v : Fin d → R) (i : Fin d), i.1 < m → (N' ^ m) v i = 0 := fun m =>
    Nat.rec (fun _ _ hi => absurd hi (Nat.not_lt_zero _))
      (fun m ih v => (pow_succ' N' m).symm ▸ hstep _ m (ih v)) m
  have hTeq : T = rmul (u : R) * (1 + N') := by
    change T = rmul (u : R) ∘ₗ (1 + (rmul (u⁻¹ : Rˣ) ∘ₗ T - 1))
    rw [add_sub_cancel, ← LinearMap.comp_assoc, hrmul, Units.inv_mul]
    ext
    simp [rmul]
  rw [hTeq]
  exact hDu.mul (IsNilpotent.isUnit_one_add
    ⟨d, LinearMap.ext fun v => funext fun i => hpow d v i i.2⟩)

end RingShift

section CyclicMaps

variable {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]

/-- Computable finite linear combination `(α → R) →ₗ[R] M` sending `e_a ↦ v a`. -/
def _root_.LinearMap.funLinearComb (R : Type*) [Semiring R] {α M : Type*} [Fintype α]
    [AddCommMonoid M] [Module R M] (v : α → M) : (α → R) →ₗ[R] M where
  toFun f := ∑ a : α, f a • v a
  map_add' _ _ := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' _ _ := by simp [Finset.smul_sum, mul_smul]

@[simp] theorem _root_.LinearMap.funLinearComb_single (R : Type*) [Semiring R] {α M : Type*}
    [Fintype α] [DecidableEq α] [AddCommMonoid M] [Module R M] (v : α → M) (a : α) (c : R) :
    funLinearComb R v (Pi.single a c) = c • v a := by simp [funLinearComb, Pi.single_apply]

/-- Canonical map `(Fin d → R) →ₗ[R] M` sending `e_j ↦ (N ^ j) y` when `(N ^ d) y = 0`. -/
def ofKerPow {N : Module.End R M} {d : ℕ} (y : M) (_hy : (N ^ d) y = 0) : (Fin d → R) →ₗ[R] M :=
  funLinearComb R fun j : Fin d => (N ^ j.1) y

@[simp] theorem ofKerPow_single {N : Module.End R M} {d : ℕ} (y : M) (hy : (N ^ d) y = 0)
    (k : Fin d) (c : R) : ofKerPow y hy (Pi.single k c) = c • (N ^ k.1) y :=
  funLinearComb_single R _ k c

theorem ofKerPow_intertwine {N : Module.End R M} {d : ℕ} (y : M) (hy : (N ^ d) y = 0) :
    ofKerPow y hy ∘ₗ shift R d = N ∘ₗ ofKerPow y hy :=
  (Pi.basisFun R (Fin d)).ext fun k => by
    simp only [LinearMap.comp_apply, Pi.basisFun_apply, shift_single, ofKerPow_single, one_smul]
    split_ifs with h
    · rw [ofKerPow_single, one_smul, pow_succ', Module.End.mul_apply]
    · rw [map_zero, ← Module.End.mul_apply, ← pow_succ', show k.1 + 1 = d by omega, hy]

/-- Dual canonical map `M →ₗ[R] (Fin d → R)` sending `v ↦ (j ↦ φ ((N ^ (d - 1 - j)) v))`. -/
def toOfCompPow {N : Module.End R M} {d : ℕ} (φ : M →ₗ[R] R) (_hφ : φ ∘ₗ (N ^ d) = 0) :
    M →ₗ[R] (Fin d → R) where
  toFun v j := φ ((N ^ (d - 1 - j.1)) v)
  map_add' u v := funext fun j => by simp [map_add]
  map_smul' r v := funext fun j => by simp [map_smul]

theorem toOfCompPow_intertwine {N : Module.End R M} {d : ℕ} (φ : M →ₗ[R] R)
    (hφ : φ ∘ₗ (N ^ d) = 0) :
    toOfCompPow φ hφ ∘ₗ N = shift R d ∘ₗ toOfCompPow φ hφ := by
  refine LinearMap.ext fun v => funext fun j => ?_
  simp only [LinearMap.comp_apply, toOfCompPow, LinearMap.coe_mk, AddHom.coe_mk, shift_apply]
  split_ifs with h0
  · rw [← Module.End.mul_apply, ← pow_succ, show d - 1 - j.1 + 1 = d - 1 - (j.1 - 1) by omega]
  · rw [← Module.End.mul_apply, ← pow_succ, show d - 1 - j.1 + 1 = d by omega]
    exact LinearMap.congr_fun hφ v

end CyclicMaps

/-- Over any `[CommSemiring R]`, every endomorphism commuting with `shift R d` (`1 ≤ d`) is a
polynomial in `shift R d`. -/
theorem comm_shift_eq_sum_pow (R : Type*) [CommSemiring R] {d : ℕ} (hd : 1 ≤ d)
    {T : Module.End R (Fin d → R)} (hT : Commute T (shift R d)) :
    T = ∑ j : Fin d, (T (Pi.single ⟨0, hd⟩ 1) j) • (shift R d ^ j.1) :=
  (Pi.basisFun R (Fin d)).ext fun k => by
    rw [Pi.basisFun_apply, LinearMap.sum_apply, comm_shift_single R hd hT k]
    conv_lhs => rw [← (Pi.basisFun R (Fin d)).sum_repr (T (Pi.single ⟨0, hd⟩ 1)), map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, LinearMap.smul_apply, Pi.basisFun_repr, Pi.basisFun_apply,
      ← shift_pow_single_zero R hd k 1, ← shift_pow_single_zero R hd j 1, ← Module.End.mul_apply,
      ← Module.End.mul_apply, ← pow_add, ← pow_add, add_comm]

section CommRingShift

variable (R : Type*) [CommRing R]

/-- Canonical `R`-linear isomorphism `(Fin d → R) ≃ₗ[R] AdjoinRoot (X ^ d)` intertwining
`shift R d` with multiplication by `AdjoinRoot.root (X ^ d)`. -/
noncomputable def adjoinRootEquiv (d : ℕ) :
    (Fin d → R) ≃ₗ[R] AdjoinRoot (Polynomial.X ^ d : R[X]) :=
  let f : R[X] := Polynomial.X ^ d
  have hmul : ∀ k : ℕ, (LinearMap.mulLeft R (AdjoinRoot.root f) ^ k) 1 = (AdjoinRoot.root f) ^ k :=
    fun k => by simp
  let toF : (Fin d → R) →ₗ[R] AdjoinRoot f :=
    ofKerPow (1 : AdjoinRoot f) (by rw [hmul, AdjoinRoot.root_X_pow_pow R d])
  let coeffMap : R[X] →ₗ[R] (Fin d → R) :=
    { toFun := fun P i => P.coeff i.1
      map_add' := fun P Q => funext fun i => Polynomial.coeff_add P Q i.1
      map_smul' := fun r P => funext fun i => Polynomial.coeff_smul r P i.1 }
  let invF : AdjoinRoot f →ₗ[R] (Fin d → R) :=
    Submodule.liftQ ((Ideal.span {f}).restrictScalars R) coeffMap fun P hP => by
      obtain ⟨Q, rfl⟩ := Ideal.mem_span_singleton.mp hP
      refine LinearMap.mem_ker.mpr <| funext fun i : Fin d => ?_
      change (Polynomial.X ^ d * Q).coeff i.1 = 0
      rw [Polynomial.coeff_X_pow_mul', ite_eq_right (not_le.mpr i.2)]
  LinearEquiv.ofLinearMap toF invF
    (LinearMap.ext fun z => AdjoinRoot.induction_on (f := f) z fun P => by
      rw [LinearMap.comp_apply, LinearMap.id_apply,
        show invF (AdjoinRoot.mk f P) = coeffMap P from rfl]
      induction P using Polynomial.induction_on' with
      | add P Q hP hQ => simp [map_add, hP, hQ]
      | monomial n r =>
        change ∑ i : Fin d, (Polynomial.monomial n r).coeff i.1 • _ = _
        by_cases hn : n < d
        · rw [Finset.sum_eq_single ⟨n, hn⟩]
          · conv_rhs => rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow,
              AdjoinRoot.mk_C, ← AdjoinRoot.algebraMap_eq, ← Algebra.smul_def, AdjoinRoot.mk_X]
            simp [f]
          · intro i _ hne
            simp [Polynomial.coeff_monomial, show n ≠ i.1 from fun h => hne (Fin.ext h.symm)]
          · exact fun h => absurd (Finset.mem_univ _) h
        · conv_rhs => rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, AdjoinRoot.mk_X,
            show n = d + (n - d) by omega, pow_add, AdjoinRoot.root_X_pow_pow R d, zero_mul,
            mul_zero]
          exact Finset.sum_eq_zero fun i _ => by
            simp [Polynomial.coeff_monomial, show n ≠ i.1 by omega])
    ((Pi.basisFun R (Fin d)).ext fun k => funext fun j => by
      rw [LinearMap.comp_apply, LinearMap.id_apply, Pi.basisFun_apply,
        show toF (Pi.single k 1) = AdjoinRoot.mk f (Polynomial.X ^ k.1) by
          rw [ofKerPow_single, one_smul, hmul, map_pow]
          rfl]
      change (Polynomial.X ^ k.1 : R[X]).coeff j.1 = (Pi.single k (1 : R) : Fin d → R) j
      by_cases hkj : k = j
      · subst hkj
        simp [Polynomial.coeff_X_pow, Pi.single_eq_same]
      · rw [Polynomial.coeff_X_pow, ite_eq_right (fun h => hkj (Fin.ext h.symm)),
          Pi.single_eq_of_ne (Ne.symm hkj)])

theorem adjoinRootEquiv_intertwine (d : ℕ) :
    (adjoinRootEquiv R d).toLinearMap ∘ₗ shift R d =
      LinearMap.mulLeft R (AdjoinRoot.root (Polynomial.X ^ d : R[X])) ∘ₗ
        (adjoinRootEquiv R d).toLinearMap := by
  dsimp only [adjoinRootEquiv]
  exact ofKerPow_intertwine (1 : AdjoinRoot (Polynomial.X ^ d : R[X]))
    (by simp [AdjoinRoot.root_X_pow_pow R d])

theorem trace_shift_pow (d j : ℕ) (hj : 1 ≤ j) :
    LinearMap.trace R (Fin d → R) (shift R d ^ j) = 0 := by
  rw [LinearMap.trace_eq_matrix_trace R (Pi.basisFun R (Fin d))]
  refine Finset.sum_eq_zero fun i _ => ?_
  simp only [Matrix.diag, LinearMap.toMatrix_apply, Pi.basisFun_apply, Pi.basisFun_repr,
    shift_pow_single]
  split_ifs with h
  · exact Pi.single_eq_of_ne (Fin.ne_of_val_ne (by dsimp; omega)) _
  · rfl

theorem trace_of_comm_shift {d : ℕ} (hd : 1 ≤ d) {T : Module.End R (Fin d → R)}
    (hT : Commute T (shift R d)) :
    LinearMap.trace R (Fin d → R) T = (d : R) * T (Pi.single ⟨0, hd⟩ 1) ⟨0, hd⟩ := by
  conv_lhs => rw [comm_shift_eq_sum_pow R hd hT]
  rw [map_sum, Finset.sum_eq_single ⟨0, hd⟩]
  · rw [pow_zero, map_smul, LinearMap.trace_eq_matrix_trace R (Pi.basisFun R (Fin d))]
    simp [Matrix.trace, smul_eq_mul, mul_comm]
  · intro j _ hne
    rw [map_smul, trace_shift_pow R d j.1 (Nat.pos_of_ne_zero fun h => hne (Fin.ext h)), smul_zero]
  · exact fun h => absurd (Finset.mem_univ _) h

end CommRingShift

end JordanBlock

namespace Module.End

section ShiftFactorization

/-- Truncation projection `(Fin a → R) →ₗ[R] (Fin (a - 1) → R)` dropping the last coordinate. -/
def shiftProj (R : Type*) [Semiring R] (a : ℕ) : (Fin a → R) →ₗ[R] (Fin (a - 1) → R) where
  toFun v i := v ⟨i.1, by omega⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Shifted inclusion `(Fin (a - 1) → R) →ₗ[R] (Fin a → R)` inserting `0` at coordinate `0`. -/
def shiftIncl (R : Type*) [Semiring R] (a : ℕ) : (Fin (a - 1) → R) →ₗ[R] (Fin a → R) where
  toFun v i := if h : 0 < i.1 then v ⟨i.1 - 1, by omega⟩ else 0
  map_add' _ _ := funext fun i => by by_cases h : 0 < i.1 <;> simp [h]
  map_smul' _ _ := funext fun i => by by_cases h : 0 < i.1 <;> simp [h]

/-- Single-block radical factorization over arbitrary `[Ring R]` and ALL `a : ℕ`:
any `shift R a`-commuting endomorphism vanishing on `BottomLayer (shift R a) (a - 1)` factors
through `shiftIncl R a ∘ₗ T' ∘ₗ shiftProj R a` for a `shift R (a - 1)`-commuting `T'`. -/
theorem rad_jordanBlock_factors {R : Type*} [Ring R] {a : ℕ}
    {T : Module.End R (Fin a → R)} (hT : T ∘ₗ JordanBlock.shift R a = JordanBlock.shift R a ∘ₗ T)
    (h0 : BottomLayer.map hT (a - 1) = 0) :
    ∃ T' : Module.End R (Fin (a - 1) → R),
      T' ∘ₗ JordanBlock.shift R (a - 1) = JordanBlock.shift R (a - 1) ∘ₗ T' ∧
      T = shiftIncl R a ∘ₗ T' ∘ₗ shiftProj R a := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · exact ⟨0, by simp, Subsingleton.elim _ _⟩
  have hdiag : T (Pi.single ⟨0, ha⟩ 1) ⟨0, ha⟩ = 0 :=
    (JordanBlock.bottomLayer_map_shift_eq_zero_iff R ha hT).mp h0
  let s : (Fin (a - 1) → R) →ₗ[R] (Fin a → R) :=
    { toFun := fun v i => if h : i.1 < a - 1 then v ⟨i.1, h⟩ else 0
      map_add' := fun _ _ => funext fun i => by by_cases h : i.1 < a - 1 <;> simp [h]
      map_smul' := fun _ _ => funext fun i => by by_cases h : i.1 < a - 1 <;> simp [h] }
  let r : (Fin a → R) →ₗ[R] (Fin (a - 1) → R) :=
    { toFun := fun v i => v ⟨i.1 + 1, by omega⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hps : shiftProj R a ∘ₗ s = LinearMap.id := LinearMap.ext fun v => funext fun i => by
    simp [shiftProj, s, i.isLt]
  have hri : r ∘ₗ shiftIncl R a = LinearMap.id := LinearMap.ext fun v => funext fun i => by
    simp [r, shiftIncl]
  have hproj : shiftProj R a ∘ₗ JordanBlock.shift R a =
      JordanBlock.shift R (a - 1) ∘ₗ shiftProj R a := LinearMap.ext fun v => funext fun i => by
    simp only [comp_apply, shiftProj, coe_mk, AddHom.coe_mk, JordanBlock.shift_apply]
  have hincl : shiftIncl R a ∘ₗ JordanBlock.shift R (a - 1) =
      JordanBlock.shift R a ∘ₗ shiftIncl R a := LinearMap.ext fun v => funext fun i => by
    simp only [comp_apply, shiftIncl, coe_mk, AddHom.coe_mk, JordanBlock.shift_apply]
  let T' : Module.End R (Fin (a - 1) → R) := r ∘ₗ T ∘ₗ s
  have hfac : T = shiftIncl R a ∘ₗ T' ∘ₗ shiftProj R a := LinearMap.ext fun v => funext fun i => by
    have hzero0 : T v ⟨0, ha⟩ = 0 := by
      rw [JordanBlock.comm_shift_apply R ha hT v ⟨0, ha⟩]
      refine Finset.sum_eq_zero fun j _ => ?_
      split_ifs with hj
      · dsimp at hj
        simp [show j.1 = 0 by omega, hdiag]
      · rfl
    have hkill : T (s (shiftProj R a v)) = T v := funext fun m => by
      rw [JordanBlock.comm_shift_apply R ha hT, JordanBlock.comm_shift_apply R ha hT]
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs with hjm
      · by_cases hja : j.1 < a - 1
        · simp [s, shiftProj, hja]
        · simp [show m.1 - j.1 = 0 by omega, hdiag]
      · rfl
    simp only [comp_apply, T', shiftIncl, r, coe_mk, AddHom.coe_mk, hkill]
    by_cases hi : 0 < i.1
    · simp [hi, show (⟨i.1 - 1 + 1, by omega⟩ : Fin a) = i from Fin.ext (by dsimp; omega)]
    · have hi0 : i = ⟨0, ha⟩ := Fin.ext (by dsimp; omega)
      subst hi0
      simpa using hzero0
  have hcomm : T' ∘ₗ JordanBlock.shift R (a - 1) = JordanBlock.shift R (a - 1) ∘ₗ T' :=
    LinearMap.ext fun v => by
      have h1 : ∀ w, shiftIncl R a (T' (shiftProj R a w)) = T w := fun w =>
        (LinearMap.congr_fun hfac w).symm
      have h2 : ∀ w, r (shiftIncl R a w) = w := fun w => LinearMap.congr_fun hri w
      have h3 : ∀ w, shiftProj R a (s w) = w := fun w => LinearMap.congr_fun hps w
      have h4 : ∀ w, shiftProj R a (JordanBlock.shift R a w) =
          JordanBlock.shift R (a - 1) (shiftProj R a w) := fun w => LinearMap.congr_fun hproj w
      have h5 : ∀ w, JordanBlock.shift R a (shiftIncl R a w) =
          shiftIncl R a (JordanBlock.shift R (a - 1) w) :=
        fun w => (LinearMap.congr_fun hincl w).symm
      calc T' (JordanBlock.shift R (a - 1) v)
          = r (shiftIncl R a (T' (shiftProj R a (JordanBlock.shift R a (s v))))) := by
            rw [h2, h4, h3]
        _ = r (T (JordanBlock.shift R a (s v))) := by rw [h1]
        _ = r (JordanBlock.shift R a (T (s v))) := congrArg r (LinearMap.congr_fun hT (s v))
        _ = r (JordanBlock.shift R a (shiftIncl R a (T' (shiftProj R a (s v))))) := by rw [h1]
        _ = JordanBlock.shift R (a - 1) (T' v) := by rw [h3, h5, h2]
  exact ⟨T', hcomm, hfac⟩

end ShiftFactorization

end Module.End
