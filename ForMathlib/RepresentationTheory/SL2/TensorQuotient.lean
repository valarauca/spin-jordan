/-
Copyright (c) 2026 Spin-Jordan Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ForMathlib.LinearAlgebra.TensorPower.GradedDeriv
import ForMathlib.RepresentationTheory.SL2.FrobTwist
import ForMathlib.RepresentationTheory.SL2.MorphismQuotient
import Mathlib.Algebra.Module.ULift

/-!
# Heterogeneous `PiTensorProduct` and Binary `TensorProduct` for `Dist(SL₂)`-Modules

1. Heterogeneous `PiTensorProduct.instDistSl2Module` over `[CommRing R] [Fintype ι]` via
   `Finset.finsuppAntidiag`, `Ring.sum_finsuppAntidiag_prod_choose`, and `GradedDeriv`, with
   `reindex_isHom` (arbitrary `e : ι ≃ κ`), `map_isHom`, and general weight-vanishing criteria.
2. Binary `TensorProduct.instDistSl2Module`, derived in 1 line via `Bool`-indexed
   `PiTensorProduct` (`tensorEquivPiBool`).
-/

open scoped DirectSum TensorProduct

namespace DistSl2

variable {R ι : Type*} {M : ι → Type*} [CommRing R] [Fintype ι]
  [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)]

/-! ### Section 1: Heterogeneous `PiTensorProduct` `DistSl2Module` -/

/-- Divided-power tensor operator `∑_{∑ a_i = r} ⨂_i T_i(a_i)` over `Finset.finsuppAntidiag`. -/
noncomputable def piOp (T : ∀ i, ℕ → Module.End R (M i)) (r : ℕ) :
    Module.End R (⨂[R] i : ι, M i) :=
  open scoped Classical in
  ∑ a ∈ (Finset.univ : Finset ι).finsuppAntidiag r, PiTensorProduct.map fun i => T i (a i)

private theorem piOp_zero {T : ∀ i, ℕ → Module.End R (M i)} (h0 : ∀ i, T i 0 = 1) :
    piOp T 0 = 1 := by
  classical
  refine PiTensorProduct.ext <| MultilinearMap.ext fun x => ?_
  simp [piOp, Finset.finsuppAntidiag_zero, h0]

private theorem piOp_mul {T : ∀ i, ℕ → Module.End R (M i)}
    (hmul : ∀ i a b, T i a * T i b = ((a + b).choose a) • T i (a + b)) (a b : ℕ) :
    piOp T a * piOp T b = ((a + b).choose a) • piOp T (a + b) := by
  classical
  refine PiTensorProduct.ext <| MultilinearMap.ext fun x => ?_
  simp only [LinearMap.compMultilinearMap_apply, Module.End.mul_apply, piOp, LinearMap.sum_apply,
    map_sum, PiTensorProduct.map_tprod]
  have hprod : ∀ u v : ι →₀ ℕ,
      PiTensorProduct.tprod R (fun i => T i (u i) (T i (v i) (x i))) =
        (∏ i : ι, (u i + v i).choose (u i)) •
          PiTensorProduct.tprod R (fun i => T i (u i + v i) (x i)) := fun u v => by
    simp_rw [show ∀ i, T i (u i) (T i (v i) (x i)) =
        ((u i + v i).choose (u i)) • T i (u i + v i) (x i) from fun i =>
          LinearMap.congr_fun (hmul i (u i) (v i)) (x i)]
    simpa [← Nat.cast_smul_eq_nsmul R, Nat.cast_prod] using
      (PiTensorProduct.tprod R).map_smul_univ (fun i => (((u i + v i).choose (u i) : ℕ) : R))
        (fun i => T i (u i + v i) (x i))
  simp_rw [hprod]
  rw [Finset.sum_comm, Finset.sum_finsuppAntidiag_mul Finset.univ a b, ← Nat.cast_smul_eq_nsmul R,
    LinearMap.smul_apply]
  simp only [LinearMap.sum_apply, PiTensorProduct.map_tprod, Finset.smul_sum,
    Nat.cast_smul_eq_nsmul]
  refine Finset.sum_congr rfl fun w hw => ?_
  have hcoeff : (a + b).choose a =
      ∑ u ∈ ((Finset.univ : Finset ι).finsuppAntidiag a).filter (· ≤ w),
        ∏ i : ι, (w i).choose (u i) := by
    rw [Finset.sum_filter_of_ne fun u _ hne i => by
      by_contra hlt
      exact hne (Finset.prod_eq_zero (Finset.mem_univ i)
        (Nat.choose_eq_zero_of_lt (not_le.mp hlt)))]
    apply Int.ofNat.inj
    have hv := Ring.sum_finsuppAntidiag_prod_choose (R := ℤ) Finset.univ (fun i => (w i : ℤ)) a
    have hsumw : ∑ i : ι, (w i : ℤ) = ((a + b : ℕ) : ℤ) := by
      exact_mod_cast (Finset.mem_finsuppAntidiag.mp hw).1
    rw [hsumw, Ring.choose_natCast] at hv
    simpa [Ring.choose_natCast, Nat.cast_sum, Nat.cast_prod] using hv.symm
  rw [hcoeff, ← Nat.cast_smul_eq_nsmul R, Nat.cast_sum, Finset.sum_smul]
  refine Finset.sum_congr rfl fun u hu => ?_
  have hle : u ≤ w := (Finset.mem_filter.mp hu).2
  have hadd : ∀ i, u i + (w - u) i = w i := fun i => Nat.add_sub_of_le (hle i)
  simp_rw [hadd, Nat.cast_smul_eq_nsmul]

private theorem piOp_mapsTo [∀ i, DistSl2Module R (M i)] {T : ∀ i, ℕ → Module.End R (M i)} {δ : ℤ}
    (hT : ∀ i (r : ℕ) (μ : ℤ), ∀ v ∈ weightSpace R (M i) μ,
      T i r v ∈ weightSpace R (M i) (μ + δ * (r : ℤ)))
    (r : ℕ) (μ : ℤ) :
    (PiTensorProduct.sumGrade (fun i => weightSpace R (M i)) μ).map (piOp T r) ≤
      PiTensorProduct.sumGrade (fun i => weightSpace R (M i)) (μ + δ * (r : ℤ)) := by
  classical
  refine (PiTensorProduct.map_sumGrade_le_iff _ _ _ _).mpr fun p hp x hx => ?_
  rw [piOp, LinearMap.sum_apply]
  refine _root_.Submodule.sum_mem _ fun a ha => ?_
  rw [PiTensorProduct.map_tprod]
  have hsum : ∑ i : ι, (p i + δ * (a i : ℤ)) = μ + δ * (r : ℤ) := by
    rw [Finset.sum_add_distrib, hp, ← Finset.mul_sum, ← Nat.cast_sum,
      (Finset.mem_finsuppAntidiag.mp ha).1]
  exact hsum ▸ PiTensorProduct.tprod_mem_sumGrade (fun i => weightSpace R (M i))
    (fun i => p i + δ * (a i : ℤ)) _ fun i => hT i (a i) (p i) (x i) (hx i)

theorem piOp_one_eq_deriv [DecidableEq ι] {T : ∀ i, ℕ → Module.End R (M i)}
    (h0 : ∀ i, T i 0 = 1) :
    piOp T 1 = PiTensorProduct.deriv (fun i => T i 1) := by
  refine PiTensorProduct.ext <| MultilinearMap.ext fun x => ?_
  simp only [LinearMap.compMultilinearMap_apply, piOp, LinearMap.sum_apply,
    PiTensorProduct.map_tprod, PiTensorProduct.deriv_tprod]
  have hdec :
      @Finset.finsuppAntidiag ι ℕ (fun _ _ => Classical.propDecidable _) _ _ _ Finset.univ 1 =
        (Finset.univ : Finset ι).finsuppAntidiag 1 :=
    Finset.ext fun _ => by simp [Finset.mem_finsuppAntidiag]
  rw [hdec, Finset.finsuppAntidiag_one,
    Finset.sum_image (fun i _ j _ h => Finsupp.single_left_injective one_ne_zero h)]
  refine Finset.sum_congr rfl fun i _ => congrArg (PiTensorProduct.tprod R) (funext fun j => ?_)
  by_cases hji : j = i
  · subst hji
    simp
  · simp [hji, Finsupp.single_eq_of_ne hji, h0 j]

private theorem piOp_E_F_comm [∀ i, DistSl2Module R (M i)] (a b : ℕ) (μ : ℤ)
    (v : ⨂[R] i : ι, M i)
    (hv : v ∈ PiTensorProduct.sumGrade (fun i => weightSpace R (M i)) μ) :
    piOp (fun i => E R (M := M i)) a (piOp (fun i => F R (M := M i)) b v) =
      ∑ k ∈ Finset.range (min a b + 1),
        Ring.choose (μ + (a : ℤ) - (b : ℤ)) k •
          piOp (fun i => F R (M := M i)) (b - k) (piOp (fun i => E R (M := M i)) (a - k) v) := by
  classical
  let lhs : Module.End R (⨂[R] i : ι, M i) :=
    piOp (fun i => E R (M := M i)) a ∘ₗ piOp (fun i => F R (M := M i)) b
  let rhs : Module.End R (⨂[R] i : ι, M i) :=
    ∑ k ∈ Finset.range (min a b + 1), Ring.choose (μ + (a : ℤ) - (b : ℤ)) k •
      (piOp (fun i => F R (M := M i)) (b - k) ∘ₗ piOp (fun i => E R (M := M i)) (a - k))
  suffices hle : PiTensorProduct.sumGrade (fun i => weightSpace R (M i)) μ ≤
      LinearMap.eqLocus lhs rhs by
    simpa [lhs, rhs] using hle hv
  refine iSup₂_le fun p hp => ?_
  rintro _ ⟨z, rfl⟩
  let ιp : (⨂[R] i : ι, weightSpace R (M i) (p i)) →ₗ[R] ⨂[R] i : ι, M i :=
    PiTensorProduct.map fun i => (weightSpace R (M i) (p i)).subtype
  refine LinearMap.congr_fun (show lhs ∘ₗ ιp = rhs ∘ₗ ιp from
    PiTensorProduct.ext <| MultilinearMap.ext fun y => ?_) z
  let term (u w j : ι →₀ ℕ) : ⨂[R] i : ι, M i :=
    (∏ i : ι, Ring.choose (p i + (u i : ℤ) - (w i : ℤ)) (j i)) •
      PiTensorProduct.tprod R (fun i => F R (w i - j i) (E R (u i - j i) (y i : M i)))
  simp only [lhs, rhs, ιp, LinearMap.compMultilinearMap_apply, LinearMap.comp_apply,
    LinearMap.sum_apply, ← Int.cast_smul_eq_zsmul R, LinearMap.smul_apply, piOp, map_sum,
    PiTensorProduct.map_tprod, _root_.Submodule.coe_subtype, Finset.smul_sum]
  simp only [Int.cast_smul_eq_zsmul]
  have hexp : ∀ u w : ι →₀ ℕ,
      PiTensorProduct.tprod R (fun i => E R (u i) (F R (w i) (y i : M i))) =
        ∑ j ∈ Fintype.piFinset (fun i => Finset.range (min (u i) (w i) + 1)),
          term u w (Finsupp.equivFunOnFinite.symm j) := by
    intro u w
    simp_rw [show ∀ i, E R (u i) (F R (w i) (y i : M i)) =
        ∑ r ∈ Finset.range (min (u i) (w i) + 1),
          Ring.choose (p i + (u i : ℤ) - (w i : ℤ)) r •
            F R (w i - r) (E R (u i - r) (y i : M i)) from
        fun i => DistSl2Module.E_F_comm (u i) (w i) (p i) (y i : M i) (y i).2]
    rw [(PiTensorProduct.tprod R).map_sum_finset]
    refine Finset.sum_congr rfl fun j _ => ?_
    simpa [term, ← Int.cast_smul_eq_zsmul R, Int.cast_prod] using
      (PiTensorProduct.tprod R).map_smul_univ
        (fun i => ((Ring.choose (p i + (u i : ℤ) - (w i : ℤ)) (j i) : ℤ) : R))
        (fun i => F R (w i - j i) (E R (u i - j i) (y i : M i)))
  simp_rw [hexp]
  rw [Finset.sum_comm, Finset.sum_finsuppAntidiag_triple a b term]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c hc => Finset.sum_congr rfl fun d hd => ?_
  have hkm : k ≤ min a b := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hvand : Ring.choose (μ + (a : ℤ) - (b : ℤ)) k =
      ∑ j ∈ (Finset.univ : Finset ι).finsuppAntidiag k,
        ∏ i : ι, Ring.choose (p i + (c i : ℤ) - (d i : ℤ)) (j i) := by
    rw [Ring.sum_finsuppAntidiag_prod_choose Finset.univ
      (fun i => p i + (c i : ℤ) - (d i : ℤ)) k]
    congr 1
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, hp, ← Nat.cast_sum,
      (Finset.mem_finsuppAntidiag.mp hc).1, (Finset.mem_finsuppAntidiag.mp hd).1]
    omega
  rw [hvand, ← Int.cast_smul_eq_zsmul R, Int.cast_sum, Finset.sum_smul]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [term, Finsupp.coe_add, Pi.add_apply, Nat.add_sub_cancel, Nat.cast_add,
    Int.cast_smul_eq_zsmul]
  congr 1
  refine Finset.prod_congr rfl fun i _ => congrArg (Ring.choose · (j i)) (by ring)

/-- Heterogeneous tensor product `DistSl2Module` over `[CommRing R]` and `[Fintype ι]`. -/
noncomputable instance PiTensorProduct.instDistSl2Module [∀ i, DistSl2Module R (M i)] :
    DistSl2Module R (⨂[R] i : ι, M i) where
  weightSpace := PiTensorProduct.sumGrade fun i => weightSpace R (M i)
  weightSpace_isInternal :=
    PiTensorProduct.isInternal_sumGrade fun i => DistSl2Module.weightSpace_isInternal
  E := piOp fun i => E R (M := M i)
  F := piOp fun i => F R (M := M i)
  E_zero := piOp_zero fun i => DistSl2Module.E_zero
  F_zero := piOp_zero fun i => DistSl2Module.F_zero
  E_mul := piOp_mul fun i => DistSl2Module.E_mul
  F_mul := piOp_mul fun i => DistSl2Module.F_mul
  E_mapsTo := fun r μ v hv =>
    piOp_mapsTo (δ := 2) (fun i => DistSl2Module.E_mapsTo) r μ ⟨v, hv, rfl⟩
  F_mapsTo := fun r μ v hv => by
    simpa [sub_eq_add_neg, neg_mul] using piOp_mapsTo (δ := -2)
      (fun i s ν w hw => by
        simpa [sub_eq_add_neg, neg_mul] using DistSl2Module.F_mapsTo s ν w hw) r μ ⟨v, hv, rfl⟩
  E_F_comm := piOp_E_F_comm

namespace PiTensorProduct

variable [∀ i, DistSl2Module R (M i)]

theorem tprod_mem_weightSpace (p : ι → ℤ) (x : ∀ i, M i)
    (hx : ∀ i, x i ∈ weightSpace R (M i) (p i)) :
    PiTensorProduct.tprod R x ∈ weightSpace R (⨂[R] i : ι, M i) (∑ i, p i) :=
  PiTensorProduct.tprod_mem_sumGrade (fun i => weightSpace R (M i)) p x hx

theorem E_one_eq_deriv [DecidableEq ι] :
    E R (M := ⨂[R] i : ι, M i) 1 = PiTensorProduct.deriv (fun i => E R (M := M i) 1) :=
  piOp_one_eq_deriv fun _ => DistSl2Module.E_zero

theorem F_one_eq_deriv [DecidableEq ι] :
    F R (M := ⨂[R] i : ι, M i) 1 = PiTensorProduct.deriv (fun i => F R (M := M i) 1) :=
  piOp_one_eq_deriv fun _ => DistSl2Module.F_zero

/-- General weight-vanishing criterion on `⨂[R] i : ι, M i` from factor predicates `Q i`. -/
theorem weightSpace_eq_bot_of_forall_eq_bot {Q : ι → ℤ → Prop}
    (hQ : ∀ i ν, ¬ Q i ν → weightSpace R (M i) ν = ⊥)
    {μ : ℤ} (hμ : ∀ p : ι → ℤ, (∀ i, Q i (p i)) → ∑ i, p i ≠ μ) :
    weightSpace R (⨂[R] i : ι, M i) μ = ⊥ :=
  eq_bot_iff.mpr <| iSup₂_le fun p hp => by
    rintro _ ⟨z, rfl⟩
    refine PiTensorProduct.induction_on z (fun r x => ?_)
      (fun _ _ ha hb => by simpa [map_add] using add_mem ha hb)
    have hex : ∃ i : ι, ¬ Q i (p i) := by
      by_contra hall
      push Not at hall
      exact hμ p hall hp
    obtain ⟨i, hi⟩ := hex
    have h0 : (x i : M i) = 0 := (_root_.Submodule.mem_bot R).mp (hQ i (p i) hi ▸ (x i).2)
    rw [map_smul, PiTensorProduct.map_tprod, MultilinearMap.map_coord_zero _ i h0, smul_zero]
    exact zero_mem _

theorem hasWeightBound {B : ι → ℕ} (hB : ∀ i, HasWeightBound R (M i) (B i)) :
    HasWeightBound R (⨂[R] i : ι, M i) (∑ i, B i) := fun μ hμ =>
  weightSpace_eq_bot_of_forall_eq_bot (Q := fun i ν => |ν| ≤ (B i : ℤ))
    (fun i ν h => hB i ν (lt_of_not_ge h)) fun p hp hsum =>
      not_lt_of_ge (by
        have hle := (Finset.abs_sum_le_sum_abs p Finset.univ).trans
          (Finset.sum_le_sum fun i _ => hp i)
        rwa [hsum, ← Nat.cast_sum] at hle) hμ

theorem hasWeightParity {c : ι → ℤ} (hpar : ∀ i, HasWeightParity R (M i) (c i)) :
    HasWeightParity R (⨂[R] i : ι, M i) (∑ i, c i) := fun μ hμ =>
  weightSpace_eq_bot_of_forall_eq_bot (Q := fun i ν => ν % 2 = c i % 2) hpar fun p hp hsum =>
    hμ (by
      rw [← hsum, Finset.sum_int_mod]
      conv_rhs => rw [Finset.sum_int_mod]
      exact congrArg (· % 2) (Finset.sum_congr rfl fun i _ => hp i))

/-- Arbitrary reindexing `e : ι ≃ κ` of a heterogeneous `PiTensorProduct` is a `DistSl2.IsHom`. -/
theorem reindex_isHom {κ : Type*} [Fintype κ] (e : ι ≃ κ) :
    IsHom R (PiTensorProduct.reindex R M e).toLinearMap := by
  classical
  have hop : ∀ (T : ∀ i, ℕ → Module.End R (M i)) (r : ℕ),
      (PiTensorProduct.reindex R M e).toLinearMap ∘ₗ piOp T r =
        piOp (fun j => T (e.symm j)) r ∘ₗ (PiTensorProduct.reindex R M e).toLinearMap :=
    fun T r => PiTensorProduct.ext <| MultilinearMap.ext fun x => by
      simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
        piOp, LinearMap.sum_apply, map_sum, ← PiTensorProduct.map_reindex]
      refine Finset.sum_nbij' (fun a => a.equivMapDomain e) (fun b => b.equivMapDomain e.symm)
        (fun a ha => by
          simp only [Finset.mem_finsuppAntidiag, Finset.subset_univ, and_true,
            Finsupp.equivMapDomain_apply] at ha ⊢
          exact (Equiv.sum_comp e.symm (fun i => a i)).trans ha)
        (fun b hb => by
          simp only [Finset.mem_finsuppAntidiag, Finset.subset_univ, and_true,
            Finsupp.equivMapDomain_apply] at hb ⊢
          exact (Equiv.sum_comp e (fun j => b j)).trans hb)
        (fun a _ => by
          ext i
          simp)
        (fun b _ => by
          ext j
          simp)
        (fun a _ => by simp [Finsupp.equivMapDomain_apply])
  refine IsHom.of_mapsTo_weightSpace (fun μ v hv => ?_) (fun r => hop _ r) (fun r => hop _ r)
  exact ((PiTensorProduct.map_sumGrade_le_iff _ _ _ _).mpr fun p hp x hx => by
    rw [LinearEquiv.coe_coe, PiTensorProduct.reindex_tprod]
    exact ((Equiv.sum_comp e.symm p).trans hp) ▸
      tprod_mem_weightSpace (p ∘ e.symm) _ fun j => hx (e.symm j)) ⟨v, hv, rfl⟩

/-- Heterogeneous `PiTensorProduct.map` of `DistSl2.IsHom` maps is a `DistSl2.IsHom`. -/
theorem map_isHom {N : ι → Type*} [∀ i, AddCommGroup (N i)] [∀ i, Module R (N i)]
    [∀ i, DistSl2Module R (N i)] {f : ∀ i, M i →ₗ[R] N i} (hf : ∀ i, IsHom R (f i)) :
    IsHom R (PiTensorProduct.map f) := by
  classical
  have hop : ∀ (TM : ∀ i, ℕ → Module.End R (M i)) (TN : ∀ i, ℕ → Module.End R (N i)),
      (∀ i r, f i ∘ₗ TM i r = TN i r ∘ₗ f i) → ∀ r,
        PiTensorProduct.map f ∘ₗ piOp TM r = piOp TN r ∘ₗ PiTensorProduct.map f :=
    fun TM TN hT r => PiTensorProduct.ext <| MultilinearMap.ext fun x => by
      simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, piOp,
        LinearMap.sum_apply, map_sum, PiTensorProduct.map_tprod]
      refine Finset.sum_congr rfl fun a _ => congrArg (PiTensorProduct.tprod R) (funext fun i =>
        LinearMap.congr_fun (hT i (a i)) (x i))
  refine IsHom.of_mapsTo_weightSpace (fun μ v hv => ?_)
    (hop _ _ fun i => (hf i).map_E) (hop _ _ fun i => (hf i).map_F)
  exact ((PiTensorProduct.map_sumGrade_le_iff _ _ _ _).mpr fun p hp x hx => by
    rw [PiTensorProduct.map_tprod]
    exact hp ▸ tprod_mem_weightSpace p _ fun i => (hf i).mapsTo_weightSpace (hx i)) ⟨v, hv, rfl⟩

end PiTensorProduct

/-! ### Section 2: Binary `TensorProduct` via `Bool`-Indexed `PiTensorProduct` -/

section BinaryTensor

universe u v

variable (R : Type*) [CommRing R] (M₁ : Type u) (M₂ : Type v)
  [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂]

local instance (b : Bool) : AddCommGroup (cond b (ULift.{v} M₁) (ULift.{u} M₂)) :=
  match b with
  | false => inferInstanceAs (AddCommGroup (ULift.{u} M₂))
  | true => inferInstanceAs (AddCommGroup (ULift.{v} M₁))

local instance (b : Bool) : Module R (cond b (ULift.{v} M₁) (ULift.{u} M₂)) :=
  match b with
  | false => inferInstanceAs (Module R (ULift.{u} M₂))
  | true => inferInstanceAs (Module R (ULift.{v} M₁))

/-- Canonical identification `M₁ ⊗[R] M₂ ≃ₗ[R] ⨂[R] b : Bool, cond b (ULift M₁) (ULift M₂)`. -/
noncomputable def tensorEquivPiBool :
    (M₁ ⊗[R] M₂) ≃ₗ[R] ⨂[R] b : Bool, cond b (ULift.{v} M₁) (ULift.{u} M₂) :=
  let fam (b : Bool) := cond b (ULift.{v} M₁) (ULift.{u} M₂)
  let pair (v₁ : M₁) (v₂ : M₂) : ∀ b : Bool, fam b :=
    fun b => Bool.casesOn (motive := fam) b (ULift.up v₂) (ULift.up v₁)
  have huf : ∀ v₁ v₂ y, pair v₁ y = Function.update (pair v₁ v₂) false (ULift.up y) :=
    fun _ _ _ => funext fun b => by cases b <;> rfl
  have hut : ∀ v₁ v₂ x, pair x v₂ = Function.update (pair v₁ v₂) true (ULift.up x) :=
    fun _ _ _ => funext fun b => by cases b <;> rfl
  LinearEquiv.ofLinearMap
    (TensorProduct.lift
      { toFun := fun v₁ =>
          { toFun := fun v₂ => PiTensorProduct.tprod R (s := fam) (pair v₁ v₂)
            map_add' := fun x y => by
              rw [huf v₁ x (x + y), show ULift.up (x + y) = ULift.up x + ULift.up y from rfl,
                (PiTensorProduct.tprod R (s := fam)).map_update_add, ← huf, ← huf]
            map_smul' := fun r x => by
              rw [huf v₁ x (r • x), show ULift.up (r • x) = r • ULift.up x from rfl,
                (PiTensorProduct.tprod R (s := fam)).map_update_smul, ← huf]
              rfl }
        map_add' := fun x y => LinearMap.ext fun v₂ => by
          dsimp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply]
          rw [hut x v₂ (x + y), show ULift.up (x + y) = ULift.up x + ULift.up y from rfl,
            (PiTensorProduct.tprod R (s := fam)).map_update_add, ← hut, ← hut]
        map_smul' := fun r x => LinearMap.ext fun v₂ => by
          dsimp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply]
          rw [hut x v₂ (r • x), show ULift.up (r • x) = r • ULift.up x from rfl,
            (PiTensorProduct.tprod R (s := fam)).map_update_smul, ← hut] })
    (PiTensorProduct.lift (s := fam)
      { toFun := fun f => (f true).down ⊗ₜ[R] (f false).down
        map_update_add' := fun _ b _ _ => by
          cases b
          · simp only [Function.update_self, Function.update_of_ne, ne_eq, Bool.true_eq_false,
              not_false_eq_true]
            exact TensorProduct.tmul_add _ _ _
          · simp only [Function.update_self, Function.update_of_ne, ne_eq, Bool.false_eq_true,
              not_false_eq_true]
            exact TensorProduct.add_tmul _ _ _
        map_update_smul' := fun _ b _ _ => by
          cases b
          · simp only [Function.update_self, Function.update_of_ne, ne_eq, Bool.true_eq_false,
              not_false_eq_true]
            exact TensorProduct.tmul_smul _ _ _
          · simp only [Function.update_self, Function.update_of_ne, ne_eq, Bool.false_eq_true,
              not_false_eq_true]
            exact (TensorProduct.smul_tmul' _ _ _).symm })
    (PiTensorProduct.ext <| MultilinearMap.ext fun f => by
      simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, LinearMap.id_apply,
        PiTensorProduct.lift.tprod, MultilinearMap.coe_mk, TensorProduct.lift.tmul,
        LinearMap.coe_mk, AddHom.coe_mk]
      exact congrArg (PiTensorProduct.tprod R) (funext fun b => by cases b <;> rfl))
    (TensorProduct.ext' fun _ _ => by simp [pair])

variable {R M₁ M₂} [DistSl2Module R M₁] [DistSl2Module R M₂]

noncomputable local instance (b : Bool) : DistSl2Module R (cond b (ULift.{v} M₁) (ULift.{u} M₂)) :=
  match b with
  | false => DistSl2Module.ofLinearEquiv (ULift.moduleEquiv (R := R) (M := M₂))
  | true => DistSl2Module.ofLinearEquiv (ULift.moduleEquiv (R := R) (M := M₁))

/-- Binary tensor product `DistSl2Module`, derived from `Bool`-indexed `PiTensorProduct`. -/
noncomputable instance TensorProduct.instDistSl2Module : DistSl2Module R (M₁ ⊗[R] M₂) :=
  DistSl2Module.ofLinearEquiv (tensorEquivPiBool R M₁ M₂)

theorem TensorProduct.tmul_mem_weightSpace {μ₁ μ₂ : ℤ} {v₁ : M₁} {v₂ : M₂}
    (hv₁ : v₁ ∈ weightSpace R M₁ μ₁) (hv₂ : v₂ ∈ weightSpace R M₂ μ₂) :
    v₁ ⊗ₜ[R] v₂ ∈ weightSpace R (M₁ ⊗[R] M₂) (μ₁ + μ₂) := by
  let fam (b : Bool) := cond b (ULift.{v} M₁) (ULift.{u} M₂)
  have h := PiTensorProduct.tprod_mem_weightSpace (R := R) (M := fam)
    (fun b => Bool.casesOn b μ₂ μ₁)
    (fun b => Bool.casesOn (motive := fam) b (ULift.up v₂) (ULift.up v₁))
    fun b => by
      cases b
      · exact hv₂
      · exact hv₁
  rw [Fintype.sum_bool] at h
  dsimp only at h
  simpa [tensorEquivPiBool] using
    (DistSl2Module.ofLinearEquiv_isHom (tensorEquivPiBool R M₁ M₂)).symm.mapsTo_weightSpace h

omit [DistSl2Module R M₁] [DistSl2Module R M₂] in
private theorem TensorProduct.piOp_tmul
    (T : ∀ b : Bool, ℕ → Module.End R (cond b (ULift.{v} M₁) (ULift.{u} M₂)))
    (T₁ : ℕ → Module.End R M₁) (T₂ : ℕ → Module.End R M₂)
    (hT₁ : ∀ k v, (T true k (ULift.up v)).down = T₁ k v)
    (hT₂ : ∀ k v, (T false k (ULift.up v)).down = T₂ k v)
    (r : ℕ) (v₁ : M₁) (v₂ : M₂) :
    (tensorEquivPiBool R M₁ M₂).symm
      (piOp (M := fun b : Bool => cond b (ULift.{v} M₁) (ULift.{u} M₂)) T r
        (tensorEquivPiBool R M₁ M₂ (v₁ ⊗ₜ[R] v₂))) =
      ∑ ij ∈ Finset.antidiagonal r, T₁ ij.1 v₁ ⊗ₜ[R] T₂ ij.2 v₂ := by
  simp only [piOp, LinearMap.sum_apply, map_sum]
  have hdec :
      @Finset.finsuppAntidiag Bool ℕ (fun _ _ => Classical.propDecidable _) _ _ _ Finset.univ r =
        (Finset.univ : Finset Bool).finsuppAntidiag r :=
    Finset.ext fun _ => by simp [Finset.mem_finsuppAntidiag]
  rw [hdec]
  refine Finset.sum_nbij' (fun a => (a true, a false))
    (fun ij => Finsupp.equivFunOnFinite.symm fun b => Bool.casesOn b ij.2 ij.1)
    (fun a ha => Finset.mem_antidiagonal.mpr (by
      simpa [Fintype.sum_bool] using (Finset.mem_finsuppAntidiag.mp ha).1))
    (fun ij hij => by simp [Finset.mem_finsuppAntidiag, Finset.mem_antidiagonal.mp hij])
    (fun a _ => by
      ext b
      cases b <;> simp)
    (fun ij _ => by simp)
    (fun a _ => by
      let fam (b : Bool) := cond b (ULift.{v} M₁) (ULift.{u} M₂)
      change (tensorEquivPiBool R M₁ M₂).symm
        (PiTensorProduct.map (s := fam) (fun b => T b (a b))
          (PiTensorProduct.tprod R (s := fam) fun b =>
            Bool.casesOn (motive := fam) b (ULift.up v₂) (ULift.up v₁))) = _
      rw [PiTensorProduct.map_tprod]
      simp [tensorEquivPiBool, hT₁, hT₂])

theorem TensorProduct.E_tmul (r : ℕ) (v₁ : M₁) (v₂ : M₂) :
    E R r (v₁ ⊗ₜ[R] v₂) = ∑ ij ∈ Finset.antidiagonal r, E R ij.1 v₁ ⊗ₜ[R] E R ij.2 v₂ :=
  TensorProduct.piOp_tmul (fun _ => E R) (E R (M := M₁)) (E R (M := M₂))
    (fun _ _ => rfl) (fun _ _ => rfl) r v₁ v₂

theorem TensorProduct.F_tmul (r : ℕ) (v₁ : M₁) (v₂ : M₂) :
    F R r (v₁ ⊗ₜ[R] v₂) = ∑ ij ∈ Finset.antidiagonal r, F R ij.1 v₁ ⊗ₜ[R] F R ij.2 v₂ :=
  TensorProduct.piOp_tmul (fun _ => F R) (F R (M := M₁)) (F R (M := M₂))
    (fun _ _ => rfl) (fun _ _ => rfl) r v₁ v₂

theorem TensorProduct.weightSpace_eq_bot_of_forall_eq_bot {Q₁ Q₂ : ℤ → Prop}
    (h₁ : ∀ ν, ¬ Q₁ ν → weightSpace R M₁ ν = ⊥) (h₂ : ∀ ν, ¬ Q₂ ν → weightSpace R M₂ ν = ⊥)
    {μ : ℤ} (hμ : ∀ μ₁ μ₂, Q₁ μ₁ → Q₂ μ₂ → μ₁ + μ₂ ≠ μ) :
    weightSpace R (M₁ ⊗[R] M₂) μ = ⊥ :=
  (DistSl2Module.ofLinearEquiv_isHom (tensorEquivPiBool R M₁ M₂)).weightSpace_eq_bot_of_injective
    (tensorEquivPiBool R M₁ M₂).injective <|
    PiTensorProduct.weightSpace_eq_bot_of_forall_eq_bot
      (M := fun b : Bool => cond b (ULift.{v} M₁) (ULift.{u} M₂))
      (Q := fun b => Bool.casesOn b Q₂ Q₁)
      (fun b => by
        cases b
        · let _ : DistSl2Module R (ULift.{u} M₂) :=
            DistSl2Module.ofLinearEquiv (ULift.moduleEquiv (R := R) (M := M₂))
          exact fun ν h =>
            (DistSl2Module.ofLinearEquiv_isHom
              (ULift.moduleEquiv (R := R) (M := M₂))).weightSpace_eq_bot_of_injective
              ULift.moduleEquiv.injective (h₂ ν h)
        · let _ : DistSl2Module R (ULift.{v} M₁) :=
            DistSl2Module.ofLinearEquiv (ULift.moduleEquiv (R := R) (M := M₁))
          exact fun ν h =>
            (DistSl2Module.ofLinearEquiv_isHom
              (ULift.moduleEquiv (R := R) (M := M₁))).weightSpace_eq_bot_of_injective
              ULift.moduleEquiv.injective (h₁ ν h))
      fun p hp => by simpa [Fintype.sum_bool] using hμ (p true) (p false) (hp true) (hp false)

theorem TensorProduct.hasWeightBound {B₁ B₂ : ℕ}
    (h₁ : HasWeightBound R M₁ B₁) (h₂ : HasWeightBound R M₂ B₂) :
    HasWeightBound R (M₁ ⊗[R] M₂) (B₁ + B₂) := fun _ hμ =>
  TensorProduct.weightSpace_eq_bot_of_forall_eq_bot (Q₁ := (|·| ≤ (B₁ : ℤ)))
    (Q₂ := (|·| ≤ (B₂ : ℤ))) (fun ν h => h₁ ν (lt_of_not_ge h)) (fun ν h => h₂ ν (lt_of_not_ge h))
    fun μ₁ μ₂ hq₁ hq₂ hsum => not_lt_of_ge (by
      have := (abs_add_le μ₁ μ₂).trans (add_le_add hq₁ hq₂)
      rwa [hsum, ← Nat.cast_add] at this) hμ

theorem TensorProduct.hasWeightParity {c₁ c₂ : ℤ}
    (h₁ : HasWeightParity R M₁ c₁) (h₂ : HasWeightParity R M₂ c₂) :
    HasWeightParity R (M₁ ⊗[R] M₂) (c₁ + c₂) := fun _ hμ =>
  TensorProduct.weightSpace_eq_bot_of_forall_eq_bot (Q₁ := (· % 2 = c₁ % 2))
    (Q₂ := (· % 2 = c₂ % 2)) h₁ h₂ fun μ₁ μ₂ hq₁ hq₂ hsum =>
      hμ (by rw [← hsum, Int.add_emod, hq₁, hq₂, ← Int.add_emod])

end BinaryTensor

end DistSl2
