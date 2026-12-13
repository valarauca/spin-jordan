/-
Copyright (c) 2026 Spin-Jordan Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ForMathlib.LinearAlgebra.End.JordanBlock

/-!
# Cyclic Jordan-Block Summands and Quotient Splitting over Arbitrary Rings

Bundles the local cyclic-summand data `JordanBlock.CyclicSummand N q` over an arbitrary `[Ring R]`
requiring only `1 ≤ q`, `(N ^ q) gen = 0`, `dual ∘ₗ (N ^ q) = 0`, and
`IsUnit (dual ((N ^ (q - 1)) gen))` (no global `N ^ q = 0` hypothesis). Derives:
* `splitEquiv` / `splitEquiv_intertwine` / `splitEquiv_incl`: direct-sum splitting
  `M ≃ₗ[R] (Fin q → R) × ker retract`.
* `quotEquiv` / `quotEquiv_intertwine`: uniform quotient splitting
  `Q ≃ₗ[R] (Fin (q - s) → R) × ker retract` for every `0 ≤ s ≤ q`.
* `quotBottomLayerEquiv`:
  `BottomLayer N_Q j ≃ₗ[R] BottomLayer (shift R (q - s)) j × BottomLayer N j` for all `j ≠ q - 1`.
-/

open LinearMap Module.End

namespace JordanBlock

/-- Witness splitting a cyclic `JordanBlock.shift R q`-summand off `(M, N)` over `[Ring R]`
using purely local nilpotency and dual-pairing hypotheses. -/
structure CyclicSummand {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    (N : Module.End R M) (q : ℕ) where
  pos : 1 ≤ q
  gen : M
  pow_gen : (N ^ q) gen = 0
  dual : M →ₗ[R] R
  dual_comp_pow : dual ∘ₗ (N ^ q) = 0
  isUnit_pairing : IsUnit (dual ((N ^ (q - 1)) gen))

namespace CyclicSummand

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
  {N : Module.End R M} {q : ℕ} (D : CyclicSummand N q)

/-- Canonical inclusion `(Fin q → R) →ₗ[R] M` sending `e_k ↦ (N ^ k) D.gen`. -/
def incl : (Fin q → R) →ₗ[R] M := ofKerPow D.gen D.pow_gen

theorem comm_shift_toOfCompPow_comp_incl :
    Commute (toOfCompPow D.dual D.dual_comp_pow ∘ₗ D.incl) (shift R q) := by
  change (toOfCompPow D.dual D.dual_comp_pow ∘ₗ D.incl) ∘ₗ shift R q =
    shift R q ∘ₗ (toOfCompPow D.dual D.dual_comp_pow ∘ₗ D.incl)
  rw [LinearMap.comp_assoc, incl, ofKerPow_intertwine, ← LinearMap.comp_assoc,
    toOfCompPow_intertwine, LinearMap.comp_assoc]

theorem isUnit_toOfCompPow_comp_incl :
    IsUnit (toOfCompPow D.dual D.dual_comp_pow ∘ₗ D.incl) :=
  isUnit_of_comm_shift R D.pos D.comm_shift_toOfCompPow_comp_incl (by
    simpa [incl, toOfCompPow, ofKerPow_single] using D.isUnit_pairing)

/-- Equivariant retraction `M →ₗ[R] (Fin q → R)` splitting `D.incl`. -/
noncomputable def retract : M →ₗ[R] (Fin q → R) :=
  ((D.isUnit_toOfCompPow_comp_incl.unit⁻¹ : (Module.End R (Fin q → R))ˣ) :
      Module.End R (Fin q → R)) ∘ₗ toOfCompPow D.dual D.dual_comp_pow

theorem retract_comp_incl : D.retract ∘ₗ D.incl = LinearMap.id :=
  (LinearMap.comp_assoc _ _ _).trans (Units.inv_mul D.isUnit_toOfCompPow_comp_incl.unit)

theorem retract_intertwine : D.retract ∘ₗ N = shift R q ∘ₗ D.retract := by
  rw [retract, LinearMap.comp_assoc, toOfCompPow_intertwine, ← LinearMap.comp_assoc,
    ← Module.End.mul_eq_comp,
    (Commute.units_inv_left
      (D.isUnit_toOfCompPow_comp_incl.unit_spec.symm ▸ D.comm_shift_toOfCompPow_comp_incl)).eq,
    Module.End.mul_eq_comp, LinearMap.comp_assoc]

/-- Induced endomorphism on the complementary `N`-invariant submodule `ker D.retract`. -/
noncomputable def complEnd : Module.End R ↥(LinearMap.ker D.retract) :=
  N.restrict fun x hx => by
    rw [LinearMap.mem_ker, ← LinearMap.comp_apply, D.retract_intertwine, LinearMap.comp_apply,
      LinearMap.mem_ker.mp hx, map_zero]

/-- Equivariant direct-sum splitting `M ≃ₗ[R] (Fin q → R) × ker D.retract`. -/
noncomputable def splitEquiv : M ≃ₗ[R] (Fin q → R) × ↥(LinearMap.ker D.retract) :=
  (LinearEquiv.ofSplitExact (LinearMap.ker D.retract).subtype D.retract D.incl
    (LinearMap.ker D.retract).injective_subtype (Submodule.range_subtype _)
    D.retract_comp_incl).trans (LinearEquiv.prodComm R _ _)

theorem splitEquiv_intertwine :
    D.splitEquiv.toLinearMap ∘ₗ N =
      ((shift R q).prodMap D.complEnd) ∘ₗ D.splitEquiv.toLinearMap := by
  refine LinearMap.ext fun x => ?_
  have hnat := LinearEquiv.ofSplitExact_natural
    (i := (LinearMap.ker D.retract).subtype) (π := D.retract) (s := D.incl)
    (i' := (LinearMap.ker D.retract).subtype) (π' := D.retract) (s' := D.incl)
    (LinearMap.ker D.retract).injective_subtype (Submodule.range_subtype _) D.retract_comp_incl
    (LinearMap.ker D.retract).injective_subtype (Submodule.range_subtype _) D.retract_comp_incl
    (fA := D.complEnd) (fB := N) (fC := shift R q)
    (LinearMap.ext fun _ => rfl) (ofKerPow_intertwine D.gen D.pow_gen).symm x
  simp only [comp_apply, LinearEquiv.coe_toLinearMap, splitEquiv, LinearEquiv.trans_apply,
    LinearEquiv.prodComm_apply, prodMap_apply, hnat]
  rfl

theorem splitEquiv_incl (v : Fin q → R) : D.splitEquiv (D.incl v) = (v, 0) := by
  rw [splitEquiv, LinearEquiv.trans_apply, LinearEquiv.ofSplitExact_apply_s]
  rfl

theorem splitEquiv_ker (u : ↥(LinearMap.ker D.retract)) : D.splitEquiv u.1 = (0, u) := by
  rw [splitEquiv, LinearEquiv.trans_apply]
  change LinearEquiv.prodComm R _ _
    (LinearEquiv.ofSplitExact _ _ _ _ _ _ ((LinearMap.ker D.retract).subtype u)) = (0, u)
  rw [LinearEquiv.ofSplitExact_apply_i]
  rfl

theorem splitEquiv_apply (w : M) :
    (D.splitEquiv w).1 = D.retract w ∧ (D.splitEquiv w).2.1 = w - D.incl (D.retract w) := by
  let u : ↥(LinearMap.ker D.retract) := ⟨w - D.incl (D.retract w), by
    rw [LinearMap.mem_ker, map_sub, sub_eq_zero]
    exact (LinearMap.congr_fun D.retract_comp_incl (D.retract w)).symm⟩
  have h : D.splitEquiv w = (D.retract w, u) := by
    conv_lhs => rw [show w = D.incl (D.retract w) + u.1 by simp [u]]
    rw [map_add, D.splitEquiv_incl, D.splitEquiv_ker u]
    simp
  rw [h]
  exact ⟨rfl, rfl⟩

section QuotientSplit

variable {Q : Type*} [AddCommGroup Q] [Module R Q] {s : ℕ} {N_Q : Module.End R Q}
  (S : Module.End.ShortExact (shift R s) N N_Q) (hs : s ≤ q)
  (hsi : ∀ h : 0 < s, S.i (Pi.single ⟨0, h⟩ 1) = (N ^ (q - s)) D.gen)
include S hs hsi

/-- Uniform quotient splitting `Q ≃ₗ[R] (Fin (q - s) → R) × ker D.retract` for all `0 ≤ s ≤ q`. -/
noncomputable def quotEquiv :
    Q ≃ₗ[R] (Fin (q - s) → R) × ↥(LinearMap.ker D.retract) :=
  let P : (Fin q → R) →ₗ[R] (Fin (q - s) → R) :=
    { toFun := fun v i => v ⟨i.1, by omega⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let ι_s : (Fin s → R) →ₗ[R] (Fin q → R) :=
    { toFun := fun a i => if h : q - s ≤ i.1 then a ⟨i.1 - (q - s), by omega⟩ else 0
      map_add' := fun _ _ => funext fun i => by
        dsimp only [Pi.add_apply]
        split_ifs <;> simp only [add_zero]
      map_smul' := fun _ _ => funext fun i => by
        dsimp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        split_ifs <;> simp only [mul_zero] }
  let F : M →ₗ[R] (Fin (q - s) → R) × ↥(LinearMap.ker D.retract) :=
    P.prodMap LinearMap.id ∘ₗ D.splitEquiv.toLinearMap
  have hSi : S.i = D.incl ∘ₗ ι_s := (Pi.basisFun R (Fin s)).ext fun k => by
    have hspos : 0 < s := lt_of_le_of_lt (Nat.zero_le _) k.isLt
    have hι : ι_s (Pi.single k (1 : R)) = Pi.single ⟨q - s + k.1, by omega⟩ 1 := funext fun i => by
      simp only [ι_s, coe_mk, AddHom.coe_mk, Pi.single_apply, Fin.ext_iff]
      split_ifs with h1 h2 h3 <;> first | rfl | omega
    simp only [comp_apply, Pi.basisFun_apply, hι, incl, ofKerPow_single, one_smul]
    rw [← shift_pow_single_zero R hspos k 1, ← comp_apply (f := S.i),
      Module.End.comp_pow_eq_pow_comp S.intertwine_i k.1, comp_apply, hsi hspos,
      ← Module.End.mul_apply, ← pow_add, add_comm]
  have hker : LinearMap.ker S.q = LinearMap.ker F := by
    rw [← S.range_i_eq_ker_q]
    ext x
    simp only [LinearMap.mem_range, LinearMap.mem_ker, F, comp_apply, LinearEquiv.coe_toLinearMap,
      prodMap_apply, id_apply, Prod.ext_iff, Prod.fst_zero, Prod.snd_zero]
    constructor
    · rintro ⟨a, rfl⟩
      rw [hSi, comp_apply, D.splitEquiv_incl]
      exact ⟨funext fun i => by
        dsimp only [P, ι_s, coe_mk, AddHom.coe_mk, Pi.zero_apply]
        exact dite_eq_right (by omega), rfl⟩
    · rintro ⟨hP, h2⟩
      let a : Fin s → R := fun j => (D.splitEquiv x).1 ⟨q - s + j.1, by omega⟩
      refine ⟨a, D.splitEquiv.injective ?_⟩
      rw [hSi, comp_apply, D.splitEquiv_incl]
      refine Prod.ext (funext fun i => ?_) h2.symm
      dsimp only [ι_s, coe_mk, AddHom.coe_mk, a]
      split_ifs with hi
      · exact congrArg (D.splitEquiv x).1 (Fin.ext (by dsimp; omega))
      · exact (congrFun hP ⟨i.1, by omega⟩).symm
  have hsurj : Function.Surjective F := fun ⟨u, z⟩ =>
    ⟨D.splitEquiv.symm (fun i => if h : i.1 < q - s then u ⟨i.1, h⟩ else 0, z), by
      simp only [F, comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply,
        prodMap_apply, id_apply]
      exact Prod.ext (funext fun i => by simp [P, i.isLt]) rfl⟩
  (S.q.quotKerEquivOfSurjective S.surjective_q).symm.trans <|
    (Submodule.quotEquivOfEq _ _ hker).trans <|
      F.quotKerEquivOfSurjective hsurj

theorem quotEquiv_apply_q (x : M) :
    D.quotEquiv S hs hsi (S.q x) =
      (fun i : Fin (q - s) => (D.splitEquiv x).1 ⟨i.1, by omega⟩, (D.splitEquiv x).2) := by
  unfold quotEquiv
  dsimp only [LinearEquiv.trans_apply]
  have hq : (S.q.quotKerEquivOfSurjective S.surjective_q).symm (S.q x) =
      Submodule.Quotient.mk x :=
    (S.q.quotKerEquivOfSurjective S.surjective_q).injective (by simp)
  rw [hq, Submodule.quotEquivOfEq_mk]
  rfl

theorem quotEquiv_intertwine :
    (D.quotEquiv S hs hsi).toLinearMap ∘ₗ N_Q =
      ((shift R (q - s)).prodMap D.complEnd) ∘ₗ (D.quotEquiv S hs hsi).toLinearMap := by
  refine LinearMap.ext fun b => ?_
  obtain ⟨x, rfl⟩ := S.surjective_q b
  have hqx := LinearMap.congr_fun S.intertwine_q x
  have hsp := LinearMap.congr_fun D.splitEquiv_intertwine x
  simp only [comp_apply, LinearEquiv.coe_toLinearMap, prodMap_apply] at hqx hsp ⊢
  rw [← hqx, D.quotEquiv_apply_q, D.quotEquiv_apply_q, hsp]
  exact Prod.ext (funext fun i => by simp [shift_apply]) rfl

/-- Bottom-layer splitting
`BottomLayer N_Q j ≃ₗ[R] BottomLayer (shift R (q - s)) j × BottomLayer N j`
valid for ALL `j ≠ q - 1` and ALL `0 ≤ s ≤ q`. -/
noncomputable def quotBottomLayerEquiv {j : ℕ} (hj : j ≠ q - 1) :
    Module.End.BottomLayer N_Q j ≃ₗ[R]
      Module.End.BottomLayer (shift R (q - s)) j × Module.End.BottomLayer N j :=
  have : Subsingleton (Module.End.BottomLayer (shift R q) j) :=
    subsingleton_bottomLayer R (Or.inr hj)
  haveI : Unique (Module.End.BottomLayer (shift R q) j) := uniqueOfSubsingleton 0
  let eCompl : Module.End.BottomLayer D.complEnd j ≃ₗ[R] Module.End.BottomLayer N j :=
    LinearEquiv.uniqueProd.symm.trans <|
      (BottomLayer.prodEquiv (shift R q) D.complEnd j).symm.trans
        (BottomLayer.equiv D.splitEquiv D.splitEquiv_intertwine j).symm
  (BottomLayer.equiv (D.quotEquiv S hs hsi) (D.quotEquiv_intertwine S hs hsi) j).trans <|
    (BottomLayer.prodEquiv (shift R (q - s)) D.complEnd j).trans
      ((LinearEquiv.refl R _).prodCongr eCompl)

end QuotientSplit

end CyclicSummand

/-- Transport `BottomLayer (shift R a) j` across an equality `a = b`. -/
def shiftBottomLayerCongr (R : Type*) [Ring R] {a b : ℕ} (hab : a = b) (j : ℕ) :
    Module.End.BottomLayer (shift R a) j ≃ₗ[R] Module.End.BottomLayer (shift R b) j :=
  hab ▸ LinearEquiv.refl R _

end JordanBlock

namespace Module.End

/-- Any polynomial `∑ s : Fin d, a s • N ^ s.1` (`1 ≤ d`) in a nilpotent endomorphism `N`
(`N ^ q = 0`) over `[CommRing R]` with unit constant term `a 0` commutes with `N` and is a unit. -/
theorem commute_and_isUnit_sum_smul_pow {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {N : Module.End R M} {q d : ℕ} (hN : N ^ q = 0) (hd : 1 ≤ d) {a : Fin d → R}
    (hu : IsUnit (a ⟨0, hd⟩)) :
    Commute (∑ s : Fin d, a s • N ^ s.1) N ∧ IsUnit (∑ s : Fin d, a s • N ^ s.1) := by
  let U : Module.End R M := ∑ s : Fin d, a s • N ^ s.1
  have hcomm : Commute U N := by
    change U * N = N * U
    simp only [U, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ => by
      rw [smul_mul_assoc, mul_smul_comm, (Commute.pow_self N s.1).eq]
  refine ⟨hcomm, ?_⟩
  let s0 : Fin d := ⟨0, hd⟩
  let T' : Module.End R M := ∑ s ∈ Finset.univ.erase s0, a s • N ^ (s.1 - 1)
  have hsplit : U = algebraMap R _ (a s0) + N * T' := by
    rw [show U = a s0 • N ^ s0.1 + ∑ s ∈ Finset.univ.erase s0, a s • N ^ s.1 from
      (Finset.add_sum_erase _ _ (Finset.mem_univ s0)).symm, Algebra.algebraMap_eq_smul_one]
    simp only [s0, pow_zero, T', Finset.mul_sum]
    refine congrArg (_ + ·) (Finset.sum_congr rfl fun s hs => ?_)
    have hs0 : 1 ≤ s.1 := Nat.pos_of_ne_zero fun h => (Finset.mem_erase.mp hs).1 (Fin.ext h)
    rw [mul_smul_comm, ← pow_succ', Nat.sub_add_cancel hs0]
  have hNT' : Commute N T' := by
    change N * T' = T' * N
    simp only [T', Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun s _ => by
      rw [mul_smul_comm, smul_mul_assoc, (Commute.self_pow N (s.1 - 1)).eq]
  have hnil : IsNilpotent (N * T') := ⟨q, by rw [hNT'.mul_pow, hN, zero_mul]⟩
  change IsUnit U
  rw [hsplit]
  exact hnil.isUnit_add_left_of_commute
    ((algebraMap R (Module.End R M)).isUnit_map hu) (Algebra.commutes (a s0) _).symm

end Module.End
